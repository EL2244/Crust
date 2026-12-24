import Common.Hops.Proof.On
import Common.Tools.Mean
import Rime.Proof.OpenSessions.ForgeInv
import Rime.Proof.OpenSessions.ForgeStep
open Common Common.Hop
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α : Type} (C' : PieceSet (setting ℓ W))
instance lowCountable (z : Bytes ⊕ Own ℓ W) : Countable (Low ℓ W z) := by
  rcases z with y | (x | _) <;> [skip; cases x; skip] <;> exact Finite.to_countable

def keyed : Left ℓ W (Input ℓ W × State ℓ W × Keys W) := sample (unif (Signers W → Key)) >>= fun x =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((toForge C').first fun i => (W.identity.gen (x i)).1).serve signs (x, [])
def forged (o : Dealt.Output) (s : State ℓ W × Keys W) : Left ℓ W Bool := ((toForge C').last o s.1).serve signs s.2 >>= fun r =>
  pure (decide (∃ y ∈ r.1, W.identity.verify (W.identity.gen (r.2.1 y.1)).1 y.2.1.1 y.2.1.2 y.2.2 ∧ (y.1, y.2.1) ∉ r.2.2))
theorem on_congr {I Q β Z σ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f f' : Prog Z V (I × σ)}
    {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l l' : β → σ → Prog Z V Bool} (a : f = f') (b : h = h') (c : l = l') (A) :
    (Game.on ν f h l).chance A = (Game.on ν f' h' l').chance A := by rw [a, b, c]
theorem forging_eq (T : Tools) (B : Player ℓ W) : (forging (Signers W) W.identity).chance ((toForge C').run B) =
    (Game.on (laws fipsLaw Own.law) (keyed C') (Law.nest (answer (forger ℓ W) C') signs) (forged C')).chance B := by
  rw [forging, comp_on]
  refine Eq.trans ?_ (on_via (ν := laws fipsLaw Own.law) (ν' := laws (laws fipsLaw Own.law) fun e : Empty => e.elim)
    (V' := Common.Two (Low ℓ W) Nothing) (fun z => (fun v => v) <$> call (Sum.inl z))
    (fun p => T.tables.1 _ _ _ (Low ℓ W) (Common.Two (Low ℓ W) Nothing) (laws fipsLaw Own.law)
      (laws (laws fipsLaw Own.law) fun e : Empty => e.elim) Sum.inl (fun _ v => v) p Sum.inl_injective fun _ => PMF.map_id _) _ _ _ B)
  have e {β : Type} (p : Right ℓ W β) (t : Keys W) : (p.serve signs t).via (R' := Common.Two (Low ℓ W) Nothing)
      (fun z => (fun v => v) <$> call (Sum.inl z)) = p.serve (Hop.under (Low ℓ W) fun c s =>
        let y := W.identity.sign (W.identity.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
        pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2)) t := by
    rw [Hop.via_serve]; congr 1; funext y t; cases y <;> rfl
  refine on_congr ?_ ?_ ?_ B
  · unfold keyed; generalize (toForge C').first = F
    exact congrArg₂ Prog.draw (congrArg (@unif _ · _) (Subsingleton.elim _ _))
      (funext fun x => ((Hop.via_map ..).trans (congrArg _ (e (F _) (x, [])))).symm)
  · funext x s; simp only [Law.nest, Hop.via_map, e]; rfl
  · funext a s; exact congrArg Prog.ret (decide_eq_decide.2 Iff.rfl)

def Logged (s : State ℓ W) (l : List (Signers W × Signed)) : Prop := ∀ e ∈ l, ∃ g ∈ s.group, ∃ ct,
  e.2.2 = signed g.gid (_root_.Rime.number (G := setting ℓ W) e.1.1) ct ∧ s.Bound e.1.1 ct
def Match (s : State ℓ W) (t : State ℓ W × Keys W) : Prop :=
  (∃ ks, t.1 = s.re s.kept.log ks) ∧ (∀ i, t.2.1 i = s.ks i.1) ∧ s.Sound ∧ Logged s t.2.2
theorem le_of_map {ρ σ τ : Type} {Rel : σ → τ → Prop} (g) (p : Left ℓ W (ρ × σ)) (φ : ρ × σ → τ)
    (h : Leaves (fun r => Rel r.2 (φ r)) p) {F : ρ × σ → ℝ≥0∞} {F' : ρ × τ → ℝ≥0∞}
    (hF : ∀ r s t, Rel s t → F (r, s) ≤ F' (r, t)) : avg (fixed g p) F ≤ avg (fixed g ((fun r => (r.1, φ r)) <$> p)) F' := by
  rw [fixed_map, avg_map]
  exact avg_le_avg fun r hr => hF _ _ _ (leaves_fixed h g r hr)
theorem leaves_lift {P : α → Prop} {p : Prog Empty Nothing α} (h : Leaves P p) : Leaves P (lift p : Left ℓ W α) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask e => exact e.elim
theorem lift_map {β : Type} (f : α → β) (p : Prog Empty Nothing α) : (lift (f <$> p) : Left ℓ W β) = f <$> lift p := Hop.via_map ..
theorem match_step (g) (x : Dealt.Call (Sig ℓ W)) (s : State ℓ W) (t) (F F') (h : Match s t)
    (hF : ∀ r s' t', Match s' t' → F (r, s') ≤ F' (r, t')) :
    avg (fixed g (answer (plain ℓ W) C' x s)) F ≤ avg (fixed g (Law.nest (answer (forger ℓ W) C') signs x t)) F' := by
  obtain ⟨t, x₀, l⟩ := t
  obtain ⟨⟨ks, rfl⟩, hx, hs, hl⟩ := h
  have same : Match s (s.re s.kept.log ks, x₀, l) := ⟨⟨ks, rfl⟩, hx, hs, hl⟩
  have still (p : Left ℓ W x.Reply) (p' : Right ℓ W x.Reply) (q : Quiet p p') :
      avg (fixed g ((·, s) <$> p)) F ≤ avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$>
        ((·, s.re s.kept.log ks) <$> p').serve signs (x₀, l))) F' := by
    rw [(q.map _) (x₀, l)]
    simp only [Functor.map_map, fixed_map, avg_map]
    exact avg_le_avg fun r _ => hF _ _ _ same
  by_cases hc : calm x
  · rw [Law.nest, answer_calm C' ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hc,
      answer_calm C' (m := forger ℓ W) ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ hc, serve_lift, calm_re C' hc, lift_map]
    simp only [Functor.map_map]
    refine le_of_map (Rel := Match) g _ (fun r => (r.2.re s.kept.log ks, x₀, l))
      (leaves_lift (leaves_mono (calm_keeps C' hc s) fun r c => ⟨⟨ks, by rw [c.2.2.1]⟩, fun i => (hx i).trans (by rw [c.2.2.2.2.1]),
        hs.calm c, fun e he => ?_⟩)) hF
    obtain ⟨g, hg, ct, e1, S, msg, b⟩ := hl e he
    exact ⟨g, c.group hg, ct, e1, S, msg, c.2.1 ▸ b⟩
  cases x with
  | s x => exact still _ _ (quiet_h x _ _)
  | f y => exact still _ _ (quiet_f y)
  | request i lk free x =>
    have idle {Q : Type} {R : Q → Type} (m : Sim ℓ W R) (s' : State ℓ W) (h : s'.group = none ∨ s'.shares i = none) :
        answer m C' (.request i lk free x) s' = pure ((none, []), s') := by
      simp only [answer]; split <;> [simp_all; rfl]
    rcases hg : s.group with _ | grp
    · rw [Law.nest, idle _ _ (.inl hg), idle _ (s.re _ ks) (.inl hg)]; exact still (pure (none, [])) (pure (none, [])) (.pure _)
    rcases hE : s.shares i with _ | E
    · rw [Law.nest, idle _ _ (.inr hE), idle _ (s.re _ ks) (.inr hE)]; exact still (pure (none, [])) (pure (none, [])) (.pure _)
    have hi := hs.honest i (by rw [hE]; rfl)
    simp only [Law.nest, answer, State.re, hg, hE, run_run]
    rw [step_ks C' grp i (ks i) (s.ks i), show ∀ (f : _ → _ × State ℓ W) (p : Right ℓ W _), (f <$> p).serve signs (x₀, l) =
      (fun r => (f r.1, r.2)) <$> p.serve signs (x₀, l) from fun f p => Law.serve_bind ..,
      step_signs C' grp ⟨i, s.ks i, E⟩ hi (x₀, l) (hx _)]
    simp only [Functor.map_map, fixed_map, avg_map]
    refine avg_le_avg fun r hr => hF _ _ _ ?_
    have fa := leaves_fixed (step_facts C' _ _ grp ⟨i, s.ks i, E⟩ _ x _ _ s.kept rfl) g r hr
    have now := hs.after hg r.1.2 fa
    rw [State.after, hg] at now
    refine ⟨⟨ks, rfl⟩, hx, now, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨n, hn, e'⟩ := List.mem_filterMap.1 he
      cases n <;> cases e'
      exact ⟨grp, rfl, _, rfl, _, _, List.mem_append_left _ (List.mem_map_of_mem hn)⟩
    · obtain ⟨g', hg', ct, e1, S, msg, b⟩ := hl e he
      exact ⟨g', hg ▸ hg', ct, e1, S, msg, List.mem_append_right _ b⟩
  | _ => exact (hc trivial).elim
def merge (x : Signers W → Key) (k : Parties ℓ → Key) (i : Parties ℓ) : Key := if h : Honest (G := setting ℓ W) i then x ⟨i, h⟩ else k i
theorem mean_merge (φ : (Parties ℓ → Key) → ℝ≥0∞) : mean (unif (Parties ℓ → Key)) φ =
    mean (unif (Signers W → Key)) fun x => mean (unif (Parties ℓ → Key)) fun k => φ (merge x k) := by
  have inv : Involutive fun y : (Signers W → Key) × (Parties ℓ → Key) => ((fun i : Signers W => y.2 i.1), merge y.1 y.2) := by
    rintro ⟨x, k⟩; refine Prod.ext (funext fun i => dif_pos i.2) (funext fun i => ?_)
    by_cases h : Honest (G := setting ℓ W) i <;> simp [merge, h]
  rw [← mean_unif_prod fun y : (Signers W → Key) × (Parties ℓ → Key) => φ (merge y.1 y.2)]
  refine Eq.trans ?_ (mean_unif_equiv inv.toPerm fun y => φ y.2).symm
  rw [mean_unif_prod]; exact (mean_const _ _).symm
theorem match_first (g) (F F') (hF : ∀ i s t, Match s t → F (i, s) ≤ F' (i, t)) :
    avg (fixed g (first : Left ℓ W _)) F ≤ avg (fixed g (keyed C')) F' := by
  show avg ((unif Key).bind fun rho => (unif Mat).bind fun A => (unif (Parties ℓ → Key)).bind fun ks => .pure _) F ≤
    avg ((unif (Signers W → Key)).bind fun x => (unif Key).bind fun rho => (unif Mat).bind fun A =>
      (unif (Parties ℓ → Key)).bind fun ks => .pure _) F'
  simp only [avg_eq_mean, mean_bind, mean_pure]
  rw [mean_comm (unif (Signers W → Key))]
  refine mean_mono _ fun rho _ => ?_
  rw [mean_comm (unif (Signers W → Key))]
  refine mean_mono _ fun A _ => ?_
  rw [mean_merge (W := W)]
  refine mean_mono _ fun x _ => mean_mono _ fun k _ => ?_
  have e : (fun i => (W.identity.gen (merge x k i)).1) = fun i => if h : Honest (G := setting ℓ W) i then (W.identity.gen (x ⟨i, h⟩)).1
      else (W.identity.gen (k i)).1 := funext fun i => by unfold merge; split <;> rfl
  refine le_of_le_of_eq (hF _ _ (_, x, []) ⟨⟨k, rfl⟩, fun i => show x i = merge x k i.1 by rw [merge, dif_pos i.2], ⟨fun _ h => (nomatch h), fun _ _ => rfl,
    fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ h => (nomatch h)⟩) ?_
  rw [e]; rfl
theorem signed_inj {gid ct ct' : Dig} {i : ℕ} (h : signed gid i ct = signed gid i ct') : ct = ct' :=
  List.ofFn_injective (List.append_cancel_left h)
theorem match_last (c : Win) (g o) (s : State ℓ W) (t) (h : Match s t) :
    fixed g (ending (plain ℓ W) c (fun _ s => ¬ s.Backed) o s) true ≤ fixed g (forged C' o t) true := by
  obtain ⟨t, x₀, l⟩ := t
  obtain ⟨⟨ks, rfl⟩, hx, hs, hl⟩ := h
  by_cases b : s.Backed
  · have : Leaves (· = false) (ending (plain ℓ W) c (fun _ s => ¬ s.Backed) o s) := by
      unfold ending; cases s.group with
      | none => exact @decide_eq_false _ (propDecidable _) (not_not.2 b)
      | some grp =>
        exact leaves_bind (leaves_true _) fun _ _ => leaves_bind
          (Post.muOf (P := (·.passed = s.kept.passed)) _ _ _ (fun _ _ _ k => k) s.kept rfl) fun r e =>
          @decide_eq_false _ (propDecidable _) (not_not.2 fun p hp => b p (e ▸ hp))
    have z : true ∉ (fixed g _).support := fun m => nomatch leaves_fixed this g true m
    rw [(PMF.apply_eq_zero_iff _ _).2 z]; exact zero_le
  refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
  simp only [State.Backed, not_forall] at b
  obtain ⟨p, hp, j, hj, hh, nb⟩ := b
  obtain ⟨grp, hg, v⟩ := hs.passed p hp
  have hv := (v j hj hh).resolve_left nb
  show 1 = PMF.pure (decide _) true
  rw [decide_eq_true, PMF.pure_apply, if_pos rfl]
  simp only [State.re, Option.mem_def.1 hg, Option.bind_some]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨(p, ⟨j, hh⟩),
    List.mem_product.2 ⟨hp, mem_toList.2 (mem_univ _)⟩, (decide_eq_true ⟨hv, fun S msg m => nb ⟨S, msg, m⟩⟩ :
      decide (W.identity.verify (s.vs j) (ascii "rime/open-65/session") (signed grp.gid (_root_.Rime.number (G := setting ℓ W) j) p.2.1) (p.2.2 j) ∧
        ∀ S msg, (j, Note.bind S p.2.1 msg) ∉ s.log) = true)⟩ :
    ((s.kept.passed.product (univ : Finset (Signers W)).toList).find? fun y => decide
      (W.identity.verify (s.vs y.2) (ascii "rime/open-65/session") (signed grp.gid (_root_.Rime.number (G := setting ℓ W) y.2.1) y.1.2.1) (y.1.2.2 y.2) ∧
        ∀ S msg, (y.2.1, Note.bind S y.1.2.1 msg) ∉ s.log)).isSome)
  have ok := List.find?_some hy
  simp only [decide_eq_true_eq] at ok
  refine ⟨_, by rw [hy]; rfl, ?_, fun m => ?_⟩
  · show W.identity.verify (W.identity.gen (x₀ y.2)).1 _ _ _ = true
    rw [show x₀ y.2 = s.ks y.2.1 from hx _, ← hs.keys _ y.2.2]; exact ok.1
  · obtain ⟨g', hg', ct, e, S, msg, bd⟩ := hl _ m
    obtain rfl : g' = grp := Option.some.inj ((Option.mem_def.1 hg').symm.trans hg)
    exact ok.2 S msg (signed_inj e ▸ bd)

def ended (m : Sim ℓ W (Low ℓ W)) (c : Win) (o : Dealt.Output) (s : State ℓ W) : Left ℓ W (Bool × State ℓ W) :=
  s.group.elim (pure (false, s)) fun g => do
    let ok ← verdict (Sig ℓ W) c m.f g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    let r ← muOf m.f g.pk (format o.1 o.2.1) s.kept
    pure (ok && !s.lost, { s with kept := r.2 })
theorem ending_eq (m : Sim ℓ W (Low ℓ W)) (c E o s) : ending m c E o s = (fun r => decide (E r.1 r.2)) <$> ended m c o s := by
  unfold ending ended; cases s.group with
  | none => rfl
  | some g => simp only [Option.elim, _root_.map_bind, map_pure]
theorem early_split (T : Tools) (c : Win) {E E₁ E₂ : Event ℓ W} (h : ∀ b s, E b s → E₁ b s ∨ E₂ b s) (B : Player ℓ W) :
    (early C' c E).chance B ≤ (early C' c E₁).chance B + (early C' c E₂).chance B := by
  have e (E' : Event ℓ W) : early C' c E' = { early C' c E with
      last := fun a s => (fun r : Bool × State ℓ W => decide (E' r.1 r.2)) <$> lower (ended (plain ℓ W) c a s) } := by
    unfold early low gameBy Game.on; congr 1; funext a s; rw [ending_eq]; exact Hop.via_map ..
  have := T.splits _ _ _ _ (early C' c E) B _ (fun a s => lower (ended (plain ℓ W) c a s)) (fun r => decide (E r.1 r.2))
    (fun r => decide (E₁ r.1 r.2)) (fun r => decide (E₂ r.1 r.2)) fun r q => by simpa using h _ _ (of_decide_eq_true q)
  rw [e E₁, e E₂]; exact (congrArg (Game.chance · B) (e E)).trans_le this
theorem backs (T : Tools) : Backs := by
  intro ℓ W C' c B _ _
  split
  · rename_i w
    have : (backed c : Event ℓ W) = clear := funext₂ fun ok s => propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, .inl w⟩⟩
    rw [this, add_zero]
  refine (early_split C' T c (E₂ := fun _ s => ¬ s.Backed) (fun b s h => ?_) B).trans (add_le_add le_rfl ?_)
  · by_cases q : s.Backed <;> [exact .inl ⟨h.1, h.2, .inr q⟩; exact .inr q]
  refine le_trans ?_ (T.forges W.identity (Signers W) _)
  rw [forging_eq C' T]
  exact on_le _ (fun _ => Match) (match_first C') (match_step C') (match_last C' c) B
end Rime.Sess
