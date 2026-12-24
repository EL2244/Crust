import MoulinHelped.Live.Proof.Completes.Top
import MoulinHelped.Live.Proof.Void.Count
import MoulinHelped.Live.Proof.Void.Walk
/-! # Liveness of helped Moulin: batches with void attempts alone are rare -/
open MoulinMajority
open Common.Hop Shared.Gauss MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles} {m : CoordRuns G} {z : St (later G g)}

abbrev tiny : ℝ≥0∞ := .ofReal (1 / 2 ^ 31)
abbrev Start (G : Setup) (g : Oracles) : St (later G g) := (.empty, GameState.init.2, false)
abbrev mean (g : Oracles) (B : MoulinHelped.Cheaters G) (p : Coordinator G α) (m : CoordRuns G) (b : B.σ) (z : St (later G g)) (E : α → CoordRuns G → World G → Prop) : ℝ≥0∞ :=
  Hop.val (step Task.plan (realMode G g)) (fun y z' => if E y.1.1 y.1.2 z'.1 then 1 else 0) (runsBeside B p m b) z
variable (B : MoulinHelped.Cheaters G)
theorem mean_zero {p : Coordinator G α} {b : B.σ} {E} (h : Gives (realMode G g) p m z fun a m' z' => ¬ E a m' z'.1) : mean g B p m b z E = 0 :=
  avg_zero_of_support _ _ fun r hr => if_neg (Wp.sound B h b r hr)
theorem mean_le_one {p : Coordinator G α} {b : B.σ} {E} : mean g B p m b z E ≤ 1 := Tool.Hyb.avg_le_one _ fun _ => by dsimp only; split_ifs <;> simp
theorem mean_bind {p : Coordinator G α} {f : α → Coordinator G β} {b : B.σ} {E} : mean g B (p >>= f) m b z E =
    Hop.val (step Task.plan (realMode G g)) (fun y z' => mean g B (f y.1.1) y.1.2 y.2 z' E) (runsBeside B p m b) z := by
  unfold mean runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
theorem mean_bind_all {p : Coordinator G α} {f : α → Coordinator G β} {b : B.σ} {E} {c : ℝ≥0∞} {Q} (hp : Gives (realMode G g) p m z Q)
    (h : ∀ a m' b' z', Find.Reaches g z z' → Q a m' z' → mean g B (f a) m' b' z' E ≤ c) : mean g B (p >>= f) m b z E ≤ c := by
  rw [mean_bind]
  exact val_le_supp g _ _ z _ fun r hr => h _ _ _ _ (supp_reaches g _ z .refl r hr) (Wp.sound B hp b r hr)
theorem mean_bind_le {p : Coordinator G α} {f : α → Coordinator G β} {b : B.σ} {E E'} {c : ℝ≥0∞} {Q} (hp : Gives (realMode G g) p m z Q)
    (h : ∀ a m' b' z', Find.Reaches g z z' → Q a m' z' → ¬ E' a m' z'.1 → mean g B (f a) m' b' z' E ≤ c) :
    mean g B (p >>= f) m b z E ≤ mean g B p m b z E' + c := by
  rw [mean_bind, ← val_const' g c (runsBeside B p m b) z, mean, ← val_add']
  refine val_mono_supp g _ _ _ z fun r hr => ?_
  split_ifs with e
  · exact (mean_le_one B).trans le_self_add
  · rw [zero_add]; exact h _ _ _ _ (supp_reaches g _ z .refl r hr) (Wp.sound B hp b r hr) e

variable (hG : G.Ok)
include hG
theorem early_void {S : List (Party G)} {i key K} {b : B.σ} (hz : Find.Reaches g (Start G g) z) (hm : MineOk m z.1) (ok : (batchTask S key K).Ok) :
    mean g B (batchEarly S i key K) m b z (fun y _ _ => ∃ κ h c, y = .inr (κ, h, c) ∧ VoidOn (batchTask S key K) i h.gots) ≤ voidAt K.attempts := by
  have hρ := planned G hG
  set t := batchTask S key K
  have hb : t.Batch := ⟨ok, _, _, _, rfl⟩
  have sz := reaches_sane' hG hρ g hz
  by_cases hk : t.slots = 0
  swap
  · exact (mean_zero B (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ ⟨_, _, _, _, v⟩ => hk v.2.1)).trans_le zero_le
  rw [show batchEarly S i key K = _ from early_split t key 2 _ {} {} 0]
  refine (mean_bind_le B (c := 0) (E' := fun y _ w => ∃ p h v c, y = .inr (p, h, v, c) ∧ VoidOf K.attempts (fixedTotals w t c v))
    ((midTied G _ (realMode G g) t m z hG hρ hb sz hm key i).both (sane_steady hG hρ) sz fun _ _ _ h h' => And.intro h h')
    fun y m₁ b₁ z₁ _ ⟨s₁, _, h⟩ no => (mean_zero B ?_).le).trans ?_
  · rcases y with f | ⟨p, h₀, v, c⟩
    · exact Gives.pure (by simp)
    obtain ⟨tied, two, rfl, rfl, -⟩ := h _ _ _ _ rfl
    refine (((early_rule hG hρ hb key i (absurd hk) _ h₀ c m₁ z₁ s₁ rfl (.inr tied)).and (early_extends key _ tied.some)).both
      (steady_grows hG hρ z₁) ⟨s₁, .refl _⟩ fun y m₂ z₂ ⟨s₂, gr⟩ ⟨⟨_, h₂⟩, ext⟩ ⟨κ, h', c', e, v⟩ => no ⟨_, _, _, _, rfl, ?_⟩)
    subst e
    obtain ⟨rfl, pre⟩ := ext _ _ _ rfl
    rw [fixedTotals, totalsOf, if_pos hk]
    refine void_totals hG rfl ok s₂ h₂.1 planned v fun j hj a ha y hy => ?_
    obtain ⟨-, a₀, ha₀, -, d₀, -⟩ := tied.runs j (mem_sdiff.2 ⟨hj, disjoint_left.1 v.2.2.1 hj⟩)
    obtain ⟨l, y₁, e⟩ := (List.eq_nil_or_concat' _).resolve_left tied.some
    have len : l.length = 1 := by simpa [e] using two
    obtain ⟨a', ha', sa, ta, pa, -, na, -⟩ := gr.runs _ _ ha₀
    cases ha.symm.trans ha'
    have ne : a₀.transcript.past ≠ [] := fun n => by have := (digest_gots (t := t) e).2.1; rw [← d₀, n, len] at this; cases this
    obtain ⟨I, hI, hIs⟩ := World.index_isSome_iff.1 ((s₁.runs _ _ ha₀).mate ne).2
    refine ⟨?_, ?_⟩
    · simp only [fixedOwn, ha₀, Option.elim, World.own, na ne, sa, rid_grows ta pa (Transcript.rid_isSome.2 ne), hI, Option.bind_some,
        table_lookup_suffix gr.tables s₂.tables hIs]
    · obtain ⟨l', e'⟩ := pre
      rw [← e', e, List.append_assoc, List.getElem?_append_right len.le, len] at hy
      cases hy
      simp only [fixedOwn, ha₀, Option.elim, (digest_gots (t := t) e).2.2.2]
  · rw [add_zero]
    exact void_fixed (shiftBound_of keeps planned) B S i key K m b hG hz ok planned shifts hk
theorem batch_void {S : List (Party G)} {i key K n} {b : B.σ} (hz : Find.Reaches g (Start G g) z) (hm : Calm m z.1)
    (hi : i ∈ (batchTask S key K).holders) : mean g B (batch S i key K n) m b z (fun _ m' w => ¬ Calm m' w) ≤ voidAt K.attempts := by
  have hρ := planned G hG
  have C := stays_closed (μ := realMode G g) hG hρ
  set t := batchTask S key K
  have sub : t.afterCommit.parties ⊆ t.parties := by rw [Task.after_old]; exact Task.holders_subset _
  rw [batch]
  by_cases ok : t.Ok
  swap
  · refine (mean_zero B (Gives.bind ((early_refused hG hρ ok key i hm).mono fun y m₁ z₁ ⟨h₁, e⟩ => ?_))).trans_le zero_le
    rcases y with y | ⟨κ, h, c⟩
    · exact Gives.pure (not_not.2 h₁)
    · exact (C.bind (C.late _ _ _ _ _ _ _ _ _ fun j hj => absurd (sdiff_subset_sdiff sub (Subset.refl _) hj) (by rw [e rfl]; simp))
        (fun y => C.loaded _ _ _ y) _ _ h₁).mono fun _ _ _ => not_not.2
  have hb : t.Batch := ⟨ok, _, _, _, rfl⟩
  have one : Gives (realMode G g) (batchEarly S i key K) m z fun y m' z' => Calm m' z'.1 ∧ ∀ κ h c, y = .inr (κ, h, c) → Tied t h c m' z'.1 :=
    ((early_calm hG hρ hb key (i := i) (t.plan.party t i) (h := {}) (v := {}) (c := 0) hm (PartySteps.after_nil _).symm rfl (.inl rfl)).and (earlyAll G _ _ t m z hG hρ hb hm.1 key i fun _ => hi)).mono
      fun y m' z' h => ⟨h.1, fun κ h' c e => by subst e; exact h.2.2.1⟩
  refine (mean_bind_le B (c := 0) (E' := fun y _ _ => ∃ κ h c, y = .inr (κ, h, c) ∧ VoidOn t i h.gots) one
    fun y m₁ b₁ z₁ _ q no => (mean_zero B ?_).le).trans ((add_zero _).trans_le (early_void B hG hz hm.2.1 ok))
  obtain ⟨h₁, h₂⟩ := q
  rcases y with y | ⟨κ, h, c⟩
  · exact Gives.pure (not_not.2 h₁)
  obtain ⟨s, k, e⟩ : ∃ s k, openMaskedKey t.afterCommit i key (h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)) κ.revealed = .send s k := ⟨_, _, rfl⟩
  refine Gives.bind (Gives.mono (Q := fun _ m' z' => Calm m' z'.1) ?_ fun y m₂ z₂ h₂ => (C.loaded _ _ _ y _ _ h₂).mono fun _ _ _ => not_not.2)
  rw [e, late_fly]
  refine Gives.bind ((calm_reply hG hρ sub (h₂ _ _ _ rfl) h₁ (fun v => no ⟨_, _, _, rfl, v⟩) _ _).mono fun y m₂ z₂ h₃ => ?_)
  refine Closed.ite (P := fun {α} (p : Coordinator G α) => StaysCalm (realMode G g) p) (C.pure _) (Closed.ite (P := fun {α} (p : Coordinator G α) =>
    StaysCalm (realMode G g) p) (C.pure _) ?_) _ _ h₃
  cases tested t.afterCommit s (bodies y.2.1)
  · exact C.pure _
  · exact Closed.ite (P := fun {α} (p : Coordinator G α) => StaysCalm (realMode G g) p) (C.pure _) (C.late _ _ _ _ _ _ _ _ _ fun _ _ => C.next _ _ _)
omit hG B in
def lifeU (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Coordinator G (Selector G × List (List (Party G) × Finding G))
  | 0, p => pure (p, [])
  | n + 1, p => do
    let a ← askCorrupt {}
    let (p, some (i :: W)) := p.pick key.committee a.search | pure (p, [])
    let (S, k, w) := p.widen key.committee (i :: W)
    let (y, signed) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ (n + 1)
    let p := if signed then { p with failed := false } else p
    let (p', l) ← lifeU key K n (y.elim p (p.note key.committee (i :: W)))
    pure (p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l)
omit hG B in
theorem drop_lifeT (key : KeyInfo) (K : ℕ) (n : ℕ) (p : Selector G) : Prod.fst <$> forgetCommands (firstBatches key K n p) = lifeU key K n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [firstBatches, lifeU, drop_bind, drop_hearS, _root_.map_bind]
    congr 1; funext a
    rcases hp : p.pick key.committee a.search with ⟨p₁, _ | _ | ⟨i, W⟩⟩
    · simp only [hp]; rfl
    · simp only [hp]; rfl
    · simp only [hp, drop_bind, _root_.map_bind, drop_pure, map_pure]
      rw [← drop_batch, bind_map_left]
      congr 1; funext y
      rw [← ih, bind_map_left]
theorem life_void (key : KeyInfo) (K n : ℕ) : ∀ (p : Selector G) {m z} (b : B.σ), Find.Reaches g (Start G g) z → Calm m z.1 →
    mean g B (lifeU key K n p) m b z (fun _ m' w => ¬ Calm m' w) ≤ n * tiny := by
  have C := stays_closed (μ := realMode G g) hG (planned G hG)
  induction n with
  | zero => exact fun p m z b _ hm => (mean_zero B (Gives.pure (not_not.2 hm))).trans_le zero_le
  | succ n ih =>
    intro p m z b hz hm
    rw [lifeU]
    refine mean_bind_all B (C.hear {} m z hm) fun a m₁ b₁ z₁ r₁ h₁ => ?_
    have hz₁ := hz.trans r₁
    split
    swap
    · exact (mean_zero B (Gives.pure (not_not.2 h₁))).trans_le zero_le
    rename_i p₁ i W e
    obtain ⟨pre, nd, pw, hon⟩ := Bound.pick_prefix (ρ := key.committee) (p := p) (z := a.search) (W := i :: W) (by rw [e])
    rw [e] at pre nd pw hon
    dsimp only at pre nd pw hon
    have keep : i ∈ (batchTask (p₁.widen key.committee (i :: W)).1 key ⟨if p₁.failed then 4 else K, (p₁.widen key.committee (i :: W)).2.1,
        (p₁.widen key.committee (i :: W)).2.2, chosenSigners key.committee (i :: W) a.signers⟩).holders := by
      rw [Bound.widen_holders _ key _ _ pre nd pw fun j hj hT => ?_]; · simp
      obtain ⟨l, hl, e'⟩ := mem_image.1 hT
      have hl' : l ∈ i :: W := by
        split_ifs at hl with c
        exacts [List.mem_toFinset.1 (c.1 hl), List.mem_of_mem_take (List.mem_toFinset.1 hl)]
      exact (hG.2 key.committee).1.injOn (mem_coe.2 (hon l (pre.subset hl'))) (mem_coe.2 (hon j hj)) e' ▸ hl'
    generalize p₁.widen key.committee (i :: W) = sw at keep ⊢
    obtain ⟨S, k', w'⟩ := sw
    dsimp only at keep ⊢
    refine (mean_bind_le B (E' := fun _ m' w => ¬ Calm m' w) (Q := fun _ _ _ => True)
      (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => trivial) fun y m₂ b₂ z₂ r₂ _ h₂ => ?_).trans
      ((add_le_add ((batch_void B hG hz₁ h₁ keep).trans (voidAt_le _)) (le_refl (n * tiny))).trans_eq ?_)
    · obtain ⟨y, signed⟩ := y
      dsimp only
      rw [mean_bind]
      exact (val_mono_supp g _ _ _ _ fun r _ => (Tool.Hyb.val_pure ..).le).trans (ih _ b₂ (hz₁.trans r₂) (not_not.1 h₂))
    · push_cast; ring

omit hG B
def opensBatch : Move G → Bool | .start _ t => (t matches .batch ..) | _ => false
def Listed (m : CoordRuns G) (w : World G) : Prop := ∀ c a, w.runs[c]? = some a → (a.transcript.task matches .batch ..) → c ∈ m.prep
def WpL : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → World G → (α → World G → Prop) → Prop
  | .ret a, w, Q => Q a w
  | .draw p k, w, Q => ∀ b ∈ p.support, WpL (k b) w Q
  | .ask (.inl x) k, w, Q => ∀ y, Moves Task.plan w x y → WpL (k y.1) y.2 Q
  | .ask (.inr x) k, w, Q => Listed x.1 w ∧ ∀ a w', Listed x.1 w' → WpL (k a) w' Q
theorem WpL.bind {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {f : α → Prog _ _ β} {w Q}
    (h : WpL p w fun a w' => WpL (f a) w' Q) : WpL (p.bind f) w Q := by
  induction p generalizing w with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), ⟨h.1, fun a w' e => ih _ (h.2 a w' e)⟩]
theorem WpL.mono {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {w} {Q Q' : α → World G → Prop}
    (h : WpL p w Q) (hQ : ∀ a w', Q a w' → Q' a w') : WpL p w Q' := by
  induction p generalizing w with
  | ret a => exact hQ _ _ h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => rcases x with x | x; exacts [fun r hr => ih _ (h r hr), ⟨h.1, fun a w' e => ih _ (h.2 a w' e)⟩]
theorem listed_move {w : World G} {x y} (h : Listed m w) (mv : Moves Task.plan w x y) {m' : CoordRuns G} (le : m.prep ⊆ m'.prep)
    (hx : opensBatch x → y.2.runs.length = w.runs.length + 1 → w.runs.length ∈ m'.prep) : Listed m' y.2 := fun c b hb e => by
  rcases dg_step mv hb with ⟨a, ha, -, db | ⟨r, p, -, db⟩⟩ | ⟨j, t, rfl, rfl, l, db⟩ <;> rw [db] at e
  exacts [le (h c a ha e), le (h c a ha e), hx e l]
def Lists (p : Coordinator G α) : Prop := ∀ m w, Listed m w → WpL (p m) w fun r w' => Listed r.2 w'
theorem lists_visit {x : Move G} {f : x.Reply → Response G} : Lists (visit (f <$> move x)) := by
  rintro m w h _ ⟨μ, rfl⟩ _ ⟨μ, rfl⟩ y mv _ ⟨μ, rfl⟩ _ ⟨μ, rfl⟩
  exact listed_move h mv (List.subset_append_left _ _) fun _ e =>
    List.mem_append_right _ (List.Ico.mem.2 ⟨le_rfl, (Nat.lt_succ_self _).trans_eq e.symm⟩)
theorem lists_closed : Closed fun {α} (p : Coordinator G α) => Lists p where
  pure _ := fun _ _ h => h
  bind hp hf := fun m w h => WpL.bind ((hp m w h).mono fun r w' h' => hf r.1 r.2 w' h')
  hear _ := fun _ _ h => ⟨h, fun _ _ h => h⟩
  drawn _ := fun _ _ h _ _ => h
  oracles p := fun m w h => WpL.bind (by
    induction p with
    | ret a => exact h
    | draw p k ih => exact fun b _ => ih b
    | ask x k ih => rintro _ ⟨μ, rfl⟩; exact ih _)
  miss _ := fun _ _ h => h
  next c r p := LawfulFunctor.id_map (move (.online (.next c r p)) : Coordinator G _) ▸ lists_visit (x := .online (.next c r p)) (f := id)
  brief c ts m x := LawfulFunctor.id_map (move (.online (.fastSign c ts m x)) : Coordinator G _) ▸ lists_visit (x := .online (.fastSign c ts m x)) (f := id)
  onward c r x := LawfulFunctor.id_map (move (.online (.fastNext c r x)) : Coordinator G _) ▸ lists_visit (x := .online (.fastNext c r x)) (f := id)
  wave c ts m := LawfulFunctor.id_map (move (.online (.sign c ts m)) : Coordinator G _) ▸ lists_visit (x := .online (.sign c ts m)) (f := id)
  stop c := LawfulFunctor.id_map (move (.abort c) : Coordinator G _) ▸ lists_visit (x := .abort c) (f := id)
theorem lists_life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Lists (lifeU key K n p) := by
  have C := lists_closed (G := G)
  induction n with
  | zero => exact fun _ => C.pure _
  | succ n ih =>
    intro p
    rw [lifeU]
    refine C.bind (C.hear _) fun a => ?_
    split
    · exact C.bind (C.batch _ _ _ _ _ fun j _ => ⟨LawfulFunctor.id_map (move (.start j _) : Coordinator G _) ▸ lists_visit (x := .start j _) (f := id),
        fun c r p => LawfulFunctor.id_map (move (.reply c r p) : Coordinator G _) ▸ lists_visit (x := .reply c r p) (f := id)⟩)
        fun _ => C.bind (ih _) fun _ => C.pure _
    · exact C.pure _
include hG in
theorem listed_calls {p : Prog (Move G) Move.Reply α} (hp : Law.Calls opensBatch p 0) (h : Listed m z.1) :
    ∀ r ∈ (lawWith (step Task.plan (realMode G g)) p z).support, Listed m r.2.1 := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) h r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hx : opensBatch x = false := by simpa using hp.1
    exact ih y.1 (by simpa [hx] using hp.2 y.1) (listed_move h (moves_of hG (planned G hG) hy) (List.Subset.refl _) (by simp [hx])) r hr
include hG in
theorem WpL.sound (B : MoulinHelped.Cheaters G) (hB : ∀ x s, Law.Calls opensBatch (B.act x s) 0)
    {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {Q} (h : WpL p z.1 Q) (σ : B.σ) :
    ∀ r ∈ (lawWith (step Task.plan (realMode G g)) (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) σ) z).support,
      Q r.1.1 r.2.1 := by
  induction p generalizing z σ with
  | ret a => intro r hr; rw [Prog.serve, lawWith, PMF.support_pure] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y = ((u.1, σ), u.2) := (PMF.mem_support_pure_iff ..).1 hy
      subst e
      exact ih _ (h _ (moves_of hG (planned G hG) hu)) σ r hr
    · exact ih _ (h.2 y.1.1 y.2.1 (listed_calls hG (hB x σ) h.1 y hy)) _ r hr
def NoBatchIn (p : Coordinator G α) : Prop := ∀ m, Law.Calls (Sum.elim opensBatch fun _ => false) (p m) 0
theorem noBatchIn_bind {p : Coordinator G α} {f : α → Coordinator G β} (h : NoBatchIn p) (hf : ∀ a, NoBatchIn (f a)) : NoBatchIn (p >>= f) := fun m =>
  Law.calls_bind.2 (Law.spends_of_calls (h m) le_rfl fun a n _ => Law.calls_mono (hf a.1 a.2) (Nat.zero_le n))
theorem noBatchIn_move {x : Move G} (h : opensBatch x = false) : NoBatchIn (move x) := fun _ => ⟨by simp [h], fun _ => trivial⟩
theorem noBatchIn_visit {x : Coordinator G (Response G)} (h : NoBatchIn x) : NoBatchIn (visit x) :=
  noBatchIn_bind (noBatchIn_move rfl) fun _ => noBatchIn_bind (noBatchIn_move rfl) fun _ => noBatchIn_bind h fun _ =>
    noBatchIn_bind (noBatchIn_move rfl) fun _ => noBatchIn_bind (noBatchIn_move rfl) fun _ => noBatchIn_bind (fun _ => trivial) fun _ _ => trivial
theorem noBatchIn_closed : Closed fun {α} (p : Coordinator G α) => NoBatchIn p where
  pure _ := fun _ => trivial
  bind := noBatchIn_bind
  hear _ := fun _ => ⟨le_rfl, fun _ => trivial⟩
  drawn _ := fun _ _ _ => trivial
  oracles p := fun _ => Law.calls_map.2 (calls_via_zero (R' := Two Move.Reply fun _ : CoordRuns G × View G => CorruptReply G)
    (h := fun z => call (Sum.inl (Move.online (.ora z)))) (fun _ => And.intro le_rfl fun _ => trivial) p)
  miss _ := fun _ => trivial
  next _ _ _ := noBatchIn_visit (noBatchIn_move rfl)
  brief _ _ _ _ := noBatchIn_visit (noBatchIn_move rfl)
  onward _ _ _ := noBatchIn_visit (noBatchIn_move rfl)
  wave _ _ _ := noBatchIn_visit (noBatchIn_move rfl)
  stop _ := noBatchIn_visit (noBatchIn_move rfl)
variable (D : Driver G)
theorem noBatchIn_making (i) : NoBatchIn (coordKeygen D i) := by
  have C := noBatchIn_closed (G := G)
  rw [coordKeygen]
  refine C.bind (C.early _ (fun j _ => ⟨noBatchIn_visit (noBatchIn_move rfl), fun _ _ _ => noBatchIn_visit (noBatchIn_move rfl)⟩) _ _ _ _) fun y => ?_
  rcases y with y | ⟨κ, h, c⟩
  · exact C.pure _
  refine C.bind (C.gather fun _ _ => noBatchIn_visit (noBatchIn_move rfl)) fun y => ?_
  split_ifs
  · exact C.pure _
  refine C.bind (C.lateD _ _ _ _ _ _ _ _ _ _ fun _ _ => C.next _ _ _) fun y' => ?_
  rcases y' with y' | ⟨_ | b, c'⟩
  · exact C.pure _
  · exact C.pure _
  exact C.bind (noBatchIn_move rfl) fun _ => C.bind (C.gather fun _ _ => C.next _ _ _) fun _ => C.pure _
theorem answer_noBatch (s : FaithfulState G) (v) : Law.Calls opensBatch (s.answer D v) 0 :=
  calls_via_zero (h := fun z => call (Move.online (.ora z))) (fun _ => And.intro le_rfl fun _ => trivial) _
theorem serve_noBatch {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α}
    (hp : Law.Calls (Sum.elim opensBatch fun _ => false) p 0) (s : FaithfulState G) :
    Law.Calls opensBatch (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => s.answer D x.2) s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih =>
    rcases x with x | x
    · have hx : opensBatch x = false := by simpa using hp.1
      refine ⟨by simp [hx], fun y => ?_⟩
      rw [hx]
      exact ih y (by simpa [hx] using hp.2 y) s
    · exact Law.calls_bind.2 (Law.spends_of_calls (answer_noBatch D s x.2) le_rfl fun a n _ =>
        Law.calls_mono (ih a.1 (hp.2 a.1) a.2) (Nat.zero_le n))
theorem keyed_noBatch (i) (n : ℕ) : ∀ s, Law.Calls opensBatch (FaithfulState.keygenRuns D i n s) 0 := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    refine fun s => Law.calls_bind.2 (Law.spends_of_calls (serve_noBatch D (noBatchIn_making D i {}) _) le_rfl fun a k _ =>
      Law.calls_mono ?_ (Nat.zero_le k))
    split
    exacts [trivial, ih _]
theorem faithful_noBatch (n : ℕ) (x s) : Law.Calls opensBatch ((faithful D n).act x s) 0 := by
  dsimp only [faithful]
  split_ifs
  · refine Law.calls_map.2 ?_
    cases ((G.members D.committee).sort (· ≤ ·)).head?
    exacts [trivial, keyed_noBatch D _ _ _]
  · exact answer_noBatch D s _

include hG in
theorem beside_void (B : MoulinHelped.Cheaters G) (hB : ∀ x s, Law.Calls opensBatch (B.act x s) 0) (n : ℕ) :
    Hop.val (step Task.plan (realMode G g)) (fun _ z => if Void (Correct.drop z) then 1 else 0) (B.lift.withFirstBatches n ()) (Start G g) ≤
      n * tiny := by
  have hρ := planned G hG
  have C := stays_closed (μ := realMode G g) hG hρ
  have calm : Calm ({} : CoordRuns G) (Start G g).1 := ⟨(keeps G _ hG hρ).1, nofun, nofun⟩
  let P : Coordinator G _ := do let a ← askCorrupt {}; pure (a.key, ← lifeU a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))
  have lists : Lists P := lists_closed.bind (lists_closed.hear _) fun _ => lists_closed.bind (lists_life _ _ _ _) fun _ => lists_closed.pure _
  have hp : P = (fun y => (y.1, y.2.1)) <$> forgetCommands (do
      let a ← Recording.askCorrupt {} none; pure (a.key, ← firstBatches a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))) := by
    simp only [P, drop_bind, drop_hearS, drop_pure, _root_.map_bind, map_pure, ← drop_lifeT, bind_map_left]
  have same : Hop.val (step Task.plan (realMode G g)) (fun _ z => if Void (Correct.drop z) then 1 else 0) (B.lift.withFirstBatches n ()) (Start G g) =
      Hop.val (step Task.plan (realMode G g)) (fun _ z => if Void (Correct.drop z) then 1 else 0) (runsBeside B P {} B.first) (Start G g) := by
    rw [besideT_drop, Tool.Hyb.val_map, runsBeside, hp, StateT.run_map, serve_map', Tool.Hyb.val_map]
    rfl
  rw [same]
  refine le_trans (b := mean g B P {} B.first (Start G g) fun _ m' w => ¬ Calm m' w) (val_mono_supp g _ _ _ _ fun r hr => ?_)
    (mean_bind_all B (E := fun _ m' w => ¬ Calm m' w) (C.hear {} _ _ calm) fun a m₁ b₁ z₁ r₁ h₁ => ?_)
  · have li := WpL.sound hG B hB (lists {} (Start G g).1 fun _ _ h => by simp [World.empty] at h) B.first r hr
    dsimp only
    by_cases v : Void (Correct.drop r.2)
    swap
    · rw [if_neg v]; exact zero_le
    rw [if_pos v, if_pos fun c => ?_]
    obtain ⟨a, ha, h1, h2, h3, κ, hκ, h4⟩ := v
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
    exact absurd ⟨h1, h2, h3, κ, ((c.1.runs k a hk).kept κ).1 hκ, h4⟩ (c.2.2 k (li k a hk h1) a hk)
  · rw [mean_bind]
    exact (val_mono_supp g _ _ _ _ fun r _ => (Tool.Hyb.val_pure ..).le).trans (life_void B hG _ _ n _ b₁ r₁ h₁)
theorem via_world (p : Box.X α) : ∀ r ∈ (lawWith (step Task.plan (realMode G g)) (p.via fun x => call (Move.online (.ora x))) z).support,
    r.2.1 = z.1 := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw p k ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [step_after, PMF.mem_support_map_iff] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact ih u.1 (z := (z.1, u.2)) r hr
theorem outs_world (ws : List (SessionRecord G)) : ∀ r ∈ (lawWith (step Task.plan (realMode G g))
    (ws.mapM fun w => w.outcomes.via fun x => call (Move.online (.ora x))) z).support, r.2.1 = z.1 := by
  induction ws generalizing z with
  | nil => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | cons w ws ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    erw [lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [bind_pure_comp, lawWith_map] at hr
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (ih u hu).trans (via_world _ y hy)
theorem real_drop (x : Move G) (z : St (later G g)) : (step Task.plan (realMode G g) x z).map (fun r => (r.1, Correct.drop r.2)) =
    fixed g (host (mode realHooks fun _ _ _ => pure 0) x (Correct.drop z)) := by
  simp only [step, host, fixed_map, StateT.run]
  rw [(fixHom_carries g).answer Task.plan x z.1]
  simp only [fixHom, PMF.map_comp]
  rfl
/-- Among n batches of the network, one commits with void attempts alone with chance at most n / 2^31. -/
theorem void_rare (G : Setup) (D : Driver G) (n : ℕ) (hG : G.Ok) : VoidRare D n (n / 2 ^ 31) := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : Output G → GameState G → Box.X Bool := fun _ z => pure (decide (Void z)) with hlast
  have fix (g : Oracles) : fixed g ((Correct.watched last).play (network D n)) true ≤ n * tiny := by
    rw [show (Correct.watched last).play (network D n) = _ from play_on Box.Ora.law _ _ _ (network D n)]
    rw [show ∀ (H : (x : Move G) → GameState G → Box.X (x.Reply × GameState G)) (L : Output G → GameState G → Box.X Bool),
      play (pure ((), (GameState.init : GameState G))) H L (network D n) = (network D n ()).serve H GameState.init >>= fun r => L r.1 r.2 from fun _ _ => rfl]
    refine ((fixed_run g _ last (network D n ()) GameState.init).trans (Correct.val_proj _ _ (fun a z => fixed g (last a z) true)
      Correct.drop real_drop (network D n ()) (Start G g)).symm).trans_le ?_
    refine le_trans ?_ (beside_void (g := g) hG (faithful D (n + 1)) (faithful_noBatch D _) n)
    rw [network, Cheaters.withRecords, Tool.Hyb.val_bind]
    refine val_mono_supp g _ _ _ _ fun r _ => ?_
    rw [Tool.Hyb.val_bind]
    refine val_le_supp g _ _ _ _ fun u hu => ?_
    have e := outs_world _ u hu
    show Hop.val _ _ (pure _) _ ≤ _
    rw [Tool.Hyb.val_pure]
    have v : Void (Correct.drop u.2) ↔ Void (Correct.drop r.2) := by simp only [Void, Correct.drop, e]
    by_cases h : Void (Correct.drop r.2)
    · rw [if_pos h]; exact PMF.coe_le_one _ _
    · simp only [hlast]
      rw [if_neg h, decide_eq_false (mt v.1 h)]
      exact (show (PMF.pure false : PMF Bool) true = 0 by simp).le
  have dt : (n : ℝ≥0∞) * tiny ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have l := lazy_le Box.Ora.law ((Correct.watched last).play (network D n)) (pure false) (pure false) 0 _ fun g =>
    (fix g).trans (by rw [zero_mul, zero_add]; exact le_add_self)
  rw [show lazy Box.Ora.law (pure false : Box.X Bool) (fun _ => none) = PMF.pure false from rfl, PMF.pure_apply, if_neg nofun, zero_mul, zero_add,
    zero_add] at l
  have e : (Correct.watched last).chance (network D n) = (lazy Box.Ora.law ((Correct.watched last).play (network D n)) (fun _ => none) true).toReal := by
    have := chance_on Box.Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) last (network D n)
    rwa [← play_on] at this
  refine (e.trans_le (ENNReal.toReal_mono dt l)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
  ring
end MoulinHelped.Live
