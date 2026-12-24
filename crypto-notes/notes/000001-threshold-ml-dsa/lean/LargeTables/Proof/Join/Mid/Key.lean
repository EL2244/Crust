import LargeTables.Proof.Join.Mid.Pass
import LargeTables.Proof.Join.Mid.Tools
import LargeTables.Proof.Join.Keeps.Facts

/-! # The key is drawn first -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {α : Type}

/-- Seed and secret, read from the outputs of a first batch. -/
def keyFrom (f : F.setting.Func) (g : F.Dg) : Rho × Pair :=
  let v (e : Entry) : ℤ := ((F.long.out (slotsAt f g .long (.equal e) F.base) (F.lane F.first .long)).val : ℤ) - 4
  (F.seed (F.toK (F.bits.glue fun t => slotsAt f g .bit (.seed t) F.base)), fun i => v (.inl i), fun i => v (.inr i))
def current (c : Rho × Pair) (f : F.setting.Func) : Rho × Pair := if h : ∃ g, Passed f .first g then keyFrom f h.choose else c
variable (C C' X) in
def engineK (M : Mat) (z : F.setting.Both) (s : F.setting.Func × Rho × Pair) : O F (Both.Ans _ z × F.setting.Func × Rho × Pair) :=
  (fun r => (r.1, r.2, s.2)) <$> copyBy C C' X (setKey C' ((s.2.1, M), s.2.2)) z s.1

theorem keyFrom_congr {f f' : F.setting.Func} {g} (h : f'.made g = f.made g) : keyFrom f' g = keyFrom f g := by
  simp only [keyFrom, slotsAt, Func.outs, h]
theorem drawn_range (ok : F.Ok) {c} (hc : c ∈ (drawnKey F).support) (e : Entry) : ∃ v : ℕ, v ≤ 8 ∧ coefficient c.2 e + 4 = v := by
  have one {n : ℕ} {v : Fin n → ℤ} (hv : v ∈ (each n fun _ => (unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4).support)
      (i : Fin n) : ∃ w : ℕ, w ≤ 8 ∧ v i + 4 = w := by
    rw [each_unif (fun _ b => (F.key.value b : ℤ) - 4) fun _ => rfl] at hv
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
    exact ⟨_, ok.circuits.2.2.2.1.2.1 (b i), by simp⟩
  obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
  obtain rfl : c = (r, s) := (PMF.mem_support_pure_iff _ _).1 h
  obtain ⟨a, ha, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain ⟨b, hb, hs⟩ := (PMF.mem_support_bind_iff _ _ _).1 hs
  obtain rfl : s = (a, b) := (PMF.mem_support_pure_iff _ _).1 hs
  cases e
  exacts [one ha _, one hb _]
theorem keyFrom_setKey (ok : Setup F X C C') {L : F.Layout} {c} (hc : c ∈ (drawnKey F).support) (M f g w y) :
    keyFrom (setKey C' ((c.1, M), c.2) (setMade f g ((F.firstBatch.program L).outs C' w y)) g) g = c := by
  have hm : (setMade f g ((F.firstBatch.program L).outs C' w y)).made g = some ((F.firstBatch.program L).outs C' w y) := by simp only [setMade, update_self]
  obtain ⟨new, made, n₁, n₂⟩ : ∃ new, (setKey C' ((c.1, M), c.2) (setMade f g ((F.firstBatch.program L).outs C' w y)) g).made g =
      some ((F.firstBatch.program L).outs C' (reset new w) y) ∧ (∀ e, new .long (.equal e) = some fun _ => ((coefficient c.2 e + 4 : ℤ) : F.long.P)) ∧
      ∀ t, new .bit (.seed t) = some fun _ => F.bits.whole.repr (F.toK.symm (F.seed.symm c.1)) t :=
    ⟨_, by simp only [setKey, update_self]; exact congrArg some (refill_outs ok.sets.2 hm _), fun _ => rfl, fun _ => rfl⟩
  have used (ρ h) : F.base ∈ (F.shape ρ h).used := by rw [(ok.frame.shapes ρ h).1]; cases h <;> simp
  have v (e : Entry) : ((F.long.out (slotsAt (setKey C' ((c.1, M), c.2) (setMade f g ((F.firstBatch.program L).outs C' w y)) g) g .long (.equal e) F.base)
      (F.lane F.first .long)).val : ℤ) - 4 = coefficient c.2 e := by
    rw [slotsAt_outs ok made (ρ := .long) (x := .equal e) ⟨_, rfl, rfl⟩ (used .long .plain)]
    obtain ⟨k, hk, e'⟩ := drawn_range ok.frame hc e
    simp only [reset, n₁, Option.getD_some]
    have : ((k : ℤ) : F.long.P) = algebraMap F.long.A F.long.P (k : ℕ) := by simp
    rw [e', this, Ring.out_algebraMap, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [show F.long.N = 2 ^ 64 from ok.frame.messages.sizes.2]; omega)]
    omega
  refine Prod.ext ?_ (Prod.ext (funext fun i => v (.inl i)) (funext fun i => v (.inr i)))
  have s (t) := slotsAt_outs ok made (ρ := .bit) (x := .seed t) ⟨_, rfl, rfl⟩ (used .bit .whole)
  simp only [keyFrom, s, reset, n₂, Option.getD_some]
  show F.seed (F.toK (∑ t, F.bits.whole.repr (F.toK.symm (F.seed.symm c.1)) t • F.bits.whole t)) = _
  rw [Module.Basis.sum_repr]; simp

theorem current_congr {f f' : F.setting.Func} (h : Passed f' .first = Passed f .first) (h' : ∀ g, Passed f .first g → f'.made g = f.made g) (c) :
    current c f' = current c f := by
  simp only [current, h]
  split
  · next e => exact keyFrom_congr (h' _ e.choose_spec)
  · rfl
theorem same_map_leaves {Q β γ : Type} {R : Q → Type} {P : β → Prop} {x : Prog Q R β} (h : Leaves P x) {f f' : β → γ} (e : ∀ a, P a → f a = f' a) :
    (f <$> x).Same (f' <$> x) := by
  simp only [map_eq_pure_bind]
  intro σ g s
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => by rw [e r.1 (lawWith_leaves h s r hr)]
theorem key_mild (M : Mat) {z} (hz : Mild z) (f : F.setting.Func) :
    Fills (drawnKey F) (fun c f => (f, current c f)) (engineK C C' X M z) (engineL C C' X z) f :=
  fills_of_eq fun c => by
    simp only [engineK, copy_mild hz]
    exact same_map_leaves (mild_lands hz f) fun r h => by rw [current_congr (congrFun h.2 _) fun g _ => congrFun h.1 g]
/-- A step that samples, after calls of oracles. -/
theorem fills_after {ι σ τ β : Type} {l : PMF ι} {fill : ι → τ → σ} {x : σ → O F (α × σ)} {x' : τ → O F (α × τ)} {u : τ} (d : O F β)
    {y : ι → β → PMF (α × σ)} {y' : β → PMF (α × τ)} (e : ∀ c, (x (fill c u)).Same (d >>= fun b => sample (y c b))) (e' : (x' u).Same (d >>= fun b => sample (y' b)))
    (h : ∀ b, l.bind (y · b) = (y' b).bind fun r => l.map fun c => (r.1, fill c r.2)) : Fills l fill x x' u := by
  refine (Prog.Same.right _ e).trans ((Prog.Same.sample_comm l d fun c b => sample (y c b)).trans ?_)
  refine .trans ?_ (e'.left _).symm
  rw [bind_assoc]
  refine Prog.Same.right _ fun b => ?_
  intro σ' g s
  simp only [lawWith_sample_seq, lawWith_sample, lawWith_pure]
  have := congrArg (PMF.map (·, s)) (h b)
  simpa only [PMF.map_bind, PMF.map_comp, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp] using this
theorem changed_of_made {change} {f f' : F.setting.Func} {i n} (h : ∀ g, f'.passed i n = some g → f.made g ≠ none ∨ orderOf f i n ≠ some .first) :
    changed change f i n f' = f' := by
  simp only [changed]
  split
  · next g e => exact if_neg fun c => (h g e).elim (· c.1) (· c.2)
  · rfl

theorem key_pass (law : LawFirst) (ok : Setup F X C C') {Mo : Mode F} {k₀} (hw : Rewrites C' Mo.change) {s : F.Home × F.setting.Func}
    (h : Reach C C' X Mo k₀ s) (M : Mat) (i n e shift y) :
    Fills (drawnKey F) (fun c f => (f, current c f)) (engineK C C' X M (.inr (.pass i n e shift y))) (engineL C C' X (.inr (.pass i n e shift y))) s.2 := by
  obtain ⟨H, f⟩ := s
  have made {o g} (a : Passed f o g) : f.made g ≠ none := Option.isSome_iff_ne_none.1 (h.made_of ok hw a)
  have base := pass_same C C' i n e shift y f
  cases ho : opening C f i n with
  | none =>
    rw [ho] at base
    refine fills_of_eq fun c => ?_
    simp only [engineK, copy_pass, engineL, Functor.map_map]
    refine (base.map _).trans (.trans (.of_eq ?_) (base.map _).symm)
    simp only [Option.elim, map_pure]
    rw [changed_of_made fun g hg => ?_]
    obtain ⟨rid, B, -, b, b'⟩ := h.1.passed i n g hg
    obtain ⟨⟨x, ex, -⟩, -⟩ := h.1.record rid B b
    exact .inl (made ⟨rid, B, x.2, b, ex, b'⟩)
  | some o =>
    obtain ⟨rid, B⟩ := o
    rw [ho] at base
    obtain ⟨j₁, j₂, j₃, j₄⟩ := opening_some ho
    obtain ⟨⟨x, ex, px⟩, -⟩ := h.1.record rid B j₂
    refine fills_after (onPrime (descend e 0 rid)) (y := fun c g => (afterPass C' f i n shift y rid B g).map fun f' =>
      ((), changed (setKey C' (((current c f).1, M), (current c f).2)) f i n f', current c f))
      (y' := fun g => (afterPass C' f i n shift y rid B g).map fun f' => ((), f')) (fun c => ?_) ?_ fun g => ?_
    · simp only [engineK, copy_pass, Functor.map_map]
      refine (base.map _).trans ?_
      simp only [Option.elim, map_bind, Functor.map_map]
      exact Prog.Same.right _ fun g σ k t => by simp only [map_eq_pure_bind, lawWith_sample_seq, lawWith_sample, lawWith_pure, PMF.map_comp]; rfl
    · refine base.trans ?_
      exact Prog.Same.right _ fun g σ k t => by simp only [map_eq_pure_bind, lawWith_sample_seq, lawWith_sample, lawWith_pure, PMF.map_comp]; rfl
    have point (hp : ∀ f' ∈ (afterPass C' f i n shift y rid B g).support, (∀ ch, changed ch f i n f' = f') ∧ ∀ c, current c f' = current c f) :
        ((drawnKey F).bind fun c => (afterPass C' f i n shift y rid B g).map fun f' =>
          ((), changed (setKey C' (((current c f).1, M), (current c f).2)) f i n f', current c f)) =
        ((afterPass C' f i n shift y rid B g).map fun f' => ((), f')).bind fun r => (drawnKey F).map fun c => (r.1, r.2, current c r.2) := by
      refine ext_mean fun φ => ?_
      simp only [mean_bind, mean_map]
      rw [mean_comm]
      exact mean_congr _ fun f' hf => by simp only [(hp f' hf).1, (hp f' hf).2]
    by_cases c₁ : B.first = some g
    · refine point fun f' hf => ?_
      obtain rfl : f' = _ := by simpa only [afterPass, if_pos c₁, PMF.support_pure, Set.mem_singleton_iff] using hf
      refine ⟨fun _ => changed_of_made fun g' hg => .inl ?_, fun c => current_congr rfl (fun _ _ => rfl) c⟩
      obtain rfl : g = g' := by simpa only [Setting.put, update_self, Option.some.injEq] using hg
      exact made ⟨rid, B, x.2, j₂, ex, c₁⟩
    by_cases c₂ : B.first = none ∧ f.made g = none ∧ B.prog.Within shift
    swap
    · refine point fun f' hf => ?_
      obtain rfl : f' = _ := by simpa only [afterPass, if_neg c₁, if_neg c₂, PMF.support_pure, Set.mem_singleton_iff] using hf
      exact ⟨fun _ => changed_of_made fun g' hg => by simp [j₃] at hg, fun _ => rfl⟩
    by_cases c₃ : x.1 = .first
    swap
    · refine point fun f' hf => ?_
      simp only [afterPass, if_neg c₁, if_pos c₂] at hf
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf
      refine ⟨fun _ => changed_of_made fun _ _ => .inr (by rw [order_at j₁ j₂ ex]; simpa using c₃), current_congr (funext fun g' => propext ?_) fun g' a => ?_⟩
      · rw [passed_firstAt j₂ c₂.1]
        exact or_iff_left fun ⟨_, x', e'⟩ => c₃ (by rw [ex] at e'; cases e'; rfl)
      · have ne : g' ≠ g := fun e' => made a (e' ▸ c₂.2.1)
        simp only [firstAt, update_of_ne ne]
    obtain ⟨o, x⟩ := x
    obtain rfl : o = .first := c₃
    have none' : ¬ ∃ g', Passed f .first g' := fun ⟨g', rid', B', x', a, a', a''⟩ => by
      obtain rfl := h.one_record ok j₂ a ex a' j₄
      rw [j₂] at a; cases a; simp [c₂.1] at a''
    have prog : B.prog = F.firstBatch.program (X .first) := (Option.some.inj px).symm
    let f₀ : F.setting.Func := { f with passed := put f.passed i n (some g), records := update f.records rid (some { B with first := some g }) }
    have l := law p F (X .first) C' M (givenOf f B.prog) (fun j => (B.priv j).getD 0) shift y f₀ g ok.frame ok.sets.2 (prog ▸ c₂.2.2)
    simp only [← prog] at l
    have now (out c) : current c (firstAt f i n rid g B out) = keyFrom (firstAt f i n rid g B out) g := by
      have ex' : ∃ g', Passed (firstAt f i n rid g B out) .first g' := ⟨g, (passed_firstAt j₂ c₂.1 _ _).2 (.inr ⟨rfl, x, ex⟩)⟩
      rw [current, dif_pos ex', (((passed_firstAt j₂ c₂.1 _ _).1 ex'.choose_spec).resolve_left fun a => none' ⟨_, a⟩).1]
    refine ext_mean fun φ => ?_
    have := congrArg (mean · fun f' => φ ((), f', keyFrom f' g)) l
    simp only [afterPass, if_neg c₁, if_pos c₂, mean_bind, mean_map, now, mean_const] at this ⊢
    rw [mean_comm]
    refine Eq.trans (mean_congr _ fun u _ => mean_congr _ fun c hc => ?_) this.symm
    have ch (k) (out) : changed k f i n (firstAt f i n rid g B out) = k (firstAt f i n rid g B out) g := by
      simp only [changed, firstAt, Setting.put, update_self]; exact if_pos ⟨c₂.2.1, order_at j₁ j₂ ex⟩
    rw [ch, current, dif_neg none', outsOf, prog, keyFrom_setKey ok hc]; rfl

theorem left_keeps (ok : Setup F X C C') (dealer key) (x : Move' F) (s) (h : Reach C C' X (plain dealer key) (shownKey key) s) :
    Lands (fun r => Reach C C' X (plain dealer key) (shownKey key) r.2) (left C C' N X ν dealer key x s) :=
  (left_moves dealer key x s).mono fun _ m => h.step ok (rewrites_plain dealer key) m
/-- A host that carries a value along. -/
theorem serve_carry {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} {k : (x : Q) → σ × γ → Prog Q' R' (R x × σ × γ)} {k' : γ → (x : Q) → σ → Prog Q' R' (R x × σ)}
    (e : ∀ x s c, k x (s, c) = (fun r => (r.1, r.2, c)) <$> k' c x s) (D : Prog Q R α) (s c) :
    D.serve k (s, c) = (fun r => (r.1, r.2, c)) <$> D.serve (k' c) s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    show k x (s, c) >>= _ = _ <$> (k' c x s >>= _)
    simp only [e, map_bind, bind_map_left, ih]
variable (C C' N X ν) in
/-- The game with the change of the first batch. -/
def runK (dealer : Bool) (key : KeyOnly.Key) (P : Acts F α) : O F (α × F.Home × F.setting.Func) :=
  whole P (hostBy C C' N ν (if dealer then some key else none) key.1.2 (copyBy C C' X (setKey C' key))) ({}, {})
theorem host_carry (M : Mat) (x : Move' F) (s : F.Home) (f : F.setting.Func) (c : Rho × Pair) : hostBy C C' N ν none M (engineK C C' X M) x (s, f, c) =
    (fun r => (r.1, r.2.1, r.2.2, c)) <$> hostBy C C' N ν none M (copyBy C C' X (setKey C' ((c.1, M), c.2))) x (s, f) := by
  simp only [hostBy, served, Functor.map_map]
  rw [serve_carry (k' := fun c => fun
    | .inl (.inl (.inl z)), s => copyBy C C' X (setKey C' ((c.1, M), c.2)) z s | .inl (.inl (.inr z)), s => (·, s) <$> onHash z
    | .inl (.inr z), s => (·, s) <$> onKeys z | .inr z, s => (·, s) <$> onWire z), Functor.map_map]
  · refine congrArg (fun k => _ <$> Prog.serve k _ f) (funext fun z => funext fun s => ?_)
    rcases z with ((z | z) | z) | z <;> rfl
  rintro (((z | z) | z) | z) s c
  · rfl
  all_goals simp only [Functor.map_map]
theorem whole_carry (M : Mat) (P : Acts F α) (s : F.Home) (f : F.setting.Func) (c : Rho × Pair) :
    whole P (hostBy C C' N ν none M (engineK C C' X M)) (s, f, c) =
      (fun r => (r.1, r.2.1, r.2.2, c)) <$> whole P (hostBy C C' N ν none M (copyBy C C' X (setKey C' ((c.1, M), c.2)))) (s, f) := by
  induction P generalizing s f with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b s f)
  | ask x k ih =>
    rcases x with z | x
    · show _ <$> onHash z >>= _ = _ <$> (_ <$> onHash z >>= _)
      simp only [map_bind, bind_map_left]
      exact congrArg _ (funext fun a => ih a s f)
    · show hostBy C C' N ν none M (engineK C C' X M) x (s, f, c) >>= _ = _ <$> (hostBy C C' N ν none M _ x (s, f) >>= _)
      simp only [host_carry, map_bind, bind_map_left]
      exact congrArg _ (funext fun a => ih a.1 a.2.1 a.2.2)
theorem key_first (law : LawFirst) (ok : Setup F X C C') (key : KeyOnly.Key) (P : Acts F α) :
    ((fun r => (r.1, r.2.1)) <$> whole P (left C C' N X ν false key) ({}, {})).Same
      (sample (drawnKey F) >>= fun c => (fun r => (r.1, r.2.1)) <$> runK C C' N X ν false ((c.1, key.1.2), c.2) P) := by
  have := (whole_fills C C' N ν (dealt := none) (M := key.1.2) (Reach C C' X (plain false key) (shownKey key)) (left_keeps ok false key)
    (fun z u hz => key_mild key.1.2 (by rcases z with _ | _ <;> first | trivial | exact hz.elim) u) (fun u hu z => by
      by_cases hz : Mild z
      · exact key_mild _ hz _
      · rcases z with _ | z
        · exact absurd trivial hz
        · cases z <;> first | exact absurd trivial hz | exact key_pass law ok (rewrites_plain false key) hu _ _ _ _ _ _) P ({}, {}) reach_first).map
    fun r => (r.1, r.2.1)
  have none' (c) : current c ({} : F.setting.Func) = c := dif_neg fun ⟨_, _, _, _, h, _⟩ => by cases h
  simp only [map_bind, none', whole_carry, Functor.map_map, map_pure] at this
  refine .trans ?_ this.symm
  rw [map_eq_pure_bind]
  exact Prog.Same.right _ fun r => (Prog.Same.sample_const _ _).symm
theorem key_dealt (ok : Setup F X C C') (key : KeyOnly.Key) (P : Acts F α) :
    (whole P (left C C' N X ν true key) ({}, {})).Same (runK C C' N X ν true key P) := by
  have := whole_fills C C' N ν (dealt := some key) (M := key.1.2) (l := .pure ()) (fill := fun _ f => f) (e := copyBy C C' X (setKey C' key))
    (Reach C C' X (plain true key) (shownKey key)) (left_keeps ok true key)
    (fun z u hz => fills_of_eq fun _ => .of_eq (by rw [copy_mild (by rcases z with _ | _ <;> first | trivial | exact hz.elim)]; exact (id_map _).symm))
    (fun u hu z => fills_of_eq fun _ => .of_eq (by
      by_cases hz : Mild z
      · rw [copy_mild hz]; exact (id_map _).symm
      · rcases z with _ | z
        · exact absurd trivial hz
        · cases z with
          | pass i n =>
            rw [copy_pass]
            exact congrArg (· <$> _) (funext fun r => by
              rw [changed_of_made fun _ _ => .inr fun e => by simpa [size?] using (hu.2.dealt key rfl).2.2.2.1 i n _ e])
          | _ => exact absurd trivial hz)) P ({}, {}) reach_first
  refine .trans ?_ (this.symm.trans (Prog.Same.sample_pure _ _))
  conv => enter [1]; rw [← bind_pure (whole ..)]
  exact Prog.Same.right _ fun r => (Prog.Same.sample_const _ _).symm

end LargeTables.Run.Over
