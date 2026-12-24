import Graupel.Proof.Top.RowOpening
import Graupel.Turns.Whole.Main
import Graupel.Turns.Whole.Statement.Streams
/-! # Graupel with tokens and by turns: the step to a PRF on streams -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop
namespace OnStreams
section General
variable {Q Q₀ α : Type} {R : Q → Type} {V : Q₀ → Type}
def Twice (π : Q → Q₀) (l : List Q) : Prop := ∃ c ∈ l, ∃ c' ∈ l, c ≠ c' ∧ π c = π c'
def logged (p : Prog Q R α) (l : List Q) := p.serve (fun c l => (·, c :: l) <$> call c) l
theorem bind_le {β : Type} (p : PMF β) (f g h : β → PMF Bool) (u : ∀ a, f a true ≤ g a true + h a true) :
    (p.bind f) true ≤ (p.bind g) true + (p.bind h) true := by
  simp only [PMF.bind_apply]
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun a => by rw [← mul_add]; exact mul_le_mul_right (u a) _
theorem sure (π : Q → Q₀) (ν : (c : Q) → PMF (R c)) (coll : α → Prop) (p : Prog Q R α) : ∀ l T,
    Leaves (fun y => Twice π y.2 → coll y.1) (logged p l) → Twice π l →
    lazy ν ((fun a => decide (coll a)) <$> p) T = PMF.pure true := by
  induction p with
  | ret a => intro l T h t; show PMF.pure (decide (coll a)) = _; rw [decide_eq_true (h t)]
  | draw q k ih =>
    intro l T h t
    show q.bind (fun b => lazy ν ((fun a => decide (coll a)) <$> k b) T) = _
    simp only [fun b => ih b l T (h b) t, PMF.bind_const]
  | ask c k ih =>
    intro l T h t
    have t' : Twice π (c :: l) := by
      obtain ⟨a, ha, b, hb, e⟩ := t; exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, e⟩
    show lazy ν (.ask c fun r => (fun a => decide (coll a)) <$> k r) T = _
    cases e : T c <;> simp only [lazy, e, fun r T => ih r (c :: l) T (h r) t', PMF.bind_const]
theorem until_bad (π : Q → Q₀) (read : (c : Q) → V (π c) → R c) (ν : (c : Q) → PMF (R c)) (ν₀ : (z : Q₀) → PMF (V z))
    (hν : ∀ c, (ν₀ (π c)).map (read c) = ν c) (coll : α → Prop) (f : α → Bool) (p : Prog Q R α) : ∀ l T T₀,
    Leaves (fun y => Twice π y.2 → coll y.1) (logged p l) →
    (∀ c ∈ l, ∃ v, T₀ (π c) = some v ∧ T c = some (read c v)) → (∀ c, c ∉ l → T c = none) →
    (∀ z, (∀ c ∈ l, π c ≠ z) → T₀ z = none) → ∀ b,
    lazy ν (f <$> p) T b ≤ lazy ν₀ ((f <$> p).via fun c => read c <$> call (π c)) T₀ b +
      lazy ν ((fun a => decide (coll a)) <$> p) T true := by
  have bind_le' {β : Type} (p : PMF β) (f g h : β → PMF Bool) (b) (u : ∀ a, f a b ≤ g a b + h a true) :
      (p.bind f) b ≤ (p.bind g) b + (p.bind h) true := by
    simp only [PMF.bind_apply]
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun a => by rw [← mul_add]; exact mul_le_mul_right (u a) _
  induction p with
  | ret a => intro l T T₀ _ _ _ _ b; exact le_self_add
  | draw q k ih => intro l T T₀ h i₁ i₂ i₃ b; exact bind_le' q _ _ _ b fun a => ih a l T T₀ (h a) i₁ i₂ i₃ b
  | ask c k ih =>
    intro l T T₀ h i₁ i₂ i₃ b
    show lazy ν (.ask c fun r => f <$> k r) T b ≤ lazy ν₀ (.ask (π c) fun v => (f <$> k (read c v)).via fun c => read c <$> call (π c)) T₀ b +
      lazy ν (.ask c fun r => (fun a => decide (coll a)) <$> k r) T true
    by_cases m : c ∈ l
    · obtain ⟨v, e₀, e⟩ := i₁ c m
      simp only [lazy, e₀, e]
      exact ih _ (c :: l) T T₀ (h _) (fun c' u => i₁ c' ((List.mem_cons.1 u).elim (fun e => e ▸ m) id))
        (fun c' u => i₂ c' fun w => u (List.mem_cons_of_mem _ w)) (fun z u => i₃ z fun c' w => u c' (List.mem_cons_of_mem _ w)) b
    by_cases n : ∃ c' ∈ l, π c' = π c
    · obtain ⟨c', m', e⟩ := n
      have t : Twice π (c :: l) := ⟨c', List.mem_cons_of_mem _ m', c, List.mem_cons_self, fun u => m (u ▸ m'), e⟩
      have : lazy ν (.ask c fun r => (fun a => decide (coll a)) <$> k r) T = PMF.pure true := by
        simp only [lazy, i₂ c m, fun r T => sure π ν coll (k r) (c :: l) T (h r) t, PMF.bind_const]
      rw [this, PMF.pure_apply_self]
      exact (PMF.coe_le_one ..).trans le_add_self
    · have e₀ : T₀ (π c) = none := i₃ _ fun c' u e => n ⟨c', u, e⟩
      simp only [lazy, i₂ c m, e₀]
      rw [← hν c, PMF.bind_map, PMF.bind_map]
      refine bind_le' _ _ _ _ b fun v => ih _ (c :: l) _ _ (h _) (fun c' u => ?_) (fun c' u => ?_) (fun z u => ?_) b
      · rcases List.mem_cons.1 u with rfl | u
        · exact ⟨v, update_self .., update_self ..⟩
        · obtain ⟨w, a, a'⟩ := i₁ c' u
          exact ⟨w, (update_of_ne (fun e => n ⟨c', u, e⟩) ..).trans a, (update_of_ne (fun e : c' = c => m (e ▸ u)) ..).trans a'⟩
      · exact (update_of_ne (fun e : c' = c => u (e ▸ List.mem_cons_self)) ..).trans (i₂ c' fun w => u (List.mem_cons_of_mem _ w))
      · exact (update_of_ne (fun e => u c List.mem_cons_self e.symm) ..).trans (i₃ z fun c' w => u c' (List.mem_cons_of_mem _ w))
theorem only_unmap {β : Type} {P : Q → Prop} (f : α → β) (p : Prog Q R α) (h : Only P (f <$> p)) : Only P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem leaves_only {P : Q → Prop} {S S' : α × List Q → Prop} (p : Prog Q R α) (h : Only P p) (imp : ∀ y, (∀ c ∈ y.2, P c) → S y → S' y) :
    ∀ l, (∀ c ∈ l, P c) → Leaves S (logged p l) → Leaves S' (logged p l) := by
  induction p with
  | ret a => exact fun l u s => imp _ u s
  | draw q k ih => exact fun l u s b => ih b (h b) l u (s b)
  | ask c k ih => exact fun l u s r => ih r (h.2 r) (c :: l) (fun c' w => (List.mem_cons.1 w).elim (fun e => e ▸ h.1) (u c')) (s r)
end General
variable {E : Evaluator}
def NoOld : PrfInput ⊕ Keyed → Prop | .inl (.pad _ _ .response _) => False | _ => True
def Lo : Call E → Prop | .prf _ x => NoOld (.inl x) | _ => True
def Hi : Call E ⊕ Extra → Prop | .inl x => Lo x | _ => True
theorem hi_step (Z : Sizes) (s : State E) (r x) : Only Hi (step Z s r x) := by
  have coin (q : Secrets) (s u x) : Only Lo (coins (E := E) q s u x) := only_call trivial
  have hash (y) : Only Lo (Graupel.hash (E := E) y) := only_call trivial
  have cw (q : Secrets) (D s rid a b) : Only Lo (commitW (E := E) q D s rid a b) :=
    (coin ..).bind fun _ => (coin ..).bind fun _ => (only_pad fun _ _ => trivial).bind fun _ => (coin ..).bind fun _ =>
      Only.bind (only_call trivial) fun _ => trivial
  have sv (q : Secrets) (D view a k) : Only Lo (shareValue (E := E) q D view a k) :=
    Only.bind (only_call trivial) fun _ => (coin ..).bind fun _ => (only_pad fun _ _ => trivial).map
  have sl (q : Secrets) (D rid view a k) : Only Hi (shareLock (E := E) q D rid view a k) := by
    unfold shareLock
    repeat first
      | exact trivial
      | refine Only.bind (by first
          | exact only_old (only_call trivial) | exact only_old (only_pad fun _ _ => trivial)
          | exact only_old (only_each fun _ => only_call trivial) | exact only_new trivial) fun _ => ?_
  have sr (q : Secrets) (D s1 view a k) : Only Hi (shareResponse (E := E) Z q D s1 view a k) := by
    unfold shareResponse
    exact Only.ite ((only_new trivial).bind fun _ => (only_padResponse fun _ _ => trivial).map)
      ((only_old (only_call trivial)).bind fun _ => (only_old (only_call trivial)).bind fun _ => (only_padResponse fun _ _ => trivial).map)
  have dig (pk m) : Only Hi (old (digest (shake (E := E)) pk m)) := only_old (only_digest (fun _ => only_call trivial) ..)
  by_cases h : Other x
  · unfold step
    dsimp only
    split
    all_goals try exact False.elim h
    all_goals repeat' first
      | with_reducible refine Only.ite ?_ ?_
      | with_reducible exact sl ..
      | with_reducible exact sr ..
      | with_reducible refine Only.bind ?_ fun _ => ?_
      | with_reducible refine Only.map ?_
      | refine only_old (P := Hi) (show Only Lo _ from ?_)
      | with_reducible refine only_forEach fun _ _ _ => ?_
      | with_reducible refine only_each fun _ => ?_
      | with_reducible refine only_mapM (fun _ => ?_) _
      | with_reducible refine only_openAll (fun _ _ => ?_) ..
      | with_reducible exact hash _
      | with_reducible exact coin ..
      | with_reducible exact cw ..
      | with_reducible exact sv ..
      | with_reducible exact only_pick (fun _ => trivial) ..
      | with_reducible refine only_elim fun _ => ?_
      | split
      | exact trivial
      | exact only_call trivial
      | exact fun _ => trivial
  unfold step
  dsimp only
  split
  all_goals try exact (h trivial).elim
  · exact Only.ite ((dig ..).bind fun _ => (only_among fun _ _ => only_new trivial).map) trivial
  · split
    · refine Only.ite ((dig ..).bind fun _ => Only.bind (only_new trivial) fun _ => Only.bind ?_ fun _ =>
        (only_among fun _ _ => only_call trivial).bind fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) trivial
      · exact (only_among fun _ _ => only_call trivial).bind fun _ => (only_among fun _ _ => only_new trivial).map
      · exact Option.rec trivial (fun _ => Only.map (only_new trivial)) (ite ..)
    · trivial
  · trivial
/-- The reduction never asks for Graupel's own pad on z. -/
theorem no_old {F : Primitives E} {Z : Sizes} {C α} (win : Goal (scheme F Z) α) (A : Adversary F Z α) :
    Only (fun c : PairCall => NoOld c.2) ((toPairPrf F Z C win).run A ()) := by
  let P : PairCall ⊕ Oracle → Prop := Sum.elim (fun c => NoOld c.2) fun _ => True
  refine Only.map (Crew.Only.served (P := P) (J := fun _ => True) (Only.bind ?_ fun _ => Only.bind ((only_true _).served
    (J := fun _ => True) ?_ _ trivial) fun _ => ?_) ?_ _ trivial)
  · exact Only.map (Only.map ((only_true _).via fun _ _ => only_call trivial))
  · refine fun x ⟨g, u⟩ _ _ => ⟨?_, leaves_true _⟩
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact Only.map (Only.map (only_call trivial))
    · dsimp only [toPairPrf, playing]
      rw [hosting_step]
      refine Only.ite (Only.map ?_) trivial
      cases input Z (g.state i : State E).secrets x with
      | none => trivial
      | some x =>
        refine Only.map ((hi_step Z (g.state i) r x).via ?_)
        rintro ((z | y | ⟨k, y⟩) | (q | y | ⟨k, y⟩ | ⟨k, y⟩)) u
        · exact only_call trivial
        · trivial
        · exact Only.ite trivial (only_call u)
        · exact only_call trivial
        · trivial
        · exact Only.ite trivial (only_call trivial)
        · exact Only.ite trivial (Only.map (only_call trivial))
    · trivial
    · exact x.elim
  · exact Only.map ((only_true _).via fun _ _ => only_call trivial)
  · rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, leaves_true _⟩
    · refine ⟨?_, leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
theorem apart (l : List PairCall) (u : ∀ c ∈ l, NoOld c.2) (s : SameSize l) : ¬ Twice strip l := by
  rintro ⟨⟨k, x⟩, m, ⟨k', x'⟩, m', ne, e⟩
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  have a := u _ m; have a' := u _ m'
  rcases x with (⟨_, _, _ | _ | _ | _, _⟩ | _ | _) | (_ | _ | _) <;> rcases x' with (⟨_, _, _ | _ | _ | _, _⟩ | _ | _) | (_ | _ | _) <;>
    first | exact a.elim | exact a'.elim | exact ne (congrArg _ e) | cases e
  · exact ne (by rw [(s k).1 _ _ _ _ _ m m'])
  · exact ne (by rw [(s k).2 _ _ _ _ _ m m'])
theorem both_sides (p : PMF Bool) : (p false).toReal = 1 - (p true).toReal := by
  have := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at this
  have h := congrArg ENNReal.toReal this
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
  linarith
theorem Close.symm {α : Type} {p p' : PMF α} {δ} (h : Close p p' δ) : Close p' p δ := fun f => (abs_sub_comm ..).trans_le (h f)
theorem Close.le {α : Type} {p p' : PMF α} {δ} (h : Close p p' δ) (f : α → PMF Bool) (b) :
    (p.bind f) b ≤ (p'.bind f) b + .ofReal δ := by
  have := abs_le.1 (h f)
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (p.bind f) b), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (p'.bind f) b),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ((abs_nonneg _).trans (h f))]
  refine ENNReal.ofReal_le_ofReal ?_
  cases b
  · rw [both_sides, both_sides]; linarith
  · linarith
theorem bind_add {β : Type} (q : PMF β) {f g : β → PMF Bool} {b c} (u : ∀ a ∈ q.support, f a b ≤ g a b + c) :
    (q.bind f) b ≤ (q.bind g) b + c := by
  simp only [PMF.bind_apply]
  refine (ENNReal.tsum_le_tsum (g := fun a => q a * g a b + q a * c) fun a => ?_).trans_eq
    (by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  by_cases z : q a = 0
  · simp [z]
  · rw [← mul_add]; exact mul_le_mul_right (u a z) _
/-- Laws that lie within δ at each input move a run of n calls by n δ at most. -/
theorem lazy_close {Q : Type} {R : Q → Type} {ν ν' : (c : Q) → PMF (R c)} {δ} (h : ∀ c, Close (ν c) (ν' c) δ) (p : Prog Q R Bool) :
    ∀ (n : ℕ) T b, Asks p n → lazy ν p T b ≤ lazy ν' p T b + n * .ofReal δ := by
  induction p with
  | ret a => exact fun _ _ _ _ => le_self_add
  | draw q k ih => exact fun n T b c => bind_add q fun a m => ih a n T b (c a m)
  | ask z k ih =>
    intro n T b c
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := c.1; omega⟩
    have step : (n : ENNReal) * .ofReal δ + .ofReal δ = ((n + 1 : ℕ) : ENNReal) * .ofReal δ := by push_cast; ring
    cases e : T z <;> simp only [lazy, e]
    · refine (bind_add _ fun v _ => ih v n _ b (c.2 v)).trans ((add_le_add (Close.le (h z) _ b) le_rfl).trans_eq ?_)
      rw [add_assoc, add_comm (ENNReal.ofReal δ), step]
    · exact (ih _ n T b (c.2 _)).trans (add_le_add le_rfl (step ▸ le_self_add))
theorem asks_read {V : PairCall → Type} (read : (c : PairCall) → V (strip c) → c.Ans) (D : Prog PairCall PairCall.Ans Bool) :
    ∀ n, Asks D n → Asks (R := V) (D.via fun c => read c <$> call (strip c)) n := by
  induction D with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n c a m => ih a n (c a m)
  | ask z k ih => exact fun n c => ⟨c.1, fun v => ih _ _ (c.2 _)⟩
theorem only_stripped {V : PairCall → Type} (read : (c : PairCall) → V (strip c) → c.Ans) (D : Prog PairCall PairCall.Ans Bool) :
    Law.Calls (R := V) (fun z => strip z ≠ z) (D.via fun c => read c <$> call (strip c)) 0 := by
  have again (c : PairCall) : strip (strip c) = strip c := by
    rcases c with ⟨k, (⟨_, _, _ | _ | _ | _, _⟩ | _ | _) | (_ | _ | _)⟩ <;> rfl
  induction D with
  | ret a => trivial
  | draw q k ih => exact fun a _ => ih a
  | ask z k ih => exact ⟨by simp [again], fun v => by rw [Nat.zero_sub]; exact ih _⟩
theorem serve_read (F : Primitives E) {V : PairCall → Type} (G : Key → (z : PairCall) → V z)
    (read : (c : PairCall) → V (strip c) → c.Ans) (same : ∀ c k, F.prf k c.2 = read c (G k (strip c)))
    (D : Prog PairCall PairCall.Ans Bool) (K : Party × Party → Key) :
    D.serve (fun c K => (pure (F.prf (K c.1) c.2, K) : Prog Empty Nothing _)) K =
      (D.via fun c => read c <$> call (strip c)).serve (fun z K => (pure (G (K z.1) z, K) : Prog Empty Nothing _)) K := by
  induction D with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih => exact (ih (F.prf (K c.1) c.2)).trans (by rw [same]; rfl)
/-- Against streams on inputs without T and g, the ideal chance moves by advCollision and 2 n δ at most. -/
theorem step_holds (F : Primitives E) (Z : Sizes) (C : Finset Party) (α : Type) (win : Goal (scheme F Z) α) (A : Adversary F Z α)
    (V : PairCall → Type) (ν₀ : (z : PairCall) → PMF (V z)) (read : (c : PairCall) → V (strip c) → c.Ans) {δ : ℝ} {n : ℕ}
    (hν : ∀ c, Close ((ν₀ (strip c)).map (read c)) (PairCall.dist c) δ) (asks : Asks ((toPairPrf F Z C win).run A ()) n) (b : Bool) :
    let D := (toPairPrf F Z C win).run A ()
    (lazy PairCall.dist D (fun _ => none) b).toReal ≤
      (lazy ν₀ (D.via fun c => read c <$> call (strip c)) (fun _ => none) b).toReal + advCollision F Z C A + 2 * n * δ := by
  intro D
  obtain ⟨same, -, sizes, coll⟩ := one_size E F Z C α win A
  have pos : 0 ≤ δ := (abs_nonneg _).trans (hν ((0, 0), .inr (.approvalKey ⟨0, 0, 0, 0⟩)) fun _ => PMF.pure true)
  have o := no_old (C := C) win A
  have one := lazy_close (fun c => Close.symm (hν c)) D n (fun _ => none) b asks
  rw [← same] at o asks
  have h := until_bad strip read _ ν₀ (fun _ => rfl) (fun y : Bool × List (Hashed E) => Collides F y.2) Prod.fst _ [] (fun _ => none) (fun _ => none)
    (leaves_only _ (only_unmap _ _ o) (S := fun y => SameSize y.2 ∨ Collides F y.1.2) (fun y u s t => s.resolve_left fun s => apart _ u s t) [] (by simp) sizes)
    (by simp) (fun _ _ => rfl) (fun _ _ => rfl) b
  have two := lazy_close hν ((fun y => decide (Collides F y.2)) <$> (toPairListed F Z C win).run A ()) n (fun _ => none) true
    (Law.calls_map.2 (Law.calls_map.1 asks))
  rw [same] at h
  have fin (p : PMF Bool) (b) := PMF.apply_ne_top p b
  have top : (n : ENNReal) * .ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have all := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fin _ _, ENNReal.add_ne_top.2 ⟨fin _ _, top⟩⟩, top⟩)
    (one.trans (add_le_add (h.trans (add_le_add le_rfl two)) le_rfl))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _, ENNReal.add_ne_top.2 ⟨fin _ _, top⟩⟩) top,
    ENNReal.toReal_add (fin _ _) (ENNReal.add_ne_top.2 ⟨fin _ _, top⟩), ENNReal.toReal_add (fin _ _) top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos, ENNReal.toReal_natCast] at all
  rw [pairPrf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then,
    bind_pure] at coll
  refine all.trans ?_
  have := add_le_add (add_le_add (le_refl (lazy ν₀ (D.via fun c => read c <$> call (strip c)) (fun _ => none) b).toReal)
    (add_le_add coll (le_refl (n * δ)))) (le_refl (n * δ))
  exact this.trans_eq (by ring)
end OnStreams
open OnStreams in
theorem on_streams : OnStreams := fun E F Z C α win A qH M V ν G read δ caps same hν => by
  have asks := (prf_costs E F Z C α win A qH M caps).1
  refine ⟨?_, asks_read read _ _ asks, only_stripped read _⟩
  have t := step_holds F Z C α win A V ν read hν asks true
  have f := step_holds F Z C α win A V ν read hν asks false
  dsimp only at t f
  rw [both_sides, both_sides] at f
  show |(pairPrf F true).chance (fun _ => (toPairPrf F Z C win).run A ()) -
    (pairPrf F false).chance (fun _ => (toPairPrf F Z C win).run A ())| ≤ _
  generalize (toPairPrf F Z C win).run A () = D at t f ⊢
  have e : (pairPrf F false).chance (fun _ => D) = (lazy PairCall.dist D (fun _ => none) true).toReal := by
    rw [pairPrf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure]
  have real : (pairPrf F true).chance (fun _ => D) = (streamPrf ν G true).chance fun _ => D.via fun c => read c <$> call (strip c) := by
    rw [pairPrf, streamPrf, chance_on, chance_on, play, play]
    simp only [serve_read F G read same]
  have ideal : (streamPrf ν G false).chance (fun _ => D.via fun c => read c <$> call (strip c)) =
      (lazy ν (D.via fun c => read c <$> call (strip c)) (fun _ => none) true).toReal := by
    rw [streamPrf, chance_on, play, Proof.Text.pure_then, Proof.Text.serve_kept (r := call) fun _ => rfl, via_self, Proof.Text.map_then, bind_pure]
  unfold advantage
  rw [e, real, ideal, add_assoc]
  refine (abs_sub_le _ (lazy ν (D.via fun c => read c <$> call (strip c)) (fun _ => none) true).toReal _).trans (add_le_add le_rfl ?_)
  push_cast at t f
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
namespace OnStreams
theorem places_le (T : ℕ) : places T ≤ 81 := by
  unfold places
  cases e : rows.lookup T with
  | none => exact Nat.zero_le _
  | some r => exact (by decide +kernel : ∀ r ∈ rows, r.2.1 ≤ 81) (T, r) (by
      obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 e
      rw [e]; simp)
def Stream : PairCall → Type
  | (_, .inr (.token ..)) => Fin 81 → ZMod 128
  | (_, .inr (.pad ..)) => Response 8
  | c => c.Ans
def law : (z : PairCall) → PMF (Stream z)
  | (_, .inr (.token ..)) => unif (Fin 81 → ZMod 128)
  | (_, .inr (.pad ..)) => unif (Response 8)
  | (_, .inr (.approvalKey _)) => unif Key
  | (_, .inl x) => x.dist
theorem divides (g : Fin 9) : q * 2 ^ g.val ∣ q * 2 ^ (8 : Fin 9).val := mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_of_lt_succ g.2))
def front (T : ℕ) : (Fin 81 → ZMod 128) →+ Token T := ⟨⟨fun v n => v (n.castLE (places_le T)), rfl⟩, fun _ _ => rfl⟩
def cut {m : ℕ} (h : m ∣ q * 2 ^ (8 : Fin 9).val) : Response 8 →+ Vec 5 (ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom.compLeft _
theorem cut_onto {m : ℕ} (h : m ∣ q * 2 ^ (8 : Fin 9).val) : Surjective (cut h) := (ZMod.castHom_surjective h).comp_left
theorem cut_law {m : ℕ} (h : m ∣ q * 2 ^ (8 : Fin 9).val) {_ : Fintype (Vec 5 (ZMod m))} {_ : Nonempty (Vec 5 (ZMod m))} :
    (unif (Response 8)).map (cut h) = unif (Vec 5 (ZMod m)) := by
  convert Graupel.map_unif_onto _ (cut_onto h)
def reading : (c : PairCall) → Stream (strip c) → c.Ans
  | (_, .inr (.token _ _ T _)) => front T
  | (_, .inr (.pad _ _ g _)) => cut (divides g)
  | (_, .inl (.pad _ _ .response _)) => cut (m := 2 ^ 8 * q) (mul_comm q _ ▸ dvd_rfl)
  | (_, .inr (.approvalKey _)) | (_, .inl (.pad _ _ .w _)) | (_, .inl (.pad _ _ .value _)) | (_, .inl (.pad _ _ .lock _))
  | (_, .inl (.gate ..)) | (_, .inl (.coins ..)) => id
set_option maxRecDepth 100000 in
theorem exact_law : ∀ c, (OnStreams.law (strip c)).map (OnStreams.reading c) = PairCall.dist c := by
  rintro ⟨k, (⟨_, _, _ | _ | _ | _, _⟩ | _ | _) | (⟨_, _, T, _⟩ | ⟨_, _, g, _⟩ | _)⟩
  iterate 3 exact PMF.map_id _
  · dsimp only [strip, plain, OnStreams.law, OnStreams.reading, PairCall.dist, PrfInput.dist]
    exact cut_law (m := 2 ^ 8 * q) _
  iterate 2 exact PMF.map_id _
  · exact Graupel.map_unif_onto (front T) fun u => ⟨fun n => if h : n.val < places T then u ⟨n, h⟩ else 0, funext fun n => dif_pos n.2⟩
  · dsimp only [strip, plain, OnStreams.law, OnStreams.reading, PairCall.dist]
    exact cut_law (divides g)
  · exact PMF.map_id _
end OnStreams
theorem streams_met : StreamsMet := ⟨OnStreams.Stream, OnStreams.law, OnStreams.reading, OnStreams.exact_law, fun _ _ _ _ _ => by rfl⟩
namespace OnStreams
theorem bind_unif {A : Type} [Fintype A] [Nonempty A] (f : A → PMF Bool) :
    (((unif A).bind f) true).toReal = (∑ a, (f a true).toReal) / Fintype.card A := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by simp [PMF.uniformOfFintype_apply, div_eq_inv_mul]
/-- A large uniform value can be read to a nearly uniform value of a smaller type. -/
theorem read_down (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {K : ℕ} (pos : 0 < K)
    (h : Fintype.card B * K ≤ Fintype.card A) : ∃ r : A → B, Close ((unif A).map r) (unif B) (1 / K) := by
  obtain ⟨d⟩ := ‹Nonempty B›
  have m0 : 0 < Fintype.card B := Fintype.card_pos
  obtain ⟨e⟩ : Nonempty (A ≃ (B × Fin (Fintype.card A / Fintype.card B)) ⊕ Fin (Fintype.card A % Fintype.card B)) :=
    Fintype.card_eq.1 (by simp [Nat.div_add_mod])
  refine ⟨fun a => (e a).elim Prod.fst fun _ => d, fun f => ?_⟩
  rw [PMF.bind_map, bind_unif, bind_unif]
  simp only [comp_apply]
  rw [Fintype.sum_equiv e _ (fun y => (f (y.elim Prod.fst fun _ => d) true).toReal) fun _ => rfl,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have one (b) : (f b true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have S0 : 0 ≤ ∑ b, (f b true).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have S1 : ∑ b, (f b true).toReal ≤ Fintype.card B := (Finset.sum_le_card_nsmul _ _ 1 fun b _ => one b).trans_eq (by simp)
  have x0 : 0 ≤ (f d true).toReal := ENNReal.toReal_nonneg
  have x1 := one d
  have split : (Fintype.card A : ℝ) = Fintype.card B * (Fintype.card A / Fintype.card B : ℕ) + (Fintype.card A % Fintype.card B : ℕ) := by
    exact_mod_cast (Nat.div_add_mod ..).symm
  have small : ((Fintype.card A % Fintype.card B : ℕ) : ℝ) * K ≤ Fintype.card A := by
    exact_mod_cast (Nat.mul_le_mul_right K (Nat.mod_lt _ m0).le).trans h
  have N0 : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have M0 : (0 : ℝ) < Fintype.card B := by exact_mod_cast m0
  have K0 : (0 : ℝ) < K := by exact_mod_cast pos
  generalize (∑ b, (f b true).toReal) = S at *
  generalize (f d true).toReal = x at *
  have s0 : (0 : ℝ) ≤ (Fintype.card A % Fintype.card B : ℕ) := Nat.cast_nonneg _
  generalize ((Fintype.card A % Fintype.card B : ℕ) : ℝ) = s at *
  generalize ((Fintype.card A / Fintype.card B : ℕ) : ℝ) = k at *
  generalize (Fintype.card A : ℝ) = N at *
  generalize (Fintype.card B : ℝ) = m at *
  have gap : (k * S + s * x) / N - S / m = s / N * (x - S / m) := by
    field_simp
    rw [split]; ring
  have u : |x - S / m| ≤ 1 := abs_le.2 ⟨by have := (div_le_one M0).2 S1; linarith, by have := div_nonneg S0 M0.le; linarith⟩
  rw [gap, abs_mul, abs_of_nonneg (div_nonneg s0 N0.le)]
  exact (mul_le_of_le_one_right (div_nonneg s0 N0.le) u).trans ((div_le_div_iff₀ N0 K0).2 (by linarith))
/-- The law of each answer is uniform on a finite type, whose size the stripped input bounds. -/
theorem sized (z : PairCall) : ∃ n : ℕ, ∀ c, strip c = z → ∃ (_ : Fintype c.Ans) (_ : Nonempty c.Ans),
    PairCall.dist c = unif c.Ans ∧ Fintype.card c.Ans ≤ n := by
  have fin (c : PairCall) : ∃ (_ : Fintype c.Ans) (_ : Nonempty c.Ans), PairCall.dist c = unif c.Ans := by
    rcases c with ⟨k, (⟨_, _, _ | _ | _ | _, _⟩ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _, _⟩) | (_ | _ | _)⟩ <;>
      exact ⟨_, ⟨(PairCall.dist _).support_nonempty.some⟩, rfl⟩
  have onto (c : PairCall) : Surjective (OnStreams.reading c) := fun y => by
    obtain ⟨_, _, e⟩ := fin c
    have : y ∈ ((OnStreams.law (strip c)).map (OnStreams.reading c)).support := by
      rw [exact_law c, e]; exact PMF.mem_support_uniformOfFintype y
    exact let ⟨v, _, u⟩ := (PMF.mem_support_map_iff ..).1 this; ⟨v, u⟩
  have : Finite (OnStreams.Stream z) := by
    obtain ⟨_, _, -⟩ := fin z
    rcases z with ⟨k, x | (_ | _ | _)⟩
    exacts [Finite.of_fintype (PairCall.Ans (k, .inl x)), inferInstanceAs (Finite (Fin 81 → ZMod 128)), inferInstanceAs (Finite (Response 8)),
      inferInstanceAs (Finite Key)]
  refine ⟨Nat.card (OnStreams.Stream z), ?_⟩
  rintro c rfl
  obtain ⟨a, b, e⟩ := fin c
  exact ⟨a, b, e, Nat.card_eq_fintype_card (α := c.Ans) ▸ Nat.card_le_card_of_surjective _ (onto c)⟩
end OnStreams
set_option exponentiation.threshold 500 in
open OnStreams in
theorem bytes_met : BytesMet := by
  choose n hn using sized
  have each (c : PairCall) : ∃ r : (Fin (n (strip c) + 50) → Fin 256) → c.Ans,
      Close ((unif _).map r) (PairCall.dist c) (1 / 2 ^ 400) := by
    obtain ⟨_, _, e, le⟩ := hn _ c rfl
    obtain ⟨r, h⟩ := read_down (Fin (n (strip c) + 50) → Fin 256) c.Ans (K := 2 ^ 400) (by positivity) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, show 256 ^ 50 = 2 ^ 400 by decide +kernel]
      exact Nat.mul_le_mul_right _ (le.trans (Nat.lt_pow_self (by norm_num)).le))
    exact ⟨r, by rw [e]; exact_mod_cast h⟩
  choose r hr using each
  exact ⟨fun z => n z + 50, r, hr⟩
end Graupel.Turns.Whole
