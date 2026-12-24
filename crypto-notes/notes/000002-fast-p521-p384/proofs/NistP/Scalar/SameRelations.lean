import NistP.Scalar.ScheduleSound
import NistP.Spec.Curve

/-!
# Two schedules that exclude the same relations

A schedule file and the layout that a proof of code checks can differ in the order of the steps, in signs and in the
base point.  They have an exceptional step for the same strings of signs if every relation that one of them excludes
is, as a function of the signs, a multiple of a relation that the other excludes or of the base point.
`sameRelations` tests this, and that the results are proportional.
-/
namespace NistP.Sched

section
variable {A : Type*} [Add A] [Neg A] [Zero A] [SMul ℤ A]

/-- The points that must not vanish, step by step. -/
def guards (T : ℕ → ℕ → A) (x : ℕ) (env : List A) : List Step → List A
  | [] => []
  | s :: ss => (s.forbid.map (Lin.eval env) ++ if s.mayVanish then [] else [s.eval T x env]) ++
      guards T x (env ++ [s.eval T x env]) ss

theorem safe_iff_guards {T : ℕ → ℕ → A} {x : ℕ} : ∀ (ss : List Step) (env : List A),
    Safe T x env ss ↔ ∀ g ∈ guards T x env ss, g ≠ 0
  | [], _ => by simp [Safe, guards]
  | s :: ss, env => by
    rw [Safe, guards, safe_iff_guards ss, Step.Ok]
    cases s.mayVanish <;> simp [or_imp, forall_and, and_assoc]

/-- The point that relation `i` keeps from vanishing; past the last relation, the base point. -/
def Schedule.relation (S : Schedule) (i : ℕ) (H : A) (T : ℕ → ℕ → A) (x : ℕ) : A :=
  (guards T x [] S.steps).getD i H
end

variable (C : Curve) (w : ℕ) (S S' : Schedule)

/-- `a f = b g` for all strings of `w` signs and right tables, with factors that `n` does not divide. -/
def Proportional (f g : C.Point → (ℕ → ℕ → C.Point) → ℕ → C.Point) : Prop :=
  ∃ a b : ℤ, ¬ (C.n : ℤ) ∣ a ∧ ¬ (C.n : ℤ) ∣ b ∧
    ∀ H T T', S.TablesOk H T → S'.TablesOk H T' → ∀ x < 2 ^ w, a • f H T x = b • g H T' x

/-- The results are proportional, and every relation of one schedule is proportional to a relation of the other or
to the base point. -/
structure SameRelations : Prop where
  result : Proportional C w S S' (fun _ => S.result) fun _ => S'.result
  left : ∀ i, ∃ j, Proportional C w S S' (S.relation i) (S'.relation j)
  right : ∀ j, ∃ i, Proportional C w S' S (S'.relation j) (S.relation i)

variable {C w S S'}

theorem safe_of_within (h : ∀ i, ∃ j, Proportional C w S S' (S.relation i) (S'.relation j)) {H : C.Point}
    (hH : H ≠ 0) {T T'} (hT : S.TablesOk H T) (hT' : S'.TablesOk H T') {x : ℕ} (hx : x < 2 ^ w)
    (hs : S'.Safe T' x) : S.Safe T x := by
  rw [Schedule.Safe, safe_iff_guards] at *
  intro g hg e
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨j, a, b, -, hb, h⟩ := h i
  have h := h H T T' hT hT' x hx
  have : S'.relation j H T' x ≠ 0 := by
    rw [Schedule.relation, List.getD_eq_getElem?_getD]
    cases e' : (guards T' x [] S'.steps)[j]? with
    | none => exact hH
    | some v => exact hs v (List.mem_of_getElem? e')
  rw [Schedule.relation, List.getD_eq_getElem _ _ hi, e, zsmul_zero] at h
  exact hb ((C.zsmul_eq_zero_iff this _).1 h.symm)

/-- STATUS: Schedules with the same relations have an exceptional step for the same strings of signs. -/
theorem SameRelations.safe_iff (h : SameRelations C w S S') {H : C.Point} (hH : H ≠ 0) {T T'}
    (hT : S.TablesOk H T) (hT' : S'.TablesOk H T') {x : ℕ} (hx : x < 2 ^ w) : S.Safe T x ↔ S'.Safe T' x :=
  ⟨safe_of_within h.right hH hT' hT hx, safe_of_within h.left hH hT hT' hx⟩

/-! ## The test -/

/-- The forms of the relations, and those of the registers. -/
def guardForms (R : Range) (tables : List Table) :
    List Step → List (Form × Bool) → ℕ → Option (List Form × List (Form × Bool) × ℕ)
  | [], env, len => some ([], env, len)
  | s :: ss, env, len =>
    match s.form R tables env len with
    | none => none
    | some f => f.force fun f => forceNat (len + 1) fun len' =>
      (guardForms R tables ss ((f, false) :: env) len').map fun r =>
        ((s.forbid.map (Lin.form env len) ++ if s.mayVanish then [] else [f]) ++ r.1, r.2)

/-- A form with its values at two strings of signs, which serve to find a partner and the factors. -/
def Form.sampled (n : ℕ) (f : Form) : Form × ℤ × ℤ :=
  f.force fun f => forceInt (f.eval (n / 3)) fun u => forceInt (f.eval (n / 7)) fun v => (f, u, v)

def partners (n w : ℕ) (f g : Form × ℤ × ℤ) : Bool :=
  (f.2.1 * g.2.2 - f.2.2 * g.2.1) % n == 0 &&
    let d : ℤ := Int.gcd f.2.1 g.2.1
    let a := g.2.1 / d
    let b := f.2.1 / d
    a % n != 0 && (b % n != 0 && (f.1.addMul a (g.1.addMul (-b) .zero)).allDvd n w)

def within (n w : ℕ) (fs gs : List (Form × ℤ × ℤ)) : Bool :=
  fs.all fun f => ((⟨1, []⟩, 1, 1) :: gs).any (partners n w f)

def sameRelations (n w : ℕ) (S S' : Schedule) : Bool :=
  let R : Range := ⟨0, 2 ^ w - 1, w⟩
  match guardForms R S.tables S.steps [] 0, guardForms R S'.tables S'.steps [] 0 with
  | some (fs, env, len), some (gs, env', len') =>
    let fs := fs.map (Form.sampled n)
    let gs := gs.map (Form.sampled n)
    partners n w ((reg env len S.out).1.sampled n) ((reg env' len' S'.out).1.sampled n) &&
      (within n w fs gs && within n w gs fs)
  | _, _ => false

theorem guardForms_spec {A : Type*} [AddCommGroup A] {H : A} {R : Range} {x : ℕ} (hx : R.Mem x)
    {T : ℕ → ℕ → A} (hT : S.TablesOk H T) : ∀ (ss : List Step) {env len pts fs env' len'},
      Inv H x env len pts [x] → guardForms R S.tables ss env len = some (fs, env', len') →
      guards T x pts ss = fs.map (·.eval x • H) ∧ Inv H x env' len' (run T x pts ss) [x]
  | [], _, _, _, _, _, _, h, e => by cases e; exact ⟨rfl, h⟩
  | s :: ss, env, len, pts, fs, env', len', h, e => by
    rw [guardForms] at e
    split at e
    · cases e
    rename_i f hf
    simp only [Form.force_eq, forceNat_eq, Option.map_eq_some_iff] at e
    obtain ⟨⟨gs, r⟩, e, e'⟩ := e
    cases e'
    have hv := h.step hx hT hf
    obtain ⟨h1, h2⟩ := guardForms_spec hx hT ss (h.snoc (b := false) hv id (by simp)) e
    refine ⟨?_, h2⟩
    rw [guards, h1, List.map_append, List.map_append, List.map_map]
    congr 2
    · exact List.map_congr_left fun l _ => h.lin l
    · cases s.mayVanish <;> simp [hv]

theorem partners_spec {n : ℕ} {f g : Form × ℤ × ℤ} (h : partners n w f g = true) :
    ∃ a b : ℤ, ¬ (n : ℤ) ∣ a ∧ ¬ (n : ℤ) ∣ b ∧ ∀ x, (n : ℤ) ∣ a * f.1.eval x - b * g.1.eval x := by
  simp only [partners, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨_, _, fun e => h.2.1 (Int.emod_eq_zero_of_dvd e), fun e => h.2.2.1 (Int.emod_eq_zero_of_dvd e),
    fun x => ?_⟩
  have := Form.allDvd_sound h.2.2.2 x
  simp only [Form.eval_addMul, Form.eval_zero] at this
  convert this using 1; ring

theorem smul_eq_of_dvd (H : C.Point) {a b u v : ℤ} (h : (C.n : ℤ) ∣ a * u - b * v) : a • u • H = b • v • H := by
  rw [smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul]
  by_cases e : H = 0
  · simp [e]
  · exact (C.zsmul_eq_zero_iff e _).2 h

theorem full_mem {x : ℕ} (hx : x < 2 ^ w) : Range.Mem ⟨0, 2 ^ w - 1, w⟩ x :=
  ⟨by simp [Range.ok, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) one_pos)],
    Nat.zero_le _, Nat.le_sub_one_of_lt hx⟩

theorem inv_nil {A : Type*} [AddCommGroup A] (H : A) (x : ℕ) : Inv H x [] 0 [] [x] :=
  ⟨rfl, rfl, by simp [reg], by simp⟩

theorem within_sound {fs gs env len env' len'}
    (e : guardForms ⟨0, 2 ^ w - 1, w⟩ S.tables S.steps [] 0 = some (fs, env, len))
    (e' : guardForms ⟨0, 2 ^ w - 1, w⟩ S'.tables S'.steps [] 0 = some (gs, env', len'))
    (h : within C.n w (fs.map (Form.sampled C.n)) (gs.map (Form.sampled C.n)) = true) (i : ℕ) :
    ∃ j, Proportional C w S S' (S.relation i) (S'.relation j) := by
  have rel : ∀ {S : Schedule} {fs env len}, guardForms ⟨0, 2 ^ w - 1, w⟩ S.tables S.steps [] 0 = some (fs, env, len) →
      ∀ (H : C.Point) T, S.TablesOk H T → ∀ x < 2 ^ w, ∀ i,
        S.relation i H T x = (fs.getD i ⟨1, []⟩).eval x • H := by
    intro S fs env len e H T hT x hx i
    rw [Schedule.relation, (guardForms_spec (full_mem hx) hT _ (inv_nil H x) e).1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases fs[i]? <;> simp [Form.eval, Groups.eval]
  have key : ∃ j, ∃ a b : ℤ, ¬ (C.n : ℤ) ∣ a ∧ ¬ (C.n : ℤ) ∣ b ∧
      ∀ x, (C.n : ℤ) ∣ a * (fs.getD i ⟨1, []⟩).eval x - b * (gs.getD j ⟨1, []⟩).eval x := by
    have one : ¬ (C.n : ℤ) ∣ 1 := fun h => C.n_prime.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by omega) h)
    by_cases hi : i < fs.length
    · obtain ⟨g, hg, hp⟩ := List.any_eq_true.1
        (List.all_eq_true.1 h _ (List.mem_map_of_mem (List.getElem_mem hi)))
      have hp := partners_spec hp
      rw [List.getD_eq_getElem _ _ hi]
      rcases List.mem_cons.1 hg with rfl | hg
      · exact ⟨gs.length, by simpa [Form.sampled] using hp⟩
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
        exact ⟨j, by rw [List.getD_eq_getElem _ _ hj]; simpa [Form.sampled] using hp⟩
    · exact ⟨gs.length, 1, 1, one, one, fun x => by
        rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ le_rfl]; simp⟩
  obtain ⟨j, a, b, ha, hb, key⟩ := key
  exact ⟨j, a, b, ha, hb, fun H T T' hT hT' x hx => by
    rw [rel e H T hT x hx, rel e' H T' hT' x hx]; exact smul_eq_of_dvd H (key x)⟩

/-- STATUS: If the test accepts two schedules, their results are proportional and they exclude the same relations,
as functions of `w` signs and up to factors prime to the group order. -/
theorem sameRelations_sound (h : sameRelations C.n w S S' = true) : SameRelations C w S S' := by
  unfold sameRelations at h
  simp only at h
  split at h
  swap
  · cases h
  rename_i fs env len gs env' len' e e'
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, within_sound e e' h.2.1, within_sound e' e h.2.2⟩
  obtain ⟨a, b, ha, hb, key⟩ := partners_spec h.1
  refine ⟨a, b, ha, hb, fun H T T' hT hT' x hx => ?_⟩
  simp only [Schedule.result]
  rw [(guardForms_spec (full_mem hx) hT _ (inv_nil H x) e).2.val,
    (guardForms_spec (full_mem hx) hT' _ (inv_nil H x) e').2.val]
  exact smul_eq_of_dvd H (by simpa [Form.sampled] using key x)

/-- The layout that a checker emits from code has the relations of the schedule `S`. -/
def Emits (C : Curve) (w : ℕ) (o : Option Schedule) (S : Schedule) : Prop :=
  ∃ S', o = some S' ∧ SameRelations C w S' S

theorem emits_of {o : Option Schedule} (h : o.any (sameRelations C.n w · S) = true) : Emits C w o S := by
  cases o with
  | none => cases h
  | some S' => exact ⟨S', rfl, sameRelations_sound h⟩

/-! Four points added in another order of the same pairs, in other pairs, and with a sum left unguarded. -/
private def four (ss : List Step) : Schedule :=
  ⟨[⟨1, []⟩, ⟨2, []⟩, ⟨4, []⟩, ⟨8, []⟩], (List.range 4).map (fun i => .look i (.bit i) []) ++ ss, 6⟩
example : sameRelations 1009 4 (four [.add 0 1, .add 2 3, .add 4 5]) (four [.add 3 2, .add 1 0, .add 4 5]) = true := by
  decide +kernel
example : sameRelations 1009 4 (four [.add 0 1, .add 2 3, .add 4 5]) (four [.add 0 2, .add 1 3, .add 4 5]) = false := by
  decide +kernel
example : sameRelations 1009 4 (four [.add 0 1, .add 2 3, .add 4 5])
    (four [.add 0 1, .lin [(1, 2), (1, 3)] [], .add 4 5]) = false := by decide +kernel

/-! The result counts up to a factor only: its double is accepted, a partial sum is not. -/
example : sameRelations 1009 4 (four [.add 0 1, .add 2 3, .add 4 5])
    { four [.add 0 1, .add 2 3, .add 4 5, .dbl 6] with out := 7 } = true := by decide +kernel
example : sameRelations 1009 4 (four [.add 0 1, .add 2 3, .add 4 5])
    { four [.add 0 1, .add 2 3, .add 4 5] with out := 5 } = false := by decide +kernel

end NistP.Sched
