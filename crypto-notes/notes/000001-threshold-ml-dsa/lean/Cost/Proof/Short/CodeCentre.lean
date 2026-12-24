import Cost.Proof.Short.CodeHint
/-! # The centre, as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
namespace Cost.Short
open Classical Common Common.Ladder ShortLived Val Cost.Mldsa Cost.Ladder Finset
open Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b m m' n : ℕ}

/-! ## The integer square root, bit by bit -/
def nextBit (x i r : ℕ) : ℕ := if (r + 2 ^ (799 - i)) ^ 2 ≤ x then r + 2 ^ (799 - i) else r
theorem nextBit_made : Made 150 fun k => ∀ E (x i r : ℕ) w, sized 1601 x w → i < 800 → sized 801 r (num r) →
    Ev E (pair (pair w (num i)) (num r)) (nextBit x i r) (sized 900) k 660000 :=
  ⟨_, fun E x i r w p hi p' => by
    have : Has _ x w := ⟨p⟩; have : Has (sized 801) r (num r) := ⟨p'⟩
    have : Has (sized 11) i (num i) := ⟨sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩⟩
    have : Ev E (pair (pair w (num i)) (num r)) (799 - i) (upto 799) _ _ := Ev.upto inferInstance (Nat.sub_le ..)
    exact Ev.mono (r := sized _) (by unfold nextBit; infer_instance) (fun _ => sized_up (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem sqrt_made : Made 200 fun k => ∀ E (x : ℕ) w, sized 1601 x w → Ev E w x.sqrt (sized 801) k 530000000 := by
  refine ⟨upTo 800 (.num 0) nextBit_made.code, fun E x w p => ?_, Sized.out.trans (by decide +kernel)⟩
  have hx : x < 2 ^ 1600 := Nat.size_le.1 (by have := (sized_num.1 p).2; omega)
  have small {r : ℕ} (h : r ^ 2 ≤ x) : sized 801 r (num r) := sized_num.2 ⟨rfl, Nat.succ_le_succ (Nat.size_le.2
    (lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [← pow_mul]; exact h.trans_lt hx)))⟩
  refine (Ev.upTo (n := 800) (x := (0 : ℕ)) (m := 660000) (fun i s => ∃ r, s = num r ∧ r ^ 2 ≤ x ∧ x < (r + 2 ^ (800 - i)) ^ 2) (ev_num 0 1)
    (fun _ u => ⟨0, u.1, by simp, by rw [zero_add, ← pow_mul]; exact hx⟩) (fun i hi s h => ?_) fun s h => ?_).le (by decide +kernel)
  · obtain ⟨r, rfl, h1, h2⟩ := h
    refine (nextBit_made.spec E x i r w p hi (small h1)).as fun _ u => ⟨_, u.1, ?_⟩
    have e : 800 - (i + 1) = 799 - i := by omega
    have e' : 2 ^ (800 - i) = 2 ^ (799 - i) + 2 ^ (799 - i) := by rw [show 800 - i = 799 - i + 1 by omega, pow_succ]; omega
    rw [e, nextBit]; split_ifs with h
    · exact ⟨h, by rwa [add_assoc, ← e']⟩
    · exact ⟨h1, not_le.1 h⟩
  · obtain ⟨r, rfl, h1, h2⟩ := h
    rw [← (Nat.eq_sqrt' (a := r) (n := x)).2 ⟨h1, by simpa using h2⟩]; exact small h1

/-! ## Sums against a table of the basis -/
def idx (k j : Fin 256) : Fin 512 := ⟨k * (2 * j + 1) % 512, Nat.mod_lt _ (by decide)⟩
instance {k j : Fin 256} [h : Ev E v (k.val * (2 * j.val + 1) % 512) (sized a) c m] : Ev E v (idx k j) (sized a) c m := h.fin rfl
abbrev casRep : Rep (Fin 512 → ℤ) := table (sized 518)
def forthBy (T : Fin 512 → ℤ) (z : Fin 256 → ℤ) : Fin 256 → ℤ := fun j => ∑ k, z k * T (idx k j)
def homeBy (T : Fin 512 → ℤ) (z : Fin 256 → ℤ) : Fin 256 → ℤ := fun k => asIs ((∑ j, z j * T (idx k j)) / 2 ^ 778)
theorem forth_made : Made 600 fun k => ∀ E T z u w, casRep T u → table (sized 100) z w →
    Ev E (pair u w) (forthBy T z) (table (sized 630)) k 4500000000 :=
  ⟨_, fun E T z u w p p' => have : Has _ T u := ⟨p⟩; have : Has _ z w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold forthBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance : Ev E v ((2 : ℤ) ^ 778) (sized 783) (.pair (.num 0) (.num (2 ^ 778))) 783 :=
  ((ev_int (2 ^ 778)).as (e' := (2 : ℤ) ^ 778) (r' := sized 783) fun _ u => ⟨u.1.trans (by norm_cast), u.2.trans (by decide +kernel)⟩).le (by decide +kernel)
instance : Ev E v ((2 : ℤ) ^ 514) (sized 519) (.pair (.num 0) (.num (2 ^ 514))) 519 :=
  ((ev_int (2 ^ 514)).as (e' := (2 : ℤ) ^ 514) (r' := sized 519) fun _ u => ⟨u.1.trans (by norm_cast), u.2.trans (by decide +kernel)⟩).le (by decide +kernel)
theorem home_made : Made 1600 fun k => ∀ E T z u w, casRep T u → table (sized 1160) z w →
    Ev E (pair u w) (homeBy T z) (table (sized 1800)) k 43000000000 :=
  ⟨_, fun E T z u w p p' => have : Has _ T u := ⟨p⟩; have : Has _ z w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold homeBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def mixed (f : Fin 256 → ℤ) (d ρ : Fin 256 → ℕ) (X : Fin 256 → ℤ) : Fin 256 → ℤ := fun j => f j * 2 ^ 514 / d j + ρ j * X j
theorem mixed_made : Made 1200 fun k => ∀ E f d ρ X w,
    both (table (sized 630)) (both (table (sized 638)) (both (table (sized 801)) (table (sized 40)))) (f, d, ρ, X) w →
    Ev E w (mixed f d ρ X) (table (sized 1160)) k 420000000 :=
  ⟨_, fun E f d ρ X w p => Ev.le (Ev.once (x := (f, d, ρ, X)) (f := fun y => mixed y.1 y.2.1 y.2.2.1 y.2.2.2) (r' := table (sized 1160)) (ev_id p)
    fun y => Ev.mono (r := table (sized _)) (by unfold mixed; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) le_rfl)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## Eigenvalues and roots -/
def denBy (r : ℕ) (g : Fin 256 → ℤ) : Fin 256 → ℕ := fun j => (r + g j).toNat
theorem den_made : Made 300 fun k => ∀ E r g u w, sized 542 r u → table (sized 630) g w →
    Ev E (pair u w) (denBy r g) (table (sized 638)) k 3800000 :=
  ⟨_, fun E r g u w p p' => have : Has _ r u := ⟨p⟩; have : Has _ g w := ⟨p'⟩
    Ev.mono (r := table (sized _)) (by unfold denBy; infer_instance) (fun _ y i => sized_up (by decide +kernel) (y i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def rootBy (Y A d : ℕ) : ℕ := Nat.sqrt ((Y * 2 ^ 512 / d - A) * 2 ^ 512)
theorem root_made : Made 1320 fun k => ∀ E (Y A d : ℕ) w, both (sized 542) (both (sized 542) (sized 638)) (Y, A, d) w →
    Ev E w (rootBy Y A d) (sized 801) k 531600000 :=
  ⟨_, fun E Y A d w p => Ev.le (Ev.comp (Ev.once (x := (Y, A, d)) (f := fun y => (y.1 * 2 ^ 512 / y.2.2 - y.2.1) * 2 ^ 512) (r' := sized 1601) (ev_id p)
    fun y => Ev.mono (r := sized _) inferInstance (fun _ => sized_up (by decide +kernel)) le_rfl) fun x q => sqrt_made.spec E _ x q)
    (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {Y A d s} [g : Ev E v (Y, A, d) s c m] [e : Sub s (both (sized 542) (both (sized 542) (sized 638)))] :
    Ev E v (rootBy Y A d) (sized 801) (.comp root_made.code c) (m + 531600000 + 1) := g.use e (root_made.spec E Y A d)
def rootsBy (Y A : ℕ) (d : Fin 256 → ℕ) : Fin 256 → ℕ := fun j => asIs (rootBy Y A (d j))
theorem roots_made : Made 1400 fun k => ∀ E Y A d w, both (sized 542) (both (sized 542) (table (sized 638))) (Y, A, d) w →
    Ev E w (rootsBy Y A d) (table (sized 801)) k 136100000000 :=
  ⟨_, fun E Y A d w p => Ev.le (Ev.once (x := (Y, A, d)) (f := fun y => rootsBy y.1 y.2.1 y.2.2) (r' := table (sized 801)) (ev_id p)
    fun y => by unfold rootsBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

/-! ## One polynomial, and all of a part -/
instance {T z s s'} [g : Ev E v T s c m] [e : Sub s casRep] [g' : Ev E v z s' c' m'] [e' : Sub s' (table (sized 100))] :
    Ev E v (forthBy T z) (table (sized 630)) (.comp forth_made.code (.pair c c')) (m + m' + 1 + 4500000000 + 1) :=
  g.via g' fun u w p p' => forth_made.spec E T z u w (e.out _ _ p) (e'.out _ _ p')
instance {T z s s'} [g : Ev E v T s c m] [e : Sub s casRep] [g' : Ev E v z s' c' m'] [e' : Sub s' (table (sized 1160))] :
    Ev E v (homeBy T z) (table (sized 1800)) (.comp home_made.code (.pair c c')) (m + m' + 1 + 43000000000 + 1) :=
  g.via g' fun u w p p' => home_made.spec E T z u w (e.out _ _ p) (e'.out _ _ p')
instance {f d ρ X s} [g : Ev E v (f, d, ρ, X) s c m]
    [e : Sub s (both (table (sized 630)) (both (table (sized 638)) (both (table (sized 801)) (table (sized 40)))))] :
    Ev E v (mixed f d ρ X) (table (sized 1160)) (.comp mixed_made.code c) (m + 420000000 + 1) := g.use e (mixed_made.spec E f d ρ X)
/-- The basis, the sums and their roots. -/
abbrev Spectrum := (Fin 512 → ℤ) × (Fin 256 → ℕ) × (Fin 256 → ℕ)
abbrev spectrum : Rep Spectrum := both casRep (both (table (sized 638)) (table (sized 801)))
def polyBy (S : Spectrum) (z X : Fin 256 → ℤ) : Fin 256 → ℤ := homeBy S.1 (mixed (forthBy S.1 z) S.2.1 S.2.2 X)
theorem poly_made : Made 3500 fun k => ∀ E S z X w, both spectrum (both (table (sized 100)) (table (sized 40))) (S, z, X) w →
    Ev E w (polyBy S z X) (table (sized 1800)) k 47921000000 :=
  ⟨_, fun E S z X w p => Ev.le (Ev.once (x := (S, z, X)) (f := fun y => polyBy y.1 y.2.1 y.2.2) (r' := table (sized 1800)) (ev_id p)
    fun y => by unfold polyBy; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance {S z X s} [g : Ev E v (S, z, X) s c m] [e : Sub s (both spectrum (both (table (sized 100)) (table (sized 40))))] :
    Ev E v (polyBy S z X) (table (sized 1800)) (.comp poly_made.code c) (m + 47921000000 + 1) := g.use e (poly_made.spec E S z X)
def polysBy (S : Spectrum) (z X : Vec n ℤ) (j : Fin n) : Fin 256 → ℤ :=
  polyBy S (fun k => z (finProdFinEquiv (j, k))) fun k => X (finProdFinEquiv (j, k))
def flat (P : Fin n → Fin 256 → ℤ) : Vec n ℤ := fun i => P i.divNat i.modNat
theorem centres_made : ∀ n ∈ [5, 6], Made 4000 fun k => ∀ E S (z X : Vec n ℤ) w,
    both spectrum (both (table (sized 100)) (table (sized 40))) (S, z, X) w →
    Ev E w (flat (polysBy S z X)) (table (sized 1800)) k 287600000000 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  constructor <;> exact ⟨_, fun E S z X w p => Ev.le (Ev.once (f := flat) (r' := table (sized 1800))
    (Ev.once (x := (S, z, X)) (f := fun y j => polysBy y.1 y.2.1 y.2.2 j) (r' := table (table (sized 1800))) (ev_id p)
      fun y => by unfold polysBy; infer_instance) fun y => by unfold flat; infer_instance) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end Cost.Short
