import Refine.MoulinMajorityFull.Proof.PackedCheckView
open Moulin MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset Moulin.Proof MoulinMajority

structure Run where (x : List Kp) (y : List Fp) (rest z : Kp) (mixes : ℕ → Kp) (mixed : ℕ) (unit : Kp) (claims : ℕ)
def Run.init : Run := ⟨[], [], 0, 0, 0, 0, 0, 0⟩

def Run.step (k c : ℕ) (r : Kp) (f : ℕ → Kp) (q : Run) (y : Cl) : Run :=
  let w := r ^ (q.claims + 1)
  let u := if q.mixed % c = 0 then w else q.unit
  { x := q.x ++ y.pairs.map fun p => p.1 • w
    y := q.y ++ y.pairs.map (·.2)
    rest := q.rest + y.add • w
    z := q.z + w * ∑ s ∈ range k, y.z s • f s
    mixes := if y.kind = .mixed then Function.update q.mixes (q.mixed % c) (q.mixes (q.mixed % c) - y.out • u) else q.mixes
    mixed := if y.kind = .mixed then q.mixed + 1 else q.mixed
    unit := if y.kind = .mixed then u else q.unit
    claims := q.claims + 1 }

def Run.of (k c : ℕ) (r σ : Kp) (V : View) : Run := (V.flat k).foldl (Run.step k c r fun s => σ ^ (s + 1)) Run.init

variable {k c : ℕ} {r : Kp} {f : ℕ → Kp}

theorem fold_claims (L : List Cl) (q : Run) : (L.foldl (Run.step k c r f) q).claims = q.claims + L.length := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih]; simp [Run.step]; omega

theorem fold_x (L : List Cl) (q : Run) : (L.foldl (Run.step k c r f) q).x =
    q.x ++ (L.zipIdx q.claims).flatMap fun y => y.1.pairs.map fun p => p.1 • r ^ (y.2 + 1) := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih]; simp [Run.step]

theorem fold_y (L : List Cl) (q : Run) : (L.foldl (Run.step k c r f) q).y = q.y ++ L.flatMap fun y => y.pairs.map (·.2) := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih]; simp [Run.step]

theorem fold_rest (L : List Cl) (q : Run) : (L.foldl (Run.step k c r f) q).rest =
    q.rest + ((L.zipIdx q.claims).map fun y => y.1.add • r ^ (y.2 + 1)).sum := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih]; simp [Run.step, add_assoc]

theorem fold_z (L : List Cl) (q : Run) : (L.foldl (Run.step k c r f) q).z =
    q.z + ((L.zipIdx q.claims).map fun y => r ^ (y.2 + 1) * ∑ s ∈ range k, y.1.z s • f s).sum := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih => rw [List.foldl_cons, ih]; simp [Run.step, add_assoc]

theorem fold_plain (L : List Cl) (hL : ∀ y ∈ L, y.kind ≠ .mixed) (q : Run) :
    (L.foldl (Run.step k c r f) q).mixes = q.mixes ∧ (L.foldl (Run.step k c r f) q).mixed = q.mixed ∧
      (L.foldl (Run.step k c r f) q).unit = q.unit := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (Run.step k c r f q a)
    have ha := hL a List.mem_cons_self
    have e1 : (Run.step k c r f q a).mixes = q.mixes := by simp [Run.step, ha]
    have e2 : (Run.step k c r f q a).mixed = q.mixed := by simp [Run.step, ha]
    have e3 : (Run.step k c r f q a).unit = q.unit := by simp [Run.step, ha]
    exact ⟨h1.trans e1, h2.trans e2, h3.trans e3⟩

def mixPart (c b n : ℕ) (r : Kp) (out : ℕ → Fp) (i : ℕ) : Kp :=
  -∑ m ∈ (range n).filter (· % c = i), out m • r ^ (b + c * (m / c) + 1)

theorem mixPart_succ (c b n : ℕ) (r : Kp) (out : ℕ → Fp) (i : ℕ) :
    mixPart c b (n + 1) r out i = mixPart c b n r out i - if n % c = i then out n • r ^ (b + c * (n / c) + 1) else 0 := by
  unfold mixPart
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp)]; abel
  · simp

theorem unit_eq (hc : 0 < c) {b n : ℕ} {u : Kp} (hu : 0 < n → u = r ^ (b + c * ((n - 1) / c) + 1)) :
    (if n % c = 0 then r ^ (b + n + 1) else u) = r ^ (b + c * (n / c) + 1) := by
  split_ifs with h
  · rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
  · have hn : 0 < n := Nat.pos_of_ne_zero fun e => h (by rw [e, Nat.zero_mod])
    have key : (n - 1) / c = n / c := by
      refine le_antisymm (Nat.div_le_div_right (Nat.sub_le n 1)) ((Nat.le_div_iff_mul_le hc).2 ?_)
      have := Nat.div_add_mod n c
      rw [mul_comm]; omega
    rw [hu hn, key]

theorem fold_mixed (hc : 0 < c) (b : ℕ) (out : ℕ → Fp) (L : List Cl) (hL : ∀ y ∈ L, y.kind = .mixed) (q : Run) (n : ℕ)
    (hq : q.mixed = n) (hb : q.claims = b + n) (hm : q.mixes = mixPart c b n r out)
    (hu : 0 < n → q.unit = r ^ (b + c * ((n - 1) / c) + 1))
    (hout : ∀ j (hj : j < L.length), out (n + j) = L[j].out) :
    (L.foldl (Run.step k c r f) q).mixes = mixPart c b (n + L.length) r out ∧
      (L.foldl (Run.step k c r f) q).mixed = n + L.length := by
  induction L generalizing q n with
  | nil => simp [hm, hq]
  | cons a L ih =>
    rw [List.foldl_cons]
    have ha := hL a List.mem_cons_self
    have h0 := hout 0 (by simp)
    simp only [add_zero, List.getElem_cons_zero] at h0
    have hw := unit_eq (r := r) hc (b := b) hu
    have e := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) (Run.step k c r f q a) (n + 1)
      (by simp [Run.step, ha, hq]) (by simp [Run.step, hb]; omega) ?_ ?_ (fun j hj => by
        rw [show n + 1 + j = n + (j + 1) by omega, hout (j + 1) (by simp; omega)]; simp)
    · simpa [Nat.add_assoc, Nat.add_comm 1] using e
    · funext i
      simp only [Run.step, if_pos ha, hq, hb, hm, hw, mixPart_succ, Function.update]
      split_ifs with h1 h2 h2
      · subst h1; rw [h0]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [sub_zero]
    · intro _
      simp only [Run.step, if_pos ha, hq, hb, Nat.add_sub_cancel]
      exact hw
end Refine.MoulinMajorityFull.Packed
