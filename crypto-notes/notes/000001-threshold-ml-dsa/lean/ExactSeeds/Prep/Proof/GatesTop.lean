import ExactSeeds.Prep.Proof.GatesParts
import ExactSeeds.Prep.Proof.GatesExtract
import ExactSeeds.Prep.Proof.GatesFigures
/-! # The program of the stated size -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Batch Lines Sizes
open Common hiding shown
open ExactSeeds.Proof (bit_num num_lt bit_of_lt)
open Proof.Table (digitAt_lt)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {b : Stock → ℕ} {T : Finset (Gate (world D))}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Within b)
variable (hp : ∀ P, ∀ i < D.parts b P, Placed T P i ∧ Slotted T P i)
theorem bit_zero (e : ℕ) : bit 0 e = 0 := bit_of_lt (Nat.two_pow_pos _)
include hb hp in
/-- The places of the slots of all parts that are made. -/
theorem placed (P : Part) (i : ℕ) {j : ℕ} (hj : j < (D.lay P).slots) (e : ℕ) : Known T (D.times.theta - 1) fun ω =>
    if i < made ω.s.r P then (D.lay P).place (ω.x.flag P i) j e else 0 := by
  have pub : (world D).Public (D.times.theta - 1) fun ω => i < made ω.s.r P := (public_request _).map fun r => i < made r P
  by_cases a : i < D.parts b P
  · exact .ite pub (((hp P i a).2 j hj).1 e) .zero
  · refine (Known.ite pub (.const ((D.lay P).place 0 j e)) .zero).congr fun ω => ite_congr rfl (fun c => ?_) fun _ => rfl
    obtain ⟨low, none⟩ := idle hb ω c a
    have : ω.x.flag P i = 0 := funext fun t => by
      cases P
      exacts [absurd rfl low, congrArg (Option.elim · 0 _) (none t), congrArg (Option.elim · 0 _) (none t)]
    rw [this]
include hT hb hp in
theorem thetas (hd : ∀ u, ∀ l < b (.digit u), Flat T 20 fun ω => bit (ω.x.ten u l)) (u l e) : Opens T (.theta u l e) := by
  have late : 21 ≤ D.times.theta - 1 := by simp only [hT, schedule]; omega
  let i := l / (D.lay u.1).slots
  let j := l % (D.lay u.1).slots
  refine (Known.route ((public_digitAt u i j).mono (by rw [hT] at late ⊢; exact late))
    (fun ω l e => (digitAt_lt e).2.trans_le (hb _ ω.fits (.digit u)))
    (g := fun ω l => if e.val < u.bits then (if i < made ω.s.r u.1 then (D.lay u.1).place (ω.x.flag u.1 i) j (u.shift + e) else 0) +
      bit (ω.x.ten u l) e else 0) fun l hl => .cond (fun _ => (placed hb hp u.1 i (Nat.mod_lt _ (D.lay u.1).pos) _).add
        ((hd u l hl e).mono (by omega))) fun _ => .zero).congr fun ω => ?_
  change bit (((digitAt D.batch ω.s.r ω.x.shown u i j).map (ω.x.link u i j)).getD 0) e = _
  cases c : digitAt D.batch ω.s.r ω.x.shown u i j with
  | none => exact bit_zero _
  | some y =>
    rw [Option.elim_some, if_pos (digitAt_lt c).1]
    exact congrFun (bit_num ..) _
include hT hb hp in
theorem outputs (y : Out D.n) : Gives T y := by
  have pub (P i) : (world D).Public D.times.depth fun ω => ω.x.opened.Gives D.batch 0 ω.s.r P i :=
    (public_gives P i).mono (by simp only [hT, schedule]; omega)
  have gate (P i) {g : Case D → Bit} (hg : i < D.parts b P → Known T D.times.depth g) :
      Known T D.times.depth fun ω => if ω.x.opened.Gives D.batch 0 ω.s.r P i then g ω else 0 := by
    by_cases a : i < D.parts b P
    exacts [.ite (pub P i) (hg a) .zero, .of_zero fun ω => if_neg fun c => a (gives_lt hb ω c)]
  have slot (P) (l : Fin D.n) (a : l / (D.lay P).slots < D.parts b P) := (hp P _ a).2 _ (Nat.mod_lt l (D.lay P).pos)
  have cut (ω : Case D) (P) (l : Fin D.n) {f : Slot → Bit} (hf : f ⟨0, 0, 0, 0, 0, 0⟩ = 0) :
      f (((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)).slot (l / (D.lay P).slots) P (l % (D.lay P).slots)) =
        if ω.x.opened.Gives D.batch 0 ω.s.r P (l / (D.lay P).slots) then
          f (ω.x.slot P (l / (D.lay P).slots) (l % (D.lay P).slots)) else 0 := by
    simp only [Handed.cut, computed, Nat.mod_lt _ (D.lay P).pos, and_true]
    split_ifs
    exacts [rfl, hf]
  cases y with
  | w1 l e =>
    refine (gate .low (l / 1536) fun a => ((hp _ _ a).1.2.2 rfl ⟨l % 1536, Nat.mod_lt _ (by decide)⟩ e e.2).mono
      (show 88 + D.k + 5 ≤ D.times.depth by simp only [hT, schedule]; omega)).congr fun ω => ?_
    simp only [Design.value, Handed.cut, computed]
    split_ifs
    · rw [Run.w1, ZMod.val_natCast, Nat.mod_eq_of_lt (b := 16) (num_lt 4 _), bit_num]
      exact if_pos e.2
    · exact bit_zero _
  | table P l high k =>
    cases high
    · exact (gate P _ fun a => (slot P l a).2.2.1 k).congr fun ω => cut ω P l (f := (·.B k)) rfl
    · exact (gate P _ fun a => (slot P l a).2.1 k).congr fun ω => cut ω P l (f := (·.A k)) rfl
  | lam P l => exact (gate P _ fun a => (slot P l a).2.2.2).congr fun ω => cut ω P l (f := (·.lam)) rfl
  | part f i t => cases f <;> exact .zero
  | gate | vector | zeta => exact .zero

include hT hN hb in
theorem built : D.Built D.times (D.size b) := by
  refine extract ?_ ?_ ((((lines hb).bind fun S _ h => (((nonces hT hb h).and (digits hT hN hb h)).seq fun S' s k =>
    allParts hT hN hb (fun c l => (h c l).up s) k.1.2)).imp fun T _ k => ⟨fun y => ?_, outputs hT hb k.2⟩).mono ?_)
  · refine hT ▸ ⟨fun F => ?_, ?_⟩
    · cases F <;> simp [schedule]
    · simp only [schedule, reduceCtorEq, if_true, if_false]
      omega
  · simp only [hT, schedule]
    omega
  · exact le_of_eq (by rw [Design.size, ← add_assoc, ← add_assoc])
  · cases y
    exacts [k.1.1.1 _ _, k.1.2.1 _ _ _, k.1.2.2.1 _ _ _, thetas hT hb k.2 k.1.2.2.2 _ _ _]
theorem sized : Design.Sized := fun _ D _ hN hb =>
  built (D := { D with times := schedule D.k D.sortRounds }) rfl hN hb
end ExactSeeds.Prep.Gates
