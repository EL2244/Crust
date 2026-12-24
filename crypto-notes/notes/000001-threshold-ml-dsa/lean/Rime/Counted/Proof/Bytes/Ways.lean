import Rime.Counted.Proof.Bytes.Cell
import Rime.Counted.Proof.Bytes.Ora
import Rime.Counted.Proof.Plan
open Cost
noncomputable section
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4000
namespace Rime.Counted.Strings
open Classical Function Cost.Val Rime.Keygen
open Rime
open Common (Bytes Prog)
open Rime.Shake (moveString spot)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} (h : x.ρ ∈ Rime.rows)
include h

theorem box_at (spare : Bool) : Made 1317000 fun c => ∀ E (φ t : Fees) θ a, Pays φ t → φ.β + 2 ^ 24 ≤ a →
    Ways E (lowPort θ φ) (piecePort θ a t) (boxWay x spare) c := by
  refine ⟨.comp (pick .fst [.comp (ora_at h spare).code .snd, .comp (cell_at h).code .snd] 0) .id, fun E φ t θ a P ha => Ways.of ?_,
    Sized.out.trans (by decide +kernel)⟩
  rintro (z | c) v u
  · obtain ⟨w, e, u⟩ := u
    obtain rfl := Sum.inl.inj e
    obtain ⟨n, A, l⟩ := (ora_at h spare).spec E φ t θ a z w P ha u
    exact ⟨_, (Ex.pick (k := 0) (m := 1) rfl rfl (A.after rfl)).after rfl, by change _ ≤ oraFee θ φ z; simp +ground only; omega⟩
  · obtain rfl := Sum.inl.inj u.1
    obtain ⟨n, A, l⟩ := (cell_at h).spec E φ t θ a c P (by omega) u
    exact ⟨_, (Ex.pick (k := 1) (m := 1) rfl rfl (A.after rfl)).after rfl, by change _ ≤ cellFee φ c; simp +ground only; omega⟩
theorem side_at : Made 1260000 fun c => ∀ E (φ t : Fees) θ a, Pays φ t → φ.β + 2 ^ 24 ≤ a →
    Ways E (sidePort θ φ) (piecePort θ a t) (sideWay x) c := by
  obtain ⟨-, -, s₃, -⟩ := read_sizes h
  apply Exists.intro (pick .fst [.comp (ora_at h false).code (.pair (.num 2) .snd), .id, _, _] 0)
  refine ⟨fun E φ t θ a P ha => Ways.of fun z v ⟨e, hs, u⟩ => ?_, ?_⟩
  · obtain rfl := Sum.inl.inj e
    have ⟨_, ⟨p₂, _⟩, p₃, _⟩ := P
    unfold heavyWork cellWork at *
    cases z with
    | s z =>
      obtain ⟨n, A, l⟩ := (ora_at h false).spec E φ t θ a (.s z) _ P ha ⟨⟨rfl, u.2⟩, nofun, u.1⟩
      exact ⟨_, Ex.pick (k := 0) (m := 1) rfl rfl (A.after (k := 5) rfl), by change _ ≤ oraFee θ φ (.s z); simp +ground only; omega⟩
    | f => exact u.elim
    | mk => exact u.elim
    | tok n =>
      have s : (pair (num 1) (num n)).size ≤ 304 := by have := Nat.size_le.2 u; simp only [Val.size, Nat.size_one]; omega
      exact ⟨_, Ex.pick (k := 2) (m := 1) rfl rfl (bits_ex (c := .pair (.num 1) .snd) (d := .num 512) (m := 4) (j := 11) ⟨_, _, rfl, rfl, le_rfl⟩
        ⟨_, _, rfl, rfl, by decide⟩ s (by decide) (by omega) (r64 _)), by change _ ≤ φ.cell; simp +ground only; omega⟩
    | pad g i d =>
      have := hasParty h; have := row_small h; have := reach_ge h
      change ∃ n, Ex E 0 _ (pair (num 3) (pair (code g) (pair (code i) (code d)))) _ _ _ n ∧ _
      exact ⟨_, Ex.pick (k := 3) (m := 1) rfl rfl (long_ex h (shown_ev inferInstance inferInstance inferInstance) (by omega) fun o N g P =>
        wraps_ev P g (by omega) (by omega) (by omega)), by change _ ≤ φ.big; simp +ground only; omega⟩
  · exact Sized.out.trans (by decide +kernel)
theorem key_at : Made 12000 fun c => ∀ E (φ t : Fees) θ a, Pays φ t → 2 ^ 24 ≤ a → Ways E (keyPort x φ) (piecePort θ a t) (keyWay x) c := by
  apply Exists.intro; refine ⟨fun E φ t θ a P ha => ?_, ?_⟩
  · apply Ways.of
    rintro ⟨i, u⟩ v ⟨e, hu⟩
    obtain rfl := Sum.inl.inj e
    have := use_size u hu
    have : (code i).size ≤ 20 := by
      rcases i with i | i | i
      · have := (hasParty h i.1).out.2; change 1 + (code i.1).size + 1 ≤ _; omega
      · have := (hasParty h i.1.1.1).out.2; have := (hasParty h i.1.2.1).out.2
        change Val.size (pair (num 1) (pair (code i.1.1.1) (code i.1.2.1))) ≤ _; simp only [Val.size, Nat.size_one]; omega
      · exact Nat.le_of_ble_eq_true rfl
    obtain ⟨n, A, l⟩ := use_pays P (use_ex (x := x) (E := E) (θ := θ) (t := t) (u := u) (i := 2) (d := .snd) (j := 1) (v := code (i, u)) (by decide) ha
      (by change (code i).size + (code u).size + 1 ≤ _; omega) rfl) (u := u) (by omega)
    exact ⟨n, A, by change _ ≤ blocks u * φ.cell; omega⟩
  · exact Sized.out.trans (by decide +kernel)
omit h in
theorem pair_at : Made 200 fun c => ∀ E (φ t : Fees) θ a, Pays φ t → 2 ^ 24 ≤ a → x.W.qRun < 2 ^ 256 →
    Ways E (seedPort x φ) (piecePort θ a t) (pairWay x) c := by
  apply Exists.intro; refine ⟨fun E φ t θ a P ha l => ?_, ?_⟩
  · apply Ways.of
    intro m v e
    obtain rfl := Sum.inl.inj e
    have := P.cell
    unfold cellWork at this
    exact ⟨_, bits_ex (tagged 3 (by decide)) (d := .num 512) (j := 11) ⟨_, _, rfl, rfl, by decide⟩
      (tagged_size (v := code m) (s := 257) (by decide) (size_lt.2 (m.2.trans l))) (by decide) (by omega) (r64 _), by change _ ≤ φ.cell; omega⟩
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Strings
