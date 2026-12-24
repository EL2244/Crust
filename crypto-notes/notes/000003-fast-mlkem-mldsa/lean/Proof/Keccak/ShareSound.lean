import Proof.Keccak.Share
import Proof.Keccak.Wanted
/-! # Parts of a permutation, proved by the checker -/
namespace PQ.Keccak
open Isa Isa.Sym PQ.Spec PQ.Spec.Keccak

def due (r k : Nat) : Nat := if r = 0 ∨ r = 24 then 0 else Top.owed.getD k 0

def Share.owed (h : Share) (i : Nat) : Nat := if h.a ≤ i ∧ i < h.a + 25 then due h.first (i - h.a) else 0

def Share.ins (h : Share) (size : Nat) : List V := (List.range size).map fun i => .nm (.atom (.n i)) (64 - h.owed i % 64) 0#64

def Share.outs (h : Share) (s : Nat) : List V :=
  List.replicate h.c .none ++ (List.range h.n).map fun k => .nm (.lane s k) (64 - due h.last k % 64) 0#64

def Share.term (h : Share) : Term :=
  ((roundConstants.take h.last).drop h.first).foldl (fun t c => .round t (.c c)) (.absorb (.load (atoms h.a 25)) (atoms h.b h.len))

theorem rot_right (w : W) (r : Nat) : w.rotateRight r = w.rotateLeft (64 - r % 64) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [bit_rot _ _ _ hi, BitVec.getLsbD_rotateRight]
  have := Nat.mod_lt r (show 0 < 64 by decide)
  by_cases h : i < 64 - r % 64
  · simp only [h, if_true]; congr 1; omega
  · simp only [h, if_false, hi, decide_true, Bool.true_and]; congr 1; omega

theorem turn_due (f : W → Nat → W) (hf : ∀ w, f w 0 = w) (r : Nat) {a : State} (ha : a.length = 25) :
    Top.rotated f r a = (List.range 25).map fun k => f (a.getD k 0) (due r k) := by
  unfold Top.rotated due
  split
  · simp only [hf]; exact eq_range ha
  · rfl

theorem foldl_eval (α : Nat → W) : ∀ (l : List W) (t : Term),
    (l.foldl (fun t c => Term.round t (.c c)) t).eval α = l.foldl round (t.eval α)
  | [], _ => rfl
  | c :: r, t => foldl_eval α r (.round t (.c c))

theorem atomAt_atoms (α : Nat → W) (a n k : Nat) : atomAt α (atoms a n) k = if k < n then α (a + k) else 0 := by
  simp only [atomAt, atoms, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · simp [*, Atom.eval]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem section_getD (x : List W) (a n k : Nat) : (section_ x a n).getD k 0 = if k < n then x.getD (a + k) 0 else 0 := by
  unfold section_
  split
  · exact range_getD _ ‹_›
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem share_sound {p j c fn prog hs size s} {F : Calls} {h : Share} (ok : Sym.check p j = some (c, fn))
    (ck : check.k [] ⟨prog, h.ins size, h.outs s⟩ fn hs = true) (ho : ordered prog 0 = true)
    (ht : termAt (terms prog 0 .nil) s = h.term)
    (fits : (Nat.ble h.n 25 && (Nat.ble (h.b + h.len) h.a || Nat.ble (h.a + 25) h.b) && (Nat.beq h.first 0 || Nat.beq h.len 0)) = true) (x : List W) :
    h.Holds x (fn.eval F x) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at fits
  have S := check_sound (F := F) (check_wf ok) (T := []) (fun _ h => nomatch h) (check.k_eq ▸ ck)
  let α := fun i => (x.getD i 0).rotateLeft (h.owed i)
  have key := S α _ x (con_terms ho α) fun i v hv => by
    simp only [Share.ins, List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hj
    simp only [List.getElem_range, V.Is, Name.val, Atom.eval, α, BitVec.xor_zero, rot_rot]
    rw [rot_congr (b := 0) _ (by omega), rot_zero]
  have e : Top.rotated BitVec.rotateRight h.last (h.term.eval α) =
      Top.rounds h.first h.last (xorIn (section_ x h.a 25) (section_ x h.b h.len)) := by
    rw [Share.term, foldl_eval, Top.rounds, funext fun a => funext (Twin.real_round a), turn_due BitVec.rotateLeft rot_zero h.first (by simp [xorIn])]
    congr 2
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.1 hk
    rw [Term.eval, range_getD _ hk, xorIn, range_getD _ hk, atomAt_atoms, atomAt_atoms, section_getD, section_getD, if_pos hk, if_pos hk,
      rot_xor]
    simp only [α, Share.owed, Nat.le_add_right, Nat.add_lt_add_iff_left, hk, and_self, if_true, Nat.add_sub_cancel_left]
    congr 1
    split
    · rw [if_neg (by omega), due, if_pos (by omega)]
    · exact (rot_nil _).symm
  have len : (h.term.eval α).length = 25 := Term.length ..
  rw [Share.Holds, ← e, turn_due _ (fun w => by rw [rot_right]; exact (rot_congr (b := 0) _ rfl).trans (rot_zero w)) _ len]
  refine List.ext_getElem (by simp [section_]; omega) fun k h1 h2 => ?_
  have hk : k < h.n := by simpa [section_] using h1
  have := key (h.c + k) (.nm (.lane s k) (64 - due h.last k % 64) 0#64) (by simp [Share.outs, hk])
  simp only [V.Is, Name.val, ht, BitVec.xor_zero] at this
  simp only [List.getElem_take, section_, List.getElem_map, List.getElem_range, this, rot_right]

end PQ.Keccak
