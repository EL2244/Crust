import Proof.Dsa.Claims.Rows
import Proof.Dsa.Table
import Proof.Kem.Join
import Proof.Routine.Acts
/-! # Routines interleaved with a Keccak permutation, and the routine that copies an address -/
namespace PQ.Dsa
open Isa Isa.Core Isa.X86 Spec Spec.Dsa Math.Dsa Lanes PQ.Keccak PQ.Top
open Spec.Keccak (little lanes)

/-- The Keccak part of such a routine: the permuted state and, if `again`, a copy of its first 21 words. -/
def carried (g : Sig) (again : Bool) : Share :=
  let a := start g.inSizes g.inSizes.length
  let c := start g.outSizes g.outSizes.length
  ⟨a, a + 25, 17, 0, 24, if again then c + 25 else c, if again then 21 else 25⟩

abbrev Carries (μ : Meaning) (f : Fn) (again : Bool) : Prop := ∀ x, (carried μ.sig again).Holds x (f.eval noCalls x)

def roomy (μ : Meaning) : Bool := fits (carrying μ) && (carrying μ).sig.inSizes == μ.sig.inSizes ++ [200, 136] &&
  (carrying μ).sig.outSizes == μ.sig.outSizes ++ [200, 168]

theorem first_bytes (y z : List W) (h : ∀ i < 21, y.getD i 0 = z.getD i 0) : bytesOf y 168 = (bytesOf z 200).take 168 := by
  rw [bytesOf, bytesOf, ← List.map_take, List.take_range]
  exact List.map_congr_left fun j hj => by have := List.mem_range.1 hj; rw [byteOf, byteOf, h _ (by omega)]

theorem carrying_done {μ : Meaning} {f : Fn} (ok : (roomy μ && plain f.body) = true)
    (h : ∀ x, μ.pre (cut μ.sig.inSizes x) → μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes (f.eval noCalls x)))
    (k : Carries μ f false) (k' : Carries μ f true) :
    Done (carrying μ) f := fun x => by
  simp only [roomy, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨fit, a⟩, b⟩, pl⟩ := ok
  rw [Kem.cut_words _ (of_decide_eq_true fit), a, b, Kem.cut_append, Kem.cut_append]
  simp only [carrying]
  rw [List.take_left' (length_cut ..), List.take_left' (length_cut ..), List.drop_left' (length_cut ..)]
  refine fun p => ⟨pre_of_plain pl _ _, h x p, ?_⟩
  have g : ∀ (l : List Bytes) j, (cut μ.sig.inSizes x ++ l)[μ.sig.inSizes.length + j]! = l[j]! := fun l j => by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right]
  have k := k x
  have k' := k' x
  simp only [Share.Holds, carried, ite_true, Bool.false_eq_true, ite_false] at k k'
  generalize f.eval noCalls x = y at *
  generalize start μ.sig.outSizes μ.sig.outSizes.length = c at *
  have e := Kem.state_bytes _ _ _ k
  rw [g _ 1, ← Nat.add_zero μ.sig.inSizes.length, g _ 0, Nat.add_zero]
  simp only [cut, List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_drop]
  rw [Keccak.absorbBlock, Kem.lanes_bytesOf x _ 25, Kem.lanes_bytesOf x _ 17, List.zipWith_map, List.zipWith_self]
  erw [← e]
  rw [← first_bytes (y.drop (c + 25)) _ fun i hi => ?_]
  have p := congrArg (·.getD i 0) k
  have p' := congrArg (·.getD i 0) k'
  simp only [section_, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range (show i < 25 by omega), hi, show i < 25 by omega, ite_true, Option.map_some, Option.getD_some] at p p'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, p, p']

theorem yields {C : Claim} {μ : Meaning} {f : Fn} (g : C.Gives μ) (m : C.Met f) (x : List W) (h : μ.pre (cut μ.sig.inSizes x)) :
    μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes (f.eval noCalls x)) :=
  let ⟨ν, p, k⟩ := g x h; k _ (m _ ν x p).2

theorem maskNttWith_done {S : Shape} {s log f} (ok : ((decide (log = 17 ∨ log = 19) && ordered (firstEntry log) (maskNttClaim S log).lines &&
    below S.π && fits (maskNtt S.target s (2 ^ log))) && (roomy (maskNtt S.target s (2 ^ log)) && plain f.body)) = true)
    (m : (maskNttClaim S log).Met f) (k : Carries (maskNtt S.target s (2 ^ log)) f false) (k' : Carries (maskNtt S.target s (2 ^ log)) f true) :
    Done (carrying (maskNtt S.target s (2 ^ log))) f :=
  have ok := Bool.and_eq_true _ _ ▸ ok
  carrying_done ok.2 (yields (maskNtt_gives ok.1) m) k k'

theorem commitRowWith_done {S : Shape} {s P f} (ok : ((decide (Gamma P.γ2) && S.ok &&
    ordered (commitRowClaim S P).free (commitRowClaim S P).lines && fits (commitRow S.target s P)) &&
    (roomy (commitRow S.target s P).total && plain f.body)) = true)
    (m : (commitRowClaim S P).Met f) (k : Carries (commitRow S.target s P).total f false) (k' : Carries (commitRow S.target s P).total f true) :
    Done (carrying (commitRow S.target s P).total) f :=
  have ok := Bool.and_eq_true _ _ ▸ ok
  carrying_done (μ := (commitRow S.target s P).total) ok.2 (fun x _ => yields (commitRow_gives ok.1) m x) k k'

/-- The contract of verify_c on arbitrary bytes. -/
def readyC (T : Target) (s : Nat) : Meaning := readies T.a64 s (fun _ => True) fun i o => Below 2 (small i) → T.C o (small i)

theorem readyC_done {S : Shape} {s} {f : Fn} (ok : ((ordered 258 (verifyCClaim S).lines && below id && fits (verifyC S.target s)) &&
    (plain f.body && decide (f.outs[128]? = some (.n 1)) && Nat.blt 1 f.nIn)) = true) (m : (verifyCClaim S).Met f) : Done (readyC S.target s) f := fun x _ => by
  have ok := Bool.and_eq_true _ _ ▸ ok
  have d := verifyC_done ok.1 m x
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at ok
  refine ⟨pre_of_plain ok.2.1.1 _ _, fun h => (d h).2.1, ?_⟩
  rw [Kem.cut_words (readyC S.target s).sig (of_decide_eq_true ok.1.2), show (readyC S.target s).sig.inSizes = [8, 8, 256] from rfl,
    show (readyC S.target s).sig.outSizes = [1024, 8] from rfl]
  simp only [cut, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd, Nat.reduceDiv]
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [byteOf, byteOf, getD_drop, getD_drop, show j / 8 = 0 by omega]
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.add_zero, ok.2.1.2, Option.map_some, Option.getD_some, Atom.eval,
    Fn.nodes_in _ _ _ _ ok.2.2]

end PQ.Dsa
