import Sponge.LangMath
import Lang.KeccakProof
/-! Contracts of the procedures of the sponge, with any body b in the place of that of keccak_f. -/
namespace Threshold.Lang.Kp
open Threshold.Keccak hiding rotl
open Sponge (feedF outF feedF_take_succ stepF_full stepF_part outF_block)

def kf : Proc := keccak_f
def callKf (b : Stmt) : Stmt := .call kf.head b kf.res none [] [⟨0, .lit 0, .len 0⟩]
def absorbB (b : Stmt) : Proc where
  head := sponge_absorb.head
  body := .seq (.set 2 (.var 0)) (.for 3 (.lit 0) (.len 1)
    (.seq (.call sponge_xor.head sponge_xor.body sponge_xor.res none [.var 2, .get 1 (.var 3)] [⟨0, .lit 0, .len 0⟩])
      (.seq (.set 2 (.bin .add .u64 (.var 2) (.lit 1)))
        (.ite (.bin .eq .u64 (.var 2) (.var 1)) (.seq (callKf b) (.set 2 (.lit 0))) .skip))))
  res := .var 2
def squeezeB (b : Stmt) : Proc where
  head := sponge_squeeze.head
  body := .seq (.call sponge_xor.head sponge_xor.body sponge_xor.res none [.var 0, .var 2] [⟨0, .lit 0, .len 0⟩])
    (.seq (.call sponge_xor.head sponge_xor.body sponge_xor.res none [.bin .sub .u64 (.var 1) (.lit 1), .lit 128] [⟨0, .lit 0, .len 0⟩])
      (.seq (.set 3 (.bin .div .u64 (.len 1) (.var 1)))
        (.seq (.for 4 (.lit 0) (.var 3) (.seq (callKf b) (.call sponge_read.head sponge_read.body sponge_read.res none []
            [⟨1, .bin .mul .u64 (.var 1) (.var 4), .var 1⟩, ⟨0, .lit 0, .len 0⟩])))
          (.seq (.set 5 (.bin .mod .u64 (.len 1) (.var 1)))
            (.ite (.bin .ne .u64 (.var 5) (.lit 0)) (.seq (callKf b) (.call sponge_read.head sponge_read.body sponge_read.res none []
              [⟨1, .bin .mul .u64 (.var 1) (.var 3), .var 5⟩, ⟨0, .lit 0, .len 0⟩])) .skip)))))
  res := .lit 0

variable {O : Oracle} {a : Vec} {b : Stmt} {F : Vec → Vec}
/-- The body b computes F. -/
def Computes (O : Oracle) (b : Stmt) (F : Vec → Vec) : Prop :=
  ∀ a : Vec, a.size = 25 → Proc.Does { keccak_f with body := b } O [] [a] fun _ out => out 0 = F a
theorem callKf_wp (hb : Computes O b F) {vs tr Q H} {m : Vec} (ha : a.size = 25) (k : ∀ a' : Vec, a'.size = 25 → a' = F a → Q vs [a', m] tr) :
    wp O (callKf b) vs [a, m] tr Q H := by
  refine wp_call (p := { keccak_f with body := b }) (rs := [⟨0, 0, 25⟩]) rfl rfl .nil
    (.cons (Reg.all (A := a) rfl ha Val.lit (Val.len rfl ha)) .nil) (.fix rfl rfl .nil) (hb a ha) ?_
  intro B hB r h
  show Q vs [splice a 0 B, m] tr
  rw [splice_all ha hB]
  exact k B hB h

theorem absorbB_does (hb : Computes O b F) {p r : Nat} {m : Vec} (ha : a.size = 25) (hp : p < r) (hr : r ≤ 200) :
    (absorbB b).Does O [p, r] [a, m] fun pos out => (out 0, pos) = feedF F r (a, p) m.toList := by
  vc_start
  vc
  vc_for pos < r ∧ (a, pos) = feedF F r (a₀, p) (m.toList.take i)
  · exact ⟨hp, rfl⟩
  · vc
    · refine callKf_wp hb (by assumption) fun a' sz h_kf => ?_
      vc
      refine ⟨by omega, ?_⟩
      rw [feedF_take_succ _ _ _ hi_i, ← inv.2, stepF_full _ _ (by omega), h_kf, h_sponge_xor]
    · refine ⟨by omega, ?_⟩
      rw [feedF_take_succ _ _ _ hi_i, ← inv.2, stepF_part _ _ (by omega), h_sponge_xor, hpos]
  · vc
    rw [inv.2, List.take_of_length_le (by simp)]

theorem squeezeB_does (hb : Computes O b F) {p r d : Nat} {y : Vec} (ha : a.size = 25) (hp : p < r) (hr : r ≤ 200) (hy : y.size < 2 ^ 64) :
    (squeezeB b).Does O [p, r, d] [a, y] fun _ out => out 1 = ((List.range y.size).map (outF F r (close r d (a, p)))).toArray := by
  vc_start
  vc
  have hC : a = close r d (a_0, p) := by rw [h_sponge_xor, h_sponge_xor_0]; rfl
  rw [← hC]
  have hb' := Nat.div_add_mod y.size r
  have hm := Nat.mod_lt y.size (show 0 < r by omega)
  rw [← hblocks] at hb'
  vc_for a = Nat.repeat F i a₀ ∧ Fill out y (outF F r a₀) (r * i)
  · exact ⟨rfl, Fill.start⟩
  · have := block_le (hblocks ▸ hi_i)
    vc
    refine callKf_wp hb (by assumption) fun a' sz h_kf => ?_
    vc
    have ha' : a' = Nat.repeat F (i + 1) _ := h_kf.trans (congrArg F inv.1)
    refine ⟨ha', inv.2.row sz_out' (by omega) fun j hj => ?_⟩
    rw [h_sponge_read j (by rw [size_slice (by omega)]; exact hj), outF_block _ _ hj, ha']
  · have fin : ∀ {z C : Vec}, z.size = y.size → Fill z y (outF F r C) y.size →
        z = ((List.range y.size).map (outF F r C)).toArray := fun hz h => (h.is hz).eq (Is.of_toList rfl)
    vc
    · refine callKf_wp hb (by assumption) fun a' sz h_kf => ?_
      vc
      have ha' : a' = Nat.repeat F (blocks + 1) _ := h_kf.trans (congrArg F inv.1)
      refine fin (by rw [size_splice]; omega) ((inv.2.splice sz_out' (by omega) fun j hj => ?_).cast (by omega))
      rw [h_sponge_read j (by rw [size_slice (by omega)]; exact hj), outF_block _ _ (by omega), ha']
    · exact fin sz_out (inv.2.cast (by omega))
end Threshold.Lang.Kp
