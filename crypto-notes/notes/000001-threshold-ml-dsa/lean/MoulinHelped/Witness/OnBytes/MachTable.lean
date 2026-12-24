import MoulinHelped.Witness.OnBytes.MachTableDraw
import MoulinHelped.Witness.OnBytes.MachTableSpot
noncomputable section
namespace MoulinHelped.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Byte

def seatAt (b : Fin 256) : Sit := Fin.ofNat 3 b.val
def tableG (T : Table Tri) (v : Sit → Fin 4 → Stream) (w y : Bytes) : Stream :=
  if w = label "source" then fun _ => y.getD 3 0
  else if w = label "draw" then v (seatAt (y.getD 3 0)) (Fin.ofNat 4 (y.getD 75 0).val)
  else pick (Hit w y) fun x => streamOf x.2.2.2 (T x.1 x.2.1 x.2.2.1)
def tablePrf (T : Table Tri) (w y : Bytes) : Stream :=
  if w = label "pad" then pick (padEnd · <:+ y) fun x => streamOf x.2.2 (T x.1 x.2.1 .online) else 0

theorem tableG_audit (T : Table Tri) (v : Sit → Fin 4 → Stream) (y : Bytes) : tableG T v (label "audit") y = 0 := by
  rw [tableG, if_neg (by decide +kernel), if_neg (by decide +kernel)]
  exact pick_none _ fun x ⟨p, hp, hw, _⟩ => (input_labels hp).1 hw
theorem tablePrf_echo (T : Table Tri) (y : Bytes) : tablePrf T (label "echo") y = 0 := if_neg (by decide +kernel)

theorem encode_end (p : Bytes) (l : List Bytes) : encode l <:+ encode (p :: l) := by
  rw [encode_cons]
  exact List.suffix_append _ _
theorem third_byte (c : Fin 256) (l : List Bytes) : (encode (List.ofFn (fun _ : Fin 64 => c) :: l)).getD 3 0 = c := by
  rw [encode_cons, List.length_ofFn, show lenBytes 64 = 2 by decide +kernel, show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel,
    List.ofFn_succ]
  rfl
theorem read_const (c : Fin 256) : Stream.read (fun _ => c) 0 64 = List.replicate 64 c := by
  refine List.eq_replicate_iff.2 ⟨by simp [Stream.read], fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have := List.mem_range.1 hi
  exact dif_pos (by omega)
theorem draw_places : ∀ (j : Sit) (c : Fin 4), let y := encode [List.replicate 64 (Fin.ofNat 256 j.val), text "wide", le 2 c]
    seatAt (y.getD 3 0) = j ∧ Fin.ofNat 4 (y.getD 75 0).val = c := by decide +kernel

theorem streams_exist (g : Oracles) (T : Table Tri) (wd : Sit → MoulinMajority.Vals) (hw : ∀ j, wd j ∈ (fixed g drawWideMask).support) :
    ∃ S : Streams, S.Serve T wd := by
  choose v hv using fun j => wide_reached g (wd j) (hw j)
  refine ⟨⟨tableG T v, tablePrf T, tableG_audit T v, tablePrf_echo T⟩, fun i j rid h k _ => ?_, fun i j u h name y k hy => ?_,
    fun j => ⟨fun _ => Fin.ofNat 256 j.val, fun a b => ?_⟩⟩
  · dsimp only
    have e : padEnd (i, j, h) <:+ encode [rid, le 1 (Tri.point i), le 1 (Tri.point j), le 8 (modulus h)] := encode_end _ _
    rw [tablePrf, if_pos rfl, pick_eq _ (padEnd_one _) e]
    exact streamOf_draw h _ k
  · dsimp only
    have e : Hit (label y.1) (encode (name :: y.2)) (i, j, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
    rw [tableG, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, pick_eq _ (hit_one _ _) e]
    exact streamOf_draw h _ k
  · dsimp only
    rw [← hv j]
    congr 1
    funext c
    have e : tableG T v (label "source") (encode [List.ofFn fun _ : Fin 64 => Fin.ofNat 256 j.val, a, b]) =
        fun _ => Fin.ofNat 256 j.val := by rw [tableG, if_pos rfl, third_byte]
    rw [e, read_const, tableG, if_neg (by decide +kernel), if_pos rfl, (draw_places j c).1, (draw_places j c).2]
end MoulinHelped.ByteMove.Run
