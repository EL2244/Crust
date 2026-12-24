import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Beside.StoresRun
/-! # The move beside a corrupt member: BMachTable -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Moved.ByteMove.Hand.Mach
open MoulinHelped.ByteMove
open MoulinHelped.ByteMove.Hand hiding Early' Fits Has KeyRun Kind Late' Plain Sc Sit Tri act all_rounds at' commonOf handB handB_entry handD handKey handOf handOwn handP handSc handW hand_blank hand_ok heard keyRun_zero listOf list_blank listed lvl lvl_next lvl_other lvl_out lvl_self member_hand outOf out_zero ownOf privateOf rosterOf sumOf tH tK
open MoulinHelped.ByteMove.Hand.Mach hiding act_tK e3 e3_of gs2 on_zero_iff pad_zero point_e3 prf2 seatAt serve_pad serve_spot spot_zero
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinHelped.Byte
open MoulinHelped.ByteMove.Hand (kit Streams pick pick_eq pick_none Hit hit_one padEnd padEnd_one streamOf streamOf_draw side input_labels wide_reached)
open MoulinHelped.Moved.ByteMove.Hand (Tri Sit)
def e3 (i : Fin 3) : Sit := ⟨i.val, by have := i.2; simp only [Tri, Witness.trio]; omega⟩
def seatAt (b : Fin 256) : Sit := Fin.ofNat 6 b.val
def gs2 (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (w y : Bytes) : Stream :=
  if w = label "source" then fun _ => y.getD 3 0
  else if w = label "draw" then v (seatAt (y.getD 3 0)) (Fin.ofNat 4 (y.getD 75 0).val)
  else if y.getD 3 0 = b₂ then pick (HitS w y) fun x => streamOf x.2.1 0
  else pick (Hit w y) fun x => streamOf x.2.2.2 (T (e3 x.1) (e3 x.2.1) x.2.2.1)
def prf2 (T : Table Tri) (b₂ : Fin 256) (w y : Bytes) : Stream :=
  if w = label "pad" then (if y.getD 3 0 = b₂ then pick (Mod y) fun h => streamOf h 0
    else pick (padEnd · <:+ y) fun x => streamOf x.2.2 (T (e3 x.1) (e3 x.2.1) .online))
  else if w = label "run" then fun _ => y.getD 3 0 else 0
theorem serve_pad (T : Table Tri) (b₂ : Fin 256) (i j : Fin 3) (rid : Bytes) (h : Bool) (k : Fin (2 ^ 21))
    (hr : rid.length = 64) (hb : rid.getD 0 0 ≠ b₂) :
    (prf2 T b₂ (label "pad") (encode [rid, le 1 (i.val + 1), le 1 (j.val + 1), le 8 (modulus h)])).draw (modulus h) k =
      side h (T (e3 i) (e3 j) .online k) := by
  have e : padEnd (i, j, h) <:+ encode [rid, le 1 (i.val + 1), le 1 (j.val + 1), le 8 (modulus h)] := encode_end _ _
  rw [prf2, if_pos rfl, lead_encode rid hr, if_neg hb, pick_eq _ (padEnd_one _) e]
  exact streamOf_draw h _ k
theorem pad_zero (T : Table Tri) (b₂ : Fin 256) (rid : Bytes) (hr : rid.length = 64) (hb : rid.getD 0 0 = b₂) (a b : Bytes) (h : Bool)
    (k : Fin (2 ^ 21)) : (prf2 T b₂ (label "pad") (encode [rid, a, b, le 8 (modulus h)])).draw (modulus h) k = 0 := by
  have e : Mod (encode [rid, a, b, le 8 (modulus h)]) h :=
    ((encode_end _ _).trans (encode_end _ _)).trans (encode_end _ _)
  rw [prf2, if_pos rfl, lead_encode rid hr, if_pos hb, pick_eq _ (mod_one _) e, streamOf_draw]
  simp [side]
theorem serve_spot (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (i j : Fin 3) (u : Use) (h : Bool)
    (name : Bytes) (hn : name.length = 64) (hb : name.getD 0 0 ≠ b₂) (y : String × List Bytes) (k : Fin (2 ^ 21))
    (hy : StreamId.input (u, h, .ofNat _ (i.val + 1), .ofNat _ (j.val + 1)) = some y) :
    (gs2 T b₂ v (label y.1) (encode (name :: y.2))).draw (modulus h) k = side h (T (e3 i) (e3 j) u k) := by
  have e : Hit (label y.1) (encode (name :: y.2)) (i, j, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
  rw [gs2, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, lead_encode name hn, if_neg hb, pick_eq _ (hit_one _ _) e]
  exact streamOf_draw h _ k
theorem spot_zero (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (name : Bytes) (hn : name.length = 64) (hb : name.getD 0 0 = b₂)
    {x : StreamId} {y : String × List Bytes} (hy : x.input = some y) (k : Fin (2 ^ 21)) :
    (gs2 T b₂ v (label y.1) (encode (name :: y.2))).draw (modulus x.2.1) k = 0 := by
  have e : HitS (label y.1) (encode (name :: y.2)) x := ⟨y, hy, rfl, encode_end _ _⟩
  rw [gs2, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, lead_encode name hn, if_pos hb, pick_eq _ (hitS_one _ _) e, streamOf_draw]
  simp [side]
end MoulinHelped.Moved.ByteMove.Hand.Mach
