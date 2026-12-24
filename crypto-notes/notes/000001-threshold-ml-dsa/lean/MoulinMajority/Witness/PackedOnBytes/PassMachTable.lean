import MoulinMajority.Witness.PackedOnBytes.PassLow
import MoulinMajority.Witness.PackedOnBytes.ReachWMachTable
import MoulinMajority.Witness.PackedOnBytes.ReachWMachTableDraw
import MoulinMajority.Witness.PackedOnBytes.ReachWMachTableSpot
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Byte
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit Streams pick pick_eq pick_none Hit hit_one padEnd padEnd_one streamOf streamOf_draw side seatAt input_labels encode_end read_const draw_places wide_reached)

def pickT (T₁ T₂ : Table Tri) (b₂ b : Fin 256) : Table Tri := if b = b₂ then T₂ else T₁

def gs2 (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (w y : Bytes) : Stream :=
  if w = label "source" then fun _ => y.getD 3 0
  else if w = label "draw" then v (seatAt (y.getD 3 0)) (Fin.ofNat 4 (y.getD 75 0).val)
  else pick (Hit w y) fun x => streamOf x.2.2.2 (pickT T₁ T₂ b₂ (y.getD 3 0) x.1 x.2.1 x.2.2.1)
def prf2 (T₁ T₂ : Table Tri) (b₂ : Fin 256) (w y : Bytes) : Stream :=
  if w = label "pad" then pick (padEnd · <:+ y) fun x => streamOf x.2.2 (pickT T₁ T₂ b₂ (y.getD 3 0) x.1 x.2.1 .online)
  else if w = label "run" then fun _ => y.getD 3 0 else 0

theorem tag_dither : ∀ a : Use × Bool, (Spot.tag a).all (fun p => decide (label p.1 ≠ label "dither")) = true := by
  decide +kernel
theorem no_hit_dither (y : Bytes) (x : Sit × Sit × Use × Bool) : ¬ Hit (label "dither") y x := by
  rintro ⟨p, hp, hw, -⟩
  rw [input_eq] at hp
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hp
  have := tag_dither ((R5.spotAt x).1, (R5.spotAt x).2.1)
  rw [ht] at this
  exact (by simpa using this : label t.1 ≠ label "dither") hw

theorem gs2_audit (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (y : Bytes) :
    gs2 T₁ T₂ b₂ v (label "audit") y = 0 := by
  rw [gs2, if_neg (by decide +kernel), if_neg (by decide +kernel)]
  exact pick_none _ fun x ⟨p, hp, hw, _⟩ => (input_labels hp).1 hw
theorem gs2_dither (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (y : Bytes) :
    gs2 T₁ T₂ b₂ v (label "dither") y = 0 := by
  rw [gs2, if_neg (by decide +kernel), if_neg (by decide +kernel)]
  exact pick_none _ (no_hit_dither y)
theorem prf2_echo (T₁ T₂ : Table Tri) (b₂ : Fin 256) (y : Bytes) : prf2 T₁ T₂ b₂ (label "echo") y = 0 := by
  rw [prf2, if_neg (by decide +kernel), if_neg (by decide +kernel)]
theorem prf2_run (T₁ T₂ : Table Tri) (b₂ : Fin 256) (ys : List Bytes) :
    (prf2 T₁ T₂ b₂ (label "run") (encode ys)).read 0 64 = mark ys := by
  rw [prf2, if_neg (by decide +kernel), if_pos rfl, read_const]; rfl

def streams2 (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) : Streams :=
  ⟨gs2 T₁ T₂ b₂ v, prf2 T₁ T₂ b₂, gs2_audit T₁ T₂ b₂ v, prf2_echo T₁ T₂ b₂⟩

theorem lead_encode (p : Bytes) (hp : p.length = 64) (l : List Bytes) : (encode (p :: l)).getD 3 0 = p.getD 0 0 := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, p = a :: rest := by
    cases p with
    | nil => simp at hp
    | cons a rest => exact ⟨a, rest, rfl⟩
  rw [encode_cons, hp, show lenBytes 64 = 2 by decide +kernel, show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel]
  rfl
theorem mark_lead (ys : List Bytes) : (mark ys).getD 0 0 = (encode ys).getD 3 0 := rfl
theorem mark_length (ys : List Bytes) : (mark ys).length = 64 := List.length_replicate

theorem serve_pad (T₁ T₂ : Table Tri) (b₂ : Fin 256) (i j : Sit) (rid : Bytes) (h : Bool) (k : Fin (2 ^ 21))
    (hr : rid.length = 64) :
    (prf2 T₁ T₂ b₂ (label "pad") (encode [rid, le 1 (Tri.point i), le 1 (Tri.point j), le 8 (modulus h)])).draw (modulus h) k =
      side h (pickT T₁ T₂ b₂ (rid.getD 0 0) i j .online k) := by
  have e : padEnd (i, j, h) <:+ encode [rid, le 1 (Tri.point i), le 1 (Tri.point j), le 8 (modulus h)] := encode_end _ _
  rw [prf2, if_pos rfl, pick_eq _ (padEnd_one _) e, lead_encode rid hr]
  exact streamOf_draw h _ k

theorem serve_spot (T₁ T₂ : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (i j : Sit) (u : Use) (h : Bool)
    (name : Bytes) (hn : name.length = 64) (y : String × List Bytes) (k : Fin (2 ^ 21))
    (hy : StreamId.input (u, h, .ofNat _ (Tri.point i), .ofNat _ (Tri.point j)) = some y) :
    (gs2 T₁ T₂ b₂ v (label y.1) (encode (name :: y.2))).draw (modulus h) k = side h (pickT T₁ T₂ b₂ (name.getD 0 0) i j u k) := by
  have e : Hit (label y.1) (encode (name :: y.2)) (i, j, u, h) := ⟨y, hy, rfl, encode_end _ _⟩
  rw [gs2, if_neg (input_labels hy).2.1, if_neg (input_labels hy).2.2, pick_eq _ (hit_one _ _) e, lead_encode name hn]
  exact streamOf_draw h _ k

theorem serve_wide (g : Oracles) (T₁ T₂ : Table Tri) (b₂ : Fin 256) (wd : Sit → Vals)
    (hw : ∀ j, wd j ∈ (fixed g drawWideMask).support) : ∃ v : Sit → Fin 4 → Stream, ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes,
      wideOf (fun x => gs2 T₁ T₂ b₂ v (label "draw")
        (encode [(gs2 T₁ T₂ b₂ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = wd j := by
  choose v hv using fun j => wide_reached g (wd j) (hw j)
  refine ⟨v, fun j => ⟨fun _ => Fin.ofNat 256 j.val, fun a b => ?_⟩⟩
  rw [← hv j]
  congr 1
  funext x
  have e : gs2 T₁ T₂ b₂ v (label "source") (encode [List.ofFn fun _ : Fin 64 => Fin.ofNat 256 j.val, a, b]) =
      fun _ => Fin.ofNat 256 j.val := by rw [gs2, if_pos rfl, R5.third_byte]
  rw [e, read_const, gs2, if_neg (by decide +kernel), if_pos rfl, (draw_places j x).1, (draw_places j x).2]

def hash2 (rid₁ rid₂ : Dig) (y : Bytes) : Dig := match decodeParts y with
  | some (w :: parts) => if w = label "rid" then (if parts.getD 1 [] = [4] then rid₂ else rid₁) else 0
  | _ => 0
theorem hash2_rid (rid₁ rid₂ : Dig) (parts : List Bytes) (hs : (encode (label "rid" :: parts)).length < 2 ^ 2037) :
    hashOf (hash2 rid₁ rid₂) "rid" parts = List.ofFn (if parts.getD 1 [] = [4] then rid₂ else rid₁) := by
  unfold hashOf hash2
  rw [decode_encode _ hs]
  simp
end MoulinMajority.ByteMove.PkWit.Pass.Mach
