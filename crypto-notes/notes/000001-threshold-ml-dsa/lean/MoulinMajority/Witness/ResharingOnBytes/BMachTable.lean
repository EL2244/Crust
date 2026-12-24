import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.ResharingOnBytes.BLow
import MoulinMajority.Witness.ResharingOnBytes.MTableDraw
import MoulinMajority.Witness.ResharingOnBytes.MTableSpot
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Byte
open MoulinMajority.ByteMove.Hand (Tri Sit kit Streams pick pick_eq pick_none Hit hit_one padEnd padEnd_one streamOf streamOf_draw side input_labels wide_reached)

theorem encode_end (p : Bytes) (l : List Bytes) : encode l <:+ encode (p :: l) := by
  rw [encode_cons]
  exact List.suffix_append _ _
theorem read_const (c : Fin 256) : Stream.read (fun _ => c) 0 64 = List.replicate 64 c := by
  refine List.eq_replicate_iff.2 ⟨by simp [Stream.read], fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have := List.mem_range.1 hi
  exact dif_pos (by omega)
def e3 (i : Fin 3) : Sit := ⟨i.val, by have := i.2; simp only [Tri, Witness.trio]; omega⟩
def seatAt (b : Fin 256) : Sit := Fin.ofNat 6 b.val
theorem wide_tail : ∀ c : Fin 4, Fin.ofNat 4 ((encode [text "wide", le 2 c]).getD 8 0).val = c := by decide +kernel
theorem draw_places (j : Sit) (c : Fin 4) : let y := encode [List.replicate 64 (Fin.ofNat 256 j.val), text "wide", le 2 c]
    seatAt (y.getD 3 0) = j ∧ Fin.ofNat 4 (y.getD 75 0).val = c := by
  intro y
  have e : y = ([Fin.ofNat 256 2, 2, 0] ++ List.replicate 64 (Fin.ofNat 256 j.val)) ++ encode [text "wide", le 2 c] := by
    simp only [y, encode_cons (List.replicate 64 _), List.length_replicate, show lenBytes 64 = 2 by decide +kernel,
      show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel]; try rfl
  have j6 : j.val < 6 := j.2
  refine ⟨?_, ?_⟩
  · rw [e, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp only [List.getElem_append_right (show [Fin.ofNat 256 2, (2 : Fin 256), 0].length ≤ 3 from le_rfl), List.getElem_replicate]
    exact Fin.ext (by simp [seatAt, Fin.val_ofNat]; try omega)
  · rw [e, List.getD_append_right _ _ _ _ (by simp)]
    simpa using wide_tail c
theorem third_byte (c : Fin 256) (l : List Bytes) : (encode (List.ofFn (fun _ : Fin 64 => c) :: l)).getD 3 0 = c := by
  rw [encode_cons, List.length_ofFn, show lenBytes 64 = 2 by decide +kernel, show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel,
    List.ofFn_succ]
  rfl

def HitS (w y : Bytes) (x : StreamId) : Prop := ∃ p, x.input = some p ∧ label p.1 = w ∧ encode p.2 <:+ y
theorem hitS_one (w y : Bytes) (x x' : StreamId) (h : HitS w y x) (h' : HitS w y x') : x = x' := by
  obtain ⟨p, hp, hw, hy⟩ := h
  obtain ⟨p', hp', hw', hy'⟩ := h'
  have hl : label p.1 = label p'.1 := hw.trans hw'.symm
  have e1 : p.1 = p'.1 := List.inj_on_of_nodup_map labels_apart (input_ok hp).1 (input_ok hp').1 hl
  have e2 : encode p.2 = encode p'.2 := by
    refine Hand.ends_eq hy hy' ?_
    rw [input_eq] at hp hp'
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.1 hp'
    obtain ⟨s, hs, es⟩ := Hand.encode_two x.2.2.1 x.2.2.2 t.2
    obtain ⟨s', hs', es'⟩ := Hand.encode_two x'.2.2.1 x'.2.2.2 t'.2
    dsimp only at hy hy' e1 ⊢
    rw [es] at hy ⊢
    rw [es'] at hy' ⊢
    have a := Hand.tag_ends (x.1, x.2.1) (x'.1, x'.2.1)
    have b := Hand.tag_ends (x'.1, x'.2.1) (x.1, x.2.1)
    rw [ht, ht'] at a b
    simp only [Option.all_some, e1, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, List.isSuffixOf_iff_suffix] at a b
    rw [List.length_append, List.length_append, hs, hs']
    rcases List.suffix_or_suffix_of_suffix ((List.suffix_append _ _).trans hy) ((List.suffix_append _ _).trans hy') with c | c
    · rw [a.resolve_right fun n => n c]
    · rw [b.resolve_right fun n => n c]
  exact inputs_apart _ _ _ _ hp hp' hl e2
def Mod (y : Bytes) (h : Bool) : Prop := encode [le 8 (modulus h)] <:+ y
theorem mod_length : ∀ h : Bool, (encode [le 8 (modulus h)]).length = 10 := by decide +kernel
theorem mod_inj : ∀ h h' : Bool, encode [le 8 (modulus h)] = encode [le 8 (modulus h')] → h = h' := by decide +kernel
theorem mod_one (y : Bytes) (h h' : Bool) (a : Mod y h) (b : Mod y h') : h = h' :=
  mod_inj _ _ (Hand.ends_eq a b ((mod_length h).trans (mod_length h').symm))
def gs2 (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (w y : Bytes) : Stream :=
  if w = label "source" then fun _ => y.getD 3 0
  else if w = label "draw" then v (seatAt (y.getD 3 0)) (Fin.ofNat 4 (y.getD 75 0).val)
  else if y.getD 3 0 = b₂ then pick (HitS w y) fun x => streamOf x.2.1 0
  else pick (Hit w y) fun x => streamOf x.2.2.2 (T (e3 x.1) (e3 x.2.1) x.2.2.1)
def prf2 (T : Table Tri) (b₂ : Fin 256) (w y : Bytes) : Stream :=
  if w = label "pad" then (if y.getD 3 0 = b₂ then pick (Mod y) fun h => streamOf h 0
    else pick (padEnd · <:+ y) fun x => streamOf x.2.2 (T (e3 x.1) (e3 x.2.1) .online))
  else if w = label "run" then fun _ => y.getD 3 0 else 0

theorem gs2_audit (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) (y : Bytes) : gs2 T b₂ v (label "audit") y = 0 := by
  rw [gs2, if_neg (by decide +kernel), if_neg (by decide +kernel)]
  split_ifs
  · exact pick_none _ fun x ⟨p, hp, hw, _⟩ => (input_labels hp).1 hw
  · exact pick_none _ fun x ⟨p, hp, hw, _⟩ => (input_labels hp).1 hw
theorem prf2_echo (T : Table Tri) (b₂ : Fin 256) (y : Bytes) : prf2 T b₂ (label "echo") y = 0 := by
  rw [prf2, if_neg (by decide +kernel), if_neg (by decide +kernel)]
theorem prf2_run (T : Table Tri) (b₂ : Fin 256) (ys : List Bytes) : (prf2 T b₂ (label "run") (encode ys)).read 0 64 = mark ys := by
  rw [prf2, if_neg (by decide +kernel), if_pos rfl, read_const]; rfl
def streams2 (T : Table Tri) (b₂ : Fin 256) (v : Sit → Fin 4 → Stream) : Streams :=
  ⟨gs2 T b₂ v, prf2 T b₂, gs2_audit T b₂ v, prf2_echo T b₂⟩

theorem lead_encode (p : Bytes) (hp : p.length = 64) (l : List Bytes) : (encode (p :: l)).getD 3 0 = p.getD 0 0 := by
  obtain ⟨a, rest, rfl⟩ : ∃ a rest, p = a :: rest := by
    cases p with
    | nil => simp at hp
    | cons a rest => exact ⟨a, rest, rfl⟩
  rw [encode_cons, hp, show lenBytes 64 = 2 by decide +kernel, show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel]
  rfl
theorem mark_lead (ys : List Bytes) : (mark ys).getD 0 0 = (encode ys).getD 3 0 := rfl
theorem mark_length (ys : List Bytes) : (mark ys).length = 64 := List.length_replicate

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

theorem serve_wide (g : Oracles) (T : Table Tri) (b₂ : Fin 256) (wd : Sit → Vals)
    (hw : ∀ j, wd j ∈ (fixed g drawWideMask).support) : ∃ v : Sit → Fin 4 → Stream, ∀ j, ∃ c : Fin 64 → Fin 256, ∀ a b : Bytes,
      wideOf (fun x => gs2 T b₂ v (label "draw")
        (encode [(gs2 T b₂ v (label "source") (encode [List.ofFn c, a, b])).read 0 64, text "wide", le 2 x])) = wd j := by
  choose v hv using fun j => wide_reached g (wd j) (hw j)
  refine ⟨v, fun j => ⟨fun _ => Fin.ofNat 256 j.val, fun a b => ?_⟩⟩
  rw [← hv j]
  congr 1
  funext x
  have e : gs2 T b₂ v (label "source") (encode [List.ofFn fun _ : Fin 64 => Fin.ofNat 256 j.val, a, b]) =
      fun _ => Fin.ofNat 256 j.val := by rw [gs2, if_pos rfl, third_byte]
  rw [e, read_const, gs2, if_neg (by decide +kernel), if_pos rfl, (draw_places j x).1, (draw_places j x).2]
end MoulinMajority.ByteMove.Hand.Mach
