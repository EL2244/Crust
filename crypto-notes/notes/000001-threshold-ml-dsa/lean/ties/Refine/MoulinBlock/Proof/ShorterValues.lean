import Refine.MoulinBlock.Proof.ShorterPlaces
import MoulinUnaided.Proof.Box.NatBase
/-! # The formulas of key sessions at both sizes -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function _root_.Moulin _root_.Moulin.Proof _root_.Block.Joined.Layout _root_.MoulinUnaided.Box
open _root_.MoulinUnaided (Layout.RowId Layout.Sign Layout.NumId Layout.Cmp Layout.View Layout.Lab Layout.Out Layout.Lin Layout.cell Layout.plain
  Layout.prod Layout.alpha Layout.whole Layout.slots Layout.paired Layout.masks Layout.atom)

/-- The opened squares of the signs of key generation, and any values w for the others. -/
def squares (w : Layout.Sign → Fp) (V : View) : Layout.Sign → Fp
  | .qm i j => V.sq (.qm i j) | .bit (.cand (.key c)) i a => V.sq (.bit (.cand (.key c)) i a) | s => w s
/-- The view at the smaller size. -/
def down (w : Layout.Sign → Fp) (V : View) : Layout.View := ⟨kindDown V.k, V.r, squares w V, V.g, V.sh ∘ upLab⟩
variable {w : Layout.Sign → Fp} (V : View)
theorem Φ_cell (m) : Φ (Layout.cell m) = cell (upMask m) := Φ_atom _
theorem Φ_plain (p) : Φ (Layout.plain p) = plain p := Φ_atom _
theorem Φ_prod (p) : Φ (Layout.prod p) = prod (upPr p) := Φ_atom _
theorem down_tie (m) : (down w V).tie m = V.tie (upMask m) := rfl
theorem Φ_bit {s} (h : (down w V).sq s = V.sq (upSign s)) : Φ ((down w V).bit s) = V.bit (upSign s) := by
  rw [Layout.View.bit, map_smul, map_add, Φ_one, Layout.View.sign, map_smul, Φ_atom, h]; rfl
theorem Φ_qm (i j) : Φ ((down w V).bit (.qm i j)) = V.bit (.qm i j) := Φ_bit V rfl
theorem Φ_cand (c i a) : Φ ((down w V).bit (.bit (.cand (.key c)) i a)) = V.bit (.bit (.cand (.key c)) i a) := Φ_bit V rfl
theorem Φ_square (β) : Φ ((down w V).square β) = V.square (upBlind β) := by
  simp only [Layout.View.square, map_smul, map_add, Φ_one, Φ_cell, Φ_prod]; rfl
theorem Φ_both (β x y) : Φ ((down w V).both β x y) = V.both (upBlind β) (Φ x) (Φ y) := by
  simp only [Layout.View.both, map_smul, map_sub, Φ_square]; rfl
theorem Φ_twins (r r' p) : Φ ((down w V).twins r r' p) = V.twins (upMask r) (upMask r') (upPr p) := by
  simp only [Layout.View.twins, map_smul, map_add, Φ_one, Φ_cell, Φ_prod]; rfl
theorem Φ_alpha (r l) : Φ (Layout.alpha r l) = alpha (upRow r) l := Φ_cell _
theorem Φ_key (c) : ((down w V).num (.cand (.key c))).map Φ = V.num (.cand (.key c)) := by
  simp only [Layout.View.num, Num.map, comp_def, Φ_both, Φ_cand]; rfl
theorem Φ_chosen (x) : ((down w V).chosen x).map Φ = V.chosen x := Φ_key V _
theorem Φ_segments {g : ℕ} (x : Num g Layout.Lin) (b : ℕ) (l : List (Fin g)) :
    (l.map (x.segment b)).map (Prod.map Φ Φ) = l.map ((x.map Φ).segment b) := by
  rw [List.map_map]; exact congrArg (l.map ·) (funext (map_segment Φ_one x b))
theorem Φ_round (c r) : ∀ j l, ((down w V).round c r j l).map (Prod.map Φ Φ) = V.round (upCmp c) r j (l.map (Prod.map Φ Φ))
  | _, [] | _, [_] => rfl
  | j, x :: y :: l => by
    rw [Layout.View.round, List.map_cons, Φ_round c r (j + 1) l, List.map_cons, List.map_cons, View.round]
    simp only [Prod.map, map_add, Φ_both, apply_ite Φ, map_zero, List.map_eq_nil_iff]; rfl
/-- A comparison of key generation. -/
def OfKey : Layout.Cmp → Prop | .good (.key _) | .cap .. => True | _ => False
theorem Φ_segs {c} (h : OfKey c) : ∀ r, ((down w V).segs c r).map (Prod.map Φ Φ) = V.segs (upCmp c) r
  | 0 => by
    rcases c with _ | ⟨_ | c⟩ | ⟨x, s⟩
    · cases h
    · cases h
    · exact (Φ_segments ..).trans (by rw [Φ_key]; rfl)
    · exact (Φ_segments ..).trans (by rw [Φ_chosen]; rfl)
  | r + 1 => by rw [Layout.View.segs, Φ_round, Φ_segs h r]; rfl
theorem Φ_getD (l : List (Layout.Lin × Layout.Lin)) (i : ℕ) : Prod.map Φ Φ (l.getD i 0) = (l.map (Prod.map Φ Φ)).getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]?
  · exact Prod.ext (map_zero Φ) (map_zero Φ)
  · rfl
theorem Φ_less {c} (h : OfKey c) : Φ ((down w V).less c) = V.less (upCmp c) := by
  rw [View.less, ← Φ_segs (w := w) V h, Layout.View.less]
  cases (down w V).segs c 5
  · exact map_zero Φ
  · rfl
theorem Φ_trit (i) : Φ ((down w V).trit i) = V.trit i := by
  simp only [Layout.View.trit, map_smul, map_sub, Φ_atom, Φ_prod]; rfl
theorem Φ_s : Φ ∘ (down w V).s.1 = V.s.1 ∧ Φ ∘ (down w V).s.2 = V.s.2 := by
  constructor <;> funext i <;> simp only [Layout.View.s, keyOn, comp_apply, map_smul, map_add, Φ_trit] <;> rfl
theorem Φ_slots (c) : Φ (Layout.whole (Layout.slots (down w V).s) c) = whole (slots V.s) c := by
  simp only [Layout.whole, Layout.slots, apply_ite Φ, map_nth, comp_ntts, (Φ_s V).1, (Φ_s V).2]; rfl
theorem Φ_gm (i) : Φ ((down w V).gm i) = V.gm i := by
  rw [Layout.View.gm, map_nth, comp_intt, View.gm]
  refine congrArg (fun x => nth (intt x) i) (funext fun e => ?_)
  simp only [Layout.paired, Block.Joined.Layout.paired, comp_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, map_add, map_smul, map_sum, poly,
    Layout.View.mirror, Φ_twins]
  rfl
theorem Φ_masks : (fun b a => Φ (Layout.masks b a)) = masks := funext₂ fun _ _ => Φ_cell _
theorem Φ_at (v : KeyVec Layout.Lin) (i) : Φ (v.at i) = KeyVec.at (fun b a => Φ (v b a)) i := by
  unfold KeyVec.at nth; split_ifs
  · rfl
  · exact map_zero Φ

variable {V} (hk : V.k.Deals)
include hk
theorem down_keygen : (down w V).k = .keygen ↔ V.k = .keygen := keygen_iff hk
theorem Φ_rowProd (r l i) : Φ ((down w V).rowProd r l i) = V.rowProd (upRow r) l (i.cast (up_size r)) := by
  rw [Layout.View.rowProd, map_add, map_smul, Φ_cell, Φ_prod, View.rowProd, place_up hk]; rfl
theorem Φ_v : (fun b a => Φ ((down w V).v b a)) = V.v := by
  unfold Layout.View.v View.v
  by_cases h : V.k = .keygen
  · rw [if_pos h, if_pos ((down_keygen hk).2 h)]
    funext b a
    simp only [KeyVec.of, apply_ite Φ, map_nth, (Φ_s V).1, (Φ_s V).2, show Φ ∘ (down w V).gm = V.gm from funext (Φ_gm V)]
  · rw [if_neg h, if_neg (mt (down_keygen hk).1 h), Φ_masks]
theorem Φ_tags (b c) : Φ ((down w V).tags b c) = V.tags b c := by
  simp only [Layout.View.tags, map_sum, map_smul, map_add, Φ_alpha, Φ_rowProd hk]; rfl
theorem base_up (p) : upName ((kindDown V.k).base p) = V.k.base p := by
  rcases hk with h | h <;> rw [h] <;> rcases p with (_ | _ | _) | _ <;> rfl
theorem Φ_base (p) : Φ ((down w V).base p) = V.base p := (Φ_atom _).trans (congrArg (fun x => atom (.cell x)) (base_up hk p))
theorem Φ_masked {r : Layout.RowId} (h : r.Uses (kindDown V.k)) (i) : Φ ((down w V).masked r i) = V.masked (upRow r) i := by
  have a : Φ ∘ Layout.alpha .tag = alpha .tag := funext (Φ_alpha .tag)
  cases r
  case gate | cell | digit | cover => exact (no_block hk _ h).elim
  case omega => exact map_zero Φ
  case tag => exact (Φ_at ..).trans (by rw [Φ_v hk]; rfl)
  case key b =>
    simp only [Layout.View.masked, apply_ite Φ, map_nth, a, comp_sub, show Φ ∘ (down w V).tags b = V.tags b from funext (Φ_tags hk b),
      show (Φ ∘ fun a => Layout.plain (.inl (.inr (.inr (b, a))))) = fun a => plain (.inl (.inr (.inr (b, a)))) from funext fun _ => Φ_plain _]
    rfl
  case tie =>
    rw [Layout.View.masked, map_nth, upRow, View.masked]
    by_cases e : V.k = .keygen
    · rw [if_pos e, if_pos ((down_keygen hk).2 e), (Φ_s V).1]
    · rw [if_neg e, if_neg (mt (down_keygen hk).1 e), ← Φ_masks]
      exact congrArg (nth · i) (funext fun _ => Φ_at ..)
  case bits =>
    refine (map_nth ..).trans (congrArg (nth · i) (funext fun x => ?_))
    simp only [comp_apply, Layout.View.passes, map_add, map_sub, Φ_less V (c := .cap x _) trivial, apply_ite Φ, Φ_one, map_zero]
    rfl
  case tz x =>
    have r : Φ ∘ (down w V).rest = V.rest := funext fun c => by
      simp only [comp_apply, Layout.View.rest, map_add, map_smul, map_sum, Φ_qm, ← (Φ_s (w := w) V).2, View.rest]
    have m : Φ ∘ meet (down w V).s.1 (down w V).rest x = meet V.s.1 V.rest x := funext fun y => by
      rw [← r, ← (Φ_s (w := w) V).1]; cases y <;> exact congrFun (comp_ntt Φ _) _
    simp only [Layout.View.masked, apply_ite Φ, map_nth, ← comp_assoc, m]; rfl
theorem ofKey {c : Layout.Cmp} (h : c.Uses (kindDown V.k)) : OfKey c := by
  rcases c with _ | ⟨_ | _⟩ | _
  exacts [no_block hk _ h, no_block hk _ h, trivial, trivial]
theorem Φ_told {x : Layout.Lab} (h : (down w V).Shows x) : Φ ((down w V).told x) = V.told (upLab x) := by
  rcases x with m | c | x | l | p | i
  · refine (map_sub ..).trans (congrArg₂ (· - ·) ?_ (Φ_cell m))
    have u := h.1
    cases m
    case key r _ l => exact Φ_alpha r l
    case mask r i => exact Φ_masked hk u i
    case tw => exact Φ_prod _
    case sg => exact (no_block hk _ u).elim
    case copy => exact u.elim fun _ h => (no_block hk _ h.1).elim
    case left τ | right τ =>
      cases τ
      · exact Φ_slots V _
      · exact (no_block hk _ u).elim
    case blind β =>
      cases β
      case pair n _ =>
        rcases n with _ | _ | _
        exacts [(no_block hk _ u).elim, (no_block hk _ u).elim, (map_add ..).trans (congrArg₂ (· + ·) (Φ_cand ..) (Φ_cand ..))]
      case gram => exact Φ_gm ..
      case join => exact (no_block hk _ u.1).elim
      case round c r j s =>
        show Φ (_ + _) = V.blinded (.round (upCmp c) r j s)
        simp only [View.blinded, ← Φ_segs (w := w) V (ofKey hk u.1), ← Φ_getD, map_add, apply_ite Φ, Prod.map]
  · exact Φ_less V (ofKey hk (c := .good c) h)
  · refine (map_add ..).trans (congrArg₂ (· + ·) ?_ ((map_val ..).trans (by rw [Φ_chosen])))
    simp only [Layout.View.tested, apply_ite Φ, Φ_gm, map_sum, Φ_square]; rfl
  · simp only [Layout.View.told, said, map_add, map_sum, map_smul, Φ_base hk]; rfl
  · refine (map_sub ..).trans (congrArg₂ (· - ·) ?_ (Φ_base hk _))
    rcases p with ⟨b, a⟩ | l | ⟨b, a⟩
    exacts [congrFun₂ (Φ_v hk) b a, Φ_alpha .tag l, Φ_tags hk b a]
  · simp only [Layout.View.told, Layout.View.cube, map_add, map_smul, Φ_atom, Φ_prod]; rfl
theorem Φ_held (y : Layout.Out) : Φ ((down w V).held y) = V.held (upOut y) := by
  have t (r : Layout.RowId) : upRow r = .tag ↔ r = .tag := by cases r <;> simp [upRow]
  cases y
  case key r l => exact Φ_alpha r l
  case mt => exact Φ_plain _
  case mask r i => simp only [Layout.View.held, View.held, upOut, apply_ite Φ, map_zero, Φ_cell, t]; rfl
  case prod r l i => simp only [Layout.View.held, View.held, upOut, apply_ite Φ, map_zero, Φ_rowProd hk, t]
end Refine.MoulinBlock.Shorter
