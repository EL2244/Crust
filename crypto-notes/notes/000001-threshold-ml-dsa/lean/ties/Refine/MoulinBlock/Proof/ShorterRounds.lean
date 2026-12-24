import Refine.MoulinBlock.Proof.ShorterValues
import Refine.MoulinUnaided.Proof.Program.Order
import Block.Joined.Proof.Names.RunView
import MoulinUnaided.Proof.Names.Share
/-! # The rounds of key sessions at both sizes -/
noncomputable section
namespace Refine.MoulinBlock.Shorter
open Classical Function _root_.Moulin _root_.Block.Joined.Layout
open _root_.Block.Joined (Names.mem_order Names.nodup_order Names.opened_outs Params Job keyingOf dealtOf)
open _root_.MoulinUnaided (Layout.RowId Layout.Sign Layout.Mask Layout.View Layout.Lab Layout.Out Layout.placing Layout.steps)
open _root_.MoulinBlock.Engine (Setup)

section
variable {k : Kind} (hk : k.Deals)
include hk
theorem row_at {r : Layout.RowId} (h : r.Uses (kindDown k)) (i) : (upRow r).at k i = r.at (kindDown k) i := by
  cases r
  case gate | cell | digit | cover => exact (no_block hk _ h).elim
  all_goals rcases hk with rfl | rfl <;> simp [upRow, RowId.at, Layout.RowId.at, kindDown]
theorem mask_round {m : Layout.Mask} (h : m.Uses (kindDown k)) : (upMask m).round k = m.round (kindDown k) := by
  cases m
  case mask r i => exact congrArg Prod.fst (row_at hk h i)
  case left τ | right τ => cases τ <;> rfl
  case blind β => rcases β with _ | ⟨_ | ⟨_ | _⟩ | _, _, _, _⟩ | _ | _ <;> rfl
  all_goals rfl
end

variable {w : Layout.Sign → Fp} {V : View} (hk : V.k.Deals) {x : Layout.Lab}
include hk
theorem shows_up (x) : V.Shows (upLab x) ↔ (down w V).Shows x := by
  rcases x with m | c | _ | _ | _ | _
  · refine (and_congr_left' (mask_uses hk m)).trans (and_congr_right fun u =>
      and_congr (by rw [mask_round hk u]; rfl) (iff_of_true ?_ ?_))
    · rintro t i (⟨e, -⟩ | ⟨j, e⟩) <;> exact (not_block hk (e ▸ (mask_uses hk m).2 u :)).elim
    · rintro t i (⟨rfl, -⟩ | ⟨j, rfl⟩) <;> exact (no_block hk _ u).elim
  · exact cand_uses hk c
  · exact (keygen_iff hk).symm
  · exact iff_of_true hk (down_deals hk)
  · exact (keygen_iff hk).symm
  · exact (keygen_iff hk).symm
theorem round_up (h : (down w V).Shows x) : (upLab x).round V.k = x.round (kindDown V.k) := by
  cases x
  case tie m => exact mask_round hk h.1
  all_goals rfl
theorem lab_onto {y : Lab} (h : V.Shows y) : ∃ x, upLab x = y := by
  rcases y with m | c | x | x | x | x
  · obtain ⟨m, rfl⟩ := mask_onto hk h.1; exact ⟨.tie m, rfl⟩
  · obtain ⟨c, rfl⟩ := cand_onto hk h; exact ⟨.good c, rfl⟩
  exacts [⟨.o x, rfl⟩, ⟨.Y x, rfl⟩, ⟨.Δ x, rfl⟩, ⟨.cube x, rfl⟩]
theorem lab_place (h : (down w V).Shows x) :
    (upLab x).place (placing V.k) V.k = x.place (Layout.placing (kindDown V.k)) (kindDown V.k) := by
  rcases x with m | c | _ | _ | p | _
  · have u := h.1
    cases m
    case key r i l =>
      have := spot_up hk (x := .mask (.key r i 0)) u
      show [_, ((placing V.k).spot (upName (.mask (.key r i 0)))).1.val, ((placing V.k).spot (upName (.mask (.key r i 0)))).2.val, _] = _
      rw [this, if_pos hk, Layout.Lab.place, if_pos (down_deals hk)]; rfl
    case mask r i => exact congrArg Prod.snd (row_at hk u i)
    case tw => rfl
    case sg => exact (no_block hk _ u).elim
    case copy => exact u.elim fun _ h => (no_block hk _ h.1).elim
    case left τ | right τ =>
      cases τ
      · rfl
      · exact (no_block hk _ u).elim
    case blind β =>
      rcases β with ⟨_ | _ | _, _⟩ | ⟨_ | ⟨_ | _⟩ | _, _, _, _⟩ | _ | _
      case gram => rfl
      case pair.U | pair.cand.try => exact (no_block hk _ u).elim
      case pair.cand.key | round.good.key | round.cap =>
        simp only [upLab, upMask, upBlind, Lab.place, Layout.Lab.place, roundItem, _root_.MoulinUnaided.Layout.roundItem, keygen_iff hk]; rfl
      all_goals exact (no_block hk _ u.1).elim
  · cases c
    · exact (no_block hk _ h).elim
    · rfl
  · rfl
  · rfl
  · rcases p with _ | _ | _ <;> rfl
  · rfl

variable {n : ℕ} (hn : 4 ≤ n)
omit hk in
/-- The openings of a round at the smaller size. -/
abbrev order (w : Layout.Sign → Fp) (V : View) (n : ℕ) : List Layout.Lab := (down w V).order (Layout.placing (kindDown V.k)) n
theorem mem_up (x) : upLab x ∈ V.order (placing V.k) n ↔ x ∈ order w V n := by
  rw [Names.mem_order, _root_.MoulinUnaided.Proof.Names.mem_order, shows_up (w := w) hk]
  exact and_congr_right fun h => by rw [round_up hk h]; rfl
include hn
theorem rising : ((order w V n).map upLab).Pairwise fun x y => x.place (placing V.k) V.k < y.place (placing V.k) V.k := by
  have e : order w V n = _ := MoulinUnaided.Prog.order_eq (V := down w V) (down_valid hk) hn
  refine List.pairwise_map.2 ((e ▸ MoulinUnaided.Prog.round_rising (V := down w V) (down_valid hk) n :).imp_of_mem fun ha hb h => ?_)
  rw [lab_place hk (_root_.MoulinUnaided.Proof.Names.mem_order.1 ha).1, lab_place hk (_root_.MoulinUnaided.Proof.Names.mem_order.1 hb).1]
  exact h
theorem order_up : V.order (placing V.k) n = (order w V n).map upLab := by
  have rise := rising (w := w) hk hn
  have perm : (V.order (placing V.k) n).Perm ((order w V n).map upLab) :=
    (List.perm_ext_iff_of_nodup Names.nodup_order (rise.imp fun {a b} h (e : a = b) => by subst e; exact lt_irrefl _ h)).2 fun y =>
      ⟨fun h => by obtain ⟨x, rfl⟩ := lab_onto hk (Names.mem_order.1 h).1; exact List.mem_map_of_mem ((mem_up hk x).1 h),
        fun h => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact (mem_up hk x).2 hx⟩
  refine List.Perm.eq_of_pairwise (le := fun x y => x.place (placing V.k) V.k ≤ y.place (placing V.k) V.k) (fun a b ha hb h h' => ?_) ?_
    (rise.imp le_of_lt) perm
  · by_contra ne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (perm.subset ha)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rcases lt_trichotomy i j with l | rfl | l
    · exact absurd (List.pairwise_iff_getElem.1 rise i j hi hj l) (not_lt.2 h')
    · exact ne rfl
    · exact absurd (List.pairwise_iff_getElem.1 rise j i hj hi l) (not_lt.2 h)
  · refine (List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _).imp of_decide_eq_true
    · exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))
    · simpa using le_total _ _
theorem hear_up (v) : down w (V.hear (V.order (placing V.k) n) v) = (down w V).hear (order w V n) v := by
  refine congrArg (Layout.View.mk _ _ _ _) (funext fun x => ?_)
  show (if upLab x ∈ _ then _ else _) = if x ∈ _ then _ else _
  by_cases h : x ∈ order w V n
  swap; · rw [if_neg h, if_neg (mt (mem_up hk x).1 h)]; rfl
  rw [if_pos h, if_pos ((mem_up hk x).2 h)]
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have a := Names.nodup_order (V := V) (P := placing V.k) (n := n)
  rw [order_up (w := w) hk hn] at a ⊢
  rw [_root_.MoulinUnaided.Proof.Names.nodup_order.idxOf_getElem, ← List.getElem_map upLab (h := by simpa), a.idxOf_getElem]

omit hn
section
omit hk
attribute [local irreducible] _root_.MoulinUnaided.Layout.listed
theorem outs_told (P) (V : Layout.View) : (V.outs P).told = listed V.sh := by rw [Layout.View.outs]
theorem outs_held (P) (V : Layout.View) : (V.outs P).held = listed (P.form V.k ∘ V.held) := by rw [Layout.View.outs]
theorem outs_held' (P) (V : View) : (V.outs P).held = listed (P.form V.k ∘ V.held) := by rw [View.outs]
theorem told_down (P P') : MoulinUnaided.told ((down w V).outs P') = told (V.outs P) ∘ upLab := by
  unfold told MoulinUnaided.told
  rw [Names.opened_outs, outs_told, _root_.MoulinUnaided.Proof.Names.unlisted_listed (ι := Layout.Lab)]
  rfl
theorem rows_down (sh : Lab → Fp) (f : Out → Fp) : _root_.MoulinUnaided.Layout.moveFrom (sh ∘ upLab) (f ∘ upOut) = moveFrom sh f ∧
    _root_.MoulinUnaided.Layout.teeFrom (sh ∘ upLab) (f ∘ upOut) = teeFrom sh f ∧
    _root_.MoulinUnaided.Layout.entryFrom (sh ∘ upLab) (f ∘ upOut) = entryFrom sh f := ⟨rfl, rfl, rfl⟩
theorem handed [Params] {k : Kind} (hk : k.Deals) {Z C R} (t : Job Z C R) {Z' C' R'} (t' : _root_.MoulinUnaided.Joined.Job Z' C' R') (first sh f)
    (e : kindOf t = k) (e' : _root_.MoulinUnaided.Layout.kindOf t' = kindDown k) :
    keyingOf first t sh f = _root_.MoulinUnaided.Joined.keyingOf first t' (sh ∘ upLab) (f ∘ upOut) ∧
      ∀ x, dealtOf t sh x = _root_.MoulinUnaided.Joined.dealtOf t' (sh ∘ upLab) x := by
  obtain ⟨t⟩ := t; obtain ⟨t'⟩ := t'
  obtain ⟨a, b, c⟩ := rows_down sh f
  rcases hk with rfl | rfl <;> cases t <;> (try (cases e; done)) <;> cases t' <;> (try (cases e'; done))
  all_goals
    refine ⟨?_, fun _ => rfl⟩
    simp only [keyingOf, _root_.MoulinUnaided.Joined.keyingOf, a, b, c]
end
theorem kept_down (h : Holder) :
    MoulinUnaided.kept (holderDown h) ((down w V).outs (Layout.placing (kindDown V.k))) = kept h (V.outs (placing V.k)) ∘ upOut := by
  unfold kept MoulinUnaided.kept
  rw [outs_held, outs_held', _root_.MoulinUnaided.Proof.Names.listed_map (ι := Layout.Out), _root_.MoulinUnaided.Proof.Names.listed_map (ι := Out),
    _root_.MoulinUnaided.Proof.Names.unlisted_listed (ι := Layout.Out), _root_.MoulinUnaided.Proof.Names.unlisted_listed (ι := Out)]
  funext y
  simp only [comp_apply, ← Φ_held (w := w) hk, form_up hk, share_up]; rfl
theorem hands : Hands V.k (V.outs (placing V.k)) ((down w V).outs (Layout.placing (kindDown V.k))) := by
  intro _ Z C R t Z' C' R' t' h e e'
  rw [told_down (placing V.k), kept_down hk]
  exact handed hk t t' _ _ _ e e'
omit hk
theorem same_steps {G : Setup} (dst) : ∀ f n (V : View), V.k.Deals → 4 ≤ n → Same (G := G) (Hands V.k) (steps (placing V.k) dst f n V)
    (Layout.steps (Layout.placing (kindDown V.k)) dst f n (down w V))
  | 0, _, _, hk, _ => Option.Rel.some (hands hk)
  | f + 1, n, V, hk, hn => by
    refine ⟨rfl, rfl, ?_, fun h => ?_⟩
    · rw [order_up (w := w) hk hn, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      rw [comp_apply, comp_apply, ← Φ_told hk (_root_.MoulinUnaided.Proof.Names.mem_order.1 hx).1, form_up hk]; rfl
    · dsimp only
      rw [← hear_up hk hn]
      generalize e : V.hear _ h.v = W
      have k : W.k = V.k := e ▸ rfl
      have hW : W.k.Deals := k ▸ hk
      have g : W.Goods ↔ (down w W).Goods := and_congr ⟨fun a c u => a _ ((cand_uses hW c).2 u), fun a c u => by
        obtain ⟨c, rfl⟩ := cand_onto hW u; exact a c ((cand_uses hW c).1 u)⟩ (imp_congr_left (keygen_iff hW).symm)
      have c : W.Cubes ↔ (down w W).Cubes := imp_congr_left (keygen_iff hW).symm
      split_ifs with p q q
      · exact k ▸ same_steps dst f (n + 1) W hW (by omega)
      · exact (q ⟨p.1, fun e => g.1 (p.2.1 e), fun e => c.1 (p.2.2 e)⟩).elim
      · exact (p ⟨q.1, fun e => g.2 (q.2.1 e), fun e => c.2 (q.2.2 e)⟩).elim
      · exact Option.Rel.none
end Refine.MoulinBlock.Shorter
