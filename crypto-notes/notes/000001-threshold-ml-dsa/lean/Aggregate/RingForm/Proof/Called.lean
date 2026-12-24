import Aggregate.Circuit.Proof.Fidelity.BuiltReg
import Aggregate.Circuit.Proof.Fidelity.ShownVerifier
import Aggregate.Circuit.Statement.Fidelity.InnerEnd
import Aggregate.Outer.Proof.Entries.Map
import Aggregate.Outer.Proof.KeyLists.Top
import Aggregate.RingForm.Proof.Keyed
open Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.InnerGame Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle Compressed

/-!
# The calls of registration under the ring form's keys

`Built.words_of` and `called_of` for a system whose class carries another key.
-/

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.Pinned Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Placement
open Aggregate.Iop.KeyLists Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Circuit Aggregate.Iop.InnerGame Aggregate.Iop.WalkGame
open Aggregate.Iop.Fields (K E4)

variable {Nw : ℕ}

theorem words_of_key {β : Type} {v : List ℕ} {ys : List (Shown.System β)} {y : Shown.System β} {D : DB (Oracle.Cell Shown.sorts) Shown.sorts.Val}
    (ok : Shown.Ok ys doms) (hy : y ∈ ys) {T : Tree} (hx : T.x ∈ classes) (hk : y.kind = Pinned.kind (rekey T.x v))
    (hA : ∀ c ∈ T.cells limbs, Agrees limbs D c) {st : Start Shown.sorts} (ha : y.kind.Admits st)
    (hs : st.salt = T.salt) {n : ℕ} (hc : input (T.descriptor limbs n) = input
      (y.kind.pre.map Fields.word ++ cut (y.kind.words 0 st.msg) y.kind.cls.before.length y.kind.coms)) :
    (Events.Hashed (Shown.game ys doms) D (.first st) fun p =>
      if (Shown.game ys doms).isCom st p then some (T.word limbs p) else none) ∧
    IsC0 (wordOfCell (foldReader ys)) ((y.kind.head st).on [] T.rows)
      ((InnerGame.reading (innerReader ys doms) (foldReader ys)).rows st (fun p => {T.word limbs p}) 0) := by
  have hkind := kindOf_eq ok hy ha
  have hhead := head_eq (d := doms) hkind
  have hp : (y.kind.head st).pins = T.x.pins := by rw [hk]; rfl
  obtain ⟨ts, e₀⟩ : ∃ r, trees (innerReader ys doms).labels ((y.kind.head st).on [] 0) = T.shape :: r := by
    refine ⟨(trees (innerReader ys doms).labels ((y.kind.head st).on [] 0)).tail, ?_⟩
    rw [trees, show ((y.kind.head st).on [] 0).pins = T.x.pins from hp]
    rfl
  have htrees : (InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st = T.shape :: ts := by
    simp only [InnerGame.reading, hhead, Option.elim_some, e₀]
  have hadm : (InnerGame.reading (innerReader ys doms) (foldReader ys)).admits st := by
    simp [InnerGame.reading, hhead]
  have spr : Spread (T.shape :: ts) _ := e₀ ▸ Shown.spread _ _
  have hcoms : y.kind.coms = 1 + 7 * 2 ^ T.x.pins.capLog := by rw [hk]; rfl
  have hpre : y.kind.pre = T.x.c.descPre := by rw [hk]; rfl
  rw [hpre, hcoms] at hc
  refine ⟨hashed_any (ts := ts) hx rfl (fun _ => rfl) (fun _ => rfl)
    (fun p => (if_pos hadm).trans (htrees ▸ rfl))
    (fun p => ⟨fun h => htrees ▸ h.2, fun h => ⟨hadm, htrees ▸ h⟩⟩) (fun e he => ?_) hA hs,
    isC0_any ys hx spr hp rfl fun i ⟨p, hl⟩ => ?_⟩
  · have le : 0 + 2 ^ T.x.pins.capLog ≤ WalkGame.entries (T.shape :: ts) 0 :=
      spr.entries_le (j := 0) (t := T.shape) rfl
    show (if (InnerGame.reading (innerReader ys doms) (foldReader ys)).admits st then List.take
      (WalkGame.entries ((InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st) 0)
      ((innerReader ys doms).caps st 0 st.msg) else [])[e]? = _
    rw [if_pos hadm, htrees, List.getElem?_take_of_lt (by omega)]
    simp only [innerReader, hkind, Option.elim_some, if_true, hcoms, cap_of hx hc]
    exact List.getElem?_append_left (by
      simp only [digests, List.length_map, List.length_range, cap_length]; omega)
  · have h : ∃ ws p, locate ((InnerGame.reading (innerReader ys doms) (foldReader ys)).trees st) p =
        some (0, [], i) ∧ ws ∈ ({T.word limbs p} : Set Shown.sorts.Ws) := ⟨_, p, htrees ▸ hl, rfl⟩
    rw [Reading.rows, dif_pos h]
    obtain ⟨q, hq, e⟩ := h.choose_spec
    exact ⟨q, htrees ▸ hq, e⟩

theorem called_key {β : Type} {v : List ℕ} {F₀ F : Fixed Nw} {ys : List (Shown.System β)} {y : Shown.System β} {x : Row}
    {l : Lst} {ps : List Vals} {σ : Salt} {D : DB (Oracle.Cell Shown.sorts) Shown.sorts.Val}
    (h1 : F.absent = F₀.absent) (h2 : F.eA = F₀.eA) (h3 : F.root = (built limbs F₀).root)
    (ok : Shown.Ok ys doms) (hy : y ∈ ys) (hx : x ∈ classes) (hk : y.kind = Pinned.kind (rekey x v))
    (hn : x.c.n = (classOf l.length).ln) (hN : 16335 ≤ Nw) (hl : ¬ Refuses l)
    (hA : ∀ c ∈ regCells limbs F₀ (l.map Prod.fst) ps σ, Agrees limbs D c) :
    Called F ys doms D l ps (build F 0x77 l ps σ) (classOf l.length) y
      (regCall limbs F₀ (l.map Prod.fst) ps σ) (fun t => (tree F₀ (l.map Prod.fst) ps σ t).rows) := by
  obtain ⟨-, b1, b2, -⟩ := build_reads Nw F 0x77 l ps σ hN (by norm_num) hl
  have len : l.length ≤ 16320 := by_contra fun a => hl (.inr (.inl (not_le.1 a)))
  have hold := (index_class.1 _ len).1
  have kl : (l.map Prod.fst).length = l.length := List.length_map _
  obtain ⟨c, hc⟩ : ∃ c, c = regCall limbs F₀ (l.map Prod.fst) ps σ := ⟨_, rfl⟩
  have dep : c.depth = (classOf l.length).lc - (classOf l.length).ln := by rw [hc, ← kl]; rfl
  have com : ∀ t, c.com t = if 0 < (classOf l.length).indices l.length t then some (input
      ((tree F₀ (l.map Prod.fst) ps σ t).descriptor limbs ((classOf l.length).indices l.length t)))
      else none := fun t => by
    rw [hc]; simp only [regCall]; rw [shard_eq h1]; rfl
  have mem : ∀ t w, c.com t = some w → ∀ a ∈ cell c.salt 0 0x1d w.1 ::
      (tree F₀ (l.map Prod.fst) ps σ t).cells limbs, Agrees limbs D a := fun t w hw a ha => by
    have lt : t < 2 ^ c.depth := by
      have p : 0 < (classOf l.length).indices l.length t := by_contra fun n => by
        rw [com, if_neg n] at hw; cases hw
      have q : (classOf l.length).H * t < l.length := by
        have := (lt_min_iff.1 p).2; omega
      rw [dep]
      exact lt_of_mul_lt_mul_left (q.trans_le hold.2.2) (Nat.zero_le _)
    refine hA a (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (hc ▸ lt), ?_⟩))
    rw [← hc, hw]; exact ha
  rw [← hc]
  refine ⟨⟨?_, dep⟩, ?_, fun t ht => ?_, fun t bm M clear hM => ?_, fun t st ha hs hcom => ?_⟩
  · have h6 : (chunks8 (List.ofFn σ)).length = 7 := MessageClaim.chunks8_length 56 _ List.length_ofFn
    rw [b2, hc, inK]
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, List.length_mapIdx, h6])
    intro i i1 i2
    have : i < (chunks8 (List.ofFn σ)).length := by rw [List.length_ofFn] at i1; omega
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_mapIdx, List.getElem_map]
    show Fields.word (cleared i ((chunks8 (List.ofFn σ)).getD i 0).toFin).val = _
    rw [List.getD_eq_getElem _ _ this]
  · rw [reg_dig (G := Shown.game ys doms) rfl (fun t _ w hw => mem t w hw _ List.mem_cons_self) (fun h hh j hj => hA _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨h, List.mem_range.2 (hc ▸ hh),
        List.mem_map.2 ⟨j, List.mem_range.2 (hc ▸ hj), by rw [hc]⟩⟩))) _ le_rfl 0 (by positivity)]
    refine congrArg some (funext fun i => ?_)
    rw [b1, h3, hc]
    exact (Shown.word_num _).symm.trans (congrArg Fields.word (Nat.mod_eq_of_lt (num_lt _)).symm)
  · rw [com, if_pos (show 0 < (classOf l.length).indices l.length t from ht)]; exact Option.some_ne_none _
  · show Decode.Derived _ _ ⟨rowsOf F₀.eA (shard F₀ _ ps t), _, _, _⟩
    rw [shard_eq h1, h2]
    refine derived_rows _ _ (fun i hi => ?_) _ _ _ hM
    have hi' : i < (classOf l.length).indices l.length t := hi
    have q : (classOf l.length).index t i < l.length := by
      have := (lt_min_iff.1 hi').2; unfold Shape.index; omega
    show (if i < (classOf l.length).indices l.length t then (l.map Prod.fst).getD _ [] else _).length = _
    rw [if_pos hi', List.getD_eq_getElem _ _ (kl ▸ q), List.getElem_map]
    exact by_contra fun a => hl (.inr (.inr (.inr (.inr (.inr ⟨_, List.getElem_mem _, a⟩)))))
  · have tx := tree_class hx F₀ (l.map Prod.fst) ps σ t (kl ▸ hn)
    have := hcom
    rw [com] at this
    split_ifs at this
    rw [hc]
    exact words_of_key ok hy (tree_mem ..) (tx ▸ hk) (fun a ha => mem t _ hcom a (List.mem_cons_of_mem _ ha))
      ha (hs.trans (hc ▸ rfl)) (Option.some.inj this)

end Aggregate.Iop.Fidelity.Built
