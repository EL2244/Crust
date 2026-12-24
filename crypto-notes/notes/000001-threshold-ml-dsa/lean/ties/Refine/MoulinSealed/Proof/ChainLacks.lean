import Refine.MoulinSealed.Statement.Chain
import Refine.MoulinSealed.Proof.Base
import Refine.MoulinMajority.Proof.Coordinator.Take
/-! # Silence, complaints and short messages -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {R : Reading G} {g : group.Group} {olds news : List (Party G)} {ms : Heard} {w : Party G → Option Bytes}

theorem Lists.grouped (h : Lists R g olds news) : Grouped R g olds news := ⟨h.rising, h.few, h.old, h.new, h.number⟩
/-- The places among are those of the parties A. -/
def At (L : List (Party G)) (among : List Usize) (A : List (Party G)) : Prop := among.map (fun p => L[p.val]?) = A.map some
theorem At.length {L A : List (Party G)} {among} (h : At L among A) : among.length = A.length := by simpa using congrArg List.length h
theorem At.get {L A : List (Party G)} {among} (h : At L among A) {r : ℕ} (hr : r < among.length) : L[among[r].val]? = some (A[r]'(h.length ▸ hr)) := by
  have := congrArg (·[r]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem (h.length ▸ hr : r < A.length)] using this
theorem start_spec (ms : Heard) (p : Usize) : sealed.chain.start ms p ⦃ r => match (ms.val[p.val]?).join with
    | none => r = none | some m => ∃ n b, r = some (n, b) ∧ n.val = m.val.length ∧ ∀ c, m.val = [c] → b = c ⦄ := by
  unfold sealed.chain.start
  dsimp only
  split
  · rw [spec_ok, List.getElem?_eq_none (by scalar_tac)]; rfl
  · have hp : p.val < ms.val.length := by scalar_tac
    step as ⟨o, eo⟩
    rw [List.getElem?_eq_getElem hp, ← eo]
    cases o with
    | none => exact (spec_ok _).2 rfl
    | some m =>
      dsimp only
      step as ⟨b, eb⟩
      split
      · exact (spec_ok _).2 ⟨_, _, rfl, by simp, fun c e => by simp_all⟩
      · have : 0 < m.val.length := by rcases e : m.val with _ | _ <;> simp_all
        step as ⟨x, ex⟩
        exact ⟨_, _, rfl, by simp, fun c e => by simp [ex, e]⟩
theorem blamed_bytes (set : List U8) (own : U8) (m : List U8) :
    blamed (nats set) own.val (bytes m) = match m with | [b] => if b ≠ own ∧ b ∈ set then some b.val else none | _ => none := by
  rcases m with _ | ⟨b, _ | _⟩ <;> simp only [bytes_cons, bytes_nil, blamed, byte_val]
  refine if_congr (and_congr (not_congr ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩) ?_) rfl rfl
  simp only [nats, List.mem_map]; exact ⟨fun ⟨a, h, e⟩ => UScalar.eq_of_val_eq e ▸ h, fun h => ⟨b, h, rfl⟩⟩
theorem lacks_lengths (set) (A : List (Party G)) (least) : (lacks set A w least).cheaters.length ≤ A.length ∧ (lacks set A w least).disputes.length ≤ A.length ∧
    (lacks set A w least).silent.length ≤ A.length :=
  ⟨by simpa [lacks] using List.length_filter_le _ _, List.length_filterMap_le _ _, by simpa [lacks] using List.length_filter_le _ _⟩
theorem default_found : select.Findings.Insts.CoreDefaultDefault.default ⦃ f => FoundIs f {} ⦄ := by
  rw [show select.Findings.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, none⟩ by
    simp [select.Findings.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, core.option.Option.Insts.CoreDefaultDefault.default]]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
theorem lacking_spec (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (set : Slice U8) {among : Slice Usize} {A} (ha : At (olds ++ news) among.val A)
    (few : A.length ≤ 256) {least : Slice Usize} {n : Party G → ℕ} (ll : least.val.length = A.length)
    (hl : ∀ r (h : r < least.val.length) (h' : r < A.length), ∀ m ∈ w A[r], m.length < least.val[r].val ↔ m.length < n A[r]) :
    sealed.chain.lacking g set among ms least ⦃ f => FoundIs f (lacks (nats set.val) A w n) ⦄ := by
  have la := ha.length; have big := usize_big
  unfold sealed.chain.lacking sealed.chain.lacking_loop
  refine spec_bind default_found fun f0 e0 => ?_
  refine index_loop _ (fun k f => FoundIs f (lacks (nats set.val) (A.take k) w n)) _ 0#usize among.len f0 (by simp) (by simpa [lacks] using e0) ?_ ?_
  · intro r it it' f hr u ⟨f1, f2, f3, f4⟩
    have hr' : r.val < among.val.length := by simpa using hr
    have hA : r.val < A.length := la ▸ hr'
    obtain ⟨b1, b2, b3⟩ := lacks_lengths (w := w) (nats set.val) (A.take r.val) n
    rw [← f1] at b1; rw [← f2] at b2; rw [← f3] at b3
    simp only [nats_length, List.length_map, List.length_take] at b1 b2 b3
    simp only [sealed.chain.lacking_loop.body, u, bind_tc_ok]
    step as ⟨p, ep⟩
    have at' := ha.get hr'
    rw [← ep] at at'
    refine spec_bind (h.grouped.point_spec at') fun own eo => ?_
    step as ⟨p', ep'⟩
    obtain rfl : p' = p := ep'.trans ep.symm
    refine spec_bind (start_spec ms p') fun o e => ?_
    have wj := (hw _ _ at').1
    have key (f' : select.Findings) (c d s) (one : lacks (nats set.val) [A[r.val]] w n = ⟨nats c, d.map fun p => (p.1.val, p.2.val), nats s⟩)
        (e1 : f'.cheaters.val = f.cheaters.val ++ c) (e2 : f'.disputes.val = f.disputes.val ++ d) (e3 : f'.silent.val = f.silent.val ++ s) (e4 : f'.misfit = none) :
        FoundIs f' (lacks (nats set.val) (A.take (r.val + 1)) w n) := by
      rw [List.take_succ_eq_append_getElem hA]
      refine ⟨?_, ?_, ?_, e4⟩
      · rw [e1, nats_append, f1, show nats c = _ from (congrArg Found.cheaters one).symm]; simp only [lacks, List.filter_append, List.map_append]
      · rw [e2, List.map_append, f2, show d.map _ = _ from (congrArg Found.disputes one).symm]; simp only [lacks, List.filterMap_append]
      · rw [e3, nats_append, f3, show nats s = _ from (congrArg Found.silent one).symm]; simp only [lacks, List.filter_append, List.map_append]
    rcases hm : (ms.val[p'.val]?).join with _ | m <;> rw [hm] at e wj
    · subst e
      dsimp only
      step as ⟨v, ev⟩
      exact ⟨_, rfl, key _ [] [] [own] (by generalize nats set.val = S; simp [lacks, wj, nats, eo]) (by simp) (by simp) ev f4⟩
    · obtain ⟨len, b, rfl, el, eb⟩ := e
      have bl := blamed_bytes set.val own m.val
      rw [eo] at bl
      have short (none' : blamed (nats set.val) (G.point A[r.val]) (bytes m.val) = none) : (do
          let i2 ← Slice.index_usize least r
          if len < i2 then do
            let v ← alloc.vec.Vec.push f.cheaters own
            ok (ControlFlow.cont (it', { f with cheaters := v }))
          else ok (ControlFlow.cont (it', f)) : Result (ControlFlow _ select.Findings)) ⦃ x => ∃ s', x = .cont (it', s') ∧ FoundIs s' (lacks (nats set.val) (A.take (r.val + 1)) w n) ⦄ := by
        step as ⟨i2, e2⟩
        have iff := hl r.val (by omega) hA (bytes m.val) (by simp [wj])
        rw [← e2, bytes_length, ← el] at iff
        split
        · step as ⟨v, ev⟩
          have : m.val.length < n A[r.val] := el ▸ iff.1 (by scalar_tac)
          exact ⟨_, rfl, key _ [own] [] [] (by generalize nats set.val = S at *; simp [lacks, wj, nats, eo, none', this]) ev (by simp) (by simp) f4⟩
        · have : ¬ m.val.length < n A[r.val] := fun c => by have := iff.2 (el ▸ c); scalar_tac
          exact (spec_ok _).2 ⟨_, rfl, key _ [] [] [] (by generalize nats set.val = S at *; simp [lacks, wj, nats, none', this]) (by simp) (by simp) (by simp) f4⟩
      simp only [uncurry_apply_pair]
      split
      · obtain ⟨c, ec⟩ := List.length_eq_one_iff.1 (show m.val.length = 1 by scalar_tac)
        obtain rfl := eb c ec
        rw [ec] at bl
        simp only [Std.lift, bind_tc_ok]
        refine spec_bind (Coordinator.blames_eq set own _) fun t et => ?_
        have et : t = true ↔ b ≠ own ∧ b ∈ set.val := by simpa using et
        split
        · step as ⟨v, ev⟩
          have yes : blamed (nats set.val) (G.point A[r.val]) (bytes m.val) = some b.val := by rw [ec, bl]; exact if_pos (et.1 ‹_›)
          exact ⟨_, rfl, key _ [] [(own, b)] [] (by generalize nats set.val = S at *; simp [lacks, wj, nats, yes, eo]) (by simp) ev (by simp) f4⟩
        · exact short (by rw [ec, bl]; exact if_neg (mt et.2 ‹_›))
      · refine short (bl.trans ?_)
        split
        · rename_i c _ _ e; exact absurd (UScalar.eq_of_val_eq (by simp [el, e])) c
        · rfl
  · intro it it' f u hf
    simp only [sealed.chain.lacking_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [la])] at hf⟩
theorem is_empty_spec {f : select.Findings} {x} (h : FoundIs f x) : sealed.chain.is_empty f ⦃ b => b = true ↔ x = {} ⦄ := by
  obtain ⟨c, d, s⟩ := x
  obtain ⟨rfl, rfl, rfl, -⟩ := h
  unfold sealed.chain.is_empty
  step as ⟨b, eb⟩
  split
  · step as ⟨b1, e1⟩
    split
    · step as ⟨b2, e2⟩; simp_all [nats]
    · exact (spec_ok _).2 (by simp_all [nats])
  · exact (spec_ok _).2 (by simp_all [nats])
theorem answers_spec (wide : Usize.max = 2 ^ 64 - 1) (h : Lists R g olds news) (hw : Hears (olds ++ news) ms w) (set : Slice U8) (hand : Slice Octets) {t : Party G → Bytes}
    (e : owned hand.val = (olds ++ news).map t) :
    sealed.chain.handed g set hand ms ⦃ f => FoundIs f (answers (nats set.val) ((olds ++ news).filter (t · ≠ [])) w) ⦄ := by
  have cap (j) (hj : j ∈ (olds ++ news).filter (t · ≠ [])) (m) (hm : m ∈ w j) : m.length < 2 ^ 63 :=
    let ⟨_, hp⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_filter hj); (hw _ _ hp).2 m hm
  rw [show answers (nats set.val) ((olds ++ news).filter (t · ≠ [])) w = lacks (nats set.val) ((olds ++ news).filter (t · ≠ [])) w fun _ => 2 ^ 63 from
    congrArg (Found.mk · _ _) (congrArg _ (List.filter_congr fun j hj => decide_eq_decide.2 (exists_congr fun m => and_congr_right fun hm => (and_iff_left (cap j hj m hm)).symm)))]
  have few := h.few; have big := usize_big
  have len : hand.val.length = (olds ++ news).length := by simpa [owned] using congrArg List.length e
  unfold sealed.chain.handed sealed.chain.handed_loop
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec Usize × alloc.vec.Vec Usize) => At (olds ++ news) x.1.val (((olds ++ news).take k).filter (t · ≠ [])) ∧
    x.2.val = List.replicate x.1.val.length core.num.Usize.MAX) (fun x => At (olds ++ news) x.1.val ((olds ++ news).filter (t · ≠ [])) ∧
    x.2.val = List.replicate x.1.val.length core.num.Usize.MAX) 0#usize hand.len _ (by simp) ⟨by simp [At], rfl⟩ ?_ ?_) ?_
  · rintro r it it' ⟨a, n⟩ hr u ⟨h1, h2⟩
    have hr' : r.val < hand.val.length := by simpa using hr
    have la := h1.length
    have := List.length_filter_le (fun j => decide (t j ≠ [])) ((olds ++ news).take r.val)
    simp only [List.length_take] at this
    dsimp only at h1 h2 la
    simp only [sealed.chain.handed_loop.body, u, bind_tc_ok]
    step as ⟨v, ev⟩
    have tv : t ((olds ++ news)[r.val]'(len ▸ hr')) = bytes v.val := by
      have := congrArg (·[r.val]?) e
      simpa [owned, List.getElem?_eq_getElem hr', List.getElem?_eq_getElem (len ▸ hr'), ev, -List.map_append, eq_comm] using this
    step as ⟨b, eb⟩
    rw [List.take_succ_eq_append_getElem (len ▸ hr'), List.filter_append]
    split
    · refine (spec_ok _).2 ⟨_, rfl, ?_, h2⟩
      rw [List.filter_singleton, tv]; simp_all
    · step as ⟨a1, e1⟩
      have : n.val.length < Usize.max := by rw [h2]; simp; omega
      step as ⟨n1, e2⟩
      refine ⟨_, rfl, ?_, by simp [e1, e2, h2, List.replicate_succ']⟩
      rw [List.filter_singleton, tv, show decide (bytes v.val ≠ []) = true by rcases hv : v.val with _ | _ <;> simp_all]
      simp only [At, e1, List.map_append, cond_true] at h1 ⊢
      rw [h1]; simp [List.getElem?_eq_getElem (len ▸ hr')]
  · rintro it it' ⟨a, n⟩ u hx
    simp only [sealed.chain.handed_loop.body, u, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len])] at hx⟩
  · rintro ⟨a, n⟩ ⟨h1, h2⟩
    refine lacking_spec h hw set (by simpa using h1) ((List.length_filter_le _ _).trans few) (by simp [h2, h1.length]) fun r a1 a2 m hm => ?_
    have := cap _ (List.getElem_mem a2) m hm
    have : (n.deref.val[r]).val = Usize.max := by simp [h2, core.num.Usize.MAX]
    omega
end Refine.MoulinSealed
