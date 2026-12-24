import Refine.Gyre.Proof.LeadObject
/-! # The rounds aside, the dealings and the start keep the form of the specification's coordinator -/
noncomputable section
namespace Refine.Gyre
open Common Classical
open _root_.Gyre _root_.Gyre.Party
variable {O : Oracles} {d : Lead} {S A L : Prop}

/-- One reply for each served party. -/
def arranged (d : Lead) (r : List (ℕ × Option Bytes)) : List (ℕ × Option Bytes) :=
  d.served.map fun i => (i, ((r.filter (·.1 = i)).findSome? (·.2)).filter (· ≠ []))
theorem arranged_fst (d : Lead) (r) : (arranged d r).map (·.1) = d.served := by simp [arranged, Function.comp_def]
theorem arranged_short {r : List (ℕ × Option Bytes)} (h : ∀ x ∈ r, ∀ b ∈ x.2, b.length < 2 ^ 40) :
    ∀ x ∈ arranged d r, ∀ b ∈ x.2, b.length < 2 ^ 40 := fun x hx b hb => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some (Option.filter_eq_some_iff.1 hb).1
  exact h y (List.mem_filter.1 hy).1 b e
theorem served_members (h : Firm O d) (hs : d.side ≠ .attest) : Among d.served d.members ∧ (d.side = .again → ∀ i ∈ d.served, i ∈ d.lacking) := by
  unfold Lead.served
  cases e : d.side
  · exact ⟨h.members.self.sub List.filter_sublist, nofun⟩
  · exact absurd e hs
  · exact ⟨h.members.self.sub List.filter_sublist, fun _ i hi => by simpa using (of_decide_eq_true (List.mem_filter.1 hi).2).1⟩
theorem SortedBy.ans {r s} (h : SortedBy d r s) (hr : Among (r.map (·.1)) d.members) (hb : ∀ x ∈ r, ∀ b ∈ x.2, b.length < 2 ^ 40) :
    Ans s.2 s.1 ∧ Among s.2.lacking d.members := by
  have e : s.2.members = d.members := by rw [h.noted.rest]
  refine ⟨⟨e ▸ hr.sub h.answers, fun x hx => ⟨(h.bodies x hx).1, ?_⟩⟩, hr.sub h.lacking⟩
  obtain ⟨h1, y, hy, e⟩ := h.bodies x hx
  cases q : y.2 with
  | none => rw [q] at e; exact absurd e.symm h1
  | some b => rw [q] at e; exact e ▸ hb y hy b q
theorem Ans.merge {a b : Party.Answers} (ha : Ans d a) (hb : Ans d b) (h : ∀ x ∈ a, ∀ y ∈ b, x.1 ≠ y.1) :
    Ans d (a.merge b fun x y => x.1 < y.1) := by
  refine ⟨⟨?_, fun i hi => ?_⟩, fun x hx => (List.mem_merge.1 hx).elim (ha.2 x) (hb.2 x)⟩
  · have h1 := List.pairwise_map.1 ha.1.1; have h2 := List.pairwise_map.1 hb.1.1
    clear ha hb
    rw [List.pairwise_map]
    induction a generalizing b with
    | nil => simpa using h2
    | cons x a iha =>
      induction b with
      | nil => simpa using h1
      | cons y b ihb =>
        obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h1
        obtain ⟨q1, q2⟩ := List.pairwise_cons.1 h2
        have ne := h x (List.mem_cons_self ..) y (List.mem_cons_self ..)
        rw [List.cons_merge_cons]
        split <;> rename_i c <;> simp only [decide_eq_true_eq] at c
        · exact List.pairwise_cons.2 ⟨fun z hz => (List.mem_merge.1 hz).elim (p1 z) fun m =>
            (List.mem_cons.1 m).elim (· ▸ c) fun m => c.trans (q1 z m), iha (fun u hu => h u (List.mem_cons_of_mem _ hu)) p2 h2⟩
        · have c : y.1 < x.1 := by omega
          exact List.pairwise_cons.2 ⟨fun z hz => (List.mem_merge.1 hz).elim (fun m =>
            (List.mem_cons.1 m).elim (· ▸ c) fun m => c.trans (p1 z m)) (q1 z), ihb (fun u hu v hv => h u hu v (List.mem_cons_of_mem _ hv)) q2⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    exact (List.mem_merge.1 hx).elim (fun m => ha.1.2 _ (List.mem_map_of_mem m)) fun m => hb.1.2 _ (List.mem_map_of_mem m)
/-- What a handler of answers starts from. -/
structure Sorted (O : Oracles) (d : Lead) (a : Party.Answers) (S A L : Prop) : Prop extends Open O d where
  (ans : Ans d a) (none : d.log.length ≤ 2 → d.objections = []) (summing : S → d.mode ≠ .dealing)
  (asked : A → 3 < d.log.length ∧ d.vouched.1 + 1 < d.log.length) (locked : L → 3 ≤ d.log.length)
  (dealing : d.mode = .dealing → d.lacking = [])
theorem stage_noted {d' : Lead} (n : Noted d d') {P : Prop} (h : (d.mode = .dealing → Undealt d ∧ P) ∧ (d.mode ≠ .dealing → Tested' d)) :
    (d'.mode = .dealing → Undealt d') ∧ (d'.mode ≠ .dealing → Tested' d') := by
  have l := n.length
  rw [n.rest]
  unfold Undealt Tested' at *
  dsimp only
  rw [l]
  exact ⟨fun e => (h.1 e).1, h.2⟩
/-- After the replies are sorted, with no round aside. -/
theorem Tidy.sorted (h : Tidy O d S A L) (hm : d.mode ≠ .over) (hs : d.side = .none) {r} (hb : ∀ x ∈ r, ∀ b ∈ x.2, b.length < 2 ^ 40)
    (hq : d.mode = .running → d.locked = true → ∀ k, d.plan ≠ .ask k) :
    let s := d.sort O (arranged d r)
    Sorted O s.2 s.1 S A L ∧ (s.2.lacking ≠ [] → s.2.vouched.1 + 1 = s.2.log.length → Tidy O { s.2 with held := s.1, side := .attest } S A L) := by
  intro s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h.live hm
  have sb : SortedBy d _ s := sorted_by d (arranged d r)
  have sv := (served_members h.toFirm (by rw [hs]; nofun)).1
  obtain ⟨a1, a2⟩ := sb.ans (arranged_fst d r ▸ sv) (arranged_short hb)
  have n := sb.noted; have l := n.length
  have f := h.toFirm.noted n a2
  have st := stage_noted n h4
  have one (e : s.2.log.length = 1) : s.2.lacking = [] := by
    by_contra c
    obtain ⟨e1, he, hh⟩ := sb.first c
    obtain ⟨e2, he', hh', -⟩ := h.start
    rw [← l, e] at he
    exact hh ((Option.some.inj (he.symm.trans he')) ▸ hh')
  have md : s.2.mode = d.mode := by rw [n.rest]
  have k : Sorted O s.2 s.1 S A L := ⟨⟨f, by rw [n.rest]; exact hs, by rw [n.rest]; exact h1, h2.noted n, st⟩, a1,
    by rw [l, n.rest]; exact h3, by rw [n.rest]; exact h5, by rw [l, n.rest]; exact h6, l ▸ h7, fun c => one (l.trans (h4.1 (md ▸ c)).1.1)⟩
  refine ⟨k, fun c v => ⟨{ f with }, fun _ => ⟨k.noGifts, k.tagged, k.none, ?_, k.summing, k.asked, k.locked,
    fun _ => ⟨a1, sb.apart (arranged_fst d r ▸ sv.nodup), v, fun e => c (one (by rw [← v, e])), by rw [n.rest]; exact hq⟩⟩⟩⟩
  exact ⟨fun q => absurd (k.dealing q) c, st.2⟩
/-- After the replies of the second round aside are sorted and joined to those held. -/
theorem Tidy.rejoined (h : Tidy O d S A L) (hm : d.mode ≠ .over) (hs : d.side = .again) {r} (hb : ∀ x ∈ r, ∀ b ∈ x.2, b.length < 2 ^ 40) :
    let s := d.sort O (arranged d r)
    Ans s.2 s.1 ∧ Ans s.2 s.2.held ∧ Firm O s.2 ∧
      Sorted O { s.2.name s.2.lacking with held := [], side := .none } (s.2.held.merge s.1 fun x y => x.1 < y.1) S A L := by
  intro s
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.live hm
  obtain ⟨b1, b2, -⟩ := h8 (by rw [hs]; nofun)
  have sb : SortedBy d _ s := sorted_by d (arranged d r)
  obtain ⟨sv, sl⟩ := served_members h.toFirm (by rw [hs]; nofun)
  obtain ⟨a1, a2⟩ := sb.ans (arranged_fst d r ▸ sv) (arranged_short hb)
  have n := sb.noted; have l := n.length
  have f := h.toFirm.noted n a2
  have hh : Ans s.2 s.2.held := by rw [n.rest]; exact b1
  have n' := n.trans (noted_name s.2 s.2.lacking)
  refine ⟨a1, hh, f, ⟨{ f.name _ with }, rfl, by rw [n.rest]; exact h1, (h2.noted n' :), (stage_noted n' h4 :)⟩, hh.merge a1 fun x hx y hy e => ?_,
    fun c => by rw [n.rest]; exact h3 (l ▸ c), by rw [n.rest]; exact h5, fun c => ?_, fun c => l ▸ h7 c, fun c => ?_⟩
  · rw [n.rest] at hx
    exact b2 x hx (e ▸ sl hs _ (arranged_fst d r ▸ sb.answers.subset (List.mem_map_of_mem hy)))
  · have e : s.2.vouched = d.vouched := by rw [n.rest]
    show 3 < s.2.log.length ∧ s.2.vouched.1 + 1 < s.2.log.length
    rw [l, e]; exact h6 c
  · have md : s.2.mode = d.mode := by rw [n.rest]
    rw [(h4.1 (md ▸ c)).2] at hs; cases hs
end Refine.Gyre
