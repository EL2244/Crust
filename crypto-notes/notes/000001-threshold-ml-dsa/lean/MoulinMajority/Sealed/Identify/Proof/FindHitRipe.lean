import MoulinMajority.Sealed.Identify.Proof.FindHitCut
import MoulinMajority.Sealed.Identify.Proof.FindRowJudge
/-! # A hit at the end shows at the salt -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (pairOf)
open MoulinMajority.Find (BadOf totalsOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α : Type} {D : Form G V} {t : Task G}

theorem mem_partners {i j : Party G} : i ∈ partners t j ↔ i ∈ t.parties.erase j ∧ (t.slots ≠ 0 ∨ j ∈ t.dealers ∨ i ∈ t.dealers) := by
  simp [partners, others]
/-- The totals read the streams of partners alone. -/
theorem totals_partners (hG : G.Ok) (hb : t.Batch) {o o' : Party G → PartyState G}
    (h : ∀ j ∈ t.parties \ G.corrupt, (o j).received = (o' j).received ∧ ∀ i ∈ partners t j, (o j).streams i = (o' j).streams i) :
    totalsOf t o = totalsOf t o' := by
  have hn : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
  funext b n
  by_cases k : t.slots = 0
  · simp only [totalsOf, k, if_true, Find.totals]
    refine congrArg (fun v : Vals => (v n).1) (Find.through_congr (fun j hj => ?_) 0)
    obtain ⟨hr, hs⟩ := h j (Find.core_plain hn hj).2
    unfold Plan.points
    split_ifs
    swap; · rfl
    unfold Plan.outputs
    congr 2
    funext x
    refine sum_congr rfl fun i hi => ?_
    have di := List.mem_toFinset.1 hi
    by_cases e : i = j
    · subst e
      have : (o i).curve t i b = (o' i).curve t i b := by
        funext x
        refine Find.through_congr (fun l hl => ?_) _
        have h1 : l ∈ t.holders b := List.mem_toFinset.1 (seeded_subset hG hb.1 b di hl)
        have h2 : l ≠ i := fun e => not_mem_seeded hG hb.1 b di (List.mem_toFinset.1 (e ▸ hl))
        rw [hs l (mem_partners.2 ⟨mem_erase.2 ⟨h2, ((Find.seats_facts hG hb.1 hn).2.2.2.2 b).2.2.2.1 l h1⟩, .inr (.inl di)⟩)]
      simp only [if_true, this]
    · simp only [if_neg e, hr, hs i (mem_partners.2 ⟨mem_erase.2 ⟨e, Find.dealers_old t i di⟩, .inr (.inr di)⟩)]
  · have pts (j) (hj : j ∈ Packed.core t b) : Packed.points t j (o j) b = Packed.points t j (o' j) b := by
      obtain ⟨hr, hs⟩ := h j (Find.core_mem hj).2
      have held (l) (hl : l ∈ Packed.holders t b) : l ∈ t.parties := by
        have := (mem_sort _).1 hl
        cases b; exacts [this, t.keepers_subset this]
      have poly : Packed.poly t j (o j) b = Packed.poly t j (o' j) b := by
        funext x g
        unfold Packed.poly through
        refine sum_congr rfl fun l hl => ?_
        have := mem_erase.1 (mem_sdiff.1 hl).1
        simp only [hs l (mem_partners.2 ⟨mem_erase.2 ⟨this.1, held l (List.mem_toFinset.1 this.2)⟩, .inl k⟩)]
      have : (Packed.outputs t fun i => if i = j then Packed.poly t j (o j) b (G.point j) else Moulin.Engine.nth (((o j).streams i).2 (.point b))) =
          Packed.outputs t fun i => if i = j then Packed.poly t j (o' j) b (G.point j) else Moulin.Engine.nth (((o' j).streams i).2 (.point b)) := by
        funext x
        refine sum_congr rfl fun i hi => ?_
        by_cases e : i = j
        · simp only [if_pos e, poly]
        · simp only [if_neg e, hs i (mem_partners.2 ⟨mem_erase.2 ⟨e, hi⟩, .inl k⟩)]
      unfold Packed.points; rw [this, hr]
    simp only [totalsOf, k, if_false]
    cases b
    all_goals
      simp only [Packed.values, through, Bool.false_eq_true, if_false, if_true, Finset.sum_apply, Pi.smul_apply, Packed.pointsOf]
      exact congrArg Prod.fst (sum_congr rfl fun j hj => by rw [pts j hj])
theorem bad_true (hG : G.Ok) (hb : t.Batch) {o b : Party G → PartyState G} {x : Party G → Bool → Party G → Vals} (bad : BadOf t (totalsOf t o))
    (hr : ∀ j ∈ t.parties \ G.corrupt, t.receives 1 0 (x j) = t.receives 1 0 (o j).received)
    (hs : ∀ j ∈ t.parties \ G.corrupt, ∀ i ∈ partners t j, (o j).streams i = (b j).streams i) : BadOf t (totalsOf t fun j => { b j with received := x j }) := by
  have hn : t.receivers = ∅ := by obtain ⟨-, S, key, K, rfl⟩ := hb; rfl
  rw [totals_partners hG hb (o := o) (o' := fun j => { o j with streams := (b j).streams }) fun j hj => ⟨rfl, hs j hj⟩] at bad
  refine Find.badOf_congr (o := fun j => { o j with streams := (b j).streams }) hn (fun j hj => ?_) bad
  exact ⟨rfl, hr j hj⟩
theorem fold_deal {β : Type} (f : β → Bool → Party G → Vals) (l : List β) {y} (h : l[1]? = some y) :
    t.receives 1 0 (l.zipIdx.foldl (fun x y => t.receives y.2 x (f y.1)) 0) = t.receives 1 0 (f y) := by
  induction l using List.reverseRecOn with
  | nil => cases h
  | append_singleton l a ih =>
    rw [Find.fold_hands]
    rcases Nat.lt_trichotomy l.length 1 with c | c | c
    · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)] at h; cases h
    · rw [← c, List.getElem?_concat_length] at h; cases h; rw [c, Find.hands_hands]
    · rw [Find.hands_later c, ih ((List.getElem?_append_left c).symm.trans h)]
theorem at_number {β : Type} {f : β → ℕ} {l : List β} {n} (h : l.map f = (List.range n).reverse) {x} (m : x ∈ l) : l.reverse[f x]? = some x := by
  obtain ⟨i, e⟩ := List.getElem?_of_mem (List.mem_reverse.2 m)
  have : (List.range n)[i]? = some (f x) := by rw [← List.reverse_reverse (List.range n), ← h, ← List.map_reverse, List.getElem?_map, e]; rfl
  obtain ⟨_, u⟩ := List.getElem?_eq_some_iff.1 this
  rw [List.getElem_range] at u; rw [← u]; exact e
theorem along_run {o : Table G} {P : Split.Trace G → α → Prop} (p : Split.Opened D α) : ∀ L (z : Traced D), Split.Along (fun _ _ => True) P p L →
    L.map (·.1) = z.2.map (·.1) → ∀ r ∈ (fixed o (p.serve tracing z)).support, ∃ L', P L' r.1 ∧ L'.map (·.1) = r.2.2.map (·.1) := by
  induction p with
  | ret a => intro L z h e r m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨L, h, e⟩
  | draw q f ih => intro L z h e r m; obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b L z (h b mb) e r m
  | ask x f ih =>
    intro L z h e r m
    replace m : r ∈ (fixed o (tracing x z >>= fun y => (f y.1).serve tracing y.2)).support := m
    rw [fixed_bind] at m
    obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rcases x with x | x <;> simp only [tracing, fixed_map, PMF.mem_support_map_iff] at my <;> obtain ⟨u, -, rfl⟩ := my
    exacts [ih _ L (u.2, z.2) (h _ trivial) e r m, ih _ _ _ (h u) (by simp [e]) r m]
theorem one_not_mem {s : Shot G} {g g' : Config (layered D)} (h : Stepped s g g') {j} (hj : j ∈ s.t.parties \ G.corrupt)
    (nd : (ages g'.log j s.h.rid).Nodup) : 1 ∉ ages g.log j s.h.rid := fun u => by
  obtain ⟨new, e, -, st⟩ := h
  obtain ⟨run, x, y, n, m⟩ := st j hj
  rw [ages, e, List.filterMap_append] at nd
  exact List.disjoint_of_nodup_append nd (List.mem_filterMap.2 ⟨_, m, by simp⟩) u
theorem budget_back {s : Shot G} {g g' : Config (layered D)} (h : Stepped s g g') (b : Budget g'.log) : Budget g.log := fun i run x y t rid k n m => by
  obtain ⟨new, e, -, -⟩ := h
  obtain ⟨j, mj, c, nd⟩ := b i run x y t rid k n (e ▸ List.mem_append_right _ m)
  refine ⟨j, mj, fun u => c (show _ ∈ _ from e ▸ List.mem_append_right _ u), nd.sublist ?_⟩
  rw [ages, ages, e]; exact List.Sublist.filterMap _ (List.sublist_append_right ..)
theorem ripe_of_hit (traces : Traces) (hG : G.Ok) {dec} (B : Cheaters D) {n k} (w : Sure.World D) {y g} (base : Sure.Base w (g, []))
    {r} (m : r ∈ (fixed w.o ((B.opened dec n y).serve tracing (g, []))).support) (h : eval w.o (hit k r.1 r.2.1)) :
    ∃ x ∈ r.2.2.reverse[k]?, Ripe x.1 x.2.log fun i => (x.2.state i).2 := by
  obtain ⟨last, shots, shown⟩ := traces G V D dec B n w y g hG base r m
  obtain ⟨L, ⟨logs, -⟩, eL⟩ := along_run _ [] _ (Split.opened_logs dec B n y) rfl r m
  simp only [hit, eval_bind, eval_pure] at h
  obtain ⟨h, budget⟩ := h
  unfold entry at h
  rcases e : r.1.2.shown.find? (fun x => decide (x.h.no = k)) with _ | d <;> rw [e] at h
  · exact h.elim
  simp only [Option.elim, eval_bind, eval_pure, eval_each] at h
  obtain ⟨binds, meets, batch, few, bad⟩ := h
  have md := List.mem_of_find?_eq_some e
  have no : d.h.no = k := by simpa using List.find?_some e
  obtain ⟨x, mx, nx, st⟩ := shown d md
  obtain ⟨x', mx', fo⟩ := logs.follows d md
  have nos : r.2.2.map (·.1.h.no) = (List.range L.length).reverse := by
    rw [← logs.nos]; exact ((List.map_map (g := fun s : Shot G => s.h.no) (f := Prod.fst)).symm.trans (congrArg _ eL.symm)).trans List.map_map
  have at₁ := at_number nos mx
  have same : x'.1 = x.1 := by
    have a := congrArg (Option.map Prod.fst) (at_number logs.nos mx'); have b := congrArg (Option.map Prod.fst) at₁
    rw [← List.getElem?_map, List.map_reverse] at a b
    rw [eL, fo.no, ← nx, b] at a; exact (Option.some.inj a).symm
  rw [nx, no] at at₁
  obtain ⟨-, m', ok⟩ := shots x mx
  have et : x.1.t = d.t := same ▸ fo.task
  have er : x.1.h.rid = d.h.rid := same ▸ fo.rid
  have sub {j} (hj : j ∈ x.1.t.signers \ G.corrupt) : j ∈ x.1.t.parties \ G.corrupt := mem_sdiff.2 ⟨x.1.t.keepers_subset (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  obtain ⟨j₀, h₀⟩ := card_pos.1 ((Nat.succ_pos _).trans_le (honest_keepers hG (et ▸ batch.1 : x.1.t.Ok)))
  have good : ∃ q ∈ x.1.t.signers, Good r.2.1.log q x.1.h.rid := by
    obtain ⟨new, e, -, u⟩ := st
    obtain ⟨run, a, b, c, mm⟩ := u j₀ (sub h₀)
    exact budget _ _ _ _ _ _ _ _ (e ▸ List.mem_append_left _ mm)
  obtain ⟨q, mq, cq, nd⟩ := good
  have hq : q ∈ x.1.t.signers \ G.corrupt := mem_sdiff.2 ⟨mq, fun u => cq ((last.bad q).2 u)⟩
  have : Nonempty (Sessions.Batch G) := ⟨⟨q, ⟨d.t, []⟩, ⟨0, 0, 0⟩, [], none, none⟩⟩
  have : Nonempty (Proc G) := ⟨{ t := d.t, source := 0, nonce := 0 }⟩
  have : Nonempty (Outgoing G (PartyState G)) := ⟨{}⟩
  dsimp only [Sure.ShotOk] at ok
  choose! held a b s pa live ta ra _ _ _ da _ _ ba own _ _ keys using ok
  refine ⟨x, at₁, budget_back st budget, et ▸ batch, et ▸ few, ⟨q, hq, one_not_mem st (sub hq) nd⟩, b, fun j hj => ⟨a j, pa j hj, live j hj, ta j hj, ra j hj, da j hj, ba j hj⟩, ?_⟩
  obtain ⟨y₁, e₁, -, hand⟩ := fo.deal
  rw [same] at hand
  rw [et] at *
  refine bad_true (b := fun j => (b j).own) hG batch bad (fun j hj => ?_) fun j hj i hi => ?_
  · rw [Row.own_at (mem_sdiff.1 hj).1, ← hand j]
    exact (fold_deal (fun y : (Party G → Message G) × View G => (y.2.priv j).received) _ e₁).symm
  · have mj := (mem_sdiff.1 hj).1
    have ks := (Row.meets_at meets mj).2
    rw [← fo.keys, same, keys j hj, ta j hj, ra j hj, er] at ks
    have : d.key j i = Sure.runKey w j i d.h.rid := Row.key_one binds mj hi (List.map_inj_left.1 ks i hi)
    rw [Row.own_at mj, own j hj, ra j hj, er]
    simp only [if_pos hi, Sure.streams]
    rw [← this]
end MoulinMajority.Sealed.Identify.Hit
