import Moulin.Proof.Majority.Roster.FlatPlanGates
import MoulinUnaided.Proof.Whole.Flat.KeyByPlanAfter
open Moulin MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {g : Passed G} {z z' z₁ z₁' : State G} {t : Bool → State G}

theorem Gates.pick_not (h : gs.pick s r = some r') : gs.pick (!s) r = none :=
  Gates.pick_other (by rw [(Gates.pick_iff.1 h).2.1]; cases s <;> simp)
theorem Gates.pick_gate (h : gs.pick s r = some r') : ∃ g, gs[r]? = some g ∧ g.side = s :=
  let ⟨a, b, _⟩ := Gates.pick_iff.1 h; ⟨gs[r], List.getElem?_eq_getElem a, by rw [← b, Gates.side_of (List.getElem?_eq_getElem a)]⟩
theorem Seven.start (h : Seven gs x z t) (s : Bool) : Seven gs x z (update t s (t s)) := by rwa [update_eq_self]
theorem Seven.own (h : Seven gs x z (update t s z')) : Holding gs s z z' := by simpa using h.2 s
theorem Seven.step (h : Seven gs x z (update t s z')) (m : Marked gs x z₁) (own : Holding gs s z z' → Holding gs s z₁ z₁')
    (other : ∀ w, Holding gs (!s) z w → Holding gs (!s) z₁ w) : Seven gs x z₁ (update t s z₁') := by
  refine ⟨m, fun s' => ?_⟩
  by_cases e : s' = s
  · subst e; simpa using own h.own
  · have e' : s' = !s := by cases s <;> cases s' <;> simp_all
    subst e'
    have := h.2 (!s)
    rw [update_of_ne e] at this ⊢
    exact other _ this

theorem Seven.put (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (hg : gs[r]? = some g) (j : Party G) {a : PartyRun G}
    (ha : Shaped gs r g.makes a) : Seven gs x (z.put r j a) (update t s (z'.put r' j (gs.member a))) := by
  have lt := (Gates.pick_iff.1 hp).1
  refine h.step { h.1 with shaped := fun q g' e i => ?_, member := fun q e => ?_ }
    (fun k => { k with member := fun q q' e => ?_, member' := fun q e => ?_ }) fun w k => { k with member := fun q q' e => ?_ }
  · by_cases eq : q = r
    · subst eq
      cases hg.symm.trans e
      by_cases ei : i = j
      · subst ei; simpa [State.put] using ha
      · simpa [State.put, ei] using h.1.shaped q g hg i
    · simpa [State.put, eq] using h.1.shaped q g' e i
  · have : q ≠ r := by omega
    simpa [State.put, this] using h.1.member q e
  · by_cases eq : q = r
    · subst eq
      cases hp.symm.trans e
      funext i
      by_cases ei : i = j
      · subst ei; simp [State.put]
      · simp [State.put, ei, k.member q r' hp]
    · have : q' ≠ r' := fun e' => eq (Gates.pick_inj e (e' ▸ hp))
      simp [State.put, eq, this, k.member q q' e]
  · have := Gates.pick_lt hp
    have : q ≠ r' := by omega
    simpa [State.put, this] using k.member' q e
  · have : q ≠ r := fun e' => by rw [e', Gates.pick_not hp] at e; cases e
    simp [State.put, this, k.member q q' e]
theorem Seven.tag (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (j : Party G) (L : Seen G) (v : Option F) :
    Seven gs x { z with tags := (j, r, L, v) :: z.tags } (update t s { z' with tags := (j, r', L, v) :: z'.tags }) :=
  h.step { h.1 with tags := List.forall_mem_cons.2 ⟨(Gates.pick_iff.1 hp).1, h.1.tags⟩ }
    (fun k => { k with tags := by simp [hp, k.tags] }) fun w k => { k with tags := by simp [Gates.pick_not hp, k.tags] }
theorem Seven.echo (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (hg : gs[r]? = some g) (j : Party G) {a : PartyRun G}
    (ha : Shaped gs r g.makes a) (v : Option F) : Seven gs x (z.echo r j a v) (update t s (z'.echo r' j (gs.member a) v)) :=
  (h.put hp hg j ha).tag hp j a.seen v
theorem Seven.retag (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') {y l} (e : z.tags = y :: l) (hy : y.2.1 = r) (σ : F) :
    Seven gs x (CheckLayer.retag z σ) (update t s (CheckLayer.retag z' σ)) := by
  have tg : ∀ y' ∈ (CheckLayer.retag z σ).tags, y'.2.1 < gs.length := fun y' hy' => by
    simp only [CheckLayer.retag, e, List.modifyHead_cons, List.mem_cons] at hy'
    rcases hy' with rfl | m
    exacts [by simpa [hy] using h.1.tags y (by simp [e]), h.1.tags y' (by simp [e, m])]
  refine h.step { h.1 with tags := tg } (fun k => { k with tags := ?_ }) fun w k => { k with tags := ?_ }
  · simp [CheckLayer.retag, k.tags, e, hy, hp]
  · simp [CheckLayer.retag, k.tags, e, hy, Gates.pick_not hp]
theorem Seven.wrote (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (j : Party G) {key : StoredShare} (e : key.run = r)
    (w : gs.Wrote key) : Seven gs x { z with stored := (j, key) :: z.stored } (update t s { z' with stored := (j, gs.record key) :: z'.stored }) :=
  h.step { h.1 with recs := List.forall_mem_cons.2 ⟨w, h.1.recs⟩ }
    (fun k => { k with recs := by simp [e, hp, k.recs] }) fun w k => { k with recs := by simp [e, Gates.pick_not hp, k.recs] }
theorem Seven.store (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (hg : gs[r]? = some g) (j : Party G) (L : Seen G)
    {key : StoredShare} (e : key.run = r) (w : gs.Wrote key) : Seven gs x (z.store r j L key) (update t s (z'.store r' j L (gs.record key))) :=
  (h.echo hp hg j (a := ⟨L, .stored key⟩) ⟨e, w⟩ none).wrote hp j e w
theorem Seven.report (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (j : Party G) {key : StoredShare} (e : key.run = r)
    (w : gs.Wrote key) :
    Seven gs x { z with reports := (j, key) :: z.reports } (update t s { z' with reports := (j, gs.record key) :: z'.reports }) :=
  h.step { h.1 with reports := List.forall_mem_cons.2 ⟨w, h.1.reports⟩ }
    (fun k => { k with reports := by simp [e, hp, k.reports] }) fun w k => { k with reports := by simp [e, Gates.pick_not hp, k.reports] }
theorem Seven.opened (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') (hg : gs[r]? = some g) (hm : ¬ g.makes)
    {a : Request G} (e : a.run = r) (n : ℕ) : Seven gs x { z with requests := z.requests ++ [a], met := z.met + n }
      (update t s { z' with requests := z'.requests ++ [{ a with run := r' }], met := z'.met + n }) :=
  h.step { h.1 with waves := List.forall_mem_append.2 ⟨h.1.waves, by simpa [e, hg] using hm⟩ }
    (fun k => { k with waves := by simp [e, hp, k.waves], caps := ⟨k.caps.1, k.caps.2.1, Nat.add_le_add_right k.caps.2.2 n⟩ })
    fun w k => { k with waves := by simp [e, Gates.pick_not hp, k.waves], caps := ⟨k.caps.1, k.caps.2.1, k.caps.2.2.trans (Nat.le_add_right ..)⟩ }
theorem Marked.wave_side (h : Marked gs x z) (s : Bool) : ∀ a ∈ z.requests,
    ((gs.pick s a.run).map fun r => ({ a with run := r } : Request G)).isSome ↔ gs.side a.run = s := fun a ha => by
  obtain ⟨g, e, _⟩ := h.waves a ha
  simp [Gates.pick_isSome, (List.getElem?_eq_some_iff.1 e).1]
theorem Seven.wave (h : Seven gs x z (update t s z')) (hp : gs.pick s r = some r') {c : ℕ} {a b : Request G} (hc : z.requests[c]? = some a)
    (e : a.run = r) (e' : b.run = r) :
    Seven gs x (z.request c b) (update t s (z'.request (rank (z.requests.map fun a => gs.side a.run) c) { b with run := r' })) := by
  have wv : ∀ y ∈ (z.request c b).requests, ∃ g ∈ gs[y.run]?, ¬ g.makes := fun y hy => by
    rcases List.mem_or_eq_of_mem_set hy with m | q
    · exact h.1.waves y m
    · rw [q, e', ← e]; exact h.1.waves a (List.mem_of_getElem? hc)
  refine h.step { h.1 with waves := wv } (fun k => { k with waves := ?_ }) fun w k => { k with waves := ?_ }
  · simp only [State.request]
    rw [k.waves, set_rank (h.1.wave_side s) hc (by rw [e]; exact (Gates.pick_iff.1 hp).2.1) (by rw [e', hp]; rfl)]
  · simp only [State.request]
    rw [k.waves, set_other hc (by rw [e, Gates.pick_not hp]; rfl) (by rw [e', Gates.pick_not hp]; rfl)]

theorem Marked.length (h : Marked gs x z) : z.runs.length = gs.length := h.runs.length_eq.symm
theorem Marked.ran (h : Marked gs x z) (hg : gs[r]? = some g) : ∃ u, z.runs[r]? = some u ∧ Ran gs g u := by
  obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  have b : r < z.runs.length := h.length ▸ a
  exact ⟨z.runs[r], List.getElem?_eq_getElem b, h.runs.get a b⟩
theorem Holding.run (k : Holding gs s z z') (h : Marked gs x z) (hp : gs.pick s r = some r') :
    z'.runs[r']? = z.runs[r]?.map (gs.run r) := by
  rw [k.runs, Gates.getElem?_pick h.length (fun y => gs.run y.2 y.1) hp]
theorem Holding.length (k : Holding gs s z z') (h : Marked gs x z) : z'.runs.length = gs.count s := by
  rw [k.runs, Gates.length_pick h.length (fun y => gs.run y.2 y.1)]
theorem Holding.mem_tags (k : Holding gs s z z') (hp : gs.pick s r = some r') {j L v} : (j, r', L, v) ∈ z'.tags ↔ (j, r, L, v) ∈ z.tags := by
  rw [k.tags, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, q, y⟩, m, e⟩ => ?_, fun m => ⟨_, m, by simp [hp]⟩⟩
  obtain ⟨q', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
  cases e₂
  rwa [Gates.pick_inj hp e₁]
theorem Holding.tagged (k : Holding gs s z z') (hp : gs.pick s r = some r') (P L v) : z'.Tagged P r' L v ↔ z.Tagged P r L v := by
  simp only [State.Tagged, k.mem_tags hp]
theorem Holding.mem_recs (k : Holding gs s z z') {key : StoredShare} (hp : (gs.pick s key.run).isSome) (j : Party G) :
    (j, gs.record key) ∈ z'.stored ↔ (j, key) ∈ z.stored := by
  rw [k.recs, List.mem_filterMap]
  refine ⟨fun ⟨⟨i, y⟩, m, e⟩ => ?_, fun m => ⟨_, m, by obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 hp; simp [e]⟩⟩
  obtain ⟨q', e₁, e₂⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, e₃⟩ := Prod.mk.inj e₂
  rwa [← Gates.record_inj (by rw [e₁]; rfl) hp e₃]
theorem Holding.sh (k : Holding gs s z z') {key : StoredShare} (hp : (gs.pick s key.run).isSome) : z'.sh (gs.record key) = z.sh key := by
  funext j
  simp only [State.sh, show (gs.record key).run = gs.rank key.run from rfl,
    k.held _ _ (Gates.pick_iff.2 ⟨(Gates.pick_isSome.1 hp).1, (Gates.pick_isSome.1 hp).2, rfl⟩)]; rfl
theorem Holding.sq (k : Holding gs s z z') {key : StoredShare} (hp : (gs.pick s key.run).isSome) : z'.sq (gs.record key) = z.sq key := by
  funext j
  simp only [State.sq, show (gs.record key).run = gs.rank key.run from rfl,
    k.held _ _ (Gates.pick_iff.2 ⟨(Gates.pick_isSome.1 hp).1, (Gates.pick_isSome.1 hp).2, rfl⟩)]; rfl
@[simp] theorem Gates.run_seats (u : Run G) : (gs.run r u).parties = u.parties := by cases u <;> rfl
@[simp] theorem Gates.run_home (u : Run G) : (gs.run r u).home = u.home := by cases u <;> rfl
@[simp] theorem Gates.run_rid (u : Run G) : (gs.run r u).sid = u.sid := by cases u <;> rfl
@[simp] theorem Gates.run_row (u : Run G) : (gs.run r u).row = u.row := by cases u <;> rfl
@[simp] theorem Gates.member_seen (a : PartyRun G) : (gs.member a).seen = a.seen := rfl
theorem Marked.record_of (h : Marked gs x z) (hg : gs[r]? = some g) {key : StoredShare} (w : gs.Wrote key) (e : key.of = g.key) :
    (gs.record key).of = g.own ∧ gs.side key.run = g.side := by
  obtain ⟨g', e', k⟩ := w
  have := (h.keys g' (List.mem_of_getElem? e') g (List.mem_of_getElem? hg)).1 (k.trans e)
  exact ⟨(Gates.record_of e' k).trans this.2, (Gates.side_of e').trans this.1⟩
theorem Marked.run_of (h : Marked gs x z) (hg : gs[r]? = some g) {u : Run G} (hu : Ran gs g u) : (gs.run r u).of = g.own := by
  cases u with
  | keygen => simp [Gates.run, Run.of, hg]
  | batch P key => exact (h.record_of hg hu.2.2.2 hu.1).1
  | reshare P key => exact (h.record_of hg hu.2.2.2 hu.1).1
theorem Holding.moved (k : Holding gs s z z') (hp : gs.pick s r = some r') (j : Party G) (u : Run G) (w dq y yq) :
    z'.Moved r' j (gs.run r u) w dq y yq ↔ z.Moved r j u w dq y yq := by
  simp only [State.Moved, k.held _ _ hp, Gates.run_home]
end MoulinUnaided.Whole.Marking.Spot.Pairs
