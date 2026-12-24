import ExactSeeds.Robust.Statement.Standard
import ExactSeeds.Robust.Proof.TopApprovedFront
import ExactSeeds.Robust.Proof.Requests
import Common.Tools.Law
/-! A signed message on points is admitted, and more honest holders than the corrupt ones were asked to approve it. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
namespace Approval
variable {Γ : Profile} {C S : Finset (Fin Γ.N)} {m : Bytes} {τ : Type} {st st' : State Γ τ}

variable (S m) in
/-- If party j approves the message or has a run on it, then it lies in the set. -/
def Fair (j : Fin Γ.N) (p : Local Γ) : Prop := (m ∈ p.approves → j ∈ S) ∧ ∀ x ∈ p.runs, x.req.msg = m → j ∈ S
variable (C S m) in
def Good (st : State Γ τ) : Prop := (∀ j, Fair S m j (st.party j)) ∧ (m ∈ st.signed → Γ.admits m ∧ Γ.f + 1 ≤ #(S \ C))

theorem approves_act (p : Local Γ) (n x s) : (p.act n x s).approves = p.approves := by
  unfold Local.act
  dsimp only
  split <;> rfl
theorem Fair.of {j} {p p' : Local Γ} (h : Fair S m j p) (a : p'.approves = p.approves)
    (r : ∀ x ∈ p'.runs, ∃ y ∈ p.runs, x.req = y.req) : Fair S m j p' :=
  ⟨a ▸ h.1, fun x hx => let ⟨y, hy, e⟩ := r x hx; e ▸ h.2 y hy⟩
theorem Fair.set {j n} {p p' : Local Γ} {x y : Run Γ} (h : Fair S m j p) (r : p'.runs = p.runs.set n x)
    (hy : p.runs[n]? = some y) (e : x.req = y.req) (a : p'.approves = p.approves) : Fair S m j p' :=
  h.of a fun z hz => (List.mem_or_eq_of_mem_set (r ▸ hz)).elim (fun k => ⟨z, k, rfl⟩) fun k => ⟨y, List.mem_of_getElem? hy, k ▸ e⟩
theorem Good.same (h : Good C S m st) (p : st'.party = st.party) (s : st'.signed = st.signed) : Good C S m st' := by
  unfold Good at *
  rwa [p, s]
theorem Good.put (h : Good C S m st) {i} {p : Local Γ} (e : st'.party = update st.party i p) (s : st'.signed = st.signed)
    (f : Fair S m i p) : Good C S m st' := by
  refine ⟨fun j => ?_, s ▸ h.2⟩
  rw [e]
  by_cases k : j = i
  · subst k; rwa [update_self]
  · rw [update_of_ne k]; exact h.1 j
/-- A quorum on a request for the message holds enough honest members of the set. -/
theorem Good.quorum (h : Good C S m st) (hC : #C ≤ Γ.f) {r : Request Γ} (e : r.msg = m) (q : Quorum C st r) : Γ.f + 1 ≤ #(S \ C) := by
  have sub : {j ∈ r.O | j ∈ C ∨ ∃ x ∈ (st.party j).runs, x.req = r} ⊆ C ∪ S \ C := fun j hj => by
    by_cases c : j ∈ C
    · exact mem_union_left _ c
    · obtain ⟨x, hx, k⟩ := (mem_filter.1 hj).2.resolve_left c
      exact mem_union_right _ (mem_sdiff.2 ⟨(h.1 j).2 x hx (k ▸ e), c⟩)
  have := (le_trans q (card_le_card sub)).trans (card_union_le _ _)
  omega

theorem good_memory {Q : Type} {R : Q → Type} {ρ : Rule} {cap : ℕ} (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) {G : Engine Γ}
    (hC : #G.corrupt ≤ Γ.f) (x) (st : State Γ (Held ρ)) (hx : Allows (fun i m' => m' = m → i ∈ S) x) (h : Good G.corrupt S m st) :
    Leaves (fun y => Good G.corrupt S m y.2) (memory (G := G) ρ cap hash a s x st) := by
  have keep {i} {p : Local Γ} {st' : State Γ (Held ρ)} (e : st'.party = update st.party i p) (s : st'.signed = st.signed)
      (a : p.approves = (st.party i).approves) (r : p.runs = (st.party i).runs) : Good G.corrupt S m st' :=
    h.put e s ((h.1 i).of a fun x hx => ⟨x, r ▸ hx, rfl⟩)
  cases x with
  | start i r =>
    simp only [memory, host]
    by_cases c : i ∉ G.corrupt ∧ MayStart st i r
    · rw [if_pos c]
      obtain ⟨ad, ap⟩ : Γ.admits r.msg ∧ r.msg ∈ (st.party i).approves := c.2.2.2.2.2.2.2.2.2.2
      have g : Good G.corrupt S m (put st i (startAt (st.party i) r)) := h.put rfl rfl ⟨(h.1 i).1, fun x hx e =>
        (List.mem_append.1 hx).elim (fun k => (h.1 i).2 x k e) fun k => (h.1 i).1 (by rw [List.mem_singleton.1 k] at e; exact e ▸ ap)⟩
      by_cases f : Quorum G.corrupt (put st i (startAt (st.party i) r)) r
      · refine (congrArg _ (if_pos f)).mpr (leaves_map (leaves_settle _ r _) ?_)
        rintro _ ⟨l, z, hl, rfl⟩
        exact ⟨g.1, fun hm => ((hl m).1 hm).elim g.2 fun k => ⟨k.1 ▸ ad, g.quorum hC k.1.symm f⟩⟩
      · exact (congrArg _ (if_neg f)).mpr g
    · rw [if_neg c]; exact h
  | reply i n x =>
    simp only [memory]; split
    · rename_i r v hr
      refine leaves_then fun c => ?_
      have g (z : Step) {p : Local Γ} {st' : State Γ (Held ρ)} (e : st'.party = update st.party i p) (s : st'.signed = st.signed)
          (a : p.approves = ((st.party i).act n ⟨r, v ++ [x], true⟩ z).approves) (k : p.runs = ((st.party i).act n ⟨r, v ++ [x], true⟩ z).runs) :
          Good G.corrupt S m st' :=
        let ⟨_, q⟩ := Requests.act_runs (st.party i) n ⟨r, v ++ [x], true⟩ z
        h.put e s ((h.1 i).set (k.trans q) hr rfl (a.trans (approves_act ..)))
      split
      · exact leaves_then fun _ => g _ rfl rfl rfl rfl
      · exact g _ rfl rfl rfl rfl
    · exact h
  | approve i msg => exact h.put rfl rfl ⟨fun k => (List.mem_cons.1 k).elim (fun e => hx e.symm) (h.1 i).1, (h.1 i).2⟩
  | name r => exact h.same rfl rfl
  | join i b =>
    simp only [memory, host]; split
    · split_ifs
      · exact keep rfl rfl rfl rfl
      · exact h
    · exact h
  | go b z named =>
    simp only [memory, host]; split
    · split_ifs
      · exact leaves_then fun _ => h.same rfl rfl
      · exact h
    · exact h
  | spoil b =>
    simp only [memory, host]; split
    · exact leaves_then fun _ => h.same rfl rfl
    · exact h
  | verdict i b pass =>
    simp only [memory, host]; split
    · split_ifs
      · exact keep rfl rfl rfl rfl
      · exact h
    · exact h
  | top a => simp only [memory, host]; split_ifs <;> exact h
  | look r v a named =>
    simp only [memory, host]
    refine (Classical.em _).elim (fun c => (congrArg _ (if_pos c)).mpr ?_) fun c => (congrArg _ (if_neg c)).mpr h
    refine leaves_then fun c => ?_
    split <;> (try split_ifs) <;> first | exact h | exact leaves_then fun _ => h.same rfl rfl
  | audit i l =>
    simp only [memory, host]; split_ifs
    · exact keep rfl rfl rfl rfl
    · exact h
  | audited O l => simp only [memory, host]; split_ifs <;> exact h
  | closeRun i n =>
    simp only [memory, host]; split
    · rename_i x hx
      split_ifs
      · exact h.put rfl rfl ((h.1 i).set rfl hx rfl rfl)
      · exact h
    · exact h
  | closeAttempt i a =>
    simp only [memory, host]; split_ifs
    · exact keep rfl rfl rfl rfl
    · exact h
  | drop i k x =>
    simp only [memory, host]; split_ifs
    · exact keep rfl rfl rfl rfl
    · exact h
  | restart i =>
    refine h.put rfl rfl ((h.1 i).of rfl fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, rfl⟩

theorem keeps_parties {Q : Type} {R : Q → Type} {ρ : Rule} {cap : ℕ} {G : Engine Γ} (oracle : (z : G.Hash) → Prog Q R z.Ans)
    (hash : Bytes → Prog Q R Out) (a : Rho × Mat) (s : Pair) (hC : #G.corrupt ≤ Γ.f) (hid : G.Streams) :
    Keeps (fun x => Good G.corrupt S m x.1) (fun i m' => m' = m → i ∈ S) (parties ρ cap oracle hash a s hid) where
  rules y x hy h := leaves_map (good_memory hash a s hC y x.1 hy h) fun _ => id
  sends _ _ _ _ _ h := h
  commits _ _ _ _ _ h := by
    simp only [parties]; split_ifs
    · exact leaves_any (fun _ => by exact h) _
    · exact h
  reveals _ _ _ _ h := h
  passes _ _ _ _ h := leaves_any (fun _ => by exact h) _
  proves _ _ _ _ _ h := leaves_any (fun _ => by exact h) _
  answers _ _ _ _ _ h := h
end Approval
open Approval

theorem approvedOnPoints : ApprovedOnPoints := by
  intro H E Γ G ρ cap a s α B m S fits hB
  have hC : #G.corrupt ≤ Γ.f := (card_le_card fits.corrupt).trans G.plus.2.le
  have main : Leaves (fun y => m ∈ y.2.1 → Γ.admits m ∧ Γ.f + 1 ≤ #(S \ G.corrupt)) (G.onPoints ρ (.plain H E) cap a s B) := by
    refine leaves_then fun hid => leaves_aside _ (leaves_map (leaves_serve_off (I := fun x => Good G.corrupt S m x.2.1)
      (fun x z e h => (keeps_parties _ _ a s hC hid).front _ _ _ _ x z ?_ h) hB ⟨fun _ => ⟨nofun, nofun⟩, nofun⟩) fun _ i => i.2)
    rintro y rfl
    cases y
    case approve i m' => intro k; by_contra c; simp [k, c] at e
    all_goals trivial
  intro y hy
  obtain ⟨z, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  exact lawWith_leaves main z r hr
end ExactSeeds.Robust.Proof
