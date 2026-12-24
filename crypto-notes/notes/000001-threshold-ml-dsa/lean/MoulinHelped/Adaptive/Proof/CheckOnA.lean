import MoulinHelped.Adaptive.Proof.CheckView
import MoulinHelped.Adaptive.Proof.CheckStatic
/-! # Streams in the game and in the view -/
open MoulinMajority.Check
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk.Reply
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {S : Spot G} {z : Stand G} {x : Act G} {I : SessionId G} {D T : Table G} {V V' : World G} {v N c : ℕ}
  {r : Broadcast G} {p : Private G} {a : PrepRun G} {k : PreCommit G (PrepResult G)}
variable {b : PrepRun G} {i j : Party G}

theorem lookup_bump (w : World G) : (w.bump I D).tables.lookup I = (w.tables.lookup I).map (· + D) := by
  obtain ⟨_, _, l, _⟩ := w
  simp only [World.bump]
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨J, U⟩ := y
    by_cases e : J = I
    · subst e; simp [List.lookup]
    · have e' : (I == J) = false := by simpa using Ne.symm e
      simp only [List.map_cons, if_neg e, List.lookup, e', ih]
theorem owned_streams (h : b.transcript.sid = some I) : (owned z b).streams j = (b.own.1.named j).getD
    (if j ∈ z.fallen then 0 else ((z.w.tables.lookup I).getD 0 b.party j, (z.w.tables.lookup I).getD 0 j b.party)) := by
  simp only [owned, World.own, h, Option.bind_some, corrupt_of]
theorem streams_bump (hD : S.Inner D) (h : b.transcript.sid = some S.I) (hj : b.party ∉ S.crew ∨ j ∉ S.crew) :
    (owned (bump z S.I D) b).streams j = (owned z b).streams j := by
  rw [owned_streams h, owned_streams h]
  have e : (bump z S.I D).w.tables.lookup S.I = _ := lookup_bump z.w
  rw [e]
  rcases z.w.tables.lookup S.I with _ | U
  · rfl
  · simp only [Option.map_some, Option.getD_some, Pi.add_apply, hD _ _ hj, hD _ _ hj.symm, add_zero]; rfl
theorem keys_bump (hD : S.Inner D) (hj : j ∉ S.crew) : keys S (bump z S.I D) i j = keys S z i j := by
  unfold keys
  rw [show (bump z S.I D).w.runs = z.w.runs from rfl]
  generalize e : List.find? _ z.w.runs = o
  rcases o with _ | b
  · rfl
  · have := List.find?_some e
    simp only [decide_eq_true_eq] at this
    exact streams_bump hD this.2 (.inr hj)
theorem table_bump (hT : (z.w.tables.lookup S.I).isSome) (hD : S.Inner D) : table S (bump z S.I D) = table S z + D := by
  funext i j
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.1 hT
  have e : (bump z S.I D).w.tables.lookup S.I = _ := lookup_bump z.w
  simp only [table, Pi.add_apply, e, hU, Option.map_some, Option.getD_some]
  by_cases hi : i ∈ S.crew <;> by_cases hj : j ∈ S.crew
  · simp [hi, hj]
  · simp [hi, hj, keys_bump hD hj, hD i j (.inr hj)]
  · simp [hi, hj, keys_bump hD hi, hD i j (.inl hi)]
  · simp [hi, hj, hD i j (.inl hi)]
theorem mask_bump (hD : S.Inner D) (h : b.transcript.sid = some S.I) : mask S (bump z S.I D) b = mask S z b := by
  have e : ∀ j ∈ S.C, (owned (bump z S.I D) b).streams j = (owned z b).streams j := fun j hj =>
    streams_bump hD h (.inr fun m => (mem_sdiff.1 m).2 hj)
  simp only [mask]
  congr 3
  funext j
  split_ifs with hj
  · rw [e j hj]
  · rfl
  · rfl

/-- The streams of a party are those of its one run in the session. -/
theorem keys_of (hc : z.w.runs[c]? = some b) (h : b.transcript.sid = some S.I)
    (one : ∀ c' b', z.w.runs[c']? = some b' → b'.party = b.party → b'.transcript.sid = some S.I → c' = c) :
    keys S z b.party = (owned z b).streams := by
  unfold keys
  generalize e : List.find? _ z.w.runs = o
  rcases o with _ | x
  · have := List.find?_eq_none.1 e b (List.mem_of_getElem? hc)
    simp [h] at this
  · have hx := List.find?_some e
    simp only [decide_eq_true_eq] at hx
    obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.1 (List.mem_of_find?_eq_some e)
    obtain rfl := one c' x hc' hx.1 hx.2
    cases hc.symm.trans hc'
    rfl
theorem tame_one (ht : Tame z) {c' : ℕ} {b' : PrepRun G} (hc : S.I.2.1 j = some (.inl c)) (hc' : z.w.runs[c']? = some b') (e : b'.party = j)
    (h : b'.transcript.sid = some S.I) : c' = c := by
  have := ((ht c' b' hc').2.1 S.I h).1
  rw [e, hc] at this
  simpa using this.symm
theorem tame_keys (ht : Tame z) (hc : z.w.runs[c]? = some b) (h : b.transcript.sid = some S.I) : keys S z b.party = (owned z b).streams :=
  keys_of hc h fun _ _ hc' e h' => tame_one ht ((ht c b hc).2.1 S.I h).1 hc' e h'
/-- In a world with the table of the view, the masked run holds what the run holds in the game. -/
theorem own_mask {W : World G} (hl : Disjoint z.fallen S.crew) (hb : b.party ∈ S.crew) (h : b.transcript.sid = some S.I)
    (hk : keys S z b.party = (owned z b).streams) (hW : W.tables = [(S.I, table S z)]) :
    (letI := Bad.of S.C; W.own (mask S z b)) = owned z b := by
  have e : ∀ j, (letI := Bad.of S.C; (W.own (mask S z b)).streams j) = (owned z b).streams j := fun j => by
    have h' : (mask S z b).transcript.sid = some S.I := h
    simp only [World.own, h', Option.bind_some, hW, List.lookup, beq_self_eq_true, Option.getD_some, corrupt_of]
    simp only [mask]
    by_cases hC : j ∈ S.C
    · simp [hC]
    by_cases hp : j ∈ S.I.1.parties
    · have hj : j ∈ S.crew := mem_sdiff.2 ⟨hp, hC⟩
      have hF : j ∉ z.fallen := fun m => disjoint_left.1 hl m hj
      rw [owned_streams h]
      simp only [if_neg hC, if_pos hp, if_neg hF, table, hb, hj, and_self, if_true]
    · have hj : j ∉ S.crew := fun m => hp (mem_sdiff.1 m).1
      simp only [if_neg hC, if_neg hp, Option.getD_none, table, hb, hj, and_false, false_and, if_false, if_true, hk]
  have e' := funext e
  show (⟨_, _, _⟩ : PartyState G) = ⟨_, _, _⟩
  congr 1
theorem view_get {b' : PrepRun G} : (view S z).runs[c]? = some b' ↔ ∃ b, z.w.runs[c]? = some b ∧ b' = seen S z c b := by
  simp only [view, List.getElem?_mapIdx, Option.map_eq_some_iff]
  exact exists_congr fun _ => and_congr_right' eq_comm
/-- A run of the view in the session is a masked run of the crew. -/
theorem view_in {b' : PrepRun G} (hc : (view S z).runs[c]? = some b') (h : b'.transcript.sid = some S.I) :
    ∃ b, z.w.runs[c]? = some b ∧ S.Seat c b ∧ b.transcript.sid = some S.I ∧ b' = mask S z b := by
  obtain ⟨b, hb, rfl⟩ := view_get.1 hc
  refine ⟨b, hb, ?_⟩
  unfold seen at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact ⟨h1, h2, rfl⟩
  all_goals simp [idle, Transcript.sid] at h
end MoulinHelped.Adaptive.Chk.Reply
