import SeedEngine.Setup.Proof.Goals
/-! Each input that honest code has asked comes from a run. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common Setting Function
open scoped ENNReal
variable {G : Setting} {L O α : Type}

/-- A run that has its links. -/
def liveOf : G.Run L → Option (G.Live L)
  | .dealt r | .echoed r | .stored r | .failed r => some r
  | _ => none
/-- A run that has tested its MACs. -/
def doneOf : G.Run L → Option (G.Live L)
  | .stored r | .failed r => some r
  | _ => none

/-- What the state of the run says of a use. -/
def Fit (ρ : G.Run L) (r : G.Live L) (l : G.H) : G.Own (G.S → G.K) ⊕ G.X → Prop
  | .inl (.echo a b c) => c = r.both l ∧ ρ.sent = some r ∧ ((a = r.party ∧ b = l) ∨ (a = l ∧ b = r.party ∧ doneOf ρ = some r))
  | .inl _ => True
  | .inr _ => ρ = .stored r

/-- The input comes from a run toward one of its peers. -/
def Source (s : G.State L) (y : L × G.Plain) : Prop :=
  ∃ m r l w, liveOf (s m) = some r ∧ l ∈ r.peers ∧ y = r.input l w ∧ Fit (s m) r l w

theorem mem_peers {r : G.Live L} {l : G.H} : l ∈ r.peers ↔ l ≠ r.party ∧ l ∈ G.holders r.named.1 := mem_erase

theorem partner_peer (ok : G.Ok) {τ U i} (h : Derives τ U i) : partner τ U i ≠ i ∧ partner τ U i ∈ G.members τ U := by
  obtain ⟨a, b, c⟩ := (ok τ U).2 ⟨i, h.1⟩
  unfold partner
  split_ifs with e
  · exact ⟨e ▸ c.symm, b⟩
  · exact ⟨Ne.symm e, a⟩

/-- The run at `m` is that of the state before the move, or the move has changed it. -/
theorem Move.keeps {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) {y} (k : Source s y) : Source s' y := by
  obtain ⟨m, r, l, w, h1, h2, h3, h4⟩ := k
  have same (n ρ) (e : m ≠ n) : Source (update s n ρ) y := ⟨m, r, l, w, by rwa [update_of_ne e], h2, h3, by rwa [update_of_ne e]⟩
  cases h with
  | idle | result | read => exact ⟨m, r, l, w, h1, h2, h3, h4⟩
  | start n _ _ _ e | name n _ _ _ e | deal n _ _ _ _ e => exact same n _ fun c => by rw [c, e] at h1; cases h1
  | echo n got u r' e d =>
    by_cases c : m = n
    · subst c d
      rw [e] at h1 h4
      cases h1
      refine ⟨m, taken g r got, l, w, by rw [update_self]; rfl, h2, h3, ?_⟩
      rcases w with (_ | _ | _) | _
      exacts [trivial, trivial, (nomatch h4.2.1), (nomatch h4)]
    · exact same n _ c
  | finish n macs r' e =>
    by_cases c : m = n
    · subst c
      rw [e] at h1 h4
      cases h1
      refine ⟨m, r, l, w, by rw [update_self]; split_ifs <;> rfl, h2, h3, ?_⟩
      rw [update_self]
      rcases w with (_ | _ | _) | _
      · trivial
      · trivial
      · exact ⟨h4.1, by split_ifs <;> rfl, h4.2.2.imp id fun k => nomatch k.2.2⟩
      · exact nomatch h4
    · exact same n _ c

/-- The inputs that a move asks come from its run. -/
theorem Move.source (ok : G.Ok) {g : Fn G L} {s c a s' W} (h : Move g s c a s' W) {y} (k : y ∈ W) : Source s' y := by
  cases h with
  | idle | start | name | result => exact k.elim
  | deal m links i x r e d =>
    subst d
    obtain ⟨U, ⟨a, rfl⟩ | ⟨v, a, b, rfl⟩⟩ := k
    · exact ⟨m, _, _, _, by rw [update_self]; rfl,
        mem_peers.2 ⟨(partner_peer ok a).1, (ok _ U).1 (partner_peer ok a).2⟩, rfl, trivial⟩
    · exact ⟨m, _, _, _, by rw [update_self]; rfl, mem_peers.2 ⟨fun c => b.2.1 (c.trans a), (ok _ U).1 b.1⟩, rfl, trivial⟩
  | echo m got u r e d =>
    obtain ⟨U, a, rfl⟩ | ⟨l, a, rfl⟩ := k
    · exact ⟨m, r, _, _, by rw [update_self]; rfl,
        mem_peers.2 ⟨a.2.1.symm, (ok _ U).1 ((ok _ U).2 ⟨_, a.1⟩).1⟩, rfl, trivial⟩
    · exact ⟨m, r, l, _, by rw [update_self]; rfl, a, rfl, rfl, by rw [update_self]; rfl, .inl ⟨rfl, rfl⟩⟩
  | finish m macs r e =>
    obtain ⟨l, a, rfl⟩ := k
    refine ⟨m, r, l, _, by rw [update_self]; split_ifs <;> rfl, a, rfl, rfl, ?_, .inr ⟨rfl, rfl, ?_⟩⟩ <;>
      rw [update_self] <;> split_ifs <;> rfl
  | read m l x r e a => exact ⟨m, r, l, _, by rw [e]; rfl, a, k, e⟩

/-- Each entry of the table comes from a run, and each run belongs to an honest holder. -/
def Asked (u : G.State (G.Link O) × Plains G O) : Prop :=
  Fine u.1 ∧ ∀ z, u.2 z ≠ none → ∃ y, Source u.1 y ∧ Quiet y.2.2.1 ∧ z = (y.1.1, y.2)

theorem asked_blank : Asked (blank G (G.Link O), fun _ => none) := ⟨fine_blank, fun _ h => absurd rfl h⟩
theorem Asked.step (ok : G.Ok) (c : G.Call (G.Link O)) (u) (h : Asked u) : ∀ r ∈ (mid c u).support, Asked r.2 := by
  intro r hr
  obtain ⟨g, hg⟩ := exists_fits r.2.2
  obtain ⟨-, W, mv, d⟩ := mid_move (s := u.1) (T := u.2) hr hg
  refine ⟨mv.fine h.1, fun z hz => ?_⟩
  rcases (d z).1 hz with a | ⟨y, a, b⟩
  · obtain ⟨y, a, b⟩ := h.2 z a
    exact ⟨y, mv.keeps a, b⟩
  · exact ⟨y, mv.source ok a, b⟩
theorem asked_run (ok : G.Ok) (A : Player G O α) :
    ∀ r ∈ (lawWith mid A (blank G _, fun _ => none)).support, Asked r.2 := lawWith_inv (Asked.step ok) A asked_blank

theorem input_of_live {ρ : G.Run L} {r} (h : liveOf ρ = some r) : ρ.input = some (r.party, r.named) := by
  cases ρ <;> cases h <;> rfl
theorem live_of_sent {ρ : G.Run L} {r} (h : ρ.sent = some r) : liveOf ρ = some r := by cases ρ <;> cases h <;> rfl
theorem sent_of_done {ρ : G.Run L} {r} (h : doneOf ρ = some r) : ρ.sent = some r := by cases ρ <;> cases h <;> rfl
theorem owner_of_input {ρ : G.Run L} {i x} (h : ρ.input = some (i, x)) : owner' ρ = some (i, x.1) := by
  cases ρ <;> cases h <;> rfl
theorem salt_of_input {ρ : G.Run L} {i x} (h : ρ.input = some (i, x)) : saltOf ρ = some (i, x.2 i) := by
  cases ρ <;> cases h <;> rfl
theorem common_comm (τ : G.Terms) (j l : G.H) : common τ j l = common τ l j := filter_congr fun _ _ => and_comm
theorem digests_comm (x : G.Named) (j l : G.H) (k) : digests x j l k = digests x l j k := by rw [digests, common_comm]; rfl
theorem digests_both (r : G.Live L) (l : G.H) : digests r.named r.party l (r.both l) = digests r.named r.party l r.keys :=
  List.map_congr_left fun U hU => by rw [Live.both, if_pos ((mem_sort _).1 hU)]

end SeedEngine.Setup.Proof
