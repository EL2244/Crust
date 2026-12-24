import ExactSeeds.Robust.Witness.IdealPaths
import ExactSeeds.Robust.Proof.Rules
/-! # Controls: the mark on the gate, the reveals before a pass, and held items

Each control is on the steps of the bookkeeping, where the values that places show are free and the true value of Top is 0. It is not a
whole game. No control needs a corrupt holder: the coordinator alone makes the moves. `IdealValues` says what two values of Low under
one gate show on true values. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
namespace Drive
variable {Γ : Profile} {K : Knobs} {C O : Finset (Fin Γ.N)} {k : ℕ} {st z : State Γ Unit} {m : Bytes} {i : Fin Γ.N}
  {H : Bytes → Out} {pk : Online.Key} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ}
theorem Ran.can {p₀ p : Local Γ} {v b more} (R : Ran p₀ (one O m 0) v b .free more p) (h : Stocked 2 m p₀) : Can K m 1 p :=
  ⟨fun _ => (R.ready _ (by simp [one])).trans (h.ready 1 (by decide)), fun _ => R.gate, by simp [R.approves, h.approves]⟩
/-- All holders but `i` run the second attempt on the gate, up to Low. -/
theorem second (V : Γ.Valid) (f : 1 ≤ Γ.f) (c : #C ≤ Γ.f) (big : K.online = 2 * Γ.f + 1) (g : Good K C 2 (hintOf H pk) st)
    (ad : Γ.admits m) (h : ∀ j ∉ C, j ≠ i → Can K m 1 (st.party j)) :
    ∃ z, K.Walk C 2 (hintOf H pk) z ∧ Grow st z ∧ ReadsGate H C pk z (0, 1) (0, 0) := by
  have N := V.holders
  have n : #(univ.erase i) = 3 * Γ.f := by rw [card_erase_of_mem (mem_univ _)]; simp; omega
  obtain ⟨z, t, -⟩ := upToLow (O := univ.erase i) g (fun j hj => h j (mem_sdiff.1 hj).2 (mem_erase.1 (mem_sdiff.1 hj).1).1)
    (by omega) ad (by decide) 0
  obtain ⟨j, hj⟩ : (univ.erase i \ C).Nonempty := card_pos.1 (by have := le_card_sdiff C (univ.erase i); omega)
  exact ⟨z, t.good.walk, t.grow, readsGate (mem_sdiff.1 hj).2 ((t.inside j hj).sent List.prefix_rfl)⟩
/-- Under a pass on commits: party `i` reveals, the places run, and check 1 passes for it alone. -/
theorem alone (com : K.commit = true) (big : K.online ≤ #O) {p₀} (g : Good K C 2 E st) (hi : i ∉ C)
    (R : Ran p₀ (one O m 0) (toCommit (one O m 0)) true .held [] (st.party i)) (s : Sent C st (one O m 0) (toCommit (one O m 0))) :
    ∃ z, Good K C 2 E z ∧ Grow st z ∧ HasSent z i (one O m 0) (toLow (one O m 0)) ∧ ∀ j ≠ i, z.party j = st.party j := by
  have c : ∀ j ∈ ({i} : Finset _), j ∉ C := fun j e => mem_singleton.1 e ▸ hi
  obtain ⟨z₁, t⟩ := (show Then K C 2 E st {i} (fun _ => Ran p₀ _ _ true .held []) st from
    ⟨g, .rfl, fun j e => mem_singleton.1 e ▸ R, fun _ _ => rfl⟩).reveal c
  obtain ⟨z₂, g₂, w, e, q⟩ := looked t.good big (by decide)
    (t.grow.allSent fun j o n => (s j o n).imp fun _ y => ⟨y.1, y.2.1, mark_commit.trans y.2.2⟩)
  obtain ⟨z₃, t₃, -⟩ := passes g₂ c (e ▸ t.inside) q (by rw [if_pos com]; exact (t.grow.trans w).allSent s) 0
  exact ⟨z₃, t₃.good, (t.grow.trans w).trans t₃.grow, (t₃.inside i (mem_singleton_self i)).sent List.prefix_rfl, fun j n => by
    rw [t₃.outside j (notMem_singleton.2 n), e, t.outside j (notMem_singleton.2 n)]⟩
/-- The parties of `P` come to approve one more message. -/
theorem allApprove (g : Good K C k E st) (P : Finset (Fin Γ.N)) (m : Bytes) :
    ∃ z, Then K C k E st P (fun j p => p = { st.party j with approves := m :: (st.party j).approves }) z := by
  obtain ⟨z, ⟨g, w⟩, b, c⟩ := sweep (I := fun s => Good K C k E s ∧ Grow st s)
    (A := fun j z => z.party j = { st.party j with approves := m :: (st.party j).approves }) P (fun z j _ ⟨g, w⟩ q =>
      ⟨_, ⟨⟨g.walk.step (.approve j m), g.prep, g.owner, g.clean⟩, w.trans ⟨fun _ => id, grow_runs rfl fun y hy =>
        ⟨y, hy, rfl, List.prefix_rfl⟩, fun _ _ => id, fun _ _ => id⟩⟩, by simp [put, q], fun i n => by simp [put, n]⟩) ⟨g, .rfl⟩
  exact ⟨z, g, w, b, c⟩
end Drive
open Drive

variable (H : Bytes → Out) (pk : Online.Key) {Γ : Profile} (V : Γ.Valid) {C O : Finset (Fin Γ.N)} (c : #C ≤ Γ.f) {m m' : Bytes}
include V c
/-- Control: if a party marks the gate only as it enters the round of Low, and not at its reveal in check 1, one gate is read for two
attempts. One party takes the pass, and the others close their runs after the reveal and use the gate again. The profile is valid with
`f ≥ 1`, at most `f` parties are corrupt, and the first run has any online set of `2f + 1` or more. This is a control on the steps
of the bookkeeping. -/
theorem late_mark_reads_twice (f : 1 ≤ Γ.f) (o : 2 * Γ.f + 1 ≤ #O) (ad : Γ.admits m) :
    ∃ (st : State Γ Unit) (r : Request Γ) (v : List Reply), ({ standard Γ.f with late := true } : Knobs).Walk C 2 (hintOf H pk) st ∧
      r.O = O ∧ r.attempts = [(0, 0)] ∧ Holds C st r v ∧ stepAt (hintOf H pk) r v = .low 0 0 ∧
      ReadsGate H C pk st (0, 0) (0, 0) ∧ ReadsGate H C pk st (0, 1) (0, 0) := by
  have N := V.holders
  obtain ⟨i, hi⟩ : (O \ C).Nonempty := card_pos.1 (by have := le_card_sdiff C O; omega)
  obtain ⟨s, g, -, a⟩ := prepared { standard Γ.f with late := true } C 2 (hintOf H pk) (by omega) fun _ => m
  obtain ⟨s₁, t₁, w⟩ := upToReveal (a := 0) g (fun j hj => (a j (mem_sdiff.1 hj).2).can (by decide)) o ad (by decide)
  obtain ⟨s₂, t₂, -⟩ := passes (P := {i}) t₁.good (fun j e => mem_singleton.1 e ▸ (mem_sdiff.1 hi).2)
    (fun j e => t₁.inside j (mem_singleton.1 e ▸ hi)) w (sent_of t₁.inside List.prefix_rfl) 0
  obtain ⟨s₃, t₃⟩ := allClose (P := (O \ C).erase i) t₂.good fun j hj => by
    rw [t₂.outside j (notMem_singleton.2 (mem_erase.1 hj).1)]; exact t₁.inside j (mem_erase.1 hj).2
  obtain ⟨s₄, k, u, e⟩ := second (i := i) V f c rfl t₃.good ad fun j n n' => by
    by_cases h : j ∈ O \ C
    · exact (t₃.inside j (mem_erase.2 ⟨n', h⟩)).can (a j n)
    · rw [t₃.outside j fun x => h (mem_erase.1 x).2, t₂.outside j (notMem_singleton.2 n'), t₁.outside j h]
      exact (a j n).can (by decide)
  have y := (t₃.grow.trans u).sent _ _ _ ((t₂.inside i (mem_singleton_self i)).sent List.prefix_rfl)
  exact ⟨s₄, _, _, k, rfl, rfl, ⟨i, (mem_sdiff.1 hi).2, y⟩, step_low, readsGate (mem_sdiff.1 hi).2 y, e⟩
/-- Control: if a check passes once all honest online parties have committed, and not only once they have revealed, one gate is read
for two attempts. One party reveals and takes the pass, and the others close their runs after the commit and use the gate again. The
profile is valid with `f ≥ 1`, at most `f` parties are corrupt, and the first run has any online set of `2f + 1` or more. This is a
control on the steps of the bookkeeping. -/
theorem pass_on_commits_reads_twice (f : 1 ≤ Γ.f) (o : 2 * Γ.f + 1 ≤ #O) (ad : Γ.admits m) :
    ∃ (st : State Γ Unit) (r : Request Γ) (v : List Reply), ({ standard Γ.f with commit := true } : Knobs).Walk C 2 (hintOf H pk) st ∧
      r.O = O ∧ r.attempts = [(0, 0)] ∧ Holds C st r v ∧ stepAt (hintOf H pk) r v = .low 0 0 ∧
      ReadsGate H C pk st (0, 0) (0, 0) ∧ ReadsGate H C pk st (0, 1) (0, 0) := by
  have N := V.holders
  obtain ⟨i, hi⟩ : (O \ C).Nonempty := card_pos.1 (by have := le_card_sdiff C O; omega)
  obtain ⟨s, g, -, a⟩ := prepared { standard Γ.f with commit := true } C 2 (hintOf H pk) (by omega) fun _ => m
  obtain ⟨s₁, t₁⟩ := upToCommit (P := O \ C) g (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1,
    (a j (mem_sdiff.1 hj).2).can (a := 0) (by decide)⟩) o ad
  obtain ⟨s₂, g₂, w, y, e₂⟩ := alone rfl o t₁.good (mem_sdiff.1 hi).2 (t₁.inside i hi) (sent_of t₁.inside List.prefix_rfl)
  obtain ⟨s₃, t₃⟩ := allClose (P := (O \ C).erase i) g₂ fun j hj => by
    rw [e₂ j (mem_erase.1 hj).1]; exact t₁.inside j (mem_erase.1 hj).2
  obtain ⟨s₄, k, u, e⟩ := second (i := i) V f c rfl t₃.good ad fun j n n' => by
    by_cases h : j ∈ O \ C
    · exact (t₃.inside j (mem_erase.2 ⟨n', h⟩)).can (a j n)
    · rw [t₃.outside j fun x => h (mem_erase.1 x).2, e₂ j n', t₁.outside j h]
      exact (a j n).can (by decide)
  have y := (t₃.grow.trans u).sent _ _ _ y
  exact ⟨s₄, _, _, k, rfl, rfl, ⟨i, (mem_sdiff.1 hi).2, y⟩, step_low, readsGate (mem_sdiff.1 hi).2 y, e⟩
/-- Control: the same change among `3f + 1` online parties, where the commit of check 1 goes out with the last Mark. All honest parties but
one close at a false last mark, which frees their gate, and still count for the pass, as if they revealed after the close. One gate is
then read for two attempts. The profile is valid with `f ≥ 1`, and at most `f` parties are corrupt. This is a control on the steps of
the bookkeeping. -/
theorem close_at_mark_reads_twice (f : 1 ≤ Γ.f) (ad : Γ.admits m) : ∃ (st : State Γ Unit) (r : Request Γ) (i : Fin Γ.N) (v : List Reply),
    ({ standard Γ.f with commit := true } : Knobs).Walk C 2 (hintOf H pk) st ∧ r.short = true ∧ r.attempts = [(0, 0)] ∧
      stepAt (hintOf H pk) r v = .mark true ∧ stepAt (hintOf H pk) r (v ++ [.marks 1]) = .stop ∧
      (∀ j ∉ C, j ≠ i → HasSent st j r (v ++ [.marks 1])) ∧ ReadsGate H C pk st (0, 0) (0, 0) ∧ ReadsGate H C pk st (0, 1) (0, 0) := by
  have N := V.holders
  have sh : (one (univ : Finset (Fin Γ.N)) m 0).short = true := by simp [Request.short, Request.full, one, N]
  have o : 2 * Γ.f + 1 ≤ #(univ : Finset (Fin Γ.N)) := by simp; omega
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by omega)
  obtain ⟨s, g, -, a⟩ := prepared { standard Γ.f with commit := true } C 2 (hintOf H pk) (by omega) fun _ => m
  obtain ⟨s₁, t₁⟩ := upToMark (O := univ) (P := univ \ C) g (fun j hj => ⟨(mem_sdiff.1 hj).2, mem_univ _,
    (a j (mem_sdiff.1 hj).2).can (a := 0) (by decide)⟩) o ad
  have e₁ : toCommit (one (univ : Finset (Fin Γ.N)) m 0) = zeros.take 4 := by simp [toCommit, sh]
  obtain ⟨s₂, g₂, w, y, e₂⟩ := alone rfl o t₁.good hi (e₁ ▸ t₁.inside i (mem_sdiff.2 ⟨mem_univ _, hi⟩))
    (sent_of t₁.inside (e₁ ▸ List.prefix_rfl))
  obtain ⟨s₃, t₃, -⟩ := allTake (P := (univ \ C).erase i) (x := .marks 1) g₂ (fun j hj => (mem_sdiff.1 (mem_erase.1 hj).2).2)
    (fun j hj => by rw [e₂ j (mem_erase.1 hj).1]; exact t₁.inside j (mem_erase.1 hj).2) (fun _ _ _ _ q => by cases q) step_marked
    (.inl rfl)
  have R j (n : j ∉ C) (n' : j ≠ i) := t₃.inside j (mem_erase.2 ⟨n', mem_sdiff.2 ⟨mem_univ _, n⟩⟩)
  obtain ⟨s₄, k, u, e⟩ := second (i := i) V f c rfl t₃.good ad fun j n n' => (R j n n').can (a j n)
  exact ⟨s₄, _, i, _, k, sh, rfl, step_four, step_marked, fun j n n' => u.sent _ _ _ ((R j n n').sent List.prefix_rfl),
    readsGate hi ((t₃.grow.trans u).sent _ _ _ y), e⟩
/-- Control: if a party starts on a gate that it does not hold as free, one gate is read for two attempts, in two runs of the same online
set. The profile is valid, and at most `f` parties are corrupt. This is a control on the steps of the bookkeeping. -/
theorem any_gate_reads_twice (o : 2 * Γ.f + 1 ≤ #O) (ad : Γ.admits m) :
    ∃ st : State Γ Unit, ({ standard Γ.f with anyGate := true } : Knobs).Walk C 2 (hintOf H pk) st ∧
      ReadsGate H C pk st (0, 0) (0, 0) ∧ ReadsGate H C pk st (0, 1) (0, 0) := by
  have N := V.holders
  obtain ⟨i, hi⟩ : (O \ C).Nonempty := card_pos.1 (by have := le_card_sdiff C O; omega)
  obtain ⟨s, g, -, a⟩ := prepared { standard Γ.f with anyGate := true } C 2 (hintOf H pk) (by omega) fun _ => m
  obtain ⟨s₁, t₁, -⟩ := upToLow g (fun j hj => (a j (mem_sdiff.1 hj).2).can (a := 0) (by decide)) o ad (by decide) 0
  obtain ⟨s₂, t₂, -⟩ := upToLow (a := 1) t₁.good (fun j hj => ⟨fun _ => ((t₁.inside j hj).ready _ (by simp [one])).trans
    ((a j (mem_sdiff.1 hj).2).ready 1 (by decide)), nofun, by simp [(t₁.inside j hj).approves, (a j (mem_sdiff.1 hj).2).approves]⟩)
    o ad (by decide) 0
  exact ⟨s₂, t₂.good.walk, readsGate (mem_sdiff.1 hi).2 (t₂.grow.sent _ _ _ ((t₁.inside i hi).sent List.prefix_rfl)),
    readsGate (mem_sdiff.1 hi).2 ((t₂.inside i hi).sent List.prefix_rfl)⟩
/-- Control: if a party starts on an attempt that it does not hold as ready, two requests on one attempt, on any two different admitted
messages, both reach the quorum of Top, and all honest online parties send their last Mark on both. The profile is valid, and at most
`f` parties are corrupt. This is a control on the steps of the bookkeeping. -/
theorem any_attempt_two_requests (o : 2 * Γ.f + 1 ≤ #O) (ad : Γ.admits m) (ad' : Γ.admits m') (ne : m ≠ m') :
    ∃ (st : State Γ Unit) (r r' : Request Γ) (v : List Reply), ({ standard Γ.f with anyAttempt := true } : Knobs).Walk C 1 (hintOf H pk) st ∧
      r.msg = m ∧ r'.msg = m' ∧ r ≠ r' ∧ r.attempts = r'.attempts ∧ Quorum C st r ∧ Quorum C st r' ∧ Sent C st r v ∧ Sent C st r' v ∧
      stepAt (hintOf H pk) r v = .mark true ∧ stepAt (hintOf H pk) r' v = .mark true := by
  have N := V.holders
  obtain ⟨s, g, -, a⟩ := prepared { standard Γ.f with anyAttempt := true } C 1 (hintOf H pk) (by omega) fun _ => m
  obtain ⟨s₁, t₁⟩ := upToMark (P := O \ C) g (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1,
    (a j (mem_sdiff.1 hj).2).can (a := 0) (by decide)⟩) o ad
  obtain ⟨s₂, t₂⟩ := allClose t₁.good t₁.inside
  obtain ⟨s₃, t₃⟩ := allApprove t₂.good (O \ C) m'
  obtain ⟨s₄, t₄⟩ := upToMark (P := O \ C) (a := 0) t₃.good (fun j hj => ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1, nofun,
    fun _ => by rw [t₃.inside j hj]; exact (t₂.inside j hj).gate, by rw [t₃.inside j hj]; exact .head _⟩) o ad'
  have y := ((t₂.grow.trans t₃.grow).trans t₄.grow).allSent (sent_of t₁.inside List.prefix_rfl)
  have y' := sent_of t₄.inside List.prefix_rfl
  have q {m} (s : Sent C s₄ (one O m 0) (zeros.take 4)) : Quorum C s₄ (one O m 0) := o.trans (card_le_card fun j hj =>
    mem_filter.2 ⟨hj, (Classical.em _).imp_right fun n => (s j hj n).imp fun _ h => ⟨h.1, h.2.1⟩⟩)
  exact ⟨s₄, one O m 0, one O m' 0, _, t₄.good.walk, rfl, rfl, fun h => ne (congrArg Request.msg h), rfl, q y, q y', y, y',
    step_four, step_four⟩
/-- Contrast: under a valid profile, at most `f` corrupt parties and the rules of the protocol, the same steps read a gate for one
attempt at most. -/
theorem standard_one_reader {cap} {st : State Γ Unit} (w : (standard Γ.f).Walk C cap (hintOf H pk) st) {x x' y : Name}
    (h : ReadsGate H C pk st x y) (h' : ReadsGate H C pk st x' y) : x = x' := by
  obtain ⟨r, v, a, g, k, e, hx, hy⟩ := ReadsGate.holds h
  obtain ⟨r', v', a', g', k', e', hx', hy'⟩ := ReadsGate.holds h'
  exact Option.some.inj (hx.symm.trans ((((walk_standard.1 w).facts V c).oneReader _ _ _ _ _ _ _ _ k k' e e'
    (hy.trans hy'.symm)).trans hx'))
end ExactSeeds.Robust.Witness
