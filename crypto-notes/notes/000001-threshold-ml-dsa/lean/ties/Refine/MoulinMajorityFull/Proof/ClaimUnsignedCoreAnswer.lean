import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreSettle
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.Linking.Core (hooks leaves_mono leaves_map')
variable {G : Setup}

theorem take_inr {a : OnlineRun G} {tags : List (Tag G)} {apart : Party G → Prop} {r : Broadcast G} {p : Private G}
    {y : PostCommit G (Option ReadyBatch)} (h : a.take tags apart r p = some (.inr y)) : ∃ k ∈ a.wait, ∃ l, y = k r l := by
  unfold Run.take at h
  cases hw : a.wait with
  | none => simp [hw] at h
  | some k =>
    cases hl : a.log.head? with
    | none => simp [hw, hl] at h
    | some sb =>
      obtain ⟨s0, b0⟩ := sb
      rw [hw, hl] at h
      change some _ = some _ at h
      rw [Option.some.injEq] at h
      have key : ∀ (o : Option (Party G)) (z : Response G ⊕ PostCommit G (Option ReadyBatch)),
          Option.elim o z (fun x => .inl (.complaint x)) = .inr y → z = .inr y := by
        intro o z; cases o <;> simp
      split_ifs at h
      all_goals (have e := key _ _ h; simp only [Sum.inr.injEq] at e; exact ⟨k, rfl, _, e.symm⟩)

theorem not_openHead_cons {t : MoulinMajority.Task G} {r : Broadcast G} {past : List (Broadcast G)} (hr : r.request.1 = []) :
    ¬ (⟨t, r :: past⟩ : Transcript G).OpenHead := by
  rintro ⟨c, hc, hw⟩
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
  exact hw (hc ▸ hr)

theorem waitsClean_set {s : State G} {c : ℕ} {b : OnlineRun G} (hc : WaitsClean s) (hb : ∀ k ∈ b.wait, ∀ r l, NoSpend (k r l)) :
    ∀ a' ∈ s.runs.set c b, ∀ k ∈ a'.wait, ∀ r l, NoSpend (k r l) := by
  intro a' ha' k hk r l
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha'
  have hi' : i < s.runs.length := by simpa using hi
  rw [List.getElem_set] at hk
  split_ifs at hk
  · exact hb k hk r l
  · exact hc _ (List.getElem_mem hi') k hk r l

theorem next_open (wide : Bool → X Vals) (c : ℕ) (r : Broadcast G) (p : Private G) (hr : r.request.1 = []) (s : State G)
    (hc : WaitsClean s) :
    Leaves (fun res : Response G × State G => WaitsClean res.2 ∧ OpenNew s res.2 (fun _ => False) (fun _ => False))
      (State.answer (hooks wide) (.next c r p) s) := by
  simp only [State.answer]
  cases ha : s.runs[c]? with
  | none => exact ⟨hc, OpenNew.refl _ _ _⟩
  | some a =>
    simp only
    cases hy : a.take s.tags (fun _ => False) r p with
    | none => exact ⟨hc, OpenNew.refl _ _ _⟩
    | some y =>
      simp only
      let a1 : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
      have l := (List.getElem?_eq_some_iff.1 ha).1
      have hc1 : WaitsClean { s with runs := s.runs.set c a1 } := waitsClean_set hc fun k hk => by simp [a1] at hk
      rcases y with x | f
      · exact ⟨hc1, fun τ hτ _ => .inl hτ, fun y hy => .inl hy⟩
      · obtain ⟨k, hk, l', rfl⟩ := take_inr hy
        have hns : NoSpend (k r l') := hc a (List.mem_of_getElem? ha) k hk r l'
        refine leaves_mono (settle_clean wide _ hns { s with runs := s.runs.set c a1 } (List.getElem?_set_self l)) fun res v => ?_
        refine ⟨v.clean hc1, fun τ hτ ho => ?_, fun y hy => .inl (v.phases ▸ hy)⟩
        rcases v.tags τ hτ with u | ⟨-, e, -⟩
        · exact .inl u
        · exact absurd (e ▸ ho) (not_openHead_cons hr)

theorem onlineOpen_core (wide : Bool → X Vals) (c : ℕ) (ts : List ℕ) (msg : Bytes) (s : State G) (hc : WaitsClean s) :
    Leaves (fun res : Response G × State G => WaitsClean res.2 ∧ OpenNew s res.2
      (fun τ => ts ≠ [] ∧ ∃ a ∈ s.runs[c]?, τ.1 = a.party ∧ τ.2.1 = ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ ∧ ∃ b, res.1 = .sent b)
      (fun y => ts ≠ [] ∧ ∃ a ∈ s.runs[c]?, y.2.1 = ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩ ∧ y.2.2.1 = msg ∧
        ∃ pool, a.result = some (some pool) ∧ y.1 = pool.key.keyNo))
      (State.answer (hooks wide) (.sign c ts msg) s) := by
  simp only [State.answer]
  cases ha : s.runs[c]? with
  | none => exact ⟨hc, OpenNew.refl _ _ _⟩
  | some a =>
    simp only
    rcases hk : a.result with _ | _ | pool
    · exact ⟨hc, OpenNew.refl _ _ _⟩
    · exact ⟨hc, OpenNew.refl _ _ _⟩
    · simp only
      have key : ∀ (met : ℕ) (a' : OnlineRun G), a'.wait = a.wait → ts ≠ [] →
          Leaves (fun res : Response G × State G => WaitsClean res.2 ∧ OpenNew s res.2
            (fun τ => ts ≠ [] ∧ ∃ a_1 ∈ some a, τ.1 = a_1.party ∧ τ.2.1 = ⟨a_1.transcript.task, { request := (ts, msg) } :: a_1.transcript.past⟩ ∧
              ∃ b, res.1 = .sent b)
            (fun y => ts ≠ [] ∧ ∃ a_1 ∈ some a, y.2.1 = ⟨a_1.transcript.task, { request := (ts, msg) } :: a_1.transcript.past⟩ ∧ y.2.2.1 = msg ∧
              ∃ pool', a_1.result = some (some pool') ∧ y.1 = pool'.key.keyNo))
          (State.settle (hooks wide) s.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
            { s with attemptsSpent := met, runs := s.runs.set c a' ++
              [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] }) := by
        intro met a' hw' hts
        have h1 : (s.runs.set c a' ++ [(⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ :
            OnlineRun G)])[s.runs.length]? = some ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩ := by
          rw [List.getElem?_append_right (by simp)]; simp
        have hc1 : WaitsClean ({ s with attemptsSpent := met, runs := s.runs.set c a' ++
            [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] } : State G) := by
          intro b hb k hk' r l
          rcases List.mem_append.1 hb with u | u
          · exact waitsClean_set hc (fun k hk r l => hc a (List.mem_of_getElem? ha) k (hw' ▸ hk) r l) b u k hk' r l
          · simp only [List.mem_singleton] at u; subst u; simp at hk'
        refine leaves_mono (settle_signing wide a.transcript.task a.party pool ts msg _ h1) fun res v => ?_
        obtain ⟨mu, hmu⟩ := v.phases
        refine ⟨v.clean hc1, fun τ hτ _ => ?_, fun y hy => ?_⟩
        · rcases v.tags τ hτ with u | ⟨e1, e2, e3⟩
          · exact .inl u
          · exact .inr ⟨hts, a, rfl, e1, e2, e3⟩
        · rw [hmu] at hy
          rcases List.mem_cons.1 hy with rfl | u
          · exact .inr ⟨hts, a, rfl, rfl, rfl, pool, hk, rfl⟩
          · exact .inl u
      split_ifs
      all_goals first | exact ⟨hc, OpenNew.refl _ _ _⟩ | (rename_i hcond; exact key _ _ rfl hcond.1)

theorem enter_open (wide : Bool → X Vals) (e : Entry G) (s : State G) (hc : WaitsClean s) :
    Leaves (fun res : Response G × State G => WaitsClean res.2 ∧ res.2.sessions = s.sessions ∧ ∀ τ ∈ res.2.tags, τ ∈ s.tags ∨ τ.2.1 = e.transcript)
      (State.enter (hooks wide) e s) := by
  have jp : ∀ (own : OutputShares) (p : PostCommit G (Option ReadyBatch)), NoSpend p →
      Leaves (fun res : Response G × State G => WaitsClean res.2 ∧ res.2.sessions = s.sessions ∧ ∀ τ ∈ res.2.tags, τ ∈ s.tags ∨ τ.2.1 = e.transcript)
        (State.settle (hooks wide) s.runs.length p
          { s with runs := s.runs ++ [(⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩ : OnlineRun G)] }) := by
    intro own p hp
    have h1 : (s.runs ++ [(⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩ : OnlineRun G)])[s.runs.length]? =
        some ⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩ := by
      rw [List.getElem?_append_right (by simp)]; simp
    have hc1 : WaitsClean ({ s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩] } : State G) := by
      intro b hb k hk' r l
      rcases List.mem_append.1 hb with u | u
      · exact hc b u k hk' r l
      · simp only [List.mem_singleton] at u; subst u; simp at hk'
    refine leaves_mono (settle_clean wide p hp _ h1) fun res v => ⟨v.clean hc1, v.phases, fun τ hτ => ?_⟩
    rcases v.tags τ hτ with u | ⟨-, e2, -⟩
    · exact .inl u
    · exact .inr e2
  unfold State.enter
  dsimp only
  split
  · exact leaves_bind (P := fun x : OutputShares × PostCommit G (Option ReadyBatch) => NoSpend x.2)
      (leaves_map' (leaves_true _) fun _ _ => NoSpend.map _ (noSpend_keygen _ _ _ _ _)) fun op hp => by
        obtain ⟨own, p⟩ := op; exact jp own p hp
  · exact jp _ _ (NoSpend.map _ (noSpend_loading _ _ _ _ _))
  · exact jp _ _ (NoSpend.map _ (noSpend_resharing _ _ _ _ _))
end Refine.MoulinMajorityFull
