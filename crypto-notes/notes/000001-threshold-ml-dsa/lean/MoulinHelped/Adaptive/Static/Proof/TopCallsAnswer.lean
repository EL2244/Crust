-- Counterpart under static corruption: `MoulinHelped.Proof.TopCallsAnswer`.
import MoulinHelped.Adaptive.Static.Proof.TopCallsState
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open MoulinHelped.Adaptive.Fast.Top
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q : Type} {R : Q → Type}

theorem elim_inr {γ δ ε : Type} (o : Option γ) {z y : ε} (f : γ → δ)
    (h : o.elim (Sum.inr z) (fun x => Sum.inl (f x)) = (Sum.inr y : δ ⊕ ε)) : y = z := by
  cases o <;> simp_all
theorem take_gives_inr {H O Q' : Type} {R' : Q' → Type} {β' : Type} {a : Run G H O Q' R' β'} {tags : List (Tag G)}
    {apart : Party G → Prop} {r : Broadcast G} {p : Private G} {y : PartySteps G O Q' R' β'}
    (h : a.take tags apart r p = some (.inr y)) : ∃ k ∈ a.wait, ∃ l, y = k r l := by
  unfold Run.take at h
  cases hw : a.wait with
  | none => simp [hw] at h
  | some k =>
    cases hl : a.log.head? with
    | none => simp [hw, hl] at h
    | some sb =>
      refine ⟨k, rfl, ?_⟩
      simp only [hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      split_ifs at h
      all_goals exact ⟨_, elim_inr _ _ h⟩
theorem calm_append {s : List (OnlineRun G)} (h : ∀ a ∈ s, ∀ k ∈ a.wait, ∀ r l, Tame (k r l)) (y : OnlineRun G)
    (hy : y.wait = none) : ∀ a ∈ s ++ [y], ∀ k ∈ a.wait, ∀ r l, Tame (k r l) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a ha
  · rw [List.mem_singleton.1 ha, hy]; intro k hk; cases hk

theorem Fast.Top.mem_of_lookup {β : Type} {l : List (ℕ × β)} {c : ℕ} {k : β} (h : l.lookup c = some k) : ∃ y ∈ l, y.2 = k := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons y l ih =>
    obtain ⟨d, k'⟩ := y
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self .., rfl⟩
    · obtain ⟨z, hz, e⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, e⟩
theorem calm_map {α β : Type} {p : PostCommit G α} (h : Tame p) (f : α → β) : Tame (f <$> p) := fine_map h

section
variable {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b : ℕ} (hη : η.Counts c a b)
include hη
theorem spends_enter (e : Entry G) (s : State G) (hs : s.Tame) : Law.Spends c (State.enter η e s) 0 fun y _ => y.2.Tame := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  have go (p : PostCommit G (Option ReadyBatch)) (own : OutputShares) (hp : p.Plain) (hc : Tame p) :
      Law.Spends c (State.settle η s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] })
        0 fun y _ => y.2.Tame :=
    spends_settle_plain hη _ _ _ ⟨calm_append hs.runs _ rfl, hs.waits⟩ hp hc
  cases t with
  | keygen ρ =>
    simp only [State.enter]
    exact Law.spends_bind.2 (Law.spends_map.2 (Law.spends_of_calls (hη.wide _) le_rfl fun w m _ =>
      spends_up (go _ _ ((plain_keying ..).map _) (calm_map (calm_keying (.keygen ρ) j _ no of) _)) (Nat.zero_le _) fun _ _ _ h _ => h))
  | batch S key K =>
    simp only [State.enter]
    exact go _ _ ((plain_loading ..).map _) (calm_map (calm_loading (.batch S key K) j key _ told) _)
  | reshare S key ρ =>
    simp only [State.enter]
    exact go _ _ ((plain_handing ..).map _) (calm_map (calm_handing (.reshare S key ρ) j key ρ no) _)
theorem calls_peek (r : OnlineRun G) (s : State G) (p : PostCommit G Unit) : ∀ n, Fine p n (fun _ _ => True) →
    Law.Calls c (State.peek η r s p) (a * n) := by
  induction p with
  | ask z k ih =>
    intro n hp
    have e : a * n = a * z.cost + a * (n - z.cost) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
    exact Law.calls_bind.2 (Law.spends_of_calls (hη.lift _ _ (calls_serve s r z)) (by omega) fun y m h =>
      Law.calls_mono (ih y.1 _ (hp.2 y.1)) (by omega))
  | _ => exact fun _ _ => trivial
theorem spends_answer (x : OnlineMove G) (s : State G) (hs : s.Tame) :
    Law.Spends c (State.answer η x s) (a * 1024 + b) fun y _ => y.2.Tame := by
  cases x with
  | ora z =>
    simp only [State.answer]
    exact Law.spends_map.2 (Law.spends_of_calls (hη.lift _ 1 (calls_one _))
      (le_trans (Nat.mul_le_mul_left a (by norm_num : 1 ≤ 1024)) (Nat.le_add_right _ _)) fun _ _ _ => hs)
  | look => exact hs
  | next i r p =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some run =>
      dsimp only
      have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases ht : run.take s.tags (fun _ => False) r p with
      | none => exact hs
      | some y =>
        dsimp only
        cases y with
        | inl w => exact ⟨calm_set hs.runs i _ fun k hk => (by cases hk), hs.waits⟩
        | inr q =>
          obtain ⟨k, hk, l, rfl⟩ := take_gives_inr ht
          refine spends_settle hη i _ _ 1024 ?_ (hrun k hk r l)
          exact ⟨calm_set hs.runs i _ fun k hk => (by cases hk), hs.waits⟩
  | sign i ts msg =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some run =>
      dsimp only
      have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases hk : run.result with
      | none => exact hs
      | some o =>
        cases o with
        | none => exact hs
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact hs
            | exact spends_settle hη _ _ _ 1024 ⟨calm_append (calm_set hs.runs i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg) } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl, hs.waits⟩
                (calm_map (calm_signing ..) _)
  | fastSign i ts msg x =>
    simp only [State.answer]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some run =>
      dsimp only
      have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
      cases hk : run.result with
      | none => exact hs
      | some o =>
        cases o with
        | none => exact hs
        | some pool =>
          dsimp only
          split_ifs
          all_goals first
            | exact hs
            | exact spends_brief hη _ x _ _ 1024 ⟨calm_append (calm_set hs.runs i
                { run with result := some (some { pool with image := fun τ => if τ ∈ ts then none else pool.image τ }) } hrun)
                ⟨run.party, ⟨run.transcript.task, { request := (ts, msg), fast := true } :: run.transcript.past⟩, run.own, [], none, none⟩ rfl,
                hs.waits⟩ (calm_short ..)
  | fastNext i r x =>
    simp only [State.answer]
    split
    · rename_i run k e
      obtain ⟨hr, hk⟩ := Prod.mk.inj e
      obtain ⟨y, hy, rfl⟩ := mem_of_lookup hk
      exact spends_brief hη _ x _ _ 1024 ⟨calm_set hs.runs i _ (hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)),
        fun z hz => hs.waits z (List.mem_of_mem_filter hz)⟩ (hs.waits y hy r 0)
    · exact hs
  | peek i r =>
    simp only [State.answer]
    split
    · rename_i run k e
      obtain ⟨y, hy, rfl⟩ := mem_of_lookup (Prod.mk.inj e).2
      exact Law.spends_map.2 (Law.spends_of_calls (calls_peek hη run s _ 1024 (hs.waits y hy r 0)) (Nat.le_add_right _ _) fun _ _ _ => hs)
    · exact hs
end
end MoulinHelped.Adaptive
