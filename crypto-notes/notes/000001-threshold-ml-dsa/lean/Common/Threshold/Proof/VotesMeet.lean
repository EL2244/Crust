import Common.Threshold.Proof.Votes
/-! # The list of votes: facts on its logs, and the goals that it meets -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {g : (x : Q) → R x} {code : Ballot N → Bytes} {π : Policy N Γ}
  {pub : Fin N → Γ.PK} {sk : Fin N → Γ.SK} {l : List (Event (votes code π))}

theorem next_request (d : Desk N Γ) (run k : ℕ) (x : Input N Γ) (r : Request (VoteTypes N Γ)) :
    (d.next g code run x).request k = some r ↔ (run = k ∧ x = .inl (.coordinate r)) ∨
      (¬ (run = k ∧ ∃ r', x = .inl (.coordinate r')) ∧ d.request k = some r) := by
  unfold Desk.next; split
  · rename_i r'
    by_cases h : run = k
    · subst h; simp
    · simp [h, update_of_ne (Ne.symm h)]
  · split_ifs <;> simp [Desk.take]
  · rename_i h _
    have : ∀ r', x ≠ .inl (.coordinate r') := fun r' e => h r' e
    simp [this]
/-- A run coordinates the request on which it started. -/
theorem request_iff (h : Tr g code π pub sk l) (i : Fin N) (run : ℕ) (r : Request (VoteTypes N Γ)) :
    (deskOf g code π pub sk i l).request run = some r ↔ (Log.mk pub l).Started i run (.coordinate r) := by
  induction h with
  | nil => simp [deskOf, Log.Started]
  | corrupt j _ ih => rw [started_corrupt]; exact ih
  | @step j k x o n l _ hm _ ih =>
    rw [started_step]; simp only [deskOf]
    by_cases e : j = i
    · subst e
      rw [if_pos rfl, next_request, ih]
      constructor
      · rintro (⟨a, b⟩ | ⟨-, b⟩)
        · exact .inl ⟨rfl, a, b⟩
        · exact .inr b
      · rintro (⟨-, a, b⟩ | b)
        · exact .inl ⟨a, b⟩
        · refine .inr ⟨?_, b⟩
          rintro ⟨rfl, r', rfl⟩; exact hm.2.2 rfl _ b
    · rw [if_neg e, ih]; simp [e]
theorem next_votes (d : Desk N Γ) (run k : ℕ) (x : Input N Γ) (b : Ballot N) (c : Fin N) :
    (d.next g code run x).votes k b c = d.votes k b c ∨
      ∃ s, x = .inr (some (c, b, s)) ∧ run = k ∧ Valid g code d.pub (c, b, s) ∧ (d.next g code run x).votes k b c = some s := by
  unfold Desk.next; split
  · exact .inl rfl
  · rename_i v
    split_ifs with hv
    · by_cases e : k = run ∧ b = v.2.1 ∧ c = v.1
      · obtain ⟨rfl, rfl, rfl⟩ := e
        exact .inr ⟨v.2.2, rfl, rfl, hv, by simp [Desk.take]⟩
      · exact .inl (by simp only [Desk.take, if_neg e])
    · exact .inl rfl
  · exact .inl rfl
/-- Each vote that a machine keeps verifies, and arrived. -/
theorem votes_valid (i : Fin N) (run : ℕ) (b : Ballot N) (c : Fin N) (s : Γ.Sig)
    (h : (deskOf g code π pub sk i l).votes run b c = some s) :
    Valid g code pub (c, b, s) ∧ some (c, b, s) ∈ (Log.mk pub l).got i run := by
  induction l with
  | nil => simp [deskOf] at h
  | cons e l ih =>
    cases e with
    | corrupt j => rw [got_corrupt]; exact ih h
    | step j k x o n =>
      have old : (deskOf g code π pub sk i l).votes run b c = some s → Valid g code pub (c, b, s) ∧
          some (c, b, s) ∈ (Log.mk (S := votes code π) pub (.step j k x o n :: l)).got i run := fun h' => by
        refine ⟨(ih h').1, ?_⟩
        rcases x with t | y
        · rw [got_inl]; exact (ih h').2
        · rw [got_inr]; exact List.mem_append_right _ (ih h').2
      simp only [deskOf] at h
      split_ifs at h with e
      · rcases next_votes (g := g) (code := code) (deskOf g code π pub sk i l) k run x b c with a | ⟨s', rfl, rfl, hv, a⟩
        · exact old (a ▸ h)
        · rw [a] at h; cases h
          rw [(desk_pub i l).1] at hv
          exact ⟨hv, by rw [got_inr]; simp [e]⟩
      · exact old h
/-- A valid vote that arrived is kept. -/
theorem votes_kept (i : Fin N) (run : ℕ) (b : Ballot N) (c : Fin N) (s : Γ.Sig) (hv : Valid g code pub (c, b, s))
    (h : some (c, b, s) ∈ (Log.mk pub l).got i run) : ((deskOf g code π pub sk i l).votes run b c).isSome := by
  induction l with
  | nil => simp [Log.got] at h
  | cons e l ih =>
    cases e with
    | corrupt j => rw [got_corrupt] at h; exact ih h
    | step j k x o n =>
      have old : some (c, b, s) ∈ (Log.mk pub l).got i run →
          ((deskOf g code π pub sk i (.step j k x o n :: l)).votes run b c).isSome := fun h' => by
        simp only [deskOf]; split_ifs
        · rcases next_votes (g := g) (code := code) (deskOf g code π pub sk i l) k run x b c with a | ⟨s', -, -, -, a⟩
          · rw [a]; exact ih h'
          · rw [a]; rfl
        · exact ih h'
      rcases x with t | y
      · rw [got_inl] at h; exact old h
      · rw [got_inr] at h
        rcases List.mem_append.1 h with h1 | h1
        · by_cases e : j = i ∧ k = run
          · rw [if_pos e] at h1
            obtain ⟨rfl, rfl⟩ := e
            obtain rfl := List.mem_singleton.1 h1
            simp only [deskOf, if_true, Desk.next, (desk_pub j l).1, if_pos hv, Desk.take]; simp
          · rw [if_neg e] at h1; simp at h1
        · exact old h1
/-- A signer that approved a sound request sent a valid vote to its coordinator. -/
theorem vote_sent (h : Tr g code π pub sk l) (hw : VotedWell g code π pub l) {c : Fin N} {run : ℕ}
    {r : Request (VoteTypes N Γ)} (hs : (Log.mk pub l).Started c run (.sign r)) (hc : c ∈ r.signers) (hr : Sound r) :
    ∃ s, Valid g code pub (c, ballotOf r, s) ∧
      some (c, ballotOf r, s) ∈ (voteWire code π).sent ⟨pub, l⟩ r.aux.1 r.aux.2 := by
  induction h with
  | nil => simp [Log.Started] at hs
  | corrupt j _ ih =>
    rw [started_corrupt] at hs; rw [sent_corrupt]; exact ih (hw.suffix (List.suffix_cons _ _)) hs
  | @step j k x o n l _ _ sy ih =>
    rw [started_step] at hs; rw [sent_step]
    rcases hs with ⟨rfl, rfl, rfl⟩ | hs
    · obtain ⟨s, rfl, hv⟩ := hw _ _ _ _ _ List.mem_cons_self hc hr
      exact ⟨s, hv, List.mem_append_left _ (by simp [voteWire])⟩
    · obtain ⟨s, a, b⟩ := ih (hw.suffix (List.suffix_cons _ _)) hs; exact ⟨s, a, List.mem_append_right _ b⟩
theorem names_it (h : Tr g code π pub sk l) {i : Fin N} {run : ℕ} {r : Request (VoteTypes N Γ)}
    (hs : (Log.mk pub l).Started i run (.coordinate r)) : r.aux = (i, run) := by
  induction h with
  | nil => simp [Log.Started] at hs
  | corrupt j _ ih => rw [started_corrupt] at hs; exact ih hs
  | @step j k x o n l _ hm _ ih =>
    rw [started_step] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | hs
    · exact hm.2.1.1 r rfl
    · exact ih hs
/-- What a step notes is a release, or comes from the policy on a sound request, with the tick only at a tick. -/
theorem says_note {d : Desk N Γ} {i : Fin N} {run : ℕ} {x : Input N Γ} {o n} (h : Says g code π d i run x o n) {y} (hy : y ∈ n) :
    y = .release () ∨ ∃ t r got, y ∈ π t r got ∧ (t = true → x = .inr none ∧ d.request run = some r ∧ Sound r ∧
      got = d.votes run (ballotOf r)) := by
  have pol : ∀ (d' : Desk N Γ) t, y ∈ d'.notes π run t →
      ∃ r, y ∈ π t r (d'.votes run (ballotOf r)) ∧ d'.request run = some r ∧ Sound r := by
    intro d' t h; unfold Desk.notes at h
    split at h
    · rename_i r hr; split_ifs at h with hs
      · exact ⟨r, h, hr, hs⟩
      · simp at h
    · simp at h
  rcases x with t | v
  · cases t with
    | sign r =>
      simp only [Says] at h; split_ifs at h
      · obtain ⟨s, -, rfl, -⟩ := h; exact .inl (List.mem_singleton.1 hy)
      · rw [h.2] at hy; simp at hy
    | coordinate r => obtain ⟨r', a, -⟩ := pol _ _ (h.2 ▸ hy); exact .inr ⟨_, _, _, a, by simp⟩
    | _ => rw [h.2] at hy; simp at hy
  · cases v with
    | none => obtain ⟨r', a, b, c⟩ := pol _ _ (h.2 ▸ hy); exact .inr ⟨_, _, _, a, fun _ => ⟨rfl, b, c, rfl⟩⟩
    | some v => obtain ⟨r', a, -⟩ := pol _ _ (h.2 ▸ hy); exact .inr ⟨_, _, _, a, by simp⟩
/-- The policy notes no key and no erasure, and gives up at a tick alone. -/
def Calm (π : Policy N Γ) : Prop :=
  (∀ t r got k, .key k ∉ π t r got) ∧ (∀ r got, .abort ∉ π false r got) ∧ ∀ t r got h, .erased h ∉ π t r got
/-- A note that is no release, and that the policy never gives, is in no log. -/
theorem no_note {y : Note (VoteTypes N Γ)} (hy : y ≠ .release ()) (hπ : ∀ t r got, y ∉ π t r got) (h : Tr g code π pub sk l)
    (i : Fin N) (run : ℕ) : ¬ (Log.mk pub l).Noted i run y := by
  induction h with
  | nil => simp [Log.Noted]
  | corrupt j _ ih => simpa [Log.Noted] using ih
  | @step j k' x o n l _ _ sy ih =>
    rintro ⟨x', o', n', hm, hk⟩
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      rcases says_note sy hk with e | ⟨t, r, got, a, -⟩
      · exact hy e
      · exact hπ _ _ _ a
    · exact ih ⟨x', o', n', hm, hk⟩
theorem no_key (hπ : Calm π) (h : Tr g code π pub sk l) (i : Fin N) (run : ℕ) k : ¬ (Log.mk pub l).Noted i run (.key k) :=
  no_note (by simp) (fun t r got => hπ.1 t r got k) h i run
theorem ticks_step (j : Fin N) (k : ℕ) (x : Input N Γ) o n (i : Fin N) (run : ℕ) :
    (voteWire code π).ticks ⟨pub, .step j k x o n :: l⟩ i run =
      (if j = i ∧ k = run ∧ x = .inr none then 1 else 0) + (voteWire code π).ticks ⟨pub, l⟩ i run := by
  unfold Wire.ticks
  rcases x with t | y
  · rw [got_inl]; simp
  · rw [got_inr, @List.count_append _ (_)]; congr 1
    by_cases e : j = i ∧ k = run
    · cases y <;> simp [e, voteWire]
    · rw [if_neg e, if_neg (fun h => e ⟨h.1, h.2.1⟩)]; rfl
theorem over_iff (hπ : Calm π) (h : Tr g code π pub sk l) (i : Fin N) (run : ℕ) :
    (voteWire code π).Over ⟨pub, l⟩ 1 i run ↔ 1 ≤ (voteWire code π).ticks ⟨pub, l⟩ i run := by
  refine ⟨fun o => o.elim (fun a => ?_) id, .inr⟩
  clear o
  induction h with
  | nil => simp [Log.notes] at a
  | corrupt j _ ih => rw [notes_corrupt] at a; unfold Wire.ticks; rw [got_corrupt]; exact ih a
  | @step j k x o n l _ _ sy ih =>
    rw [notes_step] at a; rw [ticks_step]
    rcases List.mem_append.1 a with a | a
    · split_ifs at a with e
      · rcases says_note sy a with e' | ⟨t, r, got, b, c⟩
        · cases e'
        · cases t with
          | false => exact absurd b (hπ.2.1 _ _)
          | true => rw [if_pos ⟨e.1, e.2, (c rfl).1⟩]; omega
      · simp at a
    · have := ih a; omega
/-- A session is first over at its first tick. -/
theorem first_over (hπ : Calm π) (h : Tr g code π pub sk l) {i : Fin N} {run : ℕ} {v : Log (votes code π)}
    (hv : (Log.mk pub l).first (fun v => (voteWire code π).Over v 1 i run) = some v) :
    ∃ o n u, v = ⟨pub, .step i run (.inr none) o n :: u⟩ ∧ Tr g code π pub sk (.step i run (.inr none) o n :: u) := by
  obtain ⟨u, rfl, hu, hP, hn⟩ := first_some pub l _ v hv
  have tu := h.suffix hu
  rw [over_iff hπ tu] at hP
  cases u with
  | nil => simp [Wire.ticks, Log.got] at hP
  | cons e u =>
    have := hn e u rfl
    rw [over_iff hπ tu.tail] at this
    cases e with
    | corrupt j => unfold Wire.ticks at hP this; rw [got_corrupt] at hP; exact absurd hP this
    | step j k x o n =>
      rw [ticks_step] at hP
      split_ifs at hP with e
      · obtain ⟨rfl, rfl, rfl⟩ := e; exact ⟨o, n, u, rfl, tu⟩
      · omega
/-- At a tick, the coordinator notes what its policy says of the votes that it holds. -/
theorem tick_notes {i : Fin N} {run : ℕ} {o n} (h : Tr g code π pub sk (.step i run (.inr none) o n :: l))
    {r : Request (VoteTypes N Γ)} (hs : (Log.mk pub l).Started i run (.coordinate r)) (hr : Sound r) :
    n = π true r ((deskOf g code π pub sk i l).votes run (ballotOf r)) := by
  cases h with
  | step t hm sy => rw [sy.2, Desk.notes, (request_iff t i run r).2 hs]; simp only [if_pos hr]
/-- At a tick, the coordinator holds the vote of each signer that approved its request, if each signer voted well. -/
theorem at_tick {i : Fin N} {run : ℕ} {o n} (h : Tr g code π pub sk (.step i run (.inr none) o n :: l))
    (hw : VotedWell g code π pub l) {r : Request (VoteTypes N Γ)} (hs : (Log.mk pub l).Started i run (.coordinate r)) (hr : Sound r) :
    n = π true r ((deskOf g code π pub sk i l).votes run (ballotOf r)) ∧ ∀ c ∈ r.signers, (Log.mk pub l).Approved c r →
      ((deskOf g code π pub sk i l).votes run (ballotOf r) c).isSome := by
  cases h with
  | step t hm sy =>
    refine ⟨?_, fun c hc ⟨j, hj, k, ha⟩ => ?_⟩
    · rw [sy.2, Desk.notes, (request_iff t i run r).2 hs]; simp only [if_pos hr]
    · obtain rfl : j = c := hj
      obtain ⟨s, hv, hm'⟩ := vote_sent t hw ha hc hr
      rw [names_it t hs] at hm'
      have := (hm.2.1.2 none rfl).2
      rw [if_pos (show none = (voteWire code π).tick from rfl)] at this
      exact votes_kept i run _ j s hv (this i run hm.1 ⟨_, hs⟩ _ hm')
theorem approved_tick {i : Fin N} {run : ℕ} {y o n} {c : Fin N} {r : Request (VoteTypes N Γ)} :
    (Log.mk (S := votes code π) pub (.step i run (.inr y) o n :: l)).Approved c r ↔ (Log.mk pub l).Approved c r := by
  simp [Log.Approved, Log.Party, started_step]
theorem started_tick {i j : Fin N} {run k : ℕ} {y o n} {t} :
    (Log.mk (S := votes code π) pub (.step i run (.inr y) o n :: l)).Started j k t ↔ (Log.mk pub l).Started j k t := by
  simp [started_step]
/-- Enough valid votes of members are a valid signature. -/
theorem votes_verify (k : ℕ × Finset (Fin N)) (m : Bytes) (got : Fin N → Option Γ.Sig)
    (hv : ∀ c s, got c = some s → Valid g code pub (c, (k, m), s)) {D : Finset (Fin N)} (hD : D ⊆ k.2)
    (hT : k.1 ≤ #{c ∈ D | (got c).isSome}) : Sure g ((votes code π).verify pub k m got) := by
  intro b hb
  change b ∈ (fixed g (each N (fun c => (got c).elim (pure False) (Γ.verify (pub c) (code (k, m)))) >>= fun ok =>
    pure (k.1 ≤ #{c ∈ k.2 | ok c}))).support at hb
  rw [mem_support_fixed_bind] at hb
  obtain ⟨ok, hok, hb⟩ := hb
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]
  refine hT.trans (card_le_card fun c hc => ?_)
  rw [mem_filter] at hc ⊢
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hc.2
  have := mem_support_each g _ ok hok c
  rw [hs] at this
  exact ⟨hD hc.1, hv c s hs _ this⟩
/-- The request of a live session is sound. -/
theorem live_sound (hπ : Calm π) (h : Tr g code π pub sk l) {b : Bool} {p : Session (VoteTypes N Γ)}
    {r : Request (VoteTypes N Γ)} (hl : (voteModel code π).Live ⟨pub, l⟩ b p r) : Sound r := by
  obtain ⟨-, -, rd, -, pr, ln⟩ := hl
  have e : ∀ h, (voteModel code π).Line ⟨pub, l⟩ true p.origin h → h = p.origin := by
    intro h' hl; induction hl with
    | first => rfl
    | next _ _ _ hp _ => obtain ⟨i, -, run, aux, -, hk⟩ := hp; exact absurd hk (no_key hπ h _ _ _)
  have gv : p.origin.com = ⟨p.origin.key.1, p.origin.key.2, ()⟩ := by
    rcases pr.1 with a | ⟨c, -, i, -, run, aux, -, hk⟩
    · exact a
    · exact absurd hk (no_key hπ h _ _ _)
  rw [← e _ ln] at gv
  refine ⟨gv, ?_⟩
  have := rd.1; rw [gv] at this; exact this

theorem calm_fair : Calm (fair (N := N) (Γ := Γ)) := by
  refine ⟨fun t r got k h => ?_, fun r got h => ?_, fun t r got k h => ?_⟩ <;> unfold fair at h <;> split_ifs at h <;> simp_all
/-- With enough votes at a tick, the honest policy has noted a valid signature. -/
theorem fair_signed {l : List (Event (votes code (fair (Γ := Γ))))} {i : Fin N} {run : ℕ} {o n}
    (h : Tr g code fair pub sk (.step i run (.inr none) o n :: l)) {r : Request (VoteTypes N Γ)} (org : Holding (VoteTypes N Γ))
    (hs : (Log.mk pub l).Started i run (.coordinate r)) (hr : Sound r)
    (hT : r.share.key.1 ≤ #{c ∈ r.signers | ((deskOf g code fair pub sk i l).votes run (ballotOf r) c).isSome}) :
    Sure g ((Log.mk (S := votes code fair) pub (.step i run (.inr none) o n :: l)).signed ⟨org, i, run⟩ r) := by
  refine signed_sure g _ _ _ ((deskOf g code fair pub sk i l).votes run (ballotOf r)) ?_ ?_
  · rw [notes_step, if_pos ⟨rfl, rfl⟩, tick_notes h hs hr, fair, if_pos hT]; simp
  · exact votes_verify _ _ _ (fun c s e => (votes_valid i run _ c s e).1) hr.2 hT

theorem adv_zero {α : Type} (hD : DetVerifier Γ) (C : Finset (Fin N)) (win : Goal (votes code π) α) (A : Adversary (votes code π) α)
    (h : ∀ pub sk a c, VoteInv g code π pub sk C c → ∀ b ∈ (fixed g (win a c)).support, ¬ b) :
    (voteModel code π).adv (.fixed g) C win A = 0 := by
  rw [Model.adv, Env.Pr_fixed, fixed_false_of_support]
  · simp
  intro b hb
  rw [Model.game, mem_support_fixed_bind] at hb
  obtain ⟨⟨a, c⟩, hp, hb⟩ := hb
  obtain ⟨pub, sk, I⟩ := play_inv hD C A _ hp
  exact h pub sk a c I b hb

theorem faithful (pub : Fin N → Γ.PK) : (voteWire code π).Faithful pub := by
  intro j k o m hm
  cases o with
  | none => simp [voteWire] at hm
  | some o => simp only [voteWire, Option.map_some, Option.toList_some, List.mem_singleton] at hm; subst hm; simp [voteWire]

/-- Under the honest policy a log in which each signer voted well has no stalled session. -/
theorem stalled_leaf (pub : Fin N → Γ.PK) (sk : Fin N → Γ.SK) {C : Finset (Fin N)}
    (a : Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) (c : Config (votes code fair))
    (I : VoteInv g code fair pub sk C c) (hw : VotedWell g code fair pub c.log.events) :
    ∀ b ∈ (fixed g ((voteModel code fair).stalled (voteWire code fair) 1 a c)).support, ¬ b := by
  obtain ⟨⟨org, i, run⟩, r⟩ := a
  obtain ⟨⟨p, l⟩, st, sh⟩ := c
  intro b hb
  obtain rfl : p = pub := I.pub_eq
  simp only [Model.stalled] at hb
  split at hb
  · rename_i v hv
    obtain ⟨o, n, u, rfl, t⟩ := first_over calm_fair I.tr hv
    obtain ⟨u', ev, hu', -, -⟩ := first_some p l _ _ hv
    have eu : Event.step i run (.inr none) o n :: u = u' := congrArg Log.events ev
    have hwu : VotedWell g code fair p u := (hw.suffix (eu ▸ hu')).suffix (List.suffix_cons _ _)
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]; rintro ⟨lv, ns⟩
    have hr := live_sound calm_fair t lv
    obtain ⟨-, st', ⟨-, -, ap, hT⟩, -⟩ := lv
    rw [started_tick] at st'
    refine ns (fair_signed t org st' hr ?_ s hs)
    have hT := hT.resolve_left (by simp)
    rw [hr.1] at hT
    refine hT.trans (card_le_card fun c hc => ?_)
    rw [mem_filter] at hc ⊢
    exact ⟨hc.1, (at_tick t hwu st' hr).2 c hc.1 (approved_tick.1 (ap c hc.1 hc.2).2.2.1)⟩
  · simp at hb; simp [hb]

/-- Under the honest policy a log in which each signer voted well frames nobody. -/
theorem framed_leaf (pub : Fin N → Γ.PK) (sk : Fin N → Γ.SK) {C : Finset (Fin N)}
    (a : (Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) × Fin N × Unit) (cf : Config (votes code fair))
    (I : VoteInv g code fair pub sk C cf) (hw : VotedWell g code fair pub cf.log.events) :
    ∀ b ∈ (fixed g ((voteModel code fair).framed a cf)).support, ¬ b := by
  obtain ⟨⟨⟨org, i, run⟩, r⟩, c, e⟩ := a
  obtain ⟨⟨p, l⟩, st, sh⟩ := cf
  intro b hb
  obtain rfl : p = pub := I.pub_eq
  simp only [Model.framed, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  rw [hb]; rintro ⟨-, st', -, -, v, hv, ap⟩
  obtain ⟨u, rfl, hu, hP', hn⟩ := first_some p l _ v hv
  have tu := I.tr.suffix hu
  cases u with
  | nil => simp [Log.notes] at hP'
  | cons ev u =>
    have := hn ev u rfl
    cases ev with
    | corrupt j => rw [notes_corrupt] at hP'; exact this hP'
    | step j k x o n =>
      rw [notes_step] at hP'
      have hb' := (List.mem_append.1 hP').resolve_right this
      split_ifs at hb' with ej
      · obtain ⟨rfl, rfl⟩ := ej
        cases tu with
        | step t hm sy =>
          rcases says_note sy hb' with e' | ⟨tk, r', got, a, hc⟩
          · cases e'
          · unfold fair at a
            split_ifs at a with h1 h2
            · simp at a
            · obtain ⟨rfl, rq, hr, rfl⟩ := hc h2
              have s' := (request_iff t j k r').1 rq
              obtain rfl : r' = r := by
                have a1 := (request_iff I.tr j k r').2 (started_suffix p l ((List.suffix_cons _ _).trans hu) s')
                have a2 := (request_iff I.tr j k r).2 st'
                exact Option.some.inj (a1.symm.trans a2)
              simp at a
              have := (at_tick (.step t hm sy) (hw.suffix ((List.suffix_cons _ _).trans hu)) s' hr).2 c a.1
                (approved_tick.1 ap.2.2.1)
              simp [a.2] at this
            · simp at a
      · simp at hb'

/-- Under the honest policy each abort is explained, whether or not the signers voted well. -/
theorem unexplained_leaf (pub : Fin N → Γ.PK) (sk : Fin N → Γ.SK) {C : Finset (Fin N)}
    (a : Session (VoteTypes N Γ) × Request (VoteTypes N Γ)) (c : Config (votes code fair))
    (I : VoteInv g code fair pub sk C c) :
    ∀ b ∈ (fixed g ((voteModel code fair).unexplained (voteWire code fair) 1 a c)).support, ¬ b := by
  obtain ⟨⟨org, i, run⟩, r⟩ := a
  obtain ⟨⟨p, l⟩, st, sh⟩ := c
  intro b hb
  obtain rfl : p = pub := I.pub_eq
  simp only [Model.unexplained] at hb
  split at hb
  · rename_i v hv
    obtain ⟨o, n, u, rfl, t⟩ := first_over calm_fair I.tr hv
    rw [mem_support_fixed_bind] at hb
    obtain ⟨s, hs, hb⟩ := hb
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]; rintro ⟨lv, ns, nb⟩
    have hr := live_sound calm_fair t lv
    obtain ⟨-, st', ⟨-, hT, -⟩, -⟩ := lv
    rw [started_tick] at st'
    rw [hr.1] at hT
    by_cases en : r.share.key.1 ≤ #{c ∈ r.signers | ((deskOf g code fair p sk i u).votes run (ballotOf r) c).isSome}
    · exact ns (fair_signed t org st' hr en s hs)
    · obtain ⟨c, hc, hn⟩ : ∃ c ∈ r.signers, (deskOf g code fair p sk i u).votes run (ballotOf r) c = none := by
        by_contra hx
        refine en (hT.trans (card_le_card fun c hc => mem_filter.2 ⟨hc, ?_⟩))
        exact Option.isSome_iff_ne_none.2 fun e => hx ⟨c, hc, e⟩
      refine nb c () ?_ hc
      rw [notes_step, if_pos ⟨rfl, rfl⟩, tick_notes t st' hr, fair, if_neg en]
      simp [hc, hn]
  · simp at hb; simp [hb]

theorem votes_meet : VotesMeet := by
  intro Q R N Γ code g C hS hD M W
  have al : ∀ w i run y, M.allows w i run (.inr y) := fun _ _ _ _ _ e => by cases e
  refine ⟨⟨one_pos, al, fun A => (adv_zero hD C _ A fun pub sk a c I =>
      stalled_leaf pub sk a c I (votedWell_of_signs hS I.keys I.tr)).le⟩, one_pos, al,
    fun A => (adv_zero hD C _ A fun pub sk a c I => framed_leaf pub sk a c I (votedWell_of_signs hS I.keys I.tr)).le,
    fun A => (adv_zero hD C _ A fun pub sk a c I => unexplained_leaf pub sk a c I).le⟩

theorem votes_wire : VotesWire := by
  intro Q R N Γ code π S W
  refine ⟨faithful, fun i run x d hx => ?_, fun i run d => rfl⟩
  rcases x with t | v
  · cases t with
    | sign r => exact absurd rfl (hx r)
    | _ => exact rfl
  · cases v with
    | none => exact rfl
    | some v => exact leaves_map _ _ (leaves_all _ fun _ => rfl)
end Common.Threshold.Witness
