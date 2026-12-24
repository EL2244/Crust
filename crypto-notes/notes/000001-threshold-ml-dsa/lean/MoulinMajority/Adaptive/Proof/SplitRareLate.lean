import MoulinMajority.Adaptive.Proof.SplitRareOwn
/-! # The steps after the commit point when the coin moves -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {F D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ : ℕ} {e : Coin}
  {z : Stand G} {w : World G} {s : State G} {l : Ledger G}
variable {a : OnlineRun G} {β : Type}

theorem session_task {d : Transcript G} (h : d.sid = some I) : d.task = I.1 := by
  simp only [Transcript.sid, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl
theorem sid_cons {d : Transcript G} {J : SessionId G} (h : d.sid = some J) (r : Broadcast G) :
    (⟨d.task, r :: d.past⟩ : Transcript G).sid = some J := by
  rw [← h]
  obtain ⟨t, _ | ⟨x, past⟩⟩ := d
  · cases h
  · simp only [Transcript.sid, List.getLast?_cons_cons]
theorem bump_own (a : OnlineRun G) : ∃ v, (bumpRun D I e a).own.2 = a.own.2 + Pi.single .checkCoin v := by
  show ∃ v, a.own.2 + (if a.transcript.sid = some I then lump D I e a.party else 0) = _
  unfold lump
  split_ifs
  exacts [⟨_, rfl⟩, ⟨0, by rw [Pi.single_zero]⟩, ⟨0, by rw [Pi.single_zero]⟩]
theorem bumpRun_of (h : a.transcript.sid = some I → lump D I e a.party = 0) : bumpRun D I e a = a := by
  unfold bumpRun
  split_ifs with x
  · rw [h x, add_zero]
  · rw [add_zero]
/-- The steps p send and store the same with the coin moved. -/
def Blind (g : Oracles) (D : Finset (Party G)) (I : SessionId G) (e : Coin) (a : OnlineRun G) (p : PostCommit G (Option ReadyBatch)) : Prop :=
  (∀ key share, Ask.store key share ∈ p.asks g → share (bumpRun D I e a).own.2 = share a.own.2) ∧
    ∀ f k, p.head g = .send f k → f.body (bumpRun D I e a).own.2 = f.body a.own.2
theorem blind_of (h : bumpRun D I e a = a) (p) : Blind g D I e a p := ⟨fun _ _ _ => by rw [h], fun _ _ _ => by rw [h]⟩
theorem Deaf.reads {p : PostCommit G β} (h : Deaf p) (o : OutputShares) (v : Vals) :
    (∀ key share, Ask.store key share ∈ p.asks g → share (o + Pi.single .checkCoin v) = share o) ∧
      ∀ f k, p.head g = .send f k → f.body (o + Pi.single .checkCoin v) = f.body o := by
  induction h with
  | done b => exact ⟨nofun, nofun⟩
  | fail => exact ⟨nofun, nofun⟩
  | send m k hm _ _ => exact ⟨nofun, fun f k' hf => (PartySteps.send.inj hf).1 ▸ hm o v⟩
  | ask x k hx _ ih =>
    refine ⟨fun key share hs => ?_, (ih _).2⟩
    rcases List.mem_cons.1 hs with e | hs
    exacts [hx key share e.symm o v, (ih _).1 key share hs]
theorem blind_deaf {p} (h : Deaf p) : Blind g D I e a p := by
  obtain ⟨v, hv⟩ := bump_own (D := D) (I := I) (e := e) a
  unfold Blind
  rw [hv]
  exact h.reads a.own.2 v
theorem called_bump {a a' : OnlineRun G} (p : PostCommit G β) (seat : a'.party = a.party) (dg : a'.transcript = a.transcript)
    (h : ∀ key share, Ask.store key share ∈ p.asks g → share a'.own.2 = share a.own.2) :
    (bumpS D I e s).called g a' p = bumpS D I e (s.called g a p) := by
  unfold State.called
  generalize p.asks g = l at h
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have e' : (bumpS D I e s).did g a' x = bumpS D I e (s.did g a x) := by
      cases x with
      | store key share => simp only [State.did, seat, h key share List.mem_cons_self]; rfl
      | spend key A m => simp only [State.did, dg]; rfl
      | report key => simp only [State.did, seat]; rfl
      | _ => rfl
    rw [List.foldl_cons, List.foldl_cons, e']
    exact ih fun key share hx => h key share (List.mem_cons_of_mem _ hx)
theorem ends_bump {c : ℕ} {p} (h : Blind g D I e a p) :
    (bumpS D I e s).ends g c (bumpRun D I e a) p = ((s.ends g c a p).1, bumpS D I e (s.ends g c a p).2) := by
  unfold State.ends
  rw [called_bump (a := a) (a' := bumpRun D I e a) p rfl rfl h.1]
  rcases e' : p.head g with b | _ | ⟨f, k⟩ | _
  · refine Prod.ext rfl ?_
    simp only [bumpS, State.mk.injEq, and_true]
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_modify, List.getElem?_map]
    cases (s.called g a p).runs[n]? with
    | none => rfl
    | some x => by_cases hc : c = n <;> simp [hc, bumpRun]
  · rfl
  · simp only [State.sends, h.2 f k e', bumpS, List.map_set]; rfl
  · rfl
theorem take_cont [Bad] {tags r p P} (h : a.take tags (fun _ => False) r p = some (.inr P)) : ∃ k ∈ a.wait, ∃ v, P = k r v := by
  unfold Run.take at h
  rcases hw : a.wait with _ | k
  · simp [hw] at h
  rcases hl : a.log.head? with _ | ⟨f, b⟩
  · simp [hw, hl] at h
  simp only [hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  split_ifs at h
  all_goals
    generalize Finset.min (α := Party G) _ = o at h
    cases o
    · exact ⟨k, rfl, _, (Sum.inr.inj h).symm⟩
    · cases h
/-- A new tag lists the coin only if the run that sends it does. -/
theorem ends_closed {K : Finset (Party G)} {s₁ : State G} (same : s₁.tags = s.tags) {c p} (h : ¬ Opened s I K)
    (no : ∀ f k, PartySteps.head g p = .send f k → a.party ∈ f.echo → a.party ∈ K → a.transcript.sid = some I → a.transcript.past.length ≠ 4) :
    ¬ Opened (s₁.ends g c a p).2 I K := by
  let _ : Bad := ⟨fun _ => False⟩
  rintro ⟨τ, hτ, x⟩
  rcases Hand.ends_tags g s₁ c a p with e' | ⟨f, k, hf, he, e'⟩ <;> rw [e', same] at hτ
  · exact h ⟨τ, hτ, x⟩
  rcases List.mem_cons.1 hτ with rfl | hτ
  exacts [no f k hf he x.1 x.2.1 x.2.2, h ⟨τ, hτ, x⟩]

section
variable (H : Setting D I S key ρ) (T : Told l F s)
include H T
theorem heard_sid (ha : a ∈ s.runs) (r : Broadcast G) : (Hand.heard a r).transcript.sid = some I ↔ a.transcript.sid = some I := by
  refine ⟨fun h => ?_, fun h => sid_cons h r⟩
  obtain ⟨⟨J, -, hJ⟩, -⟩ := T.hands a ha S key ρ ((session_task h).trans H.task)
  exact hJ.trans ((sid_cons hJ r).symm.trans h)
theorem pool_sid (ha : a ∈ s.runs) {pool} (hp : a.result = some (some pool)) {d : Transcript G} (ht : d.task = a.transcript.task) :
    d.sid ≠ some I := fun h => (T.hands a ha S key ρ (ht.symm.trans ((session_task h).trans H.task))).2.1 pool hp
theorem next_bump {c r p} (no : ¬ Opening F D I S s c r p) : @nextOf (Bad.of F) G g (bumpS D I e s) c r p =
    ((@nextOf (Bad.of F) G g s c r p).1, bumpS D I e (@nextOf (Bad.of F) G g s c r p).2) := by
  let _ := Bad.of F
  unfold nextOf
  rw [show (bumpS D I e s).runs[c]? = s.runs[c]?.map (bumpRun D I e) from List.getElem?_map ..]
  rcases hc : s.runs[c]? with _ | a
  · rfl
  have ha := List.mem_of_getElem? hc
  have t : (bumpRun D I e a).take (bumpS D I e s).tags (fun _ => False) r p = a.take s.tags (fun _ => False) r p := rfl
  have v : Hand.heard (bumpRun D I e a) r = bumpRun D I e (Hand.heard a r) := by
    unfold bumpRun
    simp only [heard_sid H T ha r]
    rfl
  have u : ({ bumpS D I e s with runs := (bumpS D I e s).runs.set c (bumpRun D I e (Hand.heard a r)) } : State G) =
      bumpS D I e { s with runs := s.runs.set c (Hand.heard a r) } := by simp only [bumpS, List.map_set]
  simp only [Option.map_some, t, v, u]
  rcases tk : a.take s.tags (fun _ => False) r p with _ | x | P
  · rfl
  · rfl
  refine ends_bump ?_
  by_cases sid : a.transcript.sid = some I
  swap
  · exact blind_of (bumpRun_of fun h => absurd ((heard_sid H T ha r).1 h) sid) _
  obtain ⟨k, hk, y, rfl⟩ := take_cont tk
  have shape := (T.hands a ha S key ρ ((session_task sid).trans H.task)).2.2 k hk
  split_ifs at shape with n
  · exact blind_of (bumpRun_of (a := Hand.heard a r) fun _ => lump_zero H fun old => no ⟨a, hc, sid, old, n, _, tk⟩) _
  · exact blind_deaf (shape r y)
theorem next_closed {c r p} (no : ¬ Opening F D I S s c r p) (h : ¬ Opened s I (S \ D)) :
    ¬ Opened (@nextOf (Bad.of F) G g s c r p).2 I (S \ D) := by
  let _ := Bad.of F
  unfold nextOf
  rcases hc : s.runs[c]? with _ | a
  · exact h
  dsimp only
  rcases tk : a.take s.tags (fun _ => False) r p with _ | x | P
  · exact h
  · exact h
  refine ends_closed (a := Hand.heard a r) rfl h fun _ _ _ _ old sid n => no ⟨a, hc, ?_, old, Nat.succ.inj n, _, tk⟩
  exact (heard_sid H T (List.mem_of_getElem? hc) r).1 sid
theorem open_bump (c ts msg) : openOf g (bumpS D I e s) c ts msg = ((openOf g s c ts msg).1, bumpS D I e (openOf g s c ts msg).2) := by
  unfold openOf
  rw [show (bumpS D I e s).runs[c]? = s.runs[c]?.map (bumpRun D I e) from List.getElem?_map ..]
  rcases hc : s.runs[c]? with _ | a
  · rfl
  have ha := List.mem_of_getElem? hc
  rcases hp : a.result with _ | _ | pool
  · simp only [Option.map_some, show (bumpRun D I e a).result = a.result from rfl, hp]
  · simp only [Option.map_some, show (bumpRun D I e a).result = a.result from rfl, hp]
  have keep {b : OnlineRun G} (ht : b.transcript.task = a.transcript.task) : bumpRun D I e b = b :=
    bumpRun_of fun h => absurd h (pool_sid H T ha hp ht)
  simp only [Option.map_some, keep (b := a) rfl, hp]
  split_ifs
  swap
  · rfl
  have u : ({ bumpS D I e s with runs := (bumpS D I e s).runs.set c (a.left pool ts) ++ [a.wave ts msg] } : State G) =
      bumpS D I e { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] } := by
    simp only [bumpS, List.map_set, List.map_append, List.map_cons, List.map_nil, keep (b := a.left pool ts) rfl, keep (b := a.wave ts msg) rfl]
  have y := ends_bump (g := g) (s := { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }) (c := s.runs.length)
    (blind_of (keep (b := a.wave ts msg) rfl) (noPool (signing a.transcript.task a.party pool ts msg)))
  rw [keep (b := a.wave ts msg) rfl] at y
  rw [u, show (bumpS D I e s).runs.length = s.runs.length from List.length_map .., y]
theorem open_closed (c ts msg) (h : ¬ Opened s I (S \ D)) : ¬ Opened (openOf g s c ts msg).2 I (S \ D) := by
  unfold openOf
  rcases hc : s.runs[c]? with _ | a
  · exact h
  dsimp only
  rcases hp : a.result with _ | _ | pool
  · exact h
  · exact h
  dsimp only
  split_ifs
  swap
  · exact h
  exact ends_closed (a := a.wave ts msg) rfl h fun _ _ _ _ _ sid => absurd sid (pool_sid H T (List.mem_of_getElem? hc) hp rfl)
/-- The opening stores nothing, and its one tag is on the transcript with the new reply. -/
theorem next_opening {c r p} (h : Opening F D I S s c r p) : let s' := (@nextOf (Bad.of F) G g (bumpS D I e s) c r p).2
    s'.stored = s.stored ∧ Opened s' I (S \ D) ∧ ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ τ.2.1.reply 4 = r := by
  let _ := Bad.of F
  obtain ⟨a, hc, sid, old, n, P, tk⟩ := h
  have ht := (session_task sid).trans H.task
  obtain ⟨k, hk, y, rfl⟩ := take_cont tk
  have shape := (T.hands a (List.mem_of_getElem? hc) S key ρ ht).2.2 k hk
  rw [if_pos n] at shape
  obtain ⟨no, rfl⟩ := shape
  have run : (bumpS D I e s).runs[c]? = some (bumpRun D I e a) := by rw [bumpS, List.getElem?_map, hc]; rfl
  have tk' : (bumpRun D I e a).take (bumpS D I e s).tags (fun _ => False) r p = _ := tk
  simp only [nextOf, run, tk', Sum.elim_inr]
  have tags := Hand.ends_tags_fly (g := g) (c := c) (a := Hand.heard (bumpRun D I e a) r)
    (s := { bumpS D I e s with runs := (bumpS D I e s).runs.set c (Hand.heard (bumpRun D I e a) r) })
    (p := noPool (handCoin a.transcript.task a.party key ρ no r.sum)) rfl (by
      show a.party ∈ a.transcript.task.parties
      rw [ht]; exact (mem_sdiff.1 old).1)
  refine ⟨(ends_stored ..).trans rfl, ⟨_, tags ▸ List.mem_cons_self, old, sid_cons sid r, congrArg (· + 1) n⟩, fun τ hτ => ?_⟩
  rcases List.mem_cons.1 (tags ▸ hτ) with rfl | hτ
  · have := Transcript.reply_cons a.transcript r
    rw [n] at this
    exact .inr this
  · exact .inl hτ
end
theorem enter_bump (H : Setting D I S key ρ) (y : Entry G) (u : Vals) :
    enterOf g { y with out := y.out + if y.transcript.sid = some I then lump D I e y.party else 0 } (bumpS D I e s) u =
      ((enterOf g y s u).1, bumpS D I e (enterOf g y s u).2) := by
  have both : Entry.run { y with out := y.out + if y.transcript.sid = some I then lump D I e y.party else 0 } (bumpS D I e s) u =
      bumpRun D I e (y.run s u) ∧ Blind g D I e (y.run s u) y.flow := by
    by_cases sid : y.transcript.sid = some I
    swap
    · have keep : bumpRun D I e (y.run s u) = y.run s u := bumpRun_of fun h => absurd h sid
      refine ⟨?_, blind_of keep _⟩
      rw [keep, if_neg sid, add_zero]; rfl
    have ht := (session_task sid).trans H.task
    obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := y
    obtain rfl : t = .reshare S key ρ := ht
    dsimp only at sid
    constructor
    · simp only [Entry.run, bumpRun, if_pos sid]
      rw [add_right_comm]
      congr 3
      funext x
      have old : I.1.parties = S := by rw [H.task]; rfl
      unfold lump fill
      by_cases hj : j ∈ S
      · cases x <;> simp [old, hj, sid, State.share, bumpS]
      · simp [old, hj, sid]
    · obtain ⟨v, hv⟩ := bump_own (D := D) (I := I) (e := e) (Entry.run ⟨j, ⟨.reshare S key ρ, past⟩, no, of, told, out⟩ s u)
      refine ⟨nofun, fun f k hf => ?_⟩
      obtain rfl : handSent (.reshare S key ρ) j = f := (PartySteps.send.inj hf).1
      rw [hv]
      simp [handSent, handHeld]
  have add : (bumpS D I e s).add (bumpRun D I e (y.run s u)) = bumpS D I e (s.add (y.run s u)) := by
    simp only [bumpS, State.add, List.map_append, List.map_cons, List.map_nil]
  unfold enterOf
  rw [both.1, add, show (bumpS D I e s).runs.length = s.runs.length from List.length_map ..]
  exact ends_bump both.2
theorem enter_closed (H : Setting D I S key ρ) (y : Entry G) (u : Vals) (h : ¬ Opened s I (S \ D)) : ¬ Opened (enterOf g y s u).2 I (S \ D) := by
  refine ends_closed (a := y.run s u) rfl h fun f k hf he _ sid _ => ?_
  have ht := (session_task sid).trans H.task
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := y
  obtain rfl : t = .reshare S key ρ := ht
  obtain rfl : handSent (.reshare S key ρ) j = f := (PartySteps.send.inj hf).1
  exact notMem_empty _ he
end MoulinMajority.Adaptive.Apart
