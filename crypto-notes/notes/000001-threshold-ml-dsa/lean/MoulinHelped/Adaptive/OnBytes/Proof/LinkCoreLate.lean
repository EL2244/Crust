-- Counterpart under static corruption: `MoulinHelped.Proof.LinkCoreLate`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreSettle
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Core
open Moulin.Proof.Box (Ora X)
variable {G : Setup}
attribute [local instance] noBad

theorem numbers_cons {w : World G} {t : Task G} {r : Broadcast G} {past : List (Broadcast G)} (h : past ≠ []) (key : KeyInfo) :
    Numbers w ⟨t, r :: past⟩ key ↔ Numbers w ⟨t, past⟩ key := by
  have e : (⟨t, r :: past⟩ : Transcript G).sid = (⟨t, past⟩ : Transcript G).sid := by
    unfold Transcript.sid; rw [List.getLast?_cons_of_ne_nil h]
  unfold Numbers; rw [e]
theorem passAt_pos (t : Task G) : 3 ≤ passAt t := by cases t <;> simp only [passAt] <;> first | omega | (split_ifs <;> omega)
theorem take_cases [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} (tags apart r p) {m b f} (hw : a.wait = some f)
    (hl : a.log.head? = some (m, b)) : (∃ x, a.take tags apart r p = some (.inl x) ∧ ∀ c, x ≠ .sent c) ∨
      ∃ l, a.take tags apart r p = some (.inr (f r l)) := by
  have one (c : Prop) [Decidable c] (o : WithTop (Party G)) (q : PartySteps G O Q R β) (y) (e : y = if c then Sum.inl Response.quiet else
      Option.elim o (.inr q) (.inl <| .complaint ·)) : (∃ x, some y = some (.inl x) ∧ ∀ c, x ≠ .sent c) ∨ some y = some (.inr q) := by
    subst e; split_ifs
    · exact .inl ⟨_, rfl, fun _ h => nomatch h⟩
    · cases o
      exacts [.inr rfl, .inl ⟨_, rfl, fun _ h => nomatch h⟩]
  unfold Run.take; rw [hw, hl]
  exact (one _ _ _ _ rfl).imp id fun h => ⟨_, h⟩
theorem heard_cases [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} (r p) {m b f} (hw : a.wait = some f)
    (hl : a.log.head? = some (m, b)) : (∃ x, a.heard r p = some (.inl x) ∧ ∀ c, x ≠ .sent c) ∨ ∃ l, a.heard r p = some (.inr (f r l)) :=
  take_cases _ _ r p hw hl
theorem moved_live {l : Link G} {z z' : Stand G} {e a m b} (h : (moved l z z').runBelow = .inr e) (ha : z'.s.runs[e]? = some a)
    (hl : a.log.head? = some (m, b)) : (moved l z z').live = liveAt m l.live := by
  unfold moved at h ⊢; dsimp only at h ⊢
  rw [h]; simp only [Sum.getRight?, Option.bind, List.getElem?_map, ha, Option.map, hl, Option.elim, liveAt]
  cases m.step <;> rfl
theorem tidy_congr {o o' : OutputShares} (h : Tidy o) (e : o' .seedCoin = o .seedCoin) : Tidy o' := by unfold Tidy; rw [e]; exact h
theorem deposit_tags {t : Task G} (k0 : t.slots = 0) (h : t.attempts ≠ 0) : (t.rounds.getD 19 []).find? Field.Tags = none := by
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _
  exacts [(h rfl).elim, rfl, (nomatch k0), (h rfl).elim]
theorem later_of {l : Link G} {z z' : Stand G} {e y} {a : OnlineRun G} {s : State G} {d : Transcript G} (h : (moved l z z').runBelow = .inr e)
    (S : Settled (okLate (moved l z z')) (Numbers z'.w d) (fun now b => b.isSome → l.attempts = 0 ∧ (moved l z z').task.receivers = ∅ ∧ now.length = 19 ∧
      (moved l z z').task.attempts ≠ 0) e a d.past l.live s y z'.s)
    (hs : a.party = l.party) (hd : a.transcript = d) (tidy : Tidy a.own.2) (hk : ¬ ∃ p, a.result = some (some p))
    (hn : (if l.attempts = 0 then d.past.length else d.past.length - 1) = (moved l z z').n) (k0 : (moved l z z').task.slots = 0) :
    (∃ a ∈ z'.s.runs[e]?, a.party = l.party ∧ a.transcript = d ∧ Tidy a.own.2 ∧
      ((∃ p, a.result = some (some p)) → l.attempts = 0 ∧ l.task.receivers = ∅ ∧ ∀ c, y = .sent c → (moved l z z').n = 19 ∧ (moved l z z').task.attempts ≠ 0) ∧
      ∀ b, y = .sent b → (¬ ∃ p, a.result = some (some p)) → WaitsLate z'.w { moved l z z' with last := b } a) ∧
    ∀ b, y = .sent b → ∀ taken, ∀ f ∈ ({ moved l z z' with taken := taken } : Link G).fields.find? Field.Tags,
      l.party ∈ f.senders (moved l z z').task → (l.party, d, b.entry) ∈ z'.s.tags := by
  obtain ⟨a', m', e1, e2, e3, u⟩ := S.run
  rcases u with ⟨u₀, u⟩ | ⟨m, f, rfl, w, lg, ⟨kp, e4⟩, F, tg⟩
  · refine ⟨⟨a', m', e1.trans hs, e2.trans hd, tidy_congr tidy e3, fun ⟨p, hp⟩ => ?_, fun b e n => (n (u₀ b e).1).elim⟩,
      fun b e taken q hq _ => ?_⟩
    · rcases u p hp with v | ⟨b, v, v'⟩
      · exact (hk ⟨p, v⟩).elim
      obtain ⟨v1, v2, v3, v4⟩ := v v'
      exact ⟨v1, moved_new (z := z) (z' := z') ▸ v2, fun _ _ => ⟨by rw [← hn, if_pos v1, v3], v4⟩⟩
    · obtain ⟨-, b', v, v'⟩ := u₀ b e
      obtain ⟨v1, -, v3, v4⟩ := v v'
      have n : (moved l z z').n = 19 := by rw [← hn, if_pos v1, v3]
      have := deposit_tags k0 v4
      rw [← n, show (moved l z z').task.rounds.getD (moved l z z').n [] = ({ moved l z z' with taken := taken } : Link G).fields from
        (if_pos v1).symm, Option.mem_def.1 hq] at this
      cases this
  · have lv := moved_live h m' lg
    refine ⟨⟨a', m', e1.trans hs, e2.trans hd, tidy_congr tidy e3, fun ⟨p, hp⟩ => (hk ⟨p, kp ▸ hp⟩).elim, fun b e _ => ?_⟩,
      fun b e taken q hq sq => ?_⟩
    · cases e
      exact ⟨m, f, l.live, w, lg, e4 ▸ rfl, lv.symm, by rw [e2, hd]; exact F⟩
    · cases e
      have sh := F.1 taken
      rw [show (moved l z z').attempts = l.attempts from rfl, hn, ← lv] at sh
      have e : fieldsAt (moved l z z').task (moved l z z').n l.attempts (moved l z z').start (moved l z z').live taken (moved l z z').fast = ({ moved l z z' with taken := taken } : Link G).fields := rfl
      rw [e] at sh; unfold Shaped at sh; rw [Option.mem_def.1 hq] at sh
      rw [← hs, ← hd]; exact tg (by rw [sh.1, echoOf_plain k0, hs]; simpa using sq)
end MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Core MoulinHelped.Adaptive.OnBytes.Linking.Keep.Core
theorem stepsLate (_ : Shapes) : StepsLate := by
  intro G g l l' e a r p z y z' ha hs ht hn ⟨hp, k0⟩ _ tidy hk ⟨m, f, live, hw, hl, _, hv, F⟩ e1 e2 e3 e4 e5 e6 ⟨e7, e8, e9⟩ mv
  letI : Bad := Bad.of z.fallen
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have ne : a.transcript.past ≠ [] := fun c => by have := passAt_pos l.task; rw [c] at hn; split_ifs at hn <;> (simp at hn; try omega)
  let d : Transcript G := ⟨l.task, r :: a.transcript.past⟩
  let a₁ : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  let s₁ : State G := { z.s with runs := z.s.runs.set e a₁ }
  have h₁ : s₁.runs[e]? = some a₁ := List.getElem?_set_self lt
  have S : (z'.w = z.w ∧ z'.falls = z.falls) ∧ ((∀ c, y ≠ .sent c) ∧ z'.s = s₁ ∨
      Settled (okLate l') (Numbers z.w d) (fun now b => b.isSome → l'.attempts = 0 ∧ l'.task.receivers = ∅ ∧ now.length = 19 ∧ l'.task.attempts ≠ 0) e a₁ d.past l'.live s₁ y z'.s) := by
    refine of_leaves _ (P := fun x : Response G × Stand G => (x.2.w = z.w ∧ x.2.falls = z.falls) ∧ ((∀ c, x.1 ≠ .sent c) ∧ x.2.s = s₁ ∨
      Settled (okLate l') (Numbers z.w d) (fun now b => b.isSome → l'.attempts = 0 ∧ l'.task.receivers = ∅ ∧ now.length = 19 ∧ l'.task.attempts ≠ 0) e a₁ d.past l'.live s₁ x.1 x.2.s)) ?_ _ mv
    refine leaves_map' (p := replyLate e r p z.s) (P := fun x : Response G × State G => (∀ c, x.1 ≠ .sent c) ∧ x.2 = s₁ ∨
      Settled (okLate l') (Numbers z.w d) (fun now b => b.isSome → l'.attempts = 0 ∧ l'.task.receivers = ∅ ∧ now.length = 19 ∧ l'.task.attempts ≠ 0) e a₁ d.past l'.live s₁ x.1 x.2) ?_
      fun _ v => ⟨⟨rfl, rfl⟩, v⟩
    rcases heard_cases r p hw hl with ⟨x, hu, n⟩ | ⟨u, hu⟩
    · simp only [replyLate, show z.s.runs[e]? = some a from ha, hu]
      exact .inl ⟨n, rfl⟩
    · simp only [replyLate, show z.s.runs[e]? = some a from ha, hu]
      refine leaves_mono (settle_spec _ _ _ h₁ ?_) fun _ v => .inr v
      have := F.2 r u
      rw [hv, ← e7] at this
      refine follows_mono (base := []) (fun now lv m _ o => ?_) (fun x o => ?_) (fun _ b o => ?_) _ _ (Nat.zero_le _) this
      · unfold okLate at *; rw [e1, e2, e4, e5, e8, ← e9]; exact o
      · cases x <;> first | trivial | exact (numbers_cons ne _).2 (ht ▸ o)
      · rw [e1, e4]; exact o
  obtain ⟨⟨ez, ef⟩, S⟩ := S
  have len : z'.s.runs.length = z.s.runs.length := by
    rcases S with ⟨-, c⟩ | c
    exacts [by rw [c]; exact List.length_set .., c.length.trans (List.length_set ..)]
  have at' : (moved l' z z').runBelow = .inr e := by unfold moved; simp [len, e6]
  have off (e' : ℕ) (n : l'.runBelow ≠ .inr e') : e' ≠ e := fun c => n (c ▸ e6)
  have big : ¬ d.past.length < passAt d.task := by
    show ¬ (a.transcript.past.length + 1 < passAt l.task); rw [hn]; split_ifs <;> omega
  have hn' : (if l'.attempts = 0 then d.past.length else d.past.length - 1) = l'.n := by
    show (if _ then a.transcript.past.length + 1 else a.transcript.past.length + 1 - 1) = _; rw [hn, e4, e3]; split_ifs <;> rfl
  have da : a₁.transcript = d := by show (⟨a.transcript.task, _⟩ : Transcript G) = _; rw [ht]
  have af : d.afterCommit = d := Transcript.after_plain k0
  obtain ⟨mt, mn⟩ := moved_plain (l := l') (z := z) (z' := z') (e1 ▸ k0)
  have later {s} (c : Settled (okLate l') (Numbers z.w d) (fun now b => b.isSome → l'.attempts = 0 ∧ l'.task.receivers = ∅ ∧ now.length = 19 ∧ l'.task.attempts ≠ 0) e a₁ d.past l'.live s y z'.s) :=
    later_of (a := a₁) (s := s) at' (by rw [ez, mt]; unfold okLate at c ⊢; rw [mt]; exact c) (hs.trans e2.symm) da tidy hk (hn'.trans mn.symm)
      (by rw [mt, e1]; exact k0)
  refine ⟨ef, by rw [ez]; exact ⟨fun _ u => u, List.prefix_rfl, rfl, fun _ _ => rfl⟩, ?_, fun e' _ => ?_, fun e' c => by simp [e6] at c, by rw [ez]; exact id,
    fun c => (c (at'.trans e6.symm)).elim, ?_, fun b e' _ c => by simp [at'] at c, fun e' c => ?_, fun b c taken q hq sq => ?_⟩
  · rcases S with ⟨-, c⟩ | c
    · exact ⟨by rw [c], len.ge, fun e' _ n => by rw [c]; exact List.getElem?_set_ne (off e' n).symm⟩
    · exact ⟨c.tags, len.ge, fun e' _ n => (c.other e' (off e' n)).trans (List.getElem?_set_ne (off e' n).symm)⟩
  · rcases S with ⟨-, c⟩ | c
    exacts [by rw [c], by rw [c.side]]
  · rcases S with ⟨-, c⟩ | c
    · exact .inl (by rw [c])
    · exact c.recs.imp id fun ⟨x, u, v⟩ => ⟨by simp [at'], fun x' u' => by cases u.symm.trans u'; exact ez ▸ v⟩
  · cases at'.symm.trans c
    rcases S with ⟨n, c⟩ | c
    · exact ⟨a₁, c ▸ h₁, hs.trans e2.symm, af.symm ▸ da, tidy, fun u => (hk u).elim, fun b u => (n b u).elim⟩
    · obtain ⟨a', m', f1, f2, f3, f4, f5⟩ := (later c).1
      refine ⟨a', m', f1, af.symm ▸ f2, f3, fun u => ⟨(f4 u).1, (f4 u).2.1, ?_⟩, fun b v n => by rw [if_neg (by simp [e8])]; exact f5 b v n⟩
      split
      · have := (f4 u).2.2 _ rfl; rw [mt, mn] at this; exact fun _ => ⟨this.1, this.2, e1 ▸ k0⟩
      · simp
  · rw [if_neg big, af]
    rcases S with ⟨n, -⟩ | u
    · exact (n b c).elim
    · exact (later u).2 b c taken q hq sq
theorem startsWave (shapes : Shapes) : StartsWave := by
  intro G g l' e a ts msg z y z' okG ⟨ok, k0⟩ hi ha hs ht tidy hk e1 e2 e3 ⟨e4, e5⟩ mv
  letI : Bad := Bad.of z.fallen
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  let d : Transcript G := ⟨l'.task, { request := (ts, msg) } :: a.transcript.past⟩
  let b₀ : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩
  let s₁ (p : ReadyBatch) : State G := { z.s with runs := z.s.runs.set e { a with result := some (some p) } ++ [b₀] }
  let ok' (now : List (Broadcast G)) (lv : ℕ) (m : Outgoing G OutputShares) := okLate l' now lv m ∧ (now.length = d.past.length → lv = 0)
  have h₁ (p) : (s₁ p).runs[z.s.runs.length]? = some b₀ := by simp [s₁]
  have S : (z'.falls = z.falls ∧ z'.w = z.w) ∧ (y = .quiet ∧ z'.s = z.s ∨ ts ≠ [] ∧ (∃ p, a.result = some (some p)) ∧ ∃ p,
      Settled ok' (fun _ => False) (fun _ b => b = none) z.s.runs.length b₀ d.past 0 (s₁ p) y z'.s) := by
    refine of_leaves _ (P := fun x : Response G × Stand G => (x.2.falls = z.falls ∧ x.2.w = z.w) ∧ (x.1 = .quiet ∧ x.2.s = z.s ∨ ts ≠ [] ∧ (∃ p, a.result = some (some p)) ∧
      ∃ p, Settled ok' (fun _ => False) (fun _ b => b = none) z.s.runs.length b₀ d.past 0 (s₁ p) x.1 x.2.s)) ?_ _ mv
    refine leaves_map' (p := State.open realHooks e ts msg z.s) (P := fun x : (Response G × List (Party G × Task G × ℕ)) × State G =>
      x.1.1 = .quiet ∧ x.2 = z.s ∨ ts ≠ [] ∧ (∃ p, a.result = some (some p)) ∧
        ∃ p, Settled ok' (fun _ => False) (fun _ b => b = none) z.s.runs.length b₀ d.past 0 (s₁ p) x.1.1 x.2) ?_ fun _ u => ⟨⟨rfl, rfl⟩, u⟩
    simp only [State.open, show z.s.runs[e]? = some a from ha]
    rcases hp : a.result with _ | _ | pool
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    dsimp only
    split_ifs with c₂ <;> try exact .inl ⟨rfl, rfl⟩
    all_goals
      refine leaves_map' (settle_spec _ _ _ (h₁ _) ?_) fun _ v => .inr ⟨c₂.1, ⟨pool, rfl⟩, _, v⟩
      obtain ⟨n₁, n₂, -⟩ := hk ⟨pool, hp⟩
      have F := ((shapes G l'.task l'.party okG ok hi).2 d.past k0).2 pool ts msg n₁ c₂.2.1
      rw [ht, hs]
      refine follows_map (fin := fun _ _ => True) (fin' := fun _ b => b = none) _ (fun _ _ _ => rfl) _ _ ?_
      have z : ts.length ≠ 0 := fun c => c₂.1 (List.length_eq_zero_iff.1 c)
      have F' : Follows (okLate l') (Stores fun _ => False) Picks (fun _ _ => True) (signing l'.task l'.party pool ts msg) d.past 0 := by
        refine follows_mono (base := d.past) (fun now lv m u o => ?_) (fun _ o => o) (fun _ _ o => o) _ _ le_rfl F
        have u' : now.length - d.past.length = now.length - 1 - l'.n := by show now.length - (a.transcript.past.length + 1) = _; omega
        intro taken; simp only [fieldsAt, e2, e1, e5, if_neg z, ← u']; exact o taken
      exact ⟨trivial, fun mu u => ⟨⟨(F'.2 mu u).1, fun _ => rfl⟩, fun r x => follows_mono (base := r :: d.past)
        (fun now lv m u o => ⟨o, fun c => by simp at u; omega⟩) (fun _ o => o) (fun _ _ o => o) _ _ le_rfl ((F'.2 mu u).2 r x)⟩⟩
  obtain ⟨⟨ef, ez⟩, ⟨rfl, c⟩ | ⟨ne, kp, p, c⟩⟩ := S
  · exact ⟨ef, ⟨ez, by rw [c], by rw [c]⟩, by rewrite [c]; exact fun _ u => u, fun _ _ _ => by rw [c], ⟨a, c ▸ ha, rfl, rfl, rfl, rfl, rfl, id⟩,
      fun b u => nomatch u⟩
  have old (e' : ℕ) (u : e' < z.s.runs.length) : z'.s.runs[e']? = (z.s.runs.set e { a with result := some (some p) })[e']? :=
    (c.other e' u.ne).trans (List.getElem?_append_left (by simpa using u))
  refine ⟨ef, ⟨ez, c.recs.elim id fun ⟨_, _, u⟩ => u.elim, c.side⟩, c.tags, fun e' u n => (old e' u).trans (List.getElem?_set_ne n.symm),
    ⟨_, (old e lt).trans (List.getElem?_set_self lt), rfl, rfl, rfl, rfl, rfl, fun _ => kp⟩, fun b u => ⟨ne, kp, ?_⟩⟩
  obtain ⟨a', m', f1, f2, -, ⟨v, -⟩ | ⟨m, f, v, w, lg, ⟨kp', f3⟩, F, tg⟩⟩ := c.run
  · obtain ⟨-, _, rfl, v⟩ := v b u; cases v
  cases u.symm.trans v
  obtain ⟨n₁, n₂, -⟩ := hk kp
  have db : b₀.transcript = d := by show (⟨a.transcript.task, _⟩ : Transcript G) = _; rw [ht]
  have z0 : ts.length ≠ 0 := fun c => ne (List.length_eq_zero_iff.1 c)
  have sh := F.1.1 0
  have i0 : d.past.length - 1 - l'.n = 0 := by show a.transcript.past.length + 1 - 1 - _ = 0; omega
  simp only [fieldsAt, e2, e1, e5, if_neg z0, i0] at sh
  have ec : m.echo = l'.task.partyList.toFinset := sh.1.trans (echoOf_plain k0 _ _)
  have lv : liveAt m 0 = 0 := F.1.2 rfl
  refine ⟨?_, a', m', f1.trans hs, f2.trans db, f3 ▸ tidy, kp', m, f, 0, w, lg, f3 ▸ rfl, lv.trans e4.symm, ?_⟩
  · show (l'.party, d, _) ∈ _
    rw [← hs, ← db]; refine tg ?_
    rw [ec]; show a.party ∈ _; rw [hs]; simpa [Task.partyList, n₁] using hi
  · rw [f2, db]
    exact follows_mono (base := []) (fun _ _ _ _ o => o.1) (fun x o => by cases x <;> first | trivial | exact o.elim)
      (fun _ b o u => by simp [o] at u) _ _ (Nat.zero_le _) F
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
