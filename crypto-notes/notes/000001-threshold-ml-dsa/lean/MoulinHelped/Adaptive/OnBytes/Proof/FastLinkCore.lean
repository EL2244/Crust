-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.LinkCore`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkCoreSettle
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPlan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Core MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Moulin.Proof.Box (Ora X)
open Common.Hop (leaves_bind)
open MoulinHelped.Adaptive.OnBytes.Linking.Core (of_leaves leaves_map')
variable {G : Setup} {α β : Type}

abbrev Storeless (p : PostCommit G β) (past : List (Broadcast G)) (live : ℕ) : Prop :=
  Follows (fun _ _ _ => True) (Stores fun _ => False) (fun _ _ => True) (fun _ _ => True) p past live
theorem free_any {p : PostCommit G β} : ∀ {past live} past' live', Storeless p past live → Storeless p past' live' := by
  induction p with
  | done b => exact fun _ _ _ => trivial
  | fail => exact fun _ _ _ => trivial
  | send m k ih => exact fun _ _ h => ⟨trivial, fun r x => ih r x _ _ (h.2 r x)⟩
  | ask x k ih => exact fun _ _ h => ⟨h.1, fun y a => ih y _ _ (h.2 y a)⟩
theorem free_bind {p : PostCommit G α} {f : α → PostCommit G β} (h : Storeless p [] 0) (h' : ∀ a, Storeless (f a) [] 0) : Storeless (p >>= f) [] 0 := by
  show Storeless (p.bind f) [] 0
  induction p with
  | done b => exact h' b
  | fail => trivial
  | send m k ih => exact ⟨trivial, fun r x => free_any _ _ (ih r x (free_any _ _ (h.2 r x)))⟩
  | ask x k ih => exact ⟨h.1, fun y a => ih y (h.2 y a)⟩
theorem free_short (t : Task G) (i p ts m) : Storeless (fastSigning t i p ts m) [] 0 := by
  have sum (l n x step own holds) : Storeless (summed (G := G) l n x step own holds) [] 0 := ⟨trivial, fun _ _ => trivial⟩
  unfold fastSigning
  refine free_bind ⟨trivial, fun _ _ => trivial⟩ fun _ => free_bind (sum ..) fun _ => free_bind ⟨trivial, fun _ _ => trivial⟩ fun _ => ?_
  refine free_bind ?_ fun _ => free_bind (sum ..) fun _ => free_bind (sum ..) fun _ => free_bind (sum ..) fun _ => trivial
  unfold require; split_ifs <;> trivial

structure Briefed (c : ℕ) (a : OnlineRun G) (s : State G) (y : Response G) (s' : State G) : Prop where
  (tags : s'.tags = s.tags) (recs : s'.stored = s.stored) (length : s'.runs.length = s.runs.length)
  (other : ∀ e, e ≠ c → s'.runs[e]? = s.runs[e]? ∧ s'.fast.waits.lookup e = s.fast.waits.lookup e)
  (run : ∃ a' ∈ s'.runs[c]?, a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧ a'.result = a.result)
  (waits : ∀ b, y = .sent b → Waiting s' c)
theorem brief_spec [Bad] {c : ℕ} {a : OnlineRun G} (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a → Storeless p [] 0 →
    Leaves (fun r => Briefed c a s r.1 r.2) (State.fastSettle (bared (G := G)) c x p s) := by
  induction p with
  | done b => exact fun s h _ => ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨a, h, rfl, rfl, rfl, rfl⟩, nofun⟩
  | fail => exact fun s h _ => ⟨rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, ⟨a, h, rfl, rfl, rfl, rfl⟩, nofun⟩
  | send m f _ =>
    intro s h F
    have l := (List.getElem?_eq_some_iff.1 h).1
    have one (v : Vals) (u : List ((Party G × Transcript G) × Vals)) : Briefed c a s (.sent { sum := v }) { s with
        runs := s.runs.set c { a with log := (m, { sum := v }) :: a.log }, fast := { s.fast with marks := u, waits := (c, f) :: s.fast.waits } } :=
      ⟨rfl, rfl, List.length_set .., fun e n => ⟨List.getElem?_set_ne (Ne.symm n), by simp [List.lookup_cons, beq_false_of_ne n]⟩,
        ⟨_, List.getElem?_set_self l, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨f, by simp, fun r x => free_any _ _ (F.2 r x)⟩⟩
    simp only [State.fastSettle, h, Option.elim, bared, State.bare, map_pure]
    split_ifs
    exacts [one _ _, one 0 s.fast.marks]
  | ask z k ih =>
    intro s h F
    simp only [State.fastSettle, h, Option.elim]
    refine leaves_bind (p := s.serve a z) (serve_spec s a z) fun r u => leaves_mono (ih r.1 r.2 (u.1 ▸ h) (F.2 _ trivial)) fun r' v => ?_
    refine ⟨v.tags.trans u.2.1.1, v.recs.trans ?_, u.1 ▸ v.length, fun e n => u.1 ▸ u.2.1.2 ▸ v.other e n, v.run, v.waits⟩
    rcases u.2.2.2 with e | ⟨key, share, y, rfl, -⟩
    exacts [e, F.1.elim]
end MoulinHelped.Adaptive.OnBytes.Fast.Link
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking.Core MoulinHelped.Adaptive.OnBytes.Fast.Link
theorem stepsShort : StepsShort := by
  intro G g l e a r v z y z' ha hs ht k0 tr sh tidy kp ⟨f, hf, F⟩ e6 mv
  letI : Bad := Bad.of z.fallen
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  let a₁ : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  let s₁ : State G := { z.s with runs := z.s.runs.set e a₁, fast.waits := z.s.fast.waits.filter (·.1 ≠ e) }
  have S : (z'.falls = z.falls ∧ z'.w = z.w) ∧ Briefed e a₁ s₁ y z'.s := by
    refine of_leaves _ (P := fun x : Response G × Stand G => (x.2.falls = z.falls ∧ x.2.w = z.w) ∧ Briefed e a₁ s₁ x.1 x.2.s) ?_ _ mv
    simp only [StepCall.answer, fastStep, Sum.elim_inr, State.answer, show z.s.runs[e]? = some a from ha, show z.s.fast.waits.lookup e = some f from hf]
    exact leaves_map' (brief_spec _ _ _ (List.getElem?_set_self lt) (F r 0)) fun _ u => ⟨⟨rfl, rfl⟩, u⟩
  obtain ⟨⟨ef, ez⟩, S⟩ := S
  have len : z'.s.runs.length = z.s.runs.length := S.length.trans (List.length_set ..)
  have at' : (moved l z z').runBelow = .inr e := by unfold moved; simp [len, e6]
  have off (e' : ℕ) (n : l.runBelow ≠ .inr e') : e' ≠ e := fun c => n (c ▸ e6)
  refine ⟨ef, by rw [ez]; exact ⟨fun _ u => u, List.prefix_rfl, rfl, fun _ _ => rfl⟩,
    ⟨by rewrite [S.tags]; exact fun _ u => u, len.ge, fun e' _ n => (S.other e' (off e' n)).1.trans (List.getElem?_set_ne (off e' n).symm)⟩,
    fun e' n => (S.other e' (off e' n)).2.trans ?_, fun e' c => by simp [e6] at c, by rw [ez]; exact id,
    fun c => (c (at'.trans e6.symm)).elim, .inl S.recs, fun b e' _ c => by simp [at'] at c, fun e' c => ?_, fun b _ taken q hq _ => ?_⟩
  · have n := off e' n
    show List.lookup e' (List.filter _ _) = _
    induction z.s.fast.waits with
    | nil => rfl
    | cons x L ih =>
      obtain ⟨c, k⟩ := x
      by_cases u : c = e
      · subst u; simpa [List.lookup_cons, beq_false_of_ne n] using ih
      · rw [List.filter_cons_of_pos (by simpa using u), List.lookup_cons, List.lookup_cons, ih]
  · cases at'.symm.trans c
    obtain ⟨a', m, f1, f2, f3, f4⟩ := S.run
    have k' : a'.result = none := f4.trans kp
    refine ⟨a', m, f1.trans hs, ?_, f3 ▸ tidy, fun ⟨p, u⟩ => by simp [k'] at u, fun b u _ => by rw [if_pos sh]; exact ⟨S.waits b u, k'⟩⟩
    rw [Transcript.after_plain (d := ⟨l.task, _⟩) k0, f2, ← ht]
  · have : ({ moved l z z' with taken := taken } : Link G).fields.find? Field.Tags = none := by
      rw [Link.fields, if_neg (show ¬ (moved l z z').attempts = 0 from tr), if_pos (show (moved l z z').fast = true from sh)]
      generalize (_ - _ : ℕ) = n
      rcases n with _ | _ | _ | _ | n <;> rfl
    rw [this] at hq; cases hq
theorem startsShort : StartsShort := by
  intro G g e a ts msg v z y z' ha mv
  letI : Bad := Bad.of z.fallen
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  let b₀ : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
  let s₁ (p : ReadyBatch) : State G := { z.s with runs := z.s.runs.set e { a with result := some (some p) } ++ [b₀] }
  let P (y : Response G) (s : State G) := y = .quiet ∧ s = z.s ∨ ((∃ p, a.result = some (some p)) ∧ a.party ∈ a.transcript.task.signers) ∧
    ∃ p, Briefed z.s.runs.length b₀ (s₁ p) y s
  have S : (z'.falls = z.falls ∧ z'.w = z.w) ∧ P y z'.s := by
    refine of_leaves _ (P := fun x : Response G × Stand G => (x.2.falls = z.falls ∧ x.2.w = z.w) ∧ P x.1 x.2.s) ?_ _ mv
    simp only [StepCall.answer, fastStep, Sum.elim_inl]
    refine leaves_map' (P := fun x : (Response G × List (Party G × Task G × ℕ)) × State G => P x.1.1 x.2) ?_ fun _ u => ⟨⟨rfl, rfl⟩, u⟩
    simp only [State.openFour, show z.s.runs[e]? = some a from ha]
    rcases hp : a.result with _ | _ | pool
    · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    dsimp only
    split_ifs with c₂
    · exact leaves_map' (brief_spec (a := b₀) _ _ _ (by simp [b₀]) (free_short ..)) fun _ u => .inr ⟨⟨⟨pool, hp⟩, c₂.2.2.2⟩, _, u⟩
    · exact .inl ⟨rfl, rfl⟩
  obtain ⟨⟨ef, ez⟩, ⟨rfl, c⟩ | ⟨kp, p, c⟩⟩ := S
  · exact ⟨ef, ez, by rw [c], by rewrite [c]; exact fun _ u => u, fun _ _ _ => by rw [c], ⟨a, c ▸ ha, rfl, rfl, rfl, rfl, rfl, id⟩,
      fun _ _ => by rw [c], fun b u => nomatch u⟩
  have old (e' : ℕ) (u : e' < z.s.runs.length) : z'.s.runs[e']? = (z.s.runs.set e { a with result := some (some p) })[e']? :=
    (c.other e' u.ne).1.trans (List.getElem?_append_left (by simpa using u))
  obtain ⟨a', m, f1, f2, f3, f4⟩ := c.run
  exact ⟨ef, ez, c.recs, by rewrite [c.tags]; exact fun _ u => u, fun e' u n => (old e' u).trans (List.getElem?_set_ne n.symm),
    ⟨_, (old e lt).trans (List.getElem?_set_self lt), rfl, rfl, rfl, rfl, rfl, fun _ => kp.1⟩, fun e' u => (c.other e' u.ne).2,
    fun b u => ⟨kp, a', m, f1, f2, f3, f4, c.waits b u⟩⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
