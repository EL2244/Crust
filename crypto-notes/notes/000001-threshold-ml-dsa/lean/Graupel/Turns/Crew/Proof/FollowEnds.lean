import Common.Threshold.Proof.Excuse
import Graupel.Turns.Crew.Proof.FollowPlan
/-! # Graupel by turns: a forgery by turns gives a forgery in Graupel's game -/
noncomputable section
namespace Graupel.Turns.Crew.Follow
open Classical Finset Function Common Common.Threshold Common.Hop
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest}
  {c w : Config (scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E}

/-! ## Messages with one μ -/
theorem first_mem {seen : List (Bytes × Bytes)} {μ m : Bytes} (h : (μ, m) ∈ seen) :
    ∃ m', (μ, m') ∈ seen ∧ ∀ x, firstOf seen μ x = m' := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : Bytes × Bytes => decide (y.1 = μ))).2
    ⟨_, h, decide_eq_true rfl⟩)
  obtain rfl : y.1 = μ := of_decide_eq_true (List.find?_some (p := fun y : Bytes × Bytes => decide (y.1 = μ)) e)
  exact ⟨y.2, List.mem_of_find?_eq_some e, fun x => by rw [firstOf, e]; rfl⟩
/-- The message to which the wrapper moves a forgery on msg with the value μ. -/
def movedTo (seen : List (Bytes × Bytes)) (μ msg : Bytes) : Bytes := if msg = firstOf seen μ msg then
  ((seen.find? fun e => e.1 = μ ∧ e.2 ≠ firstOf seen μ msg).map (·.2)).getD msg else msg
theorem moved_mem (seen : List (Bytes × Bytes)) (μ msg : Bytes) : movedTo seen μ msg = msg ∨ (μ, movedTo seen μ msg) ∈ seen := by
  unfold movedTo; split_ifs
  swap; exact .inl rfl
  cases e : seen.find? fun e => e.1 = μ ∧ e.2 ≠ firstOf seen μ msg with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨rfl, -⟩ := of_decide_eq_true (List.find?_some (p := fun e : Bytes × Bytes => decide (e.1 = μ ∧ e.2 ≠ firstOf seen μ msg)) e)
    exact .inr (List.mem_of_find?_eq_some e)
/-- If the forgery stays on the first message, no other message with its μ was seen. -/
theorem alone {seen : List (Bytes × Bytes)} {μ msg : Bytes} (h : movedTo seen μ msg = firstOf seen μ msg) {m} (hm : (μ, m) ∈ seen) :
    m = msg := by
  unfold movedTo at h; split_ifs at h with first
  swap; exact (first h).elim
  cases e : seen.find? fun e => e.1 = μ ∧ e.2 ≠ firstOf seen μ msg with
  | none =>
    have := List.find?_eq_none.1 e _ hm
    by_contra ne
    exact this (decide_eq_true ⟨rfl, fun k => ne (k.trans first.symm)⟩)
  | some y =>
    rw [e] at h
    exact ((of_decide_eq_true (List.find?_some (p := fun e : Bytes × Bytes => decide (e.1 = μ ∧ e.2 ≠ firstOf seen μ msg)) e)).2 h).elim

/-! ## The two logs -/
abbrev lowHolding (Z : Sizes) (pk : PK) : Threshold.Holding Graupel.types := ⟨pk, committee (Z.f + 1) Z.N⟩
section
variable (h : Logs F Z C table handle c u γ d)
include h
theorem Logs.honest (k) (j : Party) : (model F Z).Honest c.log k j ↔ j ∉ C :=
  ⟨fun a b => a.2 ⟨j, rfl, (h.corrupt.1 j).2 b, fun e => e.1⟩, fun a => ⟨⟨j, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => a (e ▸ (h.corrupt.1 _).1 b)⟩⟩
theorem Logs.honest' (k) (j : Party) : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Honest d.log k j ↔ j ∉ C :=
  ⟨fun a b => a.2 ⟨j, rfl, (h.corrupt.2 j).2 b, fun e => e.1⟩, fun a => ⟨⟨j, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => a (e ▸ (h.corrupt.2 _).1 b)⟩⟩
/-- A protected key is the dealer's, and at most f parties of its committee are corrupt. -/
theorem Logs.origin {k} (p : (model F Z).Protects c.log (strictAt 4) k) :
    k = holding Z table.pk ∧ #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f := by
  have e : k = holding Z table.pk := by
    rcases p.1 with e | ⟨_, -, _, -, _, _, -, _, _, _, m, n⟩
    · exact h.pub.1 ▸ e
    · rw [h.quiet _ _ _ _ _ m] at n; cases n
  subst e
  refine ⟨rfl, le_of_eq_of_le (congrArg card (ext fun j => ?_)) (p.2 _ .first)⟩
  simp [holding, h.honest]
/-- Enough parties in Graupel's game hold an honest one. -/
theorem Logs.some_honest (few : #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f) {pk} {P : Party → Prop}
    (e : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Enough d.log (lowHolding Z pk) P) : ∃ j ∉ C, P j := by
  by_contra no
  refine absurd (le_trans e ((card_le_card fun j m => ?_).trans few)) (Nat.not_succ_le_self _)
  obtain ⟨a, b⟩ := mem_filter.1 m
  refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by_contra fun n => b.elim (fun p => no ⟨j, n, p⟩) fun p => p ((h.honest' ..).2 n)⟩
theorem Logs.not_agreed (few : #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f) (pk new) :
    ¬ (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Agreed d.log (strictAt 4) (lowHolding Z pk) new := by
  rintro ⟨aux, e⟩
  obtain ⟨j, -, i, -, run, o, n, m⟩ := h.some_honest few ((if_pos rfl).mp e)
  rcases (h.events _ _ _ _ _ m).2 with ⟨_, k, -⟩ | ⟨_, -, -, -, k, -⟩ <;> cases k
/-- A party that finished in Graupel's game did so in an open session, and finished by turns. -/
theorem Logs.finished {y j r} (fin : Graupel.Finished F.toPrimitives (Z.f + 1) Z.N d.log y j r) : ∃ e ∈ γ.opened, e.party = j ∧
    r = ⟨lowHolding Z table.pk, e.crew, firstOf γ.seen e.μ e.msg, .inr (e.rid, e.attempts)⟩ ∧ y.1 = F.hash e.low ∧
    u.Open C handle (e.session F) ∧ Finished F Z c.log e.rid (F.hash e.high, e.crew, y.2) e.signers e.msg j := by
  obtain ⟨-, run, x, x', ⟨o, n, m⟩, ⟨z, o', n', m', note⟩, two, three⟩ := fin
  obtain ⟨_, k, -⟩ | ⟨e, me, rfl, rfl, k, -⟩ := (h.events _ _ _ _ _ m).2
  · cases k
  obtain ⟨rfl, st⟩ := h.events _ _ _ _ _ m'
  have view : y.1 = F.hash e.low := by
    obtain ⟨v, a, b, rfl⟩ : ∃ v a b, o' = .openers v a b := by cases o' <;> first | exact ⟨_, _, _, rfl⟩ | cases note
    obtain rfl : y.1 = v := Note.release.inj (List.mem_singleton.1 note)
    rcases z with z | z
    · obtain ⟨_, -, no⟩ | ⟨e', me', p, q, -, _, _, k'⟩ := st
      · exact (no _ _ _ rfl).elim
      · exact h.unique e' me' e me p q ▸ (Graupel.Output.openers.inj k').1
    · exact (st.1 _ _ _ rfl).elim
  obtain ⟨⟨v', second⟩, e', me', p, q, op⟩ := (h.events _ _ _ _ _ two).2.2.1 _ _ rfl rfl
  obtain ⟨v'', third⟩ := (h.events _ _ _ _ _ three).2.2.2 _ _ rfl rfl
  obtain ⟨cmd, a, b, ask, first, -⟩ := h.records e me
  exact ⟨e, me, rfl, Command.sign.inj k, view, h.unique e' me' e me p q ▸ op, e.run, cmd, _, a, b, v', v'', ask, first, second, third⟩
end
theorem pair_eq {i j k : Party} (a : min i j = min k i) (b : max i j = max k i) : k = j := by
  simp only [Fin.ext_iff, min_def, max_def, Fin.le_def] at *
  split_ifs at a b <;> omega

section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {l : Log S} {k : Threshold.Holding τ} {P P' : τ.Card → Prop}
theorem enough_of {D : Finset τ.Card} (a : k.com.T ≤ #D) (b : D ⊆ k.com.parties) (p : ∀ j ∈ D, M.Honest l k j → P j) : M.Enough l k P :=
  a.trans (card_le_card fun j m => mem_filter.2 ⟨b m, (Classical.em _).imp_left (p j m)⟩)
theorem enough_mono (a : M.Enough l k P) (p : ∀ j, P j → P' j) : M.Enough l k P' :=
  a.trans (card_le_card fun j m => mem_filter.2 ⟨(mem_filter.1 m).1, (mem_filter.1 m).2.imp_left (p j)⟩)
end
/-- A message that is signed in Graupel's game, and is the only one seen with its μ, is signed by turns. -/
theorem signed (one : OneSet) (h : Rel F Z C g table handle c u γ d w side) (few : #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f)
    {msg y} (triv : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Trivial d.log (Graupel.Finished F.toPrimitives _ _ d.log y) true
      (lowHolding Z table.pk) (movedTo γ.seen (muOf g table.pk msg) msg) 4) :
    ∃ rid y', (model F Z).Trivial c.log (fun j r => Approved F Z c.log rid j r ∧ Answered F Z c.log rid y' r.signers r.msg) false
      (holding Z table.pk) msg 4 := by
  obtain ⟨r, ⟨-, hm⟩, enough, all, -⟩ := triv
  obtain ⟨j₀, n₀, fin₀⟩ := h.logs.some_honest few enough
  obtain ⟨e, me, rfl, rfl, view, op, done⟩ := h.logs.finished fin₀
  have apart : Apart F.toPrimitives γ.hashed := fun a ha b hb => h.hashed.2 a (h.hashed.1 ha) b (h.hashed.1 hb)
  obtain ⟨-, -, takes, -, -, -, -, seen, -⟩ := h.sound.records e me
  obtain ⟨m', mm', first⟩ := first_mem seen
  have hm : m' = movedTo γ.seen (muOf g table.pk msg) msg := (first _).symm.trans hm
  have mu : e.μ = muOf g table.pk msg := by
    refine (h.seen _ mm').trans ?_
    rcases moved_mem γ.seen (muOf g table.pk msg) msg with k | k
    · exact congrArg _ (hm.trans k)
    · exact (congrArg _ hm).trans (h.seen _ k).symm
  have same {m} (k : (e.μ, m) ∈ γ.seen) : m = msg := alone (hm.symm.trans (mu ▸ first msg).symm) (mu ▸ k)
  have member (j) (hj : j ∈ e.crew) (n : j ∉ C) : ∃ e' ∈ γ.opened, e'.party = j ∧ e'.rid = e.rid ∧ e'.signers = e.signers ∧
      e'.msg = msg ∧ Finished F Z c.log e.rid (F.hash e.high, e.crew, y.2) e.signers msg j := by
    obtain ⟨e', me', rfl, k, view', -, done'⟩ := h.logs.finished (all j hj ((h.logs.honest' ..).2 n))
    obtain ⟨a, b, c', d', s⟩ := (one E F Z C handle _ u γ h.sound apart e me e' me').2 (view.symm.trans view')
    have ms : e'.msg = msg := same (d' ▸ (h.sound.records e' me').2.2.2.2.2.2.2.1)
    have hi : (e'.high : HashInput E) = e.high := by rw [Record.high, Record.high, a, c', d', s op hj]
    refine ⟨e', me', rfl, b.symm, (s op hj).symm, ms, ?_⟩
    rwa [hi, ← (Request.mk.inj k).2.1, ← b, ← s op hj, ms] at done'
  have answered : Answered F Z c.log e.rid (F.hash e.high, e.crew, y.2) e.signers msg :=
    ⟨fin₀.1, ⟨_, same seen ▸ done⟩, fun j hj n => let ⟨_, _, _, _, _, _, k⟩ := member j hj (mt (h.logs.corrupt.1 j).2 n); k⟩
  let r : Request types := ⟨holding Z table.pk, e.signers, msg, .opening e.rid e.attempts⟩
  have approved (j) (hj : j ∈ e.signers) (n : j ∉ C) : Approved F Z c.log e.rid j r := by
    by_cases hc : j ∈ e.crew
    · obtain ⟨e', me', rfl, a, b, ms, -⟩ := member j hc n
      obtain ⟨cmd, m, k, -, ev, sign⟩ := h.logs.records e' me'
      rw [sign (b ▸ hj), a, b, ms] at ev
      exact ⟨_, _, .openers .., nofun, .inl ⟨_, rfl⟩, ev⟩
    · obtain ⟨j', run, D, m, v, ev, lo, hi, -, sm⟩ := h.logs.approvals _ (op _ ⟨j, n, .inr ⟨mem_sdiff.2 ⟨hj, hc⟩, rfl⟩⟩)
      obtain rfl : j' = j := pair_eq lo hi
      obtain rfl : m = msg := same sm
      exact ⟨_, _, .approvals _, nofun, .inr ⟨_, rfl⟩, ev⟩
  have did (j) (hj : j ∈ e.signers) (n : (model F Z).Honest c.log (holding Z table.pk) j) :=
    And.intro (approved j hj ((h.logs.honest ..).1 n)) answered
  exact ⟨e.rid, _, r, ⟨rfl, rfl⟩, enough_of takes.1 (fun j hj => mem_filter.2 ⟨mem_univ _, takes.2 j hj⟩) did, did, nofun⟩

/-! ## The verdicts -/
/-- The signature verifies on each message with the value μ. -/
def Verifies (H : Bytes → Out) (k : PK) (μ : Bytes) (s : Sig) : Prop :=
  (size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H (μ ++ w1Encode fun i => useHint (s.h i)
    ((k.A.app s.z - scale (sampleInBall (H s.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight s.h ≤ 55
theorem left_verdict (moment f) (l : Log (scheme F Z)) : fixed g (verdict F Z (forging F Z moment) f l) =
    .pure (@decide (Verifies (fun y => oraOf g (.H y)) f.origin.key (muOf g f.origin.key f.msg) f.sig ∧
      (model F Z).Protects l (strictAt 4) f.origin ∧ Unsigned F Z moment l f) (propDecidable _)) := rfl
theorem right_verdict (f : Forgery Graupel.types) : fixed g (Graupel.verdict F.toPrimitives (Z.f + 1) Z.N .answered oraCell f d) =
    .pure (@decide ((Verifies (fun y => oraOf g (.H y)) f.origin.key (muOf g f.origin.key f.msg) f.sig ∧
      (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Protects d.log (strictAt 4) f.origin) ∧
      Graupel.Unsigned F.toPrimitives (Z.f + 1) Z.N .answered d.log f) (propDecidable _)) := rfl
theorem right_last (f : Forgery types) (t : Right F Z) (k : _ → Here Bool) :
    fixed g (((toGraupel F Z C).last f t.1).serve (lowHost F Z C) t.2 >>= k) =
      fixed g (k (⟨lowHolding Z f.origin.key, movedTo t.1.2.seen (muOf g t.1.1.log.pub.pk f.msg) f.msg, f.sig⟩, t.2)) := rfl
theorem ends : Ends := fun one E F Z C g table handle moment f s t _ h => by
  have more {p q : Prop} (i : p → q) : PMF.pure (@decide p (propDecidable _)) true ≤ PMF.pure (@decide q (propDecidable _)) true := by
    by_cases a : p <;> simp [a]
    simp [i a]
  rw [left_verdict, right_last, right_verdict]
  refine more fun ⟨valid, prot, new⟩ => ?_
  obtain ⟨origin, few⟩ := h.logs.origin prot
  have key : f.origin.key = table.pk := by rw [origin]; rfl
  dsimp only
  rw [h.log, h.logs.pub.1, h.same.2.2.2, key]
  rw [key] at valid
  refine ⟨⟨?_, Common.Threshold.Witness.protects_of _ _ (.inl (congrArg (fun p : Table => lowHolding Z p.pk) h.logs.pub.2.symm)) ?_ (h.logs.not_agreed few _)⟩, fun y k line triv => ?_⟩
  · rcases moved_mem s.2.2.seen (muOf g table.pk f.msg) f.msg with k | k
    · exact k.symm ▸ valid
    · exact h.seen _ k ▸ valid
  · refine lt_of_le_of_lt (le_of_eq_of_le (congrArg card (ext fun j => ?_)) few) (Nat.lt_succ_self _)
    simp [committee, h.logs.honest']
  · obtain rfl := Common.Threshold.Witness.line_eq _ _ (h.logs.not_agreed few _) line
    obtain ⟨rid, y', r, a, b, all, x⟩ := signed one h few triv
    cases moment
    · exact new rid _ .first (origin ▸ ⟨r, a, enough_mono b fun _ => And.left, fun j m n => (all j m n).1, x⟩)
    · exact new rid y' _ .first (origin ▸ ⟨r, a, b, all, x⟩)
end Graupel.Turns.Crew.Follow
