import Graupel.Turns.Crew.Proof.Pass.Ends
import Graupel.Turns.Keys.Strong.Proof.Zero.FollowBodies
/-! # After key generation, the strong forms of form 0 by turns: a list that wins by turns wins in Graupel's game -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Zero.Wrap
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew hiding Primitives placed late tabled Aim goal chance wrapped
open Graupel.Turns.Crew.Follow hiding act_other
open Graupel.Turns.Crew.Pass (Twinned Farther Noted Locked Passed)
open Graupel.Release.Marks (Mark)
open Graupel.Release.Marks.Up (pickedVal Off spot fixed_point front)
open Graupel.OneMore.Up (Fine)

/-! ## Graupel's goals at a table -/
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (t : (z : Graupel.Oracle) → z.Ans)
def LowWins (l : List Mark) (w : Log (Graupel.scheme F T N)) : Form → Graupel.Many → Prop
  | .points, a => Off F T N t l a w
  | .more, a => Release.Marks.Up.Listed F T N t a w ∧ Release.Marks.released F T N l w a.1 a.2.1 < a.2.2.length
theorem fixed_low {Q : Type} {R : Q → Type} {g : (x : Q) → R x} {ora : (z : Graupel.Oracle) → Prog Q R z.Ans}
    (u : ∀ z, fixed g (ora z) = .pure (t z)) (form l a c) :
    fixed g ((Plain.goal F T N form l a c).via ora) = .pure (LowWins F T N t l c.log form a) := by
  rw [Crew.Masks.fixed_via g u]
  cases form
  · exact fixed_point ..
  · exact ((front t (ev := (fixed t : Prog _ _ Prop → _)) (fun _ _ => rfl) a).1 _).trans
      (congrArg PMF.pure (by simp only [LowWins, Release.Marks.Up.Listed, and_assoc]))
/-- A record with one hash for all entries. -/
def marksOf (l : Noted) : List Mark := l.map (·, some 0)
theorem marksOf_fst (l) : (marksOf l).map (·.1) = l := by simp [marksOf, comp_def]
/-- This record releases all attempts that the record with the picked hashes releases. -/
theorem LowWins.marked {l w form a} (h : LowWins F T N t (marksOf (l.map (·.1))) w form a) : LowWins F T N t l w form a := by
  cases form
  · simpa only [LowWins, Off, pickedVal, Release.Marks.ReleasedOn, marksOf_fst] using h
  refine ⟨h.1, lt_of_le_of_lt (Set.ncard_le_ncard ?_ (Set.toFinite _)) h.2⟩
  rintro _ ⟨x, ⟨y, z, r, I, a, b, c, d, e, f, j, run, began, m⟩, rfl⟩
  refine ⟨(x.1, 0), ⟨y, z, r, I, a, b, c, d, ?_, ?_, j, run, began, List.mem_map_of_mem (List.mem_map_of_mem (f := (·.1)) m)⟩, rfl⟩
  all_goals rwa [marksOf_fst]
end

/-! ## Released attempts excuse -/
variable {E : Evaluator} {F : Crew.Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table}
  {handle : Digest} {c w : Config (Crew.scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E} {l l' : Noted}
  (one : OneSet) (h : Rel F Z C g table handle c u γ d w side) (tw : Twinned c γ l l') (few : #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f)
include one h tw few
theorem excuses {msg y z r} (hm : r.msg = movedTo γ.seen (muOf g table.pk msg) msg)
    (enough : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Enough d.log (lowHolding Z table.pk)
      (Release.Released F.toPrimitives _ _ l' d.log y z · r))
    (all : ∀ j ∈ r.signers, (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Honest d.log (lowHolding Z table.pk) j →
      Release.Released F.toPrimitives _ _ l' d.log y z j r) : ∃ e ∈ γ.opened, r.signers = e.crew ∧ r.aux = .inr (e.rid, e.attempts) ∧
    (∃ v z', z'.1.attempt = z.1.attempt ∧
      Excuses F Z l c.log (holding Z table.pk) msg e.rid (F.hash e.high, e.crew, y.2.1, v) z' e.signers) ∧
    ∀ j ∈ e.crew, j ∉ C → ∃ e' ∈ γ.opened, e'.party = j ∧ e'.rid = e.rid ∧ e'.attempts = e.attempts ∧ e'.signers = e.signers ∧
      e'.msg = msg ∧ (e'.high : HashInput E) = e.high := by
  obtain ⟨j₀, n₀, fin₀⟩ := h.logs.some_honest few enough
  obtain ⟨e, me, rfl, rfl, op, o, v, ho, hv, view, some', done⟩ := Pass.released h tw fin₀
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
  let z' := Pass.moved (F.hash (.values (F.hash (.openers (F.hash e.high) o)) v)) z
  have member (j) (hj : j ∈ e.crew) (n : j ∉ C) : ∃ e' ∈ γ.opened, (e'.party = j ∧ e'.rid = e.rid ∧ e'.attempts = e.attempts ∧
      e'.signers = e.signers ∧ e'.msg = msg ∧ (e'.high : HashInput E) = e.high) ∧
      Locked F Z l c.log e.rid (F.hash e.high, e.crew, y.2.1, v) z' e.signers msg j := by
    obtain ⟨e', me', rfl, k, -, o', v', ho', hv', view', -, done'⟩ := Pass.released h tw (all j hj ((h.logs.honest' ..).2 n))
    obtain ⟨inner, rfl⟩ := HashInput.values.inj (apart _ hv _ hv' (view.symm.trans view'))
    obtain ⟨low, rfl⟩ := HashInput.openers.inj (apart _ ho _ ho' inner)
    obtain ⟨a, b, c', d', s⟩ := (one E F Z C handle _ u γ h.sound apart e me e' me').2 low
    have ms : e'.msg = msg := same (d' ▸ (h.sound.records e' me').2.2.2.2.2.2.2.1)
    have hi : (e'.high : HashInput E) = e.high := by rw [Record.high, Record.high, a, c', d', s op hj]
    refine ⟨e', me', ⟨rfl, b.symm, c'.symm, (s op hj).symm, ms, hi⟩, ?_⟩
    rwa [hi, ← (Request.mk.inj k).2.1, ← b, ← s op hj, ms] at done'
  have passed : Passed F Z l c.log e.rid (F.hash e.high, e.crew, y.2.1, v) z' e.signers msg :=
    ⟨some', ⟨_, same seen ▸ done⟩, fun j hj n => let ⟨_, _, _, k⟩ := member j hj (mt (h.logs.corrupt.1 j).2 n); k⟩
  let r : Request Crew.types := ⟨holding Z table.pk, e.signers, msg, .opening e.rid e.attempts⟩
  have approved (j) (hj : j ∈ e.signers) (n : j ∉ C) : Approved F Z c.log e.rid j r := by
    by_cases hc : j ∈ e.crew
    · obtain ⟨e', me', ⟨rfl, a, -, b, ms, -⟩, -⟩ := member j hc n
      obtain ⟨cmd, m, k, -, ev, sign⟩ := h.logs.records e' me'
      rw [sign (b ▸ hj), a, b, ms] at ev
      exact ⟨_, _, .openers .., nofun, .inl ⟨_, rfl⟩, ev⟩
    · obtain ⟨j', run, D, m, v, ev, lo, hi, -, sm⟩ := h.logs.approvals _ (op _ ⟨j, n, .inr ⟨mem_sdiff.2 ⟨hj, hc⟩, rfl⟩⟩)
      obtain rfl : j' = j := pair_eq lo hi
      obtain rfl : m = msg := same sm
      exact ⟨_, _, .approvals _, nofun, .inr ⟨_, rfl⟩, ev⟩
  have did (j) (hj : j ∈ e.signers) (n : (Crew.model F Z).Honest c.log (holding Z table.pk) j) :=
    And.intro (rfl : r.signers = e.signers) (And.intro (approved j hj ((h.logs.honest ..).1 n)) passed)
  exact ⟨e, me, rfl, rfl, ⟨v, z', rfl, r, ⟨rfl, rfl⟩, enough_of takes.1 (fun j hj => mem_filter.2 ⟨mem_univ _, takes.2 j hj⟩) did, did,
    nofun⟩, fun j hj n => (member j hj n).imp fun _ k => ⟨k.1, k.2.1⟩⟩
theorem released_le (msg) : Release.Marks.released F.toPrimitives (Z.f + 1) Z.N (marksOf l') d.log (lowHolding Z table.pk)
    (movedTo γ.seen (muOf g table.pk msg) msg) ≤ excused F Z l c.log (holding Z table.pk) msg := by
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨x, ⟨y, z, r, I, -, hm, aux, att, enough, all, -⟩, rfl⟩
  rw [marksOf_fst] at enough all
  obtain ⟨e, -, -, aux', ⟨v, z', a, ex⟩, -⟩ := excuses one h tw few hm enough all
  exact ⟨_, z', _, a.trans att, (Prod.mk.inj (Sum.inr.inj (aux'.symm.trans aux))).1 ▸ ex⟩
omit one tw few in
theorem mu_moved (msg) : muOf g table.pk (movedTo γ.seen (muOf g table.pk msg) msg) = muOf g table.pk msg :=
  (moved_mem γ.seen (muOf g table.pk msg) msg).elim (congrArg _) fun k => (h.seen _ k).symm
theorem picks (once : Once c.log) (same : c.log.events.filterMap (highTrace F Z) = d.log.events.filterMap (lowTrace F Z)) {msg p}
    (m₀ : p ∈ pickedVal F.toPrimitives (Z.f + 1) Z.N (oraOf g) d.log (movedTo γ.seen (muOf g table.pk msg) msg) (marksOf l')
      (lowHolding Z table.pk)) : Picks F Z (oraOf g) l c.log (holding Z table.pk) msg p := by
  obtain ⟨_, m₁, mem⟩ := List.mem_flatten.1 m₀
  obtain ⟨ev, m, rfl⟩ := List.mem_map.1 m₁
  unfold Release.Marks.Up.eventPoints at mem
  split at mem
  swap; · cases mem
  next j run o x n =>
  rcases req : requestOf F.toPrimitives (Z.f + 1) Z.N d.log j run with _ | ⟨r, rid⟩ <;> rw [req] at mem
  · cases mem
  rcases bod : Graupel.bodiesOf F.toPrimitives (Z.f + 1) Z.N d.log j rid with _ | b <;> simp only [bod, Option.elim] at mem
  · cases mem
  obtain ⟨a, -, val⟩ := List.mem_filterMap.1 mem
  obtain ⟨⟨share, hm, ⟨view, v', z, rfl, enough, all⟩, least⟩, val'⟩ := Option.ite_none_right_eq_some.1 val
  rw [marksOf_fst, share] at enough all
  obtain ⟨e, me, crew, aux, ⟨v, z', att, ex⟩, member⟩ := excuses one h tw few hm enough all
  obtain ⟨e₁, me₁, rfl, rfl, crew₁, rfl, aux₁⟩ : ∃ e₁ ∈ γ.opened, e₁.party = j ∧ e₁.run = run ∧ r.signers = e₁.crew ∧ e₁.rid = rid ∧
      r.aux = .inr (e₁.rid, e₁.attempts) := by
    obtain ⟨_, m', k⟩ := List.exists_of_findSome?_eq_some req
    split at k
    swap; · cases k
    obtain ⟨⟨rfl, rfl⟩, k'⟩ := Option.ite_none_right_eq_some.1 k
    obtain ⟨_, k, -⟩ | ⟨e₁, me₁, p, q, k, -⟩ := (h.logs.events _ _ _ _ _ m').2 <;> cases k
    cases k'
    exact ⟨e₁, me₁, p, q, rfl, rfl, rfl⟩
  obtain ⟨rid, atts⟩ := Prod.mk.inj (Sum.inr.inj (aux₁.symm.trans aux))
  obtain ⟨e', me', p, rid', atts', signers, ms, high⟩ := member _ (crew ▸ least.1.1) ((h.logs.honest' ..).1 least.1.2)
  obtain rfl : e' = e₁ := h.sound.once e' me' e₁ me₁ p (rid'.trans rid.symm) fun dis => by
    obtain ⟨a, ha⟩ := (h.sound.records e₁ me₁).2.2.2.1
    exact disjoint_left.1 dis (atts'.symm ▸ atts ▸ ha) ha
  obtain ⟨cmd, _, _, ask, first, -⟩ := h.logs.records e' me'
  obtain ⟨⟨_, second⟩, -⟩ := (h.logs.events _ _ _ _ _ m).2.2.1 _ _ rfl rfl
  refine ⟨_, _, o, _, _, second, _, _, _, _, b, _, ms ▸ openedAt_eq once first ask, by rw [high_look, same, ← low_look, bod], ?_,
    ⟨v, z', att, by rwa [rid, high, signers, ← crew₁, crew]⟩, ?_⟩
  · simpa only [crew₁, h.logs.honest', h.logs.corrupt.1] using least
  · rw [h.logs.pub.2, crew₁] at val'
    rw [h.logs.pub.1]
    exact (congrArg (Release.Marks.Up.pointVal _ _ · _ _ _ _ _) (mu_moved h msg)).symm.trans val'
omit h tw few
/-- The wrapper's list wins in Graupel's game. -/
theorem wins {s} {t : Farther F Z} (more : More C g table handle s t) {form a} (win : Wins F Z (oraOf g) s.2 s.1.1.log form a) :
    LowWins F.toPrimitives (Z.f + 1) Z.N (oraOf g) (marksOf t.2.2) t.2.1.1.log form
      (lowHolding Z a.1.key, movedTo t.1.2.seen (muOf g t.1.1.log.pub.pk a.2.1) a.2.1, a.2.2) := by
  have h := more.both.tied
  obtain ⟨k, msg, L⟩ := a
  obtain ⟨rfl, few⟩ : k = holding Z table.pk ∧ _ := h.logs.origin (by cases form; exacts [win.1, win.2.2.1])
  rw [h.log, h.logs.pub.1, h.same.2.2.2]
  have mu : Proof.Hops.Core.muOf (fun y => oraOf g (.H y)) table.pk (movedTo s.1.2.2.seen (muOf g table.pk msg) msg) =
    Proof.Hops.Core.muOf (fun y => oraOf g (.H y)) table.pk msg := mu_moved h msg
  have prot : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Protects t.2.1.1.log true (lowHolding Z table.pk) := by
    refine Common.Threshold.Witness.protects_of _ _ (.inl (congrArg (fun p : Table => lowHolding Z p.pk) h.logs.pub.2.symm)) ?_
      (h.logs.not_agreed few _)
    refine lt_of_le_of_lt (le_of_eq_of_le (congrArg card (ext fun j => ?_)) few) (Nat.lt_succ_self _)
    simp [committee, h.logs.honest']
  generalize e : movedTo s.1.2.2.seen (muOf g table.pk msg) msg = msg' at mu ⊢
  have point : spot (oraOf g) table.pk msg' = spot (oraOf g) table.pk msg := funext fun _ => congrArg (· ++ _) mu
  have fine : Fine (fun y => oraOf g (.H y)) table.pk msg' = Fine (fun y => oraOf g (.H y)) table.pk msg := by
    funext _; unfold Fine Proof.Sign.Valid; dsimp only; erw [mu]
  cases form
  · refine ⟨prot, ?_⟩
    dsimp only [holding]
    rw [point, fine, ← e]
    exact win.2.imp_left (.imp fun _ v => ⟨v.1, v.2.1, mt (picks one h more.both.twins few more.once more.same) v.2.2⟩)
  · refine ⟨⟨?_, win.2.1, prot⟩, (e ▸ released_le one h more.both.twins few msg).trans_lt win.2.2.2⟩
    dsimp only [holding]
    rw [fine]
    exact List.forall_mem_map.2 win.1
end Graupel.Turns.Keys.Strong.Zero.Wrap
