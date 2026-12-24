import Graupel.Turns.Crew.Proof.Pass.Twins
/-! # Graupel by turns, the count at a pass: a forgery by turns gives a forgery at Graupel's true release -/
noncomputable section
namespace Graupel.Turns.Crew.Pass
open Classical Finset Function Common Common.Threshold Common.Hop Follow
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {g : (c : Cells) → c.Ans} {table : Table} {handle : Digest}
  {c w : Config (scheme F Z)} {u : Late} {γ : Ghost E} {d : Low F Z} {side : Side E} {l l' : Noted}

/-- A party that released in Graupel's game did so in an open session, in the run of one record. -/
theorem released (h : Rel F Z C g table handle c u γ d w side) (tw : Twinned c γ l l') {y z j r}
    (rel : Release.Released F.toPrimitives (Z.f + 1) Z.N l' d.log y z j r) : ∃ e ∈ γ.opened, e.party = j ∧
    r = ⟨lowHolding Z table.pk, e.crew, firstOf γ.seen e.μ e.msg, .inr (e.rid, e.attempts)⟩ ∧ u.Open C handle (e.session F) ∧ ∃ o v,
      .openers (F.hash e.low) o ∈ γ.hashed ∧ .values (F.hash (.openers (F.hash e.low) o)) v ∈ γ.hashed ∧
      z.1.view = F.hash (.values (F.hash (.openers (F.hash e.low) o)) v) ∧ (v z.1.attempt).isSome ∧
      Locked F Z l c.log e.rid (F.hash e.high, e.crew, y.2.1, v) (moved (F.hash (.values (F.hash (.openers (F.hash e.high) o)) v)) z)
        e.signers e.msg j := by
  obtain ⟨⟨-, run, x, x', ⟨o, n, m⟩, -, two, -⟩, run', ⟨o', n', m'⟩, noted⟩ := rel
  obtain ⟨_, k, -⟩ | ⟨e, me, rfl, rfl, k, -⟩ := (h.logs.events _ _ _ _ _ m).2
  · cases k
  obtain ⟨_, k', -⟩ | ⟨e', me', p, rfl, k', -⟩ := (h.logs.events _ _ _ _ _ m').2
  · cases k'
  obtain ⟨rid, att⟩ := Prod.mk.inj (Sum.inr.inj (Request.mk.inj (Command.sign.inj (k'.symm.trans k))).2.2.2)
  obtain rfl : e' = e := h.sound.once e' me' e me p rid fun dis => by
    obtain ⟨a, ha⟩ := (h.sound.records e me).2.2.2.1
    exact disjoint_left.1 dis (att ▸ ha) ha
  obtain ⟨⟨v', second⟩, e₂, me₂, p₂, q₂, op⟩ := (h.logs.events _ _ _ _ _ two).2.2.1 _ _ rfl rfl
  obtain ⟨e₃, me₃, p₃, q₃, o₃, v, x₃, h1, h2, h3, h4, third, h6⟩ := tw _ _ _ noted
  obtain rfl := h.logs.unique e₃ me₃ e' me p₃ q₃
  obtain ⟨cmd, a, b, ask, first, -⟩ := h.logs.records e₃ me
  exact ⟨e₃, me, rfl, Command.sign.inj k, h.logs.unique e₂ me₂ e₃ me p₂ q₂ ▸ op, o₃, v, h1, h2, h3, h4,
    e₃.run, cmd, _, a, b, v', x₃, ask, first, second, third, h6⟩
/-- A message that is released in Graupel's game, and is the only one seen with its μ, has passed by turns. -/
theorem signed (one : OneSet) (h : Rel F Z C g table handle c u γ d w side) (tw : Twinned c γ l l')
    (few : #{j : Party | j.val < Z.N ∧ j ∈ C} ≤ Z.f) {msg y z}
    (triv : (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Trivial d.log (Release.Released F.toPrimitives _ _ l' d.log y z) true
      (lowHolding Z table.pk) (movedTo γ.seen (muOf g table.pk msg) msg) 4) :
    ∃ rid y' z', (model F Z).Trivial c.log (fun j r => Approved F Z c.log rid j r ∧ Passed F Z l c.log rid y' z' r.signers r.msg) false
      (holding Z table.pk) msg 4 := by
  obtain ⟨r, ⟨-, hm⟩, enough, all, -⟩ := triv
  obtain ⟨j₀, n₀, fin₀⟩ := h.logs.some_honest few enough
  obtain ⟨e, me, rfl, rfl, op, o, v, ho, hv, view, some', done⟩ := released h tw fin₀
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
  let z' := moved (F.hash (.values (F.hash (.openers (F.hash e.high) o)) v)) z
  have member (j) (hj : j ∈ e.crew) (n : j ∉ C) : ∃ e' ∈ γ.opened, e'.party = j ∧ e'.rid = e.rid ∧ e'.signers = e.signers ∧
      e'.msg = msg ∧ Locked F Z l c.log e.rid (F.hash e.high, e.crew, y.2.1, v) z' e.signers msg j := by
    obtain ⟨e', me', rfl, k, -, o', v', ho', hv', view', -, done'⟩ := released h tw (all j hj ((h.logs.honest' ..).2 n))
    obtain ⟨inner, rfl⟩ := HashInput.values.inj (apart _ hv _ hv' (view.symm.trans view'))
    obtain ⟨low, rfl⟩ := HashInput.openers.inj (apart _ ho _ ho' inner)
    obtain ⟨a, b, c', d', s⟩ := (one E F Z C handle _ u γ h.sound apart e me e' me').2 low
    have ms : e'.msg = msg := same (d' ▸ (h.sound.records e' me').2.2.2.2.2.2.2.1)
    have hi : (e'.high : HashInput E) = e.high := by rw [Record.high, Record.high, a, c', d', s op hj]
    refine ⟨e', me', rfl, b.symm, (s op hj).symm, ms, ?_⟩
    rwa [hi, ← (Request.mk.inj k).2.1, ← b, ← s op hj, ms] at done'
  have passed : Passed F Z l c.log e.rid (F.hash e.high, e.crew, y.2.1, v) z' e.signers msg :=
    ⟨some', ⟨_, same seen ▸ done⟩, fun j hj n => let ⟨_, _, _, _, _, _, k⟩ := member j hj (mt (h.logs.corrupt.1 j).2 n); k⟩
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
    And.intro (approved j hj ((h.logs.honest ..).1 n)) passed
  exact ⟨e.rid, _, _, r, ⟨rfl, rfl⟩, enough_of takes.1 (fun j hj => mem_filter.2 ⟨mem_univ _, takes.2 j hj⟩) did, did, nofun⟩
variable (F Z C) in
/-- The verdict of Graupel's game on the wrapper's forgery. -/
def winLast (f : Forgery types) (t : Farther F Z) : Here Bool := ((toGraupel F Z C).last f t.1).serve (lowKept F Z C) t.2 >>=
  fun y => Release.Up.judge F.toPrimitives (Z.f + 1) Z.N oraCell y.1 y.2
theorem ends (one : OneSet) (f s t) (both : Both C g table handle s t) :
    fixed g (judged F Z (passing F Z) f s) true ≤ fixed g (winLast F Z C f t) true := by
  have more {p q : Prop} (i : p → q) : PMF.pure (@decide p (propDecidable _)) true ≤ PMF.pure (@decide q (propDecidable _)) true := by
    by_cases a : p <;> simp [a]
    simp [i a]
  have h := both.tied
  let f' : Forgery Graupel.types := ⟨lowHolding Z f.origin.key, movedTo t.1.2.seen (muOf g t.1.1.log.pub.pk f.msg) f.msg, f.sig⟩
  refine more (p := Verifies (fun y => oraOf g (.H y)) f.origin.key (muOf g f.origin.key f.msg) f.sig ∧
      (model F Z).Protects s.1.1.log (strictAt 4) f.origin ∧ Unsigned F Z s.2 s.1.1.log f)
    (q := (Verifies (fun y => oraOf g (.H y)) f'.origin.key (muOf g f'.origin.key f'.msg) f'.sig ∧
      (Graupel.model F.toPrimitives (Z.f + 1) Z.N).Protects t.2.1.1.log (strictAt 4) f'.origin) ∧ ∀ y z,
      (Graupel.model F.toPrimitives (Z.f + 1) Z.N).New t.2.1.1.log (Release.Released F.toPrimitives _ _ t.2.2 t.2.1.1.log y z) true 4 f')
    fun ⟨valid, prot, new⟩ => ?_
  obtain ⟨origin, few⟩ := h.logs.origin prot
  have key : f.origin.key = table.pk := by rw [origin]; rfl
  dsimp only [f']
  rw [h.log, h.logs.pub.1, h.same.2.2.2, key]
  rw [key] at valid
  refine ⟨⟨?_, Common.Threshold.Witness.protects_of _ _ (.inl (congrArg (fun p : Table => lowHolding Z p.pk) h.logs.pub.2.symm)) ?_
    (h.logs.not_agreed few _)⟩, fun y z k line triv => ?_⟩
  · rcases moved_mem s.1.2.2.seen (muOf g table.pk f.msg) f.msg with k | k
    · exact k.symm ▸ valid
    · exact h.seen _ k ▸ valid
  · refine lt_of_le_of_lt (le_of_eq_of_le (congrArg card (ext fun j => ?_)) few) (Nat.lt_succ_self _)
    simp [committee, h.logs.honest']
  · obtain rfl := Common.Threshold.Witness.line_eq _ _ (h.logs.not_agreed few _) line
    obtain ⟨rid, y', z', k⟩ := signed one h both.twins few triv
    exact new rid y' z' _ .first (origin ▸ k)
end Graupel.Turns.Crew.Pass
