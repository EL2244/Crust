import Gyre.Async.Statement.Acts.Outputs

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {s : Sid P A}

theorem actGive_some {j : ℕ} (h : c.actGive F x s j = some r) : ∃ y pub q, c.live x s = some y ∧
    c.gate F x s .give 1 = some pub ∧ s.party' j = some q ∧
    r = { facts := .used s .give 1 pub :: (if q = x.party ∧ (x.givenBy q s).isNone = true then
            [.given q s (c.giveVals F s pub j (c.stepPt F x s pub))] else []),
          posts := (q, .give s j (c.giveVals F s pub j (c.stepPt F x s pub))) ::
            if F Flag.giveAnyParty then toParties s s.positions (.give s j (c.giveVals F s pub j (c.stepPt F x s pub)))
            else [] } := by
  simp only [Ctx.actGive, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨y, hy, pub, hpub, q, hq, -, rfl⟩ := h
  exact ⟨y, pub, q, hy, hpub, hq, rfl⟩

theorem takeGive_mem {q : P} {j : ℕ} {v : Share A} {y : Fact P A} (h : y ∈ c.takeGive F x q s j v) :
    y = .given q s v ∧ (F Flag.giveAnyPosition || decide (s.party' j = some x.party ∧ q ∈ s.committee.ps)) = true ∧
      (F Flag.giveUnapproved || x.approvesTask s) = true := by
  unfold Ctx.takeGive at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc
    exact ⟨List.mem_singleton.1 h, hc.1.1.2, hc.1.2⟩
  · simp at h

theorem actDecode_some {js : List ℕ} (h : c.actDecode F x s js = some r) :
    (F Flag.giveRepeats || decide js.Nodup) = true ∧
    (F Flag.giveNonMembers || js.all fun j => decide (j ∈ s.members)) = true ∧
    (decide (js.length = Ctx.quorum F s) || (F Flag.decodeTargetF && decide (js.length = 2 * s.f' + 1))) = true ∧
    (F Flag.decodeAnyDegree || c.onDeg (Ctx.giveDeg F s js) (2 * s.chunks') js (Ctx.givenVec F x s)) = true ∧
    r = { facts := [.decoded s
      (pairsAt (c.atZero (Ctx.giveDeg F s js) (2 * s.chunks') js (Ctx.givenVec F x s)) 0 s.chunks')] } := by
  simp only [Ctx.actDecode, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, rfl⟩ := h
  exact ⟨h1, h2, h3, h4, rfl⟩

theorem signObj_some {b : Signed P A} (h : Ctx.signObj x s b = some r) :
    r = { facts := [.obj x.party b], sigs := [b], posts := toParties s s.members (.obj x.party b) } := by
  unfold Ctx.signObj at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem actAck_some (h : c.actAck F x s = some r) : ∃ j v, positionIn s.hd.target x.party = some j ∧
    x.decodedAt s = some v ∧ (F Flag.ackNotBinary || binaryOpenings v) = true ∧
    Ctx.signObj x s (.ack s x.life (if F Flag.ackUnencrypted then v else c.encryptShare x.party s j x.life v)) = some r := by
  simp only [Ctx.actAck, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
  obtain ⟨j, hj, v, hv, hb, h⟩ := h
  exact ⟨j, v, hj, hv, hb, h⟩

theorem reshareOpened_some {y : List A × List A × List A} (h : Ctx.reshareOpened x s = some y) :
    x.openedAt s .coms = some y.1 ∧ (s.fromBlank = true → x.openedAt s .rho = some y.2.1 ∧
      x.openedAt s .pub = some y.2.2) ∧ (s.fromBlank = false → y.2.1 = [] ∧ y.2.2 = []) := by
  simp only [Ctx.reshareOpened, Option.bind_eq_some_iff] at h
  obtain ⟨cs, hcs, h⟩ := h
  split_ifs at h with hb
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨rho, hrho, pb, hpb, rfl⟩ := h
    exact ⟨hcs, fun _ => ⟨hrho, hpb⟩, fun e => by rw [hb] at e; cases e⟩
  · cases h
    exact ⟨hcs, fun e => absurd e hb, fun _ => ⟨rfl, rfl⟩⟩

theorem actShow_some (h : c.actEndorse F x s = some r) : ∃ y acks z, c.live x s = some y ∧
    Ctx.gateFix F x .noFixGate s = some acks ∧ (F Flag.endorseEarly = false → Ctx.reshareOpened x s = some z) ∧
    Ctx.signObj x s (.out (c.mkOut F s acks z.1 z.2.1 z.2.2)) = some r := by
  simp only [Ctx.actEndorse, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, acks, ha, z, hz, h⟩ := h
  exact ⟨y, acks, z, hy, ha, fun e => by simpa [e] using hz, h⟩

theorem actHoldOut_some {o : Out P A} {ro : Committee P} {js : List ℕ} (h : Ctx.actHoldOut F au x o ro js = some r) :
    (F Flag.holdOutUnapproved || x.has (.ok (.committee ro))) = true ∧
    ((Ctx.signedBy (if F Flag.holdOutUnsigned then fun _ _ => true else au) ro
          (if F Flag.holdOutRepeats then js.dedup else js) 0 (.out o) ||
        (F Flag.holdOutPooled && Ctx.pooledEndorsements au x o ro js) ||
        (F Flag.holdOutOtherHash && Ctx.signedBy au ro js 0 (.out (Ctx.lowerKey o)))) = true ∧
      (if F Flag.holdOutShort then ro.f else if F Flag.holdOutSessionF then o.sid.f + 1 else ro.f + 1) ≤ js.length) ∧
    r = { facts := [.holds o] } := by
  simp only [Ctx.actHoldOut, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.2.symm⟩

def OutFact : Fact P A → Prop
  | .used _ st run _ => st = .give ∧ run = 1
  | .given .. | .decoded .. | .obj .. | .holds _ => True
  | _ => False

theorem actOut_adds {a : OutAct P A} (h : c.actOut F au x a = some r) :
    (∀ y ∈ r.facts, OutFact y) ∧ (∀ p ∈ r.posts, ∀ fr, p.2 ≠ .frame fr) ∧ ∀ b ∈ r.sigs, ∀ st, b ≠ .stmt st := by
  have hto : ∀ (s : Sid P A) (js : List ℕ) (m : Msg P A) p, p ∈ toParties s js m → p.2 = m := fun s js m p hp => by
    simp only [toParties, List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨l, -, q, -, rfl⟩ := hp
    rfl
  cases a with
  | give s j =>
    obtain ⟨y, pub, q, -, -, -, rfl⟩ := actGive_some h
    refine ⟨fun y hy => ?_, fun p hp fr => ?_, by simp⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨rfl, rfl⟩
      · split_ifs at hy
        · rw [List.mem_singleton.1 hy]
          trivial
        · simp at hy
    · rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · split_ifs at hp
        · rw [hto _ _ _ _ hp]
          simp
        · simp at hp
  | decode s js =>
    obtain ⟨-, -, -, -, rfl⟩ := actDecode_some h
    exact ⟨by simp [OutFact], by simp, by simp⟩
  | ack s =>
    obtain ⟨j, v, -, -, -, h⟩ := actAck_some h
    rw [signObj_some h]
    exact ⟨by simp [OutFact], fun p hp fr => by rw [hto _ _ _ _ hp]; simp, by simp⟩
  | endorse s =>
    obtain ⟨y, acks, z, -, -, -, h⟩ := actShow_some h
    rw [signObj_some h]
    exact ⟨by simp [OutFact], fun p hp fr => by rw [hto _ _ _ _ hp]; simp, by simp⟩
  | holdOut o ro js =>
    obtain ⟨-, -, rfl⟩ := actHoldOut_some h
    exact ⟨by simp [OutFact], by simp, by simp⟩

end Output

end Gyre.Async
