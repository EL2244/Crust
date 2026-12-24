import MoulinUnaided.Proof.Core.Moves
/-! # The first online round -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open scoped ENNReal
variable {O : Table} {Q : Caps} {J : Joint} {sid : ℕ} {a : Slot}

theorem Joint.size_of {old k pub st} (hb : J.p.batch sid = some (old, k, pub, st)) : J.size sid = k := by
  rw [Joint.size, hb]; rfl
/-- A started batch has a kept key and an attempt of the signer in each slot. -/
theorem Joint.Facts.held (F : J.Facts O Q) {old k pub st} (hb : J.p.batch sid = some (old, k, pub, st)) (a : Slot) :
    J.box.attempt (block sid k a.1) a.2 = some (J.held sid a) := by
  obtain ⟨τ, e⟩ := Option.isSome_iff_exists.1 ((F.batch _ _ _ _ _ hb).2.1 a)
  rw [Joint.held, Joint.size_of hb, e]; rfl
theorem Joint.Facts.kept_key (F : J.Facts O Q) {old} (h : J.p.Kept old) :
    J.box.key = some (⟨(J.p.key.getD default).1, J.A O, (J.p.key.getD default).2⟩, image (J.A O) J.s) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨key, e⟩ := Option.isSome_iff_exists.1 (F.kept _ _ _ hg (.inr rfl))
  rw [Joint.A, e]; exact F.key key e
/-- The state after a call that moves the attempt in all three parts. -/
def Joint.move (J : Joint) (sid : ℕ) (a : Slot) (st : TryStage) (l : List Bytes) (x : TryNote) (z : IdealSigner.Stage)
    (lg : List (Bytes × Bytes)) : Joint :=
  ⟨{ J.p.setTry sid a st with signed := l }, J.n.setTry sid a x, J.s,
    { J.box.setAttempt (block sid (J.size sid) a.1) a.2 { J.held sid a with stage := z } with log := lg }⟩
theorem Joint.moves_move {st l x z lg} (h : J.box.attempt (block sid (J.size sid) a.1) a.2 = some (J.held sid a))
    (hx : x.dw = (J.n.tries sid a).dw) : J.Moves (J.move sid a st l x z lg) sid a := by
  refine ⟨rfl, J.p.moves_set st l, rfl, rfl, fun _ _ c => update_two _ _ c, by rw [← hx]; exact congrArg _ (Notes.setTry_self ..),
    rfl, rfl, rfl, ?_, z, fun no j => (attempt_set ..).trans ?_⟩
  · simp only [Joint.move, IdealSigner.State.setAttempt, List.map_map]
    exact List.map_congr_left fun b _ => by simp only [comp_apply]; split_ifs with e; exacts [e.symm, rfl]
  · by_cases c : no = block sid (J.size sid) a.1 ∧ j = a.2
    · rw [c.1, c.2, h]; simp
    · simp only [c, if_false]
theorem Joint.held_move {st l x z lg} (h : J.box.attempt (block sid (J.size sid) a.1) a.2 = some (J.held sid a)) :
    (J.move sid a st l x z lg).held sid a = { J.held sid a with stage := z } := by
  show (IdealSigner.State.attempt (J.box.setAttempt _ _ _) (block sid (J.size sid) a.1) a.2).getD _ = _
  rw [attempt_set, h]; simp
/-- The state after a call that leaves the signer as it is. -/
theorem Joint.moves_still {st x} (hx : x.dw = (J.n.tries sid a).dw) :
    J.Moves ⟨J.p.setTry sid a st, J.n.setTry sid a x, J.s, J.box⟩ sid a := by
  refine ⟨rfl, J.p.moves_set st J.p.signed, rfl, rfl, fun _ _ c => update_two _ _ c,
    by rw [← hx]; exact congrArg _ (Notes.setTry_self ..), rfl, rfl, rfl, rfl, (J.held sid a).stage, fun no j => ?_⟩
  by_cases c : no = block sid (J.size sid) a.1 ∧ j = a.2
  · rw [c.1, c.2, Joint.held]; cases J.box.attempt (block sid (J.size sid) a.1) a.2 <;> simp
  · simp [c]
theorem Joint.moves_same (st) : J.Moves ⟨J.p.setTry sid a st, J.n, J.s, J.box⟩ sid a := by
  have := J.moves_still (sid := sid) (a := a) (st := st) (x := J.n.tries sid a) rfl
  rwa [show J.n.setTry sid a (J.n.tries sid a) = J.n by simp [Notes.setTry]] at this
theorem noise_self (e : Noise) (a : Slot) : (e.1, e.2.1, update e.2.2 a (e.2.2 a)) = e := by rw [update_eq_self]
/-- A call that both sides refuse, in all three parts. -/
theorem keeps_of_refused {x : Call} (F : J.Facts O Q) {r₀ : x.Reply} (hb : both O Q x J = PMF.pure (r₀, J)) (hc : cost Q J.p x = 0) :
    ∀ r ∈ (both O Q x J).support, r.2.Facts O Q ∧ budget Q r.2.p + cost Q J.p x ≤ budget Q J.p := fun r hr => by
  rw [hb, PMF.mem_support_pure_iff] at hr
  rw [hr, hc, add_zero]; exact ⟨F, le_rfl⟩
/-- Either the batch of the session is ready, or it is not. -/
theorem ready_or (p : Public) (sid : ℕ) (a : Slot) : (∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∨
    ∀ old k pub d dw, p.batch sid ≠ some (old, k, pub, .ready d dw) := by
  by_cases h : ∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)
  · exact .inl h
  · exact .inr fun _ _ _ _ _ e => h ⟨_, _, _, _, _, e⟩

variable {msg : Bytes}
theorem real_commit {p : Public} {old k pub d dw} (hb : p.batch sid = some (old, k, pub, .ready d dw)) (ht : p.tries sid a = .fresh)
    (room : p.signed.length < Q.attempts) (u) :
    real O Q (.commit sid a msg) (p, u) = PMF.pure (some (Field.W.of ((u.batch sid).tries a).mw),
      { p.setTry sid a (.opened msg) with signed := msg :: p.signed }, u) := by
  simp only [real, answer, hb, ht, fix_pure, if_pos room]
theorem commit_refused {p : Public} (h : ¬ ((∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ p.tries sid a = .fresh ∧
    p.signed.length < Q.attempts)) :
    (∀ u, real O Q (.commit sid a msg) (p, u) = PMF.pure (none, p, u)) ∧
      ∀ n, simulate Q (.commit sid a msg) (p, n) = pure (none, p, n) := by
  refine ⟨fun u => ?_, fun n => ?_⟩
  · simp only [real, answer, fix_pure]; split
    · rw [if_neg fun c => h ⟨⟨_, _, _, _, _, ‹_›⟩, ‹_›, c⟩]
    · rfl
  · simp only [simulate]; split
    · rw [if_neg fun c => h ⟨⟨_, _, _, _, _, ‹_›⟩, ‹_›, c⟩]
    · rfl
section Signer
variable {s : Pair} {σ : IdealSigner.State} {no : IdealSigner.BlockId} {j : Fin 4} {τ : IdealSigner.Attempt}
theorem srv_commit {key : Key} {t} (hk : σ.key = some (⟨key.1, O (.expandA key.1), key.2⟩, t)) (h : σ.attempt no j = some τ)
    (hs : τ.stage = .made) (room : σ.log.length < Q.signer.attempts) (rest pub) :
    ∃ mu, srv O Q s (call (IdealSigner.Call.commit no j msg rest pub)) σ = PMF.pure (some ((O (.expandA key.1)).app τ.y.1 + τ.y.2),
      { σ.setAttempt no j { τ with stage := .opened (pickAt O key msg (unpack (packed (O (.expandA key.1)) τ.y + rest) + pub)) } with
        log := (msg, mu) :: σ.log }) := by
  refine ⟨take 64 (O (.hash (take 64 (O (.hash (PK.encode ⟨key.1, O (.expandA key.1), key.2⟩))) ++ msg))), (srv_call ..).trans ?_⟩
  obtain ⟨x, E, r, a', e, y, st⟩ := τ
  obtain rfl : st = .made := hs
  simp only [IdealSigner.answer, hk, h, if_pos room, fix_bind, fix_digest, fix_pick, fix_pure, PMF.pure_bind]
  rfl
theorem srv_test {p} (h : σ.attempt no j = some τ) (hs : τ.stage = .opened p) (c : Poly) :
    let v : Fp := (linearForm c (cross no.2.row τ.x s) (gram no.2.row s) : ℤ) + τ.E + τ.r
    srv O Q s (call (IdealSigner.Call.test no j c)) σ = PMF.pure (some v, σ.setAttempt no j { τ with stage := .tested p c v }) := by
  refine (srv_call ..).trans ?_
  obtain ⟨x, E, r, a', e, y, st⟩ := τ
  obtain rfl : st = _ := hs
  simp only [IdealSigner.answer, h, fix_pure]
theorem srv_release {p : Pick} {v} (h : σ.attempt no j = some τ) (hs : τ.stage = .tested (some p) p.c v) :
    srv O Q s (call (IdealSigner.Call.release no j)) σ = PMF.pure
      (some (if Accepts no.2.row v τ.r then some (τ.y.1 + scale p.c (modq s.1)) else none),
        σ.setAttempt no j { τ with stage := .spent }) := by
  refine (srv_call ..).trans ?_
  obtain ⟨x, E, r, a', e, y, st⟩ := τ
  obtain rfl : st = _ := hs
  simp only [IdealSigner.answer, h, fix_pure, if_true]
end Signer
theorem both_commit (F : J.Facts O Q) {old k pub d dw} (hb : J.p.batch sid = some (old, k, pub, .ready d dw))
    (ht : J.p.tries sid a = .fresh) (cap : J.p.signed.length < Q.attempts) : ∃ mu, let x := J.n.tries sid a; let mw := packed (J.A O) (J.held sid a).y - x.dw
    both O Q (.commit sid a msg) J = PMF.pure (some (Field.W.of mw), J.move sid a (.opened msg) (msg :: J.p.signed) { x with mw := mw }
      (.opened (pickAt O (J.p.key.getD default) msg (unpack (dw a + mw) + pub a))) ((msg, mu) :: J.box.log)) := by
  have fit := ((F.batch _ _ _ _ _ hb).2.2.2 d dw rfl).2 a
  simp only [Joint.Fits, ht] at fit
  have room : J.box.log.length < Q.signer.attempts := by rwa [← F.log.1, List.length_map] at cap
  have h := F.held hb a
  have hk := F.kept_key (F.batch _ _ _ _ _ hb).1
  obtain ⟨mu, e⟩ := srv_commit (s := J.s) (msg := msg) hk h fit room (dw a - (J.n.tries sid a).dw) (pub a)
  refine ⟨mu, ?_⟩
  have e' (w : Fin 768 → Fp) : dw a + (w - (J.n.tries sid a).dw) = w + (dw a - (J.n.tries sid a).dw) := by ring
  rw [both_eq]
  simp only [simulate, hb, ht, if_pos cap, srv_bind, e, Joint.move, Joint.size_of hb, e', PMF.pure_bind, srv_pure, PMF.pure_map, Option.getD_some]
  rfl

theorem step_commit (sid a msg) : Step (.commit sid a msg) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ J.p.tries sid a = .fresh ∧
      J.p.signed.length < Q.attempts
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, ht, cap⟩ := c
      obtain ⟨mu, e⟩ := both_commit (msg := msg) F hb ht cap
      simp only [real_commit hb ht cap, e, mean_pure]
      refine le_trans (mean_mono _ fun n _ => le_of_eq ?_) ((le_after O hG ν sid _).trans le_self_add)
      have m := J.moves_move (st := .opened msg) (l := msg :: J.p.signed) (z := .opened (pickAt O (J.p.key.getD default) msg
        (unpack (dw a + (packed (J.A O) (J.held sid a).y - (J.n.tries sid a).dw)) + pub a))) (lg := (msg, mu) :: J.box.log)
        (x := { J.n.tries sid a with mw := packed (J.A O) (J.held sid a).y - (J.n.tries sid a).dw })
        (Joint.size_of hb ▸ F.held hb a) rfl
      have := m.agree (O := O) n.1 ν n.2 (n.2.2.2 a) (by
        simp only [Joint.keys, Joint.move, Public.setTry, update_self, ht]; exact .rfl' ..)
      rw [noise_self] at this
      exact hG.agree _ _ _ _ this
    · exact couples_of_refused O Q J ν hG none (commit_refused c).1 (by rw [both_eq, (commit_refused (O := O) c).2, srv_pure, PMF.pure_map])
  · by_cases c : (∃ old k pub d dw, J.p.batch sid = some (old, k, pub, .ready d dw)) ∧ J.p.tries sid a = .fresh ∧
      J.p.signed.length < Q.attempts
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, ht, cap⟩ := c
      obtain ⟨mu, e⟩ := both_commit (msg := msg) F hb ht cap
      intro r hr
      rw [e, PMF.mem_support_pure_iff] at hr
      subst hr
      have h := Joint.size_of hb ▸ F.held hb a
      have m := J.moves_move (st := .opened msg) (l := msg :: J.p.signed) (z := .opened (pickAt O (J.p.key.getD default) msg
        (unpack (dw a + (packed (J.A O) (J.held sid a).y - (J.n.tries sid a).dw)) + pub a))) (lg := (msg, mu) :: J.box.log)
        (x := { J.n.tries sid a with mw := packed (J.A O) (J.held sid a).y - (J.n.tries sid a).dw }) h rfl
      refine ⟨m.facts F hb ?_ ⟨congrArg (msg :: ·) F.log.1, ?_⟩, m.p.budget_open rfl cap (by rw [hb]; rfl)⟩
      · simp only [Joint.Fits, Joint.held_move h, m.A]
        simp only [Joint.move, Public.setTry, Notes.setTry, update_self, and_self]
      · have u := m.p.unopened (by simp [Joint.move, Public.setTry]) (by rw [hb]; rfl)
        rw [if_pos ht] at u
        refine le_trans (le_of_eq ?_) ((add_le_add le_rfl u).trans F.log.2)
        simp only [Joint.move, List.length_cons]; push_cast; ring
    · exact keeps_of_refused F (by rw [both_eq, (commit_refused (O := O) c).2, srv_pure, PMF.pure_map]) rfl
  · by_cases c : (∃ old k pub d dw, p.batch sid = some (old, k, pub, .ready d dw)) ∧ p.tries sid a = .fresh ∧
      p.signed.length < Q.attempts
    · obtain ⟨⟨old, k, pub, d, dw, hb⟩, ht, cap⟩ := c
      have s := (h.batch sid _ hb).2.2.2 a
      rw [real_commit hb ht cap, real_commit hb ht cap, mean_pure, mean_pure, s.2.2.2.1]
      refine hG.agree _ _ _ _ (h.moves (p.moves_set _ _) fun _ => ?_)
      rw [ht] at s
      simp only [Public.setTry, update_self]; exact s
    · rw [(commit_refused c).1, (commit_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end MoulinUnaided.Core
