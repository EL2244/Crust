import Sylvanite.Proof.Math.Passwords.RaidDefs
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.FreeKit
/-! Calls of the raid on cells from states that differ in the inputs only. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final Final.Uc Final.Model
open Harden (Par Nm Z blur Sess.blur blur_cases blur_started blur_len blur_get settle_blur' settle_sessions)
variable [Channel]
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par}

/-- The inputs of the password on both sides; whether the law is outside the budget, or not drawn; whether this is
a second step; the records' functions so far, or exactly; the differences of their data keys. -/
structure Fr where
  (x x' : Bytes)
  (bad pre : Prop)
  sec : Bool
  idx : List (Bytes × ℕ)
  exact : Prop
  ks : List Bytes

structure Idx (F : Fr) (a : Aux) : Prop where
  pre : F.idx <+: a.idx
  exact : F.exact → a.idx = F.idx
  nodup : (a.idx.map Prod.snd).Nodup
  lt : ∀ e ∈ a.idx, e.2 < a.ctr

structure RA (π : Par) (F : Fr) (a a' : Aux) : Prop where
  eq : ∃ hl, a' = { a with x := F.x', hlog := hl }
  x : a.x = F.x
  card : a.cand.card ≤ π.g
  bad : F.bad → a.spent = true ∧ a.used = [] ∧ a.tried = []
  pre : F.pre → a.used = [] ∧ a.tried = []
  sec : a.second = F.sec
  idx : Idx F a

def RF (π : Par) (F : Fr) (s s' : Uc.Fn × Aux) : Prop := blur s.1 = blur s'.1 ∧ RA π F s.2 s'.2
def RT (π : Par) (F : Fr) (s s' : TS ef ob blank X) : Prop := s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧ RF π F s.2.2 s'.2.2

variable {F : Fr}
theorem RA.stop {a a'} (h : RA π F a a') : RA π F { a with spent := true } { a' with spent := true } := by
  obtain ⟨_, rfl⟩ := h.eq
  exact ⟨⟨_, rfl⟩, h.x, h.card, fun e => ⟨rfl, (h.bad e).2⟩, h.pre, h.sec, h.idx.1, h.idx.2, h.idx.3, h.idx.4⟩
theorem RA.recount {a a'} (h : RA π F a a') (c) : RA π F (a.recount π c) (a'.recount π c) := by
  obtain ⟨_, rfl⟩ := h.eq
  exact ⟨⟨_, rfl⟩, h.x, h.card, fun e => ⟨by simp [Aux.recount, (h.bad e).1], (h.bad e).2⟩, h.pre, h.sec,
    h.idx.1, h.idx.2, h.idx.3, h.idx.4⟩
theorem RA.log {a a'} (h : RA π F a a') (l l') : RA π F { a with hlog := l } { a' with hlog := l' } := by
  obtain ⟨_, rfl⟩ := h.eq
  exact ⟨⟨_, rfl⟩, h.x, h.card, h.bad, h.pre, h.sec, h.idx.1, h.idx.2, h.idx.3, h.idx.4⟩
theorem RF.of {f f' a a'} (hf : blur f = blur f') (ha : RA π F a a') : RF π F (f, a) (f', a') := ⟨hf, ha⟩
theorem RF.elim {f f' a a'} (h : RF π F (f, a) (f', a')) :
    ∃ ss hl, f' = { f with sessions := ss } ∧ a' = { a with x := F.x', hlog := hl } :=
  let ⟨hl, e⟩ := h.2.eq; ⟨_, hl, (blur_cases h.1).1, e⟩

theorem readOwn_bis (t) {f f' a a'} (h : RF π F (f, a) (f', a')) :
    BisL (fun o o' => o.1 = o'.1 ∧ RF π F o.2 o'.2) (readOwn ef blank π true t f a) (readOwn ef blank π true t f' a') := by
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  obtain ⟨hf, ha⟩ := h
  by_cases c : (true && ((a.test t).recount π f.corrupt).spent) = true
  · unfold readOwn; dsimp only; rw [if_pos c, if_pos (by exact c)]; exact .pure ⟨rfl, hf, ha.stop⟩
  · unfold readOwn; dsimp only; rw [if_neg c, if_neg (by exact c)]
    refine (BisL.left _).map fun _ _ e => ⟨e, hf, ?_⟩
    simp only [Aux.recount, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at c
    exact ⟨⟨_, rfl⟩, ha.x, c.1.2, fun e => absurd (ha.bad e).1 c.1.1, ha.pre, ha.sec, ha.idx.1, ha.idx.2, ha.idx.3, ha.idx.4⟩

theorem acc_bis (q) (s s') (h : RF π F s s') : BisL (fun o o' => o.1 = o'.1 ∧ RF π F o.2 o'.2)
    (acc ef ob blank π true q s) (acc ef ob blank π true q s') := by
  obtain ⟨f, a⟩ := s
  obtain ⟨f', a'⟩ := s'
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  rcases q with (e | q | p) | t
  · exact (BisL.left _).map fun _ _ e => ⟨e, h⟩
  · exact (BisL.left _).map fun _ _ e => ⟨e, h⟩
  · by_cases c : f.locked p
    · unfold acc; dsimp only; rw [if_pos c, if_pos (by exact c)]; exact .pure ⟨rfl, h⟩
    · unfold acc; dsimp only; rw [if_neg c, if_neg (by exact c)]
      rcases p with ⟨i | _, t⟩
      · exact readOwn_bis _ h
      · exact (BisL.left _).map fun _ _ e => ⟨e, h⟩
  · simp only [acc, Uc.Fn.spend]
    split_ifs
    · exact (readOwn_bis _ h).map fun _ _ e => ⟨congrArg some e.1, e.2⟩
    · exact .pure ⟨rfl, h⟩
    · refine (readOwn_bis _ (.of ?_ h.2)).map fun _ _ e => ⟨congrArg some e.1, e.2⟩
      simpa [blur] using h.1

theorem simA_bis (q t) {s s'} (h : RF π F s s') : BisL (fun o o' => o.1 = o'.1 ∧ o.2.1 = o'.2.1 ∧ RF π F o.2.2 o'.2.2)
    (simA ef ob blank X π true q t s) (simA ef ob blank X π true q t s') :=
  (BisL.sim _ acc_bis _ h).map fun _ _ e => ⟨by rw [e.1], by rw [e.1], e.2⟩


theorem blind_bis (k t) {x x' : Bytes} (hx : x.length = x'.length) {s s'} (h : RT π F s s') :
    BisL (fun o o' => (o.1 = o'.1 ∧ ∀ r ∈ o.1, r.2.isLeft) ∧ RT π F o.2 o'.2)
      ((tcall ef ob blank hard S X ver π true) (.oprf (.blind k t x)) s) ((tcall ef ob blank hard S X ver π true) (.oprf (.blind k t x')) s') := by
  obtain ⟨l, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := h
  have hl := blur_len h.1
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  simp only [tcall]
  split
  · refine .pure ⟨⟨rfl, by simp⟩, rfl, rfl, ?_, h.2⟩
    simpa [blur] using h.1
  · rw [← hx, ← hl]
    refine (simA_bis _ _ h).bind ?_
    rintro ⟨⟨l, req⟩, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
    have e : ∀ r t q, g'.fresh S.reqId r t q = g.fresh S.reqId r t q := fun r t q => by
      rw [Uc.Fn.fresh, Uc.Fn.fresh, blur_started h.1]
      obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
      rfl
    obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
    simp only [e]
    refine .pure ⟨⟨rfl, fun r hr => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hr; rfl⟩, rfl, rfl, ?_, h.2⟩
    have := h.1
    simp only [blur, Uc.Fn.mk.injEq, true_and, and_true, List.map_append] at this ⊢
    rw [this]; congr 1
    simp only [List.map_cons, List.map_nil, Option.map_map]; rfl

theorem call_bis (q : Pw.Call ℕ St' ℕ) (hq : ∀ j r, q ≠ .oprf (.finalize j r)) (hr : F.sec = true → ∀ n, q ≠ .rand n) {s s'} (h : RT π F s s') :
    BisL (fun o o' => (o.1 = o'.1 ∧ q.fit o.1) ∧ RT π F o.2 o'.2) ((tcall ef ob blank hard S X ver π true) q s) ((tcall ef ob blank hard S X ver π true) q s') := by
  rcases q with _ | _ | _ | _ | i | ⟨i, t, r⟩ | ⟨pk, r⟩ | ⟨k, t, x⟩ | _
  · obtain ⟨l, u, f, a⟩ := s
    obtain ⟨_, _, f', a'⟩ := s'
    exact (BisL.left _).map fun _ _ e => ⟨⟨e, trivial⟩, h.1, h.2.1, h.2.2.1, h.2.2.2.log _ _⟩
  · obtain ⟨l, u, f, a⟩ := s
    obtain ⟨_, _, f', a'⟩ := s'
    have e1 : a.second = false := h.2.2.2.sec.trans (by simpa using fun e => hr e _ rfl)
    have e2 : a'.second = false := by obtain ⟨_, e⟩ := h.2.2.2.eq; dsimp only at e; rw [e]; exact e1
    simp only [tcall, e1, e2, Bool.false_eq_true, false_and, if_false]
    exact .sample _ fun r e => .pure ⟨⟨rfl, mem_bytes.1 e⟩, h⟩
  · exact .pure ⟨⟨rfl, trivial⟩, h⟩
  rotate_left 4
  · exact (blind_bis k t rfl h).mono fun _ _ e => ⟨⟨e.1.1, trivial⟩, e.2⟩
  · exact absurd rfl (hq _ _)
  all_goals
    obtain ⟨l, u, f, a⟩ := s
    obtain ⟨_, _, f', a'⟩ := s'
    obtain ⟨rfl, rfl, h⟩ := h
    obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
    simp only [tcall]
  · refine (simA_bis _ _ h).bind ?_
    rintro ⟨⟨l, k⟩, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
    obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
    refine .pure ⟨⟨rfl, trivial⟩, rfl, rfl, ?_, h.2⟩
    simpa [blur] using h.1
  · split_ifs
    · exact .pure ⟨⟨rfl, trivial⟩, rfl, rfl, h⟩
    · refine (simA_bis _ _ (.of ?_ (h.2.recount _))).map fun _ _ e => ⟨⟨by rw [e.1], trivial⟩, rfl, e.2⟩
      simpa [blur] using h.1
  · split_ifs
    · exact .pure ⟨⟨rfl, trivial⟩, rfl, rfl, h⟩
    refine (simA_bis _ _ h).bind ?_
    rintro ⟨⟨l, ok⟩, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
    dsimp only
    split_ifs
    · exact .pure ⟨⟨rfl, trivial⟩, rfl, rfl, h⟩
    have e : blur (g.grant S.reqId S.nOut i t r) = blur (g'.grant S.reqId S.nOut i t r) := by
      have := h.1
      simp only [Uc.Fn.grant, ← blur_started this]
      obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
      by_cases c : (g.served S.reqId i t (S.reqId r) ||
        g.keys[i]?.join.any fun r' => g.started S.reqId r' t (S.reqId r)) = true
      · rw [if_pos c, if_pos (by exact c)]; exact this
      · rw [if_neg c, if_neg (by exact c)]; simpa [blur] using this
    refine (simA_bis _ _ (.of e h.2)).bind ?_
    rintro ⟨resp, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
    obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
    refine .pure ⟨⟨rfl, trivial⟩, rfl, rfl, ?_, h.2⟩
    simpa [blur] using h.1
  · refine (simA_bis _ _ h).bind ?_
    rintro ⟨⟨l, k⟩, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
    obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
    refine .pure ⟨⟨rfl, trivial⟩, rfl, rfl, ?_, h.2⟩
    simpa [blur, Uc.Fn.wanted] using h.1

theorem fin_bis (j r) {s s'} (h : RT π F s s') :
    BisL (fun o o' => o.1 = o'.1 ∧ RT π F o.2 o'.2) ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inl j) r)) s)
      ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inl j) r)) s') := by
  obtain ⟨l, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := h
  have hg := blur_get h.1 j
  simp only [tcall]
  rcases e : f.sessions[j]?.join with _ | z <;> rcases e' : f'.sessions[j]?.join with _ | z' <;>
    simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hg ⊢
  · exact .pure ⟨rfl, rfl, rfl, h⟩
  refine (simA_bis _ _ h).bind ?_
  rintro ⟨⟨l, v⟩, u, g, a⟩ ⟨_, _, g', a'⟩ ⟨⟨⟩, ⟨⟩, h⟩
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  obtain ⟨hf, ha⟩ := h
  have hs := settle_blur' { g with sessions := g.sessions.set j (some { z with isOpen := false }) }
    (ss.set j (some { z' with isOpen := false })) z z' hg S.reqId ver r v
  have hb : (g.sessions.set j (some { z with isOpen := false })).map (Option.map Sess.blur) =
      (ss.set j (some { z' with isOpen := false })).map (Option.map Sess.blur) := by
    rw [List.map_set, List.map_set, (blur_cases hf).2]
    simp only [Sess.blur, Session.mk.injEq] at hg
    simp [Sess.blur, hg]
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  obtain ⟨_, _, _, z4', _⟩ := z'
  simp only [Sess.blur, Session.mk.injEq] at hg
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hg
  cases z5
  · refine .pure ⟨rfl, rfl, rfl, ?_, ha⟩
    simpa [blur] using hb
  · dsimp only at hs ⊢
    simp only [if_true]
    rw [hs]
    rcases e1 : Uc.Fn.settle S.reqId { g with sessions := g.sessions.set j (some ⟨z1, z2, z3, z4, false⟩) } ver
      ⟨z1, z2, z3, z4, true⟩ r v with _ | ⟨is, g1⟩
    · refine .pure ⟨rfl, rfl, rfl, ?_, ha⟩
      simpa [blur] using hb
    · refine .pure ⟨rfl, rfl, rfl, ?_, ha⟩
      simp only [blur, settle_sessions e1, hb]

theorem made_bis (he : ¬ F.exact) (y r) {s s'} (h : RT π F s s') :
    BisL (fun o o' => o.1 = o'.1 ∧ RT π F o.2 o'.2) ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inr (.made y)) r)) s)
      ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inr (.made y)) r)) s') := by
  obtain ⟨l, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  obtain ⟨hf, ha⟩ := h
  refine .pure ⟨rfl, rfl, rfl, hf, ⟨_, rfl⟩, ha.x, ha.card, ha.bad, ha.pre, ha.sec,
    ha.idx.pre.trans (List.prefix_append ..), fun e => absurd e he, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.Nodup.append ha.idx.nodup (by simp) ?_
    simp only [List.disjoint_singleton, List.mem_map, not_exists, not_and]
    exact fun e he c => absurd (ha.idx.lt e he) (by simp [c])
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact Nat.lt_succ_of_lt (ha.idx.lt e he)
    · cases List.mem_singleton.1 he; exact Nat.lt_succ_self _

theorem same_bis (i) {x x' : Option Bytes} (hx : x.all (· = F.x) = x'.all (· = F.x')) (y r) {s s'} (h : RT π F s s') :
    BisL (fun o o' => o.1 = o'.1 ∧ RT π F o.2 o'.2) ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inr (.same i x y)) r)) s)
      ((tcall ef ob blank hard S X ver π true) (.oprf (.finalize (.inr (.same i x' y)) r)) s') := by
  obtain ⟨l, u, f, a⟩ := s
  obtain ⟨_, _, f', a'⟩ := s'
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  refine .pure ⟨?_, rfl, rfl, h⟩
  have := h.2.x
  dsimp only at this ⊢
  rw [this, hx]

theorem RA.expose (hp : ¬ F.pre) {f f' a a'} (h : RF π F (f, a) (f', a')) (k t) :
    RA π F (exposeAt π true f k t a) (exposeAt π true f' k t a') := by
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  have h := h.2
  unfold exposeAt
  rw [show Uc.Fn.owner { f with sessions := ss } k = f.owner k from rfl]
  cases f.owner k with
  | none => exact h.stop
  | some i =>
    dsimp only
    by_cases e : (true && ((a.use (i, t)).recount π f.corrupt).spent) = true
    · rw [if_pos e, if_pos (by exact e)]; exact h.stop
    · rw [if_neg e, if_neg (by exact e)]
      simp only [Aux.recount, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at e
      exact ⟨⟨_, rfl⟩, h.x, e.1.2, fun c => absurd (h.bad c).1 e.1.1, fun c => absurd c hp, h.sec,
        h.idx.1, h.idx.2, h.idx.3, h.idx.4⟩

theorem RA.guess (hp : ¬ F.pre) {f f' a a'} (h : RF π F (f, a) (f', a')) (x) :
    RA π F (guessAt π true f x a) (guessAt π true f' x a') := by
  obtain ⟨ss, hl', rfl, rfl⟩ := h.elim
  have h := h.2
  unfold guessAt
  dsimp only
  by_cases e : (true && (Aux.recount π { a with tried := x :: a.tried } f.corrupt).spent) = true
  · rw [if_pos e, if_pos (by exact e)]; exact h.stop
  · rw [if_neg e, if_neg (by exact e)]
    simp only [Aux.recount, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at e
    exact ⟨⟨_, rfl⟩, h.x, e.1.2, fun c => absurd (h.bad c).1 e.1.1, fun c => absurd c hp, h.sec,
      h.idx.1, h.idx.2, h.idx.3, h.idx.4⟩

end Sylvanite.Pw.Raid
