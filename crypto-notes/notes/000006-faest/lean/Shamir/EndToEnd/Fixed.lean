import Shamir.EndToEnd.FixedMove
import Potluck.Checks.Correct
/-! With all keys fixed, the hybrid world is the static game played by `forger`. -/
namespace Faest.Shamir.E2E.Fixed
open Rep3 (Output withHash)
open Rep3.E2E (readPub)
open Rep3.E2E.Fixed (Coupled coupled_same mapList_pure noCoin_sign length_le coupled_run)
open Prog hiding pure bind
open Scenario
set_option maxHeartbeats 50000
variable {D : Scenario} (M : Simulation D.G) {κ : KeyFn D.G} {o : Owner D.G} {kg : Output} {mem : Memory D.G} {box : Boxed D.G}
  {s : Simulated D.G} {t : Static.State D.G}

attribute [local irreducible] readPub

def Deals (D : Scenario) (o : Owner D.G) (kg : Output) : Prop :=
  D.dealt = false → ∀ i h, readKey i ((D.roles .keyGen).only (· = i) kg) = some h → h = (o.pk, o.share i)

theorem Rel.holding (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) (i) :
    (D.holding (D.owned o) mem i = none ∧ D.holding (D.dummyOwner o.pk) s.memory i = none) ∨
    (i ∉ D.corrupt ∧ D.holding (D.owned o) mem i = some (o.pk, o.share i) ∧
      ∃ x, D.holding (D.dummyOwner o.pk) s.memory i = some (o.pk, x)) := by
  unfold Scenario.holding owned dummyOwner
  by_cases c : i ∈ D.corrupt
  · simp [c]
  cases d : D.dealt
  · simp only [c, ite_false, Bool.false_eq_true, h.output]
    cases e : mem.output .keyGen i with
    | none => simp
    | some r =>
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (h.fromBox _ _ _ e)
      obtain rfl := h.ran .keyGen x hx
      have := hd d i
      simp only [Option.map_some, Option.bind_some, readKey] at this ⊢
      generalize List.dropWhile _ _ = l at this
      cases l with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons _ l =>
        have e := this _ rfl
        have e1 : _ = o.pk := congrArg Prod.fst e
        exact .inr ⟨not_false, congrArg some e, _, congrArg (fun k => some (k, _)) e1⟩
  · simp [c]

theorem Rel.ready (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) (ses i) :
    D.ready (D.dummyOwner o.pk) s.memory ses i = D.ready (D.owned o) mem ses i ∧
    ∀ x, D.ready (D.owned o) mem ses i = some x → i ∉ D.corrupt ∧ i ∈ ses.batch.signers ∧ ∃ pre coins,
      x = (o.pk, pre.pub.ch2) ∧ t.sessions.lookup (ses.sid) = some (pre, coins) ∧ coins[i] = D.coinsOf κ o ses i := by
  unfold Scenario.ready
  split
  next c =>
    rcases h.holding hd i with ⟨a, b⟩ | ⟨hc, a, _, b⟩ <;> rw [a, b]
    · exact ⟨rfl, fun _ e => absurd e.symm (Option.some_ne_none _)⟩
    rw [h.output]
    cases e : mem.output ses.job i with
    | none => exact ⟨rfl, fun _ e => absurd e.symm (Option.some_ne_none _)⟩
    | some r =>
      refine ⟨rfl, fun x hx => ⟨hc, c.1, ?_⟩⟩
      obtain ⟨out, ho, rfl⟩ := Option.map_eq_some_iff.1 (h.fromBox _ _ _ e)
      obtain ⟨pub, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := h.ran ses.job
      rw [ho] at this
      obtain ⟨pre, coins, h1, h2, h3⟩ := this ses.index pub c.2 hp
      exact ⟨pre, coins, by rw [h2], h1, h3 i c.1 hc⟩
  next => exact ⟨rfl, fun _ e => absurd e.symm (Option.some_ne_none _)⟩

theorem lift_hashing {α} {p : Prog D.C.O α} (h : NoCoin p) :
    (Static.hashing (G := D.G) p).lift (S := Static.PrfSig D.G) (D.fixPrf κ) = .pure (withHash D.H p) := by
  induction p with
  | pure a => rfl
  | unif n k => exact h.elim
  | query q k ih => exact ih _ (h _)

theorem lift_expand (ses i) : (D.expand o.pk ses i).lift (S := Needs D.G) (D.fixKeys κ) = .pure (D.coinsOf κ o ses i) := rfl

theorem lift_mask (r key i j) : (D.mask o.pk r key i j).lift (S := Needs D.G) (D.fixKeys κ) =
    .pure (if j ∈ D.corrupt then D.prf.mask (key j) (withHash D.H (D.C.label o.pk), r, D.G.pair i j) else
      D.prf.mask (κ (D.pairLabel r.sid, [(D.G.pair i j).1, (D.G.pair i j).2]))
        (withHash D.H (D.C.label o.pk), r, D.G.pair i j)) := by
  unfold mask; split <;> rfl

theorem lift_pairMask (lbl r ij) : (Static.pairMask D.setup lbl r ij).lift (S := Static.PrfSig D.G) (D.fixPrf κ) =
    .pure (D.prf.mask (κ (D.pairLabel r.sid, [ij.1, ij.2])) (lbl, r, ij)) := rfl

theorem masks_sum {G : Group} (c : List G.Party) (f g : G.Party → G.Word) (z) (l : List G.Party) :
    (l.map fun j => if j ∈ c then f j else g j).foldr G.plus z =
      G.plus (((l.filter (· ∈ c)).map f).foldr G.plus (.replicate _ 0)) (((l.filter (· ∉ c)).map g).foldr G.plus z) := by
  have zero (x : G.Word) : G.plus (.replicate _ 0) x = x := Vector.ext fun _ _ => by simp only [Group.plus]; simp; grind
  have comm (x y w : G.Word) : G.plus x (G.plus y w) = G.plus y (G.plus x w) := Vector.ext fun _ _ => by
    simp only [Group.plus, Vector.getElem_zipWith]; grind
  have assoc (x y w : G.Word) : G.plus (G.plus x y) w = G.plus x (G.plus y w) := Vector.ext fun _ _ => by
    simp only [Group.plus, Vector.getElem_zipWith]; grind
  induction l with
  | nil => simp [zero]
  | cons j l ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    by_cases e : j ∈ c
    · simp [e, assoc]
    · simp [e, comm (g j)]

theorem round1_eq {i : D.G.Party} (hi : i ∉ D.corrupt) (f g : D.G.Party → D.G.Word) (c Q mu) :
    D.G.round1 c i Q mu (((D.G.members Q).filter (· ≠ i)).map fun j => if j ∈ D.corrupt then f j else g j) =
    D.G.round1 c i Q mu ((((D.G.members Q).filter (· ∈ D.corrupt)).map f).foldr D.G.plus (.replicate _ 0) :: (D.setup.peers Q i).map g) := by
  unfold Group.round1
  refine (masks_sum D.corrupt f g _ _).trans ?_
  rw [List.foldr_cons, List.filter_filter, List.filter_filter]
  congr 4
  · funext j; by_cases e : j = i <;> simp [e, hi]
  · funext j; simp [setup]

theorem Ran.congr {t' : Static.State D.G} {job out} (h : Ran D κ o kg t job out) (e : t'.sessions = t.sessions) :
    Ran D κ o kg t' job out := by
  cases job <;> cases out <;> simpa only [Ran, Stored, e] using h

attribute [local irreducible] Ctx.sign' Ctx.challenge Ctx.verifyBits' withHash

theorem call_step (hD : D.Standard) (hb : D.BatchStep) {leak} (hl : D.dealt = false → leak = (D.roles .keyGen).only D.corrupted kg) (hd : Deals D o kg)
    (h : Rel D κ o kg mem box s t) (q : Call D.G) :
    Coupled (fun x y => x.1.1 = y.1.1 ∧ Rel D κ o kg x.1.2 x.2 y.1.2 y.2)
      ((D.fixedParties κ o q mem).simulate (D.idealBoxes M (D.runWith kg)) box)
      ((D.simulatedParties M o.pk leak q s).simulate (D.fixedOracles κ o) t) := by
  cases q with
  | send job c j m => exact move_step M hD hb hl h job (.send c j m) _ nofun
  | deliver job i j => exact move_step M hD hb hl h job (.deliver i j) _ nofun
  | join job i ident =>
    cases job with
    | keyGen =>
      have e : (D.owned o).isSome = D.dealt := by unfold owned; cases D.dealt <;> rfl
      simp only [fixedParties, parties, simulatedParties, e]
      split
      · exact SimLe.pure ⟨rfl, h⟩
      next c =>
        simp only [bind_eq, lift_bind, simulate_bind]
        exact (move_step M hD hb hl h .keyGen (.join i ident fun _ => []) _ fun _ _ _ _ => ⟨by simpa using (not_or.1 c).2, rfl⟩).bind
          fun _ _ r => SimLe.pure ⟨congrArg some r.1, r.2⟩
    | presign b nonce =>
      simp only [fixedParties, parties, simulatedParties, h.started]
      rcases h.holding hd i with ⟨x, y⟩ | ⟨hc, x, _, y⟩ <;> rw [x, y]
      · exact SimLe.pure ⟨rfl, h⟩
      cases e : D.starting mem.started b nonce i with
      | none => exact SimLe.pure ⟨rfl, h⟩
      | some started =>
        simp only [bind_eq, lift_bind, lift_mapList, lift_expand, mapList_pure, pure_bind', simulate_bind]
        refine (move_step M hD hb hl (mem := { mem with started }) (s := { s with memory.started := started }) { h with started := rfl }
          (.presign b nonce) (.join i ident _) _ ?_).bind fun _ _ r => SimLe.pure ⟨congrArg some r.1, r.2⟩
        rintro _ _ _ ⟨⟩
        exact ⟨(Option.ite_none_right_eq_some.1 e).1.1, rfl, rfl⟩
  | sign msg rho =>
    simp only [fixedParties, parties, simulatedParties, owned]
    cases D.dealt
    · exact SimLe.pure ⟨rfl, h⟩
    simp only [ite_true, simulate_query]
    rw [fixedOracles]
    simp only [Static.oracles, bind_eq, lift_bind, lift_hashing (noCoin_sign D.C o.k o.pk msg rho), pure_bind']
    exact SimLe.pure ⟨rfl, { h with ran := fun j => (h.ran j).congr rfl, signed := congrArg _ h.signed }⟩
  | round1 ses i Q msg key =>
    obtain ⟨e, hr⟩ := h.ready hd ses i
    simp only [fixedParties, parties, simulatedParties, e]
    cases e' : D.ready (D.owned o) mem ses i with
    | none => exact SimLe.pure ⟨rfl, h⟩
    | some x =>
      obtain ⟨hc, hi, pre, coins, rfl, hl, hcoins⟩ := hr x e'
      have hc' : i ∉ D.setup.corrupt := by simpa [setup] using hc
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, simulate_query]
      rw [fixedOracles]
      simp only [Static.oracles, hl, hc', false_or]
      split
      · exact SimLe.pure ⟨rfl, h⟩
      simp only [bind_eq, lift_bind, lift_hashing (Thr.noCoin_digest D.C o.pk msg), hD.2.1, Bool.false_and, Bool.false_eq_true, ite_false, lift_mapList,
        lift_expand, lift_mask, lift_pairMask, mapList_pure, pure_bind', hcoins]
      exact SimLe.pure ⟨congrArg (fun y => some (wordPart _ y)) (round1_eq hc ..),
        { h with ran := fun j => (h.ran j).congr rfl, votes := congrArg _ h.votes }⟩
  | round2 ses i msg a m =>
    obtain ⟨e, hr⟩ := h.ready hd ses i
    simp only [fixedParties, parties, simulatedParties, e]
    cases e' : D.ready (D.owned o) mem ses i with
    | none => exact SimLe.pure ⟨rfl, h⟩
    | some x =>
      obtain ⟨hc, hi, pre, coins, rfl, hl, hcoins⟩ := hr x e'
      have hc' : ¬ (i ∈ D.setup.corrupt ∨ i ∉ (ses.sid).signers) := by simpa [setup] using ⟨hc, hi⟩
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, simulate_query]
      rw [fixedOracles]
      simp only [Static.oracles, hl, hc', ite_false, bind_eq, lift_bind, lift_hashing (Thr.noCoin_digest D.C o.pk msg), lift_expand, pure_bind', hcoins]
      split
      · exact SimLe.pure ⟨rfl, h⟩
      simp only [lift_bind, lift_hashing (Thr.noCoin_challenge D.C pre.pub.ch2 a (withHash D.H (D.C.digest o.pk msg))), pure_bind']
      exact SimLe.pure ⟨rfl, h⟩

theorem Rel.noClash (hD : D.Standard) (h : Rel D κ o kg mem box s t) : ¬ D.Clash box := by
  rintro ⟨job, hs, c⟩
  have hh := (h.good job).of_stream hs (lead_honest D hD)
  rcases c with c | ⟨i, hi, c⟩
  · cases job
    · exact c trivial
    · exact c hh.1
  · have := (h.good job).of_stream hs hi
    cases job
    · exact c (this.2.trans hh.2.symm)
    · exact c (this.2.1.trans hh.2.1.symm)

theorem Rel.wins (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) {strong out} (w : D.wins (D.owned o) strong out mem = true) :
    D.staticWins o strong out t = true := by
  have le : D.G.timesSigned { corrupt := D.corrupt, sessions := t.sessions, votes := mem.votes, signed := mem.signed } out.1 ≤
      D.timesSigned mem out.1 := by
    refine Nat.add_le_add_right ?_ _
    rw [List.countP_eq_length_filter, ← List.length_map (·.1)]
    refine length_le (h.nodup.sublist (List.filter_sublist.map _)) fun a ha => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.mem_filter.1 he).2
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨r, hr, of_decide_eq_true e⟩)
  simp only [Scenario.wins, staticWins, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, h.votes, h.signed] at w ⊢
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := w
  refine ⟨⟨⟨⟨a, ?_⟩, c⟩, by omega⟩, e.imp id (by omega)⟩
  obtain ⟨i, -, b⟩ := List.any_eq_true.1 b
  rcases h.holding hd i with ⟨x, -⟩ | ⟨-, x, -⟩ <;> rw [x] at b
  · cases b
  · exact b

end Fixed
open Fixed

theorem fixedStep (D : Scenario) (M) (h : D.Standard) (hb : D.BatchStep) : D.FixedStep M := by
  intro κ o kg leak hk strong X
  have hd : Deals D o kg := fun d => (hk d).2
  refine SimLe.ind_le (Rep3.E2E.Fixed.coupled_run (R := Rel D κ o kg) (fun _ _ _ _ => call_step M h hb (fun d => (hk d).1) hd) X
    (a := {}) (b := fun _ => ({}, none)) (c := {}) (d := {})
    ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, nofun, fun _ => good_empty _ _, fun j => ?_, rfl, rfl, List.nodup_nil⟩)
    (fun x y r w => r.1 ▸ r.2.wins hd (w.resolve_right (r.2.noClash h))) fun _ => False.elim
  cases j
  · exact nofun
  · exact fun _ => rfl

end Faest.Shamir.E2E
