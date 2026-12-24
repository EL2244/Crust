import Rep3.EndToEnd.FixedMove
import Potluck.Checks.Correct
/-! With all keys fixed, the hybrid world is the static game played by `forger`. -/
namespace Faest.Rep3.E2E.Fixed
open Prog hiding pure bind
open Scenario
set_option maxHeartbeats 50000
variable {D : Scenario} (M : Simulation D.C) {κ : KeyFn D.C} {o : Owner D.C} {kg : Output} {mem : Memory D.C} {box : Boxed D.C}
  {s : Simulated D.C} {t : Static.State (trio D.C)}

attribute [local irreducible] readPub

def Deals (D : Scenario) (o : Owner D.C) (kg : Output) : Prop :=
  D.dealt = false → ∀ i h, readKey D.C (kg.to i) = some h → h.1 = o.pk ∧ (D.helper ≠ some i → h.2 = o.share i)

theorem Rel.holding (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) (i) :
    (D.holding (D.owned o) mem i = none ∧ D.holding (D.dummyOwner o.pk) s.memory i = none) ∨
    (D.corrupt ≠ some i ∧ (∃ x, D.holding (D.owned o) mem i = some (o.pk, x) ∧ (D.helper ≠ some i → x = o.share i)) ∧
      ∃ x, D.holding (D.dummyOwner o.pk) s.memory i = some (o.pk, x)) := by
  unfold Scenario.holding owned dummyOwner
  by_cases c : D.corrupt = some i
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
        exact .inr ⟨c, ⟨_, congrArg some (Prod.ext e.1 rfl), e.2⟩, _, congrArg some (Prod.ext e.1 rfl)⟩
  · simp [c]

theorem Rel.ready (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) (ses i) :
    D.ready (D.dummyOwner o.pk) s.memory ses i = D.ready (D.owned o) mem ses i ∧
    ∀ x, D.ready (D.owned o) mem ses i = some x → D.corrupt ≠ some i ∧ i ∈ ses.batch.signers ∧ ∃ pre coins,
      x = (o.pk, pre.pub.ch2) ∧ t.sessions.lookup (ses.sid D.C) = some (pre, coins) ∧ coins[i] = D.coinsOf κ o ses i := by
  unfold Scenario.ready
  split
  next c =>
    rcases h.holding hd i with ⟨a, b⟩ | ⟨hc, ⟨_, a, -⟩, _, b⟩ <;> rw [a, b]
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

theorem mapList_pure {S α β} (f : α → β) (l : List α) : mapList (S := S) (fun a => .pure (f a)) l = .pure (l.map f) := by
  induction l <;> simp [mapList, *]

theorem lift_hashing {α} {p : Prog D.C.O α} (h : NoCoin p) :
    (Static.hashing (G := trio D.C) p).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ) = .pure (withHash D.H p) := by
  induction p with
  | pure a => rfl
  | unif n k => exact h.elim
  | query q k ih => exact ih _ (h _)

theorem noCoin_sign (C : Ctx) (k pk msg rho) : NoCoin (C.sign' k pk msg rho) :=
  fun _ _ _ => (Checks.noCoin_pre _ _ _ _).bind fun _ => Thr.noCoin_finish _ _ _

theorem lift_expand (ses i) : (D.expand o.pk ses i).lift (S := Needs D.C) (D.fixKeys κ) = .pure (D.coinsOf κ o ses i) := rfl

theorem lift_mask (r key i j) : (D.mask o.pk r key i j).lift (S := Needs D.C) (D.fixKeys κ) =
    .pure (if D.corrupt = some j then D.prf.mask key (withHash D.H (D.C.label o.pk), r, (trio D.C).pair i j) else
      D.prf.mask (κ (D.pairLabel r.sid, [((trio D.C).pair i j).1, ((trio D.C).pair i j).2]))
        (withHash D.H (D.C.label o.pk), r, (trio D.C).pair i j)) := by
  unfold mask; split <;> rfl

theorem lift_pairMask (lbl r ij) : (Static.pairMask D.setup lbl r ij).lift (S := Static.PrfSig (trio D.C)) (D.fixPrf κ) =
    .pure (D.prf.mask (κ (D.pairLabel r.sid, [ij.1, ij.2])) (lbl, r, ij)) := rfl

theorem masks_sum {G : Group} (c : Option G.Party) (f g : G.Party → G.Word) (z) (l : List G.Party) (nd : l.Nodup) :
    (l.map fun j => if c = some j then f j else g j).foldr G.plus z =
      G.plus ((c.filter (· ∈ l)).elim (.replicate _ 0) f) (((l.filter (c ≠ some ·)).map g).foldr G.plus z) := by
  have zero (x : G.Word) : G.plus (.replicate _ 0) x = x := Vector.ext fun _ _ => by simp only [Group.plus]; simp; grind
  have comm (x y w : G.Word) : G.plus x (G.plus y w) = G.plus y (G.plus x w) := Vector.ext fun _ _ => by
    simp only [Group.plus, Vector.getElem_zipWith]; grind
  induction l with
  | nil => cases c <;> simp [Option.filter, zero]
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.foldr_cons, ih nd.2]
    cases c with
    | none => simp [zero]
    | some c => by_cases e : c = j
                · simp [e, Option.filter, nd.1, zero]
                · simp [e, Option.filter, comm (g j)]

theorem round1_eq {i : Party} (hi : D.corrupt ≠ some i) (f g : Party → (trio D.C).Word) (c Q mu) :
    (trio D.C).round1 c i Q mu ((((trio D.C).members Q).filter (· ≠ i)).map fun j => if D.corrupt = some j then f j else g j) =
    (trio D.C).round1 c i Q mu ((D.corrupt.filter (Q[·])).elim (.replicate _ 0) f :: (D.setup.peers Q i).map g) := by
  unfold Group.round1
  refine (masks_sum (G := trio D.C) D.corrupt f g _ _ (((List.nodup_finRange 3).filter _).filter _)).trans ?_
  rw [List.foldr_cons]
  congr 2
  · cases e : D.corrupt with
    | none => rfl
    | some c => simp [Option.filter, show c ≠ i from fun x => hi (x ▸ e)]
  · rw [List.filter_filter]; congr 2; funext j; simp [setup]

theorem first_signs {b : Batch} {i} : i ∈ b.first.toList → i ∈ b.signers := by
  suffices ∀ a i, i ∈ (Batch.first ⟨a, 0, true, true, true⟩).toList → i ∈ Batch.signers ⟨a, 0, true, true, true⟩ from this b.absent i
  exact Option.forall.2 (by decide)

theorem Ran.congr {t' : Static.State (trio D.C)} {job out} (h : Ran D κ o kg t job out) (e : t'.sessions = t.sessions) :
    Ran D κ o kg t' job out := by
  cases job <;> cases out <;> simpa only [Ran, Stored, e] using h

attribute [local irreducible] Ctx.sign' Ctx.challenge Ctx.verifyBits' withHash

theorem call_step (hb : D.BatchStep) {leak} (hl : D.dealt = false → leak = kg.leak D.corrupt) (hd : Deals D o kg)
    (h : Rel D κ o kg mem box s t) (q : Call D.C) :
    Coupled (fun x y => x.1.1 = y.1.1 ∧ Rel D κ o kg x.1.2 x.2 y.1.2 y.2)
      ((D.fixedParties κ o q mem).simulate (D.idealBoxes M (D.runWith kg)) box)
      ((D.simulatedParties M o.pk leak q s).simulate (D.fixedOracles κ o) t) := by
  cases q with
  | send job j m => exact move_step M hb hl h job (.send j m) _ nofun
  | deliver job i j => exact move_step M hb hl h job (.deliver i j) _ nofun
  | join job i ident =>
    cases job with
    | keyGen =>
      have e : (D.owned o).isSome = D.dealt := by unfold owned; cases D.dealt <;> rfl
      simp only [fixedParties, parties, simulatedParties, e]
      split
      · exact SimLe.pure ⟨rfl, h⟩
      next c =>
        simp only [bind_eq, lift_bind, simulate_bind]
        exact (move_step M hb hl h .keyGen (.join i ident []) _ fun _ _ _ _ => ⟨by simpa using (not_or.1 c).2, rfl⟩).bind
          fun _ _ r => SimLe.pure ⟨congrArg some r.1, r.2⟩
    | presign b nonce =>
      simp only [fixedParties, parties, simulatedParties, h.started]
      rcases h.holding hd i with ⟨x, y⟩ | ⟨hc, ⟨sh, x, hsh⟩, _, y⟩ <;> rw [x, y]
      · exact SimLe.pure ⟨rfl, h⟩
      cases e : D.starting mem.started b nonce i with
      | none => exact SimLe.pure ⟨rfl, h⟩
      | some started =>
        simp only [bind_eq, lift_bind, lift_mapList, lift_expand, mapList_pure, pure_bind', simulate_bind]
        refine (move_step M hb hl (mem := { mem with started }) (s := { s with memory.started := started }) { h with started := rfl }
          (.presign b nonce) (.join i ident _) _ ?_).bind fun _ _ r => SimLe.pure ⟨congrArg some r.1, r.2⟩
        rintro _ _ _ ⟨⟩
        obtain ⟨pos, -, out⟩ := (Option.ite_none_right_eq_some.1 e).1
        refine ⟨pos, rfl, ?_⟩
        by_cases f : i ∈ b.first.toList
        · rw [hsh fun e => by simp [e, first_signs f] at out]; rfl
        · simp only [honestInput, signerInput, ite_eq_right f]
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
      simp only [bind_eq, lift_bind, lift_hashing (Thr.noCoin_digest D.C o.pk msg), Bool.false_and, Bool.false_eq_true, ite_false, lift_mapList,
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
      have hc' : ¬ (i ∈ D.setup.corrupt ∨ i ∉ (ses.sid D.C).signers) := by simpa [setup] using ⟨hc, hi⟩
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, simulate_query]
      rw [fixedOracles]
      simp only [Static.oracles, hl, hc', ite_false, bind_eq, lift_bind, lift_hashing (Thr.noCoin_digest D.C o.pk msg), lift_expand, pure_bind', hcoins]
      split
      · exact SimLe.pure ⟨rfl, h⟩
      simp only [lift_bind, lift_hashing (Thr.noCoin_challenge D.C pre.pub.ch2 a (withHash D.H (D.C.digest o.pk msg))), pure_bind']
      exact SimLe.pure ⟨rfl, h⟩

theorem Rel.noClash (h : Rel D κ o kg mem box s t) : ¬ D.Clash box := by
  rintro ⟨job, hs, c⟩
  have hh := (h.good job).of_stream hs (hidden_honest D (box job).1)
  rcases c with c | ⟨i, hi, c⟩
  · cases job
    · exact c trivial
    · exact c hh.1
  · have := (h.good job).of_stream hs hi
    cases job
    · exact c (this.2.trans hh.2.symm)
    · exact c (this.2.1.trans hh.2.1.symm)

theorem length_le {α} [DecidableEq α] {l : List α} (nd : l.Nodup) : ∀ {m : List α}, (∀ a ∈ l, a ∈ m) → l.length ≤ m.length := by
  induction l with
  | nil => exact fun _ => Nat.zero_le _
  | cons a l ih =>
    intro m h
    rw [List.nodup_cons] at nd
    have := ih nd.2 (m := m.erase a) fun b hb => (List.mem_erase_of_ne (by grind)).2 (h b (.tail _ hb))
    have := List.length_pos_of_mem (h a (.head _))
    have := List.length_erase_of_mem (h a (.head _))
    simp only [List.length_cons]; omega

theorem Rel.wins (h : Rel D κ o kg mem box s t) (hd : Deals D o kg) {strong out} (w : D.wins (D.owned o) strong out mem = true) :
    D.staticWins o strong out t = true := by
  have le : (trio D.C).timesSigned { corrupt := D.corrupt.toList, sessions := t.sessions, votes := mem.votes, signed := mem.signed } out.1 ≤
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
  rcases h.holding hd i with ⟨x, -⟩ | ⟨-, ⟨_, x, -⟩, -⟩ <;> rw [x] at b
  · cases b
  · exact b

theorem coupled_run {S S₁ S₂ : Sig} {α σ τ σ' τ' : Type} {h : Handler S S₁ σ} {g : Handler S₁ Sig.empty τ} {h' : Handler S S₂ σ'}
    {g' : Handler S₂ Sig.empty τ'} {R : σ → τ → σ' → τ' → Prop}
    (step : ∀ a b c d, R a b c d → ∀ q, Coupled (fun x y => x.1.1 = y.1.1 ∧ R x.1.2 x.2 y.1.2 y.2) ((h q a).simulate g b) ((h' q c).simulate g' d))
    (X : Prog S α) {a b c d} (r : R a b c d) :
    Coupled (fun x y => x.1.1 = y.1.1 ∧ R x.1.2 x.2 y.1.2 y.2) ((X.simulate h a).simulate g b) ((X.simulate h' c).simulate g' d) := by
  induction X generalizing a b c d with
  | pure x => exact SimLe.pure ⟨rfl, r⟩
  | unif n k ih => exact coupled_same (p := .unif n .pure) (P := fun _ => True) (fun _ => trivial) fun i _ => ih i r
  | query q k ih =>
    simp only [simulate_query, simulate_bind]
    exact (step _ _ _ _ r q).bind fun x y e => e.1 ▸ ih _ e.2

end Fixed
open Fixed

theorem fixedStep (D : Scenario) (M) (hb : D.BatchStep) : D.FixedStep M := by
  intro κ o kg leak hk strong X
  have hd : Deals D o kg := fun d => (hk d).2
  refine SimLe.ind_le (coupled_run (R := Rel D κ o kg) (fun _ _ _ _ => call_step M hb (fun d => (hk d).1) hd) X
    (a := {}) (b := fun _ => ({}, none)) (c := {}) (d := {})
    ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ _ => rfl, nofun, fun _ => good_empty _ _, fun j => ?_, rfl, rfl, List.nodup_nil⟩)
    (fun x y r w => r.1 ▸ r.2.wins hd (w.resolve_right r.2.noClash)) fun _ => False.elim
  cases j
  · exact nofun
  · exact fun _ => rfl

end Faest.Rep3.E2E
