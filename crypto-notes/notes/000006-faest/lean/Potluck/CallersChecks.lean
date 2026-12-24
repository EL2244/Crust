import Potluck.Spec.RulesSanity
import Potluck.Callers
import Potluck.Checks.Main
import Potluck.Static.Honest
import Potluck.Quantum.SanityWin
/-! The propositions of `Potluck/Spec/RulesSanity.lean`. -/
namespace Faest.Rules
open Prog hiding pure bind val
open Checks Thr
open Quantum.Sanity (keySearch keySearch_wins)

theorem paperPolicies : PaperPolicies := fun _ =>
  ⟨fun _ _ => .inl fun _ _ a b => (beq_iff_eq.1 a).trans (beq_iff_eq.1 b).symm, fun _ => .inr fun _ => of_decide_eq_true⟩

theorem callersPassOn : CallersPassOn := fun G ok =>
  ⟨fun q h => by cases q <;> first | exact ite_eq_left (h _ _ _ _ rfl) | rfl,
   fun q h => by cases q <;> first | exact ite_eq_left (h _ _ _ _ _ rfl) | rfl⟩

variable {C : Ctx} {G : Group}

def sameDigest (C : Ctx) : Prog C.O Bool :=
  C.keyGen.bind fun kp => (C.digest kp.2 [false]).bind fun a => (C.digest kp.2 [true]).bind fun b => .pure (decide (b = a))

theorem sameDigest_rare (C : Ctx) : probROM (sameDigest C) ≤ 1 / 2 ^ (2 * C.P.lam) := by
  simp only [sameDigest, probROM_eq, wp_bind]
  refine (dice_keyGen.wp_eq fun kp _ => ?_) ▸ Rat.le_refl
  simp only [Ctx.digest, Ctx.hash, wp_bind, wp_pure]
  rw [wp_ask_miss rfl, ← avg_const (α := C.Ans) (1 / 2 ^ (2 * C.P.lam))]
  refine avg_congr fun a => ?_
  rw [wp_ask_miss ((lookup_cons_ne (by simp [Ctx.z0]) _ _).trans rfl)]
  simp only [decide_eq_true_eq]
  exact avg_ind_setWidth_eq (by unfold Params.M; omega) _

/-- From the values under each fixed hash to the random oracle. -/
theorem apart (h : Fine C ((1 / 2) ^ 4096)) {p q : Prog C.O Bool}
    (hp : ∀ H, probWith H p = probWith H (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])))
    (hq : ∀ H, probWith H q ≤ probWith H (sameDigest C)) : Apart C p q := by
  have z : probROM (m := C.P.M) (.pure false) = 0 := rfl
  have a := probROM_le_of_probWith (p₁ := p) (p₂ := .pure false) (ε := 0) fun H => by
    rw [← hp H, show probWith H (.pure false) = 0 from rfl, Rat.add_zero, Rat.add_zero]; exact Rat.le_refl
  have b := probROM_le_of_probWith (p := q) (p₁ := sameDigest C) (p₂ := .pure false) (ε := 0) fun H => by
    rw [show probWith H (.pure false) = 0 from rfl, Rat.add_zero, Rat.add_zero]; exact hq H
  rw [z, Rat.add_zero, Rat.add_zero] at a b
  exact ⟨Rat.le_trans (keySearch_wins h) a, Rat.le_trans b (sameDigest_rare C)⟩

theorem ex_on {m α} {H : Query → BitVec m} {P : α → Prop} {p : Prog (RO m) α} (h : All P (under H p)) {f c} (hf : ∀ a, P a → f a = c) :
    ex H p f = c := (expect_congr_on (g := fun _ => c) h hf).trans (expect_const ..)

theorem wins_one {G : Group} {s : G.State} (h : G.timesSigned s [] = 0) (use strong b σ) : G.wins use strong s [] [σ] [b] = (use && b) := by
  simp [Group.wins, h]

theorem ex_le_one {m α} (H : Query → BitVec m) (p : Prog (RO m) α) {f : α → Rat} {c} (h : ∀ a, f a ≤ c) : ex H p f ≤ c := expect_le _ h

theorem finish {p q : Prog C.O Bool} (h : Fine C ((1 / 2) ^ 4096))
    (e : ∀ H (u : Bool → Bool), u = (fun _ => true) ∨ u = id → probWith H (if u false then p else q) =
      ex H C.keyGen fun kp => ex H (keySearch C kp.2) fun σ => ex H (C.verifyBits' kp.2 [] σ) fun b =>
        ind ((u (decide (val H (C.digest kp.2 [true]) = val H (C.digest kp.2 [false]))) && b) = true)) : Apart C p q := by
  refine apart h (fun H => (e H _ (.inl rfl)).trans ?_) fun H => ?_
  · simp only [probWith_eq, ex_bind, Bool.true_and]
  · rw [show probWith H q = _ from e H id (.inr rfl), probWith_eq, sameDigest, ex_bind]
    refine expect_mono _ fun kp => ex_le_one _ _ fun σ => ex_le_one _ _ fun b => ?_
    show _ ≤ ind (decide (val H (C.digest kp.2 [true]) = val H (C.digest kp.2 [false])) = true)
    cases b
    · rw [Bool.and_false, ind_false (by decide)]; exact ind_nonneg _
    · rw [Bool.and_true]; exact Rat.le_refl


/-- One session, a corrupt party `c`, and two requests that `i` and `j` answer. -/
structure Scene (G : Group) where
  sid : G.Sid
  (c i j : G.Party)
  (Q Q' : G.Quorum)
  wf : sid.wellFormed = true
  first : ∀ o : G.Slot, sid.first[o] ∉ [c]
  hi : i ∉ [c] ∧ Q[i] = true ∧ G.isQuorum sid Q = true
  hj : j ∉ [c] ∧ Q'[j] = true ∧ G.isQuorum sid Q' = true
  new : G.records = true → i ≠ j
  single : ∀ (a b : G.C.Mu) (s : G.State), s.corrupt = [c] → s.votes = [⟨⟨sid, Q', a⟩, j, [true]⟩, ⟨⟨sid, Q, b⟩, i, [false]⟩] →
    G.singleUse s = decide (a = b)

/-- What the two votes leave behind. -/
def After (H : Query → G.C.Ans) (pk : PK G.C.P) (s : G.State) : Prop :=
  G.singleUse s = decide (val H (G.C.digest pk [true]) = val H (G.C.digest pk [false])) ∧ G.timesSigned s [] = 0

theorem after (X : Scene G) {H pk} {s : G.State} (hc : s.corrupt = [X.c]) (hs : s.signed = [])
    (hv : s.votes = [⟨⟨X.sid, X.Q', val H (G.C.digest pk [true])⟩, X.j, [true]⟩, ⟨⟨X.sid, X.Q, val H (G.C.digest pk [false])⟩, X.i, [false]⟩]) :
    After H pk s := ⟨X.single _ _ s hc hv, by simp [Group.timesSigned, Group.complete, hv, hs]⟩

def scene (C : Ctx) (r : Bool) : Scene ⟨C, 3, 2, 1, r⟩ where
  sid := ⟨[], #v[(1 : Fin 3), (2 : Fin 3)], [(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]⟩
  c := (0 : Fin 3)
  i := (1 : Fin 3)
  j := if r then (2 : Fin 3) else (1 : Fin 3)
  Q := #v[true, true, false]
  Q' := if r then #v[true, false, true] else #v[true, true, false]
  wf := rfl
  first o := by
    rcases o with ⟨_ | _ | _, h⟩
    · exact (by decide : (1 : Fin 3) ∉ [0])
    · exact (by decide : (2 : Fin 3) ∉ [0])
    · exact absurd h (by simp)
  hi := ⟨(by decide : (1 : Fin 3) ∉ [0]), rfl, rfl⟩
  hj := by cases r; exact ⟨(by decide : (1 : Fin 3) ∉ [0]), rfl, rfl⟩; exact ⟨(by decide : (2 : Fin 3) ∉ [0]), rfl, rfl⟩
  new h := by cases h; exact (by decide : (1 : Fin 3) ≠ 2)
  single a b s hc hv := by
    have e1 : Group.members ⟨C, 3, 2, 1, r⟩ #v[true, true, false] = [0, 1] := rfl
    have e2 : Group.members ⟨C, 3, 2, 1, r⟩ #v[true, false, true] = [0, 2] := rfl
    cases r <;> by_cases h : a = b <;> simp [Group.singleUse, Group.complete, hv, hc, e1, e2, h]

/-! ## The adaptive game -/

section
variable {G : Group} {H : Query → G.C.Ans} {k pk keys share} {s : G.State} {sd : G.Sid}

theorem pre_step (hI : Interp G) (ξ x) (hs : sd ∉ s.seen) (wf : sd.wellFormed = true) (hh : ∀ o : G.Slot, sd.first[o] ∉ s.corrupt) (a b) :
    All (fun o => (o.2.sessions.lookup sd).isSome ∧ o.2.corrupt = s.corrupt ∧ o.2.votes = s.votes ∧ o.2.signed = s.signed)
      (under H (G.oracles k pk (G.shareOf #v[⟨k⟩, ξ, ξ ^ 3 + ξ * ⟨k⟩] x) keys (.presign sd a b) s)) := by
  have h0 (ω : G.K) : ω * (ξ ^ 3 + ξ * ⟨k⟩ + ξ ^ 3 + ξ * ⟨k⟩) = 0 := by rw [GF.add_assoc, GF.add_self, GF.mul_zero]
  simp only [under, Group.oracles, hs, wf, not_true_eq_false, or_self, ite_false, hh,
    interpolate_eq hI _ _ (of_decide_eq_true wf).1, bind_eq, pure_eq, lift_bind]
  refine Once.all_then fun κ => Once.all_then fun ct => Once.all_then fun ω => ?_
  rw [ite_eq_right (by exact fun h => h (h0 ω))]
  simp only [lift_bind, lift_pure]
  exact Once.all_then fun _ => Once.all_then fun _ => Once.all_then fun _ => all_pure.2 ⟨by simp, rfl, rfl, rfl⟩

theorem vote_step {i Q msg} (hs : (s.sessions.lookup sd).isSome) (hc : i ∉ s.corrupt) (hi : Q[i] = true) (hQ : G.isQuorum sd Q = true)
    (hv : G.records = true → ∀ v ∈ s.votes, v.party ≠ i) :
    All (fun o => o.2.sessions = s.sessions ∧ o.2.corrupt = s.corrupt ∧ o.2.signed = s.signed ∧
        o.2.votes = ⟨⟨sd, Q, val H (G.C.digest pk msg)⟩, i, msg⟩ :: s.votes)
      (under H (G.oracles k pk share keys (.round1 sd i Q msg) s)) := by
  obtain ⟨⟨pre, coins⟩, e⟩ := Option.isSome_iff_exists.1 hs
  simp only [under, Group.oracles, e, hc, hi, hQ, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq, lift_bind]
  refine all_bind.2 (all_pure.2 ?_)
  rw [ite_eq_right (by
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact fun ⟨h, v, a, _, b, _⟩ => hv h v a b)]
  simp only [lift_bind, lift_pure]
  exact Once.all_then fun _ => all_pure.2 ⟨rfl, rfl, rfl, rfl⟩
end


def votes (X : Scene G) : Prog G.Api Unit :=
  .query (.corrupt X.c) fun _ => .query (.presign X.sid default (.replicate _ ⟨default, default, 0, default⟩)) fun _ =>
  .query (.round1 X.sid X.i X.Q [false]) fun _ => .query (.round1 X.sid X.j X.Q' [true]) fun _ => .pure ()

theorem votes_after (X : Scene G) (hf : 0 < G.f) (hI : Interp G) (H k pk ξ x keys) : All (fun o => After H pk o.2)
    (under H ((votes X).simulate (G.oracles k pk (G.shareOf #v[⟨k⟩, ξ, ξ ^ 3 + ξ * ⟨k⟩] x) keys) {})) := by
  simp only [votes, under, simulate_query, simulate_pure, lift_bind, lift_pure]
  rw [Group.oracles, ite_eq_right (by simp; omega)]
  refine all_bind.2 (all_pure.2 ?_)
  refine (pre_step (s := { corrupt := [X.c] }) hI ξ x List.not_mem_nil X.wf X.first _ _).bind fun a ⟨a1, a2, a3, a4⟩ => ?_
  refine (vote_step a1 (a2 ▸ X.hi.1) X.hi.2.1 X.hi.2.2 (by simp [a3])).bind fun b ⟨b1, b2, b3, b4⟩ => ?_
  refine (vote_step (b1 ▸ a1) (by rw [b2, a2]; exact X.hj.1) X.hj.2.1 X.hj.2.2 (by simpa [b4, a3] using X.new)).bind fun c ⟨_, c2, c3, c4⟩ => ?_
  exact all_pure.2 (after X (c2.trans (b2.trans a2)) (c3.trans (b3.trans a4)) (by rw [c4, b4, a3]))

noncomputable def reuse (X : Scene G) : G.Forger := fun pk =>
  (votes X).bind fun _ => (locally G (keySearch G.C pk)).bind fun σ => .pure ([], [σ])

theorem play_reuse (X : Scene G) (hf : 0 < G.f) (hI : Interp G) (H) (strong) (u : Bool → Bool) :
    probWith H ((G.play (reuse X)).bind fun o => (mapList (G.C.verifyBits' o.1 o.2.1.1) o.2.1.2).bind fun oks =>
        .pure (G.wins (u (G.singleUse o.2.2)) strong o.2.2 o.2.1.1 o.2.1.2 oks)) =
      ex H G.C.keyGen fun kp => ex H (keySearch G.C kp.2) fun σ => ex H (G.C.verifyBits' kp.2 [] σ) fun b =>
        ind ((u (decide (val H (G.C.digest kp.2 [true]) = val H (G.C.digest kp.2 [false]))) && b) = true) := by
  simp only [probWith_eq, Group.play, reuse, bind_eq, pure_eq, ex_bind, ex_pure, simulate_bind, simulate_locally, simulate_pure, mapList]
  refine congrArg _ (funext fun kp => Static.Sanity.dice_ex (dice_deal _) fun share ⟨ξ, x, e⟩ =>
    Static.Sanity.dice_ex (noQ_keys _ _ _) fun keys _ => ?_)
  subst e
  refine ex_on (votes_after X hf hI H _ _ ξ x keys) fun o ho => ?_
  simp only [wins_one ho.2, ho.1]

theorem reuse_passes (X : Scene G) {ok} (h : ok X.sid X.Q = true) (h' : ok X.sid X.Q' = true) (pk) :
    (reuse X pk).lift (G.callers ok) = reuse X pk := by
  simp only [reuse, votes, locally, lift_bind, lift_query, lift_pure, lift_lift, Group.callers, h, h', ite_true]
  rfl

theorem adaptive (X : Scene G) (hf : 0 < G.f) (hI : Interp G) (h : Fine G.C ((1 / 2) ^ 4096)) (strong) :
    Apart G.C (G.forges strong (reuse X)) (G.game strong (reuse X)) :=
  finish h fun H u e => by
    rw [← play_reuse X hf hI H strong u]
    rcases e with rfl | rfl
    · rw [ite_eq_left rfl]; simp only [Group.forges, bind_eq, pure_eq]
    · rw [ite_eq_right (by decide)]; simp only [Group.game, bind_eq, pure_eq, id]

/-! ## The static game -/
open Static.Sanity (Sure Mean sure_bind sure_pure sure_all sure_digest)

theorem sure_mono {α H F K} {P Q : α → Prop} {p : Prog (Static.PrfSig G) α} (h : Sure H F K P p) (e : ∀ a, P a → Q a) : Sure H F K Q p := by
  induction p with
  | pure a => exact e a h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ h

def votesS (X : Scene G) : Prog (Static.Api G) Unit :=
  .query (.check X.sid.first default) fun _ => .query (.presign 0 X.sid (.replicate _ ⟨default, default, 0, default⟩)) fun _ =>
  .query (.round1 X.sid X.i X.Q [false] default) fun _ => .query (.round1 X.sid X.j X.Q' [true] default) fun _ => .pure ()

theorem votesS_after (X : Scene G) {E : Static.Setup G} (hc : E.corrupt = [X.c]) (hI : Interp G) (H F K k pk lbl ξ x) :
    Sure H F K (fun o => After H pk { corrupt := E.corrupt, sessions := o.2.sessions, votes := o.2.votes, signed := o.2.signed })
      ((votesS X).simulate (Static.oracles E k pk lbl (G.shareOf #v[⟨k⟩, ξ, ξ ^ 3 + ξ * ⟨k⟩] x)) {}) := by
  have hn := (of_decide_eq_true X.wf).1
  have h0 (ω : G.K) : ω * (ξ ^ 3 + ξ * ⟨k⟩ + ξ ^ 3 + ξ * ⟨k⟩) = 0 := by rw [GF.add_assoc, GF.add_self, GF.mul_zero]
  rw [votesS, simulate_query]
  simp only [Static.oracles, hn, hc, X.first, not_true_eq_false, ite_false, interpolate_eq hI _ _ hn, bind_eq, pure_eq, bind_assoc', pure_bind', sure_bind]
  refine sure_all fun ω => ?_
  rw [ite_eq_left (by exact h0 ω), simulate_query]
  simp only [Static.oracles, X.wf, List.lookup_nil, Option.isSome_none, Bool.false_eq_true, not_true_eq_false, or_self, ite_false,
    List.nil_append, List.getD_cons_zero, bind_eq, pure_eq, sure_bind, sure_pure]
  refine sure_all fun pre => sure_all fun coins => sure_all fun _ => sure_all fun _ => sure_all fun _ => ?_
  rw [simulate_query]
  simp only [Static.oracles, List.lookup_cons_self, hc, X.hi.1, X.hi.2.1, X.hi.2.2, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq, sure_bind,
    sure_digest, List.any_nil, Bool.and_false, Bool.false_eq_true, sure_pure]
  refine sure_all fun _ => ?_
  rw [simulate_query]
  simp only [Static.oracles, List.lookup_cons_self, hc, X.hj.1, X.hj.2.1, X.hj.2.2, not_true_eq_false, or_self, ite_false, bind_eq, pure_eq, sure_bind,
    sure_digest]
  rw [ite_eq_right (by
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.mem_singleton]
    rintro ⟨h, v, rfl, _, b, _⟩; exact X.new h b)]
  simp only [sure_bind, sure_pure, simulate_pure]
  exact sure_all fun _ => after X rfl rfl rfl

noncomputable def reuseS (X : Scene G) : Static.Forger G := fun pk _ =>
  (Static.Sanity.locally (keySearch G.C pk)).bind fun σ => (votesS X).bind fun _ => .pure ([], [σ])

theorem play_reuseS (X : Scene G) {E : Static.Setup G} (hc : E.corrupt = [X.c]) (hI : Interp G) (H F strong) (u : Bool → Bool) :
    Mean H F (fun o => ex H (mapList (G.C.verifyBits' o.1 o.2.1.1) o.2.1.2) fun oks =>
        ind (G.wins (u (G.singleUse o.2.2)) strong o.2.2 o.2.1.1 o.2.1.2 oks = true))
      (ex H G.C.keyGen fun kp => ex H (keySearch G.C kp.2) fun σ => ex H (G.C.verifyBits' kp.2 [] σ) fun b =>
        ind ((u (decide (val H (G.C.digest kp.2 [true]) = val H (G.C.digest kp.2 [false]))) && b) = true))
      (Static.play E (reuseS X)) := by
  simp only [Static.play, reuseS, bind_eq, pure_eq, simulate_bind, Static.Sanity.simulate_locally, simulate_pure, bind_assoc', pure_bind']
  rw [show G.C.keyGen (S := Static.PrfSig G) = Static.hashing G.C.keyGen from rfl]
  refine Mean.hashing fun kp => ?_
  rw [← expect_const (under H (G.C.label kp.2)) (ex H _ _)]
  refine Mean.hashing (p := G.C.label kp.2) fun lbl => Mean.dice (dice_deal _) fun share ⟨ξ, x, e⟩ => Mean.hashing fun σ => Mean.of_sure fun K => ?_
  subst e
  refine sure_bind.2 (sure_mono (votesS_after X hc hI H F K _ _ lbl ξ x) fun o ho => sure_pure.2 ?_)
  simp only [mapList, ex_bind, ex_pure, wins_one ho.2, ho.1]

theorem reuseS_passes (X : Scene G) {ok} (h : ok X.sid X.Q = true) (h' : ok X.sid X.Q' = true) (pk sh) :
    (reuseS X pk sh).lift (Static.callers ok) = reuseS X pk sh := by
  simp only [reuseS, votesS, Static.Sanity.locally, lift_bind, lift_query, lift_pure, lift_lift, Static.callers, h, h', ite_true]
  rfl

theorem static (X : Scene G) {E : Static.Setup G} (hc : E.corrupt = [X.c]) (hI : Interp G) (h : Fine G.C ((1 / 2) ^ 4096)) (F strong) :
    Apart G.C (Static.forges E F strong (reuseS X)) (Static.game E F strong (reuseS X)) :=
  finish h fun H u e => by
    rw [← play_reuseS X hc hI H F strong u []]
    rcases e with rfl | rfl
    · rw [ite_eq_left rfl]; simp only [probWith_eq, Static.forges, Static.withPrf, bind_eq, pure_eq, ex_bind, ex_pure]
    · rw [ite_eq_right (by decide)]
      simp only [probWith_eq, Static.game, Static.experiment, Static.withPrf, bind_eq, pure_eq, simulate_bind, simulate_pure,
        Static.Rules.sim_real, ex_bind, ex_pure, id]

theorem rulesNeeded : RulesNeeded := fun s T b hT strong r => by
  have h := Quantum.Sanity.fine s T b hT
  have hI : Interp ⟨faest s T b, 3, 2, 1, r⟩ := interp h.ok (Nat.le_succ 1) (by show 3 < 2 ^ s.params.lam; clear h hT T; cases s <;> decide)
  generalize faest s T b = C at *
  intro G ok
  have a : ok (scene C r).sid (scene C r).Q = true := rfl
  have a' : ok (scene C r).sid (scene C r).Q' = true := by cases r <;> rfl
  refine ⟨⟨reuse (scene C r), ?_⟩, fun E F hc => ⟨reuseS (scene C r), ?_⟩⟩
  · intro B
    rw [show B = reuse (scene C r) from funext (reuse_passes (scene C r) a a')]
    exact adaptive (scene C r) Nat.one_pos hI h strong
  · intro B
    rw [show B = reuseS (scene C r) from funext fun pk => funext (reuseS_passes (scene C r) a a' pk)]
    exact static (scene C r) hc hI h F strong

theorem qForgesExtends : QForgesExtends := fun G E F strong A => by
  simp only [Static.quantumForges, Static.qWithPrf, Static.quantumPlay, Static.forges, Static.withPrf, Static.play, QProg.simulate_bind,
    QProg.simulate_ofProg, QProg.ofProg_bind, bind_eq, pure_eq, simulate_bind, simulate_pure, QProg.ofProg_pure, QProg.simulate]

end Faest.Rules
