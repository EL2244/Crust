import Potluck.Static.Count
import Potluck.Static.Votes
import Potluck.Threshold.Assemble
/-! The three hops give the bound for the static game. -/
namespace Faest.Static.Glue
open Prog hiding pure bind
open Thr (ex val under ex_bind ex_pure probWith_eq WinsMid)
open Thr.Asm (Coll Forges Picks ex_keyGen ex_deal simulate_deal ex_digest ex_verify expect_le_add)
variable {G : Group} (E : Setup G) {α : Type} (H : Query → G.C.Ans)

theorem sim_hashing (p : Prog G.C.O α) (s : Outputs G) :
    (hashing p).simulate idealPrf s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Prog.query q) (funext ih)

theorem sim_keyGen {S S' : Sig} {σ : Type} (h : Handler S S' σ) (s) :
    (G.C.keyGen).simulate h s = G.C.keyGen.bind fun a => .pure (a, s) := rfl

theorem ex_label (pk f) : ex H (G.C.label pk) f = f (val H (G.C.label pk)) := rfl

def view (s : State G) : G.State := { corrupt := E.corrupt, sessions := s.sessions, votes := s.votes, signed := s.signed }

/-- The experiment with random functions for the PRF, and payoff `F`. -/
def real (A : Forger G) (F : PK G.C.P → Bits × List Bits → G.State → Rat) : Rat :=
  (G.C.keyGen (S := Sig.empty)).expect fun kp => (G.deal (S := Sig.empty) ⟨kp.1⟩).expect fun sh =>
    ex H (withRandom ((A kp.2 (E.leak sh)).simulate (oracles E kp.1 kp.2 (val H (G.C.label kp.2)) sh) {}))
      fun r => F kp.2 r.1 (view E r.2)

def ideal (A : Forger G) (F : PK G.C.P → Bits × List Bits → G.C.Signed → Rat) : Rat :=
  (G.C.keyGen (S := Sig.empty)).expect fun kp => (G.deal (S := Sig.empty) 0).expect fun sh =>
    ex H ((((A kp.2 (E.leak sh)).simulate (outer E kp.2 sh) {}).simulate (inner E kp.2) {}).simulate (G.C.preOracles kp.1 kp.2) {})
      fun r => F kp.2 r.1.1.1 r.2.signed

theorem ex_play (A : Forger G) (f) : ex H (withRandom (play E A)) f = real E H A fun pk o s => f (pk, o, s) := by
  simp only [real, withRandom, play, bind_eq, pure_eq, simulate_bind, simulate_pure, sim_keyGen, sim_hashing, simulate_deal,
    ex_bind, ex_pure, ex_keyGen, ex_deal, ex_label, view]

theorem game_eq (strong) (A : Forger G) : probWith H (withRandom (experiment E strong A)) =
    real E H A fun pk o s => ind (G.singleUse s = true ∧ Forges H strong pk o s) := by
  refine Eq.trans ?_ (ex_play E H A fun r => ind (G.singleUse r.2.2 = true ∧ Forges H strong r.1 r.2.1 r.2.2))
  have hm (pk msg l f) := Thr.Asm.ex_mapList H (Thr.Asm.noCoin_verify G.C pk msg) l f
  simp only [probWith_eq, withRandom, experiment, bind_eq, pure_eq, simulate_bind, simulate_pure, sim_hashing, ex_bind, ex_pure,
    hm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, id,
    Forges, and_assoc]

theorem reduction_eq (strong) (A : Forger G) : probWith H (G.C.preGame strong (reduction E A)) =
    ideal E H A fun pk o L => ind (Picks H strong pk o L) := by
  have hr (k pk) (B : Prog G.C.PreSig (((Bits × List Bits) × Outer G) × Inner G)) (F) := Thr.Asm.record_eq H k pk B {} F
  dsimp only at hr
  simp only [probWith_eq, Ctx.preGame, reduction, bind_eq, pure_eq, simulate_bind, simulate_pure, simulate_deal,
    ex_bind, ex_pure, ex_keyGen, ex_deal, ex_verify, hr, Bool.and_eq_true, ideal, Thr.Asm.pick, Picks]

theorem hops (h1 : KeyHop E) (h2 : OuterHop E) (h3 : InnerHop E) {A : Forger G} {q} (hA : Bounded A q)
    (W : PK G.C.P → Bits × List Bits → G.C.Signed → Prop) :
    real E H A (fun pk o s => ind (WinsMid pk H ⟨s.corrupt, s.sessions, s.signed⟩ s.votes (W pk o))) ≤
      ideal E H A (fun pk o L => ind (W pk o L)) + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam := by
  refine expect_le_add _ fun kp => ?_
  have e (a b : Nat) (N : Rat) : ((3 * a + b : Nat) : Rat) / N = b / N + 3 * a / N := by
    clear h1 h2 h3 hA
    simp only [Rat.natCast_mul, Rat.natCast_add]; grind
  refine Rat.le_trans (h1 H kp.1 kp.2 _ (A kp.2) _ (fun l => (hA kp.2 l).2.2.1) _ (fun _ => ind_nonneg _) fun _ => ind_le_one _) ?_
  rw [e, ← Rat.add_assoc, Rat.add_le_add_right]
  refine expect_le_add _ fun sh => ?_
  have a := h2 H kp.1 kp.2 (val H (G.C.label kp.2)) sh (A kp.2 (E.leak sh)) (W kp.2)
  have b := h3 H kp.1 kp.2 _ _ (Cnt.redeems E (hA kp.2 (E.leak sh)).2.2.2.2.2 kp.2 sh) fun o => W kp.2 o.1
  exact Rat.le_trans a b

/-- Answer the hash calls and leave the PRF open. -/
def fixHash : (q : (PrfSig G).Q) → Prog (PrfSig G) ((PrfSig G).R q)
  | .ro q => .pure (H q)
  | q => ask (S := PrfSig G) q

theorem all_random {P : α → Prop} {p : Prog (PrfSig G) α} (h : All P (p.lift (fixHash H))) : All P (under H (withRandom p)) := by
  simp only [withRandom, under, bind_eq, pure_eq, lift_bind, lift_pure, all_bind, all_pure]
  generalize (([], []) : Outputs G) = s
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) s
  | query q k ih =>
    cases q with
    | ro q => exact ih (H q) h s
    | _ => rw [simulate_query, lift_bind]; exact Thr.Asm.skip fun r => ih r.1 (h r.1) r.2

theorem coll_le (A : Forger G) :
    real E H A (fun pk o s => ind (Coll H pk o.1 s)) ≤ probWith H (G.C.collisionGame (collisionFinder E A)) := by
  have hd (pk m) : G.C.hash .H20 (G.C.z0 pk m) (2 * G.C.P.lam) = G.C.digest pk m := rfl
  simp only [probWith_eq, Ctx.collisionGame, collisionFinder, bind_eq, pure_eq, ex_bind, ex_pure, ex_play, hd, ex_digest]
  refine expect_mono _ fun kp => expect_mono _ fun sh => expect_mono_on (all_random H
    (Votes.inv_run E (D := fun msg mu => mu = val H (G.C.digest kp.2 msg)) (pk := kp.2) (fixHash H)
      (fun msg => show val H (G.C.digest kp.2 msg) = _ from rfl) _)) fun r hr => ind_mono ?_
  rintro ⟨e, he, hc⟩
  generalize hf : List.find? _ _ = x
  cases x with
  | none => exact absurd (decide_eq_true hc) (List.find?_eq_none.1 hf e he)
  | some x =>
    have h1 := List.find?_some hf
    rw [decide_eq_true_eq, (hr.valid x (List.mem_of_find?_eq_some hf)).2] at h1
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨fun h => h1.1 (List.append_cancel_left h).symm, h1.2.symm⟩

theorem chain {x a b d i c e : Rat} (h : a ≤ b + d) (h1 : b ≤ i + e) (h2 : d ≤ c) : x ≤ i + c + (x - a) + e := by grind

theorem game_le (h1 : KeyHop E) (h2 : OuterHop E) (h3 : InnerHop E) {A : Forger G} {q} (hA : Bounded A q) (F strong) :
    probWith H (game E F strong A) ≤ probWith H (G.C.preGame strong (reduction E A))
      + probWith H (G.C.collisionGame (collisionFinder E A)) + advPrf H F (experiment E strong A)
      + ((3 * q.check + q.round2 : Nat) : Rat) / 2 ^ G.C.P.lam := by
  rw [advPrf, game, game_eq, reduction_eq]
  refine chain ?_ (hops E H h1 h2 h3 hA (Picks H strong)) (coll_le E H A)
  simp only [real, ex, ← expect_add]
  exact expect_mono _ fun kp => expect_mono _ fun sh => expect_mono _ fun r =>
    Rat.le_trans (ind_mono fun hwin => Classical.or_iff_not_imp_right.2 fun hn =>
      Thr.Asm.winsMid H hwin.1 hn fun L => Thr.Asm.picks H strong _ _ _ L hwin.2) (ind_or_le _ _)

end Faest.Static.Glue
