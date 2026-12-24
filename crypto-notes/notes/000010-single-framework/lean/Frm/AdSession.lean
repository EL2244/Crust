import Frm.AdServe
import Frm.AdAdmit
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)

variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (m : In)

abbrev TS (X Y In HX HY α : Type) := GP (Fin 3) (Pub (Fin 3) Y) In HX HY
  (((Fin 3 × Act Nat In) ⊕ Fin 3) ⊕ (NQ (Fin 3) (Lab Nat In) X (Y × X) (SA (Fin 3)) ⊕ HX))
  ((Unit ⊕ Option (Late.Phs (Fin 3) (Pub (Fin 3) Y) In Nat X (Y × X))) ⊕ (ND (Fin 3) (Y × X) (Option Y) ⊕ HY)) α
def toSrc (q : SA (Fin 3)) : TS X Y In HX HY (Option Y) := .ask (.inr (.inr (.inl (.inl (.inr q))))) fun a => match a with
  | .inr (.inr (.inl (.inl (.inr y)))) => .ret y | _ => Prog.fail
def wake (i : Fin 3) (q : Act Nat In) : TS X Y In HX HY Unit := .ask (.inr (.inl (.inl (i, q)))) fun _ => .ret ()
def dlv (i : Fin 3) (k : Nat) (G : List Nat) (f : (Nat → X) → Y × X) : TS X Y In HX HY (Y × X) :=
  .ask (.inr (.inr (.inl (.inl (.inl (i, ⟨(0, m, k), [0, 1, 2], G, f⟩)))))) fun a => match a with
    | .inr (.inr (.inl (.inl (.inl (some v))))) => .ret v | _ => Prog.fail
/-- Party i gets the key and the slot, approves m and begins. -/
def enter (i : Fin 3) : TS X Y In HX HY Unit :=
  (toSrc (.give i)).bind fun _ => (toSrc (.hand 0 i)).bind fun _ => (toSrc (.hand 1 i)).bind fun _ =>
    .ask (.inl (.inl (.approve (i, m, none)))) fun _ => wake i (.begin 0 m)
/-- A value is delivered to the parties 0 and 1, and both go on. -/
def round (k : Nat) (G : List Nat) (f : (Nat → X) → Y × X) : TS X Y In HX HY (Y × X) :=
  (dlv m 0 k G f).bind fun _ => (dlv m 1 k G f).bind fun v => (wake 0 (.next 0 m)).bind fun _ => (wake 1 (.next 0 m)).map fun _ => v
/-- All three parties begin. Party 2 is corrupted after the echo, and the result is the verdict of the verifier on the opened values. -/
noncomputable def seededRun : TS X Y In HX HY Bool :=
  (toSrc .pub).bind fun y => (toSrc (.new 0 [0, 1, 2])).bind fun r => (toSrc (.new 1 [0, 1, 2])).bind fun _ =>
  (enter m 0).bind fun _ => (enter m 1).bind fun _ => (enter m 2).bind fun _ => (round m 0 [] fun _ => (0, 0)).bind fun _ =>
  .ask (.inl (.inr 2)) fun _ => (round m 1 [0, 1, 2] fun v => (0, v 2)).bind fun d => match y, r with
    | some y, some r => .ask (.inr (.inr (.inr (S.enc y (r + S.φ d.2) m)))) fun a => match a with
      | .inr (.inr (.inr h)) => (round m 2 [0, 1, 2] fun v => (0, v 1 + v 2 + smul (S.chal h) (v 0))).bind fun z =>
          hashA (S.vf (Pt := Fin 3) (.key y) m (r + S.φ d.2, z.2))
      | _ => Prog.fail
    | _, _ => Prog.fail
set_option maxHeartbeats 1600000 in
theorem seeded_box {B : BoxPar (Fin 3) X (Y × X)} (hQ : B.Q [0, 1, 2]) (h0 : B.adm [] fun _ => (0, 0)) (h1 : B.adm [0, 1, 2] fun v => (0, v 2))
    (h2 : ∀ c : K, B.adm [0, 1, 2] fun v => (0, v 1 + v 2 + smul c (v 0))) {ok : List (Fin 3) → Prop} (hok : ok [0, 1, 2]) {uY : List HY}
    (hY : uY ≠ []) (hg : S.gen.mass = 1) (hX : S.uX ≠ []) :
    ((seededRun S m).out (schemeA (seeded S) ok uY ((sched _ _ X _ _ _).on (boxA (·.length ≤ 1) B (src S even 2)))).sys).Pr id = 1 := by
  have mX := mass_unif hX
  have mY := mass_unif hY
  have add : ∀ a b, S.φ (a + b) = S.φ a + S.φ b := fun a b => by simpa only [Mod.one_smul] using S.lin a b 1
  unfold mass at hg mX mY
  simp [seededRun, toSrc, wake, dlv, enter, round, hashA, Sigma.vf, Pr, schemeA, runA, boxA, Fam.dyn, up, par, sched, found,
    pol, mem, call, Prog.out, Res.sys, Proto.on, Simu.on, Res.par, oracle, run, party, box, wrap, Prog.run, Prog.map, Prog.bind, src, seeded,
    shown, even, iid, lazy, Skel.look, infos, Frm.opn, advance, inR, HP.prog, read1, readAll, Prg.name, put, Approved, Cache.keep, Cache.val,
    BSt.Asked, Dist.map, hQ, h0, h1, h2, hok, S.lin, add, hg, mX, mY]

/-- **A session of Schnorr signing with a seed on an ordinary dealer completes.** Three parties hold shares of degree 1, one is corrupted after
the echo, and behind the network relay the opened values are a signature that the verifier accepts, with probability 1. -/
theorem seeded_session {K : Type} [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) {pt inv : Fin 3 → K} {xs bs : List X}
    (h : Setup K pt inv xs bs) {ok : List (Fin 3) → Prop} (hok : ok [0, 1, 2]) {uY : List HY} (hY : uY ≠ []) (hg : S.gen.mass = 1)
    (hX : S.uX ≠ []) :
    1 ≤ Ev.pr (schemeA (seeded S) ok uY ((relay (shamir X (Y × X) pt inv 1 3) _ _ _).on (plain (shamir X (Y × X) pt inv 1 3)
      (fieldBox K 1 3 (·.1 = 0) 0) (uniform xs pt 1 3) (src S even 2) (sigVal (K := K))))) (seededRun S m) := by
  have a := seeded_admitted (Pt := Fin 3) S 1 3
  have lt : ∀ g ∈ [0, 1, 2], g < 3 := by decide
  have k := scheme_serves (src S even 2) (seeded S) ok uY (shamir_ok (d := 1) (m := 3) (B := fieldBox K 1 3 (fun p : Y × X => p.1 = 0) 0)
    h.hu h.hd (fun _ _ a => a.1) fun _ q => q) (uniform_fair h.hn h.hx) (uniform_mass (List.ne_nil_of_mem (h.hx 0)) 1)
    (sigSrc_fixed S even 2) _ (seededRun S m) _ Ev.test_id
  rw [Rat.add_zero] at k
  refine Rat.le_trans (le_of_eq' (seeded_box S m (B := fieldBox K 1 3 (fun p : Y × X => p.1 = 0) 0) ⟨by decide, by decide⟩ a.1 (a.2 0 [.key 0, .key 0, .key 0] m [] _ rfl lt)
    (fun c => ⟨⟨⟨fun u w r => Prod.ext (add_s0 r 0).symm ?_, fun u w e => by rw [e 0 (by simp), e 1 (by simp), e 2 (by simp)]⟩, lt⟩,
      fun _ => rfl⟩) hok hY hg hX).symm) k
  have := mix (u 1) (w 1) (u 2) (w 2) r 1
  simp only [Mod.one_smul] at this
  exact (congrArg (· + _) this).trans (mix ..)

end Frm.Ad.Eng
