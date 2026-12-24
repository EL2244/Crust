import Potluck.Quantum.SanityWin
import Potluck.Quantum.Resources
import Potluck.Threshold.Exec
/-! The games and the budgets on forgers that only hash. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {S S' T : Sig} {m d : Nat} {α σ : Type}

theorem prob_congr {p q : QProg (RO m) m d Bool} (h : ∀ H, p.run H (qinit d) b2r = q.run H (qinit d) b2r) : probQROM p = probQROM q := by
  obtain ⟨L, _, _, a, b⟩ := exists_list p q 0
  rw [probQROM_eq a, probQROM_eq b]
  exact Es_congr h

theorem forward {g : (q : T.Q) → Prog S (T.R q)} {g' : (q : T.Q) → Prog S' (T.R q)} {h : Prog.Handler S S' σ} {s : σ}
    (e : ∀ q, (g q).simulate h s = (g' q).bind fun a => .pure (a, s)) (p : QProg T m d α) :
    (p.lift g).simulate h (fun _ _ => none) s = (p.lift g').bind fun a => .pure (a, s) := by
  induction p with
  | query q k ih =>
    simp only [QProg.lift, QProg.simulate_bind, QProg.simulate_ofProg, e, QProg.ofProg_bind, QProg.bind_assoc, QProg.ofProg_pure, QProg.pure_bind, ih]
  | _ => simp only [QProg.lift, QProg.simulate, QProg.bind, Option.getD_none, *]

theorem lift_self (p : QProg S m d α) : p.lift ask = p := by
  induction p with
  | query q k ih => exact congrArg (QProg.query q) (funext ih)
  | _ => simp only [QProg.lift, *]

theorem verdict' {G : Group} (cs strong msg b σ) : G.wins (G.singleUse { corrupt := cs }) strong { corrupt := cs } msg [σ] [b] = b := by
  simp [Group.wins, Group.timesSigned, Group.singleUse, Group.complete]

theorem hashingForgers : HashingForgers := fun G strong d p q => by
  intro plain counted inside listed
  refine ⟨⟨prob_congr fun H => ?_, fun h pk => ⟨fun t => ?_, ?_, ?_⟩⟩, ⟨prob_congr fun H => ?_, fun h pk => ⟨fun t => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
    fun E F => prob_congr fun H => ?_, fun h pk _ => ⟨fun t => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have e (k pk) := forward (m := G.C.P.M) (T := G.C.O) (g := fun x => ask (S := G.C.PreSig) (.ro x)) (g' := ask) (h := G.C.preOracles k pk) (s := {})
      (fun _ => rfl) (p pk)
    simp only [Ctx.qPreGame, inside, e, lift_self, QProg.bind_assoc, QProg.pure_bind, bind_eq, pure_eq, isFresh_nil, Bool.and_true, bind_pure']
  · exact (h pk t).lift fun x => atMost_ask (S := G.C.PreSig) (p := PreQ.isRO t) (.ro x)
  · exact Res.lift_none (fun x => atMost_ask (S := G.C.PreSig) (.ro x)) _
  · exact Res.lift_none (fun x => atMost_ask (S := G.C.PreSig) (.ro x)) _
  · have e (k pk sh ks) := forward (m := G.C.P.M) (T := G.C.O) (g := fun x => ask (S := G.Api) (.ro x)) (g' := ask) (h := G.oracles k pk sh ks) (s := {})
      (fun _ => rfl) (p pk)
    simp only [Group.quantumGame, Group.quantumPlay, listed, inside, QProg.simulate_bind, e, lift_self, QProg.bind_assoc, QProg.pure_bind, QProg.simulate,
      bind_eq, pure_eq, mapList, bind_assoc', pure_bind', verdict', bind_pure', QProg.run, runK_ofProg_bind, Prog.ev_const]
  · exact ((h pk t).lift fun x => atMost_ask (S := G.Api) (p := Group.Call.isRO t) (.ro x)).map _
  iterate 5 exact (Res.lift_none (fun x => atMost_ask (S := G.Api) (.ro x)) _).map _
  · have e (k pk lbl sh) := forward (m := G.C.P.M) (T := G.C.O) (g := fun x => ask (S := Static.Api G) (.ro x)) (g' := fun x => ask (S := Static.PrfSig G) (.ro x))
      (h := Static.oracles E k pk lbl sh) (s := {}) (fun _ => rfl) (p pk)
    have e' (pk s) := forward (m := G.C.P.M) (T := G.C.O) (g := fun x => ask (S := Static.PrfSig G) (.ro x)) (g' := ask)
      (h := Static.realPrf F) (s := s) (fun _ => rfl) (p pk)
    have e2 : ∀ s, simulate (S := Static.PrfSig G) (S' := G.C.O) (Static.realPrf F) G.C.keyGen s = G.C.keyGen.bind fun a => .pure (a, s) := fun _ => rfl
    have e3 : ∀ k s, simulate (S := Static.PrfSig G) (S' := G.C.O) (Static.realPrf F) (G.deal k) s = (G.deal k).bind fun a => .pure (a, s) := fun _ _ => by
      simp only [Group.deal, bind_eq, pure_eq, simulate_bind, simulate_pure, (Thr.samples_random _).simulate,
        (((Thr.samples_random _).vec _).vec _).simulate, bind_assoc', pure_bind']
    simp only [Static.quantumGame, Static.qWithPrf, Static.quantumExperiment, Static.quantumPlay, listed, inside, QProg.simulate_bind, e, e', e2, e3,
      lift_self, QProg.simulate_ofProg, QProg.bind_assoc, QProg.pure_bind, QProg.simulate, hashing_real, simulate_bind, simulate_pure,
      bind_eq, pure_eq, mapList, bind_assoc', pure_bind', verdict', QProg.run, runK_ofProg_bind, Prog.ev_bind, Prog.ev_pure, Prog.ev_const]
    simp only [← QProg.ofProg_pure, ext_ofProg_bind, bind_assoc', pure_bind', bind_pure']
  · exact ((h pk t).lift fun x => atMost_ask (S := Static.Api G) (p := Static.Call.isRO t) (.ro x)).map _
  iterate 5 exact (Res.lift_none (fun x => atMost_ask (S := Static.Api G) (.ro x)) _).map _

end Faest.Quantum.Sanity
