import Potluck.Quantum.SanityRegister
import Potluck.Checks.Main
/-! Key search through the register wins the three games. -/
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Checks Ctx
variable {α : Type}

/-- Find a key by search, and sign the empty message. -/
noncomputable def keySearch (C : Ctx) (pk : PK C.P) : Prog C.O Bits :=
  (C.sign' (C.findKey pk) pk [] 0).bind fun o => .pure ((o.map Signature.toBits).getD [])

theorem keySearch_wins {C ε} (h : Fine C ε) :
    1 - ε ≤ probROM (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])) := by
  simp only [keySearch, probROM_eq, wp_bind, wp_pure]
  exact dice_keyGen.le_wp fun kp hk => (h.sign (findKey_valid hk) _ _).verify

theorem keySearch_count {C ε} (h : Fine C ε) (pk t) : (keySearch C pk).AtMost (S := C.O) (hasTag t) (2 ^ 32) :=
  (count_sign h.tau h.nmult _ _ _ _ _).map _

noncomputable def preSearch (C : Ctx) : C.QPreForger := ⟨2, fun pk => viaRegister ((keySearch C pk).bind fun s => .pure ([], s))⟩

theorem preSearch_prob (C : Ctx) (strong) : probQROM (C.qPreGame strong (preSearch C)) =
    probROM (C.keyGen.bind fun kp => (keySearch C kp.2).bind (C.verifyBits' kp.2 [])) := prob_eq_classical fun H => by
  simp only [Ctx.qPreGame, preSearch, QProg.run, runK_ofProg_bind, via_sim, Prog.ev_bind (p := C.keyGen)]
  refine congrArg _ (funext fun kp => ?_)
  refine (via_then H _ fun x : (Bits × Bits) × C.PreState => (C.verifyBits' kp.2 x.1.1 x.1.2).bind fun ok =>
    .pure (ok && C.isFresh strong x.2.signed x.1.1 x.1.2)).trans ?_
  simp only [bind_assoc', pure_bind', isFresh_nil, Bool.and_true, bind_pure']

theorem preSearch_bounded {C ε} (h : Fine C ε) : C.QPreBounded (preSearch C) (2 * C.P.M * 2 ^ 32) 0 0 := fun pk =>
  ⟨fun t => via_count ((keySearch_count h pk t).map _), via_silent _, via_silent _⟩

noncomputable def groupSearch (G : Group) : G.QuantumForger := ⟨2, fun pk => viaRegister ((keySearch G.C pk).bind fun s => .pure ([], [s]))⟩
noncomputable def staticSearch (G : Group) : Static.QuantumForger G := ⟨2, fun pk _ => viaRegister ((keySearch G.C pk).bind fun s => .pure ([], [s]))⟩

theorem groupSearch_prob (G : Group) (strong) : probQROM (G.quantumGame strong (groupSearch G)) =
    probROM (G.C.keyGen.bind fun kp => (keySearch G.C kp.2).bind (G.C.verifyBits' kp.2 [])) := prob_eq_classical fun H => by
  simp only [Group.quantumGame, Group.quantumPlay, groupSearch, QProg.run, runK_ofProg_bind, via_sim, Prog.ev_bind (p := G.C.keyGen),
    via_then, bind_assoc', pure_bind', bind_eq, pure_eq, mapList, verdict, bind_pure', Prog.ev_const]

theorem hashing_real {G : Group} (F : Static.Prf G) (p : Prog G.C.O α) (s) :
    (Static.hashing p).simulate (Static.realPrf F) s = p.bind fun a => .pure (a, s) :=
  simulate_lift_fwd (fun _ => rfl) p

theorem staticSearch_prob (G : Group) (E F strong) : probQROM (Static.quantumGame E F strong (staticSearch G)) =
    probROM (G.C.keyGen.bind fun kp => (keySearch G.C kp.2).bind (G.C.verifyBits' kp.2 [])) := prob_eq_classical fun H => by
  simp only [Static.quantumGame, Static.qWithPrf, Static.quantumExperiment, Static.quantumPlay, staticSearch, QProg.run, QProg.simulate_bind,
    QProg.simulate_ofProg, QProg.bind_assoc, QProg.pure_bind, runK_ofProg_bind, via_sim, hashing_real, bind_eq, pure_eq, simulate_bind, simulate_pure]
  have e1 : ∀ {α β : Type} (p : Prog G.C.O α) (f : α → β), ((QProg.ofProg p).bind fun x => QProg.pure (f x) : QProg G.C.O G.C.P.M 2 β) =
      .ofProg (p.bind fun x => .pure (f x)) := fun p f => ext_ofProg_bind p fun x => .pure (f x)
  have e2 : ∀ s, simulate (S := Static.PrfSig G) (S' := G.C.O) (Static.realPrf F) G.C.keyGen s = G.C.keyGen.bind fun a => .pure (a, s) := fun _ => rfl
  have v : ∀ b σ, G.wins (G.singleUse { corrupt := E.corrupt, sessions := [], votes := [], signed := [] }) strong
      { corrupt := E.corrupt, sessions := [], votes := [], signed := [] } [] [σ] [b] = b := fun b σ => verdict _ _ _ _
  simp only [e1, e2, via_then, bind_assoc', pure_bind', mapList, v, bind_pure', Prog.ev_const]
  simp only [Prog.ev_bind (p := G.C.keyGen), Prog.ev_pure]

theorem fine (s T b) (hT : (faest s T b).TablesOK) : Fine (faest s T b) ((1 / 2) ^ 4096) :=
  allSets (P := fun C => Fine C ((1 / 2) ^ 4096)) (fun _ h => h) s T b hT

theorem count_le (s T b) : 2 * (faest s T b).P.M * 2 ^ 32 ≤ 2 ^ 45 := by
  show 2 * s.params.M * _ ≤ _; clear T; cases s <;> decide

theorem gamesWinnable : GamesWinnable := fun strong => by
  refine ⟨fun s T b hT => ⟨preSearch _, fun _ => via_noCalls _, fun pk => ⟨fun t => ?_, via_silent _, via_silent _⟩, ?_⟩,
    fun s T b hT n t f r _ _ => ⟨groupSearch _, fun _ => via_noCalls _, fun pk => ⟨fun t => ?_, via_silent _, via_silent _,
      via_silent _, via_silent _, via_silent _⟩, ?_⟩,
    fun s T b hT n t f r _ _ => ⟨staticSearch _, fun _ _ => via_noCalls _, fun pk _ => ⟨fun t => ?_, via_silent _, via_silent _,
      via_silent _, via_silent _, via_silent _⟩, fun E F => ?_⟩⟩
  all_goals first
    | exact (via_count ((keySearch_count (fine s T b hT) pk t).map _)).mono (count_le s T b)
    | (first | rw [preSearch_prob] | rw [groupSearch_prob] | rw [staticSearch_prob]); exact keySearch_wins (fine s T b hT)

end Faest.Quantum.Sanity
