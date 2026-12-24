import Sylvanite.Proof.Math.Protocol.Omu.IdealDefs
import Sylvanite.Proof.Math.Oracle.Tape
import Sylvanite.Proof.Math.Oracle.Loops
/-! The hashes `h1`, `ht`, `h2` of the last game may be sampled in advance. -/
open ENNReal
namespace Sylvanite.Suite
open Params Sylvanite.Comp
variable {S : Suite}

/-! ### The game as a program over the protocol hashes -/

abbrev MH (S : Suite) := Comp S.HQ S.HR
def askH (q : S.HQ) : S.MH (S.HR q) := Comp.ask q

def symG (G : S.SymQ → S.P.Mu) (h : Fin S.P.e → S.P.F) (m : S.MG) (j : S.P.Slot) : S.P.F :=
  if m.1 j = 0 then S.P.chi (m.2 j) else S.P.chi (m.1 j) * (G (h, m.2 j / m.1 j) : S.P.Mu)

noncomputable def checkH (G : S.SymQ → S.P.Mu) (kid : S.H.Kid) (tag : S.H.Tag) (input : S.H.Input)
    (out : S.H.Out) : S.MH Bool :=
  askH (.ht kid tag) >>= fun r => match S.H.toH r with
  | none => .pure false
  | some h => askH (.h1 kid tag input) >>= fun r₁ =>
    if S.H.toX r₁ = 0 then .pure false else
    (fun o => decide (o = out)) <$> askH (.h2 kid tag input (G (h, S.H.toX r₁) : S.P.Mu))

noncomputable def oracleH (G : S.SymQ → S.P.Mu) (ext : S.Ext) (k : S.Pub) :
    ∀ q : S.OQ, S.ExtState → S.MH (S.OR q × S.ExtState)
  | .hash (.inl q), s => (·, s) <$> askH q
  | .hash (.inr q), s => Comp.coin (lazyQ (.inr q) s)
  | .eval tag req, s => askH (.ht k.kid tag) >>= fun r => match S.H.toH r with
    | none => .pure (none, s)
    | some h => Comp.coin (verifyExt ext k tag h req s) >>= fun
      | (none, Lc) => .pure (none, { s with logs := (s.logs.1, Lc, s.logs.2.2) })
      | (some m, Lc) =>
        let y := fun i => symG G h m (S.P.main i)
        if S.P.nChk = 0 then
          .pure (some ⟨y, none⟩, s.next tag req.ct m (s.logs.1, Lc, s.logs.2.2))
        else (fun d => (some ⟨y, some d⟩, s.next tag req.ct m (s.logs.1, Lc, s.logs.2.2))) <$>
          askH (.hc k.kid tag req.ct y (S.P.fold fun j => symG G h m (S.P.chk j)))
  | .check tag input out, s => (·, s) <$> checkH G k.kid tag input out

open Classical in
noncomputable def playH (G : S.SymQ → S.P.Mu) (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub)
    (L : S.Logs) : S.MH Bool :=
  (A k.pk k.π).sim (oracleH G ext k) (.init L) >>= fun o =>
    if S.OneMore o.2.cnt o.1 then allC (o.1.2.map fun io => checkH G k.kid o.1.1 io.1 io.2)
    else .pure false

/-- Puts the protocol table back into the state. -/
def setH (x : S.ExtState × Log S.HQ S.HR) : S.ExtState :=
  { x.1 with logs := (x.2, x.1.logs.2) }

theorem mu_ne_zero (y : S.P.Mu) : (y : S.P.F) ≠ 0 := fun h => by
  have hl : S.P.l ≠ 0 := fun e => by
    have := S.P.hlg
    rw [e, zero_mul, zero_add] at this
    exact S.P.primep.out.one_lt.ne this
  have := y.2
  rw [h, zero_pow hl] at this
  exact zero_ne_one this

theorem run_hash (q : S.HQ) (L : S.Logs) :
    (hash q).run S.rom L = (roH q L.1).map fun o => (o.1, o.2, L.2) := by
  rw [hash, run_ask]; rfl

theorem run_ht (kid tag) (L : S.Logs) : run (α := S.H.RT) S.rom (hash (.ht kid tag)) L
    = (roH (.ht kid tag) L.1).map fun o => (o.1, o.2, L.2) := run_hash _ _
theorem run_h1 (kid tag i) (L : S.Logs) : run (α := S.H.R1) S.rom (hash (.h1 kid tag i)) L
    = (roH (.h1 kid tag i) L.1).map fun o => (o.1, o.2, L.2) := run_hash _ _
theorem run_h2 (kid tag i F) (L : S.Logs) : run (α := S.H.Out) S.rom (hash (.h2 kid tag i F)) L
    = (roH (.h2 kid tag i F) L.1).map fun o => (o.1, o.2, L.2) := run_hash _ _
theorem run_hc (kid tag ct y c) (L : S.Logs) :
    run (α := S.H.Dig) S.rom (hash (.hc kid tag ct y c)) L
    = (roH (.hc kid tag ct y c) L.1).map fun o => (o.1, o.2, L.2) := run_hash _ _

theorem run_liftCl {α} (c : Comp S.cl.Q S.cl.R α) (L : S.Logs) :
    (liftCl c).run S.rom L = (c.run S.cl.ro L.2.1).map fun o => (o.1, L.1, o.2, L.2.2) := by
  rw [run_map_state' (h' := fun q => S.rom (.inr (.inl q))) (fun t => (L.1, t, L.2.2))
    (fun _ _ => by simp [rom, sumH, PMF.map_comp, Function.comp_def]), liftCl, run_subst]
  simp

theorem eval_checkSym (G : S.SymQ → S.P.Mu) (kid tag input out) (L : S.Logs) :
    (S.checkSym kid tag input out L).eval (fun q => (G q : S.P.F)) =
      ((checkH G kid tag input out).run roH L.1).map fun o => (o.1, o.2, L.2) := by
  simp only [checkSym, checkH, onLogs, askH, eval_bind, eval_coin, run_map, run_ht, run_bind,
    run_ask, PMF.map_comp, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg _ (funext fun o => ?_)
  cases S.H.toH o.1 with
  | none => simp [PMF.pure_map]
  | some h =>
    simp only [eval_bind, eval_coin, run_h1, run_bind, eval_ask, PMF.pure_bind,
      run_ask, PMF.map_comp, PMF.bind_map, PMF.map_bind, Function.comp_def, mu_ne_zero, or_false]
    refine congrArg _ (funext fun o' => ?_)
    split_ifs <;> simp [PMF.pure_map, run_h2, PMF.map_comp, Function.comp_def]

theorem eval_symbols (G : S.SymQ → S.P.Mu) (h) (m : S.MG) :
    (forFin fun j => S.symbol h (m.1 j) (m.2 j)).eval (fun q => (G q : S.P.F))
      = PMF.pure (symG G h m) :=
  eval_forFin_det _ fun j => by
    unfold symbol symG; split_ifs <;> simp [PMF.pure_map]

theorem step_lazy (G : S.SymQ → S.P.Mu) (ext : S.Ext) (k : S.Pub) (q : S.OQ)
    (x : S.ExtState × Log S.HQ S.HR) :
    (compose (oracleH G ext k) roH q x).map (fun o => (o.1, setH o.2))
      = (S.extOracle ext k q (setH x)).eval fun q => (G q : S.P.F) := by
  obtain ⟨s, L⟩ := x
  rcases q with (q | q) | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · simp [compose, oracleH, extOracle, askH, setH, rom, sumH, PMF.map_comp, Function.comp_def]
  · simp [compose, oracleH, extOracle, lazyQ, setH, rom, sumH, PMF.map_comp, Function.comp_def]
  · simp only [compose, oracleH, extOracle, onLogs, askH, eval_bind, eval_coin, run_map, run_ht,
      run_bind, run_ask, PMF.map_comp, PMF.bind_map, PMF.map_bind, Function.comp_def, setH]
    refine congrArg _ (funext fun o => ?_)
    cases S.H.toH o.1 with
    | none => simp [PMF.pure_map]
    | some h =>
      simp only [eval_bind, eval_coin, run_coin, run_liftCl, verifyExt, run_bind,
        PMF.map_comp, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun ⟨b, Lc⟩ => ?_)
      cases b
      · simp [PMF.pure_map]
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, eval_bind, eval_symbols,
          PMF.pure_bind, eval_coin, respondSym]
        split_ifs
        · simp [PMF.pure_map, ExtState.next]
        · simp [ExtState.next, run_hc, PMF.map_comp, Function.comp_def,
            PMF.bind_map]
          rfl
  · simp [compose, oracleH, extOracle, eval_checkSym, setH, PMF.map_comp, Function.comp_def]

theorem eval_checkAll (G : S.SymQ → S.P.Mu) (kid tag) (l : List (S.H.Input × S.H.Out))
    (L : S.Logs) :
    (S.checkAll kid tag l L).eval (fun q => (G q : S.P.F)) =
      ((allC (l.map fun io => checkH G kid tag io.1 io.2)).run roH L.1).map Prod.fst := by
  induction l generalizing L with
  | nil => simp [checkAll, allC, PMF.pure_map]
  | cons io l ih =>
    simp only [checkAll, allC, List.map_cons, eval_bind, eval_checkSym, eval_map, ih, run_bind,
      PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, pure_def, run_pure,
      PMF.pure_map]
    rfl

theorem eval_extPlay (G : S.SymQ → S.P.Mu) (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs) :
    (S.extPlay A ext k L).eval (fun q => (G q : S.P.F))
      = ((playH G A ext k L).run roH L.1).map Prod.fst := by
  have h := run_map_state'
    (h' := fun q s => (S.extOracle ext k q s).eval fun q => (G q : S.P.F)) setH (step_lazy G ext k)
    (A k.pk k.π) (.init L, L.1)
  simp only [extPlay, playH, eval_bind, eval_sim, run_bind, run_sim, PMF.map_bind, PMF.bind_map,
    Function.comp_def]
  rw [show (⟨fun _ => 0, fun _ _ => none, L⟩ : S.ExtState) = setH (.init L, L.1) from rfl, ← h,
    PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  simp only [Function.comp_def, setH]
  split_ifs
  · rw [eval_checkAll]
  · simp [PMF.pure_map]

/-! ### The tape -/

variable (S) in
abbrev TI := (S.H.Kid × S.H.Tag × S.H.Input) ⊕ (S.H.Kid × S.H.Tag) ⊕
  (S.H.Kid × S.H.Tag × S.H.Input × S.P.F)

noncomputable instance : DecidableEq S.TI := Classical.decEq _

abbrev TI.q : S.TI → S.HQ
  | .inl (k, t, i) => .h1 k t i
  | .inr (.inl (k, t)) => .ht k t
  | .inr (.inr (k, t, i, F)) => .h2 k t i F

def tape (b : ∀ i : S.TI, S.HR i.q) : ∀ q, Option (S.HR q)
  | .h1 k t i => some (b (.inl (k, t, i)))
  | .ht k t => some (b (.inr (.inl (k, t))))
  | .h2 k t i F => some (b (.inr (.inr (k, t, i, F))))
  | _ => none

/-- The table is the symbols together with the tape. -/
def omegaEquiv : (S.SymQ → S.P.Mu) × (∀ i : S.TI, S.HR i.q) ≃ S.Ω where
  toFun x := fun
    | .sym q => x.1 q
    | .h1 k t i => x.2 (.inl (k, t, i))
    | .ht k t => x.2 (.inr (.inl (k, t)))
    | .h2 k t i F => x.2 (.inr (.inr (k, t, i, F)))
  invFun ω := (fun q => ω (.sym q), fun
    | .inl (k, t, i) => ω (.h1 k t i)
    | .inr (.inl (k, t)) => ω (.ht k t)
    | .inr (.inr (k, t, i, F)) => ω (.h2 k t i F))
  left_inv x := Prod.ext rfl (funext fun i => by rcases i with _ | _ | _ <;> rfl)
  right_inv ω := funext fun j => by cases j <;> rfl

section
variable (G : S.SymQ → S.P.Mu) (b : ∀ i : S.TI, S.HR i.q)

theorem run_checkH (kid tag input out) (L : Log S.HQ S.HR) :
    (checkH G kid tag input out).run (roTape (unif S.HR) (tape b)) L
      = PMF.pure (checkR (omegaEquiv (G, b)) kid tag input out, L) := by
  simp only [checkH, checkR, askH, run_bind, run_ask, roTape, tape, PMF.pure_bind, omegaEquiv,
    Equiv.coe_fn_mk]
  cases S.H.toH (b (.inr (.inl (kid, tag)))) with
  | none => rfl
  | some h =>
    simp only [run_bind, run_ask, roTape, tape, PMF.pure_bind]
    split_ifs with hx <;> simp [hx, roTape, tape, PMF.pure_map]

theorem step_tape (ext : S.Ext) (k : S.Pub) (q : S.OQ) (x : S.ExtState × Log S.HQ S.HR) :
    (compose (oracleH G ext k) (roTape (unif S.HR) (tape b)) q x).map (fun o => (o.1, setH o.2))
      = realO (omegaEquiv (G, b)) ext k q (setH x) := by
  obtain ⟨s, L⟩ := x
  rcases q with (q | q) | ⟨tag, req⟩ | ⟨tag, input, out⟩
  · cases q <;>
      simp [compose, oracleH, realO, askH, setH, lazyQ, rom, sumH, roTape, tape, omegaEquiv,
        PMF.map_comp, PMF.pure_map, Function.comp_def]
  · simp [compose, oracleH, realO, lazyQ, setH, rom, sumH, PMF.map_comp, Function.comp_def]
  · simp only [compose, oracleH, realO, askH, run_bind, run_ask, roTape, tape, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, setH]
    rw [show omegaEquiv (G, b) (.ht k.kid tag) = b (.inr (.inl (k.kid, tag))) from rfl]
    cases S.H.toH (b (.inr (.inl (k.kid, tag)))) with
    | none => simp [PMF.pure_map]
    | some h =>
      simp only [run_coin, run_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      refine congrArg _ (funext fun ⟨om, Lc⟩ => ?_)
      cases om with
      | none => simp [PMF.pure_map]
      | some m =>
        simp only []
        split_ifs
        · simp only [run_pure, PMF.pure_map]; rfl
        · simp only [run_map, run_ask, roTape, tape, PMF.map_comp, Function.comp_def]; rfl
  · simp [compose, oracleH, realO, run_checkH, setH, PMF.pure_map]

theorem run_allC_tape (kid tag) (l : List (S.H.Input × S.H.Out)) (L : Log S.HQ S.HR) :
    (allC (l.map fun io => checkH G kid tag io.1 io.2)).run (roTape (unif S.HR) (tape b)) L
      = PMF.pure (l.all fun io => checkR (omegaEquiv (G, b)) kid tag io.1 io.2, L) := by
  induction l with
  | nil => rfl
  | cons io l ih => simp [allC, run_checkH, ih]

theorem pr_playH_tape (A : S.OmuAdv) (ext : S.Ext) (k : S.Pub) (L : S.Logs) :
    Pr (((playH G A ext k L).run (roTape (unif S.HR) (tape b)) L.1).map Prod.fst) (· = true)
      = realWin (omegaEquiv (G, b)) A ext k L := by
  classical
  have h := run_map_state' setH (step_tape G b ext k) (A k.pk k.π) (.init L, L.1)
  rw [realWin, show ExtState.init L = setH (.init L, L.1) from rfl, ← h, Privacy.Pr_map]
  simp only [playH, run_bind, run_sim, PMF.bind_map, Function.comp_def]
  rw [pr_bind_ex, pr_eq_ex, ex_map]
  refine congrArg _ (funext fun o => ?_)
  by_cases ho : S.OneMore o.2.1.cnt o.1
  · simp [ho, setH, run_allC_tape]
  · simp [ho, setH]
end

theorem uniform_omega : PMF.uniformOfFintype S.Ω =
    (PMF.uniformOfFintype (S.SymQ → S.P.Mu)).bind fun G =>
      (PMF.uniformOfFintype (∀ i : S.TI, S.HR i.q)).map fun b => omegaEquiv (G, b) := by
  rw [← Privacy.map_bind_map _ (fun _ => PMF.uniformOfFintype _) Prod.mk omegaEquiv]
  ext ω
  rw [Privacy.map_equiv_apply, Privacy.bind_map_pair_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Fintype.card_congr omegaEquiv, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp)]

theorem eagerEq : EagerEq S := by
  intro A ext k L hL
  rw [uniform_omega, pr_bind_ex, ex_bind]
  refine congrArg _ (funext fun G => ?_)
  rw [eval_extPlay, run_tape TI.q ?_ tape ?_ ?_ _ _ ?_, pr_bind_ex, ex_map]
  · simp only [pr_playH_tape]
  · rintro (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩) (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩) h <;>
      simp_all [TI.q]
  · rintro b (_ | _ | _) <;> rfl
  · intro b q hq
    cases q with
    | h1 k t i => exact absurd rfl (hq (.inl (k, t, i)))
    | ht k t => exact absurd rfl (hq (.inr (.inl (k, t))))
    | h2 k t i F => exact absurd rfl (hq (.inr (.inr (k, t, i, F))))
    | _ => rfl
  · intro i
    cases e : L.1.get i.q with
    | none => rfl
    | some r =>
      have := hL _ (Log.mem_of_get e)
      rcases i with _ | _ | _ <;> simp [TI.q] at this

end Sylvanite.Suite
