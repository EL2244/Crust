import Sylvanite.Spec.Math.Uc.QFWhole
import Sylvanite.Proof.Math.Uc.QFLaws
import Sylvanite.Proof.Math.Quantum.Keyed
/-!
The foreign hop on the whole oracle. World 1 validates keys and evaluates their functions, world 2 reads outputs at
their names, and both agree with the games on the parts.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.QF
open Function
open Quantum Nizk Suite Foreign
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type}
  (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k)

/-- The function on the whole oracle that a function on the parts defines. -/
def joined (H : ∀ x, (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) x) (q : (Z C c k QR)) : (RZ C c k QR RR) q := (part C c k QR RR q).2 (H _)

/-- A program outside the client's proof, on the whole oracle. -/
noncomputable def onZ {α} (p : (C.seeding (Nz C c k)).M α) : Comp (Z C c k QR) (RZ C c k QR RR) α :=
  liftL ((liftR p : Comp (TQ C (Nz C c k)) (TR C (Nz C c k)) α).subst (QPrf.ask₂ C _))

/-- The value at a name. -/
noncomputable def value (key : Key P) (n : Name C) : Comp (Z C c k QR) (RZ C c k QR RR) (Option Digest) := do
  let some s ← symbol key n.1 n.2.2.1 n.2.2.2 | pure none
  some <$> askH (.h2 n.1 n.2.2.1 n.2.2.2 (n.2.1 * s))

variable (C c k QR) in
abbrev CQ₀ := ((Z C c k QR) ⊕ FQ Digest Bytes) ⊕ Name C
variable (C c k QR RR) in
abbrev CR₀ : CQ₀ C c k QR → Type := SumR (SumR (RZ C c k QR RR) (FR (Suite.ClientKey (C.suite (Nz C c k))))) fun _ => Option Digest
variable (RR) in
/-- Contexts on the whole oracle. -/
abbrev Ctx₀ (M : Reg (Z C c k QR)) := Prog (RZ C c k QR RR) M (CQ₀ C c k QR) (CR₀ C c k QR RR)

/-- World 1. -/
noncomputable def one₀ : ∀ x : CQ₀ C c k QR, Ren.Fixed Digest (Key P) →
    Comp (Z C c k QR) (RZ C c k QR RR) (CR₀ C c k QR RR x × Ren.Fixed Digest (Key P))
  | .inl (.inl q), s => (·, s) <$> ask q
  | .inl (.inr (.pin l)), s => pure ((), l.map (·, none) ++ s)
  | .inl (.inr (.load b)), s => (fun o => (o, s ++ o.toList.map fun ck =>
      ((ck.kid, some ((C.suite (Nz C c k)).keyOf Good ck.K)) : Digest × Option (Key P)))) <$>
      onZ ((C.seeding _).wValidate W b)
  | .inr n, s => match (s.lookup n.1).join with
    | none => pure (none, s)
    | some key => (·, s) <$> value key n

variable [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {M : Reg (Z C c k QR)} {α : Type}

noncomputable def w₀ (G : Ctx₀ RR M α) : PMF α :=
  (qrom (RZ C c k QR RR) M).run (Prod.fst <$> G.sim (onCalls (one₀ W Good)) [])

/-- Each call on the parts. -/
noncomputable def toParts : ∀ x : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR,
    (foreign (RR := RR) W Good pc).Ctx Digest (reg₃ RR M) (SumR OpR (CR₀ C c k QR RR) x)
  | .inl (.act I) => ask (Q := Op (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) (reg₃ RR M) ⊕ _) (R := SumR OpR (CR _ Digest _ _)) (.inl (.act I))
  | .inl (.query q) => ask (Q := Op (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) (reg₃ RR M) ⊕ _) (R := SumR OpR (CR _ Digest _ _))
      (.inl (.query ((emb C c k QR RR).keep.query q fun _ => Classical.arbitrary _)))
  | .inr (.inl (.inl q)) => (part C c k QR RR q).2 <$> askC _ (.inl (.inl (part C c k QR RR q).1))
  | .inr (.inl (.inr x)) => askC _ (.inl (.inr x))
  | .inr (.inr n) => askC _ (.inr n)

theorem eval_onKZ_Z {β} (H : ∀ x, (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) x) {p : Comp (Z C c k QR) (RZ C c k QR RR) β}
    (h : p.Cost (fun z => if z ∈ dom C c k QR then 0 else 1) 0) :
    (onKZ (T := T C) (A := Digest) (RK := RK C c k) (liftR p)).eval H = p.eval (joined H) := by
  induction p with
  | pure a => rfl
  | sample p f ih => exact congrArg p.bind (funext fun b => ih b (h.of_sample b))
  | query q f ih =>
    obtain ⟨e, hf⟩ := h.of_query
    have hq : q ∈ dom C c k QR := by by_contra hn; simp [hn] at e
    obtain ⟨a, rfl⟩ : ∃ a, site C c k QR a = q := by simpa [dom] using hq
    have : joined H (site C c k QR a) = H (.inr (.inr (site C c k QR a))) := by
      rcases a with a | a | a | a | a <;> rfl
    rw [eval_query, this]
    exact ih _ ((hf _).mono (by omega))

theorem eval_kz {β} (H : ∀ x, (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) x) {p : (C.seeding (Nz C c k)).M β}
    (h : p.Cost (fun | .inl (.inl (.h2 ..)) => 1 | _ => 0) 0) :
    (onKZ (T := T C) (A := Digest) (kz (RR := RR) p)).eval H = (onZ p).eval (joined H) := by
  induction p with
  | pure a => rfl
  | sample p f ih => exact congrArg p.bind (funext fun b => ih b (h.of_sample b))
  | query q f ih =>
    obtain ⟨e, hf⟩ := h.of_query
    have := fun r => ih r ((hf r).mono (by omega))
    rcases q with ((_ | _ | _ | _ | _ | _) | q | ((_ | _ | _ | _ | _) | _)) |
      (_ | _ | _ | _ | _ | _ | _ | _)
    case inl.inl.h2 => simp at e
    all_goals exact this _

theorem no_h2 (pk π) : ((C.seeding (Nz C c k)).lift ((C.suite (Nz C c k)).checkKey pk π)).Cost
    (fun | .inl (.inl (.h2 ..)) => 1 | _ => 0) 0 := by
  refine Cost.subst (w := fun | .inl (.h2 ..) => 1 | _ => 0) (fun q => ?_)
    (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_)
  · rcases q with (_ | _ | _ | _ | _ | _) | q
    case inl.kid =>
      exact Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ =>
        Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => Cost.ask _
    all_goals exact Cost.ask _
  · split
    · refine Cost.bind (n := 0) (m := 0) (Cost.subst (fun _ => Cost.ask _) (Cost.zero _)) fun b => ?_
      split
      · exact Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => .pure _ _
      · exact .pure _ _
    · exact .pure _ _

theorem onKZ_bind {β γ} (p : KZ C c k QR RR β) (f : β → KZ C c k QR RR γ) :
    onKZ (T := T C) (A := Digest) (p >>= f) = onKZ p >>= fun a => onKZ (f a) := Comp.subst_bind ..

theorem in_symbol (key kid t x) : (symbol (C := C) (c := c) (k := k) (RR := RR) key kid t x).Cost
    (fun z => if z ∈ dom C c k QR then 0 else 1) 0 :=
  Cost.bind (n := 0) (m := 0) (cost_site (.inl (_, _))) fun r => by
    split
    · exact Cost.bind (n := 0) (m := 0) (cost_site (.inr (.inl (_, _, _)))) fun _ => .pure _ _
    · exact .pure _ _

theorem eval_load (H : ∀ x, (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) x) (b) :
    ((onKZ (T := T C) (A := Digest) ((foreign (RR := RR) W Good pc).load b)).eval H).map
      (Option.map Prod.fst) = (onZ ((C.seeding _).wValidate W b)).eval (joined H) := by
  simp only [foreign, Seeding.wValidate]
  split
  · rename_i e; rw [e]; exact PMF.pure_map ..
  · rename_i pk π e
    rw [e, onKZ_bind, Comp.eval_bind, eval_kz H (no_h2 pk π), PMF.map_bind]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun o => ?_)) (PMF.bind_pure _)
    cases o <;> exact PMF.pure_map ..

theorem eval_out (H : ∀ x, (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR)) x) (n s) :
    ((foreign (RR := RR) W Good pc).one (.inr n) s).eval H =
      (one₀ W Good (.inr n) s).eval (joined H) := by
  simp only [one, one₀]
  rw [show (foreign (RR := RR) W Good pc).colN n = n.1 from rfl]
  cases (s.lookup n.1).join with
  | none => rfl
  | some key =>
    simp only [value, Comp.eval_bind, eval_map]
    erw [eval_onKZ_Z H ((in_symbol ..).map _), eval_map, PMF.bind_map, PMF.map_bind]
    congr 1; funext o
    cases o
    · exact (PMF.pure_map (fun x => (x, s)) none).symm
    · exact (PMF.pure_map (fun x => (x, s)) (some _)).symm

theorem run_liftR_at {Q β : Type} {R : Q → Type} {M : Reg Q} (H : ∀ q, R q) (p : Comp Q R β) (s) :
    (liftR p : Prog R M Q R β).run (stepAt (fun _ : Unit => H) fun q u => PMF.pure (H q, u)) s =
      (p.eval H).map (·, s) := by
  induction p with
  | pure a => simp [liftR, PMF.pure_map]
  | sample p f ih => simp only [liftR] at ih; simp [liftR, ih, PMF.map_bind]
  | query q f ih => simp only [liftR] at ih; simp [liftR, stepAt, ih, PMF.pure_map]

theorem w1_toParts (G : Ctx₀ RR M α) :
    (foreign W Good pc).w1 (G.subst (toParts W Good pc)) = w₀ W Good G := by
  refine (qrom_run (Prod.fst <$> (G.subst (toParts W Good pc)).sim
    (onCalls (foreign W Good pc).one) [])).trans (Eq.trans ?_
      (qrom_run (Prod.fst <$> G.sim (onCalls (one₀ W Good)) [])).symm)
  rw [out_reindex (R := (RZ C c k QR RR)) (R' := (R3 (T := T C) (RK C c k) Digest (RZ C c k QR RR))) (ι := fun q => (part C c k QR RR q).1)
    (fun q q' e => by
      rw [← whole_part C c k QR RR q, show (part C c k QR RR q).1 = _ from e, whole_part])
    fun q => (part C c k QR RR q).2]
  refine out_congr_eval fun H => ?_
  rw [Log.overlay_nil, eval_subst_of (H := joined H) H _ fun q => by simp [joined, PMF.pure_map],
    eval_den, eval_den, evalAt, evalAt, run_map, run_map, run_sim, run_sim, run_subst]
  congr 4
  funext x s
  rcases x with (I | q) | (q | l | b) | n
  · simp [toParts, compose, onCalls, stepAt, opAt]
  · simp [toParts, compose, onCalls, stepAt, opAt]; rfl
  · simp only [toParts, askC, run_map, run_ask, compose, onCalls, run_liftR_at, one, one₀, eval_map,
      eval_ask, PMF.pure_map]; rfl
  · simp only [toParts, askC, run_ask, compose, onCalls, run_liftR_at]; rfl
  · simp only [toParts, askC, run_ask, compose, onCalls, run_liftR_at, one, one₀, eval_map,
      ← eval_load W Good pc, PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  · simp only [toParts, askC, run_ask, compose, onCalls, run_liftR_at]
    erw [eval_out]

variable (Φ : Renamer (RK := RK C c k) (T := T C) (RZ := RZ C c k QR RR) (N := Name C) (Ref := Digest)
  (Key := Key P) (Ld := Bytes) (CK := Suite.ClientKey (C.suite (Nz C c k))) Digest (reg₃ RR M))

/-- World 2. An output is read at its name. It is withheld if no key is fixed for the name's key id, or if the
symbol does not exist. -/
noncomputable def two₀ : ∀ x : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR, Φ.σ →
    Prog (R2 Digest (RZ C c k QR RR)) Φ.reg (Q2 (T C) (Name C) (Z C c k QR)) (R2 Digest (RZ C c k QR RR))
      (SumR OpR (CR₀ C c k QR RR) x × Φ.σ)
  | .inl o, s => (physW Φ).step (.inl o) s
  | .inr (.inl x), s => (physW Φ).step (.inr x) s
  | .inr (.inr n), s => (foreign W Good pc).two Φ (.inr (.inr n)) s

noncomputable def w₂ (G : Ctx₀ RR M α) : PMF α :=
  (qrom (R2 Digest (RZ C c k QR RR)) Φ.reg).run (Prod.fst <$> G.sim (two₀ W Good pc Φ) Φ.init)

theorem w2_toParts (G : Ctx₀ RR M α) :
    (foreign W Good pc).w2 Φ (G.subst (toParts W Good pc)) = w₂ W Good pc Φ G := by
  have : (G.subst (toParts W Good pc)).sim ((foreign W Good pc).two Φ) Φ.init =
      G.sim (two₀ W Good pc Φ) Φ.init := by
    rw [sim_subst]
    congr 1
    funext x s
    rcases x with (I | q) | (q | x) | n
    case inr.inl.inl => exact (sim_map ..).trans (congrArg _ (sim_ask ..))
    all_goals exact sim_ask ..
  exact congrArg (fun p => (qrom _ Φ.reg).run (Prod.fst <$> p)) this

def ask₀ (x : CQ₀ C c k QR) : Ctx₀ RR M (CR₀ C c k QR RR x) :=
  ask (Q := Op (RZ C c k QR RR) M ⊕ _) (R := SumR OpR (CR₀ C c k QR RR)) (.inr x)

/-- A classical prefix that names the honest key ids, then the rest. -/
def ctx₀ {ρ} (pre : Comp (Z C c k QR) (RZ C c k QR RR) ρ) (hon : ρ → List Digest) (G : ρ → Ctx₀ RR M α) : Ctx₀ RR M α := do
  let r ← pre.subst fun q => ask₀ (.inl (.inl q))
  ask₀ (.inl (.inr (.pin (hon r))))
  G r

def wH2 : (Z C c k QR) → ℕ | .inl (.inl (.h2 ..)) => 1 | _ => 0

theorem ctx_toParts {ρ} {pre : Comp (Z C c k QR) (RZ C c k QR RR) ρ} (h : pre.Cost wH2 0) (hon) (G : ρ → Ctx₀ RR M α) :
    (ctx₀ pre hon G).subst (toParts W Good pc) = (foreign W Good pc).ctx
      (pre.subst fun q => (part C c k QR RR q).2 <$> askKZ (part C c k QR RR q).1) hon
      fun r => (G r).subst (toParts W Good pc) := by
  induction pre with
  | pure a => rfl
  | sample p f ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h.of_sample b))
  | query q f ih =>
    obtain ⟨e, hf⟩ := h.of_query
    have := fun r => ih r ((hf r).mono (by omega))
    rcases q with ((_ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _) | _) |
      (_ | _ | _ | _ | _ | _ | _ | _)) | q
    case inl.inl.h2 => simp [wH2] at e
    all_goals exact congrArg (Comp.query _) (funext this)

/-- Counts hash queries, classical or not; the next three weights count pins, loads and outputs. -/
def wHash₀ : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR → ℕ
  | .inl (.query _) => 1
  | .inr (.inl (.inl _)) => 1
  | _ => 0
def wPin₀ : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR → ℕ | .inr (.inl (.inr (.pin _))) => 1 | _ => 0
def wLoad₀ : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR → ℕ | .inr (.inl (.inr (.load _))) => 1 | _ => 0
def wOut₀ : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR → ℕ | .inr (.inr _) => 1 | _ => 0

theorem cost_toParts {G : Ctx₀ RR M α} {n} :
    (G.Cost wHash₀ n → (G.subst (toParts W Good pc)).Cost wHash n) ∧
    (G.Cost wPin₀ n → (G.subst (toParts W Good pc)).Cost wPin n) ∧
    (G.Cost wLoad₀ n → (G.subst (toParts W Good pc)).Cost wLoad n) ∧
    (G.Cost wOut₀ n → (G.subst (toParts W Good pc)).Cost wOut n) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Cost.subst fun x => ?_ <;>
    rcases x with (I | q) | (q | l | b) | n <;> first | exact Cost.ask _ | exact (Cost.ask _).map _

/-- **The foreign hop** on the whole oracle. -/
theorem hop₀ {dl cm d} (h₁ : (foreign (RR := RR) W Good pc).Online Digest dl cm)
    (h₂ : (foreign W Good pc).Renames Φ d) {ρ} {pre : Comp (Z C c k QR) (RZ C c k QR RR) ρ} {hon} {G : ρ → Ctx₀ RR M α}
    {q₀ q n nO} (h₀ : pre.Cost wH2 0) (hq₀ : pre.QBound q₀) (hp : ∀ r, (G r).Cost wPin₀ 0)
    (hq : ∀ r, (G r).Cost wHash₀ q) (hl : ∀ r, (G r).Cost wLoad₀ n) (ho : ∀ r, (G r).Cost wOut₀ nO)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    rt (Ex (w₀ W Good (ctx₀ pre hon G)) g) ≤
      rt ((rt (Ex (w₂ W Good pc Φ (ctx₀ pre hon G)) g) + d q n nO) ^ 2 + dl (q₀ + q) n nO ^ 2) +
        cm (q₀ + q) n nO := by
  have c₀ : ∀ {w : Op (RZ C c k QR RR) M ⊕ CQ₀ C c k QR → ℕ} {a m}, (∀ z, w (.inr (.inl (.inl z))) ≤ a) →
      (∀ l, w (.inr (.inl (.inr (.pin l)))) = 0) → (∀ r, (G r).Cost w m) →
      (ctx₀ pre hon G).Cost w (a * q₀ + m) := fun ha h0 h =>
    (Cost.subst (fun z => (Cost.ask _).mono ((ha z).trans (mul_one _).ge)) (hq₀.smul _)).bind fun r =>
      Cost.bind' (n := 0) ((Cost.ask _).mono (h0 _).le) (fun _ => h r) (by omega)
  have t := fun {G : Ctx₀ RR M α} {n} => cost_toParts W Good pc (G := G) (n := n)
  rw [← w1_toParts W Good pc, ← w2_toParts, ctx_toParts W Good pc h₀]
  refine hop _ h₁ h₂ ?_ ?_ ?_ (fun r => t.2.1 (hp r)) (fun r => t.1 (hq r)) (fun r => t.2.2.1 (hl r))
    (fun r => t.2.2.2 (ho r)) hg <;> rw [← ctx_toParts W Good pc h₀]
  · exact t.1 (by simpa using c₀ (a := 1) (fun _ => le_rfl) (fun _ => rfl) hq)
  · exact t.2.2.1 (by simpa using c₀ (a := 0) (fun _ => le_rfl) (fun _ => rfl) hl)
  · exact t.2.2.2 (by simpa using c₀ (a := 0) (fun _ => le_rfl) (fun _ => rfl) ho)

/-- `value` is the function of the games. -/
theorem keyFn_eq (ht : Injective W.tag) (hx : Injective W.input) (ck δ t x) :
    onZ (RR := RR) (keyFn W Good ck δ (W.tag t) (W.input x)) = Option.map encD <$>
      value (C := C) ((C.suite (Nz C c k)).keyOf Good ck.K) (ck.kid, δ, t, x) := by
  simp only [keyFn, partialInv_left ht, partialInv_left hx]
  refine congrArg (Comp.query _) (funext fun r => ?_)
  dsimp only [Comp.bind]
  rw [show (C.suite (Nz C c k)).H.toH r = C.hashes.toH r from rfl]
  cases C.hashes.toH r with
  | none => rfl
  | some h =>
    refine congrArg (Comp.query _) (funext fun r => ?_)
    dsimp only [Comp.bind]
    by_cases e : (C.hashes.toX r : P.F) = 0 ∨
      P.tagKey ((C.suite (Nz C c k)).keyOf Good ck.K) h + C.hashes.toX r = 0
    · erw [if_pos e, if_pos e]; rfl
    · erw [if_neg e, if_neg e]; rfl

end Sylvanite.Final.Uc.QF
