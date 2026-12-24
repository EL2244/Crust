import Sylvanite.Proof.Math.Uc.QRSimGen
import Sylvanite.Proof.Math.Uc.QLight
import Sylvanite.Proof.Math.Uc.QMixFront
/-! Simulation of clients against adversaries on strings, with each stream counted once. -/
open ENNReal
namespace Sylvanite.Final
open Model Bridge Quantum Scheme
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {G α σ : Type} {RG : G → Type}

open Classical in
/-- A string, read from the typed answer if it belongs to a stream. -/
noncomputable def askStream (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) (b : Bytes) :
    Comp (TQ C N) (TR C N) Block :=
  match β.dec b with
  | some x => if Stream β x.1 then (fun r => (β.split x.1).symm (r, Classical.arbitrary _) x.2) <$>
      ask (R := TR C N) (.inr x.1) else askStr b
  | none => askStr b

section
variable (T : Setting C N) {M : Reg Bytes}

theorem eval_askStream {H} (h : T.Ok H) (b) : (askStream T.β b).eval H = PMF.pure (H (.inl b)) := by
  unfold askStream; split
  swap; · rfl
  rename_i x e
  split_ifs with s
  swap; · rfl
  rw [← T.β.dec_eq_some e, eval_map, eval_ask, PMF.pure_map, h, typedFn]
  have : Subsingleton (T.β.Rest x.1) := s
  rw [Subsingleton.elim (Classical.arbitrary _) (T.β.split x.1 fun i => H (.inl (T.β.enc ⟨x.1, i⟩))).2,
    Prod.mk.eta, Equiv.symm_apply_apply]

/-- The typed calls that are remembered. -/
def Typed {E : Type} : (E ⊕ TQ C N) ⊕ G → Prop
  | .inl (.inr (.inr _)) => True
  | _ => False

/-- The adversary on typed queries that asks once for consecutive blocks of a stream. -/
noncomputable def Setting.memoUp (A : (Qrom M).Adv G RG α) : (T.qmodel M).Adv G RG α :=
  memo Typed (upA T.β.lower (askStream T.β) A)

theorem Setting.serve_memoUp (h : ∀ q, σ → Comp (TQ C N) (TR C N) (RG q × σ)) (A : (Qrom M).Adv G RG α) (s : σ) :
    (T.qmodel M).run (serve h (T.memoUp A) s) = (T.qmodel M).run (serve h (upA T.β.lower askStr A) s) := by
  refine (T.qpointwise M).run_eq fun H hH τ e t => ?_
  rw [Cl.serve_at H e t h, Cl.serve_at H e t h (upA ..), serve_eq_drive, serve_eq_drive]
  let X := (T.qmodel M).at H e t
  let g := exec (M := X) (RG := RG) fun q s => hon (h q s)
  have a := run_drive (M := X) (fun q s => hon (h q s)) (T.memoUp A) s t
  have b := run_drive (M := X) (fun q s => hon (h q s)) (upA T.β.lower askStr A) s t
  erw [run_def, run_def, PMF.pure_bind, PMF.pure_bind, a, b]
  congr 2
  have hon' : ∀ {γ} (c : Comp (TQ C N) (TR C N) γ) u, (alone (hon c) : X.Adv G RG γ).run g u =
      (c.eval H).map (·, u) := fun c u => by
    rw [← eval_eq_run]
    erw [run_subst, run_subst]
    congr 1; funext q u
    simp only [run_ask]
    exact PMF.pure_map ..
  refine (run_memo (g := g) (H := fun x hx => match x, hx with | .inl (.inr (.inr q)), _ => H (.inr q))
    ?_ _ _).trans ?_
  · rintro ((_ | _ | _) | _) hx u <;> first | exact hx.elim | exact PMF.pure_map ..
  · erw [upA, upA, run_subst, run_subst]
    congr 1; funext x u
    rcases x with (_ | b) | _
    · rfl
    · exact (hon' _ u).trans ((congrArg _ (eval_askStream T hH b)).trans (hon' (askStr b) u).symm)
    · rfl

variable {T}
theorem Model.Calls.memoUp {A : (Qrom M).Adv G RG α} {w n} (h : Calls A w n) : Calls (T.memoUp A) w n :=
  Cost.memo h.upA

open Classical in
theorem Model.Reads.memoUp {A : (Qrom M).Adv G RG α} {n} (h : Reads (tAll T.β) A n) : Hashes (T.memoUp A) n := by
  let t : Tariff (((T.qmodel M).E ⊕ TQ C N) ⊕ G) (((T.qmodel M).E ⊕ TQ C N) ⊕ G) :=
    ⟨fun x => if Typed x then some x else none, fun _ => False,
      Sum.elim (Sum.elim (T.qmodel M).cost fun _ => 1) fun _ => 0, 1⟩
  refine Runs.cost_memo (t := t) (fun x k e => ?_) (fun _ e => e.elim)
    (Runs.subst (s := none) (g := fun q => .inl (.inr (.inr q))) le_rfl ?_ ?_ ?_ h)
  · dsimp only [t] at e
    split_ifs at e with p
    refine ⟨p, (Option.some.inj e).symm, ?_⟩
    rcases x with (_ | _ | _) | _ <;> first | exact p.elim | exact le_rfl
  · rintro ((_ | b) | _) e <;> first | exact e.elim | cases e.1
  · rintro ((_ | b) | _) k e
    · cases e
    swap; · cases e
    obtain ⟨e₁, e₂⟩ := Option.filter_eq_some_iff.1 e
    obtain ⟨x, e₃, rfl⟩ := Option.map_eq_some_iff.1 e₁
    dsimp only
    rw [askStream, e₃]
    dsimp only
    rw [if_pos (by simpa using e₂)]
    exact .query _ _ (.inr ⟨nofun, if_pos trivial⟩) fun _ => .pure _
  · rintro ((_ | b) | _)
    · exact .ask _ le_rfl
    · refine .of_cost (Hashes.hon (M := T.qmodel M) (G := G) (RG := RG) (n := 1) ?_)
      unfold askStream; split
      · split_ifs; exacts [(Cost.ask _).map _, Cost.ask _]
      · exact Cost.ask _
    · exact .ask _ le_rfl

end

namespace Uc
open Consts Nizk Suite
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F} {k : Nizk.KeyCfg P}
  {T : Final.Setting C (proofs C.hashes c k)} {b : ℕ} (s : Std T) (ho : T.Outer b)

include s ho in
/-- **Simulation of clients**, in the count that charges a stream once. -/
theorem Std.simReads (ht : T.QTightCores b) (M : Reg Bytes) :
    SimReads (zS T) (T.sim.lower (lazyRead T.β)) (Qrom M) (tAll T.β) (tightErr b P.nMain) := by
  intro α Z lim r qL qS qF hr h₁ h₂ h₃
  have p := Model.Pointwise.qrom (RB Bytes Block) M
  have h := fun O => (s.agrees O).same T
  have := tight_sim ho ht M (T.memoUp Z) lim _ _ _ _ ⟨hr.memoUp, h₁.memoUp, h₂.memoUp, h₃.memoUp⟩
  unfold withClients at this
  rw [run_map', run_map', T.serve_memoUp, T.serve_memoUp] at this
  erw [simulated_lower]
  unfold withClients
  erw [run_map', run_map', run_clients p (askStr_lower T.β) lim (fun H _ => clients_same (h H).validate
    (h H).stored (h H).blind (h H).finalize lim), run_clients p (askStr_lower T.β) lim
    fun H _ => (h H).simulated false lim]
  exact this

end Uc

end Sylvanite.Final
