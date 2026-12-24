import NistP.Small.Check.ExtraOver
import NistP.Small.X86.Settled
import NistP.Small.Served.Obeys
/-! # Runs on public data whose output may lie on their inputs -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym

/-- As `Settled`, also where the output lies on the inputs. -/
def SettledOver (env : Env) (p : Program) (A : Abi) (g : Call) (f : List W → List W) : Prop :=
  ∃ c, ValidOver env p c (p.data.length + 6) [p.data.length + 4, p.data.length + 5] f ∧ g.opens A p.data.length c ∧ g.returns A p.data.length c ∧ g.settles p.data.length c ∧
    ∀ x, f x = f (words x (List.range g.nArg))

variable {env : Env} {p : Program}

omit rt in
theorem Done.leavesOver_sound {q} {X : Format q} {D} {F : Calls} {A g} (hl : Loaded env p) {d : Done} (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) {l n k f} (h : d.leavesOver p A g l n k f) :
    SettledOver env p A g (f.eval F) ∧ ∀ i args k, .app i args k ∈ f.body → Means X D (F.fn i) k (d.means i) := by
  simp only [Done.leavesOver, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨c, _⟩, e, ⟨⟨⟨⟨rfl, k⟩, o⟩, r⟩, a⟩, s⟩ := h
  refine ⟨⟨c, check2_sound hl e (fun u hu => G.uses u (List.mem_reverse.1 hu)) (calls_pre hp k), o, r, s, fun x => a ▸ Inv.eval_cut _ x⟩, fun i args n hs => ?_⟩
  have := List.all_eq_true.1 k _ hs
  unfold Done.means
  cases e : d.lanes.get i with
  | none => exact fun _ _ h => nomatch h
  | some r => simp only [e, Option.all_some, Bool.and_eq_true, beq_iff_eq] at this; exact this.1 ▸ G.lanes i r.1 r.2 e

namespace X86
variable {C : Curve} {R : ℕ} {X : Format C.p} {F : Field} {d : Done} {D : Dump} {vs : List ℕ} {v i : ℕ}

/-- The run keeps the promise of its program, with its output anywhere on its inputs, and leaves nothing but words that are made of what it was given. -/
def Hands (env : Env) (p : Program) (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (D : Dump) (i : ℕ) : Prop :=
  ∃ f, SettledOver env p sysV (call p F (D.run i)) f ∧ ∀ x, Promise C D X i x (f x) ∧ Computes C D R X i x (f x)

theorem outputOk_sound (hl : Loaded env p) (P : Planned env p C R X F d) (ok : (D.paced v).Ok C R) (h : outputOk p F X.le d D (vs, i)) (hv : v ∈ vs) (lt : i < 100) :
    Hands env p C R X F (D.paced v) i := by
  obtain ⟨⟨G, hp, g⟩, -⟩ := P
  unfold outputOk at h
  obtain ⟨f, h⟩ := foundOk_elim h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨w, hw, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) hv
  have k := h.2 w hw
  rw [Dump.run_paced, ← e, ← Dump.run_paced] at k
  obtain ⟨n, k⟩ := foundOk_elim k
  obtain ⟨a, M⟩ := Done.leavesOver_sound hl hp g k
  have j := (judged_paced v ..).trans h.1
  exact ⟨_, a, fun x => ⟨judged_sound ok j M x, judged_computes lt j M x⟩⟩

theorem Hands.serves {R : C.S} (h : Hands env p C R X F D i) (lt : i < 100) : Serves env p sysV (call p F) C D R X i := by
  obtain ⟨f, ⟨c, v, o, r, -⟩, s⟩ := h
  simp only [Serves, Dump.runOf, if_pos lt]
  exact ⟨f, ⟨c, .inl v, o, r, by omega⟩, fun x => (s x).2⟩

end X86
end NistP.Small
