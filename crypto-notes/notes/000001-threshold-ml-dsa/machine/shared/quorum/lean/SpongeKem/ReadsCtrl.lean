import SpongeKem.ReadsRd
import SpongeJoin.Def
import Prog.RefineA
import Oracle.Verify
/-! A command to the honest parties reads at most one matrix. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AK E2E.AX Classical
variable {Q A α : Type} {L : Kem1} {xa : Tbl → Rho → Mat} {sb : Sb}

/-- Each matrix comes from a short program. -/
def Local (xa : Tbl → Rho → Mat) : Prop := ∀ ρ, ∃ P : Orc Mat, P.Budget (fun _ => 1) (2 ^ 10) ∧ ∀ O, Gives O P (xa O ρ)
attribute [local irreducible] Fips.expandA Pf.matA in
theorem local_env (E : Env) : Local fun O => (envOf O E).xa := fun ρ =>
  ⟨Fips.matA (rhoBytes ρ), (Orc.budget_map (Orc.expandA_budget _) _).mono (by decide), fun O => Prog.gives_matA O _⟩
theorem Rd.still {F : Tbl → Prog Q A α} {k : Nat} (h : ∀ O, F O = F fun _ _ => 0) : Rd nil nil k F := by
  rw [show F = fun _ => F fun _ _ => 0 from funext h]; exact .zero _
theorem Rd.only (hx : Local xa) (ρ : Rho) {F : Tbl → Prog Q A α} (h : ∀ O O', xa O ρ = xa O' ρ → F O = F O') : Rd nil nil (2 ^ 10) F := by
  obtain ⟨P, a, b⟩ := hx ρ
  rw [show F = fun O => F (epsilon (xa · ρ = xa O ρ)) from funext fun O => h _ _ (epsilon_spec (p := (xa · ρ = xa O ρ)) ⟨O, rfl⟩).symm]
  exact .more (Rd.peek a b (K := fun _ M => F (epsilon (xa · ρ = M))) fun _ => .zero (k := 0) _) (Nat.le_of_eq (Nat.zero_add _))
theorem Rd.mat (hx : Local xa) (ρ : Rho) (F : Env → Prog Q A α) (h : ∀ x, F ⟨x, sb⟩ = F ⟨fun _ => x ρ, sb⟩) :
    Rd nil nil (2 ^ 10) fun O => F ⟨xa O, sb⟩ := .only hx ρ fun O O' e => by rw [h, e, ← h]
theorem pick_sb (x x' M μ ψ l) : pickSeed ⟨x, sb⟩ M μ ψ l = pickSeed ⟨x', sb⟩ M μ ψ l := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [pickSeed, ih]; rfl
variable (U : Setup) (cap : Caps) (s : RWorld L) (h : Nat) (P : RProc L) {n : Nat}
theorem receive_rd (x sum rc) {k : Tbl → Common → Y → RP L} (hk : ∀ c th, Rd nil nil n (k · c th)) :
    Rd nil nil n fun O => receive U s h P x sum rc (k O) :=
  .after _ fun _ => .after _ fun _ => .ite (.zero _) (.after _ fun _ => hk _ _)
theorem echo_rd (th nm sent len x) {k : Tbl → (E2E.Id → Vec) → RP L} (hk : ∀ e, Rd nil nil n (k · e)) :
    Rd nil nil n fun O => echoIn U s h P th nm sent len x (k O) := by
  refine .after _ fun _ => .ite (.zero _) ?_
  unfold ronOk
  split <;> first | exact hk _ | exact .zero _
attribute [local irreducible] receive echoIn spreadIn emit tagsFor rwrite rrefuse each moveT tab liftB abar syms checks hashP
variable (hx : Local xa)
include hx
theorem keygen_rd (rid cs x sum rc) : Rd nil nil (2 ^ 10) fun O => rkeygen U ⟨xa O, sb⟩ s h P rid cs x sum rc := by
  unfold rkeygen
  refine .ite (.zero _) (receive_rd U s h P _ _ _ fun c th => .ite (.still fun _ => rfl) (.ite (echo_rd U s h P _ _ _ _ _ fun e => .after _ fun bs => ?_)
    (.ite (.still fun _ => rfl) (echo_rd U s h P _ _ _ _ _ fun e => .ite (.zero _) ?_))))
  · exact .only hx (rhoOf (valV (P.at U).G e (12, 0)).p) fun _ _ z => by simp only [form, z]
  · exact Rd.mat hx _ (fun E => rwrite U s h _ rid ⟨_, moveT (E.xa _) _ _⟩ _) fun _ => rfl
theorem run_rd (rid x sum rc) : Rd nil nil (2 ^ 10) fun O => rrun U cap ⟨xa O, sb⟩ s h P rid x sum rc := by
  unfold rrun
  refine .ite (.zero _) (receive_rd U s h P _ _ _ fun c th => .ite (.zero _) (.after _ fun _ => .after _ fun _ => .after _ fun _ => ?_))
  dsimp only
  split
  · exact .zero _
  · exact Rd.mat hx (rhoAt P.hd.kh) (rpassed U cap · s h _ rid _ _) fun _ => rfl
  all_goals exact .zero _
theorem online_rd (cs k t φ x sum lk) : Rd nil nil (2 ^ 10) fun O => ronline U ⟨xa O, sb⟩ s h P cs k t φ x sum lk :=
  Rd.mat hx k.ρ (ronline U · s h P cs k t φ x sum lk) fun y => by
    simp only [ronline, picksOf, pick_sb y fun _ => y k.ρ]; rfl
variable (np : Nat) (named : Bool)
attribute [local irreducible] rkeygen rrun ronline in
theorem ctrl_rd (q : RCmd L) : Rd nil nil (2 ^ 10 * q.isMsg) fun O => rctrl U cap ⟨xa O, sb⟩ np named s q := by
  unfold rctrl
  generalize s.wake q = s
  cases q with
  | reply h x sum rc =>
    simp only [rstep]
    repeat' split
    all_goals first | exact run_rd U cap s h _ hx .. | exact keygen_rd U s h _ hx .. | exact .zero _
  | phase h t x sum lk =>
    simp only [rstep, inPhase]
    repeat' split
    all_goals first | exact online_rd U s h _ hx .. | exact .zero _
  | _ => exact .still fun _ => rfl
omit hx in
theorem up_rd {m : α → Nat} {F : Tbl → BP L α} (h : Rd nil m n F) : Rd nil m n fun O => AX.up (F O) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [AX.up]
    refine .ask (c := nil) _ fun a => ?_
    cases a <;> first | exact ih _ | exact .fail
  | coin d _ ih => simp only [AX.up]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
attribute [local irreducible] rctrl in
theorem ctrlA_rd (z : ZA L) (q : RCmdA L) : Rd nil nil (2 ^ 10 * q.cost RCmd.isMsg 1) fun O => rctrlA cap ⟨xa O, sb⟩ np named z q := by
  cases q with
  | corrupt p => exact .still fun _ => rfl
  | c x =>
    have go := fun V (f : RAns L × RWorld L → RAnsA L × ZA L) => (up_rd (ctrl_rd (sb := sb) V cap z.s hx np named x)).map (m' := nil) f fun _ => Nat.le_refl _
    refine .ite (.zero _) ?_
    cases x <;> dsimp only <;> first | exact go _ _ | exact .ite (go _ _) (.zero _) | exact .zero _
theorem forged_rd (exc o) : Rd nil nil (2 ^ 10) fun O => rforged exc ⟨xa O, sb⟩ o s :=
  .ite (Rd.mat hx o.1.ρ (fun E => liftB (verifyProg E o.1 o.2.1 o.2.2)) fun _ => rfl) (.zero _)
end Threshold.Moulin.Ora
