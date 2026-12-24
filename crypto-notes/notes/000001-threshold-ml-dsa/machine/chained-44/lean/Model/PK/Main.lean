import Model.PK.Solution
namespace E2E
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] List.range List.finRange verifyProg readOff tOf

namespace PK
theorem mass_unifNat {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 :=
  mass_unif fun e => by have := congrArg List.length e; rw [List.length_range] at this; simp at this; omega
theorem mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 :=
  prodF_mass _ (fun _ => h) _
theorem mass_matLaw : matLaw.mass = 1 := by
  have := mass_draws (mass_unifNat (n := 8380417) (by omega)) 0 (16 * 256)
  unfold Dist.mass at this ⊢
  unfold matLaw
  rw [E_map]; exact this

theorem plant (ρ : Rho) (G : (Rho → Mat) → Rat) : xaLaw.E G = matLaw.E fun A => xaLaw.E fun xa => G (upd xa ρ A) := by
  have key : ∀ G : (Rho → Mat) → Rat, xaLaw.E G = matLaw.E fun A =>
      (prodF (setAt (fun _ => matLaw) ρ (Dist.pure fun _ _ => 0)) (fun _ _ _ => 0) (univ Rho)).E fun e => G (setAt e ρ A) :=
    fun G => prodF_extract (fun _ => matLaw) _ nodup_univ (mem_univ ρ) _ G
  rw [key]
  refine E_congr _ fun A => ?_
  rw [key]
  have e : ∀ (x : Rho → Mat) (A' : Mat), upd (setAt x ρ A') ρ A = setAt x ρ A := fun x A' => setAt_setAt x ρ A' A
  simp only [e]
  rw [E_const, mass_matLaw, Rat.one_mul]

theorem out_sysH {α : Type} (T : Prog Bytes Y α) (p : α → Bool) :
    (T.out sysH).Pr p = (T.run (lazy (univ Y)) []).E fun r => ind (p r.1) := by
  simp only [Dist.Pr, Prog.out, sysH, E_map, E_bind, E_pure]

noncomputable def ver (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) (E : Env) (k : Key) : Rat :=
  (((B E k).bind fun o => verifyProg E k o.1 o.2).out sysH).Pr id

theorem mlweOf_pr (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) (A : Mat) (t : List Fq) :
    (mlweOf B A t).Pr id = xaLaw.E fun xa => (unifT Sb).E fun sb => (unifT Rho).E fun ρ =>
      ver B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩ := by
  simp only [Dist.Pr, mlweOf, envLaw, ver, E_bind, E_map]

theorem ko_eq (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) :
    succKO B = matLaw.E fun A => keyLaw.E fun s => (mlweOf B A (tOf A s)).Pr id := by
  have l : succKO B = (unifT Sb).E fun sb => (unifT Rho).E fun ρ => keyLaw.E fun s => xaLaw.E fun xa =>
      ver B ⟨xa, sb⟩ ⟨ρ, tOf (xa ρ) s⟩ := by
    simp only [succKO, envLaw, E_bind, E_map]
    rw [E_comm]
    refine E_congr _ fun sb => ?_
    rw [E_comm]
    refine E_congr _ fun ρ => ?_
    rw [E_comm]; rfl
  have r : (matLaw.E fun A => keyLaw.E fun s => (mlweOf B A (tOf A s)).Pr id) =
      (unifT Sb).E fun sb => (unifT Rho).E fun ρ => keyLaw.E fun s => matLaw.E fun A => xaLaw.E fun xa =>
        ver B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, tOf A s⟩ := by
    simp only [mlweOf_pr]
    calc _ = keyLaw.E fun s => matLaw.E fun A => (unifT Sb).E fun sb => (unifT Rho).E fun ρ => xaLaw.E fun xa =>
          ver B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, tOf A s⟩ := by
          rw [E_comm]
          refine E_congr _ fun s => E_congr _ fun A => ?_
          rw [E_comm]
          exact E_congr _ fun sb => E_comm _ _ _
      _ = keyLaw.E fun s => (unifT Sb).E fun sb => (unifT Rho).E fun ρ => matLaw.E fun A => xaLaw.E fun xa =>
          ver B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, tOf A s⟩ := by
          refine E_congr _ fun s => ?_
          rw [E_comm]
          exact E_congr _ fun sb => E_comm _ _ _
      _ = _ := by
          rw [E_comm]
          exact E_congr _ fun sb => E_comm _ _ _
  rw [l, r]
  refine E_congr _ fun sb => E_congr _ fun ρ => E_congr _ fun s => ?_
  rw [plant ρ]
  refine E_congr _ fun A => E_congr _ fun xa => ?_
  rw [show upd xa ρ A ρ = A from if_pos rfl]; rfl

noncomputable def checkSol (sb : Sb) (A : Mat) (t : List Fq) (x : Sol) : Prog Bytes Y Bool :=
  (askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map fun y => decide (x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y))

theorem verify_le (E : Env) (k : Key) (o : Bytes × Bytes) (τ : Table Bytes Y) :
    ((verifyProg E k o.1 o.2).run (lazy (univ Y)) τ).E (fun r => ind r.1) ≤
      (((readOff E k o).bind (checkSol E.sb (E.xa k.ρ) k.t)).run (lazy (univ Y)) τ).E fun r => ind r.1 := by
  unfold verifyProg readOff
  cases h : sigW1 E k o.2 with
  | none => simp only [Prog.run, E_pure, ind_false]; exact E_nonneg _ fun _ => ind_nonneg _
  | some w1 =>
    simp only [E_run_bind, E_run_map, checkSol]
    refine E_mono _ fun r => E_mono _ fun u => ?_
    by_cases e : Sig.Encode.sigC o.2 = (bytesOf u.1).take 32
    · have ok := solOf_ok E k o.2 h r.1
      rw [e] at ok
      have ok' : Sol.Ok (E.xa k.ρ) k.t (Env.chal ⟨fun _ => E.xa k.ρ, E.sb⟩ u.1) (solOf E k o.2 w1 r.1) := ok
      rw [decide_eq_true ok']
      exact ind_le_one _
    · rw [decide_eq_false e]; exact ind_nonneg _

theorem flat_le (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) :
    (matLaw.E fun A => flatT.E fun t => (mlweOf B A t).Pr id) ≤ succSTM (stmOf B) := by
  have r : succSTM (stmOf B) = matLaw.E fun A => flatT.E fun t => xaLaw.E fun xa => (unifT Sb).E fun sb =>
      (unifT Rho).E fun ρ => ((B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩).run (lazy (univ Y)) []).E fun r =>
        (((readOff (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩ r.1).bind (checkSol sb A t)).run (lazy (univ Y)) r.2).E fun u => ind u.1 := by
    unfold succSTM
    rw [E_comm]
    refine E_congr _ fun A => ?_
    rw [E_comm]
    refine E_congr _ fun t => ?_
    rw [E_comm (d := xaLaw)]
    refine E_congr _ fun sb => ?_
    rw [out_sysH]
    simp only [stmOf, Prog.bind, Prog.run, E_bind, E_run_bind, checkSol, id]
  rw [r]
  refine E_mono _ fun A => E_mono _ fun t => ?_
  rw [mlweOf_pr]
  refine E_mono _ fun xa => E_mono _ fun sb => E_mono _ fun ρ => ?_
  rw [ver, out_sysH, E_run_bind]
  refine E_mono _ fun r => ?_
  have := verify_le (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩ r.1 r.2
  rw [show (Env.plant ⟨xa, sb⟩ ρ A).xa (Key.mk ρ t).ρ = A from if_pos rfl] at this
  exact this
end PK

theorem hopK : StmtK stmOf := fun B => by
  have h := PK.flat_le B
  rw [PK.ko_eq, advMLWE]
  grind

theorem muProg_budget (k : Key) (M : Bytes) : Budget (fun _ => 1) (muProg k M) 2 :=
  ⟨Nat.le_succ 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩

theorem stmOf_budget (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) {n : Nat} (h : ∀ E k, Budget (fun _ => 1) (B E k) n)
    (sb : Sb) (A : Mat) (t : List Fq) : Budget (fun _ => 1) (stmOf B sb A t) (n + 2) := fun _ _ _ _ =>
  (h _ _).bind fun o => by
    unfold readOff
    split
    · exact (muProg_budget _ _).bind (m := 0) fun _ => trivial
    · exact budget_fail _ _

theorem mlweOf_budget (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) {n : Nat} (h : ∀ E k, Budget (fun _ => 1) (B E k) n)
    (E : Env) (k : Key) : Budget (fun _ => 1) ((B E k).bind fun o => verifyProg E k o.1 o.2) (n + 3) :=
  (h _ _).bind fun o => by
    unfold verifyProg
    split
    · trivial
    · exact (muProg_budget _ _).bind (m := 1) fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩

end E2E
