import Complete.PermStmt
import Complete.Final
import Runs.PermCalls
/-! Completeness over the random permutation. -/
namespace MlDsa.Complete
open Skel Skel.Q Skel.Dist Signer Signer.Join Sponge Processor OnBinary
open OnProgram (entry fine)

theorem budget_each {C A α : Type} {T : Prog (C ⊕ PQ) A α} {c d : C → Nat} {n ℓ : Nat} (h : T.Budget (onCmd c) 0) (h' : T.Budget (onCmd d) n)
    (hn : n ≤ ℓ) : T.Budget (onCmd fun x => c x + (d x - ℓ)) 0 := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih =>
    refine ⟨?_, fun a => (ih a ((h.2 a).mono (Nat.sub_le ..)) (h'.2 a) (by omega)).mono (Nat.zero_le _)⟩
    have := h.1; have := h'.1
    cases q <;> simp only [onCmd] at * <;> omega
  | coin e k ih => exact fun b hb => ih b (h b hb) (h' b hb) hn
theorem ends_true {Q A α : Type} (T : Prog Q A α) : Ends (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact fun b _ => ih b
attribute [local irreducible] Fips.verify in
theorem empty_lost (O : Lang.Oracle) (M : Octets) (w : Signer.World) : ind (empty w) ≤ pv O ind (lost M w) := by
  let g := fun ((g, ext, m, σ) : Nat × Bool × Bytes × Bytes) =>
    let pk := (w.keys.getD g ([], [])).1
    let M' := if ext then M.nat else m
    ext && m.length == 64 && σ == [] || (!ext || m == Lang.stream O .shake256 (Lang.stream O .shake256 pk 64 ++ M.nat) 64) && Params.signs M' &&
      PPf.verifyO O pk M' σ != some true
  rw [pv_gives O (P := lost M w) (a := w.fault || w.keys.any (·.1 == []) || (w.log.map g).or) (Gives.bind (x := w.log.map g) (Orc.gives_mapM _ fun _ _ =>
    (Lang.hash_gives ..).bind ((Lang.hash_gives ..).bind ((PPf.gives_verify ..).bind rfl))) (by exact rfl))]
  cases e : empty w
  · exact ind_nonneg _
  refine le_of_eq' (congrArg ind (Eq.symm ?_))
  simp only [empty, Bool.or_eq_true, List.any_eq_true] at e
  simp only [Bool.or_eq_true, List.any_eq_true, List.or, List.mem_map]
  refine e.imp_right fun ⟨⟨i, ext, m, σ⟩, a, b⟩ => ⟨_, ⟨_, a, rfl⟩, ?_⟩
  cases ext
  · simp only [Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq] at b
    simp [g, b.1, b.2, PPf.verifyO]
  · simp only [if_true, Bool.and_eq_true, beq_iff_eq] at b
    simp [g, b.1, b.2]
theorem wins_lost {C : Type} (st : Signer.World → C → Orc (Ans × Signer.World)) (A : Prog C Ans Octets) :
    Processor.wins st {} (fun _ w => .ret (empty w)) A ≤ Processor.wins st {} lost A := by
  rw [Join.wins_eq, Join.wins_eq]
  refine V_le fun O => ?_
  rw [pv_bind, pv_bind]
  exact pv_mono O (fun r : Octets × Signer.World => empty_lost O r.1 r.2) _
theorem answersP {a : Nat} (ha : Light a entry) : AnswersP (resultsOn (signer entry) entry OnBinary.place) (unfit (signer entry) entry) a :=
  fun A q k n ℓ h0 hq hk hn hl => by
  have hB := fun i => (carried i).1
  have hX := Processor.programs_play (signer entry) entry
  obtain ⟨t, b⟩ := transfers (fun w c => step (Processor.programs (signer entry) entry c.2) w c.1) (fun (_ : Octets) w => .ret (empty w)) (depth ℓ) {}
    (fun p => (Cmd.xof p, idle)) .y chunkOf Held (fun c => a * (c.1.isMake + c.1.isSign) + c.1.bytes / 136)
    (fun c => unfit (signer entry) entry c.2 c.1 + c.1.isXof + (c.1.bytes - ℓ)) (fun _ => True) 0 (fun _ _ => rfl) (fun _ => rfl) ⟨good_start, nofun⟩
    (fun π w c => step_spends fine hB ha _ w c) (fun _ _ _ _ _ => .ret trivial 0) (retag (toSponge binSponge) A) q (a * (k + n) + ℓ / 136)
    (retag_budget hq) (retag_budget (budget_mix (fun c => by cases c <;> simp [onCmd]) hk hn hl))
    (retag_budget (budget_each h0 hl (Nat.le_refl _))) (ends_true _)
  have z := (b (fun c => unfit (signer entry) entry c.2 c.1) 0 0 (fun _ => Nat.le_refl 0) (retag_budget (budget_less h0))).mono (m := 0) (by simp)
  have p := answers _ hX _ (4 * q) k n z
    ((b _ 0 1 (fun _ => Nat.le_refl 1) (retag_budget (budget_le (fun c => by cases c <;> simp [onCmd]) h0))).mono (by omega))
    ((b _ k 0 (fun _ => Nat.le_refl 0) (retag_budget hk)).mono (by omega)) ((b _ n 0 (fun _ => Nat.le_refl 0) (retag_budget hn)).mono (by omega))
  refine Rat.le_trans (to_oracles fine hB sponged _ A h0) (Rat.le_trans t ?_)
  rw [Nat.add_zero, ← Nat.add_assoc]
  refine Rat.add_le_add_right.2 (Rat.le_trans ?_ p)
  exact wins_lost _ _
/-- A signer that never signs fails the statement. -/
theorem mute : ¬ AnswersP (fun _ (_ : Unit) e _ => .ret [.reply (if e = .keygen then [1] else []) []]) (fun _ _ => 0) Params.permCalls := fun h => by
  have z := h (.ask (.inl (.make, ())) fun _ => .ask (.inl (.sign 0 false false [0] fun _ => 0, ())) fun _ => .ret []) 0 1 1 1
    ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩ ⟨Nat.le_refl 0, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩
    ⟨Nat.le_refl 1, fun _ => ⟨Nat.le_refl 0, fun _ => trivial⟩⟩ ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩
    ⟨Nat.zero_le 1, fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩
  refine absurd (Rat.le_trans (le_of_eq' ?_) z) (show ¬ (1 : Rat) ≤ _ by decide +kernel)
  refine Eq.symm ((E_congr _ (g := fun _ => 1) fun π => (run_pv _ ind _).trans ?_).trans perms_mass)
  simp only [Prog.via, Signer.step, Prog.map, Prog.bind, pv]
  exact (E_congr _ (g := fun _ => 1) fun _ => rfl).trans (mass_unif (Problems.PF.univ_ne (α := Seed) (h := ⟨fun _ => 0⟩)))
end MlDsa.Complete
