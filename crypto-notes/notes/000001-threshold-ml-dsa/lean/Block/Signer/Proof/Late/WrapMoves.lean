import Block.Signer.Proof.Late.WrapHost
import Common.Tools.Norm
import Common.Tools.Given
/-! # The wrapper's notes follow the signer and the first simulator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockSigner.Late.Wrap
open Moulin Moulin.IdealSigner
open Common Classical Function Finset
open Shared.Gauss
open Shared.Gauss.Four (ends_then ends_pure ends_map ends_any ends_bind)
open Shared.Gauss.Core (leaves_any' support_fixed)
attribute [local irreducible] ranked moved firstPassing

/-! ## Seeds and keys -/
theorem seed0_append (σ : State) (n sid d) : seed0 { σ with runs := σ.runs ++ [(n, ⟨sid, none, d⟩)] } = seed0 σ := by
  simp only [seed0, List.lookup_append]
  cases σ.runs.lookup 0 with
  | some x => rfl
  | none => simp only [Option.none_or, List.lookup_cons]; cases 0 == n <;> rfl
theorem lookup_put (l : List (ℕ × Run)) (n m : ℕ) (x : Run) : (l.map fun b => if b.1 = n then (n, x) else b).lookup m =
    if m = n then (l.lookup n).map fun _ => x else l.lookup m := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨a, y⟩ := b
    by_cases c : a = n <;> by_cases e : m = n <;> by_cases d : m = a <;>
      simp_all [List.lookup_cons, beq_eq_false_iff_ne.2, Ne.symm]
theorem seed0_setRun {σ : State} {n y} (h : σ.runs.lookup n = some y) (x : Run) :
    seed0 (σ.setRun n x) = if n = 0 then x.sd else seed0 σ := by
  simp only [seed0, State.setRun, lookup_put, h, eq_comm (a := 0)]; split_ifs <;> rfl
theorem seed0_same {σ : State} {n sid sd d} (h : σ.runs.lookup n = some ⟨sid, sd, d⟩) (d') :
    seed0 (σ.setRun n ⟨sid, sd, d'⟩) = seed0 σ := by
  rw [seed0_setRun h]; split_ifs with c
  exacts [by rw [seed0, ← c, h]; rfl, rfl]
theorem reduce_masked {A : Mat} {s : Pair} {κ : QuotientMask} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4)
    (h : ∀ c, (maskedImage A s κ c).val < 2 ^ 20 * q) : reduceQ (maskedImage A s κ) = image A s := funext fun c => by
  set y : ℤ := ∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat + s.2 c + q * (κ c).val with hy
  have ha (j k) : |(A c.divNat j k).valMinAbs| ≤ 4190208 := by
    have := ZMod.natAbs_valMinAbs_le (A c.divNat j k); rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have h1 : |∑ j, ringMul (fun k => (A c.divNat j k).valMinAbs) s.1 j c.modNat| ≤ 5 * (256 * (4190208 * 4)) :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ =>
      abs_ringMul_le (ha j) (size_le_iff_abs.1 hs.1) j _).trans (by simp))
  have h2 := size_le_iff_abs.1 hs.2 c
  have h3 := (κ c).2
  have hv : ((maskedImage A s κ c).val : ℤ) = y % Moulin.P := ZMod.val_intCast y
  have h4 := h c
  have e : ((maskedImage A s κ c).val : ℤ) = y := by
    have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
    have hq' : q = 8380417 := rfl
    have hP : ((Moulin.P : ℕ) : ℤ) = 16476570255361 := rfl
    rw [abs_le] at h1 h2
    rw [hq] at hy; rw [hP] at hv; rw [hq'] at h4
    omega
  rw [reduceQ, ← Int.cast_natCast, e, hy]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_ringMul, ZMod.coe_valMinAbs, ZMod.natCast_self,
    zero_mul, add_zero]
  rfl
theorem raised_val (t : Vec 6 Fq) (m : QuotientMask) (c) : ((((t c).val + q * (m c).val : ℕ) : Fp).val = (t c).val + q * (m c).val) ∧
    (t c).val + q * (m c).val < 2 ^ 20 * q := by
  have a : (t c).val < 8380417 := ZMod.val_lt _
  have b : (m c).val < 1048576 := (m c).2
  have lt : (t c).val + 8380417 * (m c).val < 2 ^ 20 * 8380417 := by omega
  exact ⟨ZMod.val_natCast_of_lt (lt.trans (by decide)), lt⟩
theorem keyOf_raised (rho A) (t : Vec 6 Fq) (m : QuotientMask) :
    keyOf rho (true, true) (fun c => ((t c).val + q * (m c).val : ℕ)) A = some (.of (rho, A) t, t) := by
  have e : reduceQ (fun c => ((t c).val + q * (m c).val : ℕ)) = t := funext fun c => by
    rw [reduceQ, (raised_val t m c).1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rw [keyOf, if_pos ⟨rfl, fun c => (raised_val t m c).1.trans_lt (raised_val t m c).2⟩, e]
theorem onto_of {p b m : ℕ} [NeZero p] [NeZero b] (h : b ^ m ≤ p ^ 10) (rho : Fin m → Fin b) : ∃ sd : Fin 12 → ZMod p, ∀ i : Fin m,
    Fin.ofNat b ((∑ j : Fin 10, (sd (j.castLE (by decide))).val * p ^ j.val) / b ^ i.val) = rho i := by
  let a := finFunctionFinEquiv rho
  let d : Fin 10 → Fin p := finFunctionFinEquiv.symm ⟨a.val, a.2.trans_le h⟩
  refine ⟨fun j => if c : j.val < 10 then ((d ⟨j, c⟩).val : ℕ) else 0, fun i => Fin.ext ?_⟩
  have e : ∑ j : Fin 10, (d j).val * p ^ j.val = a.val :=
    (finFunctionFinEquiv_apply d).symm.trans (congrArg Fin.val (Equiv.apply_symm_apply ..))
  rw [sum_congr rfl fun (j : Fin 10) _ => show _ = (d j).val * p ^ j.val by
    beta_reduce; rw [dif_pos (show (j.castLE (by decide : 10 ≤ 12)).val < 10 from j.2), ZMod.val_natCast_of_lt (d _).2]; rfl, e]
  exact (finFunctionFinEquiv_symm_apply_val a i).symm.trans (congrArg (fun f : Fin m → Fin b => (f i).val) (Equiv.symm_apply_apply ..))
theorem seed_fits (rho : Rho) : ∀ sd ∈ (given (unif LateSeed) (·.rho = rho)).support, sd.rho = rho := fun _ h => by
  obtain ⟨sd, e⟩ := onto_of (p := Moulin.P) (b := 256) (m := 32) (by decide +kernel) rho
  exact given_passes (test := fun sd : LateSeed => sd.rho = rho)
    (event_ne_zero_iff.2 ⟨sd, funext e, PMF.mem_support_uniformOfFintype _⟩) h

/-! ## The steps -/
variable [S : Setting]
theorem ends_digest {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {h : Bytes → Prog Z V Out} {H : Bytes → Out}
    (e : ∀ x, fixed g (h x) = .pure (H x)) (pk m) : Four.Ends g (digest h pk m) (· = muAt H pk m) := fun a ha => by
  rwa [fixed_digest e, fixed_mu, PMF.mem_support_pure_iff] at ha
theorem moves_commit {H E σ σ' no j m r p y pk t} (k : σ.key = some (pk, t)) (a : held σ' = held σ)
    (b : σ'.log = (m, muAt H pk m) :: σ.log) : Moves H E σ σ' (.commit no j m r p) y :=
  ⟨a, fun B => by rw [k, b]; exact congrArg (B.note · _ y) (Hop.eval_map ..)⟩
theorem after_publish (E : Rho → Mat) (σ : State) {sd} (e : seed0 σ = some sd) (y) :
    Hop.eval E (after (held σ) .publish (some y)) = (seed0 σ, keyOf sd.rho y.1 y.2 (E sd.rho)) := by
  simp only [held, after, e, Hop.eval_map, Hop.eval_call, Option.getD_some]
theorem answer_moves (g : (z : Oracle) → z.Answer) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (x : Call) (σ : State)
    (hv : ∀ k ∈ σ.key, ValidKey k.1.A k.2 s) : Four.Ends g (answer S.D S.R S.C s x σ) fun y => (∀ k ∈ y.2.key, ValidKey k.1.A k.2 s) ∧
      Moves (fun x => g (.hash x)) (fun r => g (.expandA r)) σ y.2 x y.1 := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact ends_map (ends_any _) fun _ _ => ⟨hv, rfl, fun _ => rfl⟩
  · split_ifs
    exacts [ends_then fun _ => ends_pure ⟨hv, Prod.ext (seed0_append ..) rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    exacts [ends_then fun _ => ends_pure ⟨hv, Prod.ext (seed0_setRun ‹_› _) rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    exacts [ends_then fun _ => ends_then fun _ => ends_pure ⟨hv, Prod.ext (seed0_same ‹_› _) rfl, fun _ => rfl⟩,
      ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    rename_i sd _ e _
    have e' : seed0 σ = some sd := by rw [seed0, e]; rfl
    refine ends_bind (P := (· = g (.expandA sd.rho))) (ends_pure (g := g) rfl) fun A eA => ends_then fun m =>
      ends_pure ⟨fun k hk => ?_, ?_, fun _ => rfl⟩
    · obtain ⟨kept, rfl⟩ := Option.ite_none_right_eq_some.1 hk |>.imp_right Option.some.inj
      exact ⟨hs, (reduce_masked hs kept.2).symm⟩
    · subst eA
      refine Eq.trans (congrArg (Prod.mk (seed0 σ)) ?_) (after_publish _ σ e' _).symm
      rw [keyOf]
  · split_ifs
    exacts [ends_then fun _ => ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    split_ifs
    exacts [ends_then fun _ => ends_then fun _ => ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    split_ifs
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    exact ends_bind (ends_digest (H := fun x => g (.hash x)) (fun _ => rfl) _ _) fun mu e => ends_then fun _ =>
      ends_pure ⟨hv, moves_commit ‹_› rfl (congrArg (fun mu => (_, mu) :: σ.log) e)⟩
  · refine ends_pure ?_
    split <;> exact ⟨hv, rfl, fun _ => rfl⟩
  · refine ends_pure ?_
    split
    · split_ifs <;> exact ⟨hv, rfl, fun _ => rfl⟩
    · exact ⟨hv, rfl, fun _ => rfl⟩
/-- ExpandA as the simulator answers it. -/
def matrixAt (g : Fixed) (i : Instance) (r : Rho) : Mat := if r = i.1.1 then i.1.2 else g (.inr (.expandA r))
theorem simulate_moves (g : Fixed) (i : Instance) {sd : LateSeed} (hs : sd.rho = i.1.1) (x : Call) (σ : State) (T : Table)
    (hv : ∀ y ∈ seed0 σ, y = sd) : Four.Ends g (BlockSigner.simulate S.D S.R S.C i sd x (σ, T)) fun y => (∀ z ∈ seed0 y.2.1, z = sd) ∧
      Moves (seenH g T) (matrixAt g i) σ y.2.1 x y.1 := by
  rcases x with (y | r | ⟨a, d⟩) | _ | n | _ | _ | _ | _ | ⟨no, j, m, r, p⟩ | _ | _
  case commit =>
    rcases commit_cases i sd no j m r p σ T with e | ⟨-, pk, t, τ, hk, e⟩ <;> rw [e]
    · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    exact ends_bind (ends_digest (read_at g T) _ _) fun mu e => ends_then fun _ => ends_then fun _ => ends_then fun _ =>
      ends_then fun _ => ends_pure ⟨hv, moves_commit hk rfl (congrArg (fun mu => (_, mu) :: σ.log) e)⟩
  all_goals simp only [BlockSigner.simulate]
  · exact ends_map (ends_any _) fun _ _ => ⟨hv, rfl, fun _ => rfl⟩
  · split_ifs
    exacts [ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_map (ends_any _) fun _ _ => ⟨hv, rfl, fun _ => rfl⟩]
  · exact ends_map (ends_any _) fun _ _ => ⟨hv, rfl, fun _ => rfl⟩
  · split_ifs
    exacts [ends_then fun _ => ends_pure ⟨(seed0_append ..).symm ▸ hv, Prod.ext (seed0_append ..) rfl, fun _ => rfl⟩,
      ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    rename_i e
    split_ifs with c
    · exact ends_pure ⟨fun z hz => by rw [seed0_setRun e, if_pos c] at hz; exact (Option.some.inj hz).symm,
        Prod.ext (seed0_setRun e _) rfl, fun _ => rfl⟩
    · exact ends_then fun _ => ends_pure ⟨fun z hz => by rw [seed0_setRun e, if_neg c] at hz; exact hv z hz,
        Prod.ext (seed0_setRun e _) rfl, fun _ => rfl⟩
  · split
    exacts [ends_then fun _ => ends_pure ⟨(seed0_same ‹_› _).symm ▸ hv, Prod.ext (seed0_same ‹_› _) rfl, fun _ => rfl⟩,
      ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    rename_i sd' _ e _
    have e' : seed0 σ = some sd := by have : seed0 σ = some sd' := by rw [seed0, e]; rfl
                                      rw [this, hv sd' this]
    refine ends_then fun m => ends_pure ⟨hv, Prod.ext rfl ?_, fun _ => rfl⟩
    simp only [held, after, e', Hop.eval_map, Hop.eval_call, Option.getD_some, keyOf_raised, hs, matrixAt, if_true]
  · split_ifs
    exacts [ends_then fun _ => ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    swap; · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
    split_ifs
    exacts [ends_then fun _ => ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    exacts [ends_then fun _ => ends_pure ⟨hv, rfl, fun _ => rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
  · split
    · split_ifs
      exacts [ends_then fun b => ends_pure ⟨hv, rfl, fun _ => by cases b <;> rfl⟩, ends_pure ⟨hv, rfl, fun _ => rfl⟩]
    · exact ends_pure ⟨hv, rfl, fun _ => rfl⟩
end BlockSigner.Late.Wrap
