import Common.Ladder.Statement.Counts
import Common.Ladder.Proof.Published
import Common.Tools.Calls
import Common.Tools.OracleTable
/-! # Counts for many keys, and collisions under a random oracle -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {S : Bytes → Type}

theorem calls_up {p : Prog Q R α} {o : Q → Bool} {n : ℕ} (h : p.Calls o n) :
    (p.via (Q' := Q ⊕ Bytes) (R' := Two R S) fun y => call (Sum.inl y)).Calls (Sum.elim o fun _ => false) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_up' (p : Prog Q R α) :
    (p.via (Q' := Q ⊕ Bytes) (R' := Two R S) fun y => call (Sum.inl y)).Calls Sum.isRight 0 :=
  Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun _ => .call_zero rfl _) (.none p 0)
theorem via_sum {g : (x : Q) → Prog Q' R' (R x)} {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {d n m : ℕ}
    (hg : ∀ x, (g x).Calls o' ((o₁ x).toNat + d * (o₂ x).toNat)) {p : Prog Q R α} (h₁ : p.Calls o₁ n) (h₂ : p.Calls o₂ m) :
    (p.via g).Calls o' (n + d * m) := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h₁ b) (h₂ b)
  | ask x k ih =>
    refine ((hg x).bind fun r => ih r (h₁.2 r) (h₂.2 r)).mono ?_
    have a := h₁.1; have b := Nat.mul_le_mul_left d h₂.1
    rw [Nat.mul_sub]; omega
theorem moreCounts : MoreCounts := by
  refine ⟨fun Q R Γ o G c d n qs g hk hs => ⟨fun B h pk => (Prog.Calls.each fun _ => hk).bind fun _ => (h _).map,
    fun B h pk => ⟨?_, ?_⟩, fun B h pk => ⟨?_, ?_⟩⟩, fun Z V ν χ L qh qs B h a _ => ?_⟩
  · refine ((calls_up (Prog.Calls.each fun _ => hk)).bind fun k => (via_sum (d := d) ?_ (h _).1 (h _).2).map).mono (by omega)
    rintro (y | x)
    · exact (Prog.Calls.call (o := Sum.elim o fun _ => false) (Sum.inl y)).mono (Nat.le_add_right _ _)
    · exact .ite (.call_zero rfl _) ((calls_up (hs _ _)).mono (by simp))
  · refine ((calls_up' _).bind fun k => (Prog.Calls.via (k := 1) ?_ (h _).2).map).mono (by omega)
    rintro (y | x)
    · exact .call_zero rfl _
    · exact .ite (.call_one _) ((calls_up' _).mono (Nat.zero_le _))
  · refine ((calls_up (Prog.Calls.each fun _ => hk)).bind fun k => (via_sum (d := d) ?_ (h _).1 (h _).2).map).mono (by omega)
    rintro ((y | x) | i)
    · exact (Prog.Calls.call (o := Sum.elim o fun _ => false) (Sum.inl y)).mono (Nat.le_add_right _ _)
    · exact .ite (.call_zero rfl _) ((calls_up (hs _ _)).mono (by simp))
    · trivial
  · refine ((calls_up' _).bind fun k => (Prog.Calls.via (k := 1) ?_ (h _).2).map).mono (by omega)
    rintro ((y | x) | i)
    · exact .call_zero rfl _
    · exact .ite (.call_one _) ((calls_up' _).mono (Nat.zero_le _))
    · trivial
  · exact (Sim.calls_sim (h _).1 (h _).2 []).bind fun r =>
      (Prog.Calls.recompute (k := 1) (Sim.calls_overlay r.2) ..).bind (b := 0) fun _ => trivial

theorem ro_has {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T : Common.Tab V}
    {r : V z × Common.Tab V}
    (hr : r ∈ (ro ν z T).support) : r.2 z = some r.1 ∧ ∀ y, y ≠ z → r.2 y = T y := by
  rw [(mem_ro ν hr).1]; exact ⟨update_self .., fun y e => update_of_ne e _ _⟩
theorem birthday_rom (n : ℕ) (B : P (Bytes × Bytes)) (h : B.Calls (fun _ => true) n) :
    collision World.rom.env (fun x => take 48 <$> World.rom.hash x) B ≤ (n + 2) ^ 2 / 2 ^ 384 := by
  let p : P Prop := B >>= fun y => call y.1 >>= fun o => call y.2 >>= fun o' => pure (y.1 ≠ y.2 ∧ take 48 o = take 48 o')
  have hp : p.Calls (fun _ => true) (n + 2) := h.bind fun _ => ⟨Nat.le_succ 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have b := ro_birthday (fun _ : Bytes => unif Out) (fun _ o => take 48 o) (γ := (1 : ℕ) / 2 ^ (8 * 48))
    (fun x z w _ => mean_take_set 48 (by norm_num) {take 48 w} 1 (by simp)) p (s₀ := 0) hp.law (fun _ => none)
    (by simp [Tab.size, Tab.dom])
  have e : collision World.rom.env (fun x => take 48 <$> World.rom.hash x) B =
      (mean (lawWith (ro fun _ : Bytes => unif Out) p fun _ => none) fun r => ind r.1).toReal :=
    (Env.pr_eq_mean (Env.random fun _ : Bytes => unif Out) p).trans (congrArg ENNReal.toReal (mean_pure _ _))
  rw [e]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((mean_mono _ fun r hr => ind_mono fun w => ?_).trans b).trans_eq ?_)
  · obtain ⟨y, -, hr⟩ := mem_bind.1 hr
    obtain ⟨u, hu, hr⟩ := mem_bind.1 hr
    obtain ⟨u', hu', hr⟩ := mem_bind.1 hr
    rw [mem_pure.1 hr] at w ⊢
    rw [lawWith_call] at hu hu'
    exact ⟨y.1.1, y.1.2, u.1, u'.1, w.1, ((ro_has _ hu').2 _ w.1).trans (ro_has _ hu).1, (ro_has _ hu').1, w.2⟩
  · rw [ind_neg (by simp), zero_add, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_add (by positivity) zero_le_two, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat, Nat.cast_zero, zero_add, Nat.cast_one, ← mul_assoc, ← sq, mul_one_div]
    push_cast; rfl
theorem birthday : Birthday := fun n => ⟨birthday_rom n, fun Z V ν B h => by
  refine le_trans (le_of_eq ((pr_aside ν _).trans (congrArg World.rom.Pr (aside_seq ν B fun ⟨_, _⟩ _ => rfl))))
    (birthday_rom n (aside ν B) ((sideOracles Z V ν).2.2.2.2 _ B n h))⟩
end Common.Ladder
