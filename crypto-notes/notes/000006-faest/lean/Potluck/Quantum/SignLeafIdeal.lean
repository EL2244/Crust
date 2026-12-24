import Potluck.Spec.QuantumSignSanity
import Potluck.Quantum.SignLeafPrp
import Faest.Proof.IdealGsEqual
/-! `ε_leaf` for an ideal cipher: on each level, two different keys are used at new points. -/
namespace Faest.Quantum.Sign.Leaf
open Prog hiding pure bind
open Ctx Ideal Ideal.Gs Ideal.Gs.Eq
variable {C : Ctx} {iv : BitVec 128}

/-- The table has been read only at tweaks below `τ`. -/
def Below (iv : BitVec 128) (τ : Nat) (t : Tab C.P.lam 128) : Prop := ∀ e ∈ t, ∃ u < τ, e.x ∈ pts iv u

theorem pair_hit (hP : ParamsOK C.P) {τ : Nat} (hτ : τ < 2 ^ 16) {t : Tab C.P.lam 128} (ht : WF t) (hb : Below iv τ t) {k k' : C.Key} (hk : k ≠ k')
    {β : Type} (g : BitVec (4 * C.P.lam) → β) {u : Rat} (hg : ∀ c, avg (fun s => ind (g s = c)) ≤ u) :
    cexp t (fun E => ind (g ((C.withE E).prg k iv τ _) = g ((C.withE E).prg k' iv τ _))) ≤ 3 / 2 * u := by
  have hm := blk_le hP (Nat.le_refl 4)
  rw [← cexp_const ht (3 / 2 * u)]
  refine cexp_fix ht (pairs [k'] (pts iv τ)) fun t' E₀ ht' hin _ _ _ hE₀ => ?_
  rw [cexp_const ht']
  refine Rat.le_trans (cexp_mono (g := fun E => ind (g (Ctx.join _ 0 (((pts iv τ).map fun x => (k, x)).map fun u => E.enc u.1 u.2)) =
    g ((C.withE E₀).prg k' iv τ _))) fun E _ hE => ind_mono fun h => ?_) ?_
  · rw [List.map_map, ← prg_congr (E := E) hm fun x hx => hE₀ E hE (k', x) (mem_pairs.2 ⟨.head _, hx⟩), ← h]
    exact congrArg g (prg_join k τ hm).symm
  have inP {u x} (hu : u ≤ τ) (hx : x ∈ pts iv u) : x ∈ (List.range (τ + 1)).flatMap (pts iv) :=
    List.mem_flatMap.2 ⟨u, List.mem_range.2 (by omega), hx⟩
  refine Rat.le_trans (cexp_win ht' (P := (List.range (τ + 1)).flatMap (pts iv)) (m := 2 ^ 22) (fun e he => ?_) ?_ (by decide) ?_ ?_ ?_
    (F := fun b => ind (g (Ctx.join _ 0 b) = g ((C.withE E₀).prg k' iv τ _))) fun _ => ind_nonneg _) ?_
  · rcases hin e he with h | h
    · obtain ⟨u, hu, hx⟩ := hb e h; exact inP (by omega) hx
    · exact inP (Nat.le_refl _) (mem_pairs.1 h).2
  · rw [flat_length, List.length_range]; omega
  · exact nodup_map_of_inj (pts_nodup (by omega)) fun _ _ h => (Prod.mk.inj h).2
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
    exact inP (Nat.le_refl _) hx
  · intro e he hu
    obtain ⟨x, hx, h⟩ := List.mem_map.1 hu
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hin e he with h | h
    · obtain ⟨u, hu, hy⟩ := hb e h
      have := pts_inj (by omega) (by omega) hy (h2 ▸ hx)
      omega
    · exact hk (h1.trans (List.mem_singleton.1 (mem_pairs.1 h).1))
  · have hQ : ((pts iv τ).map fun x => (k, x)).length = 32 := by rw [List.length_map]; exact pts_length _
    rw [unif_join _ hQ hm fun s => ind (g s = g ((C.withE E₀).prg k' iv τ _)), hQ]
    exact mul_le_mul' (Rat.le_trans slack (by decide +kernel)) (hg _) (avg_nonneg fun _ => ind_nonneg _) (by decide +kernel)

theorem last_rare (uh c) : avg (fun s => ind (walk C iv uh 0 s = c)) ≤ 1 / 2 ^ C.P.lam := by
  have n : C.P.lam ≤ C.P.ncom ∧ C.P.ncom ≤ 3 * C.P.lam := by unfold Params.ncom; split <;> omega
  refine Rat.le_trans (Std.le_of_eq ?_) (Tight.Early.inv_pow_le n.1)
  simp only [walk]
  split
  · exact avg_ind_setWidth_eq (by omega) c
  · rw [si_halves C.P.lam (3 * C.P.lam) (by omega) fun x y => ind ((C.leafHash uh x y).setWidth _ = c)]
    exact (avg_congr fun x => (Reg.xor_left _ fun y : BitVec (3 * C.P.lam) => ind (y.setWidth _ = c)).trans
      (avg_ind_setWidth_eq n.2 c)).trans (avg_const _)

theorem guess_key (c : C.Key) : avg (fun k => ind (k = c)) = 1 / 2 ^ C.P.lam := by
  have := avg_ind_eq c
  rwa [card_bitVec, Rat.natCast_pow] at this

/-- The commitment below the key `k`, which is `n` levels above the leaf. -/
def down (E : C.Ciph) (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (n : Nat) (k : C.Key) : C.Com := walk (C.withE E) iv uh n ((C.withE E).prg k iv (above C n) _)

theorem down_rare (hP : ParamsOK C.P) (hL : C.P.L ≤ 2 ^ 16) (uh : BitVec (3 * C.P.lam)) : ∀ n ≤ C.P.L.log2, ∀ {t : Tab C.P.lam 128}, WF t → Below iv (above C n) t →
    ∀ {k k' : C.Key}, k ≠ k' → cexp t (fun E => ind (down E iv uh n k = down E iv uh n k')) ≤ (n + 1 : Nat) * (3 / 2 * (1 / 2 ^ C.P.lam)) := by
  have u := Rat.le_of_lt (Tight.Early.inv_pow_pos C.P.lam)
  have lt (n) : above C n < 2 ^ 16 := by have := Nat.div_le_self C.P.L (2 ^ n); unfold above; omega
  intro n
  induction n with
  | zero =>
    intro _ t ht hb k k' hk
    rw [show ((0 + 1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    exact pair_hit hP (lt 0) ht hb hk (walk C iv uh 0) (last_rare uh)
  | succ n ih =>
    intro hn t ht hb k k' hk
    have big := Marked.L_big hP
    have two : 2 ≤ C.P.L / 2 ^ n := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos n), Nat.mul_comm, ← Nat.pow_succ]; exact (Nat.le_log2 (by omega)).1 hn
    have up : above C (n + 1) < above C n := by simp only [above, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; omega
    let g (s : BitVec (4 * C.P.lam)) : C.Key := s.extractLsb' (if above C n % 2 = 1 then 0 else C.P.lam) _
    let ch (E : C.Ciph) (k : C.Key) := g ((C.withE E).prg k iv (above C (n + 1)) _)
    have B0 : (0 : Rat) ≤ (n + 1 : Nat) * (3 / 2 * (1 / 2 ^ C.P.lam)) :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide +kernel) u)
    have a := pair_hit hP (lt (n + 1)) ht hb hk g fun c => Std.le_of_eq ((Reg.extract (m := 4 * C.P.lam) _ C.P.lam (by split <;> omega)
      fun κ => ind (κ = c)).trans (guess_key c))
    refine Rat.le_trans (cexp_fix (G := fun E => ind (ch E k = ch E k') + (n + 1 : Nat) * (3 / 2 * (1 / 2 ^ C.P.lam))) ht
      (pairs [k, k'] (pts iv (above C (n + 1)))) fun t' E₀ ht' hin _ _ _ hE₀ => ?_) ?_
    · have same (E) (hE : Agrees E t') (κ) (h : κ ∈ [k, k']) : ch E κ = ch E₀ κ :=
        congrArg g (prg_congr (blk_le hP (Nat.le_refl 4)) fun x hx => hE₀ E hE (κ, x) (mem_pairs.2 ⟨h, hx⟩))
      by_cases e : ch E₀ k = ch E₀ k'
      · refine cexp_mono fun E _ hE => ?_
        rw [ind_true ((same E hE k (by simp)).trans (e.trans (same E hE k' (by simp)).symm))]
        exact Rat.le_trans (ind_le_one _) (by clear a; grind)
      · refine Rat.le_trans (cexp_mono (g := fun E => ind (down E iv uh n (ch E₀ k) = down E iv uh n (ch E₀ k'))) fun E _ hE =>
          ind_mono fun h => ?_) (Rat.le_trans (ih (by omega) ht' (fun x hx => ?_) e) ?_)
        · rw [← same E hE k (by simp), ← same E hE k' (by simp)]; exact h
        · rcases hin x hx with h | h
          · obtain ⟨v, hv, hy⟩ := hb x h; exact ⟨v, by omega, hy⟩
          · exact ⟨_, up, (mem_pairs.1 h).2⟩
        · rw [cexp_add, cexp_const ht']
          have := cexp_nonneg (t := t') (f := fun E => ind (ch E k = ch E k')) fun _ => ind_nonneg _
          clear a; grind
    · rw [cexp_add, cexp_const ht, Rat.natCast_add (n + 1), show ((1 : Nat) : Rat) = 1 from rfl, Rat.add_mul, Rat.one_mul, Rat.add_comm]
      exact Rat.add_le_add_left.2 a

end Faest.Quantum.Sign.Leaf
namespace Faest.Quantum.Sanity
open Prog hiding pure bind
open Sign Sign.Leaf Ideal

theorem idealLeaf : IdealLeaf := fun s T b => by
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  have hD : (faest s T b).P.L.log2 ≤ 15 ∧ (faest s T b).P.L ≤ 2 ^ 16 := by
    show s.params.L.log2 ≤ 15 ∧ s.params.L ≤ _; clear hP T; cases s <;> decide +kernel
  dsimp only
  generalize faest s T b = C at *
  have u := Tight.Early.inv_pow_pos C.P.lam
  have e (E : C.Ciph) (iv uh r) : firstLeaf (C.withE E) iv uh r = down E iv uh C.P.L.log2 r := by
    have := walk_real (C := C.withE E) hP iv uh r _ (Nat.le_refl _)
    rw [above_top (C := C.withE E) hP, Ctx.fullKeys_zero (C := C.withE E) hP] at this
    rw [down, above_top hP]; exact this.symm
  have f (E : C.Ciph) : leafClash (C.withE E) = avg fun iv => avg fun uh : BitVec (3 * C.P.lam) => avg fun r : C.Key => avg fun r' : C.Key =>
      ind (down E iv uh C.P.L.log2 r = down E iv uh C.P.L.log2 r') := by simp only [clash_eq, e]
  simp only [f, ← cexp_nil, cexp_avg]
  refine avg_le fun iv => avg_le fun uh => avg_le fun r => ?_
  refine Rat.le_trans (avg_mono (g := fun r' => ind (r' = r) + 16 * (3 / 2 * (1 / 2 ^ C.P.lam))) fun r' => ?_) ?_
  · by_cases h : r' = r
    · rw [ind_true h]; exact cexp_le WF.nil fun _ _ _ => Rat.le_trans (ind_le_one _) (by grind)
    · rw [ind_false h, Rat.zero_add]
      exact Rat.le_trans (down_rare hP hD.2 uh _ (Nat.le_refl _) WF.nil nofun (Ne.symm h)) (Rat.mul_le_mul_of_nonneg_right
        (Rat.natCast_le_natCast.2 (show _ ≤ 16 by omega)) (by grind))
  · rw [avg_add, avg_const, guess_key]; grind

end Faest.Quantum.Sanity
