import Gyre.Async.Proof.Signing.Run
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] {n : ℕ}

def KeysAlike (τ τ₁ : Place (V L) → V L) : Prop :=
  (∀ s b i l, τ₁ (.key s b i l) = τ (.key s b i l)) ∧ ∀ s b i l, τ₁ (.offset s b i l) = τ (.offset s b i l)
theorem keys_congr {τ τ₁ : Place (V L) → V L} (h : ∀ s b i l, τ₁ (.key s b i l) = τ (.key s b i l)) (s : Sid ℕ (V L))
    (b i : ℕ) : keys τ₁ s b i = keys τ s b i := by
  simp only [keys, h]
theorem hid_congr {τ τ₁ : Place (V L) → V L} (h : KeysAlike τ τ₁) : hid τ₁ = hid τ := by
  funext s b i l
  simp only [hid, keys_congr h.1, h.2]
theorem right_congr (p : Setup L) {τ τ₁ : Place (V L) → V L} (h : KeysAlike τ τ₁) : p.Right τ₁ = p.Right τ := by
  funext s b i l h' x
  simp only [Setup.Right, keys_congr h.1, h.2]

def bump (d : L) : Place (V L) → V L
  | .offset .. => Pi.single 0 d
  | _ => 0
def strip (τ : Place (V L) → V L) : Place (V L) → V L
  | .offset .. => 0
  | x => τ x

theorem diag_inj : Function.Injective (diag : L → V L) := fun a b e => by
  have := congrFun e 0
  simpa [diag] using this
theorem lt_q {x : ℕ} (h : x < 300) : x < q := lt_trans h (by decide)
theorem natCast_ne {x y : ℕ} (hx : x < q) (hy : y < q) (h : x ≠ y) : (x : Fq) ≠ y := by
  intro e
  apply h
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
theorem lag_ne_zero (p : Setup L) {s : Sid ℕ (V L)} {h : ℕ} (hn : s.n ≤ 128) (hf : s.f < s.n)
    (hh : h = 0 ∨ p.pair s h h) : p.lag s h ≠ 0 := by
  have hq : (q : ℕ) = 8380417 := rfl
  obtain ⟨h1, hc⟩ : h ≤ s.n ∧ (h ≠ 0 → (s.party h).any p.cor = false) := by
    rcases hh with rfl | hh
    · exact ⟨Nat.zero_le _, fun e => (e rfl).elim⟩
    have := hh h (by simp)
    cases e : s.party h with
    | none => simp [e] at this
    | some pt =>
      refine ⟨?_, fun _ => by simpa [e] using this⟩
      unfold Sid.party Committee.party at e
      split_ifs at e with h0
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 e
      unfold Sid.n Committee.n
      omega
  unfold Setup.lag Hiding.lag Nodes.w
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨l, hl, e⟩ := List.mem_map.1 h0
  obtain ⟨hl1, hl2⟩ := List.mem_filter.1 hl
  have hl0 : l ≠ 0 := by simpa using hl2
  rcases List.mem_cons.1 hl1 with rfl | hl3
  · exact hl0 rfl
  obtain ⟨hlq, hne⟩ : l < 300 ∧ h ≠ l := by
    rcases List.mem_append.1 hl3 with hC | hR
    · obtain ⟨hs, hc'⟩ := List.mem_filter.1 hC
      have := List.mem_range'_1.1 hs
      refine ⟨by omega, fun ehl => ?_⟩
      subst ehl
      simp [hc hl0] at hc'
    · have := List.mem_range'_1.1 hR
      omega
  have hh300 : h < 300 := by omega
  refine mul_ne_zero ?_ ?_ e
  · exact sub_ne_zero.2 (natCast_ne (lt_q hh300) (lt_q hlq) hne)
  · unfold Nodes.invDiff
    rw [if_neg (by omega)]
    simp only [nodes, Nat.sub_zero, neg_ne_zero, ne_eq, inv_eq_zero]
    have := natCast_ne (x := l) (y := 0) (lt_q hlq) (by decide) hl0
    simpa using this

theorem count_calls {Qu σ' β : Type} {Re : Qu → Type} (h : (x : Qu) → σ' → Re x × σ') (c : Qu → Bool) :
    ∀ (n : ℕ) (p : Coin.Prog Qu Re β) (s : σ') (m : ℕ), p.Calls c m →
      ∑ j ∈ Finset.range n, (if ∃ x ∈ (stage h p s j).head, c x = true then (1 : ENNReal) else 0) ≤ m
  | 0, _, _, _, _ => by simp
  | n + 1, p, s, m, hp => by
    rw [Finset.sum_range_succ']
    cases p with
    | ret b =>
      have hst : ∀ j, stage h (.ret b) s j = ⟨.ret b, s⟩ := fun j => Function.iterate_fixed rfl j
      simp [hst, Cfg.head]
    | coin k f =>
      have hst : ∀ j, stage h (.coin k f) s j = ⟨.coin k f, s⟩ := fun j => Function.iterate_fixed rfl j
      simp [hst, Cfg.head]
    | ask x k =>
      have hst : ∀ j, stage h (.ask x k) s (j + 1) = stage h (k (h x s).1) (h x s).2 j := fun j =>
        Function.iterate_succ_apply _ _ _
      simp only [hst]
      have ih := count_calls h c n (k (h x s).1) (h x s).2 (m - (c x).toNat) (hp.2 _)
      have hx := hp.1
      have h0 : (stage h (.ask x k) s 0).head = some x := rfl
      rw [h0]
      cases hcx : c x with
      | false =>
        simp only [hcx, Bool.toNat_false, Nat.sub_zero] at ih
        simpa [hcx] using ih
      | true =>
        simp only [hcx, Bool.toNat_true] at ih hx
        simp only [Option.mem_def, Option.some.injEq, exists_eq_left', hcx, if_true]
        calc _ ≤ ((m - 1 : ℕ) : ENNReal) + 1 := add_le_add ih le_rfl
          _ = m := by norm_cast; omega
end Gyre.Async.Base
