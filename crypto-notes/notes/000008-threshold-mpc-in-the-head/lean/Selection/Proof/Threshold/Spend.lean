import Selection.Proof.Threshold.Basic
/-! Weighted counts of calls, with a potential. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Faest.Group (lazily)
variable {S S' : Sig} {α β σ : Type}

abbrev one (b : Bool) : Nat := if b then 1 else 0

/-- On every path, the weights of the calls and `Φ` of the output add up to at most `n`. -/
def Spend (c : S.Q → Nat) (Φ : α → Nat) : Prog S α → Nat → Prop
  | .pure a, n => Φ a ≤ n
  | .unif _ k, n => ∀ i, Spend c Φ (k i) n
  | .query q k, n => c q ≤ n ∧ ∀ r, Spend c Φ (k r) (n - c q)

abbrev Cost (c : S.Q → Nat) (a : Prog S α) (n : Nat) : Prop := Spend c (fun _ => 0) a n

variable {c : S.Q → Nat} {Φ : α → Nat} {a : Prog S α} {n : Nat}

theorem cost_iff {p : S.Q → Bool} : Cost (fun q => one (p q)) a n ↔ a.AtMost p n := by
  induction a generalizing n with
  | pure a => exact ⟨fun _ => trivial, fun _ => Nat.zero_le _⟩
  | unif j k ih => exact forall_congr' fun i => ih i
  | query q k ih =>
    rw [atMost_query]
    show _ ∧ _ ↔ _
    cases h : p q <;> simp [one, ih, h]

theorem Spend.add {c' Φ' n'} (h : Spend c Φ a n) (h' : Spend c' Φ' a n') :
    Spend (fun q => c q + c' q) (fun x => Φ x + Φ' x) a (n + n') := by
  induction a generalizing n n' with
  | pure a => exact Nat.add_le_add h h'
  | unif j k ih => exact fun i => ih i (h i) (h' i)
  | query q k ih =>
    refine ⟨Nat.add_le_add h.1 h'.1, fun r => ?_⟩
    have e : n + n' - (c q + c' q) = n - c q + (n' - c' q) := by have := h.1; have := h'.1; omega
    exact e ▸ ih r (h.2 r) (h'.2 r)

theorem Spend.mono {c' Φ' n'} (h : Spend c Φ a n) (hc : ∀ q, c' q ≤ c q) (hΦ : ∀ x m, Φ x ≤ m → Φ' x ≤ m + (n' - n))
    (hn : n ≤ n') : Spend c' Φ' a n' := by
  suffices ∀ n k, Spend c Φ a n → (∀ x m, Φ x ≤ m → Φ' x ≤ m + k) → Spend c' Φ' a (n + k) by
    have := this n _ h hΦ
    rwa [Nat.add_sub_cancel' hn] at this
  clear h hΦ hn
  induction a with
  | pure a => exact fun n k h hΦ => hΦ a n h
  | unif j f ih => exact fun n k h hΦ i => ih i n k (h i) hΦ
  | query q f ih =>
    intro n k h hΦ
    have h1 := h.1; have h2 := hc q
    refine ⟨by omega, fun r => ?_⟩
    have := ih r _ (k + (c q - c' q)) (h.2 r) fun x m e => by have := hΦ x m e; omega
    rwa [show n - c q + (k + (c q - c' q)) = n + k - c' q by omega] at this

theorem Spend.le {n'} (h : Spend c Φ a n) (hn : n ≤ n') : Spend c Φ a n' :=
  h.mono (fun _ => Nat.le_refl _) (fun _ _ e => by omega) hn
theorem Cost.weaken {c'} (h : Cost c a n) (hc : ∀ q, c' q ≤ c q) : Cost c' a n :=
  h.mono hc (fun _ _ _ => Nat.zero_le _) (Nat.le_refl _)
theorem Spend.cost (h : Spend c Φ a n) : Cost c a n := h.mono (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.zero_le _) (Nat.le_refl _)

theorem Spend.smul (h : Spend c Φ a n) (w : Nat) : Spend (fun q => w * c q) (fun x => w * Φ x) a (w * n) := by
  induction a generalizing n with
  | pure a => exact Nat.mul_le_mul_left _ h
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih => exact ⟨Nat.mul_le_mul_left _ h.1, fun r => Nat.mul_sub .. ▸ ih r (h.2 r)⟩

theorem cost_of {p : S.Q → Bool} (h : a.AtMost p n) (w : Nat) : Cost (fun q => w * one (p q)) a (w * n) :=
  Spend.smul (cost_iff.2 h) w

theorem cost_zero (a : Prog S α) : Cost (fun _ => 0) a 0 := by
  induction a with
  | pure a => exact Nat.le_refl _
  | unif j k ih => exact ih
  | query q k ih => exact ⟨Nat.le_refl _, ih⟩

theorem Spend.bind {Ψ : β → Nat} {f : α → Prog S β} (h : Spend c Φ a n) (hf : ∀ x m, Φ x ≤ m → Spend c Ψ (f x) m) :
    Spend c Ψ (a.bind f) n := by
  induction a generalizing n with
  | pure a => exact hf a n h
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem Cost.bind {Ψ : β → Nat} {f : α → Prog S β} {m} (h : Cost c a n) (hf : ∀ x, Spend c Ψ (f x) m) :
    Spend c Ψ (a.bind f) (n + m) :=
  (h.mono (Φ' := fun _ => m) (fun _ => Nat.le_refl _) (fun _ _ _ => by omega) (Nat.le_add_right n m)).bind
    fun x _ e => (hf x).le e

theorem Cost.bind0 {Ψ : β → Nat} {f : α → Prog S β} {m} (h : Cost c a 0) (hf : ∀ x, Spend c Ψ (f x) m) :
    Spend c Ψ (a.bind f) m := (h.bind hf).le (by omega)

theorem Cost.map (h : Cost c a n) (f : α → β) : Cost c (a.bind fun x => .pure (f x)) n :=
  h.bind (m := 0) fun _ => Nat.le_refl _

theorem spend_query {q : S.Q} {k : S.R q → Prog S α} (h : ∀ r, Spend c Φ (k r) n) : Spend c Φ (.query q k) (c q + n) :=
  ⟨Nat.le_add_right .., fun r => (h r).le (by omega)⟩

theorem Cost.simulate {c' : S'.Q → Nat} {h : Handler S S' σ} {Φ : σ → Nat}
    (hh : ∀ q s, Spend c' (fun r => Φ r.2) (h q s) (c q + Φ s)) (ha : Cost c a n) (s : σ) :
    Spend c' (fun r => Φ r.2) (a.simulate h s) (n + Φ s) := by
  induction a generalizing n s with
  | pure a => exact Nat.le_add_left ..
  | unif j k ih => exact fun i => ih i (ha i) s
  | query q k ih =>
    rw [simulate_query]
    have h1 := ha.1
    refine ((hh q s).mono (Φ' := fun r => n - c q + Φ r.2) (n' := n + Φ s) (fun _ => Nat.le_refl _)
      (fun _ _ _ => by omega) (by omega)).bind fun r _ e => (ih r.1 (ha.2 r.1) r.2).le e

theorem Cost.simulate0 {c' : S'.Q → Nat} {h : Handler S S' σ} (hh : ∀ q s, Cost c' (h q s) (c q)) (ha : Cost c a n) (s : σ) :
    Cost c' (a.simulate h s) n := Cost.simulate (Φ := fun _ => 0) hh ha s

theorem Spend.simulate {c' : S'.Q → Nat} {h : Handler S S' σ} (ha : Spend c Φ a n) (hh : ∀ q s, Cost c' (h q s) (c q)) (s : σ) :
    Spend c' (fun r => Φ r.1) (a.simulate h s) n := by
  induction a generalizing n s with
  | pure a => exact ha
  | unif j k ih => exact fun i => ih i (ha i) s
  | query q k ih =>
    rw [simulate_query]
    have := ha.1
    exact ((hh q s).bind fun r => ih r.1 (ha.2 r.1) r.2).le (by omega)

theorem Cost.lift {c' : S'.Q → Nat} {g : (q : S.Q) → Prog S' (S.R q)} (hg : ∀ q, Cost c' (g q) (c q)) (h : Cost c a n) :
    Cost c' (a.lift g) n := by
  induction a generalizing n with
  | pure a => exact h
  | unif j k ih => exact fun i => ih i (h i)
  | query q k ih =>
    rw [lift_query]
    have := h.1
    exact ((hg q).bind fun r => ih r (h.2 r)).le (by omega)

theorem cost_ask (q : S.Q) : Cost c (ask q) (c q) := ⟨Nat.le_refl _, fun _ => Nat.zero_le _⟩
theorem cost_bits (k : Nat) : Cost c (bits k : Prog S _) 0 := fun _ => Nat.le_refl _
theorem cost_random {k : Nat} : Cost c (GF.random : Prog S (GF k)) 0 := (cost_bits _).map _
theorem cost_vec (h : Cost c a 0) (m : Nat) : Cost c (vec a m) 0 := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact ih.bind0 fun _ => h.map _
theorem cost_mapList {f : α → Prog S β} {l : List α} (h : ∀ x ∈ l, Cost c (f x) n) : Cost c (mapList f l) (l.length * n) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (h x List.mem_cons_self).bind fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).map _
theorem cost_lazily {κ : Type} [BEq κ] (h : Cost c a 0) (x : κ) (tb) : Cost c (lazily a x tb) 0 := by
  unfold lazily; split
  · exact Nat.le_refl _
  · exact h.map _

end Selection.Thr
