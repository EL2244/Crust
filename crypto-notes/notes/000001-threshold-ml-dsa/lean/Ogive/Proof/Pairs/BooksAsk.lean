import Ogive.Proof.Pairs.BooksHide
/-! # Books for two pairs: the prices of public calls and of tests -/
noncomputable section
namespace Ogive.Pairs.Sym.Ledger
open Classical Finset Function Common
open Ogive.Pairs.Front (InB)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {ℓ : Trace slots Γ} {A : Mat} {s : Pair} {g : Table slots Γ} {facts : List (terms slots Γ A s).Fact}
  {E : Vals slots Γ → Prop} {pid d : Hash} {S : Seats slots Γ}

/-- An event that fixes the value of one handle on which a move acts, up to what the move leaves. -/
theorem Mover.value {n : ℕ} {U : Hd slots Γ → Prop} (m : Mover facts n U) (h : Hd slots Γ) (u : U h) (f' : Vals slots Γ → Bits n)
    (hf' : ∀ a a' : Vals slots Γ, (∀ h, ¬ U h → a' h = a h) → f' a' = f' a) (he : ∀ a, E a → cast (m.ty h u) (a h) = f' a) : Terms.price facts E ≤ 1 / 2 ^ n :=
  m.price (fun a => cast (m.ty h u) (a h)) f' (fun _ _ _ e => e.add h u) (fun _ _ _ e => hf' _ _ e.off) he
theorem Mover.fixed {n : ℕ} {U : Hd slots Γ → Prop} (m : Mover facts n U) (h : Hd slots Γ) (u : U h) (y : Bits n)
    (he : ∀ a, E a → cast (m.ty h u) (a h) = y) : Terms.price facts E ≤ 1 / 2 ^ n := m.value h u (fun _ => y) (fun _ _ _ => rfl) he
theorem never (h : ∀ a, ¬ E a) {p : ℝ≥0∞} : Terms.price facts E ≤ p := Terms.price_le_of_zero (𝒯 := terms slots Γ A s) fun a _ => h a
/-- The entry of a pair for one place of A. -/
def entry (b : Fin 2) (x : Key × Key) : Key := if b = 0 then x.1 else x.2
variable (c : Ctx ℓ A s g facts)
include c
theorem Ctx.keys {k b} (m : .mark (.home d pid S) ∈ ℓ) (m' : .mark (.bit d k !b) ∈ ℓ) (x : Key × Key) (he : ∀ a, E a → keysAt a pid S d k b = x) :
    Terms.price facts E ≤ 1 / 2 ^ 256 := by
  obtain ⟨j, u⟩ := honest_inA (seated c.sound (home_seat c.sound m))
  refine (c.bit (pid := pid) u m').fixed _ rfl (entry j x) fun a e => ?_
  rw [← he a e]; rcases two j with rfl | rfl <;> rfl
theorem Ctx.starts (m : .mark (.home d pid S) ∈ ℓ) (m' : .mark (.side d false) ∈ ℓ) (x : Key × Key)
    (he : ∀ a, E a → (a (.under pid S (inA Γ 0) 0 (.start d)), a (.under pid S (inA Γ 1) 0 (.start d))) = x) : Terms.price facts E ≤ 1 / 2 ^ 256 := by
  obtain ⟨j, u⟩ := honest_inA (seated c.sound (home_seat c.sound m))
  refine (c.start (pid := pid) u m').fixed _ rfl (entry j x) fun a e => ?_
  rw [← he a e]; rcases two j with rfl | rfl <;> rfl
omit c in
theorem at_both {k k' : Key} {x x' : Under} (e : (x.at k : Point slots Γ) = x'.at k') : x = x' ∧ k = k' := by
  cases x <;> cases x' <;> simp_all [Under.at]
omit c in
theorem coinWith_inj {κ κ' x x' : Key} (e : coinWith Γ κ x = coinWith Γ κ' x') : x = x' := by simpa [coinWith] using congrFun e (hidden Γ)
omit c in
theorem priceTest : PriceTest slots Γ A s := by
  intro g ℓ facts c t pr h
  cases t with
  | coin pid S d₁ x =>
    exact c.piece (seated c.sound (pr _ (List.mem_cons_self ..))) (h _ _ _ _ rfl) x fun a e => e.symm
  | shown pid S d e k x => exact (c.sho pid S d e k).fixed _ rfl x fun a e => e.symm
omit c in
theorem priceAsk : PriceAsk slots Γ A s := by
  intro g ℓ facts c h z pr op hid ask
  have near {E : Vals slots Γ → Prop} {N N' : Prop} [Decidable N] [Decidable N'] (n : N → Terms.price facts E ≤ 1 / 2 ^ 256) (n' : ∀ a, E a → N) :
      Terms.price facts E ≤ (if N then 1 / 2 ^ 256 else 0) + (if N' then 1 / 2 ^ 384 else 0) + 1 / 2 ^ 512 := by
    by_cases k : N
    · rw [if_pos k]; exact (n k).trans (le_self_add.trans le_self_add)
    · exact never fun a e => k (n' a e)
  have far {E : Vals slots Γ → Prop} {p : ℝ≥0∞} (n : Terms.price facts E ≤ 1 / 2 ^ 512) : Terms.price facts E ≤ p + 1 / 2 ^ 512 := n.trans le_add_self
  have chain {pid S d e} (f : Ora slots Γ → Hash) (he : ∀ a : Vals slots Γ, f (h.point a) = a (.ch pid S d e)) :
      Terms.price facts ((terms slots Γ A s).point h · = z) ≤ (tariff A s).ask z h :=
    far ((c.ch pid S d e).fixed _ rfl (f z) fun a e => by rw [← e]; exact (he a).symm)
  cases h with
  | key G pid => exact never fun a e => by subst e; obtain ⟨i, m, n⟩ := ask; exact n (pr i m)
  | tok => exact (op trivial).elim
  | gate l m ct => exact never fun a e => by subst e; exact ask pr
  | pad l m pid => exact never fun a e => by subst e; exact ask.elim (· pr.1) op
  | tag pid a K i => exact never fun a e => by subst e; exact ask pr.1
  | str pid S x =>
    refine near (fun ⟨k, e⟩ => (c.key (S.group (hidden Γ)) pid).fixed _ rfl k fun a e' => ?_) fun a e => ⟨_, e.symm⟩
    subst e; simpa [terms, Hd.point] using e'
  | under pid S l δ x =>
    refine near (fun ⟨k, e⟩ => (c.link (home_seat c.sound pr.2.1) op).fixed _ (.inl rfl) (k - δ) fun a e' => ?_) fun a e => ⟨_, e.symm⟩
    subst e; exact eq_sub_of_add_eq (at_both (Sum.inl.inj (Sum.inr.inj e'))).2
  | com pid S p a K =>
    by_cases k : Salted z (.com pid S p a K)
    · refine le_trans ?_ (le_add_self.trans le_self_add)
      rw [if_pos k]
      obtain ⟨sd, rfl⟩ := k
      exact (c.salt pr hid).fixed _ (.inl rfl) sd fun a e => by simpa [terms, Hd.point] using e
    · exact never fun a e => k ⟨_, e.symm⟩
  | shf pid S d₁ κ k =>
    refine near (fun ⟨x, e⟩ => c.piece (pid := pid) (seated c.sound (home_seat c.sound pr.1)) hid (x (hidden Γ)) fun a e' => ?_) fun a e => ⟨_, e.symm⟩
    subst e
    have : coinWith Γ κ (piece a pid S d₁) = x := by simpa [terms, Hd.point] using e'
    simp [← this, coinWith]
  | ch pid S d e =>
    cases e with
    | first =>
      refine near (fun ⟨G, m, m', e⟩ => c.starts pr.1 pr.2 m' fun a e' => ?_) fun a e => ⟨_, _, _, e.symm⟩
      subst e; injection e' with e'; injection e' with e'; injection e'
    | root x k =>
      refine near (fun ⟨ks, e⟩ => c.keys (b := false) pr.1 pr.2.2 ks fun a e' => ?_) fun a e => ⟨_, e.symm⟩
      subst e; simpa [terms, Hd.point] using e'
    | next e f k => exact chain (fun | .inr (.inl (.chain x ..)) => x | _ => 0) fun _ => rfl
  | sho pid S d e k =>
    cases e with
    | inl x =>
      refine near (fun ⟨ks, e⟩ => c.keys (b := true) pr.1 pr.2.2 ks fun a e' => ?_) fun a e => ⟨_, e.symm⟩
      subst e; simpa [terms, Hd.point, chainAt] using e'
    | inr e => exact chain (fun | .inr (.inl (.shows x ..)) => x | _ => 0) fun _ => rfl
  | bod pid S d e p x => exact chain (fun | .inr (.inl (.body x ..)) => x | _ => 0) fun _ => rfl
  | slo pid S d e k p y =>
    cases e with
    | inl x =>
      refine near (fun ⟨w, e⟩ => (c.sho pid S d (.inl x) k).fixed _ rfl w fun a e' => ?_) fun a e => ⟨_, e.symm⟩
      subst e; simpa [terms, Hd.point, chainAt] using e'
    | inr e => exact chain (fun | .inr (.inl (.slot x ..)) => x | _ => 0) fun _ => rfl
end Ogive.Pairs.Sym.Ledger
