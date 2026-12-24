import Ml87.Glaze.Game.Proof.Argument.Lab
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Glaze.Game.Proof.Argument.Counted` at the constants of ML-DSA-87.
/-! # The number of calls of world two -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
variable {Γ : Setting}

/-! ## Rules -/
namespace Costs
variable {Q α β δ : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {p : Prog Q R α} {a b n : ℕ}
theorem mono (h : Costs ok p a) (l : a ≤ b) : Costs ok p b := by
  induction p generalizing a b with
  | ret => trivial
  | draw p k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r hr => ih r (h.2 r hr) (by omega)⟩
theorem bind {f : α → Prog Q R β} (hp : Costs ok p a) (hf : ∀ x, Costs ok (f x) b) : Costs ok (p >>= f) (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x).mono (by omega)
  | draw p k ih => exact fun x hx => ih x (hp x hx)
  | ask x k ih => exact ⟨by have := hp.1; omega, fun r hr => (ih r (hp.2 r hr)).mono (by have := hp.1; omega)⟩
theorem map {f : α → β} (hp : Costs ok p a) : Costs ok (f <$> p) a := by
  rw [← bind_pure_comp]; exact hp.bind (b := 0) fun _ => trivial
theorem call (x : Q) : Costs ok (Common.call x) 1 := ⟨le_rfl, fun _ _ => trivial⟩
theorem ask {x : Q} {f : R x → Prog Q R β} (h : ∀ r, ok x r → Costs ok (f r) n) : Costs ok (Common.call x >>= f) (n + 1) := ⟨by omega, h⟩
theorem draw {l : PMF α} {f : α → Prog Q R β} (h : ∀ x, Costs ok (f x) n) : Costs ok (sample l >>= f) n := fun x _ => h x
theorem elim {o : Option α} {p : Prog Q R β} {f : α → Prog Q R β} (hp : Costs ok p n) (hf : ∀ x, Costs ok (f x) n) : Costs ok (o.elim p f) n := by
  cases o; exacts [hp, hf _]
theorem each {f : Fin n → Prog Q R α} {c : Fin n → ℕ} (h : ∀ i, Costs ok (f i) (c i)) : Costs ok (Common.each n f) (∑ i, c i) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [Fin.sum_univ_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => trivial
theorem all {f : Fin n → Prog Q R α} (h : ∀ i, Costs ok (f i) a) : Costs ok (Common.each n f) (n * a) := by
  simpa using each h
/-- A loop that calls only at the places in `S`. -/
theorem some {f : Fin n → Prog Q R α} (S : Finset (Fin n)) (h : ∀ i ∈ S, Costs ok (f i) a) (h' : ∀ i ∉ S, Costs ok (f i) 0) :
    Costs ok (Common.each n f) (#S * a) := by
  simpa using each (c := fun i => if i ∈ S then a else 0) fun i => by split; exacts [h i ‹_›, h' i ‹_›]
variable {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Costs ok (node l r) 1)
include hn
theorem grow (d x) : Costs ok (HashTree.grow node d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    refine mono (bind (ih _) fun _ => bind (ih _) fun _ => bind (b := 0) (hn _ _) fun _ => trivial) ?_
    have := Nat.two_pow_pos d; omega
theorem climb (d p x s) : Costs ok (HashTree.climb node d p x s) d := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · exact (ih _ _).bind fun _ => elim trivial fun _ => map (by split <;> exact hn _ _)
omit hn
theorem reads {p : Code₃ Γ α} (h : Costs Few p n) : Costs Lawful (reads p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw p k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
end Costs

/-! ## The programs -/
attribute [local irreducible] HashTree.grow each
theorem costs_node (l r) : Costs Few (ora₃ (Γ := Γ) (.node l r)) 1 := .call _
theorem costs_tree (l r) : Costs Few (ora₃ (Γ := Γ) (.tree l r)) 1 := .call _
theorem costs_fresh : Costs Lawful (low (Γ := Γ) .fresh) 1 := .call _
theorem costs_proof (π : Proof) (b : Name Γ) (s d x) : Costs Few (π.check b s d x) 383 := by
  refine .ask fun _ _ => .ask fun _ _ => .ask fun _ _ => .ask fun _ _ => .ask fun w (few : #w.2 ≤ 27) => ?_
  refine .mono (.bind (b := 0) (.some (a := 14) w.2 (fun p _ => ?_) fun p hp => ?_) fun _ => trivial) (by omega)
  · exact .elim trivial fun _ => .ask fun _ _ => .climb costs_node ..
  · rw [if_neg hp]; trivial
theorem costs_check (o : Opening) (r : Root Γ) (B s) : Costs Few (o.check r B s) (depth Γ B + (depth Γ B + 383) + 1) :=
  .ask fun _ _ => .bind (.climb costs_tree ..) fun _ => .bind (.climb costs_tree ..) fun _ =>
    .bind (b := 0) (costs_proof ..) fun _ => trivial
theorem costs_front (b : Name Γ) (x t) : Costs Few (front b x t) (8191 + 2) := by
  unfold front; refine Costs.bind (a := 8191) (b := 2) ?_ fun _ => .ask fun _ _ => .ask fun _ _ => trivial
  exact (Costs.grow costs_node 13 _).mono (by norm_num)
theorem costs_block (b : Name Γ) : Costs Lawful (lowBlock b) (8192 + (8191 + 2)) := by
  unfold lowBlock; refine Costs.bind (a := 8192) (b := 8191 + 2) ?_ fun _ => .draw fun _ => (costs_front ..).reads.map
  exact (Costs.all fun _ => costs_fresh).mono (by norm_num)
theorem costs_pool (K : 3 ≤ Γ.ρ.K) (id i) {B} (pos : 0 < B) : Costs Lawful (lowPool (Γ := Γ) id i B) (8192 * (B * Γ.ρ.K)) := by
  refine .mono (.bind (.all fun _ => costs_block _) fun _ => .bind (.all fun _ => costs_fresh) fun _ =>
    .bind (.reads (.grow costs_tree ..)) fun _ => .bind (b := 1) (.reads (.grow costs_tree ..)) fun _ =>
      .ask fun _ _ => trivial) ?_
  have := Nat.mul_le_mul_left B K
  have : 2 ^ (depth Γ B - 1) < B + B * Γ.ρ.K := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  omega
theorem costs_prove (m : Faked) (id) (i : Party Γ.ρ) (s) : Costs Lawful (lowProve m id i s) 32 := by
  refine .elim trivial fun _ => .draw fun _ => .ask fun _ _ => .draw fun _ => .ask fun _ _ => .draw fun _ => .ask fun _ _ => .draw fun _ =>
    .ask fun r (few : #r.2.2 ≤ 27) => .ask fun _ _ => ?_
  refine .mono (.bind (b := 0) (.some (a := 1) r.2.2 (fun p hp => ?_) fun p hp => ?_) fun _ => trivial) (by omega)
  · rw [if_pos hp]; exact .draw fun _ => .ask fun _ _ => trivial
  · rw [if_neg hp]; trivial

/-! ## The game -/
theorem three_le {ρ : Row} (h : ρ ∈ rows) : 3 ≤ ρ.K := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
/-- Each pool has fewer than `2¹⁶` attempts. -/
def Sized (z : Noted Γ) : Prop := ∀ id, ∀ B ∈ z.size id, B * Γ.ρ.K < 2 ^ 16
variable {C : Finset (Party Γ.ρ)} {cap : ℕ} (K : 3 ≤ Γ.ρ.K) {z : Noted Γ}
theorem Sized.update (h : Sized z) {id B} (lt : B * Γ.ρ.K < 2 ^ 16) (id') : ∀ B' ∈ update z.size id (some B) id', B' * Γ.ρ.K < 2 ^ 16 := by
  rw [update_apply]; split
  · rintro _ ⟨⟩; exact lt
  · exact h id'
include K
theorem costs_use (small : Sized z) {x} (may : z.Allows C cap x) (g) : Sized (z.after x) ∧
    ∃ n, Costs Lawful (runLow C z x g) (418 + 8192 * n) ∧ n + (cap - (z.after x).count) ≤ cap - z.count := by
  cases x with
  | commit id i B e =>
    exact ⟨small.update may.2.2.2.1, B * Γ.ρ.K, .map ((costs_pool K id i may.2.2.1).mono (by omega)), by
      have := may.2.2.2.2.1; simp only [Noted.after]; omega⟩
  | accept r B => exact ⟨small.update may.1, 0, .map (.elim ((Costs.call _).mono (by omega)) fun _ => trivial), (Nat.zero_add _).le⟩
  | prove id i c r =>
    exact ⟨small, 0, .elim trivial fun _ => .map (by split; exacts [(costs_prove ..).mono (by omega), trivial]), (Nat.zero_add _).le⟩
  | verify r c o =>
    refine ⟨small, 0, .map ((costs_check ..).reads.mono ?_), (Nat.zero_add _).le⟩
    have lt : (z.size r.1).getD 0 * Γ.ρ.K < 2 ^ 16 := by
      cases e : z.size r.1
      · simp
      · exact small _ _ e
    have := Nat.mul_le_mul_left ((z.size r.1).getD 0) K
    have : depth Γ ((z.size r.1).getD 0) ≤ 17 := Nat.clog_le_of_le_pow (by omega)
    omega
theorem costs_run {α : Type} (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) α) {q m : ℕ} (hq : Law.Calls Sum.isLeft D q) (hm : Law.Calls Sum.isRight D m)
    (small : Sized z) (g) : Costs Lawful (D.serve (serving C cap readLow (runLow C)) (z, g)) (q + 418 * m + 8192 * (cap - z.count)) := by
  induction D generalizing q m z g with
  | ret => trivial
  | draw p k ih => exact fun x hx => ih x (hq x hx) (hm x hx) small g
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call]
    obtain y | x := x
    · have : 1 ≤ q := hq.1
      simp only [serving, readLow, bind_map_left]
      exact .mono (.bind (.call _) fun r => ih r (hq.2 r) (hm.2 r) small g) (by simp; omega)
    · have : 1 ≤ m := hm.1
      simp only [serving]
      split
      · next may =>
        obtain ⟨small', n, cost, le⟩ := costs_use K small may g
        rw [bind_map_left]
        exact .mono (.bind cost fun r => ih r.1 (hq.2 _) (hm.2 _) small' r.2) (by simp; omega)
      · rw [pure_bind]
        exact (ih _ (hq.2 _) (hm.2 _) small g).mono (by simp)
omit K

theorem counted : Counted := fun _ _ cap q m D row hq hm =>
  (costs_run (three_le row) D hq hm (fun _ _ h => by cases h) _).mono (by
    show q + 418 * m + 8192 * (cap - 0) ≤ _; unfold argumentCalls; omega)

end Glaze.Game.Argument
