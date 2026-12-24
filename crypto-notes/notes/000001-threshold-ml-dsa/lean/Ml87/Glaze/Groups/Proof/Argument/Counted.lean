import Ml87.Glaze.Groups.Proof.Argument.Lab
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Counted` for keys on small groups.
/-! # The number of calls of world two -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {κ : Kind}

theorem costs_reads {α : Type} {p : Code₃ Γ α} {n} (h : Costs Few p n) : Costs Lawful (reads p) n := by
  induction p generalizing n with
  | ret => trivial
  | draw p k ih => exact fun x hx => ih x (h x hx)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩

/-! ## The programs -/
attribute [local irreducible] HashTree.grow each
theorem costs_fork (l r) : Costs Few (ora₃ (Γ := Γ) (.fork l r)) 1 := .call _
theorem costs_tree (b l r) : Costs Few (ora₃ (Γ := Γ) (.tree b l r)) 1 := .call _
theorem costs_fresh : Costs Lawful (low (Γ := Γ) .fresh) 1 := .call _
theorem costs_proof (π : Proof κ) (b : Name Γ) (s) : Costs Few (π.check b s) 320 := by
  refine .ask fun _ _ => .ask fun _ _ => .ask fun _ _ => .ask fun _ _ => .ask fun w (few : #w.2 ≤ 21) => ?_
  refine .mono (.bind (b := 0) (.some (a := 15) w.2 (fun p _ => ?_) fun p hp => ?_) fun _ => trivial) (by omega)
  · exact .elim trivial fun _ => .ask fun _ _ => .climb costs_fork ..
  · rw [if_neg hp]; trivial
theorem costs_check (o : Opening) (r : Node Γ) (K s) : Costs Few (o.check r K s) (320 + (Nat.clog 2 K + 1 + 1) + 1) :=
  .ask fun _ _ => .bind (costs_proof ..) fun _ => .ask fun _ _ => .bind (.climb (costs_tree _) ..) fun _ =>
    .bind (b := 0) (.elim trivial fun _ => .map (.call _)) fun _ => trivial
theorem costs_front (b : Name Γ) (x) (t : (Fin 17 → Lines κ) → Degree κ) : Costs Few (front b x t) (16383 + 1) := by
  unfold front; refine Costs.bind (a := 16383) (b := 1) ?_ fun _ => .ask fun _ _ => trivial
  exact (Costs.grow costs_fork 14 _).mono (by norm_num)
theorem costs_blank (b : Name Γ) : Costs Lawful (lowBlank κ b) (16384 + (16383 + 1)) := by
  unfold lowBlank; refine Costs.bind (a := 16384) (b := 16383 + 1) ?_ fun _ => .draw fun _ => (costs_reads (costs_front ..)).map
  exact (Costs.all fun _ => costs_fresh).mono (by norm_num)
theorem clog_le {K : ℕ} (h : K ≤ 2 ^ 9) : Nat.clog 2 K ≤ 9 := Nat.clog_le_of_le_pow h
theorem costs_page {K : ℕ} (hK : K ≤ 2 ^ 9) (b : Name Γ) : Costs Lawful (lowPage b K) (2 ^ 15 + 2 ^ 11) := by
  refine .mono (.bind (costs_blank b) fun _ => .ask fun _ _ => .bind (.all fun _ => costs_fresh) fun _ =>
    .bind (costs_reads (.grow (costs_tree _) ..)) fun _ => .map (.call _)) ?_
  have := Nat.pow_le_pow_right two_pos (clog_le hK)
  omega
theorem costs_pool {K : ℕ} (hK : K ≤ 2 ^ 9) (id i B) : Costs Lawful (lowPool (Γ := Γ) id i K B) ((2 ^ 15 + 2 ^ 11) * (B + 1)) := by
  refine .mono (.bind (.all fun _ => costs_page hK _) fun _ => .bind (costs_blank _) fun _ => .ask (n := 0) fun _ _ => trivial) ?_
  rw [mul_add, mul_comm]; omega
theorem costs_lowProof (y : Blank κ) (b : Name Γ) (s) : Costs Lawful (lowProof y b s) 24 := by
  refine .ask fun _ _ => .ask fun r (few : #r.2.2.2.2 ≤ 21) => .ask fun _ _ => ?_
  refine .mono (.bind (b := 0) (.some (a := 1) r.2.2.2.2 (fun p hp => ?_) fun p hp => ?_) fun _ => trivial) (by omega)
  · rw [if_pos hp]; exact .draw fun _ => .ask fun _ _ => trivial
  · rw [if_neg hp]; trivial
theorem costs_prove (m : Faked) (id) (i : Party Γ.ρ) (s τ) : Costs Lawful (lowProve m id i s τ) 26 :=
  .elim trivial fun _ => .draw fun _ => .ask fun _ _ => .draw fun _ => .ask fun _ _ => .draw fun _ => .bind (b := 0) (costs_lowProof ..) fun _ => trivial
theorem costs_look (id) (l : Party Γ.ρ) (K x) : Costs Lawful (lowLook id l K x) (x.nodes.length + 2) :=
  .mono (.bind (.all (a := 1) fun _ => .call _) fun _ => .ask fun _ _ => .call _) (by omega)

/-! ## The game -/
/-- Each pool has blocks of at most 512 attempts. -/
def Sized (z : Noted Γ) : Prop := ∀ id, ∀ K ∈ z.size id, K ≤ 2 ^ 9
variable {C : Finset (Party Γ.ρ)} {cap : ℕ} {z : Noted Γ}
theorem Sized.update (h : Sized z) {id K} (hK : K ≤ 2 ^ 9) (id') : ∀ K' ∈ update z.size id (some K) id', K' ≤ 2 ^ 9 := by
  rw [update_apply]; split
  · rintro _ ⟨⟩; exact hK
  · exact h id'
/-- The calls that are left for pools and lists. -/
def room (cap : ℕ) (z : Noted Γ) : ℕ := (2 ^ 15 + 2 ^ 11) * (cap - z.count) + (2 ^ 7 * cap - z.seen)
theorem costs_use (small : Sized z) {x} (may : z.Allows C cap x) (g) : Sized (z.after x) ∧
    ∃ n, Costs Lawful (runLow C z x g) (400 + n) ∧ n + room cap (z.after x) ≤ room cap z := by
  cases x with
  | commit id i K B k e =>
    refine ⟨small.update may.2.2.2.1, (2 ^ 15 + 2 ^ 11) * (B + 1), .map ((costs_pool may.2.2.2.1 id i B).mono (by omega)), ?_⟩
    have := may.2.2.2.2.1
    simp only [room, Noted.after]
    rw [← add_assoc, ← mul_add, show B + 1 + (cap - (z.count + B + 1)) = cap - z.count by omega]
  | accept id l K x =>
    refine ⟨small.update may.2.1, x.nodes.length + 1, .map ((costs_look ..).mono (by omega)), ?_⟩
    have := may.2.2.1
    simp only [room, Noted.after]; omega
  | prove id i c r =>
    exact ⟨small, 0, .elim trivial fun _ => .elim trivial fun _ => .draw fun _ => .elim trivial fun _ => .map ((costs_prove ..).mono (by omega)), (Nat.zero_add _).le⟩
  | verify r c o =>
    refine ⟨small, 0, .map ((costs_reads (costs_check ..)).mono ?_), (Nat.zero_add _).le⟩
    have : Nat.clog 2 ((z.size r.1).getD 0) ≤ 9 := by
      cases e : z.size r.1
      exacts [clog_le (Nat.zero_le _), clog_le (small _ _ e)]
    omega
  | proveKey id i c => exact ⟨small, 0, .elim trivial fun _ => .map (by split; exacts [.map ((costs_lowProof ..).mono (by omega)), trivial]), (Nat.zero_add _).le⟩
  | verifyKey r c π => exact ⟨small, 0, .map ((costs_reads (.map (costs_proof ..))).mono (by omega)), (Nat.zero_add _).le⟩
theorem costs_run {α : Type} (D : Prog (Ora₃ Γ ⊕ Use Γ) (Uses Γ) α) {q m : ℕ} (hq : Law.Calls Sum.isLeft D q) (hm : Law.Calls Sum.isRight D m)
    (small : Sized z) (g) : Costs Lawful (D.serve (serving C cap readLow (runLow C)) (z, g)) (q + 400 * m + room cap z) := by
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
        obtain ⟨small', n, cost, le⟩ := costs_use small may g
        rw [bind_map_left]
        exact .mono (.bind cost fun r => ih r.1 (hq.2 _) (hm.2 _) small' r.2) (by simp; omega)
      · rw [pure_bind]
        exact (ih _ (hq.2 _) (hm.2 _) small g).mono (by simp)

theorem counted : Counted := fun _ _ cap q m D _ hq hm =>
  (costs_run D hq hm (fun _ _ h => by cases h) _).mono (by
    show q + 400 * m + ((2 ^ 15 + 2 ^ 11) * (cap - 0) + (2 ^ 7 * cap - 0)) ≤ _; unfold argumentCalls; omega)

end Glaze.Game.Joined.Argument
