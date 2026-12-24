import MoulinMajority.Proof.Combined.KemRowCore
import MoulinMajority.WithoutKeyFile.Algorithms.Proof.RowKem
import MoulinMajority.Proof.RealYCountRecsMoves
open MoulinMajority.WithoutKeyFile.OnBytes.SolverCalls
open MoulinMajority.OnBytes.KemSolverCalls
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
open Classical Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count MoulinMajority.ByteMove MoulinMajority.ByteMove.YCount
open Common (Layer Nothing onBelow)
open Moulin.Proof.Box (Ora X)

section
variable {Q Q' Z Z₀ σ β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
theorem ends_right {p : Prog (Q ⊕ Z) (Two R V) β} {P : β → Prop} (h : YCount.Ends P p) : YCount.Ends P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask y k ih => rcases y with x | z <;> exact fun r => ih r (h r)
theorem ends_under (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (J : σ → Prop) (ρ : σ → ℕ) (g : Q → ℕ)
    (step : ∀ y t, J t → YCount.Ends (fun r => J r.2 ∧ ρ r.2 ≤ ρ t + g y) (h y t)) {p : Prog Q R β} {P : β → Prop} {n : ℕ} {t : σ}
    (ht : J t) (u : WSpends g p n fun a _ => P a) : YCount.Ends (fun r => P r.1 ∧ J r.2 ∧ ρ r.2 ≤ ρ t + n) (p.serve h t) := by
  induction p generalizing n t with
  | ret a => exact ⟨u, ht, Nat.le_add_right _ _⟩
  | draw q k ih => exact fun b hb => ih b ht (u b hb)
  | ask y k ih =>
    exact ends_bind ((step y t ht).mono fun r e => (ih r.1 e.1 (u.2 r.1)).mono fun r' e' =>
      ⟨e'.1, e'.2.1, by have := u.1; have := e.2; have := e'.2.2; omega⟩)
end

variable {G : Setup} {α : Type} (k : Kit G) (last : α → State G → X Bool)
def Quiet (z : GameState G) : Prop := Calm z ∧ Sparse z.2
theorem low_reports (y : Vault G) (t : (lowC last).σ) (ht : Quiet t.2) :
    YCount.Ends (fun r => Quiet r.2.2 ∧ r.2.2.2.reports.length ≤ t.2.2.reports.length + Count.weight y) ((lowC last).host y t) := by
  have w := wspends_of_calls 1 (vault_calls (c := fun _ => true) false y)
  rw [Nat.one_mul] at w
  refine ends_map ((ends_under ((core last).inner Nothing) Quiet (·.2.reports.length) (Sum.elim (fun _ => 1) fun _ => 0)
    (fun y z hz => ?_) (P := fun _ => True) ht (wspends_map _ (wspends_via (fun _ => 1) w))).mono fun r e => e.2)
  rcases y with y | e
  · exact ends_right (ends_of_spends ((spends_ends (core_marks last y z hz.1) (core_reports last y z hz.1 hz.2)).imp
      fun r _ e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩))
  · exact e.elim
def Grown (j : ℕ) (s : Wires G × Unit × GameState G) : Prop :=
  Count.Inv s.1 ∧ Quiet s.2.2 ∧ s.1.stored.length ≤ j ∧ s.2.2.2.reports.length ≤ 2 ^ 19 * j
theorem grown_up (j : ℕ) (s : Wires G × Unit × GameState G) (h : Grown j s) : Grown (j + 1) s :=
  ⟨h.1, h.2.1, h.2.2.1.trans (Nat.le_succ _), h.2.2.2.trans (by omega)⟩
theorem grown_first (pk : Party G → Bytes) : Grown 0 (({ pk := pk } : Wires G), (), GameState.init) :=
  ⟨fun _ m => (nomatch m), ⟨calm_init, sparse_init⟩, le_rfl, le_rfl⟩
theorem above_grows (hk : k.Ok) (x : ByteMove G) (hx : ¬ x.isOra) (s : (above k last).σ) (j : ℕ) (hs : Grown j s) :
    YCount.Ends (fun r => Grown (j + 1) r.2) ((above k last).host x s) := by
  refine ends_map ((ends_under ((lowC last).inner Nothing) (fun t => Quiet t.2) (·.2.2.reports.length)
    (Sum.elim Count.weight fun _ => 0) (fun y t ht => ?_) (n := 2 ^ 19)
    (P := fun a : x.Reply × Wires G => Count.Inv a.2 ∧ a.2.stored.length ≤ s.1.stored.length + 1) hs.2.1
    (wspends_ends (wspends_via Count.weight ((answer_costs hk.1 x hx s.1 hs.1).weigh Count.weight 1 1 (2 ^ 16) (fun v o => ?_) (fun v _ e => ?_)
      (fun v l e h => ?_) (by norm_num))) (ends_via _ (answer_recs k x (by simpa using hx) s.1)))).mono fun r e => ?_)
  · rcases y with y | e
    · exact ends_right (low_reports last y t ht)
    · exact e.elim
  · cases v <;> first | exact le_rfl | cases o
  · cases v <;> first | exact le_rfl | cases e
  · have := partners_le h.1 l.party; obtain ⟨h1, -, h3, h4⟩ := h
    cases v <;> cases e <;> simp only [Count.weight] <;> omega
  · have a := hs.2.2.1; have b := hs.2.2.2; have c := e.1.2; have d := e.2.2
    exact ⟨e.1.1, e.2.1, c.trans (Nat.succ_le_succ a), d.trans (by rw [Nat.mul_succ]; exact Nat.add_le_add_right b _)⟩

variable (level : ℕ) (hk : k.Ok)
include hk
theorem probed_marks (x : ByteMove G) (s : (probed k level).σ) (j : ℕ) (hx : ¬ x.isOra) (hs : Grown j s) :
    Law.Spends (Sum.elim Sec.isOra fun _ => true) ((probed k level).host x s) (2 ^ 39) fun y _ => Grown (j + 1) y.2 := by
  rw [probed_host]
  exact (spends_ends ((above_marks k (α := Told' G) (fun _ _ => pure false) hk fun _ _ => trivial).host x s hx ⟨hs.1, hs.2.1.1⟩)
    (above_grows k (α := Told' G) (fun _ _ => pure false) hk x hx s j hs)).imp fun _ _ h => h.2
theorem probed_sent (x : ByteMove G) (s : (probed k level).σ) (j : ℕ) (hx : ¬ x.isOra) (hs : Grown j s) :
    Law.Spends (onBelow (!Sec.isOra ·)) ((probed k level).host x s) (2 ^ 30) fun y _ => Grown (j + 1) y.2 := by
  rw [probed_host]
  exact (spends_ends ((above_moves k (α := Told' G) (fun _ _ => pure false) hk).host x s hx hs.1)
    (above_grows k (α := Told' G) (fun _ _ => pure false) hk x hx s j hs)).imp fun _ _ h => h.2
omit hk in
theorem probed_start (c) (pk : Party G → Bytes) : Law.Spends c ((probed k level).first pk) 0 fun y _ => Grown 0 y.2 := grown_first pk
end MoulinMajority.WithoutKeyFile.OnBytes.KemSolverCalls
