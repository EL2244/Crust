import QuantumEngine.BlockProof
import QuantumEngine.NameLayerDepth
/-! Any reading can list its answers; the reading of history. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {X Y Pt Val Pl Tab Lab : Type} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Tab]
/-- Run t, write each answer down, and stop with ⊥ past L lookups off sh or L₂ in sh. -/
def Tr.trace (sh : Pl → Prop) {N : ℕ} : Tr Pl X Y Lab → ℕ → ℕ → (Fin N → Option X) → Tr Pl X Y ((Fin N → Option X) × Option Lab)
  | .ret l, _, _, acc => .ret (acc, some l)
  | .ask π y k, L, L₂, acc => if (if sh π then L₂ else L) = 0 then .ret (acc, none) else .ask π y fun a =>
      (k a).trace sh (if sh π then L else L - 1) (if sh π then L₂ - 1 else L₂) fun j => if j + 1 = L + L₂ then a else acc j
/-- The lookups at places in sh on the path taken. -/
def Tr.uses (f : Pl → Y → WithTop X) (sh : Pl → Prop) : Tr Pl X Y Lab → ℕ
  | .ret _ => 0
  | .ask π y k => (if sh π then 1 else 0) + (k (f π y)).uses f sh
theorem Tr.trace_spec (sh : Pl → Prop) {N : ℕ} (t : Tr Pl X Y Lab) : ∀ L L₂ (acc : Fin N → Option X), L + L₂ ≤ N →
    (t.trace sh L L₂ acc).Lists ∧ (t.trace sh L L₂ acc).Dep sh L L₂ ∧ ∀ f,
    (∀ j : Fin N, L + L₂ ≤ j → ((t.trace sh L L₂ acc).eval f).1 j = acc j) ∧
    (∀ π, (t.trace sh L L₂ acc).count f π ≤ t.count f π) ∧
    (t.uses f (¬ sh ·) ≤ L → t.uses f sh ≤ L₂ → ((t.trace sh L L₂ acc).eval f).2 = some (t.eval f)) := by
  induction t with
  | ret l => exact fun _ _ _ _ => ⟨trivial, trivial, fun _ => ⟨fun _ _ => rfl, fun _ => le_rfl, fun _ _ => rfl⟩⟩
  | ask π y k ih =>
    intro L L₂ acc h
    rw [Tr.trace]
    by_cases z : (if sh π then L₂ else L) = 0
    · rw [if_pos z]
      refine ⟨trivial, trivial, fun f => ⟨fun _ _ => rfl, fun _ => Nat.zero_le _, fun a b => ?_⟩⟩
      simp only [Tr.uses] at a b
      by_cases c : sh π <;> simp only [c, if_true, if_false, not_true, not_false_iff] at a b z <;> omega
    rw [if_neg z]
    have s : (if sh π then L else L - 1) + (if sh π then L₂ - 1 else L₂) + 1 = L + L₂ := by split_ifs at z ⊢ <;> omega
    have i := fun a => ih a (if sh π then L else L - 1) (if sh π then L₂ - 1 else L₂)
      (fun j => if j + 1 = L + L₂ then a else acc j) (by omega)
    refine ⟨⟨fun a => (i a).1, fun a a' f f' e => ?_⟩, fun a => ?_, fun f => ⟨fun j hj => ?_, fun π' =>
      add_le_add le_rfl (((i _).2.2 f).2.1 π'), fun a b => ((i _).2.2 f).2.2 ?_ ?_⟩⟩
    · have b := ((i a).2.2 f).1 ⟨L + L₂ - 1, by omega⟩ (by simp only; omega)
      have b' := ((i a').2.2 f').1 ⟨L + L₂ - 1, by omega⟩ (by simp only; omega)
      have q : L + L₂ - 1 + 1 = L + L₂ := by omega
      exact (b.trans (if_pos q)).symm.trans ((congrFun (congrArg Prod.fst e) _).trans (b'.trans (if_pos q)))
    · have := (i a).2.1
      by_cases c : sh π <;> simp only [c, if_true, if_false] at this z ⊢ <;> exact ⟨by omega, this⟩
    · exact (((i _).2.2 f).1 j (by omega)).trans (if_neg (by omega))
    all_goals
      simp only [Tr.uses] at a b
      by_cases c : sh π <;> simp only [c, if_true, if_false, not_true, not_false_iff] at a b ⊢ <;> omega
variable {pl : X → Pl} {Γ : ℕ}
def Reading.trace (R : Reading pl Y Pt Val Lab Γ) (sh : Pl → Prop) (L L₂ : ℕ) :
    Reading pl Y Pt Val ((Fin (L + L₂) → Option X) × Option Lab) Γ :=
  ⟨fun z g => (R.rd z g).trace sh L L₂ fun _ => none, fun z g v => by rw [R.own],
    fun z g D π => ((((R.rd z g).trace_spec sh L L₂ _ le_rfl).2.2 _).2.1 π).trans (R.few z g D π)⟩
theorem Reading.trace_lists (R : Reading pl Y Pt Val Lab Γ) (sh : Pl → Prop) (L L₂ : ℕ) (Γ0 : 0 < Γ)
    (h : ∀ z g D π, ¬ sh π → (R.rd z g).count (lk pl D) π ≤ 1) :
    (R.trace sh L L₂).Lists (fun π => if sh π then Γ else 1) (L * 1 + L₂ * Γ) :=
  ⟨fun π => by split_ifs; exacts [by exact_mod_cast Γ0, one_pos], fun z g => ((R.rd z g).trace_spec sh L L₂ _ le_rfl).1,
    fun z g => ((R.rd z g).trace_spec sh L L₂ _ le_rfl).2.1.wt one_pos.le (Nat.cast_nonneg _), fun z g D π => by
      have := (((R.rd z g).trace_spec sh L L₂ (fun _ => none) le_rfl).2.2 (lk pl D)).2.1 π
      split_ifs with c
      · exact_mod_cast this.trans (R.few z g D π)
      · exact_mod_cast this.trans (h z g D π c)⟩

namespace Blk
variable {R : ℕ} (B : Blk pl Y Pt Tab R Γ)
/-- Bd: look up the round of step s.1 under the digest s.2, run Pf and read its coin. -/
def bd (g : Pt → Val) (s : ℕ × Y) : Tr Pl X Y (Option (View Pt Tab Val R × Val)) :=
  .ask (B.sp s.1) s.2 fun c => (Option.bind c B.rnd).elim (.ret none) fun z => (B.pf z g).bind fun v => .ret (some (v, g z))
/-- Rd: run t z (ty, x and the chain of zid), then Bd at the first N links; cells of payment points read v0; ⊥ if a
place would be asked more than N times. -/
def Rd {L : Type} (pay : Pt → Prop) (v0 : Val) (t : Pt → Tr Pl X Y L) (links : L → List (ℕ × Y)) (N : ℕ)
    (out : L × List (Option (View Pt Tab Val R × Val)) → Lab) : Reading pl Y Pt Val (Option Lab) N where
  rd z g := if pay z then ((hist (t z) links N (B.bd fun p => if pay p then v0 else g p)).bind
    fun o => .ret (some (out o))).cap none fun _ => N else .ret none
  own z g v := by
    split_ifs with c
    · congr; funext p; split_ifs with d
      exacts [rfl, Function.update_of_ne (fun e : p = z => d (e ▸ c)) _ _]
    · rfl
  few z g D π := by split_ifs; exacts [Tr.count_cap _ _ _ _ _, Nat.zero_le _]
variable {B} {log D : DB X Y} (c : Cons pl log D)
include c
theorem bd_log {zs : ℕ → Pt} {r : ℕ} (l : B.Logged log zs r) {y : Y} (e : log (B.call (zs r)) = some y) (g : Pt → Val) :
    (B.bd g (r, y)).eval (lk pl D) = some ((B.pf (zs r) g).eval (lk pl D), g (zs r)) := by
  have k := c _ _ e
  rw [B.pl_call, l.1 r le_rfl] at k
  simp only [bd, Tr.eval]
  rw [k, show Option.bind (B.call (zs r) : WithTop X) B.rnd = some (zs r) from B.rnd_call _]
  simp only [Option.elim, Tr.eval_bind, Tr.eval]
/-- Under Cons, Rd returns the logged chain and, at each link, what Pf reads at the last round. -/
theorem rd_log {L J : Type} {pay : Pt → Prop} (v0 : Val) {t : Pt → Tr Pl X Y L} {links : L → List (ℕ × Y)} {N : ℕ}
    (out : L × List (Option (View Pt Tab Val R × Val)) → Lab) {z : Pt} (p : pay z) (g : Pt → Val)
    (f : (t z).found (lk pl log)) (js : List J) (zs : J → ℕ → Pt) (r : J → ℕ) (y : J → Y)
    (e : links ((t z).eval (lk pl log)) = js.map fun j => (r j, y j)) (hn : js.length ≤ N)
    (l : ∀ j ∈ js, B.Logged log (zs j) (r j) ∧ log (B.call (zs j (r j))) = some (y j) ∧ ∀ i, ¬ pay (zs j i))
    (bud : ∀ π g', (t z).count (lk pl D) π + (js.map fun j => (B.bd (Val := Val) g' (r j, y j)).count (lk pl D) π).sum ≤ N) :
    ((B.Rd pay v0 t links N out).rd z g).eval (lk pl D) = some (out ((t z).eval (lk pl log),
      js.map fun j => some ((B.pf (zs j (r j)) g).eval (lk pl D), g (zs j (r j))))) := by
  have hn' : (links ((t z).eval (lk pl log))).length ≤ N := by rwa [e, List.length_map]
  simp only [Rd, if_pos p]
  rw [Tr.eval_cap _ _ _ _ fun π => by
    simp only [hist, Tr.count_bind, Tr.count, Tr.count_all, add_zero, (t z).eval_log c f, List.take_of_length_le hn']
    rw [e, List.map_map]; exact bud π _, Tr.eval_bind, hist_log c _ f links hn', e, List.map_map, Tr.eval]
  congr 3
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨a, b, d⟩ := l j hj
  simp only [Function.comp, bd_log c a b, pf_log c a _ le_rfl, if_neg (d _)]
end Blk

end QueryEngine
