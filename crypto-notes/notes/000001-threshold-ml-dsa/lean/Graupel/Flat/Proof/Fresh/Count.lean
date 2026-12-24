import Graupel.Flat.Proof.Fresh.Layer
import Graupel.Proof.SignSetCount
/-! # Flat Graupel: the calls of H that the layer over the game that redraws values makes -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Sign.SetAt (own_of calls_digest calls_verify)
variable (C : Caps) (k : Holder)
attribute [local irreducible] bestOffset offsetPoint firstGood

def isAsk : Boxed → Bool | .ask _ => true | .set _ => false
abbrev asks : Below → Bool := onBelow isAsk
theorem calls_hash (y) : Law.Calls asks (askH y) 1 := calls_one _
theorem calls_picked (d o) : Law.Calls asks (picked k askH d o) 16 := Law.calls_map.2
  (calls_add (n := 16 * 1) (m := 0) (calls_each fun _ => Law.calls_map.2 (calls_hash _)) fun _ => calls_pure _)
theorem calls_ranked (y : Fin 16 → Bytes) (d) : Law.Calls asks (each 16 (fun j => askH (y j)) >>= picked k askH d) 32 :=
  calls_add (n := 16 * 1) (m := 16) (calls_each fun _ => calls_hash _) (calls_picked k d)
theorem calls_opens (d μ W) : Law.Calls asks ((boxing C k).opens d μ W ()) 32 :=
  calls_add (n := 0) (m := 32) ⟨le_rfl, fun _ => trivial⟩ fun _ => Law.calls_map.2 (calls_ranked k ..)
theorem calls_tells (d r) : Law.Calls asks ((boxing C k).tells d r ()) 32 := Law.calls_map.2
  (calls_ite (calls_pure _) (calls_add (n := 32) (m := 0) (calls_ranked k ..) fun _ => calls_pure _))
theorem calls_closes (x d) : Law.Calls asks ((boxing C k).closes x d ()) 0 :=
  calls_via (k := 1) (calls_digits C k x d.1 ()) fun z => by rcases z with (_ | _) | _ <;> exact calls_call _ le_rfl
theorem calls_forges (o s) : Law.Calls asks ((boxing C k).forges k.pk o s) 6 := by
  cases o
  · trivial
  · exact calls_add (n := 4) (m := 2) (calls_verify calls_hash ..) fun _ =>
      calls_add (m := 0) (calls_digest calls_hash ..) fun _ => trivial
/-- The calls that an attempt may still cause. -/
def cost : Stage (Slot Try) → ℕ | .fixed _ => 66 | .opened .. => 32 | _ => 0
def left (t : Tries PlainBlock (Slot Try)) : ℕ := (C.tries - t.used.length) * 66 + load cost t + 6
theorem serve_spends (x) (t : Tries PlainBlock (Slot Try)) (n : ℕ) (hx : ¬ x.isOra) (h : left C t ≤ n) :
    Law.Spends asks ((boxing C k).serve C k.pk x (t, ())) n fun r m => left C r.2.1 ≤ m := by
  have calm {β ρ : Type} {p : Prog Below Below.Ans β} {j n : ℕ} (c : Law.Calls asks p j) {f : β → ρ × Tries PlainBlock _ × Unit}
      (e : ∀ b, left C (f b).2.1 + j ≤ n) (l : j ≤ n) : Law.Spends asks (f <$> p) n fun r m => left C r.2.1 ≤ m :=
    Law.spends_map.2 (Law.spends_of_calls c l fun b _ l => by have := e b; omega)
  have put {τ x} (e : t.stage τ = x) (y l) : left C { t.put τ y with freed := l } + cost x = left C t + cost y := by
    have := load_put cost t τ y
    show (C.tries - t.used.length) * 66 + load cost (t.put τ y) + 6 + cost x = _
    rw [e] at this; unfold left; omega
  have most {τ x} (e : t.stage τ = x) : cost x ≤ n := by
    have := le_load cost t τ
    rw [e] at this; unfold left at h; omega
  rcases x with z | nb | x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x
  · exact (hx rfl).elim
  · refine calm (j := 0) ?_ (fun b => (Nat.add_zero _).trans_le (by cases b <;> exact h)) (Nat.zero_le _)
    simp only [boxing, fresh]
    exact calls_ite (calls_add (n := 0) (m := 0) (calls_sample _) fun _ => Law.calls_map.2 (calls_sample _)) (calls_pure _)
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_unready _ C _ (not_exists.1 r)]; exact h
    obtain ⟨b, r⟩ := r
    have room := r.2.2.2
    rw [serve_fix _ C _ r]
    refine calm (j := 0) (calls_sample _) (fun y => ?_) (Nat.zero_le _)
    have : load cost (t.put x.τ (.fixed y.2)) + 0 = load cost t + 66 := by
      have := load_put cost t x.τ (.fixed y.2); rwa [r.2.1] at this
    show (C.tries - (t.used.length + 1)) * 66 + load cost (t.put x.τ (.fixed y.2)) + 6 + 0 ≤ n
    unfold left at h; omega
  · cases e : t.stage τ <;> simp only [Code.serve, e] <;> try exact h
    have l : 66 ≤ n := most e
    refine Law.spends_bind.2 (Law.spends_of_calls (calls_digest calls_hash ..) (by omega) fun μ j l' => ?_)
    refine calm (calls_opens C k ..) (fun y => ?_) (by omega)
    have : left C (t.put τ (.opened μ y.2.1)) + 66 = left C t + 32 := put e _ t.freed
    show left C (t.put τ (.opened μ y.2.1)) + 32 ≤ j
    omega
  · cases e : t.stage τ <;> simp only [Code.serve, e] <;> try exact h
    split_ifs; swap; · exact h
    refine calm (calls_tells C k ..) (fun y => le_trans (le_of_eq ((put e _ t.freed).trans ?_)) h) (most e)
    cases y <;> exact Nat.add_zero _
  · cases e : t.stage x.τ <;> simp only [Code.serve, e] <;> try exact h
    next μ d =>
    have fits (l : List Bytes) : left C { t.put x.τ .over with freed := l } + 0 ≤ n := (put e .over l).le.trans ((Nat.add_zero _).trans_le h)
    exact calm (calls_closes C k x d) (fun y => fits _) (Nat.zero_le _)
theorem profile : (toRedraw C k).Profile Call.isOra isAsk (max · 1) := fun x s hx => by
  rcases x with ((y | ⟨i, j, r⟩) | z) | _ | _
  · exact ⟨asking (.inl (.H y)), rfl, fun _ => weigh_below rfl (le_max_left ..)⟩
  · exact ⟨asking (.inl (.last i j r)), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  · exact ⟨asking (.inr z), rfl, fun _ => weigh_side _ (le_max_right ..)⟩
  all_goals cases hx
theorem owned (B) : (toRedraw C k).Own Call.isOra asks B (66 * C.tries + 6) := by
  refine own_of (toRedraw C k) _ _ (fun s => left C s.1) _ (fun _ => ?_) (fun x s n hx h => serve_spends C k x s.1 n hx h)
    (fun o s => Law.calls_mono (calls_forges C k ..) (Nat.le_add_left ..)) B
  show (C.tries - 0) * 66 + load cost .start + 6 ≤ 66 * C.tries + 6
  rw [load_start rfl]; omega
end Graupel.Flat.Signer.Anew
