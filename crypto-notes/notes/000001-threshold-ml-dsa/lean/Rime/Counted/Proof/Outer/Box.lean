import Rime.Counted.Proof.Base
import Rime.Counted.Proof.Library.Box
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Counted.Witness
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted
open Classical Common Cost.Val
open Rime
open Common (Bytes Prog call)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open scoped ENNReal
variable {Q Q₂ α β : Type} {R : Q → Type} {R₂ : Q₂ → Type} {δ : ℝ≥0∞} {E : Library} {v : Val}

section
variable [Data Q] [∀ z, Data (R z)] [∀ z, Cost.Inj (R z)] [Data β] {long : Q → Bool} {f : ℕ}
def shortPort (R : Q → Type) [∀ z, Data (R z)] (long : Q → Bool) (f : ℕ) : Port Q R :=
  ⟨fun z u => u = .inl (code z) ∧ ¬ long z, fun _ => exact, fun _ => f⟩
theorem sim_short {P : β → Prop} : ∀ (p : Prog Q R β) (q : ℕ), Law.Calls (fun _ => true) p q → Law.Calls long p 0 → Leaves P p →
    Sim δ (shortPort R long f) (fun b w g => w = code b ∧ P b ∧ g ≤ q * f) p ((Cost.coded p).via fun z => call (Sum.inl z))
  | .ret b, q, _, _, h => .ret ⟨rfl, h, Nat.zero_le _⟩
  | .draw l k, q, hq, hw, h => Sim.same l fun b hb => sim_short (k b) q (hq b hb) (hw b hb) (h b)
  | .ask z k, q, hq, hw, h => .ask ⟨rfl, fun e => by have := hw.1; simp [e] at this⟩ fun r w hr => by
    obtain rfl : w = code r := hr
    change Sim _ _ _ _ (Prog.via _ (dite _ _ _))
    have hc : Codes (R z) (code r) := ⟨r, rfl⟩
    rw [dif_pos hc, choose_code r hc]
    refine (sim_short (k r) _ (hq.2 r) (Nat.zero_sub _ ▸ hw.2 r) (h r)).mono fun b w g ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩
    have h5 : 1 ≤ q := hq.1
    simp only [Bool.toNat_true] at h3
    change g + f ≤ _
    rw [← Nat.sub_add_cancel h5, Nat.add_mul]; omega
theorem box_short [Data α] [Cost.Inj α] {F : α → Prog Q R β} {a : α} {r : Cost.Rep β} {J : Port Q₂ R₂} {g : (z : Q) → Prog Q₂ R₂ (R z)}
    {j n m q k : ℕ} {c d : Code} (A : ∀ z, ¬ long z → Cost.Ex E δ J (pair v (code z)) (g z) exact d m) (hb : E.box j = boxed F)
    (h : Ev E v a exact c n) (hf : E.fee j (code a) ≤ k) (hq : Law.Calls (fun _ => true) (F a) q) (hw : Law.Calls long (F a) 0)
    (hl : Leaves (fun b => r b (code b)) (F a)) : Cost.Ex E δ J v ((F a).via g) r (boxBy j c d) (n + k + q * (m + 7) + 7) := by
  have H : Vias E δ (shortPort R long (m + 7)) J v g d := Vias.of (fun _ _ hc => by cases hc.1) fun y u hc => by
    obtain rfl := Sum.inl.inj hc.1
    exact ⟨_, A y hc.2, le_rfl⟩
  obtain ⟨_, i, h1, rfl, h3⟩ := h.out
  have B : Sim δ (shortPort R long (m + 7)) (fun b (y : Val × ℕ) g => r b y.1 ∧ y.2 + g ≤ k + q * (m + 7) + 1) (F a)
      (run E (.box j) (code a)) := by
    change Sim _ _ _ _ (Prog.bind ((E.box j (code a)).via _) _)
    rw [hb, boxed_code]
    refine (sim_short _ q hq hw hl).right _ ?_
    rintro b _ g ⟨rfl, h4, h5⟩
    exact ⟨h4, by simp only; omega⟩
  refine ⟨?_⟩
  rw [run, run, h1]
  refine (Sim.via H B).right _ ?_
  rintro b z e ⟨y, g, ⟨h4, h5⟩, h6, h7⟩
  exact ⟨h6 ▸ h4, by simp only; omega⟩
end

class Handles (E : Library) (δ : ℝ≥0∞) (J : Port Q R) (v : Val) (x : Caps) (g : (z : Hash) → Prog Q R (Ans x.L z)) (d : outParam Code)
    (m : outParam ℕ) : Prop where
  out : ∀ z : Hash, (code z).size ≤ x.lam → Cost.Ex E δ J (pair v (code z)) (g z) exact d m
abbrev tagged : Code := .comp .ask (.pair (.num 0) .snd)
theorem Handles.tagged {J : Port Q R} {x : Caps} {e : Hash → Q} {k : (z : Hash) → R (e z) → Ans x.L z} {f : ℕ}
    (h : ∀ z : Hash, (code z).size ≤ x.lam → J.call (e z) (.inl (pair (num 0) (code z))) ∧ J.fee (e z) ≤ f ∧
      ∀ r w, J.reply (e z) r w → w = code (k z r)) :
    Handles E δ J v x (fun z => .ask (e z) fun r => .ret (k z r)) Counted.tagged (x.lam + f + 6) := ⟨fun z hz => ⟨by
  obtain ⟨a, b, c⟩ := h z hz
  exact .ask a fun r w hr => .ret ⟨c r w hr, by simp only [Val.size, Val.snd, Nat.size_zero]; omega⟩⟩⟩

instance {L : ℕ} : ∀ z : Hash, Cost.Inj (Ans L z) | .inl _ => ⟨inj Wide.Stream⟩ | .inr _ => ⟨inj (B L)⟩
variable {J : Port Q R} {x : Caps} {κ : Dues} {g : (z : Hash) → Prog Q R (Ans x.L z)} {c d : Code} {n m s : ℕ}
theorem Handles.short (A : Handles E δ J v x g d m) (z : Hash) (h : ¬ (decide (x.lam < (code z).size) = true)) :
    Cost.Ex E δ J (pair v (code z)) (g z) exact d m := A.out z (by simpa using h)
theorem key_by [S : Scheme E x κ] (A : Handles E δ J v x g d m) {xi : Key} (h : Ev E v xi exact c n) :
    Cost.Ex E δ J v ((x.S.key xi).via g) (sized 20738) (boxBy 5 c d) (n + κ.key + x.b * (m + 7) + 265) :=
  (box_short A.short S.key.1 h (S.key.2 _) (S.ok.1.costs.1 xi) (S.ok.2.1 xi)
    (leaves_all (fun b => ⟨rfl, (b_size b).le⟩) _)).mono (fun _ _ => id) (by rw [b_size]; omega)
theorem sign_by [S : Scheme E x κ] (A : Handles E δ J v x g d m) {xi rnd : Key} {a y : Bytes} (hl : a.length + y.length ≤ 128)
    (h : Ev E v (xi, a, y, rnd) exact c n) :
    Cost.Ex E δ J v ((x.S.sign xi a y rnd).via g) (sized (2 ^ 16)) (boxBy 6 c d) (n + κ.sign + x.b * (m + 7) + 1554) := by
  refine (box_short (F := fun z : _ × _ × _ × _ => x.S.sign z.1 z.2.1 z.2.2.1 z.2.2.2) A.short S.sign.1 h (S.sign.2 _)
    (S.ok.1.costs.2.1 xi a y rnd) (((S.ok.2.2 a y).2 hl).2 xi rnd)
    (((S.ok.2.2 a y).1 xi rnd).mono fun _ u => ⟨rfl, u⟩)).mono (fun _ _ => id) ?_
  change n + ((code xi).size + ((code a).size + ((code y).size + (code rnd).size + 1) + 1) + 1 + _) + _ + _ ≤ _
  rw [b_size, b_size, Cost.Met.bytes_size, Cost.Met.bytes_size]; omega
theorem verify_by [S : Scheme E x κ] (A : Handles E δ J v x g d m) {vk : B 2592} {a y t : Bytes} (hl : a.length + y.length ≤ 128)
    (ht : (code t).size ≤ s) (h : Ev E v (vk, a, y, t) exact c n) :
    Cost.Ex E δ J v ((x.S.verify vk a y t).via g) (sized 2) (boxBy 7 c d) (n + s + κ.verify + x.b * (m + 7) + 21776) := by
  refine (box_short (F := fun z : _ × _ × _ × _ => x.S.verify z.1 z.2.1 z.2.2.1 z.2.2.2) A.short S.verify.1 h (S.verify.2 _)
    (S.ok.1.costs.2.2 vk a y t) (((S.ok.2.2 a y).2 hl).1 vk t)
    (leaves_all (fun b => ⟨rfl, Small.out b⟩) _)).mono (fun _ _ => id) ?_
  change n + ((code vk).size + ((code a).size + ((code y).size + (code t).size + 1) + 1) + 1 + _) + _ + _ ≤ _
  rw [b_size, Cost.Met.bytes_size, Cost.Met.bytes_size]; omega
end Rime.Counted
