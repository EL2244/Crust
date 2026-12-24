import MoulinMajority.Adaptive.Counted.Proof.AnswerRun
import MoulinMajority.Counted.Proof.Forgery.AnsLayMat
import MoulinMajority.Counted.Proof.Forgery.AnsLaySet
import MoulinMajority.Counted.Proof.Forgery.AnsPick
/-! # The circuits of the code that answers queries -/
noncomputable section
set_option exponentiation.threshold 10300
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8000
set_option synthInstance.checkSynthOrder false
namespace MoulinMajority.Counted.Answer
open Cost Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy Moulin.Proof MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Ans
open Cost.Data (code)
variable {L : Lent} {a g u : ℕ} {T t₁ t₂ t₃ : Shape} {C : Val} {hash : Code}

theorem gt_lanes : ∀ n ≤ 12, Gt' L a g (lanes n) (node (around (rows n (.bits 44))) (reg 35)) (reg (45 * n + 35)) (124 * n + 23 * (n * n) + 1)
  | 0, _ => gt_snd
  | n + 1, h => by
    have := gt_lanes n (by omega)
    refine (Gt'.into (A := node (node (Ab'.nat 44 0) (around (rows n (.bits 44)))) (reg 35)) (by unfold lanes; infer_instance) (reg_le (by omega))).le ?_
    rw [show (n + 1) * (n + 1) = n * n + 2 * n + 1 by ring]; simp +ground only []; omega
abbrev rowAb : Ab' := node (reg 513) (node (around (rows 12 (.bits 44))) (reg 5))
instance gt_name : Gt' L a g rowName rowAb (reg 1138) 8500 := by
  have top : Gt' L a g rowEnd rowAb (node (around (rows 12 (.bits 44))) (reg 35)) 100 :=
    (Gt'.into inferInstance (nodes (.refl _) (reg_le (by decide)))).le (by decide +kernel)
  have := gt_comp (h' := top) (h := gt_lanes 12 le_rfl)
  exact (Gt'.into inferInstance (reg_le (by decide +kernel))).le (by decide +kernel)

/-- The code c answers queries of kind j at the register s by a circuit, with k units to spare, where p d permutations give what d reads. -/
def Lay (c : Code) (j : ℕ) (s T : Shape) (p : Need → ℕ) (a g u k : ℕ) : Prop :=
  ∃ x ∈ lay (lends true) a g c (.node (.node (.known (num (9 + j))) s) T), ∀ d, x.pre + (x.back d).1 + k ≤ units nums a g j u (p d)
theorem lay_pick {c₀ c₁ c₂ : Code} {s p} {j : ℕ} (h : j = 0 ∧ Lay c₀ j s T p a g u 60 ∨ j = 1 ∧ Lay c₁ j s T p a g u 60 ∨ j = 2 ∧ Lay c₂ j s T p a g u 60) :
    Lay (.ite (Programs.Ans.above 10) c₂ (.ite (Programs.Ans.above 9) c₁ c₀)) j s T p a g u 0 := by
  have done {c c' t} {n : Need → ℕ} (hc : ∀ o n, Flows (lends true) a g c t o n → Flows (lends true) a g c' t o fun d => n d + 34)
      (h : ∃ x ∈ lay (lends true) a g c t, ∀ d, x.pre + (x.back d).1 + 60 ≤ n d) : ∃ x ∈ lay (lends true) a g c' t, ∀ d, x.pre + (x.back d).1 + 0 ≤ n d := by
    obtain ⟨x, h1, h2⟩ := h
    obtain ⟨y, k1, -, k2⟩ := hc x.out _ ⟨x, h1, rfl, fun _ => le_rfl⟩
    exact ⟨y, k1, fun d => by have := k2 d; have := h2 d; beta_reduce at *; omega⟩
  have yes {b c c' t o n} (h : Flows (lends true) a g b t (.known (num 1)) fun _ => 16) (h' : Flows (lends true) a g c t o n) :
      Flows (lends true) a g (.ite b c c') t o fun d => n d + 16 + 1 := h.test (by rwa [if_neg (by simp)])
  have no {b c c' t o n} (h : Flows (lends true) a g b t (.known (num 0)) fun _ => 16) (h' : Flows (lends true) a g c' t o n) :
      Flows (lends true) a g (.ite b c c') t o fun d => n d + 16 + 1 := h.test (by rwa [if_pos rfl])
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> refine done (fun o n f => ?_) h
  exacts [no (flows_above 9 10) (no (flows_above 9 9) f), no (flows_above 10 10) (yes (flows_above 10 9) f),
    (yes (flows_above 11 10) f).le fun _ => by omega]
theorem lay_h : Lay (answerBy (.comp .ask (.comp .id .fst))) 0 (string u) (.node t₁ (.node t₂ (.node t₃ (.table C (.bits 2049))))) (perms 0) a g u 0 :=
  lay_pick (.inl ⟨rfl, lays_sisH row0 a (Nat.zero_le a) g u 0 0⟩)
theorem lay_a {rho : Shared.Gauss.Key} {A : Common.Mat} :
    Lay (answerBy hash) 1 (string u) (.node t₁ (.node t₂ (.node (.known (code (rho, A))) t₃))) (perms 1) a g u 0 :=
  lay_pick (.inr (.inl ⟨rfl, lays_plantA row1 a (Nat.zero_le a) g u 0 0⟩))
theorem lay_tie : Lay (answerBy hash) 2 (.node (.bits 513) (.node (rows 12 (.bits 44)) (.bits 5))) T (squeezed 0 (.bits 10241)) a g u 0 := by
  have keys : Gt' (lends true) a g (.pair rowKey (.num 0)) (node (node (kn (num 11)) rowAb) (around T)) _ _ := inferInstance
  obtain ⟨x, h1, h2⟩ := (tot_after keys (nz_topLive (k := 10241) (nz_keep gt_id (by decide)) (Gt'.sh inferInstance) Nat.size_pow (by decide)
    (by decide)).tot).ends (t := .node (.node (.known (num 11)) (.node (.bits 513) (.node (rows 12 (.bits 44)) (.bits 5)))) T)
    ⟨trivial, ⟨trivial, rfl, trivial, reg_bits (by decide) le_rfl, trivial, around_has _, reg_bits (by decide) le_rfl⟩, around_has T⟩ 10241
  refine lay_pick (.inr (.inr ⟨rfl, x, h1, fun d => ?_⟩))
  obtain ⟨n, n1, n2, n3⟩ := h2 d
  rw [row2.units, show squeezed 0 (.bits 10241) d = (d.cut (10241 + 1) + 1086) / 1088 from rfl]
  generalize (d.cut (10241 + 1) + 1086) / 1088 = p at *
  simp +ground only [] at n3
  have := Nat.mul_le_mul_left g (show sponge 1278 10240 n ≤ 2 + (p - 1) by unfold sponge; split_ifs <;> omega)
  rw [if_neg (by omega), if_neg (by omega)]
  have : min n 10241 + min n 10240 + min n 10241 ≤ 3267 + 3264 * (p - 1) := by omega
  nlinarith
end MoulinMajority.Counted.Answer
