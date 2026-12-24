import Gyre.Async.Proof.Fallback.LuckMulChain
import Gyre.Async.Proof.Keys.LuckVec
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Luck Gyre.Async.Whole Gyre.Async.Whole.Chain Gyre.Async.Base Gyre.Async.Base.Luck
variable {L : Type} [Field L] [Algebra Fq L]

variable {s : Sid ℕ (V L)} {ds : List (Stmts ℕ (V L))} {st : Step} {j : ℕ} {p : Game.Setup L} {τ : Tb L} {υ υ' : Ub L} (c : Ctx Fq (V L) ℕ)
theorem weight_congr {hs} (h : υ' (callM s ds st j (p.veiled s j hs) [] [] 0) = υ (callM s ds st j (p.veiled s j hs) [] [] 0)) :
    (proved₃ p τ υ' c).weight s ds st j hs = (proved₃ p τ υ c).weight s ds st j hs := by
  rw [proved_weight, proved_weight, h]
section Chain
variable {ys : List Shape} {pub : Pub ℕ (V L)} {hs : List (List (V L) × ℕ)} {ts : List (V L)}
  (h0 : υ' (callM s pub.deals st j (p.veiled s j hs) [] [] 0) = υ (callM s pub.deals st j (p.veiled s j hs) [] [] 0))
  (h1 : υ' (callM s pub.deals st j (p.veiled s j hs) ts [] 1) = υ (callM s pub.deals st j (p.veiled s j hs) ts [] 1))
include h1 in
theorem omega_congr : omegaAt (box₂ p c υ' τ) s ys pub st j hs ts = omegaAt (box₂ p c υ τ) s ys pub st j hs ts := by
  simp only [omegaAt, box₂, Plan.boxP, h1]
include h0 h1
theorem mulW_congr : mulW (proved₃ p τ υ' c) (box₂ p c υ' τ) s ys pub st j hs ts =
    mulW (proved₃ p τ υ c) (box₂ p c υ τ) s ys pub st j hs ts := by
  funext t
  rw [mulW, mulW, weight_congr c h0, omega_congr c h1]
theorem mulSum_congr : mulSum (proved₃ p τ υ' c) (box₂ p c υ' τ) s ys pub st j hs ts =
    mulSum (proved₃ p τ υ c) (box₂ p c υ τ) s ys pub st j hs ts := by
  rw [mulSum, mulSum, weight_congr c h0, omega_congr c h1, mulW_congr c h0 h1]
  rfl
theorem mulMasked_take (x : Wire → V L) (n : ℕ) (hr : ∀ b, 2 * b + 2 < n →
      2 * b + 2 < ((proved₃ p τ υ c).mulMasked s ys pub st j hs ts x).length →
      υ' (callM s pub.deals st j (p.veiled s j hs) ts (((proved₃ p τ υ c).mulMasked s ys pub st j hs ts x).take (2 * b + 2)) 2) =
        υ (callM s pub.deals st j (p.veiled s j hs) ts (((proved₃ p τ υ c).mulMasked s ys pub st j hs ts x).take (2 * b + 2)) 2)) :
    ((proved₃ p τ υ' c).mulMasked s ys pub st j hs ts x).take n = ((proved₃ p τ υ c).mulMasked s ys pub st j hs ts x).take n := by
  rw [proved_mulMasked] at hr ⊢
  rw [proved_mulMasked, mulMaskedP, mulMaskedP, mulW_congr c h0 h1]
  refine chainMasked_take _ _ _ x n fun b hb hn => congrArg (fun a : V L => diag (a 0)) (hr b hn ?_)
  rw [mulMaskedP, chainMasked_length]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hb two_pos) 2
end Chain
theorem mulMasked_length {ys pub hs ts ts'} (x : Wire → V L) : ((proved₃ p τ υ' c).mulMasked s ys pub st j hs ts' x).length =
    ((proved₃ p τ υ c).mulMasked s ys pub st j hs ts x).length := by
  rw [proved_mulMasked, proved_mulMasked]
  exact (chainMasked_length ..).trans (chainMasked_length ..).symm
theorem forms_congrM {ys} {pub : Pub ℕ (V L)} {pf : Proof ℕ (V L)} (ho : ∀ y, ¬ isM y → υ' y = υ y)
    (h : ∀ y ∈ uptoM (topM p.toSetup s pub.deals st j pf), υ' y = υ y) :
    (proved₃ p τ υ' c).weight s pub.deals st j pf.hashes = (proved₃ p τ υ c).weight s pub.deals st j pf.hashes ∧
      (proved₃ p τ υ' c).mulForms s ys pub st j pf = (proved₃ p τ υ c).mulForms s ys pub st j pf := by
  simp only [upto_topM, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨weight_congr c h0, ?_⟩
  rw [proved_mulForms, proved_mulForms]
  split_ifs with hv
  swap
  · rfl
  have hr : chal (m := mM p s ys st) ((box₂ p c υ' τ).mulCalls s ys pub st j pf.hashes pf.ts).rnd pf.masked =
      chal ((box₂ p c υ τ).mulCalls s ys pub st j pf.hashes pf.ts).rnd pf.masked := funext fun b =>
    congrArg (fun a : V L => diag (a 0)) (tailX_rnd (rp := (callM s pub.deals st j (p.veiled s j pf.hashes) pf.ts · 2))
      (j := b + 1) (fun _ h => h) ho (fun y hy => h2 y (List.mem_of_mem_take hy)) (by have := b.2; omega) b.1.lt_succ_self)
  have hz : ((box₂ p c υ' τ).mulCalls s ys pub st j pf.hashes pf.ts).zeta pf.masked =
      ((box₂ p c υ τ).mulCalls s ys pub st j pf.hashes pf.ts).zeta pf.masked :=
    congrArg (fun a : V L => diag (zetaOf a))
      (tailX_last (lp := (callM s pub.deals st j (p.veiled s j pf.hashes) pf.ts · 3)) (fun _ h => h) ho h2)
  funext e
  unfold mulFormsP chainForm
  rw [mulW_congr c h0 h1, mulSum_congr c h0 h1, hz]
  erw [hr]
  rfl

variable (pub : Pub ℕ (V L)) (pt : ℕ → Header ℕ (V L) → Val → V L) (salts : List ℕ)
def hashesOf (s : Sid ℕ (V L)) (st : Step) (j : ℕ) : List (List (V L) × ℕ) := ((noMul p c τ).proofOn .none s pub st j pt salts).hashes
def tsAt (υ : Ub L) (s : Sid ℕ (V L)) (st : Step) (j : ℕ) : List (V L) :=
  Hiding.tsOf s.f ((proved₃ p τ υ c).weight s pub.deals st j (hashesOf (p := p) (τ := τ) c pub pt salts s st j))
    ((noMul p c τ).colsOn .none s pub st j pt) ((noMul p c τ).masksOn .none s pub st j pt)
theorem proofOn_eq : (proved₃ p τ υ c).proofOn .none s pub st j pt salts =
    ⟨none, hashesOf (p := p) (τ := τ) c pub pt salts s st j, tsAt (p := p) (τ := τ) c pub pt salts υ s st j,
      (proved₃ p τ υ c).mulMasked s ((noMul p c τ).shapes .none s pub.deals) pub st j (hashesOf (p := p) (τ := τ) c pub pt salts s st j)
        (tsAt (p := p) (τ := τ) c pub pt salts υ s st j) ((noMul p c τ).wires .none s pub pt)⟩ := by
  have e : ∀ W l, (Vec.setMul (noMul p c τ) W l).proofOn .none s pub st j pt salts =
      ⟨none, hashesOf (p := p) (τ := τ) c pub pt salts s st j, Hiding.tsOf s.f (W s pub.deals st j (hashesOf (p := p) (τ := τ) c pub pt salts s st j))
        ((noMul p c τ).colsOn .none s pub st j pt) ((noMul p c τ).masksOn .none s pub st j pt),
        l.1 s ((noMul p c τ).shapes .none s pub.deals) pub st j (hashesOf (p := p) (τ := τ) c pub pt salts s st j)
          (Hiding.tsOf s.f (W s pub.deals st j (hashesOf (p := p) (τ := τ) c pub pt salts s st j))
            ((noMul p c τ).colsOn .none s pub st j pt) ((noMul p c τ).masksOn .none s pub st j pt))
          ((noMul p c τ).wires .none s pub pt)⟩ := fun W l => by
    unfold hashesOf
    generalize noMul p c τ = d
    rw [Ctx.proofOn, Vec.colsOn_set, Vec.masksOn_set, Vec.wires_set]
    rfl
  exact (congrArg (fun d : Ctx Fq (V L) ℕ => d.proofOn .none s pub st j pt salts) (proved_set p c υ τ)).trans (e _ _)
variable {pub pt salts}
theorem own_order (ho : ∀ y, ¬ isM y → υ' y = υ y) (n : ℕ)
    (h : ∀ y ∈ (uptoM (topM p.toSetup s pub.deals st j ((proved₃ p τ υ c).proofOn .none s pub st j pt salts))).take n, υ' y = υ y) :
    (uptoM (topM p.toSetup s pub.deals st j ((proved₃ p τ υ' c).proofOn .none s pub st j pt salts))).take (n + 1) =
      (uptoM (topM p.toSetup s pub.deals st j ((proved₃ p τ υ c).proofOn .none s pub st j pt salts))).take (n + 1) := by
  simp only [proofOn_eq, upto_topM] at h ⊢
  rcases n with _ | n
  · simp only [List.take_succ_cons, List.take_zero]
  simp only [List.take_succ_cons, List.forall_mem_cons] at h ⊢
  have e : tsAt (p := p) (τ := τ) c pub pt salts υ' s st j = tsAt (p := p) (τ := τ) c pub pt salts υ s st j := by rw [tsAt, tsAt, weight_congr c h.1]
  rw [e]
  rcases n with _ | n
  · simp only [List.take_zero]
  simp only [List.take_succ_cons, List.forall_mem_cons] at h
  rw [tailX_take _ _ (mulMasked_length c _) (mulMasked_take c h.1 h.2.1 _ _ fun b hb hl =>
    tailX_rnd (rp := (callM s pub.deals st j _ _ · 2)) (fun _ h => h) ho h.2.2 hl (by omega))]
theorem own_congr (ho : ∀ y, ¬ isM y → υ' y = υ y)
    (h : ∀ y ∈ uptoM (topM p.toSetup s pub.deals st j ((proved₃ p τ υ c).proofOn .none s pub st j pt salts)), υ' y = υ y) :
    (proved₃ p τ υ' c).proofOn .none s pub st j pt salts = (proved₃ p τ υ c).proofOn .none s pub st j pt salts := by
  simp only [proofOn_eq, upto_topM, List.forall_mem_cons] at h ⊢
  have e : tsAt (p := p) (τ := τ) c pub pt salts υ' s st j = tsAt (p := p) (τ := τ) c pub pt salts υ s st j := by rw [tsAt, tsAt, weight_congr c h.1]
  rw [e]
  congr 1
  have key : ∀ {l l' : List (V L)}, l'.length = l.length → l'.take l.length = l.take l.length → l' = l := fun hl h => by
    rwa [List.take_length, ← hl, List.take_length] at h
  exact key (mulMasked_length c _) (mulMasked_take c h.1 h.2.1 _ _ fun b _ hl =>
    tailX_rnd (rp := (callM s pub.deals st j _ _ · 2)) (j := b + 1) (fun _ h => h) ho
      (fun y hy => h.2.2 y (List.mem_of_mem_take hy)) hl b.lt_succ_self)
end Gyre.Async.Coupling.Luck
