import Gyre.Async.Proof.Digests.Alg
import Gyre.Async.Proof.Digests.Vals
import Gyre.Async.Proof.Model.BasicClaims
import Gyre.Async.Proof.Model.DealingStep
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.View
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {σ : State P A} {s : Sid P A}
section Comp
omit [CommRing A] [DecidableEq A] [DecidableEq P]
variable (g g' : Leaf P A → Leaf P A)
theorem hd_comp (H : Header P A) : onHd g (onHd g' H) = onHd (g ∘ g') H := by simp [onHd, Function.comp_def]
theorem stmt_comp (st : Stmt P A) : onStmt g (onStmt g' st) = onStmt (g ∘ g') st := by
  simp [onStmt, onSay, Function.comp_def, hd_comp]
  exact fun _ _ => rfl
theorem sts_comp (D : Stmts P A) : onSts g (onSts g' D) = onSts (g ∘ g') D := by
  simp [onSts, Function.comp_def, stmt_comp]
theorem digest_comp (dg : Digest P A) : onDigest g (onDigest g' dg) = onDigest (g ∘ g') dg := by
  simp [onDigest, sts_comp]
theorem proof_comp (pf : Proof P A) : onProof g (onProof g' pf) = onProof (g ∘ g') pf := by
  simp [onProof, Function.comp_def, digest_comp]
theorem signed_comp (b : Signed P A) : onSigned g (onSigned g' b) = onSigned (g ∘ g') b := by
  cases b <;> simp [onSigned, stmt_comp]
theorem entry_comp (e : Entry P A) : onEntry g (onEntry g' e) = onEntry (g ∘ g') e := by
  cases e <;> simp [onEntry, sts_comp]
theorem pay_comp (y : Pay P A) : onPay g (onPay g' y) = onPay (g ∘ g') y := by
  cases y <;> simp only [onPay, hd_comp, sts_comp, stmt_comp, entry_comp, digest_comp, proof_comp]
end Comp

theorem findSome_image {α β γ : Type} {f : α → Option β} {f' : α → Option γ} {g : β → γ} :
    ∀ {ys : List α}, (∀ y ∈ ys, f' y = (f y).map g) → ys.findSome? f' = (ys.findSome? f).map g
  | [], _ => rfl
  | y :: ys, e => by
    rw [List.findSome?_cons, List.findSome?_cons, e y (by simp)]
    cases f y with
    | none => exact findSome_image fun z hz => e z (by simp [hz])
    | some b => rfl

theorem honest_position {c : Ctx K A P} {h : ℕ} (e : c.honest s h = true) : 1 ≤ h ∧ h ≤ s.n := by
  obtain ⟨p, hp, -⟩ := (Option.any_eq_true _ _).1 e
  simp only [Sid.party, Committee.party] at hp
  split at hp
  · cases hp
  · have := (List.getElem?_eq_some_iff.1 hp).1
    simp only [Sid.n, Committee.n]
    omega

theorem leaf_open (R : Rel m c') {lf : Leaf P A}
    (e : ¬ (m.c.honest lf.sid lf.i = true ∧ m.c.honest lf.sid lf.l = true ∧
      (lf.h = 0 ∨ m.c.honest lf.sid lf.h = true))) :
    m.leaf lf = lf := by
  unfold Mv.leaf
  split
  · rename_i a
    have : m.c.honest lf.sid lf.h = false := by
      rw [← Bool.not_eq_true]; exact fun b => e ⟨a.1.2.1, a.1.2.2, .inr b⟩
    rw [R.corrupt _ _ a.1.1 (a.2.resolve_left fun b => e ⟨a.1.2.1, a.1.2.2, .inl b⟩) this, zero_smul, add_zero]
  · rfl

theorem part_moved (R : Rel m c') {b i l h : ℕ} (a : m.At s i l) (hh : h ≤ s.n) {ks : List (List A)}
    (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) :
    m.c.I.interp (List.range (s.f + 1)) ((Ctx.keyOf (m.keys s b i ks) l).getD · 0) h =
      m.c.I.interp (List.range (s.f + 1)) ((Ctx.keyOf ks l).getD · 0) h + m.lag s h • m.d s b i l := by
  have h2 := honest_position a.2.2
  have h3 : l - 1 < ks.length := by omega
  have h1 := hk.2 _ (List.getElem_mem h3)
  have hf := R.small s a.1
  rw [← R.poly s (List.range (s.f + 1)) h _ a.1 List.nodup_range (by simp)
    (fun y hy => by have := List.mem_range.1 hy; omega) hh, ← interp_add]
  refine congrFun (interp_congr _ fun y hy => ?_) _
  have hy := List.mem_range.1 hy
  simp only [Ctx.keyOf, Mv.keys, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem h3,
    Option.map_some, Option.getD_some, Nat.sub_add_cancel h2.1, Mv.key, if_pos a]
  simp [List.getElem?_eq_getElem (show y < ks[l - 1].length by omega)]

theorem pay_corrupt (R : Rel m c') (hG : m.c.Good) (hr : m.c.Reachable .none σ) {y} (hy : y ∈ σ.net) {fr : Frame P A}
    (e : y.x.2 = .frame fr) (hc : m.c.cor y.x.1 = true) :
    m.pay true fr.sid fr.src fr.dst fr.pay = onPay m.leaf fr.pay := by
  have h := Dealing.inv_reach hG hr
  have hO : Dealing.OneHeld m.c := m.c.always_oneDecision hG
  obtain ⟨h1, h2⟩ := h.net y hy fr e
  have hd : m.c.honest fr.sid fr.dst = false := by simp [Ctx.honest, h1, hc]
  rcases h2 with h2 | ⟨x, hx, sh, -, hm⟩
  · rw [h2]; rfl
  have k : Dealing.MadeOk m.c x fr.sid fr.dst fr.pay := h.facts x hx _ hm
  have fix : ∀ {ls : List (Leaf P A)}, (∀ lf ∈ ls, m.leaf lf = lf) → ls.map (m.whole true) = ls :=
    fun h => (List.map_congr_left fun lf hl => h lf hl).trans (List.map_id _)
  cases hp : fr.pay with
  | deal H key item =>
    have : m.key fr.sid H.b fr.src fr.dst key = key := if_neg fun a => by simp [a.2.2] at hd
    simp only [Mv.pay, onPay, this]
  | answer b D lvs =>
    rw [hp] at k
    rw [Mv.pay, fix fun lf hl => leaf_open R fun a => by
      have := a.2.2
      rw [(k lf hl).1, (k lf hl).2, hd] at this
      rcases this with e0 | e0
      · simp [Sid.party, Committee.party, e0] at h1
      · cases e0]
    rfl
  | forward i H lf =>
    rw [hp] at k
    have : m.whole true lf = lf := leaf_open R fun a => by have := a.2.1; rw [k.1, k.2, hd] at this; cases this
    simp only [Mv.pay, onPay, this]
  | complaint i b lvs =>
    rw [hp] at k
    rw [Mv.pay, fix fun lf hl => leaf_open R fun a => by
      have := a.1; rw [(k.2 lf hl).1, (k.2 lf hl).2, k.1 hO] at this; cases this]
    rfl
  | help i b key lf =>
    rw [hp] at k
    have e1 : m.k0 fr.sid b i fr.src key = key := if_neg fun a => by have := k.1 hO; simp [a.2.1] at this
    obtain ⟨k1, j, sh', sts, H, key', item, -, -, -, -, -, rfl⟩ := k
    have e2 : m.whole true (m.c.mkLeaf fr.sid i H.prev H.N j key' item fr.dst) = _ :=
      leaf_open R fun a => by have := k1 hO; rw [show m.c.honest fr.sid i = true from a.1] at this; cases this
    simp only [Mv.pay, onPay, e1, e2]
  | _ => rfl

theorem ok_of_used (R : Rel m c') (hr : m.c.Reachable .none σ) (hx : x ∈ σ.procs) {st run pub}
    (hu : .used s st run pub ∈ x.mem) : m.ok s ∧ s.f + 1 ≤ s.m := by
  have I := (Basic.loc_reach m.c σ hr x hx).1
  obtain ⟨⟨j, sh, hj⟩, -⟩ := I _ hu
  obtain ⟨-, -, h1, -, h2, -⟩ := I _ hj
  have h3 : m.c.committeeOk s.committee = true := I _ h1
  refine ⟨R.ok s h3, ?_⟩
  simp only [Ctx.committeeOk, Ctx.openOk, Faults.none, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or] at h2 h3
  simp only [Sid.f, Sid.t] at h2 ⊢
  omega
end Gyre.Async.Rename.View
