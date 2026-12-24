import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Calm
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Shapes` at the constants of ML-DSA-87.
/-! # The four steps that call coins or board, written out -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G : Ghost Γ} {id : B32} {run : ℕ}

/-! ## Step 1 -/
/-- The state after a first step that ends well. -/
def joined (s : State₂ Γ) (id : B32) (S : Finset (Party Γ.ρ)) {B : Order Γ} (d : Draws Γ B) (p : Round Γ) : State₂ Γ :=
  ((holds s id { set := S, order := B } { s.1.2.2 with listed := fun x => if x.1 = id then d.at x.2 else s.1.2.2.listed x }).1,
    update s.2 id (some p))
theorem join_form {S B} (m : s.1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row) : stepAt g i run (.inr (.pool1 id S B)) s =
    call (Ask₂.take id S B) >>= fun c : Option (ℕ → Coin) => c.elim (pure (.inner .refused, s)) fun c =>
      let p := opened g i s.1.2.2.pair id S B c; (do
      let d : Draws Γ B ← sample (entries i s.1.2.2 S B)
      if ∀ n, ∀ e ∈ d.at n, e.1.Fits then do
        let root ← call (Ask₂.commit id (d.leaves p)); let a ← sample (Common.unif B32); let b ← sample (Common.unif B32)
        pure (.line (entered g i id p root (a, b)).own, joined s id S d (entered g i id p root (a, b)))
      else pure (.inner .refused, s.1, update s.2 id (some p))) := by
  simp only [step_eq, innerAt, control, if_pos m, op, serve_seq, serve_call, op_join, _root_.map_bind, LawfulMonad.bind_assoc]
  congr 1; funext c; cases c; · simp
  simp only [Option.elim_some, LawfulMonad.bind_assoc]
  congr 1; funext d
  split
  · simp only [LawfulMonad.bind_assoc, pure_bind, if_true, serve_pure, map_pure, update_self, Option.elim_some]; rfl
  · simp
theorem join_still {S B} (m : ¬ (s.1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row)) : stepAt g i run (.inr (.pool1 id S B)) s = pure (.inner .refused, s) := by
  simp [step_eq, innerAt, control, if_neg m]

/-! ## Step 2 -/
theorem list_form {lines p} (e : s.2 id = some p) (m : p.step = 1 ∧ lines i = p.own) : stepAt g i run (.inr (.pool2 id lines)) s =
    (fun _ => (.secret p.secret, s.1, update s.2 id (some { p with step := 2, lines }))) <$>
      forMembers p.set () fun l => call (Ask₂.accept (id, l, (lines l).1)) := by
  simp only [step_eq, poolAt, e, Option.elim_some, Round.next, if_pos m, via_bind, via_members, via_ask₂, via_pure, _root_.map_bind,
    map_pure]
  exact bind_pure_comp ..
theorem list_still {lines} (m : ∀ p, s.2 id = some p → ¬ (p.step = 1 ∧ lines i = p.own)) :
    stepAt g i run (.inr (.pool2 id lines)) s = pure (.inner .refused, s) := by
  cases e : s.2 id
  · simp only [step_eq, poolAt, e]; rfl
  · simp only [step_eq, poolAt, e, Option.elim_some, Round.next, if_neg (m _ e)]; rfl

/-! ## Prove -/
/-- The party is about to prove. -/
structure Proving (i : Party Γ.ρ) (s : State₂ Γ) (id : B32) (b : ℕ) (n : ℕ) (os : Party Γ.ρ → Score) (x : Held Γ) (p : Round Γ)
    (ct : Dig) (c : Chal) : Prop where
  held : s.1.2.1.pools id = some x
  round : s.2 id = some p
  order : x.order = p.order
  stage : ∃ picks o, x.stage b = .scored ct picks o ∧ picks n = some c ∧ os i = o n
  code : ∀ k run, control k i run (.inr (.prove id b n os)) s.1.2.1 = op (.prove id (p.order.number b n) ct c (os i)) >>= fun ok : Bool =>
    if ok then pure (.proved ct n c (os i), s.1.2.1.staged id x b (.proved ct n c os)) else pure (.refused, s.1.2.1.staged id x b .used)
theorem prove_form {b n os x p ct c} (h : Proving i s id b n os x p ct c) : stepAt g i run (.inr (.prove id b n os)) s =
    (fun ok : Bool => if ok then (.proved (.proved ct n c (os i)) ((p.coins (p.order.number b n)).link p.lam), staged s id x b (.proved ct n c os) s.1.2.2)
      else (.inner .refused, staged s id x b .used s.1.2.2)) <$> call (Ask₂.prove (id, i, p.own.1)
        (claimAt g p i (p.order.number b n) ct c (os i) ((p.coins (p.order.number b n)).link p.lam)) (radius s.1.2.2 id (p.order.number b n))) := by
  simp only [step_eq, innerAt, h.code, op, serve_seq, serve_call, op_prove, h.round, Option.elim_some, bind_map_left, _root_.map_bind,
    ← bind_pure_comp (x := call _)]
  congr 1; funext ok; cases ok <;> simp <;> rfl
theorem prove_cases (h : Sound i k s G) (b n os) : (∃ x p ct c, Proving i s id b n os x p ct c) ∨
    ∃ s', stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, s') ∧
      Plain g k i run (.inr (.prove id b n os)) s G (.refused, s') := by
  have still (e : control s.1.1 i run (.inr (.prove id b n os)) s.1.2.1 = pure (.refused, s.1.2.1)) :
      stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, s) ∧ _ := ⟨by simp [step_eq, inner_pure e], plain_still (g := g) h e⟩
  cases e : s.1.2.1.pools id with
  | none => exact .inr ⟨s, still (by simp only [control, e])⟩
  | some x =>
    cases st : x.stage b <;> try (refine .inr ⟨s, still ?_⟩; simp only [control, e, st]; done)
    rename_i ct picks o
    have used (q : control s.1.1 i run (.inr (.prove id b n os)) s.1.2.1 = pure (.refused, s.1.2.1.staged id x b .used)) :
        stepAt g i run (.inr (.prove id b n os)) s = pure (.inner .refused, staged s id x b .used s.1.2.2) ∧
        Plain g k i run (.inr (.prove id b n os)) s G (.refused, staged s id x b .used s.1.2.2) :=
      ⟨by simp only [step_eq, inner_pure q, map_pure, if_true]; rfl, h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [st])) nofun
        (.inl ⟨by simp [st, Spent], rfl⟩), fun t ht => by rw [ht.ledgerAt, ← h.key, q]; exact ht.staged e nofun⟩
    cases pk : picks n with
    | none => exact .inr ⟨_, used (by simp only [control, e, st, pk])⟩
    | some c =>
      by_cases m : os i = o n ∧ (Γ.row x.order.row).InWindow (∑ j ∈ x.set, os j)
      · obtain ⟨p, e₁, -, e₃, -⟩ := h.held id x e
        exact .inl ⟨x, p, ct, c, e, e₁, e₃, ⟨picks, o, st, pk, m.1⟩, fun _ _ => by simp only [control, e, st, pk, if_pos m]; rw [m.1, e₃]⟩
      · exact .inr ⟨_, used (by simp only [control, e, st, pk, if_neg m])⟩

/-! ## Answer -/
theorem serve_each_still {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ}
    {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} {s : σ} (e : ∀ j, (f j).serve h s = (·, s) <$> f' j) :
    (each n f).serve h s = (·, s) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih fun j => e j.succ, serve_pure, _root_.map_bind, map_pure]
/-- The check of member `l`, where `sent` holds the shares of the link. -/
def checking (g : Fixed Γ) (id : B32) (p : Round Γ) (n : ℕ) (ct : Dig) (c : Chal) (os : Party Γ.ρ → Score) (sent : Party Γ.ρ → Option Four)
    (l : Party Γ.ρ) : Asks Γ Bool :=
  (sent l).elim (pure false) fun ℓ => call (Ask₂.verify (id, l, (p.lines l).1) (claimAt g p l n ct c (os l) ℓ))
theorem answer_form {b x p ct n c os} (e : s.1.2.1.pools id = some x) (e₁ : s.2 id = some p) (e₃ : x.order = p.order)
    (st : x.stage b = .proved ct n c os) :
    ∃ z, ∀ replies, stepAt g i run (.inr (.answer id b replies)) s =
      (fun ok => (.inner (if ∀ j, ok j = true then .response z else .refused), staged s id x b .used s.1.2.2)) <$>
        forMembers (x.set.erase i) true (checking g id p (p.order.number b n) ct c os (received i s id b replies)) := by
  rw [← e₃]
  obtain ⟨z, hz⟩ := op_respond g s.1.1 i s.1.2.2.pair id (s.1.2.2, s.2) x.set (x.order.number b n) ct c os
  refine ⟨z, fun replies => ?_⟩
  have : (forMembers (x.set.erase i) true fun j => op (.check id (x.order.number b n, j, ct, c, os j))).serve
      (opAt g s.1.1 i s.1.2.2.pair (received i s id b replies)) (s.1.2.2, s.2) = (·, (s.1.2.2, s.2)) <$>
      forMembers (x.set.erase i) true (checking g id p (x.order.number b n) ct c os (received i s id b replies)) :=
    serve_each_still fun l => by
      split
      · refine (serve_call _ (Op.check ..) _).trans ?_
        rw [op_check, e₁]; rfl
      · rfl
  simp only [step_eq, innerAt, control, e, st, serve_seq, this, bind_map_left, _root_.map_bind, ← bind_pure_comp (x := forMembers ..)]
  congr 1; funext ok
  by_cases m : ∀ j, ok j = true
  · simp only [Function.comp, m, implies_true, if_true, op, serve_seq, serve_call, hz]; rfl
  · simp only [Function.comp, m, if_false]; rfl
theorem answer_code {b} (m : ∀ x ct n c os, s.1.2.1.pools id = some x → x.stage b ≠ .proved ct n c os) (k) :
    control k i run (.inr (.answer id b)) s.1.2.1 = pure (.refused, s.1.2.1) := by
  cases e : s.1.2.1.pools id with
  | none => simp only [control, e]
  | some x => cases st : x.stage b <;> first | exact (m _ _ _ _ _ e st).elim | simp only [control, e, st]
theorem answer_still {b replies} (m : ∀ x ct n c os, s.1.2.1.pools id = some x → x.stage b ≠ .proved ct n c os) :
    stepAt g i run (.inr (.answer id b replies)) s = pure (.inner .refused, s) := by
  simp only [step_eq, inner_pure (answer_code m _)]; rfl

end Glaze.Game.Argument.Host
