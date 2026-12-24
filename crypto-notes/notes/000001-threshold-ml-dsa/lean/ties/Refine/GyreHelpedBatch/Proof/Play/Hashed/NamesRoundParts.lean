import Refine.GyreHelpedBatch.Proof.Play.Hashed.NamesFrame
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRoundClose
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryWalk
/-! # A round uses each spot once: what the moves give -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {t t' : Trace c} {T T' : Tab c} {B B' : Back c}

open Polynomial hiding X
theorem serves_leaves {Q α σ : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {p : Prog Q R α} {P : α → Prop} {u τ s a s'}
    (l : Leaves P p) (g : Go u τ (serveT h p s) t (a, s') t') : P a := by
  induction p generalizing s t with
  | ret b => obtain ⟨rfl, -⟩ := serves_pure.1 g; exact l
  | draw _ f ih => obtain ⟨v, g⟩ := serves_draw.1 g; exact ih v (l v) g
  | ask x f ih => obtain ⟨v, _, _, -, g⟩ := serves_ask.1 g; exact ih v (l v) g

section Shape
variable {S α : Type} [AddCommGroup S] [Module Fq S] {g : Geometry} (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- An echo that follows a dealing comes before a take. -/
def DealtTakes {κ : ℕ} (K : Plan κ S α) : Prop := ∀ V a b x, K.run V = .deal a b (.echo x) → ∃ y, x = .take y
omit [AddCommGroup S] [Module Fq S] in
theorem DealtTakes.of_few {κ : ℕ} {K : Plan κ S α} {n} (h : Few K 0 n) : DealtTakes K := fun V a b x e => by
  obtain ⟨_, _, f, h1, -⟩ := Few.run h V (fun s => by cases e.symm.trans s)
  rw [e] at f
  have := f.deal; omega
omit [AddCommGroup S] [Module Fq S] in
theorem DealtTakes.step {κ : ℕ} {K : Plan κ S α} (h0 : ∀ a b x, K = .deal a b (.echo x) → ∃ y, x = .take y) (h : ∀ i, DealtTakes (K.after i)) :
    DealtTakes K := fun V a b x e => by
  cases V with
  | nil => exact h0 a b x e
  | cons i V => exact h i V a b x e
theorem dealtTakes_batch (n nC τ τ') (x : Circ g.κ S α) : DealtTakes (batch g pub n nC τ τ' x) := by
  have stop : DealtTakes (.stop : Plan g.κ S α) := .of_few (n := 0) trivial
  have plan (x : Circ g.κ S α) (log) : DealtTakes (x.plan (fun a log => check g pub n τ τ' log (.pass a)) log) := by
    induction x generalizing log with
    | ask v k ih =>
      refine .step nofun fun i => ?_
      cases i <;> simp only [Circ.plan, Plan.after] <;> first | exact stop | (split_ifs; exacts [ih _ _, stop])
    | ret a =>
      show DealtTakes (check g pub n τ τ' log (.pass a))
      simp only [check_to]
      unfold checkTo
      dsimp only
      split_ifs
      · exact stop
      · refine .step (fun _ _ _ e => by cases e; exact ⟨_, rfl⟩) fun i => ?_
        cases i <;> try exact stop
        refine .of_few (n := 1) ⟨le_rfl, fun _ γ => few_folds pub _ _ (fun i F G H => ?_) _ _ _ _ _ _ _⟩
        intro δ ps
        dsimp only
        split_ifs <;> trivial
  unfold batch
  split_ifs
  · exact stop
  · refine .step nofun fun i => ?_
    cases i <;> try exact stop
    refine .step nofun fun i => ?_
    cases i <;> first | exact plan x [] | exact stop
end Shape
attribute [local irreducible] batch DealtTakes in
theorem dealtTakes_skel (c : Scene) (n : ℕ) : DealtTakes (skel c n) := by unfold skel; exact dealtTakes_batch (g := c.g) _ _ _ _ _ _

variable {O : Oracles} {key : Keys c} {n : ℕ} {e : Entry c} {kb : Book c} {b : Bytes}
/-- What a message leaves: the same helper, and before a coin an echo or a list. -/
def RoundHeard (O : Oracles) (e : Entry c) (b : Bytes) : Except (Abort × List (Inp × Bytes)) (Entry c) → Prop
  | .ok e₁ => ∃ y₁, e₁ = { e with y := y₁ } ∧ y₁.rid = e.y.rid ∧ y₁.stage = e.y.stage ∧ ∀ tag f, (skel c e.t).run y₁.view = .coin tag f →
      (∃ x, (skel c e.t).run e.y.view = .echo x ∧ y₁.view = e.y.view ++ [.echoed] ∧ y₁.dg = e.y.dg) ∨
      ∃ v f L, (skel c e.t).run e.y.view = .list v f ∧ readLists c.M v.length b = some L ∧
        y₁.view = e.y.view ++ [.listed (polysOf c.M v.length L)] ∧ y₁.dg = ofFn (O.digest (label "common") [e.y.dg, b])
  | .error _ => True
theorem round_last {W : List (Input c.k)} {m : ℕ} {i tag f} (h : (skel c m).run (W ++ [i]) = .coin tag f) : (∃ ps, i = .listed ps) ∨ i = .echoed := by
  rcases query_shape (query_skel c m) h with ⟨-, U, ps, v⟩ | ⟨-, U, ps, r, _, v, -⟩
  · exact .inl ⟨ps, by simpa using congrArg List.getLast? v⟩
  · exact .inr (by simpa using congrArg List.getLast? v)
theorem round_heard : Leaves (RoundHeard O e b) (Play.hear O key n e kb b) := by
  have sk := (blank_skel (O := O) (key := key) e).symm
  unfold Play.hear
  dsimp only
  split <;> rename_i hn <;> (try rw [hn] at sk)
  · split
    · exact fun _ => ⟨_, rfl, rfl, rfl, fun _ _ h => by rcases round_last h with ⟨_, h⟩ | h <;> cases h⟩
    · trivial
  · split
    · split_ifs
      · exact fun _ _ => ⟨_, rfl, rfl, rfl, fun _ _ h => by rcases round_last h with ⟨_, h⟩ | h <;> cases h⟩
      · trivial
    · trivial
  · split
    · split_ifs
      · exact fun _ => ⟨_, rfl, rfl, rfl, fun _ _ _ => .inl ⟨_, sk, rfl, rfl⟩⟩
      · trivial
    · trivial
  · split
    · exact fun _ => ⟨_, rfl, rfl, rfl, fun _ _ h => by rcases round_last h with ⟨_, h⟩ | h <;> cases h⟩
    · trivial
  · split
    · rename_i ho
      split_ifs
      · trivial
      · exact fun _ => ⟨_, rfl, rfl, rfl, fun _ _ _ => .inr ⟨_, _, _, sk, by simpa using ho, by rw [List.length_map]; rfl, rfl⟩⟩
      · trivial
    · trivial
  · trivial
/-- An echo that an honest helper has not made is refused. -/
theorem once_lack {f : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)} {v tags} {a : Fin c.M} (rd : readDelivery (if f matches .take _ then
      fun i => sentCount (g := c.g) (e.y.counts.getLastD ⟨0, 0⟩) i e.j else 0) b = some (v, tags)) (node : e.blank blank key = .echo f) (ha : a ∉ c.Ch)
    (no : (a, e.rid, e.y.view) ∉ kb.echoes) : Leaves (fun r => ∃ x, r = .error x) (Play.hear O key n e kb b) := by
  have lk := (blank_skel (O := O) (key := key) e).trans (blank_skel (O := blank) (key := key) e).symm
  rw [node] at lk
  obtain ⟨f', hn, e1⟩ := Plan.map_eq_echo lk
  unfold Play.hear
  dsimp only
  rw [hn]
  cases f' <;> cases f <;> simp only [Plan.map, reduceCtorEq] at e1 <;> dsimp only at rd ⊢ <;>
    simp only [Bool.false_eq_true, if_false, if_true] at rd <;> rw [rd] <;> dsimp only <;> rw [if_neg fun h => no (h.2 a ha)] <;> exact ⟨_, rfl⟩
/-- What a helper leaves when it speaks: the MACs that it sends are those of the echo that it logs. -/
def RoundSpoke (key : Keys c) (e : Entry c) : Except Abort (Bytes × Entry c × Bool) → Prop
  | .ok (_, e₃, made) => ∃ y₃ own, e₃ = { e with y := y₃, own := own } ∧ y₃.rid = e.y.rid ∧ y₃.dg = e.y.dg ∧
      (∀ f, e.blank blank key = .echo f → made = true ∧ y₃ = e.y) ∧
      ∀ a b x, e.blank blank key = .deal a b (.echo x) → made = true ∧ y₃.stage = e.y.stage ∧ y₃.view = e.y.view ++ [.dealt]
  | .error _ => (∀ f, e.blank blank key ≠ .echo f) ∧ ∀ a b x, e.blank blank key = .deal a b (.echo x) → 2 ^ 28 < e.y.pairs
theorem round_spoke : Leaves (RoundSpoke key e) (Play.speak O key n e) := by
  have lk := (blank_skel (O := O) (key := key) e).trans (blank_skel (O := blank) (key := key) e).symm
  unfold Play.speak RoundSpoke
  dsimp only
  generalize e.blank O key = K at lk
  generalize e.blank blank key = K' at lk
  cases K <;> cases K' <;> simp only [Plan.map, reduceCtorEq] at lk <;> dsimp only
  · split_ifs with big
    · exact ⟨nofun, fun _ _ _ _ => big⟩
    rename_i x _ _ x'
    replace lk := (Plan.deal.inj lk).2.2
    cases x <;> cases x' <;> simp only [Plan.map, reduceCtorEq] at lk <;> first
      | exact fun _ _ => ⟨_, e.own, rfl, rfl, rfl, nofun, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      | exact fun _ => ⟨_, e.own, rfl, rfl, rfl, nofun, nofun⟩
  all_goals first
    | exact ⟨_, e.own, rfl, rfl, rfl, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | exact ⟨fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
    | exact fun _ => ⟨e.y, e.own, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ h => (by cases h)⟩
    | exact fun _ => ⟨e.y, _, rfl, rfl, rfl, fun _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
theorem cellInp_inj {rid rid'} {x x' : Fin 2 × Fin 3 × Fin c.M × Fin c.M} (h : cellInp rid x = cellInp rid' x') : rid = rid' ∧ x = x' := by
  obtain ⟨a, u, i, j⟩ := x
  obtain ⟨a', u', i', j'⟩ := x'
  simp only [cellInp, Prod.mk.injEq, List.cons.injEq, true_and, and_true, Fin.ext_iff, Fin.val_ofNat] at h ⊢
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨h0, by omega, by omega, Play.le4_inj (helper_lt _) (helper_lt _) h3, Play.le4_inj (helper_lt _) (helper_lt _) h4⟩
/-- Each part of a request grows the model's side. -/
theorem served_grows {α : Type} {w u τ} {p : Steps c α} {a} (S : Solid ω B) (g : Go u τ (serveT (serve ω w) p B) t (a, B') t') :
    Solid ω B' ∧ B.Le B' :=
  serves_keep (fun B₁ _ => Solid ω B₁ ∧ B.Le B₁) (fun x B₁ _ v B₂ _ i g => by
    rcases x with mv | x
    · obtain ⟨l1, l2, -⟩ := back_under g
      obtain ⟨s1, s2⟩ := i.1.back g
      exact ⟨s1, i.2.1.trans l1, i.2.2.1.trans l2, i.2.2.2.trans s2⟩
    · obtain ⟨_, -, e⟩ := go_map.1 g; cases e; exact i) ⟨S, .refl _, .refl _, .refl _⟩ g
end Refine.GyreHelpedBatch.Play.Hashed
