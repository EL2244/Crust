import Rep3.Protocol.PrivacyMasks
/-! With the inputs and coins fixed, the change of variables is injective. -/
namespace Faest.Rep3.Three.Priv
open Paths

structure Pair (F G : Full) (C : Choice) (P : Program) (B : Nat) : Prop extends Twin F G where
  f : F.Good C P B
  g : G.Good C P B
  input : G.input = F.input
  coins : ∀ r j, F.op r = .random (.coin j) .F2 → hid G r = hid F r

/-- The two runs have the same hidden shares of `w`. -/
def Ok (F G : Full) (w : Wire) : Prop :=
  ∀ r, (G.left r).own.state.val w = (F.left r).own.state.val w ∧ (G.right r).nxt.state.val w = (F.right r).nxt.state.val w

theorem xor_inj {x a b : Bits} (e : x ⊻ a = x ⊻ b) (ha : x.length = a.length) (hb : x.length = b.length) : a = b := by
  rw [← xor_cancel_left ha, e, xor_cancel_left hb]

theorem masks_eq {F G : Full} {p : Product} (h : p.masked = true → Ok F G (.mask p.name)) (r) :
    (G.left r).own.mask p = (F.left r).own.mask p ∧ (G.right r).nxt.mask p = (F.right r).nxt.mask p :=
  ⟨ite_congr rfl (fun m => (h m r).1) fun _ => rfl, ite_congr rfl (fun m => (h m r).2) fun _ => rfl⟩

namespace Pair
variable {F G : Full} {C : Choice} {P : Program} {B r : Nat} (h : Pair F G C P B)
include h

theorem lengths {op} (e : F.op r = op) : (hid G r).length = op.need (F.c + 2) .main ∧ (hid F r).length = op.need (F.c + 2) .main :=
  ⟨by rw [hid, h.g.blocks, h.op, h.c, e], by rw [hid, h.f.blocks, e]⟩

theorem atInput {z} (e : F.op r = .input z) : (G.left r).toPrev (F.op r) = (F.left r).toPrev (F.op r) ∧ hid G r = hid F r := by
  have s := h.same r
  have il : (G.left r).input = (F.left r).input := show G.input (G.c + 2) = F.input (F.c + 2) by rw [h.input, h.c]
  have ir : (G.right r).input = (F.right r).input := show G.input (G.c + 1) = F.input (F.c + 1) by rw [h.input, h.c]
  have k := h.right' e trivial
  have j : (F.right r).own.j = F.c + 1 := rfl
  simp only [Me.toPrev, Me.i, s.x₁, ir, drawnR] at k
  refine ⟨by simp only [e, Me.toPrev, Me.i, s.l.j, il, s.x₀], xor_inj k ?_ ?_⟩ <;> simp [h.lengths e, Op.need, j]

theorem ok_of {w} (random : ∀ r A, F.op r = .random w A → hid G r = hid F r)
    (layer : ∀ r ps sh, F.op r = .layer ps sh → ∀ p ∈ ps, w = .result p.name →
      unpack ps ((G.left r).toPrev (.layer ps sh)) p.name = unpack ps ((F.left r).toPrev (.layer ps sh)) p.name ∧
      (p.masked = true → Ok F G (.mask p.name))) : Ok F G w := by
  intro r
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [left_own, left_own, right_nxt, right_nxt, h.op]
    simp only [Full.hand]
    exact ⟨val_update (h.same r).l.j ih.1 (fun _ => h.atInput) (random r) fun ps sh e p hp k =>
        ⟨by rw [e]; exact (layer r ps sh e p hp k).1, (masks_eq (layer r ps sh e p hp k).2 r).1⟩,
      val_update (h.same r).r.j ih.2 (fun _ => h.atInput) (random r) fun ps sh e p hp k =>
        ⟨by rw [e]; exact (layer r ps sh e p hp k).1, (masks_eq (layer r ps sh e p hp k).2 r).2⟩⟩

/-- A product whose operands have the same hidden shares has the same pad, the same mask and the same message from `L`. -/
theorem product {ps sh p} (e : F.op r = .layer ps sh) (hp : p ∈ ps) (u : ∀ w, p.Uses w → Ok F G w) :
    unpack ps (hid G r) p.name = unpack ps (hid F r) p.name ∧
    (p.masked = true → ∀ s A, F.op s = .random (.mask p.name) A → hid G s = hid F s) ∧
    unpack ps ((G.left r).toPrev (.layer ps sh)) p.name = unpack ps ((F.left r).toPrev (.layer ps sh)) p.name := by
  have s := h.same r
  have nd := h.f.shape.layerNames e
  have e' := (h.op r).trans e
  obtain ⟨_, av⟩ := available h.f.wellFormed (layer_mem h.f e hp)
  have k (l) (hl : l ∈ p.operands) : (G.left r).own.get l = (F.left r).own.get l ∧ (G.right r).nxt.get l = (F.right r).nxt.get l :=
    ⟨s.l.get (uses_congr (av l hl) s.l.pub fun w x => (u w ⟨l, hl, x⟩ r).1),
     s.r.get (uses_congr (av l hl) s.r.pub fun w x => (u w ⟨l, hl, x⟩ r).2)⟩
  have kx := k p.x (by simp [Product.operands])
  have ky := k p.y (by simp [Product.operands])
  have ka := k p.a (by simp [Product.operands])
  have pad : unpack ps (hid G r) p.name = unpack ps (hid F r) p.name := by
    have := congrArg (unpack ps · p.name) (h.right' e trivial)
    simp only [unpack_toPrev (e' ▸ h.g.rightSized r) nd hp, unpack_toPrev (e ▸ h.f.rightSized r) nd hp, Me.operand, Hand.operand,
      kx, ky, s.x₁, drawnR] at this
    exact cancel_left this
  have lg := unpack_toPrev (e' ▸ h.g.leftSized r) nd hp
  have lf := unpack_toPrev (e ▸ h.f.leftSized r) nd hp
  simp only [Me.operand, Hand.operand, kx, ky, ka, s.x₀, drawnL, pad, Hand.mask] at lg lf
  refine ⟨pad, fun m t A et => ?_, ?_⟩
  · obtain ⟨t', l, et'⟩ := mask_drawn h.f e hp m
    cases mask_unique h.f et et'
    have := h.left r ps sh e p hp m
    rw [lg, lf] at this
    have := cancel_left (cancel_right (cancel_right this))
    rw [ite_eq_left m, ite_eq_left m, mask_val h.f et' l, mask_val h.g ((h.op t).trans et') l, Subfield.proj_decode, Subfield.proj_decode] at this
    exact p.field.decode_inj (h.lengths et').1 (h.lengths et').2 this
  · by_cases m : p.masked = true
    · exact h.left r ps sh e p hp m
    · rw [lg, lf, ite_eq_right m, ite_eq_right m]

theorem coin {j A} (e : F.op r = .random (.coin j) A) : hid G r = hid F r := by
  rcases random_kind h.f e with ⟨_, _, rfl⟩ | ⟨_, ⟨⟩⟩
  exact h.coins r j e

theorem spare {n A} (no : ¬ Publishes (products (follow C.listing F.out.1)) n) (e : F.op r = .random (.mask n) A) : hid G r = hid F r :=
  h.unused r n A e fun _ ⟨p, hp, k⟩ => by
    obtain ⟨ps, sh, e, hp⟩ := of_productsOf hp
    exact no ⟨p, layer_mem h.f e hp, k⟩

theorem ok_mask {n} (k : ∀ r A, F.op r = .random (.mask n) A → hid G r = hid F r) : Ok F G (.mask n) :=
  h.ok_of k fun _ _ _ _ _ _ e => by cases e

theorem operands : ∀ p ∈ products (follow C.listing F.out.1), ∀ w, p.Uses w → Ok F G w := by
  refine mask_induction h.f.wellFormed _ (fun i j => h.ok_of (fun r A e => ?_) fun _ _ _ _ _ _ e => by cases e)
    (fun j => h.ok_of (fun _ _ => h.coin) fun _ _ _ _ _ _ e => by cases e) (fun n no => h.ok_mask fun _ _ => h.spare no) fun p hp u => ?_
  · simpa using random_kind h.f e
  obtain ⟨r, ps, sh, e, m⟩ := layer_of h.f hp
  have k (x : p.masked = true) := h.ok_mask ((h.product e m u).2.1 x)
  refine ⟨h.ok_of (fun r A e => by simpa using random_kind h.f e) fun r ps sh e q hq en => ?_, k⟩
  cases eq_of_name h.f.wellFormed.names hp (layer_mem h.f e hq) (Wire.result.inj en)
  exact ⟨(h.product e hq u).2.2, k⟩

theorem atRandom {w A} (e : F.op r = .random w A) : hid G r = hid F r := by
  rcases random_kind h.f e with ⟨j, rfl, -⟩ | ⟨n, rfl⟩
  · exact h.coin e
  refine Classical.byCases (fun ⟨p, hp, en, m⟩ => ?_) (h.spare · e)
  obtain ⟨s, ps, sh, es, k⟩ := layer_of h.f hp
  exact (h.product es k (h.operands p hp)).2.1 m r A (en ▸ e)

theorem gets (r) : (G.left r).own.get = (F.left r).own.get ∧ (G.right r).nxt.get = (F.right r).nxt.get := by
  have ok (w) : Ok F G w := h.ok_of (fun _ _ => h.atRandom) fun r ps sh e p hp _ =>
    ⟨(h.product e hp (h.operands p (layer_mem h.f e hp))).2.2, fun _ => h.ok_mask fun _ _ => h.atRandom⟩
  have ext {s t : State} (p : s.pub = t.pub) (v : ∀ w, s.val w = t.val w) : s = t := by
    cases s; cases t; rw [State.mk.injEq]; exact ⟨funext v, p⟩
  have s := h.same r
  exact ⟨funext fun l => s.l.get (congrArg l (ext s.l.pub (ok · r |>.1))), funext fun l => s.r.get (congrArg l (ext s.r.pub (ok · r |>.2)))⟩

theorem cells (r t) : (G.left r).own.memory (.x t) = (F.left r).own.memory (.x t) ∧
    (G.left r).own.memory (.y t) = (F.left r).own.memory (.y t) := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih => rw [left_own, left_own, h.op]; cases F.op r <;> simp only [Full.hand, Hand.update, ih, h.gets r, and_self]

theorem atParts (hc : CheckStep) {p} (e : F.op r = .parts p) : hid G r = hid F r := by
  obtain ⟨ev, ⟨ps, v⟩, mf⟩ := after_parts h.f e
  obtain ⟨-, -, mg⟩ := after_parts h.g ((h.op r).trans e)
  refine element_ext ((h.lengths e).1.trans (h.lengths e).2.symm) fun l hl => ?_
  have hl : l < 2 * p.length := by simp only [h.lengths e, Op.need] at hl; omega
  have k := h.parts _ p ev l hl
  rw [← mf, ← mg]
  generalize r + 3 = t at k
  unfold shown at k
  rw [h.tosses] at k
  by_cases st : p.stops (F.tosses t 0) = true
  · rwa [ite_eq_left st, ite_eq_left st] at k
  obtain ⟨f, o, ef⟩ := (hc p ps v).hides (F.tosses t) l hl
  rw [ite_eq_right st, ite_eq_right st, ef] at k
  simp only [Option.elim_some, o.2 _ _ (h.cells t)] at k
  refine cancel_mul ?_ (cancel_right k)
  split
  · exact v.scale _ l (by simpa using st) ‹_›
  · decide

theorem atReshare {p k} (e : F.op r = .reshare p k) (m : (G.right r).nxt.memory = (F.right r).nxt.memory) : hid G r = hid F r := by
  have x := h.right' e trivial
  have z := (h.f.rightSized r).own .main
  simp only [Me.toPrev, Me.shares, (h.same r).x₁, m, drawnR] at x
  refine xor_inj x ?_ ?_ <;> simp [h.lengths e, z, e, Op.need]

theorem memory (hc : CheckStep) (r) : (G.left r).own.memory = (F.left r).own.memory ∧ (G.right r).nxt.memory = (F.right r).nxt.memory := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [left_own, left_own, right_nxt, right_nxt, h.op]
    cases e : F.op r with
    | parts p => simp only [Full.hand, Hand.update, ih, drawnL, drawnR, h.atParts hc e, and_self]
    | reshare p k =>
      have : (G.left r).toPrev (.reshare p k) = (F.left r).toPrev (.reshare p k) := by
        simp only [Me.toPrev, Me.shares, (h.same r).x₀, (h.same r).l.tosses, ih, drawnL, h.atReshare e ih.2]
      simp only [Full.hand, Hand.update, ih, this, and_self]
    | _ => simp only [Full.hand, Hand.update, ih, h.gets r, and_self]

theorem recover (hc : CheckStep) (r) : hid G r = hid F r := by
  cases e : F.op r with
  | input => exact (h.atInput e).2
  | random => exact h.atRandom e
  | layer ps sh =>
    exact unpack_ext (h.f.shape.layerNames e) (h.lengths e).1 (h.lengths e).2 fun p hp =>
      (h.product e hp (h.operands p (layer_mem h.f e hp))).1
  | toss p k => exact h.toss r p k e
  | reshare => exact h.atReshare e (h.memory hc r).2
  | parts => exact h.atParts hc e
  | _ => exact (List.eq_nil_of_length_eq_zero (h.lengths e).1).trans (List.eq_nil_of_length_eq_zero (h.lengths e).2).symm

end Pair
end Faest.Rep3.Three.Priv
