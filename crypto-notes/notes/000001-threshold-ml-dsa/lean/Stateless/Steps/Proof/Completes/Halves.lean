import Stateless.Steps.Proof.Completes.Run
/-! # What an honest party holds

A party that has drawn the streams of the rounds so far, and taken the messages of the rounds before, forms the halves, shares
and tables of the honest session. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B32 B64)

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- The party in place `y` holds the views and streams of the rounds below `n`. -/
structure Drawn (y : Place) (n : ℕ) (z : Run P Unit) : Prop where
  views : ∀ m < n, z.views m = w.V m
  stA : y ≠ 2 → ∀ m, m < n ∨ w.s.C.E + 1 < m → z.stA m = w.a m
  stB : y ≠ 1 → ∀ m, m < n ∨ w.s.C.E + 1 < m → z.stB m = w.b m

/-- The evaluator in place `y` has given `n` replies. -/
structure Holds (y : Place) (n : ℕ) (z : Run P Unit) : Prop where
  got : y = 2 → z.got = w.gotTo (n - 1)
  mine : z.mine = w.upTo y n
  theirs : z.theirs = w.upTo (across y) (n - 1)
  checks : w.s.C.E + 3 ≤ n → z.pairD = (if y = 1 then w.p₁ 0 else w.p₂ 0) ∧ z.pairO = w.p₂ (across y) ∧
    z.hashD = w.ro (.used (w.cn 0)) ∧ z.hashO = w.ro (.verdict (w.VP (across y)) (w.cn (across y))) ∧ z.macD = w.mac y ∧
    z.tags = fun i => w.tagsFor y (Fin.ofNat 64 (w.s.list.idxOf i))
  memo : w.s.C.E + 4 ≤ n → z.memo = some ()

/-- The halves of an evaluator. -/
def halfOf (y : Place) (z : Run P Unit) : Fin 64 → Fin 1536 → List Bit :=
  if y = 1 then z.half₁ w.h w.A w.s w.l else z.half₂ w.h w.A w.s w.l
/-- The shares that an evaluator forms in round `n`. -/
def sharesOf (y : Place) (n : ℕ) (z : Run P Unit) : Planes := fun k i j => if w.s.Uses k i ∧ w.s.C.opensIn n j then
  (w.s.C.opens[(j : ℕ)]?).elim 0 (w.s.C.share (if y = 1 then 1 else 0) (w.halfOf y z k i) (w.r k i) ((z.mine + z.theirs).at k i))
  else 0

variable {w} {y : Place} {n : ℕ} {z : Run P Unit} {k : Fin 64} {i : Fin 1536}

theorem Drawn.half₁_near (hd : w.Drawn y (n + 1) z) (hy : y ≠ 2) (k : Fin 64) (i : Fin 1536) :
    ∀ x, w.s.C.round x ≤ n → (z.half₁ w.h w.A w.s w.l k i).getD x 0 = (w.h₁ k i).getD x 0 :=
  w.s.order.first_congr _ fun m hm => by rw [hd.stA hy m (.inl (by omega))]

theorem Drawn.dealt₂_near (hd : w.Drawn 0 (n + 1) z) (k : Fin 64) (i : Fin 1536) :
    ∀ x, w.s.C.round x ≤ n → (z.dealt₂ w.h w.A w.s w.l k i).getD x 0 = (w.h₂ k i).getD x 0 :=
  w.s.order.dealt_congr _ (hd.half₁_near (by decide) k i) fun m hm => by rw [hd.stB (by decide) m (.inl (by omega))]

theorem Drawn.half₁_eq (hd : w.Drawn y n z) (hn : w.s.C.E + 2 ≤ n) (hy : y ≠ 2) : z.half₁ w.h w.A w.s w.l = w.h₁ := by
  have : z.stA = w.a := funext fun m => hd.stA hy m (by omega)
  funext k i
  rw [Run.half₁, this]; rfl

theorem Drawn.dealt₂_eq (hd : w.Drawn 0 n z) (hn : w.s.C.E + 2 ≤ n) : z.dealt₂ w.h w.A w.s w.l = w.h₂ := by
  have : z.stB = w.b := funext fun m => hd.stB (by decide) m (by omega)
  funext k i
  rw [Run.dealt₂, this, hd.half₁_eq hn (by decide)]; rfl

/-- From round `E + 1` on, an evaluator holds its halves of the session. -/
theorem Drawn.halfOf_eq (hd : w.Drawn y n z) (hn : w.s.C.E + 2 ≤ n) (hy : y ≠ 0) {m : ℕ} (hm : w.s.C.E + 1 ≤ m)
    (hg : y = 2 → z.got = w.gotTo m) (hu : w.s.Uses k i) : w.halfOf y z k i = w.half y k i := by
  obtain rfl | rfl := evaluator_cases hy
  · exact congrFun₂ (hd.half₁_eq hn (by decide)) k i
  · have : z.stB = w.b := funext fun m => hd.stB (by decide) m (by omega)
    show z.half₂ w.h w.A w.s w.l k i = w.h₂ k i
    rw [Run.half₂, this, hg rfl]
    refine w.s.order.second_eq_dealt _ _ fun m' x hx => gotTo_at hu ?_ hx
    obtain ⟨_, _, _, e⟩ := Circuit.dealtIn_iff.1 hx
    have := (w.s.order.deal e).1
    omega

/-- In round `n` an evaluator forms its shares of the session. -/
theorem Drawn.sharesOf_eq (hd : w.Drawn y (n + 1) z) (hy : y ≠ 0) (hg : y = 2 → z.got = w.gotTo n)
    (hm : z.mine = w.upTo y n) (ht : z.theirs = w.upTo (across y) n) : w.sharesOf y n z = w.shares y n := by
  funext k i j
  simp only [sharesOf, shares]
  split_ifs with h
  all_goals try rfl
  all_goals
    obtain ⟨o, e, hr⟩ := Circuit.opensIn_iff.1 h.2
    obtain ⟨h1, -, h3, h4, -⟩ := w.s.order.opens e
    rw [e, Option.elim_some, Option.elim_some, sh, hm, ht]
  · rename_i h'
    subst h'
    exact Circuit.share_congr (Circuit.before_congr fun j' o' e' hr' => seen_at h.1 hy e' (by omega) (by omega))
      (fun t ht => hd.half₁_near (by decide) k i _ (by have := h3 t ht; omega))
      (hd.half₁_near (by decide) k i _ (by rw [Circuit.round_of h4, hr]))
  · rename_i h'
    obtain rfl : y = 2 := (evaluator_cases hy).resolve_left h'
    have near : ∀ x, w.s.C.round x ≤ n - 1 → (z.half₂ w.h w.A w.s w.l k i).getD x 0 = (w.h₂ k i).getD x 0 :=
      w.s.order.second_eq _ (fun m hm => by rw [hd.stB (by decide) m (.inl (by omega))]) fun m hm x hx => by
        rw [hg rfl]; exact gotTo_at h.1 (by omega) hx
    have mask : (z.half₂ w.h w.A w.s w.l k i).getD o.mask 0 = (w.h₂ k i).getD o.mask 0 := by
      rw [Run.half₂, h₂, w.s.order.second _ _ _ h4, w.s.order.dealt _ _ _ h4]
      dsimp only; rw [hd.stB (by decide) _ (.inl (by omega))]
    exact Circuit.share_congr (Circuit.before_congr fun j' o' e' hr' => seen_at h.1 hy e' (by omega) (by omega))
      (fun t ht => near _ (by have := h3 t ht; omega)) mask

theorem T₁_eq {rel : Fin 64 → Fin 1536 → List Bit} (hy : y ≠ 0) (h : ∀ k i, w.s.Uses k i → rel k i = w.half y k i) :
    (tables w.s fun k i => w.s.C.openerRel₁ (rel k i)) = w.T₁ y :=
  w.valid.tables_congr fun k i hu => by rw [if_neg hy, h k i hu]

theorem T₂_eq {x : Place} (hx : x ≠ 0) (hy : y ≠ 0) {m m' : ℕ} (hm : w.s.C.E + 1 ≤ m) (hm' : w.s.C.E + 1 ≤ m') :
    (tables w.s fun k i => w.s.C.openerRel₂ (if x = 1 then 1 else 0) (w.r k i) ((w.upTo y m + w.upTo (across y) m').at k i)
      ((w.upTo x (w.s.C.E + 2)).at k i)) = w.T₂ x :=
  w.valid.tables_congr fun k i hu => by
    rw [if_neg hx]
    exact openerRel₂_congr w.s.order _ _ _ fun j o e hr => seen_at hu hy e (by omega) (by omega)

theorem tops_eq {rel : Fin 64 → Fin 1536 → List Bit} (h : ∀ k i, w.s.Uses k i → rel k i = w.half y k i) :
    topsOf w.s rel = w.tops y := by
  funext k i t
  simp only [tops, topsOf]
  split_ifs with h'
  · rw [h k i h'.1]
  · rfl

/-! ## Who sends in each reply -/

theorem due_low (hn : n ≤ w.s.C.E) (x y : Place) : w.s.Due n x y ↔ (x = 0 ∧ y = 2) ∨ (1 ≤ n ∧ x ≠ 0 ∧ y = across x) := by
  simp only [Sess.Due, if_pos hn]
  by_cases h : 1 ≤ n <;> simp only [h] <;> revert x y <;> decide
theorem due_one (x y : Place) : w.s.Due (w.s.C.E + 1) x y ↔ x ≠ y := by simp [Sess.Due]
theorem due_two (x y : Place) : w.s.Due (w.s.C.E + 2) x y ↔ x ≠ y ∧ y ≠ 0 := by simp [Sess.Due]
theorem due_three (x y : Place) : w.s.Due (w.s.C.E + 3) x y ↔ x ≠ 0 ∧ y = across x := by
  simp only [Sess.Due, show ¬ w.s.C.E + 3 ≤ w.s.C.E by omega, Nat.add_left_cancel_iff, if_false, if_true, Nat.reduceEqDiff]
  revert x y; decide
end Scene
end Stateless.Steps.Honest
