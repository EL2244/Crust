import Seed.Proof.PhaseQuiet
/-! # The simulator's run after it has moved, and the map of the draws -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}
variable {z' : w.Draws} {δ δs : w.Shift} {y : w.Data} {C : Finset F} {j : F} {x : Inbox F w.τ} {m : Member F w.τ}
  {zs : List w.Call}

def dataOf (z : w.Draws) (σ : w.State) (m : Member F w.τ) : w.Data :=
  let t := target z (family σ m 0); let s := m.squares.getD 0; let ω l := t (w.base.digit l)
  ⟨m, σ.exposed, family σ m, t, w.solve s ω (w.base.lin s ω (t, w.tail 0))⟩
/-- The round x of j after the path ys is the first to follow T goes, under the premise on X. -/
structure Goes (z : w.Draws) (ys : List w.Call) (j : F) (x : Inbox F w.τ) (m : Member F w.τ) : Prop where
  secret : (after true z ys).secret = none
  went : m.went
  out : ∃ o, out z (after true z ys) j x = some (m, o)
  small : #(m.out ∪ (after true z ys).exposed) ≤ f
theorem Goes.trigger (h : Goes z ys j x m) : Trigger z ys (.round j x) m :=
  let ⟨o, e⟩ := h.out; ⟨h.secret, h.went, j, x, o, rfl, e⟩
theorem Goes.before (h : Goes z ys j x m) : before z (after false z ys) false j x = move z (after true z ys) m := by
  obtain ⟨o, e⟩ := h.out
  rw [after_none false h.secret, Game.before, e]
  dsimp only
  rw [if_pos ⟨h.went, h.secret⟩, goOn, if_neg (not_lt.2 h.small), if_neg Bool.false_ne_true]
def Moves (z : w.Draws) (xs : List w.Call) : Prop := ∃ v : List w.Call × F × Inbox F w.τ × List w.Call × Member F w.τ,
  xs = v.1 ++ .round v.2.1 v.2.2.1 :: v.2.2.2.1 ∧ Goes z v.2.2.2.1 v.2.1 v.2.2.1 v.2.2.2.2
theorem join_of_not_moves (h : ¬ Moves z xs) : (after false z xs).secret.join = none := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have ih := ih fun ⟨v, e, g⟩ => h ⟨(c :: v.1, v.2), by rw [e]; rfl, g⟩
    rw [after_cons]
    by_cases s : (after false z xs).secret = none
    swap
    · rwa [secret_step false c s]
    rw [after_same ih] at s ⊢
    cases c <;> simp only [step] <;> (try split_ifs) <;> (try (rw [s]; rfl))
    rename_i j x
    rw [secret_record, before]
    split
    · rename_i m o e
      split_ifs with c
      · unfold goOn
        rw [if_pos (not_le.1 fun a => h ⟨([], j, x, xs, m), rfl, s, c.1, ⟨o, e⟩, a⟩)]
        rfl
      · rw [s]; rfl
    · rw [s]; rfl

theorem record_same (j x) : (record z σ j x).shift = σ.shift ∧ (record z σ j x).exposed = σ.exposed ∧
    (record z σ j x).wiped = σ.wiped := by
  unfold record
  split <;> exact ⟨rfl, rfl, rfl⟩
/-- What the simulator's state keeps once it has moved. -/
structure Moved (y : w.Data) (σ : w.State) : Prop where
  keeps : y.Keeps σ.exposed σ.shift
  tails : y.Tails σ.exposed σ.shift
  sub : y.C ⊆ σ.exposed
  small : σ.exposed ⊆ w.base.committee ∧ #σ.exposed ≤ f
  secret : σ.secret = some (some y.t)
theorem Moved.record (h : Moved y σ) (j x) : Moved y (record z σ j x) := by
  obtain ⟨a, b, -⟩ := record_same (z := z) (σ := σ) j x
  exact ⟨by rw [a, b]; exact h.keeps, by rw [a, b]; exact h.tails, b ▸ h.sub, b ▸ h.small,
    (secret_record j x).trans h.secret⟩
theorem Moved.step (hw : w.Ok N B η) (hy : y.Ok) (h : Moved y σ) (c : w.Call) : Moved y (step z σ false c) ∧
    Data.Agree σ.exposed σ.shift (step z σ false c).shift := by
  cases c <;> simp only [Game.step] <;> (try split_ifs) <;> (try exact ⟨⟨h.1, h.2, h.3, h.4, h.5⟩, .refl _ _⟩)
  · rename_i j a b
    have s : insert j σ.exposed ⊆ w.base.committee ∧ #(insert j σ.exposed) ≤ f := ⟨insert_subset b.1 h.small.1,
      (card_insert_le _ _).trans (b.2.trans_le hw.sizes.2.2.2.2.1)⟩
    have := keeps_clean hy (fun e => a (by simp [e])) h.sub s h.keeps h.tails
    exact ⟨⟨this.1, this.2.1, h.sub.trans (subset_insert _ _), s, h.secret⟩, this.2.2⟩
  · rename_i j x
    rw [before_of_ne false (by simp [h.secret])]
    obtain ⟨a, -, -⟩ := record_same (z := z) (σ := σ) j x
    exact ⟨h.record j x, a ▸ .refl _ _⟩
theorem Moved.after (hw : w.Ok N B η) (hy : y.Ok) (h : Moved y (after false z ys)) (zs) :
    Moved y (after false z (zs ++ ys)) ∧
      Data.Agree (after false z ys).exposed (after false z ys).shift (after false z (zs ++ ys)).shift := by
  induction zs with
  | nil => exact ⟨h, .refl _ _⟩
  | cons c zs ih => exact ⟨(ih.1.step hw hy c).1, ih.2.trans (ih.1.step hw hy c).2
      (le_after false (List.suffix_append _ _)).exposed⟩

theorem data_ok (hw : w.Ok N B η) (hi : Inv z σ) (hs : Settled z σ m) : (dataOf z σ m).Ok := by
  refine ⟨hs.through.1, hw.sizes.2.2.2.1, hw.layout _ (hs.many.trans_le (card_le_card sdiff_subset)), fun s v hv => ?_,
    hw.solve _ (target z (family σ m 0), w.tail 0), hw.cover _ _, hw.tail, hi.exposed.1,
    hi.exposed.2.2.trans hw.sizes.2.2.2.2.1⟩
  simp only [dataOf, target, if_pos (show ∃ s, w.base.square s = some v from ⟨s, hv⟩)]
  split_ifs <;> ring
theorem move_shift : (move z σ m).shift = (dataOf z σ m).first := rfl
theorem moved_move (hw : w.Ok N B η) (hi : Inv z σ) (hs : Settled z σ m) : Moved (dataOf z σ m) (move z σ m) :=
  have k := Data.keeps_first (data_ok hw hi hs)
  ⟨k.1, k.2, Subset.rfl, (data_ok hw hi hs).small, rfl⟩
theorem fixed_of (hw : w.Ok N B η) (hi : Inv z σ) (hs : Settled z σ m) (h : Moved (dataOf z σ m) σ') :
    Fixed z σ (dataOf z σ m) ((dataOf z σ m).finish σ'.exposed σ'.shift) := by
  obtain ⟨k, -, k1, k2⟩ := Data.keeps_finish (data_ok hw hi hs) h.sub h.small h.keeps h.tails
  have many := hs.many.trans_le (card_le_card sdiff_subset)
  have km := k.m
  refine ⟨hi, hs, rfl, rfl, data_ok hw hi hs, k, ⟨k.deg, fun i => k.const i (mem_univ _), fun i => ?_,
    fun j hj => ?_, fun κ i hi => ?_, km ▸ zero_not_act hw (nameOf w.plan m), fun i j hz hk => ?_⟩, k1, k2⟩ <;> rw [km] at *
  · by_cases a : i ∈ active w.plan m \ σ.exposed
    · exact .inr (hs.dealers i a)
    · exact .inl fun κ => k.off κ i a
  · obtain ⟨e, r, -⟩ := hs.quorum.said hw hi
    obtain ⟨ek, a, -⟩ := r.1.2.2.2 j hj
    exact Option.isSome_iff_exists.2 ⟨ek, a⟩
  · have := hw.streamed (active w.plan m) (degree w.τ κ) i hi (by
      refine lt_of_le_of_lt ?_ many
      cases κ
      · exact Nat.le_mul_of_pos_left f two_pos
      · exact le_rfl)
    exact ⟨this.1.trans (erase_subset _ _), this.2⟩
  · have hi' : i ∈ active w.plan m \ σ.exposed := by
      by_contra a; exact hz fun κ => congrFun (k.off κ i a) j
    obtain ⟨o1, o2⟩ := hs.holders i hi'
    have hv : ((σ.mem i).values).isSome := by rw [o1]; rfl
    have e : runOf w.plan (σ.mem i) = runOf w.plan m := congrArg Prod.fst o2
    have e' : nameOf w.plan (σ.mem i) = nameOf w.plan m := congrArg Prod.fst e
    have hl := (hi.good i).logged ((hi.good i).spread hv).2 (by have := ((hi.good i).spread hv).1; omega) (by
      by_contra c
      have : (σ.mem i).last = some .reveal := by
        unfold Member.rank at c
        rcases hl : (σ.mem i).last with _ | s
        · simp [hl] at c
        · cases s <;> first | rfl | simp [hl, Step.rank] at c
      cases (quorum_one hw hi hs.quorum ((hi.good i).revealed this) (congrArg Prod.fst e'.symm)).2)
    rw [e, e'] at hl
    exact (hi.opens i _ _ hl j hk).resolve_right fun b => hz fun κ => k.van κ i j b.1

/-- The draws with the shift taken in, and with the old values kept in the places of the fresh ones. -/
def bake (z : w.Draws) (δ : w.Shift) (a : V → F) : w.Draws where
  values := (tables z δ).values
  blind := (tables z δ).blind
  stream := (tables z δ).stream
  weigh := z.weigh
  flip := z.flip
  fresh v := if ∃ s, w.base.square s = some v then z.fresh v else a v
theorem raw_bake (a) : raw (bake z δ a) = tables z δ := rfl
theorem bake_inj {z₁ z₂ : w.Draws} {δ₁ δ₂ : w.Shift} {a₁ a₂} (h : bake z₁ δ₁ a₁ = bake z₂ δ₂ a₂)
    (h1 : runOf w.plan δ₁.m = runOf w.plan δ₂.m) (h2 : δ₁.m.held = δ₂.m.held) (h3 : δ₁.poly = δ₂.poly)
    (h5 : ∀ v, (¬ ∃ s, w.base.square s = some v) → z₁.fresh v = z₂.fresh v) : z₁ = z₂ := by
  have hw : z₁.weigh = z₂.weigh := (congrArg Draws.weigh h :)
  have e1 := congrArg Draws.values h
  have e2 := congrArg Draws.blind h
  have e3 := congrArg Draws.stream h
  have e5 := congrArg Draws.fresh h
  simp only [bake, tables, h1, h2, h3, hw, active_eq h1] at e1 e2 e3 e5
  have : z₁.flip = z₂.flip := (congrArg Draws.flip h :)
  cases z₁
  cases z₂
  simp only [Draws.mk.injEq] at *
  refine ⟨?_, ?_, ?_, hw, this, funext fun v => ?_⟩
  · funext r i s; exact add_right_cancel (congrFun (congrFun (congrFun e1 r) i) s)
  · funext r i s; exact sub_left_injective (congrFun (congrFun (congrFun e2 r) i) s)
  · funext r κ i j c; exact add_right_cancel (congrFun (congrFun (congrFun (congrFun (congrFun e3 r) κ) i) j) c)
  · by_cases a : ∃ s, w.base.square s = some v
    · simpa only [if_pos a] using congrFun e5 v
    · exact h5 v a

/-- Two runs of the simulator that have moved alike stay alike. p says that the polynomials agree too. -/
structure Alike (p : Prop) (σ σ' : w.State) : Prop where
  exposed : σ.exposed = σ'.exposed
  wiped : σ.wiped = σ'.wiped
  poly : p → σ.shift.poly = σ'.shift.poly ∧ σ.shift.own = σ'.shift.own
  rest : σ.shift.tail = σ'.shift.tail ∧ σ.shift.moved = σ'.shift.moved ∧ σ.shift.digits = σ'.shift.digits
  act : active w.plan σ.shift.m = active w.plan σ'.shift.m ∧ σ.shift.m.squares = σ'.shift.m.squares
  set : σ.secret ≠ none ∧ σ'.secret ≠ none
theorem Alike.step {p} (h : Alike p σ σ') (c : w.Call) : Alike p (step z σ false c) (step z' σ' false c) := by
  have s := And.intro (secret_step (z := z) false c h.set.1 ▸ h.set.1) (secret_step (z := z') false c h.set.2 ▸ h.set.2)
  cases c
  case corrupt j =>
    simp only [Game.step, h.exposed, h.wiped] at s ⊢
    split_ifs
    · exact ⟨rfl, rfl, h.3, h.4, h.5, h.6⟩
    · unfold clean
      rw [← h.rest.1]
      cases e : σ.shift.tail with
      | none => exact ⟨rfl, rfl, h.3, h.4, h.5, h.6⟩
      | some T =>
        refine ⟨rfl, rfl, fun a => ⟨?_, (h.poly a).2⟩, ⟨?_, ?_, h.rest.2.2⟩, h.5, h.6⟩ <;>
          simp only [push, h.exposed, h.act.1, h.act.2, h.rest.2.1, h.rest.2.2]
        simp only [(h.poly a).1, (h.poly a).2]
    · exact h
  case erase j => exact ⟨h.1, congrArg (insert j) h.2, h.3, h.4, h.5, h.6⟩
  case round j x =>
    simp only [Game.step, before_of_ne false h.set.1, before_of_ne false h.set.2] at s ⊢
    obtain ⟨a, b, c⟩ := record_same (z := z) (σ := σ) j x
    obtain ⟨a', b', c'⟩ := record_same (z := z') (σ := σ') j x
    exact ⟨by rw [b, b', h.1], by rw [c, c', h.2], by rw [a, a']; exact h.3, by rw [a, a']; exact h.4,
      by rw [a, a']; exact h.5, s⟩
  case fix t =>
    simp only [Game.step]
    split_ifs <;> exact ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩
  all_goals exact h
end Seed.Phase.Game
