import SeedEngine.Proof.Game.Errors
/-! On a view with true replies from all parties the tested wires are zero. -/
noncomputable section
namespace SeedEngine.Proof.Honest
open Common Finset Function Classical Setting Game Game.Errors
variable {G : Setting} [G.Chosen] {X : G.Profile} {N : G.Matching} {P : G.Program} {W : G.World} {x : G.H → G.Priv} {u : G.Seen} {j : G.H}

/-- The lists of all parties in the link stand, and all other replies of link and check are true. -/
def Outer (P : G.Program) (W : G.World) (x : G.H → G.Priv) (u : G.Seen) : Prop :=
  ∀ y, (∀ p, y ≠ .prog p) → P.when y ≠ 0 → P.reply u y = actual P W x u (coinsOf P u y) y

theorem outer_numN (h : Outer P W x u) {k : G.Sums} (hd : j ∈ P.dealing k.1) :
    numN P W u j k = number (G.modulus k.1).weight ((G.modulus k.1).preimage (Program.nu j k none W)) := by
  unfold numN
  congr 1
  funext i
  have := h (.nbit j k i) (fun _ e => by cases e) (by simp [Program.when, hd])
  refine decide_up ?_
  simp only [Program.leafBit]
  rw [this]
  exact bit_unmask _ _

theorem outer_numK (h : Outer P W x u) {k : G.Sums} (hd : j ∈ P.dealing k.1) :
    numK P W u j k = P.quotient j W u k % 2 ^ (G.modulus k.1).kbits := by
  unfold numK number
  rw [← sum_testBit]
  refine sum_congr rfl fun i _ => ?_
  have := h (.kbit j k i) (fun _ e => by cases e) (by simp [Program.when, hd])
  refine congrArg (fun b : Bool => 2 ^ i.val * b.toNat) (decide_up ?_)
  simp only [Program.leafBit]
  rw [this]
  exact bit_unmask _ _

theorem outer_eps (ok : G.Ok) (hP : P.Shape X) (hW : P.Values W.toHand) (h : Outer P W x u) (hd : j ∈ P.dealers) :
    eps P W u j = 0 := by
  funext k
  by_cases hu : P.under j k.1
  swap
  · exact if_neg hu
  have hk := Program.mem_dealing.2 ⟨hd, hu⟩
  have hn : P.reply u (.note j k) = (P.total j W u k : G.Res k.1) - Program.nu j k none W :=
    h (.note j k) (fun _ e => by cases e) (by simp [Program.when, hk])
  have ht := total_eq (u := u) hP (spread_self hW) (Set.mem_univ j) hd k
  obtain ⟨h1, h2⟩ := honest_quotient (ok.sizes k.1) (ht ▸ total_le hP hd k W.toHand) (Program.nu j k none W)
  unfold eps
  rw [if_pos hu, outer_numN h hk, outer_numK h hk, hn, ← ht,
    Nat.mod_eq_of_lt (show P.quotient j W u k < 2 ^ (G.modulus k.1).kbits from h1)]
  exact h2

theorem outer_parts (hP : P.Shape X) (hW : P.Values W.toHand) (h : Outer P W x u) (hd : j ∈ P.dealers) {i : ℕ}
    (hi : i < parts (P.layers j)) :
    P.partWire j none W u i = (P.stage j none W u i).partAt (P.order j) (P.leaves j none W u) (P.layers j) := by
  have hi' : i < parts G.deep := hi.trans_le (LinkTree.parts_mono (hP.dealers j hd).2.2.1)
  have := h (.part j ⟨i, hi'⟩) (fun _ e => by cases e) (by simp [Program.when, hd, hi])
  unfold Program.partWire Program.stage
  rw [dif_pos hi', this, TreeAt.part_after]
  simp only [actual, Program.owner, Program.listed, coinsOf]
  rw [Errors.leaves_inside hP (spread_self hW) (Set.mem_univ j) hd, add_sub_cancel]
  rfl

theorem outer_rows (ok : G.Ok) (hP : P.Shape X) (hW : P.Values W.toHand) (h : Outer P W x u) (j : G.H) (c : G.Rg) :
    (∀ i, (P.row c none W u (.layer j i)).value = 0) ∧ (P.row c none W u (.leaves j)).value = 0 := by
  by_cases hd : j ∉ P.dealers ∨ c ≠ .two
  · exact link_rows_empty hd
  · rw [not_or, not_not, not_not] at hd
    obtain ⟨hd, rfl⟩ := hd
    have := ok.char
    refine (accepts_iff ok hP hd).1 (TreeAt.accepts_of_honest ?_ fun i hi => outer_parts hP hW h hd hi)
    refine ((leaves_iff ok hP hW hd).2 ?_).symm
    simp [outer_eps ok hP hW h hd]

/-- The place is an input, or kept or open. -/
def Plain (P : G.Program) (p : G.Place) : Prop := (∃ j a, P.role p = .input j a) ∨ P.Checked p

theorem actual_plain {p : G.Place} (hp : Plain P p) (z : ℕ → G.K.Λ) :
    actual P W x u z (.prog p) = P.truth W.toHand x (P.replies u) p := by
  rcases hp with ⟨j, a, hp⟩ | hp
  · rw [actual_some (j := j) (by simp only [Program.owner, hp]), listed_input hp]
  · exact actual_prog (.inr (formed_of_checked hp)) ..

theorem rows_zero (ok : G.Ok) (hP : P.Good N X) (hW : P.Values W.toHand) (hx : ∀ j ∈ P.targets, P.allowed j (x j))
    (h : Outer P W x u) (hp : ∀ p, Plain P p → P.replies u p = P.truth W.toHand x (P.replies u) p) (c : G.Rg) (l : G.Line) :
    (P.row c none W u l).value = 0 := by
  cases l with
  | place p =>
    by_cases k : P.Checked p
    · cases hi : P.into (G.sort p) c with
      | none => rw [place_none (.inr hi), empty_value]
      | some ι =>
        rw [place_value hP.shape hW k hi x, ← hp p (.inr k), sub_self, ι.zero _ (Kind.up_mem _ _), Kind.pr_up]
    · rw [place_none (.inl k), empty_value]
  | claim n =>
    cases hn : P.claim n with
    | none => rw [claim_none (.inl hn), empty_value]
    | some a =>
      obtain ⟨j, φ⟩ := a
      have hc := hP.shape.claims n j φ hn
      cases hi : P.into (G.claimSort n) c with
      | none => rw [claim_none (.inr hi), empty_value]
      | some ι =>
        rw [claim_value hn hi, ι.zero _ (form_mem hW (placed_of_claim hc.2.1) _)]
        exact hP.meets W.toHand x _ n j φ hW hn (hx j (hP.shape.preparers.1 hc.1))
          (fun p a e => hp p (.inl ⟨j, a, e⟩)) j φ hn
  | coin b =>
    cases c with
    | two =>
      rw [coin_value]
      split_ifs with hl
      · rw [h (.coin b) (fun _ e => by cases e) (by simp only [Program.when, if_pos hl]; cases b <;> simp)]
        exact sub_self _
      · rfl
    | odd => exact empty_value
    | more r => exact empty_value
  | layer j i => exact (outer_rows ok hP.shape hW h j c).1 i
  | leaves j => exact (outer_rows ok hP.shape hW h j c).2

/-- On a whole view with true replies and ties all tested wires are zero. -/
theorem true_tested (ok : G.Ok) (hP : P.Good N X) {v : G.View} (e : v.len = P.last) (hW : P.Values W.toHand) (t : G.Table)
    (ht : t.src v.rid = W.t) (hs : t.side v.rid = W.side) (hx : ∀ j ∈ P.targets, P.allowed j (x j)) (h : Outer P W x v.seen)
    (hp : ∀ p, Plain P p → P.replies v.seen p = P.truth W.toHand x (P.replies v.seen) p)
    (gap : P.Linked → P.gap W.toHand (P.replies v.seen) = 0) (c : G.Rg) (i : G.Tested) :
    ∑ s, P.tested c none W v.seen i s = 0 := by
  let T : G.Track := ⟨fun _ => W.car, W.vals, fun _ => none, v, False, 0, 0,
    fun y => some (actual P W x v.seen (coinsOf P v.seen y) y), some (W.toHand, x)⟩
  have real (y : G.Spot) (hy : P.when y ≠ 0) (k : ∀ p, y = .prog p → Plain P p) :
      P.reply v.seen y = actual P W x v.seen (coinsOf P v.seen y) y := by
    by_cases a : ∃ p, y = .prog p
    · obtain ⟨p, rfl⟩ := a
      rw [actual_plain (k p rfl)]
      exact hp p (k p rfl)
    · exact h y (fun p e => a ⟨p, e⟩) hy
  have wh : Whole P N W x T t v 0 :=
    { len := e
      spread := ⟨hW, fun _ _ U _ => ⟨congrFun ht U, congrFun hs U⟩, fun _ _ _ _ _ => rfl,
        fun _ _ _ _ => Points.Shares.const _ _ _ _ _⟩
      allowed := fun j hj _ => hx j hj
      record := fun _ _ _ => rfl
      stands := fun y j hy ho _ hn => real y hy fun p e => by
        subst e
        cases r : P.role p with
        | input l a => exact .inl ⟨l, a, r⟩
        | note l a =>
          simp only [Program.owner, r, Option.some.injEq] at ho
          exact absurd (ho ▸ r) (hn p a rfl)
        | _ => simp [Program.owner, r] at ho
      gaps := fun _ => rfl
      doom := fun f => f.elim }
  refine tested_zero ok hP wh ⟨fun f => f, fun y hy hl => (real y hy.1 fun p e => ?_).symm, fun c l => ?_, fun hl => ⟨gap hl, ?_⟩⟩ c i
  · subst e
    cases r : P.role p with
    | idle => exact absurd (by simp only [Program.when, r]) hy.1
    | input l a => exact .inl ⟨l, a, r⟩
    | note l a => exact absurd ⟨p, rfl, .inl ⟨l, a, r⟩⟩ hy.2.2.1
    | kept S φ => exact .inr (.inl ⟨S, φ, r⟩)
    | opened S φ how => exact .inr (.inr ⟨how, S, φ, r⟩)
    | loose S φ w => exact absurd ⟨p, rfl, S, φ, w, r⟩ hl
    | sum S a w c b => exact absurd ⟨p, S, a, w, c, b, rfl, r⟩ hy.2.1
  · rw [← row_value ok hP wh, rows_zero ok hP hW hx h hp]
  · funext k
    rw [delta_eq ok hP.shape wh hl, delta_error hP.shape, gap hl, sum_eq_zero (s := P.dealing k.1) fun j hj => by
      rw [outer_numN h hj, (ok.sizes _).onto, ZMod.natCast_zmod_val, sub_self],
      sum_eq_zero (s := P.dealing k.1) fun j hj => by rw [outer_eps ok hP.shape hW h (Program.mem_dealing.1 hj).1]; simp]
    simp

end SeedEngine.Proof.Honest
