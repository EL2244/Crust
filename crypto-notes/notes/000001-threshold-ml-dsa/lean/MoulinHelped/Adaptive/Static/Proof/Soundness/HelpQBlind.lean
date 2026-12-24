-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.HelpQBlind`.
import MoulinHelped.Adaptive.Static.Proof.Soundness.HelpFly
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

structure Stop.BlindQ (P : Plan) (t : Task G) (i : Party G) (o o' : PartyState G) : Prop where
  keys : ∀ j u, u ≠ .point false → u ≠ .deal false → (o'.streams j).1 u = (o.streams j).1 u ∧ (o'.streams j).2 u = (o.streams j).2 u
  k0 : t.slots = 0
  handed : o'.received = o.received
  dith : o'.dither = o.dither
  entry : ∀ b, P.entry t i o' b = P.entry t i o b
  kept : P.points t i o' true = P.points t i o true
  plain : ∀ n, (P.points t i o' false n).1 = (P.points t i o false n).1
def Stop.StageOkQ (P : Plan) (t : Task G) (i : Party G) : Stage G → Prop
  | .shows _ _ c cur => (∀ x ∈ c, Below (if · then P.kept else P.signs + P.masks) x.v ∧
      ∀ z ∈ x.pairs, Below (if · then P.kept else P.signs + P.masks) z.1 ∧ Below (if · then P.kept else P.signs + P.masks) z.2) ∧
      ∀ b, (assign c cur).2 b ≤ (if b then P.kept else P.signs + P.masks)
  | .c1 _ => i ∉ t.dealers.toFinset
  | .c2 l _ => P.Reads l ∧ products l ≤ P.products
  | .c4 l .. => P.Reads l ∧ products l ≤ P.products
  | .c6 .. => i ∉ t.dealers.toFinset
  | _ => True

section blind
variable {P : Plan} {t : Task G} {i : Party G} {o o' : PartyState G}
theorem Stop.BlindQ.pads (hb : Stop.BlindQ P t i o o') (s : Finset (Party G)) {u : Use} (h1 : u ≠ .point false)
    (h2 : u ≠ .deal false) : padOver i s o'.streams u = padOver i s o.streams u := by
  simp only [padOver, fun j => (hb.keys j u h1 h2).1, fun j => (hb.keys j u h1 h2).2]
theorem Stop.BlindQ.padded (hb : Stop.BlindQ P t i o o') (fl n : ℕ) {x x' : ℕ → Moulin.Fp} (hx : ∀ k < n, x' k = x k) :
    o'.padded t i fl n x' = o.padded t i fl n x := by
  simp only [PartyState.padded]
  rw [hb.pads _ (by intro h; cases h) (by intro h; cases h)]
  funext k
  by_cases hk : k < n
  · simp [cut, hk, ofP, hx k hk]
  · simp [cut, hk]
theorem Stop.BlindQ.held (hb : Stop.BlindQ P t i o o') {x : Affine} (hx : Below (Stop.topOf P) x) :
    P.eval t i o' x = P.eval t i o x :=
  hx _ _ fun b k hk => by
    cases b
    · simp only [Stop.topOf, Bool.false_eq_true, if_false] at hk
      exact hb.plain k
    · exact congrArg Prod.fst (congrFun hb.kept k)
theorem Stop.BlindQ.cx (hb : Stop.BlindQ P t i o o') : P.nonceMask t i o' = P.nonceMask t i o := by
  rw [Plan.cx_plain hb.k0, Plan.cx_plain hb.k0, hb.kept]
theorem Stop.BlindQ.share (hb : Stop.BlindQ P t i o o') : P.additiveShare t i o' = P.additiveShare t i o := by
  funext n
  simp only [Plan.additiveShare, Plan.weightedMask, hb.cx, hb.pads _ (u := .rounding) (by intro h; cases h) (by intro h; cases h)]
theorem Stop.BlindQ.field (hb : Stop.BlindQ P t i o o') : P.roundingMessage t i o' = P.roundingMessage t i o := by
  simp only [Plan.roundingMessage, Plan.roundedShare, hb.share, Plan.weightedMask, hb.cx, hb.dith,
    hb.pads _ (u := .rounding) (by intro h; cases h) (by intro h; cases h)]
theorem Stop.BlindQ.audit (hb : Stop.BlindQ P t i o o') (r : Broadcast G) : P.audit t i o' r = P.audit t i o r := by
  simp only [Plan.audit, hb.dith, hb.cx]
theorem Stop.BlindQ.coin (hb : Stop.BlindQ P t i o o') {v' : ℕ} :
    P.coin (P.dealt t i o') v' = P.coin (P.dealt t i o) v' := by
  simp only [Plan.coin, Plan.quad]
  congr 1
  funext c
  show (P.points t i o' false _).1 = (P.points t i o false _).1
  exact hb.plain _
theorem Stop.BlindQ.alike (hb : Stop.BlindQ P t i o o') : P.Alike (P.dealt t i o) (P.dealt t i o') := by
  refine ⟨fun b k hk => ?_, fun j hj3 hjq => ?_⟩
  · cases b
    · show (P.points t i o' false k).1 = (P.points t i o false k).1
      simp only [Plan.InCheck, true_and, not_and, not_lt] at hk
      have hq : 3 ≤ P.quads := by unfold Plan.quads; omega
      by_cases h : P.signs + P.masks ≤ k
      · exact hb.plain k
      · exact hb.plain k
    · exact congrArg Prod.fst (congrFun hb.kept k)
  · unfold Plan.quad
    congr 1
    funext c
    show (P.points t i o' false _).1 = (P.points t i o false _).1
    exact hb.plain _
theorem Stop.BlindQ.onPoints (hb : Stop.BlindQ P t i o o') {y : List (Affine × Affine) × Affine}
    (h1 : ∀ p ∈ y.1, Below (Stop.topOf P) p.1 ∧ Below (Stop.topOf P) p.2) (h2 : Below (Stop.topOf P) y.2) :
    MoulinHelped.Adaptive.onPoints (P.eval t i o') y = MoulinHelped.Adaptive.onPoints (P.eval t i o) y := by
  unfold MoulinHelped.Adaptive.onPoints
  rw [hb.held h2]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [hb.held (h1 p hp).1, hb.held (h1 p hp).2])
end blind

theorem Stop.sentAt_blindQ {P : Plan} {t : Task G} {i : Party G} (hS : P.Sized) {o o' : PartyState G}
    (hb : Stop.BlindQ P t i o o') (n : ℕ) (σ : Stage G) (hσ : Stop.StageOkQ P t i σ) :
    (P.sentAt t i n σ).body o' = (P.sentAt t i n σ).body o := by
  cases σ with
  | first => rfl
  | deal => simp only [Plan.sentAt, hb.entry]
  | squares =>
    simp only [Plan.sentAt, hb.field]
    rw [hb.padded 3 P.signs (x := fun k => P.eval t i o (cell false k) ^ 2) fun k hk => by
      rw [hb.held (Stop.below_cell (n := Stop.topOf P) (b := false) (by simp only [Stop.topOf, Bool.false_eq_true, if_false]; omega))]]
  | shows r₃ first c cur =>
    obtain ⟨hc, hcur⟩ := hσ
    have hsum : o'.padded t i n (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1).length
        (fun j => (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1)[j]?.elim 0 (onPoints (P.eval t i o'))) =
        o.padded t i n (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1).length
        (fun j => (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1)[j]?.elim 0 (onPoints (P.eval t i o))) := by
      refine hb.padded n _ fun k _ => ?_
      rcases e : (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c cur).1)[k]? with _ | y
      · rw [e]
        rfl
      · rw [e]
        simp only [Option.elim]
        obtain ⟨x, hx, m, hm, rfl⟩ := Stop.mem_zipWith_of (List.mem_of_getElem? e)
        refine hb.onPoints (y := (x.pairs, x.v - m)) (fun p hp => (hc x hx).2 p hp) (Stop.below_sub (hc x hx).1 ?_)
        rcases Stop.assign_mem c cur m hm with rfl | ⟨b, j, rfl, hj⟩
        · exact fun _ _ _ => rfl
        · exact Stop.below_cell (lt_of_lt_of_le hj (hcur b))
    simp only [Plan.sentAt, hb.audit, hsum]
  | c1 _ =>
    simp only [Plan.sentAt, listSent, if_neg (show i ∉ t.dealers.toFinset from hσ)]
  | c2 l r₀ =>
    obtain ⟨hl, -⟩ := hσ
    have hlen : P.second.len = P.k1 := rfl
    have hsum : o'.padded t i n (16 * P.second.len - 16) (flatten (P.field2 (P.dealt t i o') l r₀.1)) =
        o.padded t i n (16 * P.second.len - 16) (flatten (P.field2 (P.dealt t i o) l r₀.1)) := by
      refine hb.padded n _ fun k hk => ?_
      simp only [flatten]
      rw [hb.alike.field2 hl r₀.1 (k / 8) (by omega)]
    simp only [Plan.sentAt, hsum]
  | c3 _ _ _ =>
    simp only [Plan.sentAt, listSent]
    by_cases hi : i ∈ t.dealers.toFinset
    · simp only [if_pos hi, hb.coin (v' := 1)]
    · simp only [if_neg hi]
  | c4 l r₀ τ₂ r₁ =>
    obtain ⟨hl, -⟩ := hσ
    have hlen : P.fourth.len = P.k2 + 1 := rfl
    have hsum : o'.padded t i n (16 * P.fourth.len - 16) (flatten (P.field4 (P.dealt t i o') l r₀.1 τ₂ r₁)) =
        o.padded t i n (16 * P.fourth.len - 16) (flatten (P.field4 (P.dealt t i o) l r₀.1 τ₂ r₁)) := by
      refine hb.padded n _ fun k hk => ?_
      simp only [flatten]
      rw [hb.alike.field4 hl r₀.1 τ₂ r₁ hS (k / 8) (by omega)]
    simp only [Plan.sentAt, hsum]
  | c5 _ _ _ _ _ =>
    simp only [Plan.sentAt, listSent]
    by_cases hi : i ∈ t.dealers.toFinset
    · simp only [if_pos hi, hb.coin (v' := 2)]
    · simp only [if_neg hi]
  | c6 l r₀ τ₂ r₁ τ₄ r₂ =>
    simp only [Plan.sentAt, listSent, if_neg (show i ∉ t.dealers.toFinset from hσ), hb.kept]
  | lock echo κ => rfl
end MoulinHelped.Adaptive
