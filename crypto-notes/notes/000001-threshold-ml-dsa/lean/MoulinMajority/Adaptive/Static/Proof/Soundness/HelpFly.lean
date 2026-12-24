-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.HelpFly`.
import MoulinMajority.Adaptive.Static.Proof.Check.Alike
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpReads
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

def Stop.soloCrew (t : Task G) (P : Plan) (a' : PrepRun G) : SessionView G :=
  ⟨t, P, fun j => if j = a'.party then a'.own else (⟨fun _ => none, 0, ∅⟩, 0)⟩
theorem Stop.own_solo {w : World G} {a' : PrepRun G} {I : SessionId G} (hr : a'.transcript.sid = some I) {T : Table G}
    (hT : w.tables.lookup I = some T) (t : Task G) (P : Plan) : w.own a' = (Stop.soloCrew t P a').holds T a'.party := by
  simp only [World.own, SessionView.holds, Stop.soloCrew, hr, Option.bind_some, hT, Option.getD_some]
  rfl
theorem Stop.keyed_solo {t : Task G} {P : Plan} {a' : PrepRun G}
    (hK : ∀ j ∈ t.parties \ G.corrupt, j ≠ a'.party → a'.own.1.named j = none) {s s' : Finset (Party G)} (hs : s ⊆ t.parties)
    (hs' : s' ⊆ t.parties) : (Stop.soloCrew t P a').Keyed s s' := by
  intro i hi j hj hij
  simp only [Finset.mem_sdiff] at hi hj
  simp only [Stop.soloCrew]
  by_cases hia : i = a'.party <;> by_cases hja : j = a'.party
  · exact absurd (hia.trans hja.symm) hij
  · subst hia
    simp only [if_neg hja]
    exact ⟨hK j (Finset.mem_sdiff.2 ⟨hs' hj.1, hj.2⟩) hja, by simp⟩
  · subst hja
    simp only [if_neg hia]
    exact ⟨by simp, hK i (Finset.mem_sdiff.2 ⟨hs hi.1, hi.2⟩) hia⟩
  · simp only [if_neg hia, if_neg hja]
    exact ⟨by simp, by simp⟩
structure Stop.Blind (P : Plan) (t : Task G) (i : Party G) (v : ℕ) (o o' : PartyState G) : Prop where
  keys : ∀ j u, u ≠ .point false → u ≠ .deal false → (o'.streams j).1 u = (o.streams j).1 u ∧ (o'.streams j).2 u = (o.streams j).2 u
  k0 : t.slots = 0
  handed : o'.received = o.received
  dith : o'.dither = o.dither
  entry : ∀ b, P.entry t i o' b = P.entry t i o b
  kept : P.points t i o' true = P.points t i o true
  plain : ∀ n, (n < P.signs + P.masks + 8 * v ∨ P.signs + P.masks + 8 * v + 8 ≤ n) →
    (P.points t i o' false n).1 = (P.points t i o false n).1
  plainq : ∀ n, (P.points t i o' false n).2 = (P.points t i o false n).2

section blind
variable {P : Plan} {t : Task G} {i : Party G} {v : ℕ} {o o' : PartyState G}
theorem Stop.Blind.pads (hb : Stop.Blind P t i v o o') (s : Finset (Party G)) {u : Use} (h1 : u ≠ .point false)
    (h2 : u ≠ .deal false) : padOver i s o'.streams u = padOver i s o.streams u := by
  simp only [padOver, fun j => (hb.keys j u h1 h2).1, fun j => (hb.keys j u h1 h2).2]
theorem Stop.Blind.padded (hb : Stop.Blind P t i v o o') (fl n : ℕ) {x x' : ℕ → Moulin.Fp} (hx : ∀ k < n, x' k = x k) :
    o'.padded t i fl n x' = o.padded t i fl n x := by
  simp only [PartyState.padded]
  rw [hb.pads _ (by intro h; cases h) (by intro h; cases h)]
  funext k
  by_cases hk : k < n
  · simp [cut, hk, ofP, hx k hk]
  · simp [cut, hk]
theorem Stop.Blind.held (hb : Stop.Blind P t i v o o') {x : Affine} (hx : Below (Stop.topOf P) x) :
    P.eval t i o' x = P.eval t i o x :=
  hx _ _ fun b k hk => by
    cases b
    · simp only [Stop.topOf, Bool.false_eq_true, if_false] at hk
      exact hb.plain k (.inl (by omega))
    · exact congrArg Prod.fst (congrFun hb.kept k)
theorem Stop.Blind.cx (hb : Stop.Blind P t i v o o') : P.nonceMask t i o' = P.nonceMask t i o := by
  rw [Plan.cx_plain hb.k0, Plan.cx_plain hb.k0, hb.kept]
theorem Stop.Blind.share (hb : Stop.Blind P t i v o o') : P.additiveShare t i o' = P.additiveShare t i o := by
  funext n
  simp only [Plan.additiveShare, Plan.weightedMask, hb.cx, hb.pads _ (u := .rounding) (by intro h; cases h) (by intro h; cases h)]
theorem Stop.Blind.field (hb : Stop.Blind P t i v o o') : P.roundingMessage t i o' = P.roundingMessage t i o := by
  simp only [Plan.roundingMessage, Plan.roundedShare, hb.share, Plan.weightedMask, hb.cx, hb.dith,
    hb.pads _ (u := .rounding) (by intro h; cases h) (by intro h; cases h)]
theorem Stop.Blind.audit (hb : Stop.Blind P t i v o o') (r : Broadcast G) : P.audit t i o' r = P.audit t i o r := by
  simp only [Plan.audit, hb.dith, hb.cx]
theorem Stop.Blind.coin (hb : Stop.Blind P t i v o o') {v' : ℕ} (hv' : v' ≠ v) :
    P.coin (P.dealt t i o') v' = P.coin (P.dealt t i o) v' := by
  simp only [Plan.coin, Plan.quad]
  congr 1
  funext c
  show (P.points t i o' false _).1 = (P.points t i o false _).1
  exact hb.plain _ (by have := c.isLt; omega)
theorem Stop.Blind.alike (hb : Stop.Blind P t i v o o') (hv : v < 3) : P.Alike (P.dealt t i o) (P.dealt t i o') := by
  refine ⟨fun b k hk => ?_, fun j hj3 hjq => ?_⟩
  · cases b
    · show (P.points t i o' false k).1 = (P.points t i o false k).1
      simp only [Plan.InCheck, true_and, not_and, not_lt] at hk
      have hq : 3 ≤ P.quads := by unfold Plan.quads; omega
      by_cases h : P.signs + P.masks ≤ k
      · exact hb.plain k (.inr (by have := hk h; omega))
      · exact hb.plain k (.inl (by omega))
    · exact congrArg Prod.fst (congrFun hb.kept k)
  · unfold Plan.quad
    congr 1
    funext c
    show (P.points t i o' false _).1 = (P.points t i o false _).1
    exact hb.plain _ (.inr (by have := c.isLt; omega))
theorem Stop.below_sub {n : Bool → ℕ} {x y : Affine} (hx : Below n x) (hy : Below n y) : Below n (x - y) :=
  fun v v' e => by
    show x v' - y v' = x v - y v
    rw [hx v v' e, hy v v' e]
theorem Stop.Blind.onPoints (hb : Stop.Blind P t i v o o') {y : List (Affine × Affine) × Affine}
    (h1 : ∀ p ∈ y.1, Below (Stop.topOf P) p.1 ∧ Below (Stop.topOf P) p.2) (h2 : Below (Stop.topOf P) y.2) :
    MoulinMajority.Adaptive.onPoints (P.eval t i o') y = MoulinMajority.Adaptive.onPoints (P.eval t i o) y := by
  unfold MoulinMajority.Adaptive.onPoints
  rw [hb.held h2]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [hb.held (h1 p hp).1, hb.held (h1 p hp).2])
end blind

def Stop.StageOk (P : Plan) (t : Task G) (i : Party G) (v : ℕ) : Stage G → Prop
  | .shows _ _ c cur => (∀ x ∈ c, Below (if · then P.kept else P.signs + P.masks) x.v ∧
      ∀ z ∈ x.pairs, Below (if · then P.kept else P.signs + P.masks) z.1 ∧ Below (if · then P.kept else P.signs + P.masks) z.2) ∧
      ∀ b, (assign c cur).2 b ≤ (if b then P.kept else P.signs + P.masks)
  | .c1 _ => i ∈ t.dealers.toFinset → v ≠ 0
  | .c2 l _ => P.Reads l ∧ products l ≤ P.products
  | .c3 .. => i ∈ t.dealers.toFinset → v ≠ 1
  | .c4 l .. => P.Reads l ∧ products l ≤ P.products
  | .c5 .. => i ∈ t.dealers.toFinset → v ≠ 2
  | .c6 .. => i ∉ t.dealers.toFinset
  | _ => True
theorem Stop.sentAt_blind {P : Plan} {t : Task G} {i : Party G} {v : ℕ} (hv : v < 3) (hS : P.Sized) {o o' : PartyState G}
    (hb : Stop.Blind P t i v o o') (n : ℕ) (σ : Stage G) (hσ : Stop.StageOk P t i v σ) :
    (P.sentAt t i n σ).body o' = (P.sentAt t i n σ).body o := by
  have hwq : (wide (P.points t i o' false)).2 = (wide (P.points t i o false)).2 :=
    congrArg coordsq.symm (funext fun c => hb.plainq c)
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
    simp only [Plan.sentAt, listSent]
    by_cases hi : i ∈ t.dealers.toFinset
    · simp only [if_pos hi, hb.coin (v' := 0) (Ne.symm (hσ hi)), hwq]
    · simp only [if_neg hi]
  | c2 l r₀ =>
    obtain ⟨hl, -⟩ := hσ
    have hlen : P.second.len = P.k1 := rfl
    have hsum : o'.padded t i n (16 * P.second.len - 16) (flatten (P.field2 (P.dealt t i o') l r₀.1)) =
        o.padded t i n (16 * P.second.len - 16) (flatten (P.field2 (P.dealt t i o) l r₀.1)) := by
      refine hb.padded n _ fun k hk => ?_
      simp only [flatten]
      rw [(hb.alike hv).field2 hl r₀.1 (k / 8) (by omega)]
    simp only [Plan.sentAt, hsum]
  | c3 _ _ _ =>
    simp only [Plan.sentAt, listSent]
    by_cases hi : i ∈ t.dealers.toFinset
    · simp only [if_pos hi, hb.coin (v' := 1) (Ne.symm (hσ hi))]
    · simp only [if_neg hi]
  | c4 l r₀ τ₂ r₁ =>
    obtain ⟨hl, -⟩ := hσ
    have hlen : P.fourth.len = P.k2 + 1 := rfl
    have hsum : o'.padded t i n (16 * P.fourth.len - 16) (flatten (P.field4 (P.dealt t i o') l r₀.1 τ₂ r₁)) =
        o.padded t i n (16 * P.fourth.len - 16) (flatten (P.field4 (P.dealt t i o) l r₀.1 τ₂ r₁)) := by
      refine hb.padded n _ fun k hk => ?_
      simp only [flatten]
      rw [(hb.alike hv).field4 hl r₀.1 τ₂ r₁ hS (k / 8) (by omega)]
    simp only [Plan.sentAt, hsum]
  | c5 _ _ _ _ _ =>
    simp only [Plan.sentAt, listSent]
    by_cases hi : i ∈ t.dealers.toFinset
    · simp only [if_pos hi, hb.coin (v' := 2) (Ne.symm (hσ hi))]
    · simp only [if_neg hi]
  | c6 l r₀ τ₂ r₁ τ₄ r₂ =>
    simp only [Plan.sentAt, listSent, if_neg (show i ∉ t.dealers.toFinset from hσ), hb.kept]
  | lock echo κ => rfl
end MoulinMajority.Adaptive
