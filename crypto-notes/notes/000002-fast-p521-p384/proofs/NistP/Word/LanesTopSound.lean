import NistP.Word.LanesSound
/-! # Soundness of the run by case above a table lookup -/
namespace NistP.Word.Lanes
open Isa Isa.Sym

section
variable {F : Calls} {τ : Nat → W} {k : Nat} {xs : List W}

/-- `ev` gives the value of each atom of a function whose nodes are `τ`, for a builder over the inputs `xs`. -/
def TopOk (F : Calls) (τ : Nat → W) (k : Nat) (xs : List W) (ev : TEv) : Prop :=
  ∀ a e b, b.le (ev a (e, b)).2.2 ∧ ∀ σ, (ev a (e, b)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) → e.Rel σ τ →
    (ev a (e, b)).1.Is (cxOf σ) (a.eval τ) ∧ (ev a (e, b)).2.1.Rel σ τ

theorem topAll_ok {ev : TEv} (hev : TopOk F τ k xs ev) : ∀ (l : List Atom) (e : SEnv) (b : Bld),
    b.le (topAll ev l (e, b)).2.2 ∧ ∀ σ, (topAll ev l (e, b)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) → e.Rel σ τ →
      Vals σ (topAll ev l (e, b)).1 (l.map (·.eval τ)) ∧ (topAll ev l (e, b)).2.1.Rel σ τ
  | [], e, b => ⟨b.le_refl, fun _ _ _ he => ⟨fun i v h => by simp [topAll] at h, he⟩⟩
  | a :: r, e, b => by
    obtain ⟨l1, s1⟩ := hev a e b
    unfold topAll
    generalize ev a (e, b) = p at l1 s1
    obtain ⟨v, e1, b1⟩ := p
    dsimp only
    obtain ⟨l2, s2⟩ := topAll_ok hev r e1 b1
    generalize topAll ev r (e1, b1) = q at l2 s2
    obtain ⟨vs, e2, b2⟩ := q
    refine ⟨Bld.le_trans l1 l2, fun σ hb hin he => ?_⟩
    obtain ⟨i1, r1⟩ := s1 σ (hb.mono l2) hin he
    obtain ⟨i2, r2⟩ := s2 σ hb hin r1
    refine ⟨fun i w h => ?_, r2⟩
    cases i with
    | zero => simp at h; subst h; simpa using i1
    | succ i => simpa using i2 i w (by simpa using h)

theorem topAll_length {ev : TEv} : ∀ (l : List Atom) (s : Top), (topAll ev l s).1.length = l.length
  | [], _ => rfl
  | a :: r, s => by
    unfold topAll
    generalize ev a s = p
    obtain ⟨v, s1⟩ := p
    dsimp only
    have := topAll_length (ev := ev) r s1
    generalize topAll ev r s1 = q at this
    obtain ⟨vs, s2⟩ := q
    simpa using this

theorem topCat_ok {ev : TEv} (hev : TopOk F τ k xs ev) : ∀ (l : List Slice) (e : SEnv) (b : Bld),
    b.le (topCat ev l (e, b)).2.2 ∧ ∀ σ, (topCat ev l (e, b)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) →
      e.Rel σ τ → (topCat ev l (e, b)).2.1.Rel σ τ ∧ ∀ t, (topCat ev l (e, b)).1 = some t → ∀ i, bit σ t i = bit τ l i
  | [], e, b => ⟨b.le_refl, fun _ _ _ he => ⟨he, fun t h i => by cases h; rfl⟩⟩
  | p :: r, e, b => by
    obtain ⟨l1, s1⟩ := hev p.src e b
    unfold topCat
    generalize ev p.src (e, b) = q at l1 s1
    obtain ⟨v, e1, b1⟩ := q
    dsimp only
    cases hs : v.slices b1 with
    | none => exact ⟨l1, fun σ hb hin he => ⟨(s1 σ hb hin he).2, fun t h => by cases h⟩⟩
    | some lb =>
      obtain ⟨sl, b2⟩ := lb
      dsimp only
      obtain ⟨l2, s2⟩ := slices_sound hs
      obtain ⟨l3, s3⟩ := topCat_ok hev r e1 b2
      generalize topCat ev r (e1, b2) = q at l3 s3
      obtain ⟨t?, e3, b3⟩ := q
      refine ⟨Bld.le_trans l1 (Bld.le_trans l2 l3), fun σ hb hin he => ?_⟩
      obtain ⟨i1, r1⟩ := s1 σ ((hb.mono l3).mono l2) hin he
      obtain ⟨r3, t3⟩ := s3 σ hb hin r1
      refine ⟨r3, fun t h i => ?_⟩
      cases t? with
      | none => cases h
      | some t' =>
        cases h
        have e1 := s2 F (cxOf σ) _ (hb.mono l3) i1
        rw [bit_append, total_fit, bit_fit, bit_skip, bit_fit, t3 t' rfl, bit, ← e1]
        split
        · rename_i hi; rw [catEval_bit]; simp [hi, cxOf]
        · rfl

theorem topOp_ok {kb : Bool} {ev : TEv} (hev : TopOk F τ k xs ev) (o : Op) (v : SV) (y z : Atom) (e : SEnv) (b : Bld) {u : W} :
    b.le (topOp kb ev o v y z (e, b)).2.2 ∧ ∀ σ, (topOp kb ev o v y z (e, b)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) →
      e.Rel σ τ → v.Is (cxOf σ) u → (topOp kb ev o v y z (e, b)).1.Is (cxOf σ) (o.eval u (y.eval τ) (z.eval τ)) ∧
        (topOp kb ev o v y z (e, b)).2.1.Rel σ τ := by
  obtain ⟨l1, s1⟩ := hev y e b
  unfold topOp
  generalize ev y (e, b) = p at l1 s1
  obtain ⟨vy, e1, b1⟩ := p
  dsimp only
  obtain ⟨l2, s2⟩ := hev z e1 b1
  generalize ev z (e1, b1) = p at l2 s2
  obtain ⟨vz, e2, b2⟩ := p
  dsimp only
  refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (mkOpK_le ..)), fun σ hb hin he hv => ?_⟩
  obtain ⟨i1, r1⟩ := s1 σ ((hb.mono (mkOpK_le ..)).mono l2) hin he
  obtain ⟨i2, r2⟩ := s2 σ (hb.mono (mkOpK_le ..)) hin r1
  exact ⟨mkOpK_sound hb hv i1 i2, r2⟩

theorem topStmt_op {kb : Bool} {ev : TEv} {s : Top} {o x y z} :
    topStmt kb ev s (.op o x y z) = (match ev x s with | (x, s) => topOpAt kb ev o x y z s) := rfl
theorem topStmt_cat {kb : Bool} {ev : TEv} {s : Top} {l} :
    topStmt kb ev s (.cat l) = (match topCat ev l s with
      | (some t, s) => (ofSlices (fit t 64), s)
      | (none, s) => (.poison, s)) := rfl
theorem topStmt_sel {kb : Bool} {ev : TEv} {s : Top} {x alts} :
    topStmt kb ev s (.sel x alts) = (match ev x s with
      | (.c v, s) => ev (alts.getD v.toNat (.c 0)) s
      | (x, s) => match topAll ev alts s with
        | (l, e, b) => match mkSel x l b with
          | (r, b) => (r, e, b)) := rfl

theorem topStmt_ok {kb : Bool} {ev : TEv} (hev : TopOk F τ k xs ev) {i : Nat} {st : Stmt} (hs : st.Sat F τ i)
    (e : SEnv) (b : Bld) :
    b.le (topStmt kb ev (e, b) st).2.2 ∧ ∀ σ, (topStmt kb ev (e, b) st).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) →
      e.Rel σ τ → (topStmt kb ev (e, b) st).1.Is (cxOf σ) (τ i) ∧ (topStmt kb ev (e, b) st).2.1.Rel σ τ := by
  cases st with
  | op o x y z =>
    have hs : τ i = o.eval (x.eval τ) (y.eval τ) (z.eval τ) := hs
    obtain ⟨l1, s1⟩ := hev x e b
    rw [topStmt_op]
    generalize ev x (e, b) = p at l1 s1
    obtain ⟨vx, e1, b1⟩ := p
    dsimp only
    have general : ∀ w, (b.le (topOp kb ev o w y z (e1, b1)).2.2 → True) → b.le (topOp kb ev o w y z (e1, b1)).2.2 ∧
        ∀ σ, (topOp kb ev o w y z (e1, b1)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) → e.Rel σ τ →
          vx = w → (topOp kb ev o w y z (e1, b1)).1.Is (cxOf σ) (τ i) ∧ (topOp kb ev o w y z (e1, b1)).2.1.Rel σ τ := by
      intro w _
      obtain ⟨l2, s2⟩ := topOp_ok (kb := kb) hev o w y z e1 b1 (u := x.eval τ)
      refine ⟨Bld.le_trans l1 l2, fun σ hb hin he hw => ?_⟩
      obtain ⟨i1, r1⟩ := s1 σ (hb.mono l2) hin he
      rw [hs]; exact s2 σ hb hin r1 (hw ▸ i1)
    unfold topOpAt
    cases vx
    case c v =>
      dsimp only
      cases em : o == .mux
      · rw [cond_false]
        obtain ⟨a, b'⟩ := general (.c v) (fun _ => trivial)
        exact ⟨a, fun σ hb hin he => b' σ hb hin he rfl⟩
      · rw [cond_true]
        have om : o = .mux := by simpa using em
        subst om
        cases ez : v == 0
        · rw [cond_false]
          obtain ⟨l2, s2⟩ := hev y e1 b1
          refine ⟨Bld.le_trans l1 l2, fun σ hb hin he => ?_⟩
          obtain ⟨i1, r1⟩ := s1 σ (hb.mono l2) hin he
          have xv : x.eval τ = v := i1
          have : v ≠ 0 := by simpa using ez
          obtain ⟨i2, r2⟩ := s2 σ hb hin r1
          refine ⟨?_, r2⟩
          rw [hs, xv]; show SV.Is _ _ (if v = 0 then _ else _); rw [if_neg this]; exact i2
        · rw [cond_true]
          obtain ⟨l2, s2⟩ := hev z e1 b1
          refine ⟨Bld.le_trans l1 l2, fun σ hb hin he => ?_⟩
          obtain ⟨i1, r1⟩ := s1 σ (hb.mono l2) hin he
          have xv : x.eval τ = v := i1
          have : v = 0 := by simpa using ez
          obtain ⟨i2, r2⟩ := s2 σ hb hin r1
          refine ⟨?_, r2⟩
          rw [hs, xv]; show SV.Is _ _ (if v = 0 then _ else _); rw [if_pos this]; exact i2
    all_goals
      obtain ⟨a, b'⟩ := general _ (fun _ => trivial)
      exact ⟨a, fun σ hb hin he => b' σ hb hin he rfl⟩
  | cat l =>
    have hs : τ i = catEval τ l := hs
    obtain ⟨l1, s1⟩ := topCat_ok hev l e b
    rw [topStmt_cat]
    generalize topCat ev l (e, b) = p at l1 s1
    obtain ⟨t?, e1, b1⟩ := p
    cases t? with
    | none => exact ⟨l1, fun σ hb hin he => ⟨trivial, (s1 σ hb hin he).1⟩⟩
    | some t =>
      dsimp only at l1 s1 ⊢
      refine ⟨l1, fun σ hb hin he => ⟨?_, (s1 σ hb hin he).1⟩⟩
      have := ofSlices_sound (cxOf σ) (fit t 64)
      have bt := (s1 σ hb hin he).2 t rfl
      rwa [show catEval (cxOf σ).σ (fit t 64) = τ i by
        rw [hs]; exact catEval_ext fun j hj => by
          rw [bit_fit, catEval_bit]; simp only [hj, decide_true, Bool.true_and]; exact bt j] at this
  | sel x alts =>
    have hs : τ i = (alts.getD (x.eval τ).toNat (.c 0)).eval τ := hs
    obtain ⟨l1, s1⟩ := hev x e b
    rw [topStmt_sel]
    generalize ev x (e, b) = p at l1 s1
    obtain ⟨vx, e1, b1⟩ := p
    have general : b.le (match topAll ev alts (e1, b1) with
        | (l, e, b) => match mkSel vx l b with
          | (r, b) => (r, e, b)).2.2 ∧ ∀ σ, (match topAll ev alts (e1, b1) with
        | (l, e, b) => match mkSel vx l b with
          | (r, b) => (r, e, b)).2.2.Holds F σ → (∀ m, m < k → σ m = xs.getD m 0) → e.Rel σ τ →
          (match topAll ev alts (e1, b1) with
        | (l, e, b) => match mkSel vx l b with
          | (r, b) => (r, e, b)).1.Is (cxOf σ) (τ i) ∧ (match topAll ev alts (e1, b1) with
        | (l, e, b) => match mkSel vx l b with
          | (r, b) => (r, e, b)).2.1.Rel σ τ := by
      obtain ⟨l2, s2⟩ := topAll_ok hev alts e1 b1
      have len := topAll_length (ev := ev) alts (e1, b1)
      generalize topAll ev alts (e1, b1) = q at l2 s2 len
      obtain ⟨vs, e2, b2⟩ := q
      dsimp only at len ⊢
      refine ⟨Bld.le_trans l1 (Bld.le_trans l2 (mkSel_le ..)), fun σ hb hin he => ?_⟩
      obtain ⟨i1, r1⟩ := s1 σ ((hb.mono (mkSel_le ..)).mono l2) hin he
      obtain ⟨i2, r2⟩ := s2 σ (hb.mono (mkSel_le ..)) hin r1
      refine ⟨?_, r2⟩
      rw [hs]
      refine mkSel_sound (f := fun j => (alts.getD j (.c 0)).eval τ) hb i1 fun j => ?_
      by_cases hj : j < vs.length
      · have := i2 j vs[j] (List.getElem?_eq_getElem hj)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have e : (alts.map (·.eval τ)).getD j 0 = (alts.getD j (.c 0)).eval τ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (len ▸ hj),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hj)]; rfl
        rw [← e]; exact this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl
    cases vx
    case c v =>
      dsimp only
      obtain ⟨l2, s2⟩ := hev (alts.getD v.toNat (.c 0)) e1 b1
      refine ⟨Bld.le_trans l1 l2, fun σ hb hin he => ?_⟩
      obtain ⟨i1, r1⟩ := s1 σ (hb.mono l2) hin he
      have xv : x.eval τ = v := i1
      obtain ⟨i2, r2⟩ := s2 σ hb hin r1
      exact ⟨by rw [hs, xv]; exact i2, r2⟩
    all_goals exact general
  | app _ _ _ => exact ⟨b.le_refl, fun _ _ _ he => ⟨trivial, he⟩⟩
  | assert _ => exact ⟨b.le_refl, fun _ _ _ he => ⟨trivial, he⟩⟩

/-- What is known of a node, given the inputs `xs`. -/
def KnownOk (τ : Nat → W) (k : Nat) (xs : List W) (known : Nat → SV) : Prop :=
  ∀ σ, (∀ m, m < k → σ m = xs.getD m 0) → ∀ i, (known i).Is (cxOf σ) (τ i)

theorem topEv_ok {kb : Bool} {P : Prep} {known : Nat → SV} (ht : ∀ i s, P.stmts.get i = some s → s.Sat F τ i)
    (hk : KnownOk τ k xs known) : ∀ d, TopOk F τ k xs (topEv kb P known d)
  | 0 => fun _ _ b => ⟨b.le_refl, fun _ _ _ he => ⟨trivial, he⟩⟩
  | d + 1 => by
    have ih := topEv_ok (kb := kb) ht hk d
    intro a e b
    cases a with
    | c v => exact ⟨b.le_refl, fun _ _ _ he => ⟨rfl, he⟩⟩
    | n i =>
      rw [show topEv kb P known (d + 1) (.n i) (e, b) = (match e.get i with
        | some v => (v, e, b)
        | none =>
          match known i with
          | .poison =>
            match P.stmts.get i with
            | some st => match topStmt kb (topEv kb P known d) (e, b) st with
              | (v, e', b') => (v, e'.set i v, b')
            | none => (.poison, e, b)
          | v => (v, e, b)) from rfl]
      cases g : e.get i with
      | some v => exact ⟨b.le_refl, fun σ _ _ he => ⟨he i v g, he⟩⟩
      | none =>
        dsimp only
        by_cases kp : known i = .poison
        · rw [kp]
          dsimp only
          cases gs : P.stmts.get i with
          | none => exact ⟨b.le_refl, fun _ _ _ he => ⟨trivial, he⟩⟩
          | some st =>
            dsimp only
            obtain ⟨l1, s1⟩ := topStmt_ok (kb := kb) ih (ht i st gs) e b
            generalize topStmt kb (topEv kb P known d) (e, b) st = p at l1 s1
            obtain ⟨v, e1, b1⟩ := p
            exact ⟨l1, fun σ hb hin he => by
              obtain ⟨i1, r1⟩ := s1 σ hb hin he
              exact ⟨i1, r1.set i1⟩⟩
        · have r : ∀ {β : Type} (A : β) (f : SV → β), (match known i with | .poison => A | v => f v) = f (known i) := by
            intro β A f; revert kp; cases known i <;> simp
          rw [r]
          exact ⟨b.le_refl, fun σ _ hin he => ⟨hk σ hin i, he⟩⟩


theorem knownIn_ok {bits : List Bits} {other : Nat → SV} (hb : bits.all (fun s => Nat.ble s.len 64) = true)
    (ho : KnownOk τ k xs other) (hi : ∀ i, i < k → τ i = xs.getD i 0) :
    KnownOk τ k xs (knownIn k bits (catNat (xs.getD · 0) (bits.map (·.slice))) other) := fun σ hin i => by
  unfold knownIn
  cases e : Nat.blt i k
  · rw [cond_false]; exact ho σ hin i
  · rw [cond_true]
    have ik : i < k := by simpa [Nat.blt_eq] using e
    dsimp only
    cases lt : Arg.lt k (fixOne i bits (catNat (xs.getD · 0) (bits.map (·.slice))) (whole (.n i)))
    · rw [cond_false]; trivial
    · rw [cond_true]
      have := ofSlices_sound (cxOf σ) (fixOne i bits (catNat (xs.getD · 0) (bits.map (·.slice))) (whole (.n i)))
      rwa [show catEval (cxOf σ).σ (fixOne i bits (catNat (xs.getD · 0) (bits.map (·.slice))) (whole (.n i))) = τ i by
        rw [hi i ik, ← fixOne_val (k := i + 1) hb (by omega), Arg.val, catEval, catEval]
        change BitVec.ofNat 64 (catNat σ _) = _
        rw [catNat_congr_lt (k := k) (fun m hm => hin m hm) lt]] at this

end

section
variable {S : Shape} (h : S.Ok) {c : Nat} (hc : c < S.n) {xs : List W} {τ : Nat → W} {k : Nat}
include h hc

theorem decode_ok {X : Nat} {w : W} (hx : Rel S (inBit xs) c ones X w) :
    ∀ σ, (∀ m, m < k → σ m = xs.getD m 0) → (decode S.K k (S.lane X c)).Is (cxOf σ) w := fun σ hin => by
  unfold decode
  cases e : Nat.blt (S.lane X c) top
  · rw [cond_false, force_eq]
    cases e2 : (Nat.blt (labelOf (S.lane X c) (S.K - 6)) k && Nat.ble (64 * (labelOf (S.lane X c) (S.K - 6) + 1)) (2 ^ S.K) &&
        Nat.beq (S.lane X c) (inLane S.K (labelOf (S.lane X c) (S.K - 6)) 0 0))
    · rw [cond_false]; trivial
    · rw [cond_true]
      generalize labelOf (S.lane X c) (S.K - 6) = m at e2
      simp only [Bool.and_eq_true] at e2
      obtain ⟨⟨mk, mK⟩, eq⟩ := e2
      have mk : m < k := by simpa [Nat.blt_eq] using mk
      have mK : 64 * (m + 1) ≤ 2 ^ S.K := Nat.le_of_ble_eq_true mK
      have eq := Nat.eq_of_beq_eq_true eq
      show w = σ m
      rw [hin m mk]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have cl : ∀ p, p < S.K + 3 → col S c X i p = (inPlane m 0 0 p).testBit i := fun p hp => by
        have q : 64 * p + i < S.w := by rw [h.w]; omega
        show X.testBit _ = _
        rw [lane_testBit h hc q, eq]
        unfold inLane
        rw [show Nat.ble (64 * (m + 1)) (2 ^ S.K) = true from Nat.ble_eq_true_of_le mK, cond_true, testBit_pack hi]
        simp [hp]
      have c1 : col S c X i 1 = false := by rw [cl 1 (by omega)]; simp [inPlane]
      have c2 : col S c X i 2 = true := by rw [cl 2 (by omega)]; simp [inPlane, Nat.testBit_xor, ones_bit, hi]
      have := (hx i hi).sym (by simp [ones_bit, hi]) c1 c2 (64 * m + i) ⟨by omega, fun t ht => by
        rw [cl (t + 3) (by omega)]; simp [inPlane, Nat.testBit_and, testBit_labelWord hi, Nat.testBit_xor, ones_bit, hi]⟩
      rw [this, cl 0 (by omega)]
      simp [inPlane, inBit, show (64 * m + i) / 64 = m by omega, show (64 * m + i) % 64 = i by omega]
  · rw [cond_true]
    exact lane_const h hc hx (by simpa [Nat.blt_eq] using e)

theorem knownAt_ok {M : Memo} (hM : MemoOk S (inBit xs) c τ M) : KnownOk τ k xs (knownAt S k M c) := fun σ hin i => by
  unfold knownAt
  cases g : M.get i with
  | none => trivial
  | some p =>
    obtain ⟨nd, X⟩ := p
    dsimp only
    cases e : Nat.beq nd ones
    · rw [cond_false]; trivial
    · rw [cond_true, force_eq]
      have := hM i nd X g
      rw [Nat.eq_of_beq_eq_true e] at this
      exact decode_ok h hc this σ hin

end

theorem sameTop_sound {kb : Bool} {f g : Fn} {F G : Prep} (hf : prep f = some F) (hg : prep g = some G) (hn : G.nIn = F.nIn)
    {bits : List Bits} (hb : bits.all (fun s => Nat.ble s.len 64) = true) {Fc : Calls} {xs : List W} {known : Nat → SV}
    (hk : KnownOk (f.nodes Fc.fn xs) F.nIn xs known) {a b : List Atom}
    (e : sameTop kb F G bits known a b (catNat (xs.getD · 0) (bits.map (·.slice))) = true) :
    a.map (·.eval (f.nodes Fc.fn xs)) = b.map (·.eval (g.nodes Fc.fn xs)) := by
  obtain ⟨tf, inf, -, -⟩ := prep_ok hf (total Fc) xs
  obtain ⟨tg, ing, -, -⟩ := prep_ok hg (total Fc) xs
  have hkf := knownIn_ok (k := F.nIn) hb hk inf
  have hkg := knownIn_ok (k := F.nIn) (other := fun _ => .poison) hb (fun _ _ _ => trivial) (fun i hi => ing i (hn ▸ hi))
  have ef := topEv_ok (kb := kb) (k := F.nIn) (xs := xs) tf hkf depth
  have eg := topEv_ok (kb := kb) (k := F.nIn) (xs := xs) tg hkg depth
  unfold sameTop at e
  obtain ⟨l1, s1⟩ := topAll_ok ef a .nil (Bld.init F.nIn)
  have la := topAll_length (ev := topEv kb F (knownIn F.nIn bits (catNat (xs.getD · 0) (bits.map (·.slice))) known) depth) a
    (.nil, Bld.init F.nIn)
  generalize topAll (topEv kb F _ depth) a (.nil, Bld.init F.nIn) = p at l1 s1 e la
  obtain ⟨x, e1, B1⟩ := p
  dsimp only at e
  obtain ⟨l2, s2⟩ := topAll_ok eg b .nil B1
  have lb := topAll_length (ev := topEv kb G (knownIn F.nIn bits (catNat (xs.getD · 0) (bits.map (·.slice))) fun _ => .poison)
    depth) b (.nil, B1)
  generalize topAll (topEv kb G _ depth) b (.nil, B1) = p at l2 s2 e lb
  obtain ⟨y, e2, B2⟩ := p
  dsimp only at e
  split at e
  · cases e
  rename_i xa B3 h3
  split at e
  · cases e
  rename_i ya B4 h4
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨fin, xy⟩ := e
  obtain ⟨l3, len3, _⟩ := toAtoms_sound h3
  obtain ⟨l4, len4, _⟩ := toAtoms_sound h4
  have base : B4.base = F.nIn := l4.1.trans (l3.1.trans (l2.1.trans l1.1))
  have hb4 := finish_holds (F := Fc) fin [] xs
  rw [base] at hb4
  have hin : ∀ m, m < F.nIn → Fn.nodes Fc.fn ⟨F.nIn, B4.body, []⟩ xs m = xs.getD m 0 := fun m hm =>
    Fn.nodes_in _ ⟨F.nIn, B4.body, []⟩ xs m hm
  have h3' := hb4.mono l4
  have v1 := (s1 _ ((h3'.mono l3).mono l2) hin (fun _ _ k => by simp at k)).1
  have v2 := (s2 _ (h3'.mono l3) hin (fun _ _ k => by simp at k)).1
  have a1 := toAtoms_vals h3 h3' (by rw [List.length_map]; exact la) v1
  have a2 := toAtoms_vals h4 hb4 (by rw [List.length_map]; exact lb) v2
  show a.map (·.eval (f.nodes (total Fc).fn xs)) = b.map (·.eval (g.nodes (total Fc).fn xs))
  rw [← a1, ← a2, xy]

/-- STATUS: the results numbered in `outs` of two functions that `sameLanes` accepts agree on all inputs. -/
theorem sameLanes_sound {kb : Bool} {K : Nat} {f g : Fn} {F G : Prep} (hf : prep f = some F) (hg : prep g = some G)
    {bits : List Bits} {outs : List Nat} (e : sameLanes kb K F G bits outs = true) (Fc : Calls) (xs : List W) :
    ∀ j ∈ outs, (f.eval Fc xs).getD j 0 = (g.eval Fc xs).getD j 0 := by
  obtain ⟨ht, hi, -, ho⟩ := prep_ok hf Fc xs
  obtain ⟨-, -, -, hog⟩ := prep_ok hg Fc xs
  unfold sameLanes at e
  simp only [Bool.and_eq_true] at e
  obtain ⟨⟨hn, hb'⟩, ha⟩ := e
  have hn : G.nIn = F.nIn := (Nat.eq_of_beq_eq_true hn).symm
  have hb : bits.all (fun s => Nat.ble s.len 64) = true := List.all_eq_true.2 fun s hs => by
    have := List.all_eq_true.1 hb' s hs; simp only [Bool.and_eq_true] at this; exact this.1
  generalize hc : catNat (xs.getD · 0) (bits.map (·.slice)) = c
  have cl : c < 2 ^ bitsLen bits := hc ▸ catNat_lt _ bits
  have h := Shape.of_ok K (2 ^ bitsLen bits)
  have hv : ((Trie.ofList (List.range (2 ^ bitsLen bits))).get c).getD 0 = catNat (xs.getD · 0) (bits.map (·.slice)) := by
    rw [Trie.get_ofList, List.getElem?_range cl, hc]; rfl
  have hev := evL_ok h cl hv hb ht hi depth
  obtain ⟨hM, -⟩ := allL_ok hev (outs.map F.out) .nil (fun _ _ _ k => by simp at k)
  have k := allBelow_spec ha c cl
  have k' : sameTop kb F G bits (knownAt (Shape.of K (2 ^ bitsLen bits)) F.nIn
      (allL (evL (Shape.of K (2 ^ bitsLen bits)) F bits (Trie.ofList (List.range (2 ^ bitsLen bits))) depth)
        (outs.map F.out) .nil).2 c) (outs.map F.out) (outs.map G.out) (catNat (xs.getD · 0) (bits.map (·.slice))) = true := by
    rw [hc]; exact k
  have s := sameTop_sound hf hg hn hb (knownAt_ok h cl hM) k'
  intro j hj
  rw [List.map_map, List.map_map] at s
  have := List.map_inj_left.1 s j hj
  simp only [Function.comp, ho, hog] at this
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
  have c0 : ∀ τ : Nat → W, Atom.eval τ (.c 0) = 0 := fun _ => rfl
  cases a : f.outs[j]? <;> cases b : g.outs[j]? <;> simp_all

/-- STATUS: two word functions that agree in every case of the listed input bits (check `sameByLanes`) are equal. -/
theorem sameByLanes_sound {kb : Bool} {f g : Fn} {groups : List (List Bits × List Nat)} (e : sameByLanes kb f g groups = true)
    (F : Calls) (x : List W) : f.eval F x = g.eval F x := by
  unfold sameByLanes at e
  simp only [Bool.and_eq_true, beq_eq, decide_eq_true_eq] at e
  apply List.ext_getElem (by simp [Fn.eval, e.1.1])
  intro j h1 h2
  obtain ⟨p, hp, hj⟩ := List.any_eq_true.1 (allBelow_spec e.1.2 j (by simpa [Fn.eval] using h1))
  have e2 := e.2
  split at e2
  case h_2 => cases e2
  rename_i F' G' hf hg
  have := sameLanes_sound hf hg (List.all_eq_true.1 e2 p hp) F x j (by simpa using hj)
  simpa [List.getD, h1, h2] using this

end NistP.Word.Lanes
