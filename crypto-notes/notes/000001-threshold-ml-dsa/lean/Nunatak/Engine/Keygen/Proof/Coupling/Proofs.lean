import Nunatak.Engine.Keygen.Proof.Coupling.Judge
/-! # The three proofs in both games

A proof of the corrupt party reads public values alone, so both games make the same calls. In a proof of an honest party
the digests and coins are those that the coupling was chosen for, and the levels and finals are the values of `World`. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb]
variable {F : Str32 → Name → Yb × KRec G} {c : Party} {x : ℕ → Ctx G} {E : Env G} {T₀ : Table G κ Yb}

theorem first_or_second (y : Ctx G) {q : Fin 3} (hq : y.roles q ≠ c) (h2 : y.lacker (PState.secondPair q) ≠ c) :
    y.lacker (PState.firstPair q) = c := by
  obtain ⟨a, rfl⟩ := y.roles.surjective c
  simp only [Ctx.lacker, ne_eq, EmbeddingLike.apply_eq_iff_eq] at *; revert q a; decide

theorem alive_reads {T T' : Table G κ Yb} (i : Inv F c x E T T') (d : ¬ DeadT F c x T) {q : Fin 3}
    (hq : (x E.k).roles q ≠ c) (hs : E.s = (x E.k).sid ((x E.k).roles q)) :
    ∃ U, Extends T U ∧ (x E.k).ReadsAt F c U E.k E.s E.v q := by
  obtain ⟨U, e, r⟩ := not_not.1 (not_or.1 d).1
  exact ⟨U, e, hs ▸ (r E.k q).1 hq E.v (hs ▸ e _ _ i.2.left)⟩

/-- A party's roles and name are those of the run. -/
structure Loc (y : Ctx G) (s : Str64) (st : PState G κ) : Prop where
  roles : st.roles = y.roles
  sid : st.sid = s
theorem Loc.lacker {y : Ctx G} {s : Str64} {st : PState G κ} (l : Loc y s st) (K : Piece) : st.lacker K = y.lacker K := by
  rw [PState.lacker, l.roles]; rfl

variable (hE : 2 ^ 16 < Fintype.card G.E)
include hE

/-! ## Calls on equal inputs -/

theorem J.chain (s : Str64) (h : List (ChainItem G)) : J F c x E T₀ (bask (.chain s h)) (bask (.chain s h))
    fun a b T => a = b ∧ T (.pub (.chain s h)) = some a :=
  J.call ((JT.shared hE (z := .pub (.chain s h)) trivial).mono fun _ _ _ _ _ _ _ ⟨e, w, h1, h2⟩ => ⟨e, h2 ▸ h1⟩)
theorem J.digest_pub {p : Party} (hp : p ≠ c) (n : KName) (h : HashIn G) :
    J F c x E T₀ (bask (.digest p n h)) (bask (.digest p n h)) fun a b _ => a = b := by
  refine J.call ?_
  simp only [resolve, if_neg hp]
  cases n with
  | lab l => exact (JT.shared hE (z := .pub (.digest _ h)) trivial).mono fun _ _ _ _ _ _ _ h => h.1
  | derived q δ =>
    refine (JT.shared hE (z := .pub (.salt _ δ)) trivial).bind fun σ σ' _ _ ⟨e, _⟩ => ?_
    subst e
    exact (JT.shared hE (z := .pub (.digest σ h)) trivial).mono fun _ _ _ _ _ _ _ h => h.1
theorem J.mark (p : Party) (q : Fin 3) (δ : Str64) :
    J F c x E T₀ (bask (.mark p q δ)) (bask (.mark p q δ)) fun _ _ _ => True := by
  refine J.call ?_
  simp only [resolve]
  split_ifs
  · exact JT.mark (z := .salt ..) (z' := .salt ..) trivial trivial
  · rw [← bind_pure_comp]
    exact (JT.shared hE (z := .pub (.salt _ δ)) trivial).bind fun _ _ _ _ _ => JT.pure fun _ _ _ => trivial
theorem J.macRho (p : Party) (j : Fin 6) (y : Rho) : J F c x E T₀ (bask (.macRho p j y)) (bask (.macRho p j y))
    fun a b T => a = b ∧ (p = c → T (.macRho E.k E.s j y) = some a) := by
  refine J.call ?_
  simp only [resolve]
  split_ifs with h
  · exact (JT.shared hE (z := .macRho ..) trivial).mono fun _ _ _ _ _ _ _ ⟨e, w, h1, h2⟩ => ⟨e, fun _ => h2 ▸ h1⟩
  · exact (JT.shared hE (z := .pub (.macRho _ y)) trivial).mono fun _ _ _ _ _ _ _ e => ⟨e.1, fun e => absurd e h⟩
theorem J.macT (p : Party) (j : Fin 6) (y : Vec 6 Fq) : J F c x E T₀ (bask (.macT p j y)) (bask (.macT p j y))
    fun a b T => a = b ∧ (p = c → T (.macT E.k E.s j y) = some a) := by
  refine J.call ?_
  simp only [resolve]
  split_ifs with h
  · exact (JT.shared hE (z := .macT ..) trivial).mono fun _ _ _ _ _ _ _ ⟨e, w, h1, h2⟩ => ⟨e, fun _ => h2 ▸ h1⟩
  · exact (JT.shared hE (z := .pub (.macT _ y)) trivial).mono fun _ _ _ _ _ _ _ e => ⟨e.1, fun e => absurd e h⟩
omit hE in
theorem J.digest_hid (i : Idx) :
    J F c x E T₀ (bask (.digest c ((x E.k).name i) ((x E.k).input F c E.s E.v i)))
      (bask (.digest c ((x E.k).name i) ((x E.k).input F c E.s E.v' i)))
      fun a b T => a = b ∧ T (.dig E.k E.s ((x E.k).name i) ((x E.k).input F c E.s E.v i)) = some a := by
  refine J.call ?_
  simp only [resolve, if_true]
  exact JT.dig i

variable {st st' : PState G κ} (l : Loc (x E.k) E.s st) (l' : Loc (x E.k) E.s st')
include l l'

theorem J.saltMark (q : Fin 3) (δ : Str64) : J F c x E T₀ (A.saltMark st q δ) (A.saltMark st' q δ) fun _ _ _ => True := by
  unfold A.saltMark; rw [l.lacker, l'.lacker]
  split_ifs
  · exact J.pure fun _ _ => trivial
  · exact J.mark hE ..
theorem J.coins_eq (g : Fin 6 → Str64) : J F c x E T₀ (A.coinsOf st g) (A.coinsOf st' g) fun a b _ => a = b := by
  unfold A.coinsOf; rw [l.sid, l'.sid]
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  refine (J.chain hE ..).bind fun _ _ _ _ ⟨e, _⟩ => ?_; subst e
  exact J.pure fun _ _ => rfl
theorem J.digests_eq {q : Fin 3} (hq : (x E.k).lacker (PState.secondPair q) ≠ c) (δ : Str64) (stmt : Dealt ⊕ ModPair)
    (lv : Levels G) : J F c x E T₀ (A.digestsOf st q δ stmt lv) (A.digestsOf st' q δ stmt lv) fun a b _ => a = b := by
  unfold A.digestsOf A.dig; rw [l.sid, l'.sid, l.lacker, l'.lacker]
  refine (J.saltMark hE l l' q δ).bind fun _ _ _ _ _ => ?_
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  refine (J.digest_pub hE hq ..).bind fun _ _ _ _ e => ?_; subst e
  exact J.pure fun _ _ => rfl

/-! ## The proof of an honest party -/

/-- Proof `q` has an honest prover, whose name is the run's, and the keys of its salt are those of `x`. -/
structure Honest (F : Str32 → Name → Yb × KRec G) (c : Party) (y : Ctx G) (E : Env G) (q : Fin 3) : Prop where
  prover : y.roles q ≠ c
  sid : E.s = y.sid (y.roles q)
omit hE l l' in
theorem J.alive {α β : Type} {q : Fin 3} (H : Honest F c (x E.k) E q) {p : BProg G α} {p' : BProg G β}
    {Q : α → β → Table G κ Yb → Prop} {Q' : α → β → Prop} (h : J F c x E T₀ p p' Q)
    (i : ∀ a b T T' U, Inv F c x E T T' → Q a b T → Extends T U → (x E.k).ReadsAt F c U E.k E.s E.v q → Q' a b) :
    J F c x E T₀ p p' fun a b _ => Q' a b :=
  h.mono' fun a b T T' _ j d r => by
    obtain ⟨U, e, u⟩ := alive_reads j d H.prover H.sid
    exact i a b T T' U j r e u

variable {q : Fin 3} (H : Honest F c (x E.k) E q)
include H
omit l l' in
theorem J.chain₀ : J F c x E T₀ (bask (.chain E.s [.dg (((x E.k).coins q).g 0)])) (bask (.chain E.s [.dg (((x E.k).coins q).g 0)]))
    fun a b _ => ∃ z, a = (((x E.k).coins q).w, ((x E.k).coins q).pre, z) ∧ b = a :=
  (J.chain hE ..).alive H fun a b T _ U _ ⟨e, h⟩ eU u => ⟨a.2.2, Prod.ext (by rw [u.w, lookChain, eU _ _ h]; rfl)
    (Prod.ext (by rw [u.pre, lookChain, eU _ _ h]; rfl) rfl), e.symm⟩
omit l l' in
theorem J.chainAt (i : Fin 5) :
    J F c x E T₀ (bask (.chain E.s (((x E.k).coins q).chain i))) (bask (.chain E.s (((x E.k).coins q).chain i)))
      fun a b _ => ∃ w p, a = (w, p, ((x E.k).coins q).pts i) ∧ b = a ∧ ¬ Check.IsNode G.nodes (((x E.k).coins q).pts i) :=
  (J.chain hE ..).alive H fun a b T _ U j ⟨e, h⟩ eU u => by
    have : a.2.2 = ((x E.k).coins q).pts i := by rw [u.pts, lookChain, eU _ _ h]; rfl
    exact ⟨a.1, a.2.1, by rw [← this], e.symm, this ▸ j.1.node _ _ _ h⟩
theorem J.coins : J F c x E T₀ (A.coinsOf st ((x E.k).coins q).g) (A.coinsOf st' ((x E.k).coins q).g)
    fun a b _ => a = (weightSeq ((x E.k).coins q).w, ((x E.k).coins q).pts) ∧ b = a ∧
      ¬ Check.IsNode G.nodes (((x E.k).coins q).pts 4) := by
  unfold A.coinsOf; rw [l.sid, l'.sid]
  refine (J.chain₀ hE H).bind fun _ _ _ _ ⟨_, e, e'⟩ => ?_; subst e' e
  refine (J.chainAt hE H 0).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.chainAt hE H 1).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.chainAt hE H 2).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.chainAt hE H 3).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.chainAt hE H 4).bind fun _ _ _ _ ⟨_, _, e, e', n⟩ => ?_; subst e' e
  exact J.pure fun _ _ => ⟨by congr 1; funext i; fin_cases i <;> rfl, rfl, n⟩

variable (hk : (x E.k).lacker (PState.secondPair q) ≠ c →
  E.kf ((x E.k).lacker (PState.secondPair q)) = keysOf ((x E.k).known F c ((x E.k).lacker (PState.secondPair q))))
include hk
theorem J.dig_look (i : Idx) (hi : i = .stmt q ∨ ∃ j, i = .level q j) :
    J F c x E T₀ (A.dig st q ((x E.k).delta q) ((x E.k).input F c E.s E.v i))
      (A.dig st' q ((x E.k).delta q) ((x E.k).input F c E.s E.v' i))
      fun a b T => a = b ∧ ∀ U, Extends T U → (x E.k).ReadsAt F c U E.k E.s E.v q →
        (x E.k).lookDig c U E.k E.s q ((x E.k).input F c E.s E.v i) = some a := by
  unfold A.dig; rw [l.lacker, l'.lacker]
  have hn : (x E.k).name i = saltName q ((x E.k).delta q) := by rcases hi with rfl | ⟨j, rfl⟩ <;> rfl
  by_cases h2 : (x E.k).lacker (PState.secondPair q) = c
  · rw [h2, ← hn]
    exact (J.digest_hid i).mono fun a b T _ ⟨e, h⟩ => ⟨e, fun U eU _ => by
      rw [Ctx.lookDig, look, if_pos h2, ← hn]; exact eU _ _ h⟩
  refine J.with_match fun m => ?_
  have hin : (x E.k).input F c E.s E.v' i = (x E.k).input F c E.s E.v i := by
    obtain ⟨m1, m2, -⟩ := m.second q H.prover (first_or_second _ H.prover h2)
    rcases hi with rfl | ⟨j, rfl⟩
    · rw [Ctx.input, Ctx.input, m1]
    · rw [Ctx.input, Ctx.input, m2]
  rw [hin]
  by_cases h0 : q = 0
  · rw [show saltName q ((x E.k).delta q) = .lab (.salt q) from if_pos h0]
    refine J.call ?_
    simp only [resolve, if_neg h2]
    rw [hk h2]
    exact (JT.shared hE (z := .pub (.digest _ _)) trivial).mono fun a b T _ _ _ _ ⟨e, w, h1, h3⟩ => ⟨e, fun U eU u => by
      rw [Ctx.lookDig, look, if_neg h2, u.salt, if_pos h0, h3]; exact eU _ _ h1⟩
  · rw [show saltName q ((x E.k).delta q) = .derived q ((x E.k).delta q) from if_neg h0]
    refine J.call ?_
    simp only [resolve, if_neg h2]
    rw [hk h2]
    refine (JT.shared hE (z := .pub (.salt _ _)) trivial).bind fun σ σ' T₁ _ ⟨e, w, h1, h3⟩ => ?_
    subst e
    obtain rfl : σ = w := h3
    exact (JT.shared hE (z := .pub (.digest _ _)) trivial).mono fun a b T _ e₁ _ _ ⟨e, w', h1', h3⟩ => ⟨e, fun U eU u => by
      have hs : (x E.k).lookSalt F c U q = some σ := eU _ _ (e₁ _ _ h1)
      rw [Ctx.lookDig, look, if_neg h2, u.salt, if_neg h0, hs, h3]; exact eU _ _ h1'⟩
theorem J.dig_stmt : J F c x E T₀ (A.dig st q ((x E.k).delta q) (.statement E.s q ((x E.k).stmt F c E.v q)))
    (A.dig st' q ((x E.k).delta q) (.statement E.s q ((x E.k).stmt F c E.v' q)))
    fun a b _ => a = ((x E.k).coins q).g 0 ∧ b = ((x E.k).coins q).g 0 :=
  (J.dig_look hE l l' H hk (.stmt q) (Or.inl rfl)).alive H fun a b T _ U _ ⟨e, h⟩ eU u => by
    have : a = ((x E.k).coins q).g 0 := by rw [u.g₀]; exact (congrArg (·.getD 0) (h U eU u)).symm
    exact ⟨this, e ▸ this⟩
theorem J.dig_level (i : Fin 5) {m m' : Vals G} (hm : m = (x E.k).levels F c E.v q i) (hm' : m' = (x E.k).levels F c E.v' q i) :
    J F c x E T₀ (A.dig st q ((x E.k).delta q) (.level E.s q i.succ m)) (A.dig st' q ((x E.k).delta q) (.level E.s q i.succ m'))
    fun a b _ => a = ((x E.k).coins q).g i.succ ∧ b = ((x E.k).coins q).g i.succ := by
  subst hm hm'
  exact (J.dig_look hE l l' H hk (.level q i) (Or.inr ⟨i, rfl⟩)).alive H fun a b T _ U _ ⟨e, h⟩ eU u => by
    have : a = ((x E.k).coins q).g i.succ := by rw [u.g]; exact (congrArg (·.getD 0) (h U eU u)).symm
    exact ⟨this, e ▸ this⟩

theorem J.digests : J F c x E T₀ (A.digestsOf st q ((x E.k).delta q) ((x E.k).stmt F c E.v q) ((x E.k).levels F c E.v q))
    (A.digestsOf st' q ((x E.k).delta q) ((x E.k).stmt F c E.v' q) ((x E.k).levels F c E.v' q))
    fun a b _ => a = ((x E.k).coins q).g ∧ b = ((x E.k).coins q).g := by
  unfold A.digestsOf; rw [l.sid, l'.sid]
  refine (J.saltMark hE l l' q _).bind fun _ _ _ _ _ => ?_
  refine (J.dig_stmt hE l l' H hk).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.dig_level hE l l' H hk 0 rfl rfl).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.dig_level hE l l' H hk 1 rfl rfl).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.dig_level hE l l' H hk 2 rfl rfl).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.dig_level hE l l' H hk 3 rfl rfl).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.dig_level hE l l' H hk 4 rfl rfl).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  exact J.pure fun _ _ => ⟨by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

theorem J.prove {val val' : Party → Plain G} (h1 : A.streamOf st val q = (x E.k).st₁ F c E.v q)
    (h2 : A.pvOf st val q = (x E.k).pv F c E.v q) (h1' : A.streamOf st' val' q = (x E.k).st₁ F c E.v' q)
    (h2' : A.pvOf st' val' q = (x E.k).pv F c E.v' q) :
    J F c x E T₀
      (A.prove st val q ((x E.k).u F c E.v q) ((x E.k).l₁ F c E.v q) ((x E.k).w F c E.v q) ((x E.k).l₂ F c E.v q)
        ((x E.k).delta q) ((x E.k).stmt F c E.v q))
      (A.prove st' val' q ((x E.k).u F c E.v' q) ((x E.k).l₁ F c E.v' q) ((x E.k).w F c E.v' q) ((x E.k).l₂ F c E.v' q)
        ((x E.k).delta q) ((x E.k).stmt F c E.v' q))
      fun a b _ => a = ((x E.k).levels F c E.v q, ((x E.k).coins q).g) ∧ b = ((x E.k).levels F c E.v' q, ((x E.k).coins q).g) := by
  have hl : ∀ w pts (i : Fin 5), (∀ j : Fin 5, j < i → pts j = ((x E.k).coins q).pts j) →
      (x E.k).levelAt F c w q ((x E.k).coins q).w pts i = (x E.k).levels F c w q i := fun w pts i h =>
    levelAt_congr F c _ w q _ h
  have l0 := fun w => hl w 0 0 (by simp)
  have l1 := fun w => hl w ![((x E.k).coins q).pts 0, 0, 0, 0, 0] 1 (by intro j; fin_cases j <;> simp)
  have l2 := fun w => hl w ![((x E.k).coins q).pts 0, ((x E.k).coins q).pts 1, 0, 0, 0] 2 (by intro j; fin_cases j <;> simp)
  have l3 := fun w => hl w ![((x E.k).coins q).pts 0, ((x E.k).coins q).pts 1, ((x E.k).coins q).pts 2, 0, 0] 3
    (by intro j; fin_cases j <;> simp)
  have l4 := fun w => hl w ![((x E.k).coins q).pts 0, ((x E.k).coins q).pts 1, ((x E.k).coins q).pts 2,
    ((x E.k).coins q).pts 3, 0] 4 (by intro j; fin_cases j <;> simp)
  unfold A.prove; rw [l.sid, l'.sid, h1, h2, h1', h2']
  refine (J.saltMark hE l l' q _).bind fun _ _ _ _ _ => ?_
  refine (J.dig_stmt hE l l' H hk).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.chain₀ hE H).bind fun _ _ _ _ ⟨_, e, e'⟩ => ?_; subst e' e
  refine (J.dig_level hE l l' H hk 0 (l0 _) (l0 _)).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.chainAt hE H 0).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.dig_level hE l l' H hk 1 (l1 _) (l1 _)).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.chainAt hE H 1).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.dig_level hE l l' H hk 2 (l2 _) (l2 _)).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.chainAt hE H 2).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.dig_level hE l l' H hk 3 (l3 _) (l3 _)).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.chainAt hE H 3).bind fun _ _ _ _ ⟨_, _, e, e', _⟩ => ?_; subst e' e
  refine (J.dig_level hE l l' H hk 4 (l4 _) (l4 _)).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine J.pure fun _ _ => ⟨Prod.ext (funext fun i => ?_) (funext fun i => ?_), Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩
  · fin_cases i; exacts [l0 _, l1 _, l2 _, l3 _, l4 _]
  · fin_cases i <;> rfl
  · fin_cases i; exacts [l0 _, l1 _, l2 _, l3 _, l4 _]
  · fin_cases i <;> rfl

theorem J.final₂ {val val' : Party → Plain G} (h2 : A.pvOf st val q = (x E.k).pv F c E.v q)
    (h2' : A.pvOf st' val' q = (x E.k).pv F c E.v' q) (hc : (x E.k).lacker (PState.secondPair q) = c) :
    J F c x E T₀
      (A.final₂ st val q ((x E.k).w F c E.v q) ((x E.k).l₂ F c E.v q) ((x E.k).delta q) ((x E.k).stmt F c E.v q)
        ((x E.k).levels F c E.v q))
      (A.final₂ st' val' q ((x E.k).w F c E.v' q) ((x E.k).l₂ F c E.v' q) ((x E.k).delta q) ((x E.k).stmt F c E.v' q)
        ((x E.k).levels F c E.v' q))
      fun a b _ => a = b := by
  refine J.with_match fun m => ?_
  unfold A.final₂; rw [h2, h2']
  refine (J.digests hE l l' H hk).bind fun _ _ _ _ ⟨e, e'⟩ => ?_; subst e e'
  refine (J.coins hE l l' H).bind fun _ _ _ _ ⟨e, e', n⟩ => ?_; subst e' e
  exact J.pure fun _ _ => m.first q H.prover hc n
omit hk in
theorem J.final₁ {val val' : Party → Plain G} (h1 : A.streamOf st val q = (x E.k).st₁ F c E.v q)
    (h1' : A.streamOf st' val' q = (x E.k).st₁ F c E.v' q) (hc : (x E.k).lacker (PState.firstPair q) = c) :
    J F c x E T₀ (A.final₁ st val q ((x E.k).u F c E.v q) ((x E.k).l₁ F c E.v q) ((x E.k).coins q).g)
      (A.final₁ st' val' q ((x E.k).u F c E.v' q) ((x E.k).l₁ F c E.v' q) ((x E.k).coins q).g) fun a b _ => a = b := by
  refine J.with_match fun m => ?_
  unfold A.final₁; rw [h1, h1']
  refine (J.coins hE l l' H).bind fun _ _ _ _ ⟨e, e', n⟩ => ?_; subst e' e
  exact J.pure fun _ _ => (m.second q H.prover hc).2.2 n

end Nunatak.Engine.Keygen.Couple
