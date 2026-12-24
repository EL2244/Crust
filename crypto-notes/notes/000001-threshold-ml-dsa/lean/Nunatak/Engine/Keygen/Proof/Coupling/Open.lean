import Nunatak.Engine.Keygen.Proof.Coupling.Deal
import Nunatak.Engine.Keygen.Proof.Coupling.RecordsKey
/-! # Rounds 5 to 9 in both games

In the simulator's game the honest parties open their own parts of the piece that the corrupt party lacks; in the ideal game
they open the parts that the ideal key gives. These are equal once the pieces sum to the key (`Late`). A value from the
corrupt party that differs from the other honest party's would meet its keyed hash, which `Forged` marks. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}
  {x : ℕ → Ctx G} {E : Env G} {T T₀ : Table G κ Yb} {N : Party → ModPair} {i : Party} {st st' : PState G κ}
  {val val' : Party → Plain G} {ext : Over}

theorem succ_facts (i : Party) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
    third i (i + 1) = i + 2 ∧ third i (i + 2) = i + 1 ∧ third (i + 1) i = i + 2 ∧ third (i + 2) i = i + 1 := by
  revert i; decide
theorem third_ne_left {i j : Party} (h : j ≠ i) : third i j ≠ i ∧ third j i ≠ i := by revert i j; decide
theorem hash_pair {i c : Party} (hi : i ≠ c) (h : i ≠ third i c + 1) : third i c + 1 = c := by revert i c; decide
theorem mem_others (st : PState G κ) {j : Party} (h : j ∈ st.others) : j ≠ st.me := by simpa [PState.others] using h
theorem tOf_add (A : Mat) (s s' : ModPair) : tOf A (s + s') = tOf A s + tOf A s' := by
  simp only [tOf, Prod.fst_add, Prod.snd_add, app_add]; abel

theorem Twin.got_late (t : Twin F c expandA x E N T i st val st' val') (hi : i ≠ c) {ρ : ℕ} (hρ : 5 ≤ ρ) {j : Party}
    (hj : j ≠ i) : st'.got ρ j = st.got ρ j ∧ (j = third i c → ∀ b, st.got ρ j = some b →
      Opened F c expandA (x E.k) T E.k E.s E.a N j i b) := by
  by_cases hc : j = c
  · exact ⟨t.got_c hc ρ, fun e => absurd (hc.symm.trans e).symm (third_ne hi).2.1⟩
  rcases t.got_h (eq_third hi hj hc).symm ρ with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e, e']
  · exact ⟨rfl, fun _ _ h => by cases h⟩
  · obtain ⟨rfl, ho⟩ := hb.late hρ
    exact ⟨rfl, fun _ _ h => by cases h; exact ho⟩
theorem rhoSent_eq (st : PState G κ) (j : Party) :
    A.rhoSent st j = (st.got (if st.roles.symm j = 0 then 6 else 5) j).bind rhoIn := by
  unfold A.rhoSent; rcases st.got _ j with _ | b
  · rfl
  · cases b <;> rfl
theorem tSent_eq (st : PState G κ) (j : Party) :
    A.tSent st j = (st.got (if st.roles.symm j = 0 then 6 else 7) j).bind tIn := by
  unfold A.tSent; rcases st.got _ j with _ | b
  · rfl
  · cases b <;> rfl

variable (F c x E) in
/-- The ideal game gives the missing piece's part of `ρ` as the record of the simulator's game holds it. -/
structure Fixed (ext : Over) : Prop where
  rho : (ext c).map (·.1) = some E.v.rho
  other : ∀ p, p ≠ c → ext p = none
theorem Twin.rho (t : Twin F c expandA x E N T i st val st' val') (fx : Fixed c E ext) {p : Party} (hp : p ≠ i) :
    A.rhoPiece val (fun _ => none) p = ((x E.k).val F c E.v p).rho ∧ A.rhoPiece val' ext p = ((x E.k).val F c E.v p).rho := by
  refine ⟨by rw [← t.vals p hp]; rfl, ?_⟩
  unfold A.rhoPiece
  by_cases h : p = c
  · have := fx.rho; subst h
    rcases e : ext p with _ | o <;> rw [e] at this <;> simp_all [Ctx.val]
  · rw [fx.other p h, t.vals' p hp]; simp [Ctx.val, h]

variable (F c expandA x E N i) in
/-- Both honest parties hold the named pieces and the missing piece, which sum to the ideal key, and the ideal game gives the
missing piece's part of `t`. -/
structure Late (ext : Over) (st : PState G κ) (val : Party → Plain G) (st' : PState G κ) (val' : Party → Plain G) : Prop where
  piece : ∀ p, p ≠ i → A.piece st val p = some (update N c ((x E.k).hidden F c E.v) p)
  piece' : ∀ p, p ≠ i → A.piece st' val' p = some (update N c ((x E.k).hidden F c E.v') p)
  t : (ext c).map (·.2) = some (tOf (expandA E.a.1) ((x E.k).hidden F c E.v))
  sum : (x E.k).hidden F c E.v + N (c + 1) + N (c + 2) = (modq E.a.2.1, modq E.a.2.2)
theorem piece_congr {s s' : PState G κ} (h1 : s'.me = s.me) (h2 : s'.roles = s.roles) (h : ∀ ρ ≤ 3, ∀ j, s'.got ρ j = s.got ρ j)
    (val : Party → Plain G) (p : Party) : A.piece s' val p = A.piece s val p := by
  have e2 : s'.got 2 = s.got 2 := funext (h 2 (by omega))
  have e3 : s'.got 3 = s.got 3 := funext (h 3 le_rfl)
  unfold A.piece A.pieceCAt A.dTwoAtE₁ A.dOneAtE₂ A.dealtTwoAtE₂ A.dOneAtE₁ A.at' PState.letter PState.role PState.lacker
  rw [h1, h2, e2, e3]
theorem Late.of_got {s s' : PState G κ} (L : Late F c expandA x E N i ext st val st' val')
    (t : Twin F c expandA x E N T i st val st' val') (t' : Twin F c expandA x E N T i s val s' val')
    (h : ∀ ρ ≤ 3, ∀ j, s.got ρ j = st.got ρ j ∧ s'.got ρ j = st'.got ρ j) : Late F c expandA x E N i ext s val s' val' :=
  ⟨fun p hp => (piece_congr (t'.me.trans t.me.symm) (t'.loc.roles.trans t.loc.roles.symm) (fun ρ a j => (h ρ a j).1) _ p).trans
    (L.piece p hp), fun p hp => (piece_congr (t'.me'.trans t.me'.symm) (t'.loc'.roles.trans t.loc'.roles.symm)
    (fun ρ a j => (h ρ a j).2) _ p).trans (L.piece' p hp), L.t, L.sum⟩
theorem Late.tPiece (L : Late F c expandA x E N i ext st val st' val') (fx : Fixed c E ext) {p : Party} (hp : p ≠ i) :
    A.tPiece st val (fun _ => none) (expandA E.a.1) p = some (tOf (expandA E.a.1) (update N c ((x E.k).hidden F c E.v) p)) ∧
    A.tPiece st' val' ext (expandA E.a.1) p = some (tOf (expandA E.a.1) (update N c ((x E.k).hidden F c E.v) p)) := by
  refine ⟨by rw [A.tPiece, L.piece p hp]; rfl, ?_⟩
  unfold A.tPiece
  by_cases h : p = c
  · have := L.t; subst h
    rcases e : ext p with _ | o <;> rw [e] at this <;> simp_all
  · rw [fx.other p h, L.piece' p hp]; simp [h]

variable [Fintype Yb] [Nonempty Yb] (hE : 2 ^ 16 < Fintype.card G.E) (S : Side F c x E i)
  (t : Twin F c expandA x E N T i st val st' val') (fx : Fixed c E ext)
include hE S t fx

theorem JO.rhoOpening {j : Party} (hj : j ≠ i) :
    JO F c x E T₀ (Couple.lift (A.rhoOpening st val (fun _ => none) j)) (Couple.lift (A.rhoOpening st' val' ext j))
      fun r r' U => r = r' ∧ (j = third i c → if i = j + 1 then r = ((x E.k).known F c j).rho
        else U (.macRho E.k E.s (PState.openIdx j 0) ((x E.k).known F c j).rho) = some r) := by
  have hk : j = third i c → ((x E.k).val F c E.v j).rho = ((x E.k).known F c j).rho := fun e => by
    simp [Ctx.val, e, (third_ne S.ne).2.1, plainOf]
  refine JO.lift ?_ fun _ _ _ _ e h => ⟨h.1, fun e' => by have := h.2 e'; split_ifs at *; exacts [this, e _ _ this]⟩
  unfold A.rhoOpening; rw [(t.rho fx hj).1, (t.rho fx hj).2, t.me, t.me']
  split_ifs with h
  · exact J.pure fun _ _ => ⟨rfl, hk⟩
  · exact (J.macRho hE ..).mono fun _ _ _ _ h' => ⟨h'.1, fun e => hk e ▸ h'.2 (by subst e; exact hash_pair S.ne h)⟩

theorem JO.tOpening (L : Late F c expandA x E N i ext st val st' val') {j : Party} (hj : j ≠ i) :
    JO F c x E T₀ (A.tOpening st val (fun _ => none) (expandA E.a.1) j) (A.tOpening st' val' ext (expandA E.a.1) j)
      fun r r' U => r = r' ∧ (j = third i c → if i = j + 1 then r = .inl (tOf (expandA E.a.1) (N j))
        else ∃ m, r = .inr m ∧ U (.macT E.k E.s (PState.openIdx j 1) (tOf (expandA E.a.1) (N j))) = some m) := by
  have hk : j = third i c → update N c ((x E.k).hidden F c E.v) j = N j := fun e =>
    update_of_ne (e ▸ (third_ne S.ne).2.1) _ _
  unfold A.tOpening; rw [(L.tPiece fx hj).1, (L.tPiece fx hj).2, t.me, t.me']
  refine (JO.opt_eq rfl).bind fun y _ _ _ ⟨e, e'⟩ => ?_
  subst e; cases e'
  split_ifs with h
  · exact JO.pure fun _ _ => ⟨rfl, fun e => by rw [hk e]⟩
  · refine JO.map (JO.lift ((J.macT hE ..).mono fun m _ _ _ h' => ⟨by rw [h'.1], fun e =>
      ⟨m, rfl, hk e ▸ h'.2 (by subst e; exact hash_pair S.ne h)⟩⟩) ?_) ?_
    · exact fun _ _ _ _ e h => ⟨h.1, fun e' => by obtain ⟨m, h1, h2⟩ := h.2 e'; exact ⟨m, h1, e _ _ h2⟩⟩
    · exact fun _ _ _ _ e h => ⟨h.1, fun e' => by obtain ⟨m, h1, h2⟩ := h.2 e'; exact ⟨m, h1, e _ _ h2⟩⟩

theorem JO.rhoNow (eT : Extends T T₀) : JO F c x E T₀ (A.rhoNow st val (fun _ => none)) (A.rhoNow st' val' ext)
    fun r r' _ => r = E.a.1 ∧ r' = E.a.1 := by
  obtain ⟨n1, n2, -⟩ := succ_facts i
  have g1 := t.got_late S.ne (ρ := if (x E.k).roles.symm (i + 1) = 0 then 6 else 5) (by split_ifs <;> omega) n1
  have g2 := t.got_late S.ne (ρ := if (x E.k).roles.symm (i + 2) = 0 then 6 else 5) (by split_ifs <;> omega) n2
  refine JO.with_match fun m => ?_
  unfold A.rhoNow
  rw [rhoSent_eq, rhoSent_eq, rhoSent_eq, rhoSent_eq, t.me, t.me', t.loc.roles, t.loc'.roles, g1.1, g2.1,
    (t.rho fx n1).1, (t.rho fx n1).2, (t.rho fx n2).1, (t.rho fx n2).2]
  refine (JO.opt_eq rfl).bind fun v _ _ e₁ ⟨e, hv⟩ => ?_
  subst e
  refine (JO.opt_eq rfl).bind fun h _ T₂ e₂ ⟨e, hh⟩ => ?_
  subst e
  obtain ⟨b₁, hb₁, hv₁⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨b₂, hb₂, hh₁⟩ := Option.bind_eq_some_iff.1 hh
  refine JO.bind (Q := fun m m' _ => m = m' ∧ (h = m → v = ((x E.k).known F c i).rho))
    ((JO.lift (J.macRho hE ..) fun _ _ _ _ e h => ⟨h.1, fun e' => e _ _ (h.2 e')⟩).mono' fun m _ U _ e₃ _ d h' =>
      ⟨h'.1, fun e => ?_⟩) fun _ _ _ _ ⟨e, hk⟩ => ?_
  · rcases honest_cases S.ne with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · simpa using (g1.2 (by rw [h3]; exact (succ_facts c).2.2.1) _ hb₁).1 v hv₁
    · have := (g2.2 (by rw [h3]; exact (succ_facts c).2.2.2.2.2.1) _ hb₂).1 h hh₁
      rw [if_neg (by clear * -; revert c; decide)] at this
      by_contra hne
      exact d (Or.inr (Or.inl ⟨_, _, _, _, _, m, hne, h'.2 (succ_facts c).2.2.2.2.1,
        e ▸ e₃ _ _ (e₂ _ _ (e₁ _ _ (eT _ _ this)))⟩))
  subst e
  refine (JO.check Iff.rfl).bind fun _ _ _ _ e => JO.pure fun _ _ => ?_
  rw [hk e, and_self]
  have := m.rho
  rcases honest_cases S.ne with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨-, -, a, b, -⟩ := succ_facts c
    rw [a, b, Ctx.val, Ctx.val, if_neg (succ_ne c).2.1, if_pos rfl, this, Honest.xor_comm, ← Honest.xor_assoc,
      Honest.xor_assoc _ (Ctx.known F c (x E.k) (c + 2)).rho, Honest.xor_comm (Ctx.known F c (x E.k) (c + 2)).rho,
      ← Honest.xor_assoc]
    show xor (xor (xor (xor _ _) _) (Ctx.known F c (x E.k) (c + 2)).rho) (Ctx.known F c (x E.k) (c + 2)).rho = _
    rw [xor_xor, xor_xor]
  · obtain ⟨-, -, -, -, a, b, -⟩ := succ_facts c
    rw [a, b, Ctx.val, Ctx.val, if_neg (succ_ne c).1, if_pos rfl, this, Honest.xor_comm (Ctx.known F c (x E.k) (c + 2)).rho,
      xor_xor]
    exact xor_xor _ _

theorem JO.tNow (L : Late F c expandA x E N i ext st val st' val') (eT : Extends T T₀) :
    JO F c x E T₀ (A.tNow st val (fun _ => none) (expandA E.a.1)) (A.tNow st' val' ext (expandA E.a.1))
    fun r r' _ => r = image (expandA E.a.1) E.a.2 ∧ r' = image (expandA E.a.1) E.a.2 := by
  obtain ⟨n1, n2, -⟩ := succ_facts i
  have g1 := t.got_late S.ne (ρ := if (x E.k).roles.symm (i + 1) = 0 then 6 else 7) (by split_ifs <;> omega) n1
  have g2 := t.got_late S.ne (ρ := if (x E.k).roles.symm (i + 2) = 0 then 6 else 7) (by split_ifs <;> omega) n2
  unfold A.tNow
  rw [tSent_eq, tSent_eq, tSent_eq, tSent_eq, t.me, t.me', t.loc.roles, t.loc'.roles, g1.1, g2.1,
    (L.tPiece fx n1).1, (L.tPiece fx n1).2, (L.tPiece fx n2).1, (L.tPiece fx n2).2]
  refine (JO.opt_eq rfl).bind fun v _ _ e₁ ⟨e, hv⟩ => ?_
  subst e
  refine (JO.opt_eq rfl).bind fun h _ T₂ e₂ ⟨e, hh⟩ => ?_
  subst e
  refine (JO.opt_eq rfl).bind fun v' _ _ e₃ ⟨e, hv'⟩ => ?_
  subst e
  refine (JO.opt_eq rfl).bind fun h' _ T₂ e₄ ⟨e, hh'⟩ => ?_
  subst e
  obtain rfl := Sum.getLeft?_eq_some_iff.1 hv'
  obtain rfl := Sum.getRight?_eq_some_iff.1 hh'
  obtain ⟨b₁, hb₁, hv₁⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨b₂, hb₂, hh₁⟩ := Option.bind_eq_some_iff.1 hh
  refine JO.bind (Q := fun m m' _ => m = m' ∧ (h' = m → v' = tOf (expandA E.a.1) (N i)))
    ((JO.lift (J.macT hE ..) fun _ _ _ _ e h => ⟨h.1, fun e' => e _ _ (h.2 e')⟩).mono' fun m _ U _ e₅ _ d hm =>
      ⟨hm.1, fun e => ?_⟩) fun _ _ _ _ ⟨e, hk⟩ => ?_
  · rcases honest_cases S.ne with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · simpa using (g1.2 (by rw [h3]; exact (succ_facts c).2.2.1) _ hb₁).2 _ hv₁
    · have := (g2.2 (by rw [h3]; exact (succ_facts c).2.2.2.2.2.1) _ hb₂).2 _ hh₁
      rw [if_neg (by clear * -; revert c; decide)] at this
      obtain ⟨m', h1, this⟩ := this
      cases h1
      by_contra hne
      exact d (Or.inr (Or.inr ⟨_, _, _, _, _, m, hne, hm.2 (succ_facts c).2.2.2.2.1,
        e ▸ e₅ _ _ (e₄ _ _ (e₃ _ _ (e₂ _ _ (e₁ _ _ (eT _ _ this)))))⟩))
  subst e
  refine (JO.check Iff.rfl).bind fun _ _ _ _ e => (JO.opt_eq rfl).bind fun _ _ _ _ ⟨e1, e2⟩ => ?_
  subst e1; cases e2
  refine (JO.opt_eq rfl).bind fun _ _ _ _ ⟨e1, e2⟩ => JO.pure fun _ _ => ?_
  subst e1; cases e2
  rw [hk e, and_self, ← tOf_add, ← tOf_add]
  show _ = tOf _ (modq E.a.2.1, modq E.a.2.2)
  rw [← L.sum]
  congr 1
  rcases honest_cases S.ne with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨-, -, a, b, -⟩ := succ_facts c
    rw [a, b, update_self, update_of_ne (succ_ne c).2.1]; abel
  · obtain ⟨-, -, -, -, a, b, -⟩ := succ_facts c
    rw [a, b, update_self, update_of_ne (succ_ne c).1]; abel

omit fx in
theorem JO.echoTo (L : Late F c expandA x E N i ext st val st' val') (ρ : Rho) (y : Vec 6 Fq) {a b : Party}
    (h : third a b ≠ i) : JO F c x E T₀ (A.echoTo st val ρ y a b) (A.echoTo st' val' ρ y a b) fun e e' _ => e = e' := by
  unfold A.echoTo; rw [L.piece _ h, L.piece' _ h, t.loc.sid, t.loc'.sid]
  refine (JO.opt (Q := fun p p' => p = update N c ((x E.k).hidden F c E.v) (third a b) ∧
    p' = update N c ((x E.k).hidden F c E.v') (third a b)) (.some ⟨rfl, rfl⟩)).bind fun _ _ _ _ ⟨⟨e, e'⟩, _⟩ => ?_
  subst e e'
  by_cases hc : third a b = c
  · rw [hc, update_self, update_self]
    exact JO.lift' ((J.digest_hid (.echo a E.s ρ y)).mono fun _ _ _ _ h => h.1)
  · rw [update_of_ne hc, update_of_ne hc]; exact JO.lift' (J.digest_pub hE hc ..)
omit fx in
theorem JO.pieceHashOf (L : Late F c expandA x E N i ext st val st' val') {j : Party} (h : j ≠ i) :
    JO F c x E T₀ (A.pieceHashOf st val j) (A.pieceHashOf st' val' j) fun e e' _ => e = e' := by
  unfold A.pieceHashOf; rw [L.piece _ h, L.piece' _ h]
  refine (JO.opt (Q := fun p p' => p = update N c ((x E.k).hidden F c E.v) j ∧
    p' = update N c ((x E.k).hidden F c E.v') j) (.some ⟨rfl, rfl⟩)).bind fun _ _ _ _ ⟨⟨e, e'⟩, _⟩ => ?_
  subst e e'
  by_cases hc : j = c
  · rw [hc, update_self, update_self]
    exact JO.lift' ((J.digest_hid .hash).mono fun _ _ _ _ h => h.1)
  · rw [update_of_ne hc, update_of_ne hc]; exact JO.lift' (J.digest_pub hE hc ..)

end Nunatak.Engine.Keygen.Couple
