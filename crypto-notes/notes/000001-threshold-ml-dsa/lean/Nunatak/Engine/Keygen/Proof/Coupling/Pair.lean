import Nunatak.Engine.Keygen.Proof.Coupling.Proofs
/-! # One honest party in both games

`BodyRel` relates a body from one honest party to the other in the two games, and `Twin` the states of an honest party. This
file couples the parts of a step that do not open the key: the digests of the dealing, the finals, the heads, taking a
message and sending messages. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}

theorem cases₀ {r : Roles} {c : Party} (h : r 0 ≠ c) : c = r 1 ∧ third (r 0) c = r 2 ∨ c = r 2 ∧ third (r 0) c = r 1 := by
  obtain ⟨a, rfl⟩ := r.surjective c
  rcases role_cases a with rfl | rfl | rfl
  · exact absurd rfl h
  · exact Or.inl ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
  · exact Or.inr ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
theorem cases₁ {r : Roles} {c : Party} (h : r 1 ≠ c) : c = r 0 ∧ third (r 1) c = r 2 ∨ c = r 2 ∧ third (r 1) c = r 0 := by
  obtain ⟨a, rfl⟩ := r.surjective c
  rcases role_cases a with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
  · exact absurd rfl h
  · exact Or.inr ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
theorem cases₂ {r : Roles} {c : Party} (h : r 2 ≠ c) : c = r 0 ∧ third (r 2) c = r 1 ∨ c = r 1 ∧ third (r 2) c = r 0 := by
  obtain ⟨a, rfl⟩ := r.surjective c
  rcases role_cases a with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
  · exact Or.inr ⟨rfl, (eq_third h (by simp) (by simp)).symm⟩
  · exact absurd rfl h
@[simp] theorem Ctx.lacker_zero (y : Ctx G) : y.lacker 0 = y.roles 2 := rfl
@[simp] theorem Ctx.lacker_one (y : Ctx G) : y.lacker 1 = y.roles 1 := rfl
@[simp] theorem Ctx.lacker_two (y : Ctx G) : y.lacker 2 = y.roles 0 := rfl

/-- The opening of a piece of `ρ` in a body. -/
def rhoIn : Body G → Option Rho | .rho x => some x | .rhoT x _ => some x | _ => none
/-- The opening of a piece of `t` in a body. -/
def tIn : Body G → Option (Vec 6 Fq ⊕ Str32) | .t y => some y | .rhoT _ y => some y | _ => none

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat) (y : Ctx G)

/-- The openings in a body from honest party `j` to honest party `i` are those of piece `i`, whose named piece is `N i`: the
value, or its keyed hash under the honest pair's key. -/
def Opened (T : Table G κ Yb) (k : ℕ) (s : Str64) (a : Rho × Pair) (N : Party → ModPair) (j i : Party) (b : Body G) : Prop :=
  (∀ r, rhoIn b = some r → if j = i + 1 then r = (y.known F c i).rho
    else T (.macRho k s (PState.openIdx i 0) (y.known F c i).rho) = some r) ∧
  ∀ t, tIn b = some t → if j = i + 1 then t = .inl (tOf (expandA a.1) (N i))
    else ∃ m, t = .inr m ∧ T (.macT k s (PState.openIdx i 1) (tOf (expandA a.1) (N i))) = some m

/-- The bodies of round `ρ` from honest party `j` to honest party `i`, in the two games. -/
def BodyRel (T : Table G κ Yb) (k : ℕ) (s : Str64) (v v' : Plain G) (a : Rho × Pair) (N : Party → ModPair) (ρ : ℕ)
    (j i : Party) (b b' : Body G) : Prop :=
  if ρ = 2 then
    if j = y.roles 0 then
      if i = y.roles 1 then b = .digests (y.coins 0).g ∧ b' = .digests (y.coins 0).g
      else b = .dealt (y.o₂ F c v) (y.levels F c v 0) ∧ b' = .dealt (y.o₂ F c v') (y.levels F c v' 0)
    else if i = y.roles 0 then b = .digests (y.coins 1).g ∧ b' = .digests (y.coins 1).g
    else b = .signer (y.delta 1) (y.d₁ F c v) (y.levels F c v 1) ∧ b' = .signer (y.delta 1) (y.d₁ F c v') (y.levels F c v' 1)
  else if ρ = 3 ∧ j = y.roles 2 then
    if i = y.roles 0 then ∃ f, b = .digestsFinal (y.coins 2).g f ∧ b' = .digestsFinal (y.coins 2).g f
    else ∃ f, b = .signerFinal (y.delta 2) (y.d₂ F c v) (y.levels F c v 2) f ∧
      b' = .signerFinal (y.delta 2) (y.d₂ F c v') (y.levels F c v' 2) f
  else b = b' ∧ (5 ≤ ρ → Opened F c expandA y T k s a N j i b)

variable {F c expandA y} {T U : Table G κ Yb} {k : ℕ} {s : Str64} {v v' : Plain G} {a : Rho × Pair} {N : Party → ModPair}
  {ρ : ℕ} {j i : Party} {b b' : Body G}
theorem Opened.mono (h : Opened F c expandA y T k s a N j i b) (e : Extends T U) : Opened F c expandA y U k s a N j i b := by
  refine ⟨fun r hr => ?_, fun t ht => ?_⟩
  · have := h.1 r hr; split_ifs at this ⊢; exacts [this, e _ _ this]
  · have := h.2 t ht; split_ifs at this ⊢
    · exact this
    · obtain ⟨m, h1, h2⟩ := this; exact ⟨m, h1, e _ _ h2⟩
theorem BodyRel.mono (h : BodyRel F c expandA y T k s v v' a N ρ j i b b') (e : Extends T U) :
    BodyRel F c expandA y U k s v v' a N ρ j i b b' := by
  unfold BodyRel at *; split_ifs at h ⊢ <;> first | exact ⟨h.1, fun l => (h.2 l).mono e⟩ | exact h
theorem levelsFit (y : Ctx G) (v : Plain G) (q : Fin 3) : LevelsFit q (y.levels F c v q) := fun i p h => by
  simp only [Ctx.levels, Ctx.levelAt, cut, Check.level]; rw [if_neg (by omega)]
/-- What related bodies share. -/
theorem BodyRel.shared (h : BodyRel F c expandA y T k s v v' a N ρ j i b b') :
    b.kind = b'.kind ∧ b.head = b'.head ∧ (∀ kd, A.finalIn b kd = A.finalIn b' kd) ∧
      ((∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2) ↔ ∀ lv, b'.levels = some lv → LevelsFit lv.1 lv.2) := by
  unfold BodyRel at h
  split_ifs at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h) | (obtain ⟨f, rfl, rfl⟩ := h) | (obtain ⟨rfl, -⟩ := h)
  all_goals refine ⟨by simp only [Body.kind], by simp only [Body.head], fun kd => by cases kd <;> simp only [A.finalIn], ?_⟩
  all_goals simp only [Body.levels, Option.some.injEq, forall_eq', levelsFit]
theorem BodyRel.late (h : BodyRel F c expandA y T k s v v' a N ρ j i b b') (hρ : 5 ≤ ρ) :
    b = b' ∧ Opened F c expandA y T k s a N j i b := by
  unfold BodyRel at h; rw [if_neg (by omega), if_neg (by omega)] at h; exact ⟨h.1, h.2 hρ⟩
theorem BodyRel.named (h : BodyRel F c expandA y T k s v v' a N ρ j i b b') (hρ : ρ ≤ 4) (N' : Party → ModPair) :
    BodyRel F c expandA y T k s v v' a N' ρ j i b b' := by
  unfold BodyRel at *; split_ifs at h ⊢ <;> first | exact ⟨h.1, fun l => by omega⟩ | exact h

variable [Fintype Yb] [Nonempty Yb] {x : ℕ → Ctx G} {E : Env G} {T₀ : Table G κ Yb}

variable (F c x E) in
/-- Honest party `i` runs at the name of `E`, with the keys of `x`. -/
structure Side (i : Party) : Prop where
  ne : i ≠ c
  sid : E.s = (x E.k).sid i
  kf : ∀ p, p ≠ c → p ≠ i → E.kf p = keysOf ((x E.k).known F c p)

variable (F c expandA) in
/-- The states of honest party `i` in the two games, with the values of its records. -/
structure Twin (x : ℕ → Ctx G) (E : Env G) (N : Party → ModPair) (T : Table G κ Yb) (i : Party) (st : PState G κ) (val : Party → Plain G) (st' : PState G κ)
    (val' : Party → Plain G) : Prop where
  loc : Loc (x E.k) E.s st
  loc' : Loc (x E.k) E.s st'
  me : st.me = i
  me' : st'.me = i
  vals : ∀ p, p ≠ i → val p = (x E.k).val F c E.v p
  vals' : ∀ p, p ≠ i → val' p = (x E.k).val F c E.v' p
  gotc : ∀ ρ, st.got ρ c = st'.got ρ c
  goth : ∀ ρ, Option.Rel (BodyRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N ρ (third i c) i) (st.got ρ (third i c))
    (st'.got ρ (third i c))
  link : ∀ ρ, st.got ρ (third i c) ≠ none → (x E.k).sid (third i c) = E.s

variable {st st' : PState G κ} {val val' : Party → Plain G}
omit [Fintype Yb] [Nonempty Yb] in
theorem optRel_mono {α β : Type} {R R' : α → β → Prop} {o : Option α} {o' : Option β} (h : Option.Rel R o o')
    (i : ∀ a b, R a b → R' a b) : Option.Rel R' o o' := by
  cases h with
  | none => exact .none
  | some r => exact .some (i _ _ r)
namespace Twin
omit [Fintype Yb] [Nonempty Yb]
variable (t : Twin F c expandA x E N T i st val st' val')
include t
theorem mono (e : Extends T U) : Twin F c expandA x E N U i st val st' val' :=
  { t with goth := fun ρ => optRel_mono (t.goth ρ) fun _ _ h => h.mono e }
theorem role : st.role = (x E.k).roles.symm i := by rw [PState.role, t.me, t.loc.roles]
theorem role' : st'.role = (x E.k).roles.symm i := by rw [PState.role, t.me', t.loc'.roles]
theorem at₁ {K : Piece} (h : (x E.k).lacker K ≠ i) : A.at' st val K = (x E.k).rcd F c E.v K := by
  rw [A.at', t.loc.lacker, t.vals _ h]; rfl
theorem at₂ {K : Piece} (h : (x E.k).lacker K ≠ i) : A.at' st' val' K = (x E.k).rcd F c E.v' K := by
  rw [A.at', t.loc'.lacker, t.vals' _ h]; rfl
theorem got_c {j : Party} (h : j = c) (ρ : ℕ) : st'.got ρ j = st.got ρ j := h ▸ (t.gotc ρ).symm
theorem got_h {j : Party} (h : third i c = j) (ρ : ℕ) : (st.got ρ j = none ∧ st'.got ρ j = none) ∨
    ∃ b b', st.got ρ j = some b ∧ st'.got ρ j = some b' ∧ (x E.k).sid j = E.s ∧
      BodyRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N ρ j i b b' := by
  subst h
  have := t.goth ρ
  have l := t.link ρ
  generalize st.got ρ (third i c) = o at *
  generalize st'.got ρ (third i c) = o' at *
  cases this with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some r => exact Or.inr ⟨_, _, rfl, rfl, l (by simp), r⟩
theorem keep (hi : i ≠ c) {r : ℕ} {j : Party} {b b' : Body G} (hc : j = c → b = b')
    (hh : j = third i c → (x E.k).sid j = E.s ∧ BodyRel F c expandA (x E.k) T E.k E.s E.v E.v' E.a N r j i b b') :
    Twin F c expandA x E N T i (st.keep r j b) val (st'.keep r j b') val' := by
  have e : ∀ (s : PState G κ) b ρ j', (s.keep r j b).got ρ j' = if ρ = r ∧ j' = j then some b else s.got ρ j' :=
    fun s b ρ j' => by
      by_cases h1 : ρ = r
      · subst h1; by_cases h2 : j' = j <;> simp [PState.keep, h2]
      · simp [PState.keep, h1]
  refine ⟨⟨t.loc.roles, t.loc.sid⟩, ⟨t.loc'.roles, t.loc'.sid⟩, t.me, t.me', t.vals, t.vals', fun ρ => ?_, fun ρ => ?_,
    fun ρ => ?_⟩ <;> simp only [e] <;> split_ifs with h
  · rw [hc h.2.symm]
  · exact t.gotc ρ
  · rw [h.1]; exact .some (h.2 ▸ (hh h.2.symm).2)
  · exact t.goth ρ
  · exact fun _ => h.2 ▸ (hh h.2.symm).1
  · exact t.link ρ
end Twin
omit [Fintype Yb] [Nonempty Yb] in
theorem rcd_known (y : Ctx G) {K : Piece} (h : y.lacker K ≠ c) (v v' : Plain G) : y.rcd F c v K = y.rcd F c v' K := by
  simp [Ctx.rcd, Ctx.val, h]

variable (hE : 2 ^ 16 < Fintype.card G.E)
include hE

/-! ## Digests of the dealing -/

theorem J.held_pub {K : Piece} (l : Loc (x E.k) E.s st) (l' : Loc (x E.k) E.s st') (h : (x E.k).lacker K ≠ c) (o : Dealt) :
    J F c x E T₀ (A.held st K o) (A.held st' K o) fun a b _ => a = b := by
  unfold A.held; rw [l.lacker, l'.lacker]; exact J.digest_pub hE h ..
omit hE in
theorem J.held_hid {q : Fin 3} (l : Loc (x E.k) E.s st) (l' : Loc (x E.k) E.s st') (h0 : q ≠ 0)
    (h : (x E.k).lacker (PState.firstPair q) = c) :
    J F c x E T₀ (A.held st (PState.firstPair q) ((x E.k).dealtOf F c E.v q))
      (A.held st' (PState.firstPair q) ((x E.k).dealtOf F c E.v' q))
      fun a b T => a = b ∧ (x E.k).lookHeld F c T E.k E.s E.v q = some a := by
  unfold A.held; rw [l.lacker, l'.lacker, h, ← (x E.k).heldProof_eq c h0 h]
  exact (J.digest_hid .held).mono fun a b T _ ⟨e, h'⟩ => ⟨e, by
    rw [Ctx.lookHeld, look, if_pos ((x E.k).heldProof_eq c h0 h ▸ h)]; exact h'⟩
/-- An honest signer's digest of the dealing. -/
theorem J.held_delta {q : Fin 3} (l : Loc (x E.k) E.s st) (l' : Loc (x E.k) E.s st') (h0 : q ≠ 0)
    (S : Side F c x E ((x E.k).roles q)) :
    J F c x E T₀ (A.held st (PState.firstPair q) ((x E.k).dealtOf F c E.v q))
      (A.held st' (PState.firstPair q) ((x E.k).dealtOf F c E.v' q))
      fun a b _ => a = (x E.k).delta q ∧ b = (x E.k).delta q := by
  have H : Honest F c (x E.k) E q := ⟨S.ne, S.sid⟩
  suffices h : J F c x E T₀ (A.held st (PState.firstPair q) ((x E.k).dealtOf F c E.v q))
      (A.held st' (PState.firstPair q) ((x E.k).dealtOf F c E.v' q))
      fun a b T => a = b ∧ ∀ U, Extends T U → (x E.k).lookHeld F c U E.k E.s E.v q = some a from
    h.alive H fun a b T _ U _ ⟨e, h⟩ eU u => by
      have : a = (x E.k).delta q := by rw [u.delta, if_neg h0, h U eU]; rfl
      exact ⟨this, e ▸ this⟩
  by_cases h : (x E.k).lacker (PState.firstPair q) = c
  · exact (J.held_hid l l' h0 h).mono fun a b T _ ⟨e, h'⟩ => ⟨e, fun U eU => by
      rw [Ctx.lookHeld, look, if_pos h] at h' ⊢; exact eU _ _ h'⟩
  have hD : c = (x E.k).roles 0 := by
    have h1 := S.ne
    obtain ⟨a, rfl⟩ := (x E.k).roles.surjective c
    simp only [Ctx.lacker, ne_eq, EmbeddingLike.apply_eq_iff_eq] at h h1 ⊢
    clear H S; revert q a; decide
  have : (x E.k).dealtOf F c E.v' q = (x E.k).dealtOf F c E.v q := by
    unfold Ctx.dealtOf Ctx.o₂
    rw [if_pos hD, if_pos hD, rcd_known _ (K := 0) (by rw [hD]; simp) E.v' E.v]
  rw [this]
  unfold A.held; rw [l.lacker, l'.lacker]
  refine J.call ?_
  simp only [resolve, if_neg h]
  rw [S.kf _ h (by rcases role_cases q with rfl | rfl | rfl <;> simp_all [PState.firstPair])]
  exact (JT.shared hE (z := .pub (.digest _ _)) trivial).mono fun a b T _ _ _ _ ⟨e, w, h1, h3⟩ => ⟨e, fun U eU => by
    rw [Ctx.lookHeld, look, if_neg h, h3]; exact eU _ _ h1⟩

omit hE [Fintype Yb] [Nonempty Yb] in
theorem o₂_honest (y : Ctx G) (h : y.roles 0 ≠ c) (v : Plain G) :
    y.o₂ F c v = dealtTwo (y.rcd F c v 0).digit (y.rcd F c v 1).digit (y.rcd F c v 0).dealt := if_neg (Ne.symm h)
omit hE [Fintype Yb] [Nonempty Yb] in
theorem Twin.dealtD (t : Twin F c expandA x E N T i st val st' val') (hi : i ≠ c) (r : i = (x E.k).roles 0) :
    A.dealtTwoAtD st val = (x E.k).o₂ F c E.v ∧ A.dealtTwoAtD st' val' = (x E.k).o₂ F c E.v' := by
  rw [o₂_honest _ (r ▸ hi), o₂_honest _ (r ▸ hi), A.dealtTwoAtD, A.dealtTwoAtD, t.at₁ (by simp [r]), t.at₁ (by simp [r]),
    t.at₂ (by simp [r]), t.at₂ (by simp [r])]
  exact ⟨rfl, rfl⟩

theorem JO.delta (S : Side F c x E i) (t : Twin F c expandA x E N T i st val st' val') {r : Role} (h0 : r ≠ 0) (hr : r ≠ 1 → r = 2) :
    JO F c x E T₀ (A.delta st val r) (A.delta st' val' r) fun a b _ => a = b := by
  have hi := S.ne
  unfold A.delta; rw [t.role, t.role', t.loc.roles, t.loc'.roles]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h1 h2 h3
  · have n : (x E.k).lacker 0 ≠ (x E.k).roles ri := by rcases h1 with rfl | rfl <;> simp [h2]
    rw [t.at₁ n, t.at₂ n]
    by_cases hc : (x E.k).lacker 0 = c
    · exact JO.lift' ((J.held_hid (q := 1) t.loc t.loc' (by decide) hc).mono fun _ _ _ _ h => h.1)
    · rw [rcd_known _ hc E.v' E.v]; exact JO.lift' (J.held_pub hE t.loc t.loc' hc _)
  · subst h3
    obtain ⟨e, e'⟩ := t.dealtD hi rfl
    rw [e, e']
    refine (JO.opt (Q := fun o o' => o = (x E.k).o₂ F c E.v ∧ o' = (x E.k).o₂ F c E.v') (.some ⟨rfl, rfl⟩)).bind
      fun _ _ _ _ ⟨⟨e, e'⟩, _⟩ => ?_
    subst e e'
    rcases cases₀ hi with ⟨hc, -⟩ | ⟨hc, -⟩
    · exact JO.lift' ((J.held_hid (q := 2) t.loc t.loc' (by decide) hc.symm).mono fun _ _ _ _ h => h.1)
    · refine JO.with_match fun m => ?_
      rw [← Sum.inl.inj (m.second 0 hi hc.symm).1]
      exact JO.lift' (J.held_pub hE t.loc t.loc' (by simp [hc]) _)
  · obtain rfl : ri = 2 := by rw [h1.resolve_left h3]; exact hr h2
    unfold A.dealtTwoAtE₂; rw [t.loc.roles, t.loc'.roles]
    rcases cases₂ hi with ⟨hc, -⟩ | ⟨hc, hh⟩
    · rw [t.got_c hc.symm]
      refine (JO.opt_eq rfl).bind fun _ _ _ _ ⟨e, _⟩ => ?_
      subst e; exact JO.lift' (J.held_pub hE t.loc t.loc' (by simp [hc]) _)
    · rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e, e']
      · exact JO.fail
      · simp only [BodyRel, if_true, EmbeddingLike.apply_eq_iff_eq, show (2 : Fin 3) ≠ 1 by decide, if_false] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine (JO.opt (Q := fun o o' => o = (x E.k).o₂ F c E.v ∧ o' = (x E.k).o₂ F c E.v') (.some ⟨rfl, rfl⟩)).bind
          fun _ _ _ _ ⟨⟨e, e'⟩, _⟩ => ?_
        subst e e'
        exact JO.lift' ((J.held_hid (q := 2) t.loc t.loc' (by decide) hc.symm).mono fun _ _ _ _ h => h.1)
  all_goals
    refine (JO.opt_eq ?_).mono fun _ _ _ _ h => h.1
    by_cases hc : (x E.k).roles r = c
    · rw [t.got_c hc]
    · rcases t.got_h (eq_third hi (fun e => h1 (Or.inr ((x E.k).roles.injective e).symm)) hc).symm _ with
        ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e, e']
      exact hb.shared.2.1

end Nunatak.Engine.Keygen.Couple
