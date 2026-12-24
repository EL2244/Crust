import Stateless.Proof.Sessions.Inv
/-! # The simulator's requests settle what it needs, or the cap is spent

The simulator asks the game of listed values, whose draws are made at the start (`lstep`), for the values that a request
needs. This file shows that the simulator's tables then hold the true values that the game has shown (`Tables`), and that
after a session for attempts passes its start, either every attempt that it lists is settled, or the cap on settled attempts
is spent and an attempt that the session needs is missing. -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common Common.Regularity
open Nunatak (G NoncePiece View cOf ctOf dither signature)
open scoped BigOperators ENNReal

/-! ## Labels -/

theorem idx_val (ν : Index) : idx (ν : ℕ) = ν := by simp [idx]


/-! ## The first attempt that passes (T1) and (T2) -/
section Truth
variable {H : Bytes → Out} {A : Mat} {s : Pair} {F : Pieces} {mu : Bytes}

theorem noneBefore_iff {i : Item} : NoneBefore H A s F mu i ↔ ∀ a < i.2, ¬ LowPass H A s F mu (i.1, a) := Iff.rfl

theorem signs_iff {i : Item} : Signs H A s F mu i ↔
    NoneBefore H A s F mu i ∧ LowPass H A s F mu i ∧ RespPass H A s F mu i := by
  exact Iff.rfl

theorem isStar_unique {ν a a' : Index} (h : IsStar H A s F mu (ν, a)) (h' : IsStar H A s F mu (ν, a')) : a = a' := by
  rcases lt_trichotomy a a' with e | e | e
  · exact absurd h.2 (h'.1 a e)
  · exact e
  · exact absurd h'.2 (h.1 a' e)

/-- Below any attempt that passes (T1) and (T2) lies the first one. -/
theorem exists_star {ν a : Index} (h : LowPass H A s F mu (ν, a)) :
    ∃ a' : Index, a' ≤ a ∧ IsStar H A s F mu (ν, a') := by
  classical
  have ex : ∃ k, ∃ hk : k < 1024, LowPass H A s F mu (ν, ⟨k, hk⟩) := ⟨a, a.2, h⟩
  obtain ⟨hk, hp⟩ := Nat.find_spec ex
  refine ⟨⟨Nat.find ex, hk⟩, ?_, fun b hb => ?_, hp⟩
  · exact Fin.mk_le_of_le_val (Nat.find_min' ex ⟨a.2, h⟩)
  · exact fun hb' => Nat.find_min ex (show (b : ℕ) < Nat.find ex from hb) ⟨b.2, hb'⟩

/-- No attempt below `c` is the first that passes exactly when none below `c` passes. -/
theorem forall_not_star_iff {ν : Index} {c : ℕ} :
    (∀ a : Index, (a : ℕ) < c → ¬ IsStar H A s F mu (ν, a)) ↔ ∀ a : Index, (a : ℕ) < c → ¬ LowPass H A s F mu (ν, a) := by
  constructor
  · intro h a ha hp
    obtain ⟨a', le, st⟩ := exists_star hp
    exact h a' (lt_of_le_of_lt (Fin.le_def.1 le) ha) st
  · intro h a ha st; exact h a ha st.2

theorem isStar_of_signs {i : Item} (h : Signs H A s F mu i) : IsStar H A s F mu i :=
  ⟨(signs_iff.1 h).1, (signs_iff.1 h).2.1⟩

/-- A nonce whose first passing attempt fails (T3), or that has none, fails. -/
theorem nonceFails_of_star {ν a : Index} (h : IsStar H A s F mu (ν, a)) (hr : ¬ RespPass H A s F mu (ν, a)) :
    NonceFails H A s F mu ν := fun a' hs => by
  have e := isStar_unique h (isStar_of_signs hs); subst e
  exact hr (signs_iff.1 hs).2.2

theorem nonceFails_of_none {ν : Index} (h : ∀ a, ¬ LowPass H A s F mu (ν, a)) : NonceFails H A s F mu ν :=
  fun a hs => h a (signs_iff.1 hs).2.1
end Truth

/-! ## One request to the game of listed values -/
section Steps
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK}

theorem found_none_iff {F : Pieces} {L : Listed.State} (hT : NoncesTrue H A s F L) {mu : Bytes} {ν : ℕ}
    {r : Listed.NonceRec} (hr : L.nonces (mu, ν) = some r) :
    r.found = none ↔ ∀ a : Index, (a : ℕ) < r.count → ¬ LowPass H A s F mu (idx ν, a) := by
  obtain ⟨-, -, -, -, h1, h2⟩ := hT mu ν r hr
  refine ⟨h1, fun h => ?_⟩
  cases e : r.found with
  | none => rfl
  | some bb =>
    obtain ⟨a, ha, st, -⟩ := h2 bb e
    exact absurd st.2 (h a ha)

/-- Once every lower nonce is resolved, a lower nonce has signed exactly when not every lower nonce fails. -/
theorem signedBelow_iff {F : Pieces} {L : Listed.State} (hT : NoncesTrue H A s F L) {mu : Bytes} {ν : ℕ}
    (hν : ν < 1024) (hR : L.ResolvedBelow mu ν) : L.SignedBelow mu ν ↔ ¬ LowerFail H A s F mu (idx ν) := by
  constructor
  · rintro ⟨ν', hν', r, hr, e⟩ hl
    obtain ⟨-, h1024, -, -, -, h2⟩ := hT mu ν' r hr
    obtain ⟨a, -, st, hb⟩ := h2 true e
    refine hl (idx ν') ?_ a (signs_iff.2 ⟨st.1, st.2, hb.1 rfl⟩)
    rw [Fin.lt_def, idx_of_lt h1024, idx_of_lt hν]; exact hν'
  · intro hl
    simp only [LowerFail, NonceFails, not_forall, not_not] at hl
    obtain ⟨ν'', hν'', a, hs⟩ := hl
    have hlt : (ν'' : ℕ) < ν := by rw [Fin.lt_def, idx_of_lt hν] at hν''; exact hν''
    obtain ⟨r, hr, hres⟩ := hR ν'' hlt
    obtain ⟨-, -, -, -, h1, h2⟩ := hT mu ν'' r hr
    rw [idx_val] at h1 h2
    cases e : r.found with
    | none =>
      rcases hres with hres | hres
      · rw [e] at hres; exact absurd hres (by simp)
      · exact absurd (signs_iff.1 hs).2.1 (h1 e a (by rw [hres]; exact a.2))
    | some bb =>
      obtain ⟨a', -, st, hb⟩ := h2 bb e
      have := isStar_unique (isStar_of_signs hs) st; subst this
      have hbt : bb = true := hb.2 (signs_iff.1 hs).2.2
      exact ⟨ν'', hlt, r, hr, by rw [e, hbt]⟩

/-- A request for a new nonce: the game makes it from the lacking piece in the table. -/
theorem lstep_nonce_new (t : Vec 6 Fq) (L : Listed.State) (msg : Bytes) (ν : ℕ) (X : Party → NoncePiece) (hν : ν < 1024)
    (hn : L.nonces (muOf H pk msg, ν) = none) :
    lstep H A s J N pk t own (.nonce msg ν X) L =
      (some (gOf (update X J (own (label (muOf H pk msg)) (idx ν)).1)),
        { L with
          approved := msg :: L.approved
          nonces := update L.nonces (muOf H pk msg, ν) (some ⟨update X J (own (label (muOf H pk msg)) (idx ν)).1, 0, none, none⟩) }) := by
  simp only [lstep]; rw [if_pos ⟨hν, hn⟩]
end Steps

/-! ## Tables kept by a new nonce -/
section NewNonce
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {F : Pieces} {Hd : Dig → Party → Item → Poly → Tag}

theorem ofFn_ne {l l' : Dig} (h : l' ≠ l) : List.ofFn l' ≠ List.ofFn l := fun e => h (List.ofFn_injective e)

/-- A new nonce with no settled attempt, whose pieces are the true ones, keeps the tables once its rounding is recorded. -/
theorem tables_new_nonce {st : SimState} {L : Listed.State} (hT : Tables H A s J F Hd st L) (l : Dig) (ν : Index)
    (hn : L.nonces (List.ofFn l, (ν : ℕ)) = none) (ap : List Bytes) :
    let L' : Listed.State := { L with
      approved := ap
      nonces := update L.nonces (List.ofFn l, (ν : ℕ)) (some ⟨(F l ν).1, 0, none, none⟩) }
    Tables H A s J F Hd { st with g := update st.g l (update (st.g l) ν (some (gOf (F l ν).1))) } L' ∧
      shownSet L' = shownSet L := by
  intro L'
  obtain ⟨hN, hg, hs, hh, hset, hgiv, hstop⟩ := hT
  have key : ∀ k (a : ℕ), (∃ r ∈ L'.nonces k, a < r.count) ↔ (∃ r ∈ L.nonces k, a < r.count) := by
    intro k a
    by_cases e : k = (List.ofFn l, (ν : ℕ))
    · subst e
      simp only [L', update_self]
      constructor
      · rintro ⟨r, hr, h⟩
        rw [Option.mem_def, Option.some.injEq] at hr; subst hr; exact absurd h (Nat.not_lt_zero _)
      · rintro ⟨r, hr, -⟩
        rw [Option.mem_def, hn] at hr; exact absurd hr (by simp)
    · simp only [L', update_of_ne e]
  have hsh : shownSet L' = shownSet L := by ext x; exact key _ _
  refine ⟨⟨?_, ?_, ?_, hh, by rw [hsh]; exact hset, hgiv, hstop⟩, hsh⟩
  · intro mu ν' r hr
    by_cases e : (mu, ν') = (List.ofFn l, (ν : ℕ))
    · simp only [L', e, update_self, Option.some.injEq] at hr
      subst hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨by rw [label_ofFn], ν.2, by rw [label_ofFn, idx_val], Nat.zero_le _, fun _ a ha => absurd ha (Nat.not_lt_zero _),
        fun bb hb => by simp at hb⟩
    · simp only [L', update_of_ne e] at hr
      exact hN mu ν' r hr
  · intro l' ν'
    by_cases e : l' = l ∧ ν' = ν
    · obtain ⟨rfl, rfl⟩ := e; simp only [L', update_self, Option.map_some]
    · have ne : (List.ofFn l', (ν' : ℕ)) ≠ (List.ofFn l, (ν : ℕ)) := by
        intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact e ⟨List.ofFn_injective h1, Fin.ext h2⟩
      simp only [L', update_of_ne ne]
      rw [← hg l' ν']
      by_cases el : l' = l
      · subst el
        have : ν' ≠ ν := fun h => e ⟨rfl, h⟩
        simp [update_of_ne this]
      · simp [update_of_ne el]
  · intro l' i
    rw [hs l' i]
    exact if_congr (key _ _).symm rfl rfl
end NewNonce

/-! ## A nonce that settles one more attempt -/
theorem count_bump {L L' : Listed.State} {k0 : Bytes × ℕ} {r r' : Listed.NonceRec} (hr : L.nonces k0 = some r)
    (hL' : L'.nonces = update L.nonces k0 (some r')) (hc : r'.count = r.count + 1) (k : Bytes × ℕ) (b : ℕ) :
    (∃ r'' ∈ L'.nonces k, b < r''.count) ↔ (∃ r'' ∈ L.nonces k, b < r''.count) ∨ (k = k0 ∧ b = r.count) := by
  rw [hL']
  by_cases e : k = k0
  · subst e
    simp only [update_self, hr, Option.mem_def, Option.some.injEq, exists_eq_left', hc, true_and]
    omega
  · simp only [update_of_ne e, e, false_and, or_false]

section Bump
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {F : Pieces} {Hd : Dig → Party → Item → Poly → Tag}

/-- A nonce that settles its next attempt, with the attempt's true values shown and a true record of the first pass, keeps
the tables. -/
theorem tables_bump {st : SimState} {L : Listed.State} (hT : Tables H A s J F Hd st L) (l : Dig) (mu : Bytes)
    (hmu : mu = List.ofFn l) (ν a : Index)
    {r : Listed.NonceRec} (hr : L.nonces (mu, (ν : ℕ)) = some r) (ha : (a : ℕ) = r.count)
    (found' : Option Bool)
    (hf1 : found' = none → ∀ a' : Index, (a' : ℕ) < r.count + 1 → ¬ LowPass H A s F mu (ν, a'))
    (hf2 : ∀ bb, found' = some bb → ∃ a' : Index, (a' : ℕ) < r.count + 1 ∧ IsStar H A s F mu (ν, a') ∧
      (bb = true ↔ RespPass H A s F mu (ν, a')))
    (given' : List (Bytes × Sig)) (hgiv' : ∀ x ∈ given', IsSignature H A s J F x.1 x.2) (ap : List Bytes) (last : Option ℕ)
    (y : Option Listed.Shown) (hy : y = some (trueShown H A s F mu J (ν, a))) :
    let L' : Listed.State := {
      nonces := update L.nonces (mu, (ν : ℕ)) (some ⟨r.X, r.count + 1, last, found'⟩)
      settled := L.settled + 1
      approved := ap
      given := given' ++ L.given
      stopped := L.stopped || false }
    Tables H A s J F Hd { st with shown := update st.shown l (update (st.shown l) (ν, a) y) } L' ∧
      shownSet L' = insert (l, (ν, a)) (shownSet L) ∧ (l, (ν, a)) ∉ shownSet L ∧
      L'.settled = L.settled + 1 ∧ L'.approved = ap ∧ (∀ k, k ≠ (mu, (ν : ℕ)) → L'.nonces k = L.nonces k) ∧
      (∃ r' ∈ L'.nonces (mu, (ν : ℕ)), r'.count = r.count + 1) := by
  subst hmu hy
  intro L'
  have hLn : L'.nonces = update L.nonces (List.ofFn l, (ν : ℕ)) (some ⟨r.X, r.count + 1, last, found'⟩) := rfl
  have hLs : L'.settled = L.settled + 1 := rfl
  have hLg : L'.given = given' ++ L.given := rfl
  have hLt : L'.stopped = (L.stopped || false) := rfl
  have hLa : L'.approved = ap := rfl
  clear_value L'
  obtain ⟨hN, hg, hs, hh, hset, hgiv, hstop⟩ := hT
  obtain ⟨hml, hν, hX, hcount, -, -⟩ := hN _ _ r hr
  have hc : r.count < 1024 := ha ▸ a.2
  have key := fun k b => count_bump (L' := L') hr hLn rfl k b
  have hnot : (l, (ν, a)) ∉ shownSet L := by
    rintro ⟨r'', hr'', hb⟩
    change r'' ∈ L.nonces (List.ofFn l, (ν : ℕ)) at hr''
    have e : r = r'' := Option.some.inj (hr.symm.trans (Option.mem_def.1 hr''))
    subst e
    change (a : ℕ) < r.count at hb
    omega
  have hsh : shownSet L' = insert (l, (ν, a)) (shownSet L) := by
    ext x
    rw [Set.mem_insert_iff]
    show (∃ r'' ∈ L'.nonces _, _) ↔ _
    rw [key]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inr h
      · left
        obtain ⟨e1, e2⟩ := Prod.mk.inj h1
        have el := List.ofFn_injective e1
        exact Prod.ext el (Prod.ext (Fin.ext e2) (Fin.ext (h2.trans ha.symm)))
    · rintro (h | h)
      · subst h; exact Or.inr ⟨rfl, ha⟩
      · exact Or.inl h
  refine ⟨⟨?_, ?_, ?_, hh, ?_, ?_, ?_⟩, hsh, hnot, hLs, hLa, fun k hk => by rw [hLn, update_of_ne hk],
    ⟨_, by rw [hLn, update_self]; rfl, rfl⟩⟩
  · intro mu ν' r'' hr''
    by_cases e : (mu, ν') = (List.ofFn l, (ν : ℕ))
    · simp only [hLn, e, update_self, Option.some.injEq] at hr''
      subst hr''
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [label_ofFn] at hX ⊢
      rw [idx_val] at hX ⊢
      exact ⟨hml, hν, hX, hc, hf1, hf2⟩
    · simp only [hLn, update_of_ne e] at hr''
      exact hN mu ν' r'' hr''
  · intro l' ν'
    rw [hg l' ν']
    by_cases e : (List.ofFn l', (ν' : ℕ)) = (List.ofFn l, (ν : ℕ))
    · simp only [hLn, e, update_self, hr, Option.map_some]
    · simp only [hLn, update_of_ne e]
  · intro l' i
    by_cases e : l' = l ∧ i = (ν, a)
    · obtain ⟨rfl, rfl⟩ := e
      simp only [update_self]
      rw [if_pos]
      exact (key _ _).2 (Or.inr ⟨rfl, ha⟩)
    · have e' : update st.shown l (update (st.shown l) (ν, a) (some (trueShown H A s F (List.ofFn l) J (ν, a)))) l' i =
          st.shown l' i := by
        by_cases el : l' = l
        · subst el; have ei : i ≠ (ν, a) := fun h => e ⟨rfl, h⟩
          simp only [update_self, update_of_ne ei]
        · simp only [update_of_ne el]
      show update st.shown l _ l' i = _
      rw [e', hs l' i]
      refine if_congr ?_ rfl rfl
      rw [key]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1, h2⟩)
        · exact h
        · exfalso
          obtain ⟨e1, e2⟩ := Prod.mk.inj h1
          exact e ⟨List.ofFn_injective e1, Prod.ext (Fin.ext e2) (Fin.ext (h2.trans ha.symm))⟩
  · rw [hLs, hsh, Set.ncard_insert_of_notMem hnot (Set.toFinite _), hset]
  · intro x hx
    rw [hLg] at hx
    rcases List.mem_append.1 hx with h | h
    · exact hgiv' x h
    · exact hgiv x h
  · rw [hLt, hstop]; rfl
end Bump

/-! ## The answer to the next attempt of a nonce -/
section Answer
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

theorem settle_view (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) :
    (settle H A s J X P mu).1.1 = viewOf H A s X (fun j => maskImage A (P j)) (fun j => (P j).2.2) mu := by
  unfold settle; dsimp only; split_ifs <;> rfl

theorem settle_rel (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes) :
    (settle H A s J X P mu).1.2 = if Passes (image A s) (cOf H mu (settle H A s J X P mu).1.1.1) (settle H A s J X P mu).1.1
      then some (dither (X J), P J) else none := by
  unfold settle; dsimp only; split_ifs <;> rfl

theorem settle_sig_none (X : Party → NoncePiece) (P : Party → AttemptPiece) (mu : Bytes)
    (h : (settle H A s J X P mu).1.2 = none) : (settle H A s J X P mu).2 = none := by
  unfold settle at h ⊢; dsimp only at h ⊢; split_ifs at h ⊢; simp_all

/-- When the game answers the next attempt of a nonce, it shows the attempt's true values, and the tables stay true. -/
theorem lstep_answer {st : SimState} {L : Listed.State} (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (msg : Bytes) (ν a : Index) {r : Listed.NonceRec} (hr : L.nonces (muOf H pk msg, (ν : ℕ)) = some r)
    (ha : (a : ℕ) = r.count) (hgo : L.settled < N ∧ L.ResolvedBelow (muOf H pk msg) ν) :
    let l := label (muOf H pk msg)
    let y := lstep H A s J N pk (image A s) own (.attempt msg ν ((n.pieces l ν).2 a)) L
    y.1 = some (trueShown H A s (piecesOf n J own) (muOf H pk msg) J (ν, a)) ∧
    Tables H A s J (piecesOf n J own) Hd { st with shown := update st.shown l (update (st.shown l) (ν, a) y.1) } y.2 ∧
    shownSet y.2 = insert (l, (ν, a)) (shownSet L) ∧ (l, (ν, a)) ∉ shownSet L ∧
    y.2.settled = L.settled + 1 ∧ y.2.approved = msg :: L.approved ∧
    (∀ k, k ≠ (muOf H pk msg, (ν : ℕ)) → y.2.nonces k = L.nonces k) ∧
    (∃ r' ∈ y.2.nonces (muOf H pk msg, (ν : ℕ)), r'.count = r.count + 1) := by
  dsimp only
  set l := label (muOf H pk msg) with hl
  set F := piecesOf n J own with hF
  set mu := muOf H pk msg with hmu
  obtain ⟨hN, hg, hs, hh, hset, hgiv, hstop⟩ := hT
  obtain ⟨hml, -, hX, hcount, hf1, hf2⟩ := hN mu ν r hr
  rw [idx_val] at hX hf1 hf2
  have hc : r.count < 1024 := ha ▸ a.2
  have hidx : idx r.count = a := by rw [← ha, idx_val]
  set P := (n.pieces l ν).2 a
  have hP : update P J ((own l (idx (ν : ℕ))).2 (idx r.count)) = (F l ν).2 a := by rw [idx_val, hidx]; rfl
  have e1 : ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow mu ν = L.ResolvedBelow mu ν := rfl
  have e2 : ({ L with approved := msg :: L.approved } : Listed.State).SignedBelow mu ν = L.SignedBelow mu ν := rfl
  have hgo' : L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow mu ν := ⟨hgo.1, hc, hgo.2⟩
  simp only [lstep, ← hmu, ← hl, hr, e1, e2]
  rw [if_pos hgo']
  have hXl : r.X = (F l ν).1 := by rw [hX, hl]
  set o := settle H A s J r.X (update P J ((own l (idx (ν : ℕ))).2 (idx r.count))) mu with ho
  have ho' : o = settle H A s J (F l ν).1 ((F l ν).2 a) mu := by rw [ho, hXl, hP]
  have hv : o.1.1 = trueView H A s F mu (ν, a) := by rw [ho', settle_view, hl]; rfl
  have hnb : r.found = none ↔ NoneBefore H A s F mu (ν, a) := by
    rw [found_none_iff hN hr, idx_val, noneBefore_iff]
    refine ⟨fun h a' ha' => h a' (by rw [← ha]; exact ha'), fun h a' ha' => h a' (by rw [Fin.lt_def, ha]; exact ha')⟩
  have hfirst : (r.found = none ∧ PassesLow (image A s) (cOf H mu o.1.1.1) o.1.1.1 o.1.1.2.1) ↔
      IsStar H A s F mu (ν, a) := by
    rw [hv, hnb]; exact Iff.rfl
  have hsb : L.SignedBelow mu ν ↔ ¬ LowerFail H A s F mu ν := by
    rw [signedBelow_iff hN ν.2 hgo.2, idx_val]
  have hlate : (r.found.isSome = true ∨ L.SignedBelow mu ν) ↔
      ¬ (NoneBefore H A s F mu (ν, a) ∧ LowerFail H A s F mu ν) := by
    rw [hsb, ← hnb, Option.isSome_iff_ne_none]; tauto
  have hrel : o.1.2 = if Passes (image A s) (cOf H mu (trueView H A s F mu (ν, a)).1) (trueView H A s F mu (ν, a))
      then some (dither ((F l ν).1 J), (F l ν).2 a J) else none := by
    rw [ho', settle_rel, settle_view, hl]; rfl
  have hreply : (if r.found.isSome = true ∨ L.SignedBelow mu ν then none else o.1.2) =
      if Signs H A s F mu (ν, a) ∧ LowerFail H A s F mu ν then
        some (dither ((F (label mu) ν).1 J), (F (label mu) ν).2 a J) else none := by
    rw [hrel, ← hl]
    by_cases hS : Signs H A s F mu (ν, a) ∧ LowerFail H A s F mu ν
    · rw [if_neg (fun h => hlate.1 h ⟨hS.1.1, hS.2⟩), if_pos hS.1.2, if_pos hS]
    · rw [if_neg hS]
      by_cases hL : r.found.isSome = true ∨ L.SignedBelow mu ν
      · rw [if_pos hL]
      · rw [if_neg hL]
        have hn := not_not.1 ((not_congr hlate).1 hL)
        rw [if_neg fun hp => hS ⟨⟨hn.1, hp⟩, hn.2⟩]
  have hfirst' : (r.found = none ∧ PassesLow (image A s) (cOf H mu (trueView H A s F mu (ν, a)).1)
      (trueView H A s F mu (ν, a)).1 (trueView H A s F mu (ν, a)).2.1) ↔ IsStar H A s F mu (ν, a) := hv ▸ hfirst
  have hy : some ((o.1.1.1, o.1.1.2.1),
      (if r.found = none ∧ PassesLow (image A s) (cOf H mu o.1.1.1) o.1.1.1 o.1.1.2.1 then some o.1.1.2.2 else none),
      if r.found.isSome = true ∨ L.SignedBelow mu ν then none else o.1.2) =
      some (trueShown H A s F mu J (ν, a)) := by
    rw [hreply]
    simp only [trueShown, hv, hfirst']
  have hml' : mu = List.ofFn l := by rw [hl]; exact hml
  have hTab : Tables H A s J F Hd st L := ⟨hN, hg, hs, hh, hset, hgiv, hstop⟩
  refine (fun hb => ⟨hy, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩)
    (@tables_bump H A s J F Hd st L hTab l mu hml' ν a r hr ha _ ?_ ?_ _ ?_ (msg :: L.approved) (some L.settled) _ hy)
  · -- the first pass: none
    intro h a' ha'
    split_ifs at h with hfs
    have hnf : ¬ IsStar H A s F mu (ν, a) := fun hs => hfs (hfirst.2 hs)
    have hnb' := hnb.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with hlt | heq
    · exact hf1 h a' hlt
    · have : a' = a := Fin.ext (heq.trans ha.symm)
      subst this
      exact fun hp => hnf ⟨hnb', hp⟩
  · -- the first pass: found
    intro bb h
    split_ifs at h with hfs
    · rw [Option.some.injEq] at h
      subst h
      refine ⟨a, by omega, hfirst.1 hfs, ?_⟩
      rw [decide_eq_true_iff, RespPass, ← hv]
    · obtain ⟨a', ha', st', hb⟩ := hf2 bb h
      exact ⟨a', by omega, st', hb⟩
  · -- the signatures given
    intro x hx
    split_ifs at hx with hc2
    · exact absurd hx List.not_mem_nil
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
      rw [Option.mem_toList] at hσ
      have hnl : ¬ (r.found.isSome = true ∨ L.SignedBelow mu ν) := fun h => hc2 (Or.inl h)
      have hn := not_not.1 ((not_congr hlate).1 hnl)
      have hp : Passes (image A s) (cOf H mu (trueView H A s F mu (ν, a)).1) (trueView H A s F mu (ν, a)) := by
        by_contra hp
        rw [hrel, if_neg hp] at hc2
        exact hc2 (Or.inr rfl)
      have hset2 : (settle H A s J (F (label mu) ν).1 ((F (label mu) ν).2 a) mu).2 = some σ := by
        rw [← hl, ← ho']; exact Option.mem_def.1 hσ
      dsimp only
      refine ⟨(ν, a), ?_, ?_, ?_⟩
      · exact ⟨hn.1, hp⟩
      · exact fun ν' hν' a' => hn.2 ν' hν' a'
      · exact hset2

end Answer

/-! ## Refusals, and the requests of the simulator as steps -/
section Refuse
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

/-- A request for an attempt that the game refuses changes nothing but the list of approved messages. -/
theorem lstep_refuse (t : Vec 6 Fq) (L : Listed.State) (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece)
    (h : ∀ r, L.nonces (muOf H pk msg, ν) = some r → ¬ (L.settled < N ∧ r.count < 1024 ∧ L.ResolvedBelow (muOf H pk msg) ν)) :
    lstep H A s J N pk t own (.attempt msg ν P) L = (none, { L with approved := msg :: L.approved }) := by
  have e1 : ({ L with approved := msg :: L.approved } : Listed.State).ResolvedBelow (muOf H pk msg) ν =
      L.ResolvedBelow (muOf H pk msg) ν := rfl
  cases hr : L.nonces (muOf H pk msg, ν) with
  | none => simp only [lstep, hr]
  | some r => simp only [lstep, hr, e1]; rw [if_neg (h r hr)]

/-- A request for a nonce that the game already has changes nothing but the list of approved messages. -/
theorem lstep_nonce_old (t : Vec 6 Fq) (L : Listed.State) (msg : Bytes) (ν : ℕ) (X : Party → NoncePiece)
    (h : ¬ (ν < 1024 ∧ L.nonces (muOf H pk msg, ν) = none)) :
    lstep H A s J N pk t own (.nonce msg ν X) L = (none, { L with approved := msg :: L.approved }) := by
  simp only [lstep]; rw [if_neg h]
end Refuse

/-! ## The simulator's request for a nonce -/
section NeedNonce
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

theorem needNonce_spec {st : SimState} {L : Listed.State} (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (msg : Bytes) (ν : Index) :
    let q := evalPure (lstep H A s J N pk (image A s) own) (needNonce H pk n msg st ν) L
    Tables H A s J (piecesOf n J own) Hd q.1 q.2 ∧ q.1.book = st.book ∧ q.1.held = st.held ∧ q.1.shown = st.shown ∧
    q.2.settled = L.settled ∧ shownSet q.2 = shownSet L ∧ q.2.given = L.given ∧
    (∀ k, k ≠ (muOf H pk msg, (ν : ℕ)) → q.2.nonces k = L.nonces k) ∧
    (∀ r, L.nonces (muOf H pk msg, (ν : ℕ)) = some r → q.2.nonces (muOf H pk msg, (ν : ℕ)) = some r) ∧
    (q.2.nonces (muOf H pk msg, (ν : ℕ))).isSome ∧ (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = msg) := by
  set l := label (muOf H pk msg) with hl
  have hmu : List.ofFn l = muOf H pk msg := ofFn_label_muOf H pk msg
  have hgT := hT.2.1 l ν
  unfold needNonce
  by_cases h0 : (st.g l ν).isSome
  · rw [← hl, if_pos h0]
    rw [hgT, Option.isSome_map, hmu] at h0
    exact ⟨hT, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ h => h, h0, fun m hm => Or.inl hm⟩
  · rw [← hl, if_neg h0, evalPure_bind, evalPure_call]
    have hn : L.nonces (muOf H pk msg, (ν : ℕ)) = none := by
      rw [hgT, Option.isSome_map, hmu, Option.not_isSome_iff_eq_none] at h0; exact h0
    rw [lstep_nonce_new (image A s) L msg ν _ ν.2 hn]
    rw [evalPure_pure]
    have hb := tables_new_nonce (F := piecesOf n J own) hT l ν (by rw [hmu]; exact hn) (msg :: L.approved)
    rw [hmu] at hb
    rw [← hl, idx_val]
    refine ⟨hb.1, rfl, rfl, rfl, rfl, hb.2, rfl, fun k hk => update_of_ne hk _ _, fun r hr => (by rw [hn] at hr; cases hr),
      Option.isSome_iff_exists.2 ⟨_, update_self _ _ _⟩, fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with h | h
    · exact Or.inr h
    · exact Or.inl h
end NeedNonce

/-! ## Folds over the indices -/
theorem foldl_finRange_inv {β : Type} : ∀ (m : ℕ) (f : β → Fin m → β) (P : ℕ → β → Prop) (b : β),
    P 0 b → (∀ (a : Fin m) b, P a b → P (a + 1) (f b a)) → P m ((List.finRange m).foldl f b)
  | 0, f, P, b, h0, _ => h0
  | m + 1, f, P, b, h0, hs => by
    rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
    exact foldl_finRange_inv m (fun b a => f b a.succ) (fun k b => P (k + 1) b) (f b 0) (hs 0 b h0)
      fun a b h => by simpa [Fin.val_succ] using hs a.succ b h

/-! ## The simulator's requests for the attempts of one nonce -/
section Attempts
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

variable (H A s pk) in
/-- The attempts of nonce `ν` that a session for attempts needs settled: those below the end of its interval, and, if a
higher nonce is listed, those up to the first that passes (T1) and (T2). -/
def Needed (F : Pieces) (S : Session) (ν a : Index) : Prop :=
  (∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨ ((∃ ν' > ν, (S.items ν').isSome) ∧ NoneBefore H A s F (muOf H pk S.msg) (ν, a))

variable (H A s pk) in
/-- The simulator still asks at the nonce's count `c`. -/
def ACond (F : Pieces) (S : Session) (ν : Index) (c : ℕ) : Prop :=
  (∃ r ∈ S.items ν, c < r.2) ∨
    ((∃ ν' > ν, (S.items ν').isSome) ∧ ∀ a : Index, (a : ℕ) < c → ¬ LowPass H A s F (muOf H pk S.msg) (ν, a))

theorem shown_eq {F : Pieces} {st : SimState} {L : Listed.State} (hT : Tables H A s J F Hd st L) {l : Dig} {ν : Index}
    {r : Listed.NonceRec} (hr : L.nonces (List.ofFn l, (ν : ℕ)) = some r) (a : Index) :
    st.shown l (ν, a) = if (a : ℕ) < r.count then some (trueShown H A s F (List.ofFn l) J (ν, a)) else none := by
  rw [hT.2.2.1 l (ν, a)]
  refine if_congr ⟨fun ⟨r', hr', h⟩ => ?_, fun h => ⟨r, hr, h⟩⟩ rfl rfl
  rw [hr, Option.mem_def, Option.some.injEq] at hr'; subst hr'; exact h

/-- What the condition of the simulator's fold says, at an index from the nonce's count on. -/
theorem acond_of_ask {F : Pieces} {st : SimState} {L : Listed.State} (hT : Tables H A s J F Hd st L) {S : Session}
    {ν a : Index} {r : Listed.NonceRec} (hmu : List.ofFn (S.label H pk) = muOf H pk S.msg)
    (hr : L.nonces (List.ofFn (S.label H pk), (ν : ℕ)) = some r)
    (hC : st.shown (S.label H pk) (ν, a) = none ∧ ((∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨ ((∃ ν' > ν, (S.items ν').isSome) ∧
      ∀ a' < a, ∀ y ∈ st.shown (S.label H pk) (ν, a'), y.2.1 = none))) :
    r.count ≤ a ∧ ACond H A s pk F S ν r.count ∧ ((a : ℕ) = r.count → Needed H A s pk F S ν a) := by
  have hle : r.count ≤ a := by
    have := hC.1; rw [shown_eq hT hr] at this
    by_contra h; rw [if_pos (by omega)] at this; exact absurd this (by simp)
  have nostar : ((∃ ν' > ν, (S.items ν').isSome) ∧ ∀ a' < a, ∀ y ∈ st.shown (S.label H pk) (ν, a'), y.2.1 = none) →
      ∀ a' : Index, (a' : ℕ) < r.count → ¬ IsStar H A s F (muOf H pk S.msg) (ν, a') := by
    rintro ⟨-, h⟩ a' ha' hst
    have hlt : a' < a := by rw [Fin.lt_def]; omega
    have e := h a' hlt (trueShown H A s F (List.ofFn (S.label H pk)) J (ν, a'))
      (by rw [shown_eq hT hr, if_pos ha']; rfl)
    rw [hmu] at e
    simp only [trueShown, if_pos hst] at e
    exact absurd e (by simp)
  refine ⟨hle, ?_, fun heq => ?_⟩
  · rcases hC.2 with ⟨ri, hri, h⟩ | h
    · exact Or.inl ⟨ri, hri, by omega⟩
    · exact Or.inr ⟨h.1, forall_not_star_iff.1 (nostar h)⟩
  · rcases hC.2 with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.1, fun a' ha' => ?_⟩
      have := forall_not_star_iff.1 (nostar h)
      exact this a' (by rw [← heq]; exact ha')

/-- If the simulator skips the index at the nonce's count, it skips every later one. -/
theorem not_acond_of_skip {F : Pieces} {st : SimState} {L : Listed.State} (hT : Tables H A s J F Hd st L) {S : Session}
    {ν a : Index} {r : Listed.NonceRec} (hmu : List.ofFn (S.label H pk) = muOf H pk S.msg)
    (hr : L.nonces (List.ofFn (S.label H pk), (ν : ℕ)) = some r) (heq : (a : ℕ) = r.count)
    (hC : ¬ (st.shown (S.label H pk) (ν, a) = none ∧ ((∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨ ((∃ ν' > ν, (S.items ν').isSome) ∧
      ∀ a' < a, ∀ y ∈ st.shown (S.label H pk) (ν, a'), y.2.1 = none)))) :
    ¬ ACond H A s pk F S ν r.count := by
  intro hA
  apply hC
  refine ⟨by rw [shown_eq hT hr, if_neg (by omega)], ?_⟩
  rcases hA with ⟨ri, hri, h⟩ | ⟨hh, h⟩
  · exact Or.inl ⟨ri, hri, by omega⟩
  · refine Or.inr ⟨hh, fun a' ha' y hy => ?_⟩
    have ha'c : (a' : ℕ) < r.count := by rw [← heq]; exact ha'
    rw [shown_eq hT hr, if_pos ha'c, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hns := forall_not_star_iff.2 h a' ha'c
    rw [hmu]
    simp only [trueShown, if_neg hns]
end Attempts

/-! ## One index of the simulator's fold -/
section AStep
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

variable (H A s J N pk Hd) in
/-- What holds once the simulator has passed the indices below `p` of nonce `ν`, from the state `(st0, L0)`. -/
def AInv (F : Pieces) (S : Session) (ν : Index) (st0 : SimState) (L0 : Listed.State) (p : ℕ)
    (u : SimState × Listed.State) : Prop :=
  Tables H A s J F Hd u.1 u.2 ∧ u.1.book = st0.book ∧ u.1.held = st0.held ∧
  (∀ k, k ≠ (muOf H pk S.msg, (ν : ℕ)) → u.2.nonces k = L0.nonces k) ∧
  (∃ r ∈ u.2.nonces (muOf H pk S.msg, (ν : ℕ)), (∀ r0 ∈ L0.nonces (muOf H pk S.msg, (ν : ℕ)), r0.count ≤ r.count) ∧
    (p ≤ r.count ∨ ¬ ACond H A s pk F S ν r.count ∨ ¬ (u.2.settled < N ∧ u.2.ResolvedBelow (muOf H pk S.msg) ν))) ∧
  shownSet L0 ⊆ shownSet u.2 ∧
  (∀ x ∈ shownSet u.2, x ∈ shownSet L0 ∨ (x.1 = S.label H pk ∧ x.2.1 = ν ∧ Needed H A s pk F S ν x.2.2)) ∧
  (∀ m ∈ u.2.approved, m ∈ L0.approved ∨ m = S.msg) ∧ L0.settled ≤ u.2.settled ∧
  (N ≤ L0.settled → shownSet u.2 = shownSet L0)

theorem aInv_skip {S : Session} {ν a : Index} {st0 : SimState} {L0 : Listed.State} {u : SimState × Listed.State}
    (hu : AInv H A s J N pk Hd (piecesOf n J own) S ν st0 L0 a u)
    (hC : ¬ (u.1.shown (S.label H pk) (ν, a) = none ∧ ((∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨ ((∃ ν' > ν, (S.items ν').isSome) ∧
      ∀ a' < a, ∀ y ∈ u.1.shown (S.label H pk) (ν, a'), y.2.1 = none)))) :
    AInv H A s J N pk Hd (piecesOf n J own) S ν st0 L0 (a + 1) u := by
  obtain ⟨hT, hb, hh, hk, ⟨r, hr, hr0, hdis⟩, rest⟩ := hu
  refine ⟨hT, hb, hh, hk, ⟨r, hr, hr0, ?_⟩, rest⟩
  have hmu : List.ofFn (S.label H pk) = muOf H pk S.msg := ofFn_label_muOf H pk S.msg
  rcases hdis with h | h | h
  · rcases Nat.lt_or_ge (a : ℕ) r.count with hlt | hge
    · exact Or.inl hlt
    · have heq : (a : ℕ) = r.count := le_antisymm h hge
      refine Or.inr (Or.inl (not_acond_of_skip hT hmu ?_ heq hC))
      rw [hmu]; exact Option.mem_def.1 hr
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
end AStep

section AStep2
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

theorem aInv_ask {S : Session} {ν a : Index} {st0 : SimState} {L0 : Listed.State} {u : SimState × Listed.State}
    (hu : AInv H A s J N pk Hd (piecesOf n J own) S ν st0 L0 a u)
    (hC : u.1.shown (S.label H pk) (ν, a) = none ∧ ((∃ r ∈ S.items ν, (a : ℕ) < r.2) ∨ ((∃ ν' > ν, (S.items ν').isSome) ∧
      ∀ a' < a, ∀ y ∈ u.1.shown (S.label H pk) (ν, a'), y.2.1 = none))) :
    AInv H A s J N pk Hd (piecesOf n J own) S ν st0 L0 (a + 1)
      ({ book := u.1.book, g := u.1.g, shown := update u.1.shown (label (muOf H pk S.msg))
          (update (u.1.shown (label (muOf H pk S.msg))) (ν, a)
          (lstep H A s J N pk (image A s) own (.attempt S.msg ν ((n.pieces (label (muOf H pk S.msg)) ν).2 a)) u.2).1),
          held := u.1.held },
        (lstep H A s J N pk (image A s) own (.attempt S.msg ν ((n.pieces (label (muOf H pk S.msg)) ν).2 a)) u.2).2) := by
  obtain ⟨hT, hb, hh, hk, ⟨r, hr, hr0, hdis⟩, hsub, hnew, happ, hset, hcap⟩ := hu
  have hmu : List.ofFn (S.label H pk) = muOf H pk S.msg := ofFn_label_muOf H pk S.msg
  have hr' : u.2.nonces (List.ofFn (S.label H pk), (ν : ℕ)) = some r := by rw [hmu]; exact Option.mem_def.1 hr
  obtain ⟨hle, hac, hneed⟩ := acond_of_ask hT hmu hr' hC
  by_cases hAns : u.2.settled < N ∧ u.2.ResolvedBelow (muOf H pk S.msg) ν
  · have heq : (a : ℕ) = r.count := by
      rcases hdis with h | h | h
      · exact le_antisymm h hle
      · exact absurd hac h
      · exact absurd hAns h
    obtain ⟨hy, hT', hsh, hnot, hset', happ', hk', ⟨r', hr'', hc'⟩⟩ :=
      lstep_answer (N := N) (n := n) (own := own) (pk := pk) hT S.msg ν a (Option.mem_def.1 hr) heq hAns
    refine ⟨hT', hb, hh, fun k hk0 => (hk' k hk0).trans (hk k hk0), ⟨r', hr'', fun r0 h0 => by
      have := hr0 r0 h0; omega, Or.inl (by omega)⟩, fun x hx => ?_, fun x hx => ?_, fun m hm => ?_, ?_, fun h => ?_⟩
    · change x ∈ shownSet (lstep H A s J N pk (image A s) own _ u.2).2
      rw [hsh]; exact Set.mem_insert_of_mem _ (hsub hx)
    · change x ∈ shownSet (lstep H A s J N pk (image A s) own _ u.2).2 at hx
      rw [hsh] at hx
      rcases Set.mem_insert_iff.1 hx with e | e
      · subst e; exact Or.inr ⟨rfl, rfl, hneed heq⟩
      · exact hnew x e
    · change m ∈ (lstep H A s J N pk (image A s) own _ u.2).2.approved at hm
      rw [happ'] at hm
      rcases List.mem_cons.1 hm with e | e
      · exact Or.inr e
      · exact happ m e
    · show L0.settled ≤ (lstep H A s J N pk (image A s) own _ u.2).2.settled
      rw [hset']; omega
    · exfalso; exact absurd hAns.1 (by omega)
  · have href := lstep_refuse (H := H) (A := A) (s := s) (J := J) (N := N) (own := own) (pk := pk) (image A s) u.2 S.msg ν
      ((n.pieces (label (muOf H pk S.msg)) ν).2 a) fun r'' h'' hh'' => hAns ⟨hh''.1, hh''.2.2⟩
    rw [href]
    have hC1 : u.1.shown (label (muOf H pk S.msg)) (ν, a) = none := hC.1
    have hsame : update u.1.shown (label (muOf H pk S.msg)) (update (u.1.shown (label (muOf H pk S.msg))) (ν, a) none) =
        u.1.shown := by
      rw [← hC1, update_eq_self, update_eq_self]
    simp only [hsame]
    refine ⟨hT, hb, hh, hk, ⟨r, hr, hr0, Or.inr (Or.inr hAns)⟩, hsub, hnew, fun m hm => ?_, hset, hcap⟩
    rcases List.mem_cons.1 hm with e | e
    · exact Or.inr e
    · exact happ m e
end AStep2

/-! ## All requests for one nonce -/
section NeedAttempts
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

theorem needed_lt_of_not_acond {F : Pieces} {S : Session} {ν : Index} {c : ℕ} (h : ¬ ACond H A s pk F S ν c) (a : Index)
    (ha : Needed H A s pk F S ν a) : (a : ℕ) < c := by
  simp only [ACond, not_or, not_and, not_exists, not_forall, not_not] at h
  rcases ha with ⟨ri, hri, hlt⟩ | ⟨hh, hnb⟩
  · have := h.1 ri hri; omega
  · obtain ⟨a', ha', hp⟩ := h.2 hh
    by_contra hge
    have hlt : a' < a := by
      have h1 : (a' : ℕ) < (a : ℕ) := by omega
      exact h1
    exact hnb a' hlt hp

variable (H A s J N pk Hd) in
/-- What holds after the simulator's requests for nonce `ν` of a session, from the state `(st, L)`. -/
def APost (F : Pieces) (S : Session) (ν : Index) (st : SimState) (L : Listed.State) (q : SimState × Listed.State) :
    Prop :=
  Tables H A s J F Hd q.1 q.2 ∧ q.1.book = st.book ∧ q.1.held = st.held ∧
  (∀ k, k ≠ (muOf H pk S.msg, (ν : ℕ)) → q.2.nonces k = L.nonces k) ∧
  (∀ r0 ∈ L.nonces (muOf H pk S.msg, (ν : ℕ)), ∃ r ∈ q.2.nonces (muOf H pk S.msg, (ν : ℕ)), r0.count ≤ r.count) ∧
  shownSet L ⊆ shownSet q.2 ∧
  (∀ x ∈ shownSet q.2, x ∈ shownSet L ∨ (x.1 = S.label H pk ∧ x.2.1 = ν ∧ Needed H A s pk F S ν x.2.2)) ∧
  (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧ L.settled ≤ q.2.settled ∧
  (N ≤ L.settled → shownSet q.2 = shownSet L) ∧
  ((∃ ν' ≥ ν, (S.items ν').isSome) → ∃ r ∈ q.2.nonces (muOf H pk S.msg, (ν : ℕ)),
    (∀ a, Needed H A s pk F S ν a → (a : ℕ) < r.count) ∨ ¬ (q.2.settled < N ∧ q.2.ResolvedBelow (muOf H pk S.msg) ν))

theorem needAttempts_spec {st : SimState} {L : Listed.State} (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (S : Session) (ν : Index) :
    APost H A s J N pk Hd (piecesOf n J own) S ν st L
      (evalPure (lstep H A s J N pk (image A s) own) (needAttempts H pk n S st ν) L) := by
  unfold needAttempts
  split_ifs with hex
  · rw [evalPure_bind, evalPure_foldlM]
    obtain ⟨hT0, hb0, hh0, -, hset0, hsh0, -, hk0, hkeep0, hsome0, happ0⟩ :=
      needNonce_spec (N := N) (own := own) (pk := pk) hT S.msg ν
    generalize evalPure (lstep H A s J N pk (image A s) own) (needNonce H pk n S.msg st ν) L = u0 at *
    have key : ∀ q, AInv H A s J N pk Hd (piecesOf n J own) S ν u0.1 u0.2 1024 q →
        APost H A s J N pk Hd (piecesOf n J own) S ν st L q := by
      intro q hfin
      obtain ⟨hTq, hbq, hhq, hkq, ⟨r, hr, hr0, hdis⟩, hsubq, hnewq, happq, hsetq, hcapq⟩ := hfin
      refine ⟨hTq, hbq.trans hb0, hhq.trans hh0, fun k hk => (hkq k hk).trans (hk0 k hk), fun r0 h0 =>
        ⟨r, hr, hr0 r0 (by rw [Option.mem_def] at h0 ⊢; exact hkeep0 r0 h0)⟩, hsh0 ▸ hsubq,
        fun x hx => hsh0 ▸ hnewq x hx, fun m hm => ?_, hset0 ▸ hsetq, fun h => (hcapq (hset0 ▸ h)).trans hsh0,
        fun _ => ⟨r, hr, ?_⟩⟩
      · rcases happq m hm with e | e
        · exact happ0 m e
        · exact Or.inr e
      · rcases hdis with h | h | h
        · exact Or.inl fun a _ => lt_of_lt_of_le a.2 h
        · exact Or.inl (needed_lt_of_not_acond h)
        · exact Or.inr h
    refine key _ (foldl_finRange_inv 1024 _ (fun p u => AInv H A s J N pk Hd (piecesOf n J own) S ν u0.1 u0.2 p u) _ ?_ ?_)
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome0
      have hr0 : ∀ r0 ∈ u0.2.nonces (muOf H pk S.msg, (ν : ℕ)), r0.count ≤ r.count := by
        intro r0 h0; rw [hr, Option.mem_def, Option.some.injEq] at h0; rw [h0]
      exact ⟨hT0, rfl, rfl, fun _ _ => rfl, ⟨r, hr, hr0, Or.inl (Nat.zero_le _)⟩, le_rfl, fun x hx => Or.inl hx,
        fun m hm => Or.inl hm, le_rfl, fun _ => rfl⟩
    · intro a u hu
      split_ifs with hC
      · rw [evalPure_bind, evalPure_call, evalPure_pure]; exact aInv_ask hu hC
      · rw [evalPure_pure]; exact aInv_skip hu hC
  · rw [evalPure_pure]
    exact ⟨hT, rfl, rfl, fun _ _ => rfl, fun r0 h0 => ⟨r0, h0, le_rfl⟩, le_rfl, fun x hx => Or.inl hx, fun m hm => Or.inl hm,
      le_rfl, fun _ => rfl, fun h => absurd h hex⟩
end NeedAttempts

/-! ## The simulator's requests for a session -/
section Top
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

theorem mem_shownSet_iff {L : Listed.State} (l : Dig) (ν b : Index) :
    (l, (ν, b)) ∈ shownSet L ↔ ∃ r ∈ L.nonces (List.ofFn l, (ν : ℕ)), (b : ℕ) < r.count := Iff.rfl

theorem needed_mem_settledSet {F : Pieces} {S : Session} {ν b : Index} (h : Needed H A s pk F S ν b) :
    (S.label H pk, (ν, b)) ∈ settledSet H A s pk F ⟨{S}, ∅, ∅⟩ := by
  refine ⟨S, Set.mem_singleton S, rfl, ?_⟩
  rcases h with h | ⟨⟨ν', hν', hs⟩, hnb⟩
  · exact Or.inr h
  · exact Or.inl ⟨⟨ν', hν', hs⟩, hnb⟩

/-- A nonce below a listed one, whose needed attempts are all settled, is resolved. -/
theorem resolved_of_needed {F : Pieces} {L : Listed.State} (hN : NoncesTrue H A s F L) {S : Session} {ν : Index}
    {r : Listed.NonceRec} (hr : L.nonces (muOf H pk S.msg, (ν : ℕ)) = some r) (hh : ∃ ν' > ν, (S.items ν').isSome)
    (hall : ∀ b, Needed H A s pk F S ν b → (b : ℕ) < r.count) : r.found.isSome ∨ r.count = 1024 := by
  obtain ⟨-, -, -, hcount, hf1, -⟩ := hN _ _ r hr
  rw [idx_val] at hf1
  by_cases hlp : ∃ b, LowPass H A s F (muOf H pk S.msg) (ν, b)
  · obtain ⟨b, hb⟩ := hlp
    obtain ⟨a', -, hst⟩ := exists_star hb
    have hlt := hall a' (Or.inr ⟨hh, hst.1⟩)
    left
    cases e : r.found with
    | none => exact absurd hst.2 (hf1 e a' hlt)
    | some bb => rfl
  · right
    push Not at hlp
    have : 1024 ≤ r.count := by
      have h := hall ⟨1023, by norm_num⟩ (Or.inr ⟨hh, fun a _ => hlp a⟩)
      simp only at h; omega
    omega

variable (H A s pk) in
/-- Every nonce below `p` that lies below a listed one has its needed attempts settled. -/
def Good (F : Pieces) (S : Session) (p : ℕ) (L : Listed.State) : Prop :=
  ∀ ν : Index, (ν : ℕ) < p → (∃ ν' ≥ ν, (S.items ν').isSome) →
    ∃ r ∈ L.nonces (muOf H pk S.msg, (ν : ℕ)), ∀ b, Needed H A s pk F S ν b → (b : ℕ) < r.count

variable (H A s J N pk Hd) in
/-- What holds after the simulator has passed the nonces below `p` of a session, from `(st, L)`. -/
def OInv (F : Pieces) (S : Session) (st : SimState) (L : Listed.State) (p : ℕ) (u : SimState × Listed.State) : Prop :=
  Tables H A s J F Hd u.1 u.2 ∧ u.1.book = st.book ∧ u.1.held = st.held ∧
  (∀ k r, L.nonces k = some r → ∃ r' ∈ u.2.nonces k, r.count ≤ r'.count) ∧
  shownSet L ⊆ shownSet u.2 ∧ (∀ x ∈ shownSet u.2, x ∈ shownSet L ∨ x ∈ settledSet H A s pk F ⟨{S}, ∅, ∅⟩) ∧
  (∀ m ∈ u.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
  (Good H A s pk F S p u.2 ∨ (N ≤ u.2.settled ∧ ∃ x ∈ settledSet H A s pk F ⟨{S}, ∅, ∅⟩, x ∉ shownSet u.2))

theorem oInv_step {S : Session} {st : SimState} {L : Listed.State} (a : Index) {u : SimState × Listed.State}
    (hu : OInv H A s J N pk Hd (piecesOf n J own) S st L a u) :
    OInv H A s J N pk Hd (piecesOf n J own) S st L (a + 1)
      (evalPure (lstep H A s J N pk (image A s) own) (needAttempts H pk n S u.1 a) u.2) := by
  obtain ⟨hT, hb, hh, hgrow, hsub, hnew, happ, hgc⟩ := hu
  obtain ⟨hT', hb', hh', hk', hkeep', hsub', hnew', happ', hset', hcap', hlast⟩ :=
    needAttempts_spec (N := N) (own := own) (pk := pk) (Hd := Hd) hT S a
  set q := evalPure (lstep H A s J N pk (image A s) own) (needAttempts H pk n S u.1 a) u.2
  have hmu : List.ofFn (S.label H pk) = muOf H pk S.msg := ofFn_label_muOf H pk S.msg
  refine ⟨hT', hb'.trans hb, hh'.trans hh, fun k r hr => ?_, hsub.trans hsub', fun x hx => ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨r1, hr1, hc1⟩ := hgrow k r hr
    by_cases e : k = (muOf H pk S.msg, (a : ℕ))
    · subst e
      obtain ⟨r2, hr2, hc2⟩ := hkeep' r1 hr1
      exact ⟨r2, hr2, hc1.trans hc2⟩
    · exact ⟨r1, by rw [hk' k e]; exact hr1, hc1⟩
  · rcases hnew' x hx with h | ⟨h1, h2, h3⟩
    · exact hnew x h
    · right
      have : x = (S.label H pk, (a, x.2.2)) := by rw [← h1, ← h2]
      rw [this]; exact needed_mem_settledSet h3
  · rcases happ' m hm with e | e
    · exact happ m e
    · exact Or.inr e
  · rcases hgc with hg | ⟨hN, x, hx, hxn⟩
    · by_cases hex : ∃ ν' ≥ a, (S.items ν').isSome
      · obtain ⟨r, hr, hdis⟩ := hlast hex
        have hR : q.2.ResolvedBelow (muOf H pk S.msg) a := by
          intro ν'' hν''
          have hν1024 : ν'' < 1024 := lt_trans hν'' a.2
          have hne : (muOf H pk S.msg, ν'') ≠ (muOf H pk S.msg, (a : ℕ)) := fun e => by
            have := (Prod.mk.inj e).2; omega
          obtain ⟨ex, hexl, hexs⟩ := hex
          obtain ⟨r'', hr'', hall⟩ := hg ⟨ν'', hν1024⟩ hν'' ⟨ex, le_trans (Fin.le_def.2 (le_of_lt hν'')) hexl, hexs⟩
          refine ⟨r'', by rw [hk' _ hne]; exact hr'', ?_⟩
          exact resolved_of_needed hT.1 (Option.mem_def.1 hr'')
            ⟨ex, lt_of_lt_of_le (show (⟨ν'', hν1024⟩ : Index) < a from hν'') hexl, hexs⟩ hall
        by_cases hall : ∀ b, Needed H A s pk (piecesOf n J own) S a b → (b : ℕ) < r.count
        · left
          intro ν hν hexν
          rcases Nat.lt_succ_iff_lt_or_eq.1 hν with hlt | heq
          · obtain ⟨r', hr', h'⟩ := hg ν hlt hexν
            have hne : (muOf H pk S.msg, (ν : ℕ)) ≠ (muOf H pk S.msg, (a : ℕ)) := fun e => by
              have := (Prod.mk.inj e).2; omega
            exact ⟨r', by rw [hk' _ hne]; exact hr', h'⟩
          · have : ν = a := Fin.ext heq
            subst this; exact ⟨r, hr, hall⟩
        · right
          have hNq : N ≤ q.2.settled := by
            rcases hdis with h | h
            · exact absurd h hall
            · by_contra hlt; exact h ⟨by omega, hR⟩
          push Not at hall
          obtain ⟨b, hbn, hbc⟩ := hall
          refine ⟨hNq, (S.label H pk, (a, b)), needed_mem_settledSet hbn, ?_⟩
          intro hmem
          rw [mem_shownSet_iff, hmu] at hmem
          obtain ⟨r', hr', hlt⟩ := hmem
          rw [hr, Option.mem_def, Option.some.injEq] at hr'
          subst hr'; omega
      · left
        intro ν hν hexν
        rcases Nat.lt_succ_iff_lt_or_eq.1 hν with hlt | heq
        · obtain ⟨r', hr', h'⟩ := hg ν hlt hexν
          have hne : (muOf H pk S.msg, (ν : ℕ)) ≠ (muOf H pk S.msg, (a : ℕ)) := fun e => by
            have := (Prod.mk.inj e).2; omega
          exact ⟨r', by rw [hk' _ hne]; exact hr', h'⟩
        · have : ν = a := Fin.ext heq
          subst this; exact absurd hexν hex
    · right
      refine ⟨le_trans hN hset', x, hx, ?_⟩
      rw [hcap' hN]; exact hxn
end Top

/-! ## The two claims -/
section Main
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

/-- **A session for attempts.** After the simulator's requests for a session that starts, the tables are true, the new
settled attempts are ones that the session needs, and either every attempt that the session lists is settled and its
label has its item tags, or the cap is spent with a needed attempt left unsettled. -/
theorem settle_attempts {st : SimState} {L : Listed.State} (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (S : Session) (hS : Starts H pk J st.book S) :
    let q := evalPure (lstep H A s J N pk (image A s) own) (needValuesE H pk J n Hd (.attempts S) st) L
    Tables H A s J (piecesOf n J own) Hd q.1 q.2 ∧ q.1.book = st.book ∧
    q.1.held = (addHeld S (S.label H pk) st (hdAt Hd (S.label H pk))).held ∧
    (∀ x ∈ shownSet q.2, x ∈ shownSet L ∨ x ∈ settledSet H A s pk (piecesOf n J own) ⟨{S}, ∅, ∅⟩) ∧
    (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
    (∀ S', Covered H pk Hd st L S' → Covered H pk Hd q.1 q.2 S') ∧
    (Covered H pk Hd q.1 q.2 S ∨
      (N ≤ q.2.settled ∧ ∃ x ∈ settledSet H A s pk (piecesOf n J own) ⟨{S}, ∅, ∅⟩, x ∉ shownSet q.2)) := by
  dsimp only
  simp only [needValuesE]
  rw [if_pos hS, evalPure_bind, evalPure_foldlM, evalPure_pure]
  have hfold := foldl_finRange_inv 1024
    (fun u ν => evalPure (lstep H A s J N pk (image A s) own) (needAttempts H pk n S u.1 ν) u.2)
    (OInv H A s J N pk Hd (piecesOf n J own) S st L) (st, L)
    ⟨hT, rfl, rfl, fun k r hr => ⟨r, hr, le_rfl⟩, le_rfl, fun x hx => Or.inl hx, fun m hm => Or.inl hm,
      Or.inl fun ν hν => absurd hν (Nat.not_lt_zero _)⟩
    fun a u hu => oInv_step a hu
  generalize List.foldl (fun u ν => evalPure (lstep H A s J N pk (image A s) own) (needAttempts H pk n S u.1 ν) u.2)
    (st, L) (List.finRange 1024) = q at hfold ⊢
  obtain ⟨hTq, hbq, hhq, hgrow, hsub, hnew, happ, hgc⟩ := hfold
  set l := S.label H pk
  have hheld : ∀ l' i, q.1.held l' i = none ∨ q.1.held l' i = some (hdAt Hd l' i) := hTq.2.2.2.1
  have hnewheld : ∀ i, S.Reads i → (addHeld S l q.1 (hdAt Hd l)).held l i = some (hdAt Hd l i) := by
    intro i hi
    simp only [addHeld, update_self]
    split_ifs with h
    · rfl
    · rcases hheld l i with h0 | h0
      · exact absurd ⟨hi, h0⟩ h
      · exact h0
  have hkeep : ∀ l' i, (addHeld S l q.1 (hdAt Hd l)).held l' i = none ∨
      (addHeld S l q.1 (hdAt Hd l)).held l' i = some (hdAt Hd l' i) := by
    intro l' i
    simp only [addHeld]
    by_cases e : l' = l
    · subst e; rw [update_self]
      split_ifs with h
      · right; rfl
      · exact hheld _ i
    · rw [update_of_ne e]; exact hheld l' i
  have hTn : Tables H A s J (piecesOf n J own) Hd (addHeld S l q.1 (hdAt Hd l)) q.2 := by
    obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := hTq
    exact ⟨h1, h2, h3, hkeep, h5, h6, h7⟩
  have hmono : ∀ l' i, q.1.held l' i ≠ none → (addHeld S l q.1 (hdAt Hd l)).held l' i = q.1.held l' i := by
    intro l' i h
    simp only [addHeld]
    by_cases e : l' = l
    · subst e; rw [update_self, if_neg (fun hh => h hh.2)]
    · rw [update_of_ne e]
  have hcov : ∀ S', Covered H pk Hd st L S' → Covered H pk Hd (addHeld S l q.1 (hdAt Hd l)) q.2 S' := by
    rintro S' ⟨hcl, hci⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hmono _ i (by rw [hhq, hcl i hi]; exact Option.some_ne_none _), hhq, hcl i hi]
    · obtain ⟨r, hr, hlt⟩ := hci i hi
      obtain ⟨r', hr', hc⟩ := hgrow _ r (Option.mem_def.1 hr)
      exact ⟨r', hr', lt_of_lt_of_le hlt hc⟩
  refine ⟨hTn, hbq, by simp only [addHeld, hhq], hnew, happ, hcov, ?_⟩
  rcases hgc with hg | hcap
  · left
    refine ⟨fun i hi => hnewheld i hi, fun i hi => ?_⟩
    obtain ⟨ri, hri, hlo, hhi⟩ := hi
    obtain ⟨r, hr, hall⟩ := hg i.1 i.1.2 ⟨i.1, le_rfl, Option.isSome_iff_exists.2 ⟨ri, hri⟩⟩
    exact ⟨r, hr, hall i.2 (Or.inl ⟨ri, hri, hhi⟩)⟩
  · exact Or.inr hcap
end Main

section Main2
variable {H : Bytes → Out} {A : Mat} {s : Pair} {J : Party} {N : ℕ} {n : Named}
  {own : Dig → Index → NoncePiece × (Index → AttemptPiece)} {pk : PK} {Hd : Dig → Party → Item → Poly → Tag}

variable (H A s J pk Hd) in
/-- What holds after the simulator has asked for the listed nonces below `p` of a session, from `(st, L)`. -/
def NInv (F : Pieces) (S : Session) (st : SimState) (L : Listed.State) (p : ℕ) (u : SimState × Listed.State) : Prop :=
  Tables H A s J F Hd u.1 u.2 ∧ u.1.book = st.book ∧ u.1.held = st.held ∧ shownSet u.2 = shownSet L ∧
  (∀ k r, L.nonces k = some r → u.2.nonces k = some r) ∧ (∀ m ∈ u.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
  ∀ ν : Index, (ν : ℕ) < p → (S.items ν).isSome → (u.2.nonces (muOf H pk S.msg, (ν : ℕ))).isSome

/-- **A session for nonces.** After the simulator's requests for a session with distinct roles, the tables are true,
nothing new is settled, and every listed nonce exists. -/
theorem settle_nonces {st : SimState} {L : Listed.State} (hT : Tables H A s J (piecesOf n J own) Hd st L)
    (S : Session) (hD : S.Distinct) :
    let q := evalPure (lstep H A s J N pk (image A s) own) (needValuesE H pk J n Hd (.nonces S) st) L
    Tables H A s J (piecesOf n J own) Hd q.1 q.2 ∧ q.1.book = st.book ∧ q.1.held = st.held ∧ shownSet q.2 = shownSet L ∧
    (∀ k r, L.nonces k = some r → q.2.nonces k = some r) ∧ (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
    (∀ ν, (S.items ν).isSome → (q.2.nonces (muOf H pk S.msg, (ν : ℕ))).isSome) := by
  dsimp only
  simp only [needValuesE]
  rw [if_pos hD, evalPure_foldlM]
  have key : ∀ q, NInv H A s J pk Hd (piecesOf n J own) S st L 1024 q →
      Tables H A s J (piecesOf n J own) Hd q.1 q.2 ∧ q.1.book = st.book ∧ q.1.held = st.held ∧
      shownSet q.2 = shownSet L ∧ (∀ k r, L.nonces k = some r → q.2.nonces k = some r) ∧
      (∀ m ∈ q.2.approved, m ∈ L.approved ∨ m = S.msg) ∧
      (∀ ν, (S.items ν).isSome → (q.2.nonces (muOf H pk S.msg, (ν : ℕ))).isSome) :=
    fun q h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun ν hν => h.2.2.2.2.2.2 ν ν.2 hν⟩
  refine key _ (foldl_finRange_inv 1024 _ (NInv H A s J pk Hd (piecesOf n J own) S st L) _
    ⟨hT, rfl, rfl, rfl, fun _ _ h => h, fun m hm => Or.inl hm, fun ν hν => absurd hν (Nat.not_lt_zero _)⟩ ?_)
  intro a u hu
  obtain ⟨hTu, hbu, hhu, hshu, hku, happu, hsomeu⟩ := hu
  split_ifs with hl
  · obtain ⟨hT', hb', hh', -, -, hsh', -, hk', hkeep', hsome', happ'⟩ :=
      needNonce_spec (N := N) (own := own) (pk := pk) (Hd := Hd) hTu S.msg a
    refine ⟨hT', hb'.trans hbu, hh'.trans hhu, hsh'.trans hshu, fun k r hr => ?_, fun m hm => ?_, fun ν hν hνl => ?_⟩
    · by_cases e : k = (muOf H pk S.msg, (a : ℕ))
      · subst e; exact hkeep' r (hku _ r hr)
      · rw [hk' k e]; exact hku k r hr
    · rcases happ' m hm with e | e
      · exact happu m e
      · exact Or.inr e
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hν with hlt | heq
      · have hne : (muOf H pk S.msg, (ν : ℕ)) ≠ (muOf H pk S.msg, (a : ℕ)) := fun e => by
          have := (Prod.mk.inj e).2; omega
        rw [hk' _ hne]; exact hsomeu ν hlt hνl
      · have : ν = a := Fin.ext heq
        subst this; exact hsome'
  · rw [evalPure_pure]
    refine ⟨hTu, hbu, hhu, hshu, hku, happu, fun ν hν hνl => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hν with hlt | heq
    · exact hsomeu ν hlt hνl
    · have : ν = a := Fin.ext heq
      subst this; exact absurd hνl hl
end Main2

end Stateless.Sessions
