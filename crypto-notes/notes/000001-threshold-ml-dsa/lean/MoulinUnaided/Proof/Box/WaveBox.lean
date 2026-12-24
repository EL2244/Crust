import MoulinUnaided.Proof.Box.WaveFrame
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
variable {G : Setup} {O : Table} {U α β : Type}

theorem onBox_each_inv [Fintype U] [Nonempty U] : ∀ (n : ℕ) (p : Fin n → Boxed β) (g : Fin n → U → β)
    (Inv : ℕ → List KeyState → Prop), (∀ (i : Fin n) l, Inv i l →
      ∃ l', onBox G O (p i) l = (unif U).map (fun u => (g i u, l')) ∧ Inv (i + 1) l') →
    ∀ l, Inv 0 l → ∃ l', onBox G O (each n p) l = (unif (Fin n → U)).map (fun u => (fun i => g i (u i), l')) ∧ Inv n l'
  | 0, _, _, _, _, l, h => ⟨l, ext_mean fun F => by
      rw [each, onBox_pure, mean_pure, mean_map, mean_congr _ fun u _ => congrArg (fun v => F (v, l))
        (Subsingleton.elim _ Fin.elim0), mean_const], h⟩
  | n + 1, p, g, Inv, step, l, h => by
    obtain ⟨l1, e1, h1⟩ := step 0 l h
    obtain ⟨l2, e2, h2⟩ := onBox_each_inv n (fun i => p i.succ) (fun i => g i.succ) (fun k => Inv (k + 1))
      (fun i => step i.succ) l1 h1
    refine ⟨l2, ext_mean fun F => ?_, h2⟩
    rw [mean_map, ← mean_unif_equiv (Fin.consEquiv fun _ => U), mean_unif_prod]
    simp only [each, onBox_bind, e1, e2, mean_bind, mean_map, onBox_pure, mean_pure]
    refine mean_congr _ fun a _ => mean_congr _ fun v _ => congrArg (fun w => F (w, l2)) (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
def place (i : Tn) : ℕ := 4 * i.1 + i.2
theorem onBox_onTries [Fintype U] [Nonempty U] (x : Tn → Option α) (f : Tn → α → Boxed β) (g : Tn → α → U → β)
    (Inv : ℕ → List KeyState → Prop) (skip : ∀ k l, Inv k l → Inv (k + 1) l)
    (step : ∀ i l, ∀ y ∈ x i, Inv (place i) l →
      ∃ l', onBox G O (f i y) l = (unif U).map (fun u => (g i y u, l')) ∧ Inv (place i + 1) l') (l) (h : Inv 0 l) :
    ∃ l', onBox G O (onAttempts x f) l = (unif (Tn → U)).map (fun u => (fun i => (x i).map (g i · (u i)), l')) ∧ Inv 32 l' := by
  obtain ⟨l', e, h'⟩ := onBox_each_inv (G := G) (O := O) 8
    (fun b => each 4 fun i => (x (b, i)).elim (pure none) fun y => some <$> f (b, i) y)
    (fun b (u : Fin 4 → U) i => (x (b, i)).map (g (b, i) · (u i))) (fun k => Inv (4 * k)) (fun b l h =>
      onBox_each_inv 4 _ (fun i u => (x (b, i)).map (g (b, i) · u)) (fun k => Inv (4 * b + k)) (fun i l h => by
        cases hx : x (b, i) with
        | none => exact ⟨l, ext_mean fun F => by simp, skip _ _ h⟩
        | some y =>
          obtain ⟨l', e, h'⟩ := step (b, i) l y hx h
          exact ⟨l', by rw [Option.elim, onBox_map, e, PMF.map_comp]; rfl, h'⟩) l h) l h
  refine ⟨l', ext_mean fun F => ?_, h'⟩
  rw [onAttempts, onBox_map, e, mean_map, mean_map, mean_map, ← mean_unif_equiv (Equiv.curry (Fin 8) (Fin 4) U)]
  rfl

theorem get_put (t : Moulin.Proof.Box.Attempts) (no no' : ℕ) (i i' : Fin 4) (τ : Moulin.Proof.Box.Attempt) : (t.put no i τ).get no' i' =
    if no' = no ∧ i' = i then (t.get no i).map fun _ => τ else t.get no' i' := by
  obtain ⟨bs, mus⟩ := t
  simp only [Attempts.put, Attempts.get]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : k = no <;> by_cases e' : no' = k <;> by_cases e'' : i' = i <;>
      simp_all [List.lookup_cons, beq_eq_decide, eq_comm]
structure Kept (k0 : KeyState) (r : ℕ) (S : Finset Tn) (k : ℕ) (t : Moulin.Proof.Box.Attempts) : Prop where
  same : ∀ no i, (t.get no i).map bare = (k0.tries.get no i).map bare
  later : ∀ i, k ≤ place i → t.get (blockNo r i) i.2 = k0.tries.get (blockNo r i) i.2
  mus : t.mus.length ≤ k0.tries.mus.length + #{i ∈ S | place i < k}
def Along (D : Duo G) (of r : ℕ) (S : Finset Tn) (k : ℕ) (l : List KeyState) : Prop :=
  ∃ t, l = D.2.set of { D.holder of with tries := t } ∧ Kept (D.holder of) r S k t
variable {D : Duo G} {of r k : ℕ} {S : Finset Tn} {l : List KeyState}
theorem Along.zero (h : of < D.2.length) : Along D of r S 0 D.2 :=
  ⟨(D.holder of).tries, by
    show D.2 = D.2.set of (D.holder of)
    simp [Duo.holder, h], fun _ _ => rfl, fun _ _ => rfl, Nat.le_add_right ..⟩
theorem count_le (S : Finset Tn) (k : ℕ) : #{i ∈ S | place i < k} ≤ #{i ∈ S | place i < k + 1} :=
  card_le_card (monotone_filter_right _ fun _ _ h => Nat.lt_succ_of_lt h)
theorem Along.skip (h : Along D of r S k l) : Along D of r S (k + 1) l :=
  let ⟨t, e, h⟩ := h
  ⟨t, e, h.same, fun i hi => h.later i (Nat.le_of_succ_le hi), h.mus.trans (Nat.add_le_add_left (count_le S k) _)⟩
theorem Along.alike (h : Along D of r S k l) (m : Sim G) : Alike D (m, l) := fun of' => by
  obtain ⟨t, rfl, h⟩ := h
  by_cases e : of = of' ∧ of < D.2.length
  · obtain ⟨rfl, hl⟩ := e
    have e : Duo.holder (m, D.2.set of { D.holder of with tries := t }) of = { D.holder of with tries := t } := by
      simp [Duo.holder, hl]
    refine ⟨by rw [e], by rw [e], fun r i => ?_⟩
    simp only [Duo.try, e, ← Option.getD_map bare, h.same]
  · have e : Duo.holder (m, D.2.set of { D.holder of with tries := t }) of' = D.holder of' := by
      by_cases e' : of = of'
      · rw [List.set_eq_of_length_le (Nat.le_of_not_lt fun h => e ⟨e', h⟩)]; rfl
      · simp [Duo.holder, List.getD_eq_getElem?_getD, List.getElem?_set_ne e']
    exact ⟨by rw [e], by rw [e], fun r i => by simp only [Duo.try, e]⟩
def Gives (G : Setup) (O : Table) (k0 : KeyState) (pk : PK) (t : Moulin.Proof.Box.Attempts) (no : ℕ) (i : Fin 4) (τ : Moulin.Proof.Box.Attempt)
    (u : Use) (v : u.Value) : Prop := ∃ st mus, mus.length ≤ t.mus.length + 1 ∧
  fixed O (Box.use G.caps hash k0.cls.row k0.s pk u t) =
    PMF.pure (some (v, { t.put no i { τ with stage := st } with mus := mus }))
theorem Along.use {i : Tn} (h : Along D of r S (place i) l) (hl : of < D.2.length) {pk : PK} {T : Vec 6 Fq}
    (live : (D.holder of).live = some (pk, T)) (hi : i ∈ S) {τ : Moulin.Proof.Box.Attempt}
    (hτ : (D.holder of).tries.get (blockNo r i) i.2 = some τ) {u : Use} {v : u.Value} (d : u.Value)
    (hu : ∀ t : Moulin.Proof.Box.Attempts, t.get (blockNo r i) i.2 = some τ → t.mus.length < (D.holder of).tries.mus.length + #S →
      Gives G O (D.holder of) pk t (blockNo r i) i.2 τ u v) :
    ∃ l', onBox G O (under of (.use u) d) l = PMF.pure (v, l') ∧ Along D of r S (place i + 1) l' := by
  obtain ⟨t, rfl, h⟩ := h
  have ht := (h.later i le_rfl).trans hτ
  have lt : #{j ∈ S | place j < place i} < #{j ∈ S | place j < place i + 1} :=
    card_lt_card ⟨monotone_filter_right _ fun _ _ h => Nat.lt_succ_of_lt h, fun hs => by simpa using hs (by simp [hi] : i ∈ _)⟩
  obtain ⟨st, mus, hm, e⟩ := hu t ht (h.mus.trans_lt (Nat.add_lt_add_left (lt.trans_le (card_filter_le ..)) _))
  refine ⟨_, ?_, { t.put (blockNo r i) i.2 { τ with stage := st } with mus := mus }, rfl, fun no j => ?_, fun j hj => ?_,
    hm.trans (by have := h.mus; omega)⟩
  · rw [onBox_under O _ (List.getElem?_set_self hl)]
    simp only [Box.step, live, hash_eq, fixed_map, e, PMF.pure_map, Option.map_some, Option.elim, List.set_set]
  · show ((t.put _ _ _).get no j).map bare = _
    rw [get_put, ← h.same]
    split_ifs with e
    · rw [e.1, e.2, ht]; rfl
    · rfl
  · show (t.put _ _ _).get _ _ = _
    rw [get_put, if_neg, h.later j (Nat.le_of_succ_le hj)]
    rintro ⟨e1, e2⟩
    simp only [blockNo, place, e2] at e1 hj
    omega
variable {k0 : KeyState} {pk : PK} {t : Moulin.Proof.Box.Attempts} {no : ℕ} {i : Fin 4} {τ : Moulin.Proof.Box.Attempt} (ht : t.get no i = some τ)
include ht
theorem gives_next1 (hs : τ.stage = .made) (hm : t.mus.length < G.N) (m aw sh) :
    Gives G O k0 pk t no i τ (.commit no i m aw sh) (Common.image pk.A τ.y) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  cases hs
  refine ⟨.opened (O.mu pk m) (Common.image pk.A y) (O.pick k0.cls.row pk.A (O.mu pk m) (digits (Common.image pk.A y) aw sh)),
    O.mu pk m :: t.mus, le_rfl, ?_⟩
  simp only [Box.use, ht, show t.mus.length < G.caps.opens from hm, if_true, fixed_bind, fixed_digest, fixed_steer,
    PMF.pure_bind, fixed_pure]
theorem gives_next2 {mu w p} (hs : τ.stage = .opened mu w p) (c) :
    Gives G O k0 pk t no i τ (.test no i c) ((logRatio k0.cls.row τ.x k0.s c : ℤ) + τ.gn + τ.gr) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  cases hs
  exact ⟨_, t.mus, Nat.le_succ _, by simp only [Box.use, ht, fixed_pure]; rfl⟩
theorem gives_next3 {mu w p gv} (hs : τ.stage = .gated mu w (some p) p.c gv) : Gives G O k0 pk t no i τ (.release no i)
    (if Accepts k0.cls.row gv τ.gr then some (modq (τ.y.1 + scale p.c k0.s.1)) else none) := by
  obtain ⟨x, gn, gr, a, e, y, st⟩ := τ
  cases hs
  exact ⟨.done, t.mus, Nat.le_succ _, by simp only [Box.use, ht, fixed_pure, if_true]; rfl⟩
end MoulinUnaided.Box.Waves
