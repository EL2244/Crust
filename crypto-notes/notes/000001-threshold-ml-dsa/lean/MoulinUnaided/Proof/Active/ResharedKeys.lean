import MoulinUnaided.Proof.Active.ChainPath
/-! # A path under keys from many exchanges on the true ciphertexts -/
noncomputable section
namespace MoulinUnaided.Crossed
open Classical Function Common Common.Channels MoulinUnaided.Played
open KeyChain (Plan Context InnerAns)
open scoped ENNReal
variable {O K₀ K X Y Z : Type} {RO : O → Type} {π : Plan} {κ : Capsule K₀} {σ : Slots}

/-- Some keys and encapsulations decapsulate rightly in `m` given slots. -/
theorem right_all {m : ℕ} (a : Fin m → Fin σ.n) (h : m * κ.failure < 1) : ∃ w ∈ (drawAll (κ := κ) (σ := σ)).support,
    ∀ k, κ.decaps (w.1 (σ.host (a k))).2 (w.2 (a k)).1 = (w.2 (a k)).2 := by_contra fun n => by
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have := (mean_ind_mono (drawAll (κ := κ) (σ := σ)) (E := fun _ => True) (E' := fun w => ∃ k ∈ Finset.univ,
    κ.decaps (w.1 (σ.host (a k))).2 (w.2 (a k)).1 ≠ (w.2 (a k)).2) fun w q _ => by
      by_contra c; push Not at c; exact n ⟨w, q, fun k => c k (Finset.mem_univ _)⟩).trans (mean_ind_exists_le ..)
  simp only [fails, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
  rw [mean_const, show ind True = 1 by simp [ind], ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal] at this
  linarith
variable [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → π.Id)
  (F₀ : K₀ → Half κ σ (Context π κ σ Z) → K) (F : K → X ⊕ π.Lab → Y × K) (hashed : π.H → X) (o : (z : O) → RO z)
  (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
/-- The key of a side on the drawn keys and encapsulations `w`. -/
def sideKey (s : Side π) (p : Held κ σ) : K := F₀ (w.2 p.slot).2 (.inr (.inr (π.origin s.1, s.2, p.both))) +
  F₀ (κ.decaps (w.1 p.host).2 (p.from !s.2)) (.inr (.inr (π.origin s.1, !s.2, p.both)))
/-- The real game on `w`, along a path that is never lost. -/
def onKeys : Host (OuterAns π κ σ RO Z K Y) (Holds π κ σ)
  | .inl (.inl z), T, r, T' => r = o z ∧ T' = T
  | .inl (.inr (.inl (.send t))), T, r, T' => r = (w.2 t).1 ∧ T' = T
  | .inl (.inr (.inl .keys)), _, _, _ | .inl (.inr (.inl (.half ..))), _, _, _ => False
  | .inl (.inr (.inr (s, a, u, c))), T, _, T' => Free party T s a u ∧ T' = update T s (held s a u (w.2 a).1 c)
  | .inr (b, x), T, r, T' => T' = T ∧ ∃ k p, π.root x = some k ∧ T (k.1, b) = some p ∧ r = stream F hashed (sideKey F₀ w (k.1, b) p) k.1 k.2 x
variable {party F₀ F hashed o w}
theorem chance_walk {D : Reader π κ σ O RO Z K Y} {ν : (z : O) → PMF (RO z)} (ho : ∀ z, o z ∈ (ν z).support)
    (hw : w ∈ (drawAll (κ := κ) (σ := σ)).support) {T'} (r : Walk (onKeys party F₀ F hashed o w) D (fun _ => none) True T') :
    0 < chance party F₀ F hashed D (.random ν) := by
  let below : Host (InnerAns κ σ RO Z K (Use π κ σ) Y) Unit := fun y t r t' =>
    Walk (still o) (keyed F hashed F₀ w (fun _ p => (w.2 p.slot).2) y) t r t'
  obtain ⟨⟨T, _⟩, r, l, -⟩ := r.sim (h' := atop below (gate party)) (I := fun u T => ¬ T.1.2 ∧ T.1.1 = u)
    (fun y u r u₁ ⟨⟨T, lost⟩, _⟩ ⟨l, sl⟩ m => by
      dsimp only at l sl; subst sl
      rcases y with (z | (_ | t | _) | ⟨s, a, v, c⟩) | ⟨c, x⟩
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.call rfl) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨rfl, rfl⟩ := m
        exact ⟨(_, ()), .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · exact m.elim
      · obtain ⟨f, rfl⟩ := m
        exact ⟨((_, lost), ()), by simp only [atop, gate, if_pos f]; exact .ask _ () (.ret _ _) (.ret _ _), l, rfl⟩
      · obtain ⟨rfl, k, p, root, e, rfl⟩ := m
        refine ⟨((_, lost), ()), ?_, l, rfl⟩
        simp only [atop, gate, root, e, Option.bind_some, Option.map_some]
        exact Walk.ask (h := below) _ () (.ret _ _) (.ret _ _)) ((fun _ => none, False), ()) ⟨id, rfl⟩
  have g : Walk below (gated party D) () True () := by
    have := (Walk.serve r).map fun r => r.1 ∧ ¬ r.2.2
    rwa [show (True ∧ ¬ T.2) = True from eq_true ⟨trivial, l⟩] at this
  rw [chance, real_eq]
  exact Walk.pos ho (.draw w hw g.via)
variable (w) in
/-- What both sides of `s` hold after an exchange on the slots `a` and `b` with the true ciphertexts. -/
def met (T : Holds π κ σ) (s : π.S) (a b : Fin σ.n) : Holds π κ σ :=
  update (update T (s, false) (some ⟨a, σ.host b, (w.2 a).1, (w.2 b).1⟩)) (s, true) (some ⟨b, σ.host a, (w.2 a).1, (w.2 b).1⟩)
omit [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem met_free {T : Holds π κ σ} {s a b} (ha : party (σ.host a) = (π.ends (π.origin s)).2) (hb : party (σ.host b) = (π.ends (π.origin s)).1)
    (ne : σ.host a ≠ σ.host b) (no : ∀ d, T (s, d) = none) (new : ∀ t, ∀ p ∈ T t, p.slot ≠ a ∧ p.slot ≠ b) :
    Free party T (s, false) a (σ.host b) ∧ Free party (update T (s, false) (held (s, false) a (σ.host b) (w.2 a).1 (w.2 b).1)) (s, true) b (σ.host a) :=
  ⟨⟨no _, hb, ha, ne, fun t p e => (new t p e).1⟩, (update_of_ne (by simp) ..).trans (no _), ha, hb, ne.symm, fun t p e => by
    rcases held_get e with ⟨-, rfl⟩ | ⟨-, e⟩; exacts [fun c => ne (congrArg σ.host c), (new t p e).2]⟩
omit [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem met_get {T : Holds π κ σ} {s a b t p} (e : met w T s a b t = some p) : t.1 = s ∧ (p.slot = a ∨ p.slot = b) ∨ T t = some p := by
  rcases held_get e with ⟨rfl, rfl⟩ | ⟨-, e⟩
  · exact .inl ⟨rfl, .inr rfl⟩
  rcases held_get e with ⟨rfl, rfl⟩ | ⟨-, e⟩
  exacts [.inl ⟨rfl, .inl rfl⟩, .inr e]
omit [Fintype K] [Fintype Y] [Inhabited Y] [AddCommGroup K] [Fintype K₀] [Inhabited K₀] in
theorem met_ne {T : Holds π κ σ} {s s' a b} (ne : s' ≠ s) (d) : met w T s a b (s', d) = T (s', d) :=
  (update_of_ne (fun c => ne (congrArg Prod.fst c)) ..).trans (update_of_ne (fun c => ne (congrArg Prod.fst c)) ..)
omit [Fintype K] [Fintype Y] [Inhabited Y] [Fintype K₀] [Inhabited K₀] in
/-- Both sides hold one key. -/
theorem met_key {T : Holds π κ σ} {s a b} (da : κ.decaps (w.1 (σ.host a)).2 (w.2 a).1 = (w.2 a).2)
    (db : κ.decaps (w.1 (σ.host b)).2 (w.2 b).1 = (w.2 b).2) : ∃ k, ∀ d, ∃ p, met w T s a b (s, d) = some p ∧ sideKey F₀ w (s, d) p = k := by
  refine ⟨F₀ (w.2 a).2 (.inr (.inr (π.origin s, false, (w.2 a).1, (w.2 b).1))) + F₀ (w.2 b).2 (.inr (.inr (π.origin s, true, (w.2 a).1, (w.2 b).1))),
    fun d => ?_⟩
  cases d
  · exact ⟨_, (update_of_ne (by simp) ..).trans (update_self ..), congrArg (fun x => _ + F₀ x _) db⟩
  · exact ⟨_, update_self .., (congrArg (fun x => _ + F₀ x _) da).trans (add_comm ..)⟩
end MoulinUnaided.Crossed
