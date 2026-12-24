import Proof.ManyKeys.Unseen
/-! A query is bad with probability at most `ε`, given what the earlier answers depend on. -/
open Sylvanite Classical ENNReal Function
noncomputable section
namespace Upgrade.ManyKeys.Key.Cells
open Scheme
variable {V : Type} {K : Key V} [Nonempty K.Draw] [Fintype V] [Inhabited V] {s : K.Past}

/-- The event `E` has probability at most `lam`, given what is seen. -/
def Thin (s : K.Past) (E : K.Cells → Prop) (lam : K.Cells → ℝ≥0∞) : Prop :=
  ∀ g : K.Cells → ℝ≥0∞, (∀ x y, Sees s x y → g x = g y) →
    Ex (uniform K.Cells) (fun ω => if E ω then g ω else 0) ≤ Ex (uniform K.Cells) fun ω => g ω * lam ω

theorem Thin.mono {E E' lam lam'} (h : Thin (K := K) s E' lam') (e : ∀ ω, E ω → E' ω) (l : ∀ ω, lam' ω ≤ lam ω) :
    Thin s E lam := fun g hg => (ex_le _ fun ω => by
      by_cases a : E ω <;> simp [a, e ω]).trans ((h g hg).trans (ex_le _ fun ω => by gcongr; exact l ω))
theorem Thin.or {E E' lam lam'} (h : Thin (K := K) s E lam) (h' : Thin s E' lam') :
    Thin s (fun ω => E ω ∨ E' ω) fun ω => lam ω + lam' ω := fun g hg => by
  simp only [mul_add, ex_add]
  refine le_trans ?_ (add_le_add (h g hg) (h' g hg))
  rw [← ex_add]
  exact ex_le _ fun ω => by by_cases a : E ω <;> by_cases b : E' ω <;> simp [a, b]
theorem Thin.none {E lam} (h : ∀ ω, ¬ E ω) : Thin (K := K) s E lam := fun g _ => ex_le _ fun ω => by simp [h ω]
theorem Thin.lens {C : Type} [Finite C] [Nonempty C] {P} (l : Lens K.Cells C P) (T : K.Cells → C → Prop) {lam}
    (hs : ∀ ω c, P ω → Sees s ω (l.set ω c)) (hT : ∀ ω c, P ω → T (l.set ω c) = T ω)
    (thin : ∀ ω, P ω → Pr (uniform C) (T ω) ≤ lam ω) : Thin s (fun ω => P ω ∧ T ω (l.get ω)) lam :=
  fun g hg => by convert l.hit T g lam (fun ω c p => (hg _ _ (hs ω c p)).symm) hT thin
theorem Thin.point {C : Type} [Fintype C] [Nonempty C] {P} (l : Lens K.Cells C P) (t : K.Cells → C)
    (hs : ∀ ω c, P ω → Sees s ω (l.set ω c)) (hT : ∀ ω c, P ω → t (l.set ω c) = t ω) :
    Thin s (fun ω => P ω ∧ l.get ω = t ω) fun _ => (Fintype.card C : ℝ≥0∞)⁻¹ :=
  .lens l (fun ω c => c = t ω) hs (fun ω c p => by rw [hT ω c p]) fun ω _ => Nat.card_eq_fintype_card (α := C) ▸ pr_one _

theorem thin_seed (a : K.Seed) (z : V) : Thin s (fun ω : K.Cells => z = ω.seed a) fun _ => (Fintype.card V : ℝ≥0∞)⁻¹ :=
  (Thin.point (P := fun _ => True) ⟨(·.seed a), (·.setSeed a), by simp, by simp [setSeed], by simp [setSeed]⟩
    (fun _ => z) (fun _ c _ => sees_seed a c) fun _ _ _ => rfl).mono (fun _ h => ⟨trivial, h.symm⟩) fun _ => le_rfl

theorem thin_bg {i} [Fintype (K.toScheme.Out i)] [Nonempty (K.toScheme.Out i)] (h : ¬ Queried s i) (P : K.Cells → Prop)
    (t : K.Cells → K.toScheme.Out i) (f : ∀ ω c, P ω → ω.found = (ω.setBg i c).found)
    (n : ∀ ω, P ω → ∀ k c, ω.Searched k c → .ctr k (ω.msg k) c ≠ i)
    (keep : ∀ x y, Sees s x y → P x → P y ∧ t y = t x) :
    Thin s (fun ω => P ω ∧ ω.bg i = t ω) fun _ => (Fintype.card (K.toScheme.Out i) : ℝ≥0∞)⁻¹ :=
  .point (P := P) ⟨(·.bg i), (·.setBg i), fun ω c p => (keep _ _ (sees_bg h (f ω c p) (n ω p)) p).1, by simp [setBg],
    by simp [setBg]⟩ t (fun ω c p => sees_bg h (f ω c p) (n ω p)) fun ω c p => (keep _ _ (sees_bg h (f ω c p) (n ω p)) p).2

theorem thin_input (t : K.Tw) (x) : Thin s (fun ω : K.Cells => ω.Honest t x ∧ ∃ i, ¬ ω.Pub (K.ins t i))
    fun _ => (Fintype.card V : ℝ≥0∞)⁻¹ := by
  by_cases n : Nonempty (Fin (K.ar t))
  swap; · exact .none fun _ ⟨_, i, _⟩ => n ⟨i⟩
  let i (ω : K.Cells) := epsilon fun i => ¬ ω.Pub (K.ins t i)
  have hi : ∀ ω : K.Cells, (∃ i, ¬ ω.Pub (K.ins t i)) → ¬ ω.Pub (K.ins t (i ω)) := fun ω => epsilon_spec
  have hs := fun ω c p => sees_v (s := s) (hi ω p) c
  have e : ∀ (ω : K.Cells) c, (∃ i, ¬ ω.Pub (K.ins t i)) → i (ω.setV (K.ins t (i ω)) c) = i ω := fun ω c p => by simp only [i, ← (hs ω c p).pub]
  refine (Thin.point (P := fun ω => ∃ i, ¬ ω.Pub (K.ins t i)) ⟨fun ω => ω.v (K.ins t (i ω)),
    fun ω c => ω.setV (K.ins t (i ω)) c, fun ω c p => (hs ω c p).pub ▸ p, fun ω c p => by rw [e ω c p]; simp [setV],
    fun ω c p => by rw [e ω c p]; simp [setV]⟩ (fun ω => x (i ω)) hs fun ω c p => by rw [e ω c p]).mono
    (fun ω h => ⟨h.2, ?_⟩) fun _ => le_rfl
  rw [h.1.2]
  have := hi ω h.2
  simp only [val]
  split
  · exact (this (.const ‹_›)).elim
  · rfl

section
variable [Nonempty K.Msg] (u : Use) (b : K.Str)
/-- The message in `b`. -/
def unbind (ω : K.Cells) : K.Msg := epsilon fun m => b = K.bind u ω.roots m
omit [Nonempty K.Draw] [Fintype V] [Inhabited V] in
theorem unbind_eq {u b} {ω : K.Cells} {m} (h : b = K.bind u ω.roots m) : ω.unbind u b = m :=
  (K.bind ..).injective ((epsilon_spec (p := fun m => b = K.bind u ω.roots m) ⟨m, h⟩).symm.trans h)

theorem thin_rl (r) : Thin s (fun ω : K.Cells => slotL s (ω.unbind u b) = none ∧ ω.rl (ω.unbind u b) = r)
    fun _ => (Fintype.card K.RL : ℝ≥0∞)⁻¹ :=
  .point (P := fun ω => slotL s (ω.unbind u b) = none) ⟨fun ω => ω.rl (ω.unbind u b), fun ω => ω.setRl (ω.unbind u b),
    fun _ _ p => p, fun ω c _ => by change (ω.setRl _ c).rl (ω.unbind u b) = _; simp [setRl], fun ω c _ => by
      change (ω.setRl _ c).setRl (ω.unbind u b) _ = _; simp [setRl]⟩ (fun _ => r) (fun _ c p => sees_rl p c) fun _ _ _ => rfl
theorem thin_rf (p r) : Thin s (fun ω : K.Cells => ¬ SlotF s p (ω.unbind u b) ∧ ω.rf p (ω.unbind u b) = r)
    fun _ => (Fintype.card K.RF : ℝ≥0∞)⁻¹ :=
  .point (P := fun ω => ¬ SlotF s p (ω.unbind u b)) ⟨fun ω => ω.rf p (ω.unbind u b), fun ω => ω.setRf p (ω.unbind u b),
    fun _ _ p => p, fun ω c _ => by change (ω.setRf p _ c).rf p (ω.unbind u b) = _; simp [setRf], fun ω c _ => by
      change (ω.setRf p _ c).setRf p (ω.unbind u b) _ = _; simp [setRf]⟩ (fun _ => r) (fun _ c p => sees_rf p c)
    fun _ _ _ => rfl
theorem thin_row (r) (h : ¬ Queried s (.hashL r b)) :
    Thin s (fun ω : K.Cells => b = K.bind .hashL ω.roots (ω.unbind .hashL b) ∧ Covered ω.draw (ω.row (ω.unbind .hashL b) r))
      fun ω => Pr (PMF.uniformOfFintype K.DL) (Covered ω.draw) :=
  .lens (P := fun ω => b = K.bind .hashL ω.roots (ω.unbind .hashL b)) ⟨fun ω => ω.row (ω.unbind .hashL b) r,
    fun ω => ω.setRow (ω.unbind .hashL b) r, fun _ _ p => p,
    fun ω c _ => by change (ω.setRow _ r c).row (ω.unbind .hashL b) r = _; simp [setRow], fun ω c _ => by
      change (ω.setRow _ r c).setRow (ω.unbind .hashL b) r _ = _; simp [setRow]⟩ (fun ω => Covered ω.draw)
    (fun _ c p => sees_row (p ▸ h) c) (fun _ _ _ => rfl) fun _ _ => by rw [unif_eq]
end

theorem thin_bad (hr : Fintype.card V ≤ Fintype.card K.RF) (hd : Fintype.card V ≤ Fintype.card K.DF)
    (d : ¬ Demanded s) (i : K.In) : Thin s (fun ω : K.Cells => Ok ω.Bad₂ s ∧ ω.BadAt s i)
      fun ω => max (2 / (Fintype.card V : ℝ≥0∞)) (exposure ω.draw) := by
  have two : (Fintype.card V : ℝ≥0∞)⁻¹ + (Fintype.card V : ℝ≥0∞)⁻¹ = 2 / Fintype.card V := by
    rw [ENNReal.div_eq_inv_mul, mul_two]
  have l2 := fun ω : K.Cells => two.le.trans (le_max_left _ (exposure ω.draw))
  have l1 := fun ω : K.Cells => le_self_add.trans (l2 ω)
  -- An answer that is a target was bad when it was first asked.
  have old : ∀ {E : K.Cells → Prop} {lam}, (∀ ω s', E ω → ω.BadAt s' i) → (¬ Queried s i → Thin s E lam) →
      Thin s (fun ω => Ok ω.Bad₂ s ∧ E ω) lam := fun a b => by
    by_cases q : Queried s i
    · exact .none fun ω ⟨o, e⟩ => (not_bad o d q).elim fun s' h => h.2 (a ω s' e)
    · exact (b q).mono (fun _ h => h.2) fun _ => le_rfl
  cases i with
  | prf z a => exact (thin_seed _ z).mono (fun _ h => h.2) l1
  | prfL z => exact (thin_seed _ z).mono (fun _ h => h.2) l1
  | prfF z => exact (thin_seed _ z).mono (fun _ h => h.2) l1
  | hash t x =>
    refine ((thin_input t x).or (old (fun ω s' e => .inr e) fun q => (thin_bg q (·.Pub (K.out t)) (·.val (K.out t))
      (fun ω c _ => found_bg fun _ _ => nofun) (fun _ _ _ _ _ => nofun) fun x y h p => ⟨h.pub ▸ p, (h.val _ p).symm⟩).mono (fun _ h => h.2)
      fun _ => le_rfl)).mono (fun ω h => h.2.imp_right fun k => ⟨h.1, k⟩) l2
  | ctr k x n =>
    refine old (fun _ _ e => e) fun q => (thin_bg q
      (fun ω => ∃ c₀ y, ω.found k = some (some c₀, y) ∧ (x ≠ ω.msg k ∨ c₀ < n))
      (fun ω => ((ω.found k).map (·.2)).getD default) (fun ω c ⟨_, _, a, b⟩ => found_ctr a b)
      (fun ω ⟨_, _, a, b⟩ _ _ h e => by cases e; exact b.elim (· rfl) (h _ _ a).not_gt)
      fun x y h p => by rw [← h.found, ← h.msg]; exact ⟨p, rfl⟩).mono ?_ l1
    rintro ω ⟨c₀, y, f, ne, e⟩
    refine ⟨⟨c₀, y, f, by_contra fun h => ?_⟩, by simp [f, e]⟩
    obtain ⟨rfl, l⟩ : x = ω.msg k ∧ n ≤ c₀ := by simpa using h
    obtain ⟨-, a, e', f'⟩ := grind_iff.1 f
    exact f' n (l.lt_of_ne fun e => ne (by rw [e])) ((congrArg (K.accept k) (e'.trans e.symm)).mp a)
  | hashL r b =>
    by_cases n : Nonempty K.Msg
    swap; · exact .none fun _ ⟨_, m, _⟩ => n ⟨m⟩
    refine ((old (E := fun ω => ∃ m, b = K.bind .hashL ω.roots m ∧ r ≠ ω.rl m ∧ Covered ω.draw (ω.row m r))
      (fun ω s' ⟨m, e, h⟩ => ⟨m, e, .inr h⟩) fun q => (thin_row b r q).mono
        (fun ω ⟨m, e, h⟩ => by rw [unbind_eq e]; exact ⟨e, h.2⟩) fun _ => le_rfl).or (thin_rl .hashL b r)).mono ?_
      fun _ => le_max_right ..
    rintro ω ⟨o, m, e, h | h⟩
    · rw [unbind_eq e]; exact .inr ⟨h.1, h.2.symm⟩
    · exact .inl ⟨o, m, e, h⟩
  | hashF r p b =>
    by_cases n : Nonempty K.Msg
    swap; · exact .none fun _ ⟨_, m, _⟩ => n ⟨m⟩
    refine ((old (E := fun ω => ∃ m, b = K.bind .hashF ω.roots m ∧ r ≠ ω.rf p m ∧ ω.bg (.hashF r p b) = ω.tf p)
      (fun ω s' ⟨m, e, h⟩ => ⟨m, e, .inr h⟩) fun q => (thin_bg q (fun _ => True) (·.tf p)
        (fun ω c _ => found_bg fun _ _ => nofun) (fun _ _ _ _ _ => nofun) fun x y h p => ⟨p, by rw [h.tf]⟩).mono
        (fun ω ⟨m, e, h⟩ => ⟨trivial, h.2⟩) fun _ => le_rfl).or (thin_rf .hashF b p r)).mono ?_
      fun ω => le_trans (add_le_add ?_ ?_) (l2 ω)
    · rintro ω ⟨o, m, e, h | h⟩
      · rw [unbind_eq e]; exact .inr ⟨h.1, h.2.symm⟩
      · exact .inl ⟨o, m, e, h⟩
    · exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 hd)
    · exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 hr)

theorem rare₂ (hr : Fintype.card V ≤ Fintype.card K.RF) (hd : Fintype.card V ≤ Fintype.card K.DF)
    (s : K.Past) (c : K.Call) (g : K.Cells → ℝ≥0∞) (hg : ∀ x y, RelB s x y → g x = g y) :
    Ex (uniform K.Cells) (fun ω => if Ok ω.Bad₂ s ∧ ω.Bad₂ s c then g ω else 0) ≤
      weight c * Ex (uniform K.Cells) fun ω => g ω * max (2 / (Fintype.card V : ℝ≥0∞)) (exposure ω.draw) := by
  by_cases h : ¬ Demanded s ∧ ∃ i, c = .query i
  swap
  · refine (ex_le_of_le _ fun ω _ => (ite_eq_right fun k => h ⟨k.2.1, k.2.2.imp fun _ => And.left⟩).le).trans zero_le
  obtain ⟨d, i, rfl⟩ := h
  rw [weight, Nat.cast_one, one_mul]
  refine le_trans (ex_le _ fun ω => ?_) (thin_bad hr hd d i g fun x y k => hg x y ⟨fun k => (d k).elim, k⟩)
  split_ifs with a b
  · rfl
  · obtain ⟨o, -, _, ⟨⟩, k⟩ := a
    exact (b ⟨o, k⟩).elim
  all_goals exact zero_le

end Upgrade.ManyKeys.Key.Cells
