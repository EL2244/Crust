import Graupel.Adaptive.Keygen.Proof.Back.Plan
import Graupel.Adaptive.Proof.Points
/-! # The way back: the shares that falls show may be those of a sharing of any value -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Game Layer)
open scoped ENNReal
namespace Shown

/-! ## A fresh point of a uniform polynomial -/
section
variable {Q α σ : Type} {R : Q → Type} {T : ℕ} {K₀ : (x : Q) → σ → PMF (R x × σ)} {K₁ : (Party → RQ) → (x : Q) → σ → PMF (R x × σ)}
  {fallen : σ → Finset Party}
/-- An answer reads no share, or it reads the share of one more party, where the first host draws a uniform value. -/
def Reads (T : ℕ) (K₀ : (x : Q) → σ → PMF (R x × σ)) (K₁ : (Party → RQ) → (x : Q) → σ → PMF (R x × σ)) (fallen : σ → Finset Party)
    (x : Q) (s : σ) : Prop :=
  ((∀ f, K₁ f x s = K₀ x s) ∧ ∀ r ∈ (K₀ x s).support, fallen r.2 = fallen s) ∨
  ∃ (i : Party) (k : RQ → PMF (R x × σ)), i ∉ fallen s ∧ #(fallen s) + 1 < T ∧ K₀ x s = (unif RQ).bind k ∧ (∀ f, K₁ f x s = k (f i)) ∧
    ∀ v, ∀ r ∈ (k v).support, fallen r.2 = insert i (fallen s)
theorem lazily (step : ∀ x s, Reads T K₀ K₁ fallen x s) (φ : α × σ → ℝ≥0∞) (p : Prog Q R α) :
    ∀ (n : ℕ) (b : Party → RQ) (ψ : Party → ZQ) (s : σ), T ≤ #(fallen s) + n + 1 → (∀ j ∉ fallen s, IsUnit (ψ j)) →
    mean (unif (Fin n → RQ)) (fun a => mean (lawWith (K₁ (line b ψ (ev n a))) p s) φ) = mean (lawWith K₀ p s) φ := by
  induction p with
  | ret a => intros; simp only [lawWith, mean_const]
  | draw d k ih =>
    intro n b ψ s h hψ
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun y => ih y n b ψ s h hψ)
  | ask x k ih =>
    intro n b ψ s h hψ
    simp only [lawWith, mean_bind]
    rcases step x s with ⟨same, keeps⟩ | ⟨i, l, new, few, zero, one, adds⟩
    · simp only [same]
      rw [mean_comm]
      exact mean_congr _ fun r hr => ih r.1 n b ψ r.2 (keeps r hr ▸ h) (keeps r hr ▸ hψ)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [one]
      rw [zero, mean_bind]
      refine Adaptive.fresh i m b ψ (hψ i new) (fun v f => mean (l v) fun r => mean (lawWith (K₁ f) (k r.1) r.2) φ) _ fun v b' => ?_
      rw [mean_comm]
      refine mean_congr _ fun r hr => ih r.1 m _ _ r.2 ?_ fun j hj => ?_
      · rw [adds v r hr, card_insert_of_notMem new]; omega
      · rw [adds v r hr, mem_insert, not_or] at hj
        exact (hψ j hj.2).mul (gap_unit hj.1)
end

/-! ## The rules on sums -/
section
variable {Q Q' Z Y σ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem leaves_seq {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw d k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem leaves_image {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_seq h
theorem leaves_under {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves P p) (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_through {P : α → Prop} {p : Prog Q R α} (g : (x : Q) → Prog Q' R' (R x)) (hp : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact leaves_seq (p := g x) fun r => ih r (hp r)
/-- The same as Reads, on programs, where C has fallen so far. -/
def Takes (T : ℕ) (fallen : α → Finset Party) (C : Finset Party) (p : Prog Q R α) (q : (Party → RQ) → Prog Q R α) : Prop :=
  ((∀ f, q f = p) ∧ Leaves (fallen · = C) p) ∨ ∃ (i : Party) (k : RQ → Prog Q R α), i ∉ C ∧ #C + 1 < T ∧ p = .draw (unif RQ) k ∧
    (∀ f, q f = k (f i)) ∧ ∀ v, Leaves (fallen · = insert i C) (k v)
theorem Takes.map {T} {fallen : α → Finset Party} {fallen' : β → Finset Party} {C} {p : Prog Q R α} {q} (h : Takes T fallen C p q)
    (m : α → β) (hm : ∀ a, fallen' (m a) = fallen a) : Takes T fallen' C (m <$> p) fun f => m <$> q f := by
  rcases h with ⟨same, keeps⟩ | ⟨i, k, new, few, rfl, one, adds⟩
  · exact .inl ⟨fun f => congrArg (m <$> ·) (same f), leaves_under keeps fun a e => (hm a).trans e⟩
  · exact .inr ⟨i, fun v => m <$> k v, new, few, rfl, fun f => congrArg (m <$> ·) (one f), fun v => leaves_under (adds v) fun a e => (hm a).trans e⟩
theorem Takes.via {T} {fallen : α → Finset Party} {C} {p : Prog Q R α} {q} (h : Takes T fallen C p q) (g : (x : Q) → Prog Q' R' (R x)) :
    Takes T fallen C (p.via g) fun f => (q f).via g := by
  rcases h with ⟨same, keeps⟩ | ⟨i, k, new, few, rfl, one, adds⟩
  · exact .inl ⟨fun f => congrArg (·.via g) (same f), leaves_through g keeps⟩
  · exact .inr ⟨i, fun v => (k v).via g, new, few, rfl, fun f => congrArg (·.via g) (one f), fun v => leaves_through g (adds v)⟩
theorem Takes.ite {T} {fallen : α → Finset Party} {C} {p p' : Prog Q R α} {q q'} {c : Prop} [Decidable c] (h : Takes T fallen C p q)
    (h' : Takes T fallen C p' q') : Takes T fallen C (if c then p else p') fun f => if c then q f else q' f := by
  split_ifs
  exacts [h, h']
theorem Takes.reads {T} {τ : Type} {fallen : σ → Finset Party} {H₀ : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {H₁ : (Party → RQ) → (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x s, Takes T (fallen ·.2) (fallen s) (H₀ x s) fun f => H₁ f x s)
    (g : (y : Q') → τ → PMF (R' y × τ)) (x u) : Reads T (under g H₀) (fun f => under g (H₁ f)) (fallen ·.1) x u := by
  have kept {C} {p : Prog Q' R' (R x × σ)} (l : Leaves (fun r => fallen r.2 = C) p) :
      ∀ r ∈ ((lawWith g p u.2).map fun r => (r.1.1, r.1.2, r.2)).support, fallen r.2.1 = C := fun r hr => by
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_leaves l _ a ha
  rcases h x u.1 with ⟨same, keeps⟩ | ⟨i, k, new, few, zero, one, adds⟩
  · exact .inl ⟨fun f => congrArg (fun p => (lawWith g p u.2).map _) (same f), kept keeps⟩
  · exact .inr ⟨i, fun v => (lawWith g (k v) u.2).map fun r : (R x × σ) × τ => (r.1.1, r.1.2, r.2), new, few,
      by rw [under, zero, lawWith, PMF.map_bind],
      fun f => congrArg (fun p => (lawWith g p u.2).map _) (one f), fun v => kept (adds v)⟩
theorem take_fallen {t t' : Sums.Tries Y} {H f} (h : t.take H f = some t') : t'.fallen = t.fallen := by
  unfold Sums.Tries.take at h
  dsimp only at h
  split_ifs at h
  cases h; rfl
theorem serve_keeps (E : Evaluator) (W : Table) (c : Sums.Code V Y σ) (n : ℕ) (y : Sums.Call) (hy : ∀ i, y ≠ .fall i)
    (u : Sums.Tries Y × σ) : Leaves (fun r => r.2.1.fallen = u.1.fallen) (c.serve E W n y u) := by
  obtain ⟨t, s⟩ := u
  cases y
  case fall i => exact (hy i rfl).elim
  all_goals
    unfold Sums.Code.serve
    dsimp only
    repeat' split
    all_goals first
      | exact rfl
      | exact leaves_image fun _ => rfl
      | exact leaves_seq fun _ => leaves_seq fun _ => leaves_image fun _ => rfl
      | exact leaves_image fun _ => (take_fallen ‹Sums.Tries.take _ _ _ = some _› :)
      | exact leaves_seq fun _ => leaves_image fun _ => (take_fallen ‹Sums.Tries.take _ _ _ = some _› :)
      | exact leaves_seq fun _ => leaves_seq fun _ => leaves_seq fun _ => (take_fallen ‹Sums.Tries.take _ _ _ = some _› :)
theorem serve_fall (E : Evaluator) (W : Table) (c : Sums.Code V Y σ) (n : ℕ) (i t s) : c.serve E W n (.fall i) (t, s) =
    if i ∉ t.fallen ∧ #t.fallen + 1 < n then (fun r => (some r.1, { t with fallen := insert i t.fallen }, r.2)) <$> c.fall i s
    else pure (none, t, s) := rfl
theorem serve_other {y : Sums.Call} (hy : ∀ i, y ≠ .fall i) (E : Evaluator) (W : Table) (c : Sums.Code V Y σ) (n : ℕ) (f u) :
    Sums.Code.serve E W ⟨c.up, c.piece, c.shown, c.told, c.sealed, c.locked, f, c.look⟩ n y u = c.serve E W n y u := by
  cases y <;> first | rfl | exact (hy _ rfl).elim
end

/-! ## The two layers -/
section
variable (E : Evaluator) (T : ℕ)
abbrev Kept := Sums.Tries (Option (Fin P4) × Vec 5 Fq) × Sums.Held
abbrev Stand := Bool × Table × Kept ⊕ Bool × (Table × (Party → RQ)) × Kept
def down : Stand → Finset Party | .inl s => s.2.2.1.fallen | .inr s => s.2.2.1.fallen
abbrev Lower := Two (Signer.Reply caps Graupel.engine) Sums.Place.Ans
abbrev Summing := Sums.Code Lower (Option (Fin P4) × Vec 5 Fq) Sums.Held
/-- The fall of i with the value v, where w is added to the reply. -/
def falls (i : Party) (v w : RQ) (s : Sums.Held) : Prog _ Lower (RQ × Sums.Held) :=
  (fun r : List Sums.Chain × _ => (v + w, { s with share := update s.share i (some v), chains := r.1, written := r.2 })) <$>
    sample (Sums.links E i v s.chains s.written)
theorem fall_early (W i s) : (Sums.calling E W).fall i s = .draw (unif RQ) fun v => falls E i v 0 s := by
  simp only [falls, add_zero]; rfl
theorem fall_late (W v i s) : (After.calling E v W).fall i s = .draw (unif RQ) fun a => falls E i a (v i) s := rfl
theorem takes_serve (c : Summing) (w : Party → RQ) (hc : ∀ i s, c.fall i s = .draw (unif RQ) fun a => falls E i a (w i) s) (W y) (u : Kept) :
    Takes T (·.2.1.fallen) u.1.fallen (c.serve E W T y u) fun f => (showing (E := E) f c w).serve E W T y u := by
  by_cases hy : ∃ i, y = .fall i
  swap; · exact .inl ⟨fun f => serve_other (fun i e => hy ⟨i, e⟩) .., serve_keeps E W c T y (fun i e => hy ⟨i, e⟩) u⟩
  obtain ⟨i, rfl⟩ := hy
  obtain ⟨r, s⟩ := u
  by_cases ok : i ∉ r.fallen ∧ #r.fallen + 1 < T
  · refine .inr ⟨i, fun v => (fun a : RQ × Sums.Held => (some a.1, { r with fallen := insert i r.fallen }, a.2)) <$> falls E i v (w i) s, ok.1, ok.2, ?_,
      fun f => if_pos ok, fun v => leaves_image fun _ => rfl⟩
    rw [serve_fall, if_pos ok, hc]; rfl
  · refine .inl ⟨fun f => (if_neg ok).trans (if_neg ok).symm, ?_⟩
    rw [serve_fall, if_neg ok]; rfl
theorem takes_host (x) (s : Stand) :
    Takes T (down ·.2) (down s) ((After.toSign After.ideal E T).host x s) fun f => (toSign E T f).host x s := by
  rcases x with (y | d) | c
  · rcases s with ⟨b, W, u⟩ | ⟨b, W, u⟩
    · refine Takes.map (fallen := fun a : _ × Table × Kept => a.2.2.1.fallen) (Takes.via ?_ _) _ fun _ => rfl
      exact Takes.ite ((takes_serve E T (Sums.calling E W) 0 (fall_early E W) W y u).map
        (fallen' := fun a : _ × Table × Kept => a.2.2.1.fallen) (fun r => (r.1, W, r.2)) fun _ => rfl) (.inl ⟨fun _ => rfl, rfl⟩)
    · exact Takes.map (fallen := fun a : _ × (Table × (Party → RQ)) × Kept => a.2.2.1.fallen)
        (Takes.via ((takes_serve E T (After.calling E W.2 W.1) W.2 (fall_late E W.1 W.2) W.1 y u).map (fun r => (r.1, W, r.2)) fun _ => rfl) _) _ fun _ => rfl
  · rcases s with ⟨_ | _, W, u⟩ | ⟨b, W, u⟩ <;> refine .inl ⟨fun _ => rfl, ?_⟩ <;> first | rfl | exact fun _ => rfl
  · rcases s with ⟨_ | _, W, u⟩ | ⟨b, W, u⟩ <;> refine .inl ⟨fun _ => rfl, ?_⟩ <;> first | rfl | exact fun _ => rfl
end
/-- The chance in a game of a layer around X, as a mean over the first steps of the run of X under the layer's host. -/
theorem chance_run {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (Γ : Game I' R' α')
    (X : I → Prog Q R α) : .ofReal (Γ.chance (L.run X)) =
    mean (lazyT Γ.ν (Hop.raise (Γ.first ())) fun _ => none) fun y =>
      mean (lawWith (under Γ.law (keeps L.ν)) (L.first y.1.1) (fun _ => none, y.1.2, y.2)) fun z =>
        mean (lawWith (under (under Γ.law (keeps L.ν)) L.host) (X z.1.1) (z.1.2, z.2)) fun r =>
          mean (lawWith (under Γ.law (keeps L.ν)) (L.last r.1 r.2.1) r.2.2) fun w => Γ.fin w.1 w.2.2 := by
  refine (Hop.valued _ _ _ _ Γ _).trans (congrArg _ (funext fun y => ?_))
  refine (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_seq ..).trans (congrArg _ (funext fun z => ?_))))
  exact (mean_lawWith_seq ..).trans (mean_lawWith_serve ..)
end Shown
theorem eager : Eager := fun T N E F B Γ ok _ _ => by
  let X := (After.imitate After.ideal F T N).run ((After.front After.ideal F T N).run B)
  let L := After.toSign After.ideal E T
  let g := under Γ.law (keeps Sums.Place.law)
  let φ (r : Wide.Output × Shown.Stand × _) := mean (lawWith g (L.last r.1 r.2.1) r.2.2) fun w => Γ.fin w.1 w.2.2
  have given (f) : ENNReal.ofReal (Γ.chance (central F T N f B)) = mean (lazyT Γ.ν (Hop.raise (Γ.first ())) fun _ => none) fun y =>
      mean (lawWith g (L.first y.1.1) (fun _ => none, y.1.2, y.2)) fun z =>
        mean (lawWith (under g (toSign E T f).host) (X z.1.1) (z.1.2, z.2)) φ := Shown.chance_run (toSign E T f) Γ X
  refine (Shown.chance_run L Γ X).trans ?_
  simp only [given, sharing, mean_map]
  rw [mean_comm]
  refine congrArg _ (funext fun y => ?_)
  rw [mean_comm]
  refine congrArg _ (funext fun z => ?_)
  have := Shown.lazily (Shown.Takes.reads (Shown.takes_host E T) g) φ (X z.1.1) (T - 1) (fun _ => ringElement ok) point (z.1.2, z.2)
    (by omega) fun j _ => point_unit j
  exact this.symm.trans (congrArg _ (funext fun a => congrArg (fun f => mean (lawWith (under g (toSign E T f).host) (X z.1.1) (z.1.2, z.2)) φ)
    (shares_eq T _ a).symm))
end Graupel.Adaptive.Keygen.Back
