import Ml87.Glaze.Moulin.Proof.Engine.FactsMapsQuad
-- A copy of `Moulin.Proof.Engine.SoundOpenLin`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup} {ι κ : Type} {N : ℕ}

structure Lin (f : (ι → O) → O) : Prop where
  add : ∀ w w', f (w + w') = f w + f w'
  mul : ∀ u, In 128 u → ∀ w, f (fun p => u * w p) = u * f w
structure Lin1 (g : O → O) : Prop where
  add : ∀ x y, g (x + y) = g x + g y
  mul : ∀ u, In 128 u → ∀ x, g (u * x) = u * g x
variable {f f' : (ι → O) → O} {g : O → O}

theorem in128_int (a : ℤ) : In 128 (a : O) := by
  have := In.smul (d := 128) (by norm_num) a (In_one (by norm_num)); rwa [zsmul_eq_mul, mul_one] at this
theorem Lin.sub (h : Lin f) (w w' : ι → O) : f (w - w') = f w - f w' := by
  have h1 := h.add (w - w') w'; rw [sub_add_cancel] at h1; rw [h1]; ring
theorem Lin.cong (h : Lin f) {w w' : ι → O} (e : ∀ p, Cong N (w p) (w' p)) : Cong N (f w) (f w') := by
  choose z hz using fun p => (cong_iff_smul ..).1 (e p)
  refine (cong_iff_smul ..).2 ⟨f z, ?_⟩
  rw [← h.sub, zsmul_eq_mul, ← h.mul _ (in128_int N)]
  congr 1; funext p; rw [Pi.sub_apply, hz, zsmul_eq_mul]
theorem lin_at (p : ι) : Lin fun w : ι → O => w p := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem lin_zero : Lin fun _ : ι → O => 0 := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
theorem Lin.plus (h : Lin f) (h' : Lin f') : Lin fun w => f w + f' w :=
  ⟨fun _ _ => by rw [h.add, h'.add]; ring, fun u hu w => by rw [h.mul u hu, h'.mul u hu]; ring⟩
theorem Lin.comp (h : Lin f) (hg : Lin1 g) : Lin fun w => g (f w) :=
  ⟨fun _ _ => by rw [h.add, hg.add], fun u hu w => by rw [h.mul u hu, hg.mul u hu]⟩
theorem lin1_mul (a : O) : Lin1 (a * ·) := ⟨fun _ _ => by ring, fun _ _ _ => by ring⟩
theorem lin1_neg : Lin1 (-·) := ⟨fun _ _ => by ring, fun _ _ _ => by ring⟩
theorem lin1_smul (a : ℤ) : Lin1 (a • ·) :=
  ⟨fun _ _ => smul_add _ _ _, fun _ _ _ => by simp only [zsmul_eq_mul]; ring⟩
theorem Lin.times (h : Lin f) (a : O) : Lin fun w => a * f w := h.comp (lin1_mul a)
theorem Lin.neg (h : Lin f) : Lin fun w => -f w := h.comp lin1_neg
theorem Lin.smul (h : Lin f) (a : ℤ) : Lin fun w => a • f w := h.comp (lin1_smul a)
theorem Lin.minus (h : Lin f) (h' : Lin f') : Lin fun w => f w - f' w := by
  simpa only [sub_eq_add_neg] using h.plus h'.neg
theorem lin_sum (s : Finset κ) {F : κ → (ι → O) → O} (h : ∀ k ∈ s, Lin (F k)) : Lin fun w => ∑ k ∈ s, F k w :=
  ⟨fun w w' => by rw [← sum_add_distrib]; exact sum_congr rfl fun k hk => (h k hk).add w w',
    fun u hu w => by rw [mul_sum]; exact sum_congr rfl fun k hk => (h k hk).mul u hu w⟩
theorem lin_ite (c : Prop) [Decidable c] (h : Lin f) (h' : Lin f') : Lin fun w => if c then f w else f' w := by
  split_ifs <;> assumption

theorem lin1_strand {d j : ℕ} (hd : d ∣ 128) (hj : j < d) : Lin1 (strand d j) :=
  ⟨strand_add d j, fun _ hu x => strand_mul (hd.trans (by norm_num)) hj (In.mono (by norm_num) hd hu) x⟩
theorem lin1_low (k : Fin 42) : Lin1 (low · k) := ⟨strand_add 128 k, fun _ hu x => low_mul hu x k⟩
theorem lin1_fold : Lin1 fold := lin1_strand dvd_rfl (by norm_num)
theorem lin1_lift (φ : ℕ → ℤ) : Lin1 (lift φ) := ⟨lift_add φ, fun _ hu x => lift_mul φ hu x⟩
theorem lin1_mul_left (a : O) : Lin1 (· * a) := ⟨fun _ _ => by ring, fun _ _ _ => by ring⟩

attribute [local irreducible] strand low fold lift Z onCo uncell invQ
variable (D : Scene G)
theorem lin_plain (l : Relation G) : Lin fun w => D.plain w l := by
  cases l with
  | ua j i => exact lin_sum _ fun e _ => (lin_at _).times _
  | ub g =>
    exact (lin_sum _ fun j _ => lin_sum _ fun e _ => (lin_at _).times _).plus
      (((lin_ite _ (lin_at _) (lin_at _)).comp (lin1_strand (by norm_num) (Nat.mod_lt _ (by norm_num)))).smul _)
  | ca => exact (lin_at _).times _
  | cb g => exact (((lin_at _).times _).comp (lin1_low g)).plus ((lin_at _).smul _)
  | ko r => exact (((lin_at _).times _).plus ((lin_at _).times _)).plus ((lin_at _).smul _)
  | cl c => exact lin_zero
theorem lin_hide (k : Fin 42) : Lin fun w => D.hide w k := (((lin_at _).times _).comp (lin1_low k)).plus (lin_at _)
theorem lin_secret (s : Slot G) : Lin fun w => D.secret w s := by
  cases s with
  | ph k => exact ((lin_at _).times _).neg
  | sk => exact lin_at _
  | uk => exact lin_at _
  | e0 r => exact ((lin_at _).times _).neg
  | e1 r => exact (((lin_at _).smul _).minus ((lin_at _).times _)).neg
  | rk j i => exact lin_at _
  | e2 j i => exact (lin_plain D _).neg
  | e3 g => exact (lin_plain D _).neg
theorem lin_J (p : Fin 192) {sk : (ι → O) → O} {lk : Fin 1 → (ι → O) → O} (hs : Lin sk) (h : ∀ r, Lin (lk r)) :
    Lin fun w => D.J (sk w) (fun r => lk r w) p :=
  ((((hs.times _).times _).neg).minus ((hs.times _).comp (lin1_mul_left _))).minus ((h 0).times _)
theorem lin_weigh (l d : ℕ) {J : Fin 192 → (ι → O) → O} {ph : Fin 176 → (ι → O) → O} (hJ : ∀ p, Lin (J p))
    (h : ∀ k, Lin (ph k)) : Lin fun w => D.weigh l d (fun p => J p w) fun k => ph k w :=
  ((lin_sum _ fun p _ => (hJ p).times _).plus (lin_ite _ (lin_sum _ fun k _ => (h k).times _) lin_zero)).comp lin1_fold
theorem lin_map (l : Relation G) : Lin fun w => D.map w l := by
  cases l with
  | cl c =>
    refine Lin.minus (lin_ite _ (Lin.plus (lin_sum _ fun k _ => (lin_hide D _).neg.comp (lin1_lift _))
      (lin_sum _ fun s _ => (lin_secret D s).comp (lin1_lift _))) ?_) (lin_hide D _)
    exact lin_weigh D _ _ (fun p => lin_J D p (lin_at _) fun r => lin_at _) fun k => ((lin_at _).times _).neg
  | ua j i => exact lin_plain D (.ua j i)
  | ub k => exact lin_plain D (.ub k)
  | ca => exact lin_plain D .ca
  | cb k => exact lin_plain D (.cb k)
  | ko r => exact lin_plain D (.ko r)
end Moulin.Engine.Sound
