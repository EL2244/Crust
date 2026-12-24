import Ml87.Glaze.Centred.Proof.Plants.FollowsSafe
-- A copy of `Glaze.Centred.Proof.Plants.FollowsUnder` at the constants of ML-DSA-87.
/-! # Calls below the machine, beside the game's oracles -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Follow
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type}
variable (test : ℕ → Pair → Prop) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ) (z : Stock Γ π R₀) (u : Link Γ R₀ → Shared32) (X : Fin R → Full Γ)

/-- A program of the game beside a program below the machine. -/
abbrev Both (p : On₅ π Γ α) (T₅ : Tab (Hashes₅ Γ π)) (p' : Code π D R β) (t : Safe π Γ R₀ × Outer D R) (L : α × Tab (Hashes₅ Γ π) → β × Safe π Γ R₀ × Outer D R → Prop)
    (Z : α × Tab (Hashes₅ Γ π) → Prop := fun _ => False) : Prop := Pairs (ro laws₅) (under test C n Qr 0 z u X) p T₅ p' t L Z
/-- The tables are tied, and the notes of the safe are `b`. -/
def Calm (b : Notes π Γ.ρ) (T₅ : Tab (Hashes₅ Γ π)) (t : Safe π Γ R₀ × Outer D R) : Prop := t.1.1 = b ∧ Tie t.2.2 T₅ t.1.2
def Up (t t' : Safe π Γ R₀ × Outer D R) : Prop := Le t.1.2 t'.1.2
variable {test C n Qr z u X} {T₅ : Tab (Hashes₅ Γ π)} {t : Safe π Γ R₀ × Outer D R} {b : Notes π Γ.ρ} {p : On₅ π Γ α}
theorem lift {y : Chan π Γ} (plain : ¬ (y matches .peek | .put ..)) (o : t.1.1.Open C R₀ y) {L Z}
    (h : Pairs (ro laws₅) plainLow p T₅ (code C 0 z u y t.1.1) t.1.2 L Z) :
    Both (D := D) test C n Qr z u X p T₅ (safe y) t (fun r r' => L r ((r'.1, r'.2.1.1), r'.2.1.2) ∧ r'.2.2 = t.2) Z := fun G G' one zero le => by
  refine (h G (fun r => G' (r.1.1, (r.1.2, r.2), t.2)) one zero fun r r' a => le _ _ ⟨a, rfl⟩).trans_eq ?_
  rw [safe, val_call, val_plain]
  simp only [world, if_pos o, mean_map]
  cases y <;> first | exact absurd rfl plain | (simp only [step, mean_map]; rfl)
theorem pub_both (h : Calm b T₅ t) (y : Ora₅ π Γ.ρ) : Both (D := D) test C n Qr z u X (rd y) T₅ (pub y) t
    fun r r' => (r.1 = r'.1 ∧ r'.2.1.2 (.pub y) = some r'.1) ∧ Calm b r.2 r'.2 ∧ Up t r'.2 :=
  (lift (y := .pub y) (by simp) trivial ((read h.2 y).right (L₁ := fun r r' => (r.1 = r'.1.1 ∧ r'.2 (.pub y) = some r'.1.1) ∧ r'.1.2 = b ∧ Tie t.2.2 r.2 r'.2 ∧ Le t.1.2 r'.2)
    fun _ _ a => ⟨a.1, h.1, a.2⟩)).mono fun _ _ ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, ⟨b, e ▸ c⟩, d⟩
theorem outside_hash (y : Hash₇ Γ) (s : Outer D R) : outside test C n Qr X (.inl (.inl y)) s = (ro laws₇ y s.2).map fun r => (r.1, s.1, r.2) := by
  show (lawWith _ ((·, s.1) <$> call y) _).map _ = _
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem hash_both (h : Calm b T₅ t) (y : Hash₇ Γ) : Both (D := D) test C n Qr z u X (call (R := Hashes₅ Γ π) (.inl y)) T₅ (offer (.inl y)) t
    fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t r'.2 := fun G G' _ _ le => by
  rw [offer, val_call, lawWith_call]
  simp only [world, mean_map, Sum.elim_inr]
  erw [outside_hash, mean_map]
  rcases e : t.2.2 y with _ | v
  · rw [ro_none _ e, ro_none _ ((h.2.2 y).trans e), mean_map, mean_map]
    refine mean_mono _ fun v _ => le _ _ ⟨rfl, ⟨h.1, fun y' => (update_of_ne (by simp) ..).trans (h.2.1 y'), fun y' => ?_⟩, .refl _⟩
    by_cases c : y' = y
    · subst c; simp
    · dsimp only
      rw [@update_of_ne _ _ (_) _ _ c, @update_of_ne _ _ (_) _ _ (Sum.inl_injective.ne c)]; exact h.2.2 y'
  · rw [ro_some _ e, ro_some _ ((h.2.2 y).trans e), mean_pure, mean_pure]
    exact le _ _ ⟨rfl, h, .refl _⟩
theorem val_stop (v : Bool) (G : α × Safe π Γ R₀ × Outer D R → ℝ≥0∞) : val (under test C n Qr 0 z u X) early₁ (stop v) G t = early₁ v := by
  rw [stop, val_map, val_call]; exact mean_pure ..
theorem stop_true {P : Prop} {f : Unit → Code π D R β} {L Z} (h : ¬ P → Both test C n Qr z u X p T₅ (f ()) t L Z) :
    Both test C n Qr z u X p T₅ (stopIf P true >>= f) t L Z := fun G G' one zero le => by
  unfold stopIf; split
  · rw [val_seq, val_stop]; exact (mean_le_one _ one).trans_eq (ind_pos rfl).symm
  · exact h ‹_› G G' one zero le
theorem stop_false {P : Prop} {f : Unit → Code π D R β} {L Z} (lost : P → ∀ r, Z r) (h : ¬ P → Both test C n Qr z u X p T₅ (f ()) t L Z) :
    Both test C n Qr z u X p T₅ (stopIf P false >>= f) t L Z := fun G G' one zero le => by
  unfold stopIf; split
  · exact (mean_le _ fun r _ => (zero r (lost ‹_› r)).le).trans zero_le
  · exact h ‹_› G G' one zero le
theorem peek_both {f : _ → Code π D R β} {L Z} (h : ∀ T, Both test C n Qr z u X p T₅ (f T) t L Z) : Both test C n Qr z u X p T₅ (safe .peek >>= f) t L Z :=
  fun G G' one zero le => by
  rw [val_seq, safe, val_call]
  exact (h (shown t.1.2) G G' one zero le).trans_eq (Eq.symm ((congrArg (mean · _) (if_pos trivial)).trans ((mean_map ..).trans (mean_pure ..))))
variable {i : Party Γ.ρ} {cm sid : Dig}
/-- A read at a root, where `q` gives the root on the side of the game. -/
theorem fetch_both (h : Calm b T₅ t) (hi : i ∉ C) (st : (b.sec (i, cm)).stage = 4) (sd : (b.sec (i, cm)).sid = some sid) (y : Use Γ.ρ) (mem : i ∈ y.group)
    (small : #y.group ≤ Γ.ρ.m) {q : On₅ π Γ Dig} (root : Pairs (ro laws₅) plainLow q T₅ (low (.pub (.root sid y.group (among (b.sec (i, cm)).seeds y.group)))) t.1.2
      fun r r' => r.1 = r'.1 ∧ Tie t.2.2 r.2 r'.2 ∧ Le t.1.2 r'.2) :
    Both (D := D) test C n Qr z u X (q >>= fun x => y.read rd x) T₅ (fetch C i cm y) t fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t r'.2 := by
  obtain ⟨rfl, tie⟩ := h
  unfold fetch; split
  next c =>
    refine (lift (y := .use i cm y) (by simp) ⟨hi, st, mem, c, small⟩ (L := fun r r' => r.1 = r'.1.1 ∧ r'.1.2 = t.1.1 ∧ Tie t.2.2 r.2 r'.2 ∧ Le t.1.2 r'.2) ?_).mono
      fun _ _ ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, ⟨b, e ▸ c⟩, d⟩
    simp only [code, Nat.reduceLeDiff, if_false, sd, Option.getD_some, rootAt_zero]
    refine Pairs.right (L := fun r r' => r.1 = r'.1 ∧ Tie t.2.2 r.2 r'.2 ∧ Le t.1.2 r'.2) (root.bind ?_) fun _ _ a => ⟨a.1, rfl, a.2⟩
    rintro ⟨x, _⟩ ⟨_, _⟩ ⟨rfl, a, c⟩
    cases y <;> exact (read' a _).mono fun _ _ e => ⟨e.1, e.2.1, c.trans e.2.2⟩
  next c =>
    refine Pairs.bind (lift (y := .root i cm y.group) (by simp) ⟨hi, by simp [sd], c⟩
      (L := fun r r' => r.1 = r'.1.1 ∧ r'.1.2 = t.1.1 ∧ Tie t.2.2 r.2 r'.2 ∧ Le t.1.2 r'.2) ?_) ?_
    · simp only [code]; rw [sd]
      exact root.right fun _ _ a => ⟨a.1, rfl, a.2⟩
    · rintro ⟨x, _⟩ ⟨_, t'⟩ ⟨⟨rfl, a, c, d⟩, e⟩
      cases y <;> exact (pub_both ⟨a, e ▸ c⟩ _).mono fun _ _ k => ⟨k.1.1, k.2.1, Le.trans d k.2.2⟩
/-- The same, where the game reads the root, or keeps it. -/
theorem fetch_read (h : Calm b T₅ t) (hi : i ∉ C) (st : (b.sec (i, cm)).stage = 4) (sd : (b.sec (i, cm)).sid = some sid) (y : Use Γ.ρ) (mem : i ∈ y.group)
    (small : #y.group ≤ Γ.ρ.m) : Both (D := D) test C n Qr z u X (rd (.root sid y.group (among (b.sec (i, cm)).seeds y.group)) >>= fun x => y.read rd x) T₅ (fetch C i cm y) t
      fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t r'.2 := fetch_both h hi st sd y mem small (read' h.2 _)
theorem fetch_kept (h : Calm b T₅ t) (hi : i ∉ C) (st : (b.sec (i, cm)).stage = 4) {K} (rt : Rooted i K (b.sec (i, cm)) sid t.1.2) (two : 2 ≤ Γ.ρ.m) (y : Use Γ.ρ) {j}
    (e : y.group = {i, j}) : Both (D := D) test C n Qr z u X (y.read rd (K.roots j)) T₅ (fetch C i cm y) t fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t r'.2 :=
  fetch_both (q := pure (K.roots j)) h hi st rt.1 y (by simp [e]) (e ▸ card_le_two.trans two) (by
    rw [e, ← bind_pure (low _)]; exact again (rt.2 j) (.pure ⟨rfl, h.2, .refl _⟩))
theorem Up.refl (t : Safe π Γ R₀ × Outer D R) : Up t t := Le.refl _
theorem Up.trans {a b c : Safe π Γ R₀ × Outer D R} (x : Up a b) (y : Up b c) : Up a c := Le.trans x y
/-- Loops of reads. -/
theorem each_both (h : Calm b T₅ t) {k : ℕ} {f : Fin k → On₅ π Γ α} {f' : Fin k → Code π D R α}
    (one : ∀ l T₅ t', Calm b T₅ t' → Up t t' → Both test C n Qr z u X (f l) T₅ (f' l) t' fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t' r'.2) :
    Both test C n Qr z u X (each k f) T₅ (each k f') t fun r r' => r.1 = r'.1 ∧ Calm b r.2 r'.2 ∧ Up t r'.2 :=
  (Pairs.each Up.refl Up.trans (q := fun _ a b _ => a = b) (fun _ _ _ _ _ e _ => e) one h).mono fun _ _ ⟨a, b⟩ => ⟨funext a, b⟩
theorem asks_both (h : Calm b T₅ t) (c) (x : Ask₅ Γ π) (g) : Both (D := D) test C n Qr z u X (register (· ∈ C) c x g) T₅ (register (· ∈ C) c x g) t
    fun r r' => r.1 = r'.1 ∧ r.2 = T₅ ∧ r'.2 = t := by
  cases x with
  | coins kid y => exact (Pairs.sample _ (L := fun r r' => r.1 = r'.1 ∧ r.2 = T₅ ∧ r'.2 = t) fun _ => ⟨rfl, rfl, rfl⟩).map fun _ _ a => ⟨by rw [a.1], a.2⟩
  | _ => exact .pure ⟨rfl, rfl, rfl⟩

end Glaze.Game.Generated.Plants.Follow
