import MoulinTables.Witness.Engine.Together
import MoulinTables.Proof.Engine.WholeBound

/-! # The topmost bound is under 1 on an instance

A bound that ends at advantages says nothing if a term is large for every adversary. Here the adversary plays the whole game as it likes, within the caps, and at the end gives a signature with an
empty commitment hash. On the instance of `Together` with a dealer, all terms of the bound then sum to under `2^-93`, for any functions of the dealer and any hashes of the set-up. -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinCores.Join
open MoulinTables.Witness (large)
open Wire.Ends (Tally.after)

section Leaves
variable {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} {E : α → Prop}
theorem leaves_serve {x : Prog Q R α} (l : Leaves E x) (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (s : σ) : Leaves (E ·.1) (x.serve h s) := by
  induction x generalizing s with
  | ret a => exact l
  | draw μ k ih => exact fun b => ih b (l b) s
  | ask y k ih => exact Tally.after _ fun r => ih r.1 (l r.1) r.2
theorem leaves_fst {x : Prog Q R (α × β)} (l : Leaves (E ·.1) x) : Leaves E (Prod.fst <$> x) := by
  induction x with
  | ret a => exact l
  | draw μ k ih => exact fun b => ih b (l b)
  | ask y k ih => exact fun r => ih r (l r)
theorem leaves_hosted {x : Prog Q R α} (l : Leaves E x) (h : (y : Q) → σ → Prog Q' R' (R y × σ)) (s : σ) : Leaves E (Prod.fst <$> x.serve h s) :=
  leaves_fst (leaves_serve l h s)
theorem leaves_aside {V' : Q' → Type} (ν : (z : Q') → PMF (V' z)) {x : Prog (Q ⊕ Q') (Two R V') α} (l : Leaves E x) : Leaves E (aside ν x) :=
  leaves_hosted l _ _
theorem leaves_inside {Z : Type} {V' : Z → Type} (ν : (z : Z) → PMF (V' z)) {x : Prog Q R α} (l : Leaves E x)
    (h : (y : Q) → σ → Prog (Q' ⊕ Z) (Two R' V') (R y × σ)) (s : σ) : Leaves E (Prod.fst <$> aside ν (x.serve h s)) :=
  leaves_fst (leaves_aside ν (leaves_serve l h s))
theorem never {x : Prog Q R Prop} (l : Leaves (¬ ·) x) : Always x 0 := fun _ h s =>
  (mean_congr _ fun r hr => by rw [eq_false (lawWith_leaves l s r hr)]; simp [ind]).trans (mean_const _ 0)
/-- The verifier refuses an empty commitment hash. -/
theorem refuses (hash : Bytes → Prog Q R Out) (k msg) {s : Sig} (e : s.ct = []) : Leaves (¬ ·) (accepts hash 55 k msg s) := by
  simp only [accepts, verify]
  refine Ends.leaves_bind (P := (¬ ·)) (Tally.after _ fun r => Tally.after _ fun o => ?_) fun a n c => n c.1
  exact fun c => absurd (congrArg List.length (e ▸ c.2)) (by simp only [take, List.length_take, List.length_ofFn, List.length_nil]; omega)
end Leaves

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L)
/-- Each output has an empty commitment hash. -/
abbrev Blank {Q : Type} {R : Q → Type} (P : Prog Q R (Bytes × Sig)) : Prop := Leaves (·.2.ct = []) P
theorem blank_loses (N : ℕ) {P : KeyShown → G.Player (Bytes × Sig)} (h : ∀ w, Blank (P w)) : Always (G.play N P) 0 :=
  never (leaves_aside _ (leaves_aside _ (leaves_aside _ (leaves_aside _ (Tally.after _ fun _ => Tally.after _ fun w =>
    Ends.leaves_bind (leaves_serve (h w) _ _) fun _ e => Ends.leaves_bind (refuses _ _ _ e) fun _ n c => n c.1)))))
theorem blank_wire (N : ℕ) {A : Player F.R (Bytes × Sig)} (h : Blank A) : World.rom.nma65 true (forger C C'.1 N (Wire.translate C C'.1 N A)) = 0 := by
  have f : Blank (Wire.translate C C'.1 N A) := leaves_inside _ h _ _
  generalize Wire.translate C C'.1 N A = B at f
  have g (k) : Blank (forger C C'.1 N B k) := leaves_hosted (leaves_hosted f _ _) _ _
  generalize forger C C'.1 N B = B' at g
  exact ((never (Tally.after _ fun k => Ends.leaves_bind (g _) fun _ e => refuses _ _ _ e)).pr _).trans ENNReal.toReal_zero
attribute [local irreducible] Common.Leaves in
theorem blank_forger (X : F.Rules C C') (N : ℕ) {P : KeyShown → G.Player (Bytes × Sig)} (h : ∀ w, Blank (P w)) : World.rom.nma65 true (forger C C'.1 N
    (Wire.translate C C'.1 N (Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))) = 0 := by
  have a (w) : Blank (G.undigested (P w)) := leaves_aside _ (leaves_hosted (h w) _ _)
  have b (w) : Blank (L.unpadded (G.undigested (P w))) := leaves_aside _ (leaves_hosted (a w) _ _)
  have c (w) : Blank (carried X (L.unpadded (G.undigested (P w)))) :=
    Tally.after _ fun _ => Tally.after _ fun _ => leaves_aside _ (leaves_hosted (b w) _ _)
  have d (w) : Blank (translate X (carried X (L.unpadded (G.undigested (P w))))) := leaves_inside _ (c w) _ _
  have e : Blank (Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))) :=
    Ends.leaves_via _ (Tally.after _ d)
  exact blank_wire N e

/-- Under each pair of sets some build has this property. With any three hashes of the set-up and any dealer on 64 fresh bytes, some layers and digests meet the premises of `DeployedOnDigests`, the bound
holds with the figure of `TopNumbers` at `a = 128`, and its right side is under `2^-93` for each adversary within the caps whose output is blank. -/
def Below (D : F.Deployment) (d : Chains) : Prop := ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  ∃ V₀ : Build (F.setting C C'), AsSpecified V₀ ∧ ∀ h₁ h₂ h₃ E, Fintype.card E.Fresh = 2 ^ 512 → let V := rebuilt V₀ h₁ h₂ h₃ (.dealer E)
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ b ∧ L.Near (drawn 17 d) (1 / 2 ^ 300) ∧
    ∀ (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ),
      N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) → Capped c q r → c.d ≤ 2 ^ 64 → c.e ≤ 2 ^ 128 → let m := F.relayed c + r
      let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
      let bound := V.terms X.profile (G.play N P) c.d c.e + 1.002 * bits 94 +
        factors p.N * (2 ^ (0.19 + (128 : ℝ) / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits 128))
      V.chance X.profile (G.play N P) < bound ∧ ((∀ w, Blank (P w)) → bound < bits 93)
theorem Topmost.below {D : F.Deployment} {d : Chains} (T : Topmost D d) (n : p.N ≤ 25) (most : F.most ≤ 512) : Below D d := fun C C' sub => by
  obtain ⟨V₀, -, as, T⟩ := T.2 C C' sub false
  refine ⟨V₀, as, fun h₁ h₂ h₃ E fresh => ?_⟩
  obtain ⟨L, G, pages, vok, near, T⟩ := T h₁ h₂ h₃ (.dealer E)
  refine ⟨L, G, pages, vok, near, fun N P c q r cap calls k hd he => ?_⟩
  have m := relayed_le most k
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := k
  refine ⟨T N P c q r 128 cap calls c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉, fun blank => ?_⟩
  have a := no_solver_term _ (D.rules C C').profile (blank_loses G N blank) E rfl c.d c.e
  have b : Specified.dealtCost E c.d c.e ≤ 1 / 2 ^ 319 := by
    have x : (c.d : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hd
    have y : (c.e : ℝ) ≤ 2 ^ 128 := by exact_mod_cast he
    have names : Fintype.card (rehash V₀ h₁ h₂ h₃).Dg = 2 ^ 512 := as.names
    rw [Specified.dealtCost, fresh, names, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ (2 : ℝ) ^ 64 * (2 ^ 128 + 2 ^ 64) / 2 ^ 512 + (2 ^ 64) ^ 2 / 2 ^ 512 := by gcongr
      _ ≤ _ := by norm_num
  have e := power_le (a := 128) n (add_le_add (blank_forger G (D.rules C C') N blank).le (collisions_le c₁ m))
  have f : (2 : ℝ) ^ (0.19 + (128 : ℝ) / 256) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have g : max (0 + bits 188) (bits 128) = 1 / 2 ^ 128 := by rw [bits_ofNat 188, bits_ofNat 128]; exact max_eq_right (by norm_num)
  rw [g] at e
  have join {t u v y : ℝ} (h₁ : t ≤ 1 / 2 ^ 319) (h₂ : v ≤ 1.002 * y * (1 / 2 ^ 128)) (h₃ : y ≤ 2) (h₄ : u = 1 / 2 ^ 94) : t + 1.002 * u + v < 1 / 2 ^ 93 := by
    subst h₄; norm_num at *; linarith
  rw [bits_ofNat 93]
  exact join (a.trans_le b) e f (bits_ofNat 94)

/-- **The bound is under `2^-93` on an instance,** on the row 17 of 25 beside 8, at the widths of chains that fit, with batches of up to 128, on one slot and on nine. -/
theorem bound_below : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    ∀ κ ∈ [1, 9], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ Below D d := by
  obtain ⟨d, fit, h⟩ := one_instance
  refine ⟨d, fit, fun κ hκ => ?_⟩
  obtain ⟨F, a, b, D, T⟩ := h κ hκ
  exact ⟨F, a, b, D, T.1, T.below le_rfl (b.trans_le (by norm_num))⟩

end MoulinTables.Run.Witness
