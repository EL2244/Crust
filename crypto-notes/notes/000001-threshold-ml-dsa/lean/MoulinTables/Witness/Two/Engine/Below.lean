import MoulinTables.Witness.Two.Engine.Together
import MoulinTables.Witness.Engine.Below
import MoulinTables.Proof.Two.Engine.WholeBound

/-! # The topmost bound is under 1 on an instance, in two rounds

As in three rounds (`Witness/Engine/Below`). -/
noncomputable section
set_option exponentiation.threshold 800
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting _root_.MoulinTables.Two.Wire Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinCores.Join
open MoulinTables.Two.Witness (large middle)
open MoulinTables.Wire.Ends (Tally.after)
open MoulinTables.Run.Witness (Blank never refuses leaves_serve leaves_aside leaves_hosted leaves_inside)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V} (G : Digests L)
theorem blank_loses (N : ℕ) {P : KeyShown → G.Player (Bytes × Sig)} (h : ∀ w, Blank (P w)) : Always (G.play N P) 0 :=
  never (leaves_aside _ (leaves_aside _ (leaves_aside _ (leaves_aside _ (Tally.after _ fun _ => Tally.after _ fun w =>
    MoulinTables.Wire.Ends.leaves_bind (leaves_serve (h w) _ _) fun _ e => MoulinTables.Wire.Ends.leaves_bind (refuses _ _ _ e) fun _ n c => n c.1)))))
theorem blank_wire (N : ℕ) {A : Player F.R (Bytes × Sig)} (h : Blank A) : World.rom.nma65 true (forger C C'.1 N (Wire.translate C C'.1 N A)) = 0 := by
  have f : Blank (Wire.translate C C'.1 N A) := leaves_inside _ h _ _
  generalize Wire.translate C C'.1 N A = B at f
  have g (k) : Blank (forger C C'.1 N B k) := leaves_hosted (leaves_hosted f _ _) _ _
  generalize forger C C'.1 N B = B' at g
  exact ((never (Tally.after _ fun k => MoulinTables.Wire.Ends.leaves_bind (g _) fun _ e => refuses _ _ _ e)).pr _).trans ENNReal.toReal_zero
attribute [local irreducible] Common.Leaves in
theorem blank_forger (X : F.Rules C C') (N : ℕ) {P : KeyShown → G.Player (Bytes × Sig)} (h : ∀ w, Blank (P w)) : World.rom.nma65 true (forger C C'.1 N
    (Wire.translate C C'.1 N (Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))))) = 0 := by
  have a (w) : Blank (G.undigested (P w)) := leaves_aside _ (leaves_hosted (h w) _ _)
  have b (w) : Blank (L.unpadded (G.undigested (P w))) := leaves_aside _ (leaves_hosted (a w) _ _)
  have c (w) : Blank (carried X (L.unpadded (G.undigested (P w)))) :=
    Tally.after _ fun _ => Tally.after _ fun _ => leaves_aside _ (leaves_hosted (b w) _ _)
  have d (w) : Blank (translate X (carried X (L.unpadded (G.undigested (P w))))) := leaves_inside _ (c w) _ _
  have e : Blank (Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))) :=
    MoulinTables.Wire.Ends.leaves_via _ (Tally.after _ d)
  exact blank_wire N e

/-- Under each pair of sets some build has this property. With any three hashes of the set-up and any dealer on 64 fresh bytes, some layers and digests meet the premises of `DeployedOnDigests`, the bound
holds with the figure `y` of `TopNumbers` at `a = 128`, and its right side is under `2 y` for each adversary within the caps whose output is blank. -/
def Below (D : F.Deployment) (d : Chains) (y : ℝ) : Prop := ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  ∃ V₀ : Build (F.setting C C'), AsSpecified V₀ ∧ ∀ h₁ h₂ h₃ E, Fintype.card E.Fresh = 2 ^ 512 → let V := rebuilt V₀ h₁ h₂ h₃ (.dealer E)
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ b ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) ∧
    ∀ (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ),
      N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) → MoulinTables.Run.Capped c q r → c.d ≤ 2 ^ 64 → c.e ≤ 2 ^ 128 → let m := F.relayed c + r
      let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
      let bound := V.terms X.profile (G.play N P) c.d c.e + y +
        factors p.N * (2 ^ (0.21 + (128 : ℝ) / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits 128))
      V.chance X.profile (G.play N P) < bound ∧ ((∀ w, Blank (P w)) → bound < 2 * y)
theorem Topmost.below {D : F.Deployment} {d : Chains} {y : ℝ} (T : Topmost D d y) (n : p.N ≤ 25) (most : F.most ≤ 128) (hy : bits 117 ≤ y) : Below D d y := fun C C' sub => by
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
  have f : (2 : ℝ) ^ (0.21 + (128 : ℝ) / 256) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
  have g : max (0 + bits 188) (bits 128) = 1 / 2 ^ 128 := by rw [bits_ofNat 188, bits_ofNat 128]; exact max_eq_right (by norm_num)
  rw [g] at e
  have join {t v x : ℝ} (h₁ : t ≤ 1 / 2 ^ 319) (h₂ : v ≤ 1.002 * x * (1 / 2 ^ 128)) (h₃ : x ≤ 2) (h₄ : 1 / 2 ^ 117 ≤ y) : t + y + v < 2 * y := by
    norm_num at *; linarith
  exact join (a.trans_le b) e f (bits_ofNat 117 ▸ hy)

/-- **The bound is under `2^-115.9` at 17 of 25 beside 8 on row 2, and under `2^-92.9` at 7 of 10 beside 3 on row 2s,** at the widths of chains that fit, with batches of up to 128, on one slot and on slots. -/
theorem bound_below : ∀ x ∈ [(large, 9, 1.003 * bits 117), (middle, 4, 1.002 * bits 94)], ∃ d : Chains, ChainsFit d ∧
    let p : Profile := { x.1 with dev := devs x.1.row.n d }
    ∀ κ ∈ [1, x.2.1], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, D.Ok (2 ^ 256) (bits 256) ∧ Below D d x.2.2 := fun x hx => by
  obtain ⟨d, fit, h⟩ := one_instance x hx
  refine ⟨d, fit, fun κ hκ => ?_⟩
  obtain ⟨F, a, b, D, T⟩ := h κ hκ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  refine ⟨F, a, b, D, T.1, T.below ?_ b.le ?_⟩ <;> rcases hx with rfl | rfl
  exacts [le_rfl, (by decide : 10 ≤ 25), by dsimp only; linarith [bits_pos 117], by dsimp only; rw [bits_ofNat 117, bits_ofNat 94]; norm_num]

end MoulinTables.Two.Run.Witness
