import Refine.GlazeNamed.Proof.Game.Laws.Finish
/-! # The law of latent and nonce -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical MeasureTheory ProbabilityTheory
open scoped ENNReal
open Common (Bytes each unif)
open Mldsa (read)
variable {α β γ : Type}
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

instance : Countable Latent := Function.Injective.countable (f := fun x : Latent => (x.shell, x.rho, x.g)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by
  cases e; rfl

/-- On uniform bytes, latent and nonce have the law of the game. -/
theorem law_committing {ρ} (sp : Split ρ) (σ : Shape) (t A cell) (k : Common.KeyOnly.Public) (x) (e : Entry) (a) (w : Twist .spec) (r) (fixed : Fixed)
    (h : Holding ρ t x) (hσ : σ x e.κ = (t.inverse, t.phi)) (hA : SameMatrix A k) (hr : Turns r w.word) (ha : fixed.direction = List.ofFn a)
    (hj : fixed.j = e.j.val) (hj' : fixed.j' = e.j'.val) : HasLaw (committing t A cell fixed (w.shift.val, w.shift'.val) r)
      (fun y => (((y.1.rho + 2 ^ 53) / 2 ^ 54, y.1.rho, fn y.1.g), pairOf y.2.y)) ((rowRoutine ρ σ).draws.committed k.1.2 x (e, a) w) := by
  set S := committing t A cell fixed (w.shift.val, w.shift'.val) r
  have ends : ∀ (f : Flow) i, ∃ f' : Flow, (∀ j < i + 16, f' j = f j) ∧ (S f' i).isSome := nonce_ends sp h hA cell fixed _ r
  let word (b : Bytes) : Word 128 := Fin.ofNat _ (Normal.wide b)
  have words : Law (fun f i => some (word (read f i 16), i + 16)) (unif (Word 128)) :=
    ((Law.bytes 16).map word).congr (fun _ _ => rfl) (by
      rw [wide_law, PMF.map_comp, show word ∘ (fun u : Word 128 => wideBytes u.val) = id from funext fun u => ?_, PMF.map_id]
      have := wide_bytes u.isLt []
      rw [List.append_nil] at this
      simp only [Function.comp, word, this, Fin.ofNat_val_eq_self, id])
  have len (u : ℕ) : (wideBytes u).length = 16 := by simp [wideBytes]
  let G (u : Word 128) := (rowRoutine ρ σ).draw a w.word (e.shell w) u
  have lat (f i) : Sample.latent fixed (w.shift.val, w.shift'.val) r f i = (latentOf (G (word (read f i 16))) (e.shell w), i + 16) := by
    have sh : Sample.shell fixed.j fixed.j' (w.shift.val, w.shift'.val) = e.shell w := by
      rw [hj, hj', Sample.shell, Entry.shell, shell, ZMod.val_add, ZMod.val_add]
    have lt : Normal.wide (read f i 16) < 2 ^ 128 := by
      have a := Nm.number_lt ((read f i 16).take 8)
      have b := Nm.number_lt (((read f i 16).drop 8).take 8)
      simp only [List.length_take, List.length_drop, Nm.read_length] at a b
      norm_num at a b
      unfold Normal.wide; omega
    have rad : Normal.radius (e.shell w) f i = (series σ).radius (e.shell w) (word (read f i 16)) := by
      have := wide_bytes (word (read f i 16)).isLt []
      rw [List.append_nil] at this
      show _ = Normal.radius _ (opening (wideBytes _)) 0
      unfold Normal.radius
      rw [read_opening _ (len _), this, show (word (read f i 16)).val = _ from Nat.mod_eq_of_lt lt]
    rw [Sample.latent, sh, ha, same_turn hr, List.map_ofFn]
    rw [rad]
    rfl
  have step (f i) : S f i = (some (word (read f i 16), i + 16)).bind fun y =>
      (Nonce.build t A cell ((List.ofFn (G y.1).2).take 256) f y.2).map fun z => ((latentOf (G y.1) (e.shell w), z.1), z.2) := by
    simp only [S, committing, lat, Option.bind_some, latentOf]
  have each' (u : Word 128) := (law_build sp h hA cell σ (G u).2 (by
    obtain ⟨f, hf, en⟩ := ends (opening (wideBytes u)) 0
    have : word (read f 0 16) = u := by
      have z := wide_bytes u.isLt []
      rw [List.append_nil] at z
      rw [read_congr (a := 0) (b := 16) (fun n _ c => hf n c) le_rfl le_rfl, read_opening _ (len _)]
      simp only [word, z, Fin.ofNat_val_eq_self]
    rw [step, Option.bind_some, this, Option.isSome_map] at en
    exact ⟨f, _, en⟩)).map fun z => (latentOf (G u) (e.shell w), z)
  refine Law.hasLaw ((words.bind (fun u => (each' u).near) fun u _ => each' u).congr step rfl) _ ?_
  rw [PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  have i1 : (series σ).inverse x e.κ = (t.inverse[·]) := by simp only [series, hσ]
  have i2 : (series σ).phi x e.κ = (t.phi[·]) := by simp only [series, hσ]
  rw [← i1, ← i2]
  refine congrArg (PMF.map · _) (funext fun y => Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) ?_)
  · show round ((2 : ℝ) ^ 10 * (((G u).1 : ℤ) / 2 ^ 64)) = roundedUp (G u).1 54
    rw [← round_up _ _ (by norm_num)]
    congr 1
    ring
  · have z (v : Fin 257 → ℤ) : v = fn (List.ofFn v) := funext fun j => (get_ofFn v j).symm
    simp only [Function.comp, latentOf, ← z, G]
  · exact Prod.ext (funext (flat_lift y).1) (funext (flat_lift y).2)

end Refine.Glaze.Play
