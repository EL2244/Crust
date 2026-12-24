import Refine.Glaze.Witness.Carried.Argument
import Refine.Glaze.Witness.Carried.Written
/-! # Functions that read the tables -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

section
variable (hN : Y.ρ.N < 2 ^ 16) (φ : Form) (g : Y.Tables) (Γ : Setting) (hΓ : Γ.perBlock = Y.ρ.K)
theorem ex_steer : ∃ t : Public × Bytes × List ℕ → Option Pick, ∀ k mu w, (t (k, mu, padList w)).map (·.c) = (picked g k mu w).map chal := by
  obtain ⟨t, h⟩ := exists_fun (fun _ : Public × Bytes × Pad 10 => True) (fun a => (a.1, a.2.1, padList a.2.2))
    (fun a => (picked g a.1 a.2.1 a.2.2).map fun c => (⟨(0, 0), [], [], chal c, none⟩ : Pick)) fun ⟨k, mu, w⟩ ⟨k', mu', w'⟩ _ _ e => by
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain rfl := padList_same e
      rfl
  exact ⟨t, fun k mu w => (congrArg (Option.map (·.c)) (h (k, mu, w) trivial)).trans (Option.map_map ..)⟩
include hN
theorem ex_commit : ∃ t : Bytes × Bytes × List ℤ → Option (Option Bytes), ∀ (b : Name Y.G) seed κ f, b.2.2 < 2 ^ 16 →
    fixed (argued g) ((sealedAt g b seed κ).commit b) = .pure f → t (named b, str seed, .ofFn κ) = some (some (str (widen f.digest))) := by
  obtain ⟨t, h⟩ := exists_fun (γ := Option (Option Bytes))
    (fun a : Name Y.G × B32 × (Fin 128 → ℤ) × Front => a.1.2.2 < 2 ^ 16 ∧
      fixed (argued g) ((sealedAt g a.1 a.2.1 a.2.2.1).commit a.1) = .pure a.2.2.2)
    (fun a => (named a.1, str a.2.1, List.ofFn a.2.2.1)) (fun a => some (some (str (widen a.2.2.2.digest))))
    fun ⟨b, s, κ, f⟩ ⟨b', s', κ', f'⟩ ha hb e => by
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e
      obtain rfl := context_same (G := Y.G) hN ha.1 hb.1 e1
      obtain rfl := str_same e2
      obtain rfl := List.ofFn_inj.1 e3
      obtain rfl : f = f' := pure_same (ha.2.symm.trans hb.2)
      rfl
  exact ⟨t, fun b seed κ f a e => h (b, seed, κ, f) ⟨a, e⟩⟩
theorem ex_leaf : ∃ t : Bytes × Bytes × Before → Option (Option (List F)), ∀ (b : Name Y.G) seed (x : Leaf), b.2.2 < 2 ^ 16 →
    t (named b, str seed, before x) =
      some (if x.1.Fits then some (leafList fun c => x.entries c - held (sealedAt g b seed x.1.κ).col c.1) else none) := by
  obtain ⟨t, h⟩ := exists_fun (γ := Option (Option (List F))) (fun a : Name Y.G × B32 × Leaf => a.1.2.2 < 2 ^ 16)
    (fun a => (named a.1, str a.2.1, before a.2.2)) (fun a => some (if a.2.2.1.Fits then
      some (leafList fun c => a.2.2.entries c - held (sealedAt g a.1 a.2.1 a.2.2.1.κ).col c.1) else none))
    fun ⟨b, s, x⟩ ⟨b', s', x'⟩ ha hb e => by
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e
      obtain rfl := context_same (G := Y.G) hN ha hb e1
      obtain rfl := str_same e2
      obtain rfl := before_same e3
      rfl
  exact ⟨t, fun b seed x a => h (b, seed, x) a⟩
theorem ex_leafDigest : ∃ t : Bytes × ℕ × List F × Bytes → Bytes, ∀ (b : Name Y.G) k x salt, b.2.2 < 2 ^ 16 →
    t (named b, k, leafList x, str salt) = str (widen (argued g (.entries b k x salt))) := by
  obtain ⟨t, h⟩ := exists_fun (γ := Bytes) (fun a : Name Y.G × ℕ × Glaze.Game.Opened × B24 => a.1.2.2 < 2 ^ 16)
    (fun a => (named a.1, a.2.1, leafList a.2.2.1, str a.2.2.2)) (fun a => str (widen (argued g (.entries a.1 a.2.1 a.2.2.1 a.2.2.2))))
    fun ⟨b, k, x, s⟩ ⟨b', k', x', s'⟩ ha hb e => by
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e3⟩ := Prod.mk.inj e
      obtain rfl := context_same (G := Y.G) hN ha hb e1
      obtain rfl := leafList_same e2
      obtain rfl := str_same e3
      rfl
  exact ⟨t, fun b k x salt a => h (b, k, x, salt) a⟩
include hΓ
theorem ex_prove : ∃ t : Input × Before × ℕ × Bytes × Bytes → Option (Option Bytes), ∀ u : Proving Y, u.Holds g →
    t (statement Γ u.r u.s (str (widen u.f.digest)) (leafList (u.m.leaf u.s.n).1), before (u.m.values u.s.n), u.radius,
      str u.seed, str u.seed') = some (u.o.map fun o => φ.enc o.proof) :=
  exists_fun (γ := Option (Option Bytes)) (Proving.Holds g) _ _
    fun ⟨⟨id, i, root⟩, s, seed, seed', m, a, f, radius, o⟩ ⟨⟨id', i', root'⟩, s', seed₂, seed₂', m', a', f', radius', o'⟩ ha hb e => by
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e⟩ := Prod.mk.inj e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨e4, e5⟩ := Prod.mk.inj e
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
      obtain ⟨rfl, rfl, sh, -, lf⟩ := statement_same (G := Y.G) hN rfl (hΓ ▸ a1) e1
      obtain rfl := str_same e4
      obtain rfl := str_same e5
      have n : s.n = s'.n := congrArg (·.1) sh
      have x := before_same e2
      dsimp only at a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 lf x
      obtain rfl : a = a' := Fin.ext (by rw [a2, b2, n])
      have p := prove_eq g _ a3 a4 a7
      have p' := prove_eq g _ b3 b4 b7
      rw [← x, ← n] at b5
      obtain rfl : f = f' := pure_same (a5.symm.trans b5)
      rw [← x, ← leafList_same lf, ← proves_same sh, ← sh, ← n] at p'
      have := congrArg (Option.map φ.enc) (pure_same (p.symm.trans p'))
      rw [Option.map_map, Option.map_map] at this
      exact congrArg some this
theorem ex_verify : ∃ t : Input × Bytes → Option Bool, ∀ (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x π, s.n / Y.ρ.K < 2 ^ 16 →
    t (statement Γ r s (str d) (leafList x), π) = some (decide (∃ p ∈ φ.dec π,
      fixed (argued g) (p.check (r.1, r.2.1, s.n / Y.ρ.K) s.shown (narrow d) x) = .pure True)) := by
  obtain ⟨t, h⟩ := exists_fun (γ := Option Bool)
    (fun a : Root Y.G × FullClaim Y.G × Dig × Glaze.Game.Opened × Bytes => a.2.1.n / Y.ρ.K < 2 ^ 16)
    (fun a => (statement Γ a.1 a.2.1 (str a.2.2.1) (leafList a.2.2.2.1), a.2.2.2.2))
    (fun a => some (decide (∃ p ∈ φ.dec a.2.2.2.2, fixed (argued g)
      (p.check (a.1.1, a.1.2.1, a.2.1.n / Y.ρ.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1) = .pure True)))
    fun ⟨⟨id, i, root⟩, s, d, x, π⟩ ⟨⟨id', i', root'⟩, s', d', x', π'⟩ ha hb e => by
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl, sh, e1, e2⟩ := statement_same (G := Y.G) hN rfl (hΓ ▸ ha) e
      obtain rfl := str_same e1
      obtain rfl := leafList_same e2
      have n : s.n = s'.n := congrArg (·.1) sh
      dsimp only
      rw [sh, n]
  exact ⟨t, fun r s d x π a => h (r, s, d, x, π) a⟩
end

theorem statement_numbers (X X' : Outer) (k k' : Public) (r : Root Y.G) (s d x) :
    statement (Y.numbers X k) r s d x = statement (Y.numbers X' k') r s d x := by simp only [statement, Setup.numbers]
theorem reads (row : Y.ρ ∈ rows) (φ : Form) (g : Y.Tables) (hg : Y.Drawn g) (B : ℕ) : ∃ X, ReadsAll X g φ B := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 ∧ ρ.K < 2 ^ 16 := by simp [rows]
  have hN := (small _ row).1
  obtain ⟨H, hH⟩ := exists_gives hN (small _ row).2 g hg B
  choose shake hs using fun x => ex_str (g (.inl (.inl x)))
  obtain ⟨steer, h1⟩ := ex_steer g
  obtain ⟨commit, h2⟩ := ex_commit hN g
  obtain ⟨leaf, h3⟩ := ex_leaf hN g
  obtain ⟨leafDigest, h4⟩ := ex_leafDigest hN g
  obtain ⟨X₀⟩ : Nonempty Outer := ⟨⟨H, shake, default, default, default, default, default, default⟩⟩
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨prove, h5⟩ := ex_prove hN φ g (Y.numbers X₀ k₀) rfl
  obtain ⟨verify, h6⟩ := ex_verify hN φ g (Y.numbers X₀ k₀) rfl
  refine ⟨⟨H, shake, fun k mu w => steer (k, mu, w), fun c s κ => commit (c, s, κ), fun c s x => leaf (c, s, x),
    fun c k x s => leafDigest (c, k, x, s), fun st x r s s' => prove (st, x, r, s, s'), fun _ st π => verify (st, π)⟩,
    hH _ rfl hs fun b k x salt h _ => h4 b k x salt h, h1, fun b seed κ f _ => h2 b seed κ f, h3, fun k r s seed seed' m a f radius o => ?_, fun _ k r s d x π h => ?_⟩
  · intro b x z a1 a2 a3 a4 a5 a6 a7
    rw [statement_numbers _ X₀ k k₀]
    exact h5 ⟨r, s, seed, seed', m, a, f, radius, o⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
  · rw [statement_numbers _ X₀ k k₀]
    exact h6 r s d x π h

theorem _root_.Refine.Glaze.Play.written : Written := fun Y row => by
  let φ := Coder.form
  have all (g : Y.Tables) (B : ℕ) : ∃ X, Y.Drawn g → ReadsAll X g φ B := by
    by_cases h : Y.Drawn g
    · exact (reads row φ g h B).imp fun _ e _ => e
    · exact ⟨⟨default, default, default, default, default, default, default, default⟩, fun e => (h e).elim⟩
  choose X hX using all
  exact ⟨⟨⟨φ, X⟩, hX⟩, rfl, rfl⟩
theorem _root_.Refine.Glaze.Play.readable : Readable := fun Y row => (written Y row).elim fun K _ => ⟨K⟩

end Refine.Glaze.Play.Reader
