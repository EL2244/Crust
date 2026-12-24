import Refine.GlazeNamed.Witness.Carried.Argument
import Refine.GlazeNamed.Witness.Carried.Written
/-! # Functions that read the tables -/
noncomputable section
namespace Refine.Glaze.Play.Reader
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules summed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

section
variable (hN : Y.ρ.N < 2 ^ 16) (φ : Form) (g : Y.Tables) (B : Order Y.G) (Γ : Setting) (hΓ : Γ.perBlock = B.K)
theorem picked_same (R : Rules) (k mu) {x y : Pad 11} (e : padList R.ten x = padList R.ten y) : picked g R k mu x = picked g R k mu y := by
  have t := trim_same e
  have s : summed R.ten R.signers x = summed R.ten R.signers y := by funext i; simp only [summed, t]
  have h : R.high k x = R.high k y := by funext j i; simp only [Rules.high, Rules.move, Rules.point, Rules.offset, s, t]; congr
  have p : R.pick k x = R.pick k y := by funext c; simp only [Rules.pick, t, cell_same e 0]
  simp only [picked, h, p]
/-- A pick carries the commitment hash of its challenge. -/
theorem ex_steer (R : Rules) : ∃ t : Public → Bytes → List ℕ → Option Pick,
    (∀ k mu w, (t k mu (padList R.ten w)).map (·.c) = (picked g R k mu w).map chal) ∧
    ∀ k mu w, ∀ p ∈ t k mu w, ∃ s : Common.Seed, p.ct = str s ∧ p.c = chal (Common.sampleInBall (hashed g (str s))) := by
  let s (k mu w j) : Common.Seed := JointTest.seedOf (hashed g (mu ++ Common.w1Encode (R.high k w j)))
  let c (k mu w j) : Chal := Common.sampleInBall (hashed g (str (s k mu w j)))
  refine ⟨fun k mu l => (anyOf fun w => padList R.ten w = l).bind fun w =>
    (R.pick k w (c k mu w)).map fun j => ⟨(0, 0), [], str (s k mu w j), chal (c k mu w j), none⟩, fun k mu w => ?_, fun k mu l p hp => ?_⟩
  · have ex : ∃ v, padList R.ten v = padList R.ten w := ⟨w, rfl⟩
    rw [← picked_same g R k mu ex.choose_spec]
    simp only [anyOf, dif_pos ex, Option.bind_some, Option.map_map]
    exact (Option.map_map chal (c k mu ex.choose) _).symm
  · obtain ⟨w, -, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨_, rfl, rfl⟩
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
theorem ex_prove : ∃ t : Input × Before × ℕ × Bytes × Bytes → Option (Option Bytes), ∀ u : Proving Y, u.Holds g B →
    t (statement Γ u.r u.s (str (widen u.f.digest)) (leafList (u.m.leaf u.s.n).1), before (u.m.values u.s.n), u.radius,
      str u.seed, str u.seed') = some (u.o.map fun o => φ.enc o.proof) :=
  exists_fun (γ := Option (Option Bytes)) (Proving.Holds g B) _ _
    fun ⟨⟨id, i, root⟩, s, seed, seed', m, f, radius, o⟩ ⟨⟨id', i', root'⟩, s', seed₂, seed₂', m', f', radius', o'⟩ ha hb e => by
      obtain ⟨e1, e⟩ := Prod.mk.inj e
      obtain ⟨e2, e⟩ := Prod.mk.inj e
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨e4, e5⟩ := Prod.mk.inj e
      obtain ⟨a1, a2, a0, a3, a4, a5, a6, a7⟩ := ha
      obtain ⟨b1, b2, b0, b3, b4, b5, b6, b7⟩ := hb
      obtain ⟨rfl, rfl, sh, -, lf⟩ := statement_same (G := Y.G) hN rfl (hΓ ▸ a1) (a2.trans b2.symm) e1
      obtain rfl := str_same e4
      obtain rfl := str_same e5
      have n : s.n = s'.n := congrArg (·.1) sh
      have x := before_same e2
      dsimp only at a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 lf x
      have p := prove_eq g _ a3 (a0 ▸ a4) a7
      have p' := prove_eq g _ b3 (b0 ▸ b4) b7
      rw [a0] at p
      rw [b0] at p'
      rw [← x, ← n] at b5
      obtain rfl : f = f' := pure_same (a5.symm.trans b5)
      rw [← x, ← leafList_same lf, ← proves_same sh, ← sh, ← n] at p'
      have := congrArg (Option.map φ.enc) (pure_same (p.symm.trans p'))
      rw [Option.map_map, Option.map_map] at this
      exact congrArg some this
theorem ex_verify : ∃ t : Input × Bytes → Option Bool, ∀ (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x π, s.n / B.K < 2 ^ 16 → s.size = B.row →
    t (statement Γ r s (str d) (leafList x), π) = some (decide (∃ p ∈ φ.dec π,
      fixed (argued g) (p.check (r.1, r.2.1, s.n / B.K) s.shown (narrow d) x) = .pure True)) := by
  obtain ⟨t, h⟩ := exists_fun (γ := Option Bool)
    (fun a : Root Y.G × FullClaim Y.G × Dig × Glaze.Game.Opened × Bytes => a.2.1.n / B.K < 2 ^ 16 ∧ a.2.1.size = B.row)
    (fun a => (statement Γ a.1 a.2.1 (str a.2.2.1) (leafList a.2.2.2.1), a.2.2.2.2))
    (fun a => some (decide (∃ p ∈ φ.dec a.2.2.2.2, fixed (argued g)
      (p.check (a.1.1, a.1.2.1, a.2.1.n / B.K) a.2.1.shown (narrow a.2.2.1) a.2.2.2.1) = .pure True)))
    fun ⟨⟨id, i, root⟩, s, d, x, π⟩ ⟨⟨id', i', root'⟩, s', d', x', π'⟩ ha hb e => by
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl, sh, e1, e2⟩ := statement_same (G := Y.G) hN rfl (hΓ ▸ ha.1) (ha.2.trans hb.2.symm) e
      obtain rfl := str_same e1
      obtain rfl := leafList_same e2
      have n : s.n = s'.n := congrArg (·.1) sh
      dsimp only
      rw [sh, n]
  exact ⟨t, fun r s d x π a b => h (r, s, d, x, π) ⟨a, b⟩⟩
end

theorem statement_numbers (X X' : Outer) (k k' : Public) (B : Order Y.G) (r : Root Y.G) (s d x) :
    statement (Y.numbers X k B) r s d x = statement (Y.numbers X' k' B) r s d x := by simp only [statement, Setup.numbers]
theorem reads (row : Y.ρ ∈ rows) (onRows : Y.Δ.OnRows) (φ : Form) (g : Y.Tables) (hg : Y.Drawn g) (B : Order Y.G) : ∃ X, ReadsAll X g φ B := by
  have small : ∀ ρ ∈ rows, ρ.N < 2 ^ 16 ∧ ρ.K < 2 ^ 16 := by decide +kernel
  have hN := (small _ row).1
  obtain ⟨H, hV, hH⟩ := exists_gives hN g hg B (small _ (onRows B.row)).2
  choose shake hs using fun x => ex_str (g (.inl (.inl (.inl x))))
  obtain ⟨steer, h1, h0⟩ := ex_steer g B.rules
  obtain ⟨commit, h2⟩ := ex_commit hN g
  obtain ⟨leaf, h3⟩ := ex_leaf hN g
  obtain ⟨leafDigest, h4⟩ := ex_leafDigest hN g
  obtain ⟨X₀⟩ : Nonempty Outer := ⟨⟨H, shake, default, default, default, default, default, default⟩⟩
  obtain ⟨k₀⟩ : Nonempty Public := ⟨((fun _ => 0, fun _ _ _ => 0), fun _ => 0)⟩
  obtain ⟨prove, h5⟩ := ex_prove hN φ g B (Y.numbers X₀ k₀ B) rfl
  obtain ⟨verify, h6⟩ := ex_verify hN φ g B (Y.numbers X₀ k₀ B) rfl
  refine ⟨⟨H, shake, steer, fun c s κ => commit (c, s, κ), fun c s x => leaf (c, s, x),
    fun c k x s => leafDigest (c, k, x, s), fun st x r s s' => prove (st, x, r, s, s'), fun st π => verify (st, π)⟩,
    hH _ rfl hs fun b k x salt h _ => h4 b k x salt h, h1, fun k mu w p hp ct c e => ?_, fun b seed κ f _ => h2 b seed κ f, h3,
    fun k r s seed seed' m f radius o => ?_, fun k r s d x π h h' => ?_⟩
  · obtain ⟨s, e1, e2⟩ := h0 k mu w p hp
    rw [e1, List.take_of_length_le (str_len s).le, ← chal_same (e2.symm.trans e)]
    exact hV ct s
  · intro b x z a1 a2 a0 a3 a4 a5 a6 a7
    rw [statement_numbers _ X₀ k k₀]
    exact h5 ⟨r, s, seed, seed', m, f, radius, o⟩ ⟨a1, a2, a0, a3, a4, a5, a6, a7⟩
  · rw [statement_numbers _ X₀ k k₀]
    exact h6 r s d x π h h'

theorem _root_.Refine.Glaze.Play.written : Written := fun Y row onRows => by
  let φ := Coder.form
  have all (g : Y.Tables) (B : Order Y.G) : ∃ X, Y.Drawn g → ReadsAll X g φ B := by
    by_cases h : Y.Drawn g
    · exact (reads row onRows φ g h B).imp fun _ e _ => e
    · exact ⟨⟨default, default, default, default, default, default, default, default⟩, fun e => (h e).elim⟩
  choose X hX using all
  exact ⟨⟨⟨φ, X⟩, hX⟩, rfl, rfl⟩
theorem _root_.Refine.Glaze.Play.readable : Readable := fun Y row onRows => (written Y row onRows).elim fun K _ => ⟨K⟩

end Refine.Glaze.Play.Reader
