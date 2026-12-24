import Refine.Glaze.Proof.Game.Laws
import Refine.Glaze.Proof.Game.Rows
import Refine.Glaze.Proof.Joined
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Normal.Radius
/-! # The code's samplers are lawful -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes each)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem HasLaw.view {α β : Type} {S : Sampler α} {v v' : α → β} {p} (h : HasLaw S v p) (e : ∀ f i, ∀ y ∈ S f i, v' y.1 = v y.1) :
    HasLaw S v' p := ⟨h.1, fun i b => by
  rw [← h.2 i b]
  congr 1
  ext f
  exact exists_congr fun y => and_congr_right fun hy => by rw [e f i y hy]⟩
theorem ofFn_fn {x : List ℤ} {n : ℕ} (h : x.length = n) : List.ofFn (fn (n := n) x) = x :=
  List.ext_getElem (by simp [h]) fun j _ b => by rw [List.getElem_ofFn, fn, getElem!_pos x j b]

theorem lawful (ρ Δ rules heavy shape O t A) (κ : Key) (i) (k : Common.KeyOnly.Public) (d) (hρ : Listed ρ) (h : Programs O ρ t A)
    (hA : SameMatrix A k) (hk : ∀ S, across (G := ⟨ρ, .spec, Δ, rules, heavy⟩) S (·.val) = κ.set →
      let x := Δ.rest d S i; let h := Δ.shape x; κ.kappa = .ofFn (selfAdjoint h) ∧ Holding ρ t x ∧ shape x h = (t.inverse, t.phi)) :
    @Lawful _ (kit ρ Δ rules heavy shape) O κ i k d := by
  intro S hS x a
  obtain ⟨e1, e2, e3⟩ := hk S hS
  obtain ⟨o1, o2, o3, o4, o5⟩ := h
  obtain ⟨-, l2, l3⟩ := laws ρ hρ shape
  refine ⟨?_, fun n => ?_, fun y r w ⟨f, s, j, e⟩ turn => ?_, fun c l ⟨y, s, r, f, u, j, e⟩ => ?_⟩
  · rw [e1, Vector.toList_ofFn]
    refine List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_ofFn]; rfl) fun n b _ => ?_
    have : n < 128 := by rwa [List.length_ofFn] at b
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn, Glaze.Game.selfAdjoint, dif_pos this]
  · obtain ⟨p, law, e⟩ := law_fix ρ shape
    rw [o1]
    refine (law.many n).hasLaw _ ?_
    show (each n fun _ => (routine ρ shape).draws.listed a) = _
    rw [e, PMF.map_comp]
    refine (Common.Ladder.each_map n (fun _ => p) _).trans ?_
    refine congrArg (PMF.map · _) (funext fun z => funext fun m => ?_)
    rw [Function.comp, getElem!_pos _ _ (by simp), List.getElem_ofFn]
    rfl
  · rw [o1] at e
    obtain ⟨⟨z, j'⟩, ez, e⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨e, -⟩ := Prod.mk.inj e
    have len : y.direction.length = 257 := by rw [← e, Sample.direction, List.length_map]; exact draws_length ez
    have v (m : ℕ) : m % 32 = ((m % 32 : ℕ) : ZMod 32).val := by rw [ZMod.val_natCast, Nat.mod_mod]
    have same : attempting O y (w.shift.val, w.shift'.val) r = committing t A y (w.shift.val, w.shift'.val) r := by
      funext f u
      simp only [attempting, committing, o2, o3, Option.bind_some]
    rw [same]
    refine (l2 t A k x ⟨a, fn y.a, y.j, y.j'⟩ (fn y.direction) w r y e2 e3 hA turn.1 (ofFn_fn len).symm (by rw [← e]; exact v _)
      (by rw [← e]; exact v _)).view fun f u q hq => Prod.ext (Prod.ext ?_ rfl) rfl
    obtain ⟨q', -, rfl⟩ := Option.map_eq_some_iff.1 hq
    have := radius_le (Sample.shell y.j y.j' (w.shift.val, w.shift'.val)) f u (by unfold Sample.shell; split <;> omega)
    show (Normal.radius _ f u + 2 ^ 53) / 2 ^ 54 % 2 ^ 32 = (Normal.radius _ f u + 2 ^ 53) / 2 ^ 54
    omega
  · rw [o2] at e
    have len : l.g.length = 257 := by
      rw [← (Prod.mk.inj (Option.some.inj e)).1]
      simp only [Rotation.apply, List.length_map, List.length_range]
    have := l3 x a (l.rho, fn l.g) l.shell c
    rw [latentOf, ofFn_fn len] at this
    rw [o4, o5, e1]
    exact this

theorem cut₁ (a t : ℕ) : ((a : ℤ) ^ 2 - 16 ^ 2 * t).toNat = a ^ 2 - 256 * t := by
  rw [← Nat.cast_pow]
  omega
theorem cut₂ (a t : ℕ) : (12 * (a : ℤ) ^ 2 - t * 8184 ^ 2 - 16 ^ 2 * (12 * t)).toNat = 12 * a ^ 2 - t * 8184 ^ 2 - 256 * (12 * t) := by
  rw [← Nat.cast_pow]
  omega
theorem serves : Serves := by
  refine ⟨lawful, fun g A L K Z a m ea hr fit => ?_⟩
  have same := sameRows a ea _ hr
  rw [m.derived, spec_ok] at same
  obtain ⟨ρ, hρ, sizes, d1, d2, m0, b, -⟩ := same
  obtain ⟨D, z⟩ := m.sized
  obtain ⟨a', e', tab⟩ := spec_imp_exists tabled.1
  obtain rfl : a' = a := by simpa using e'.symm.trans ea
  have : printed g.row ∈ a'.val.map printed := List.mem_map_of_mem hr
  rw [tab] at this
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, -, pr⟩ := List.mem_map.1 this
  simp only [printed, Prod.mk.injEq] at pr sizes
  obtain ⟨f65, -, bits, pr'⟩ := pr
  have cell : g.derived.cell.val = 8184 := by rw [D.format.2.2, ← bits]; decide
  obtain ⟨u, v, euv⟩ : ∃ x y, K.tested.variances.val = [x, y] := List.length_eq_two.1 (by simp)
  have var := fit.2.1
  simp only [keyOf, setting, D.variances, euv, cell, d1, d2, ← sizes.1] at var
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at var
  have v1 : (Nonce.restOf K.tested).v₁ = Spec.variance ρ false := by
    show Nonce.fraction K.tested.variances.val[0]! = _
    rw [euv, List.getElem!_cons_zero, Nonce.fraction, var.1.1, var.1.2, cut₁, Int.toNat_natCast, Spec.variance]
  have v2 : (Nonce.restOf K.tested).v₂ = Spec.variance ρ true := by
    show Nonce.fraction K.tested.variances.val[1]! = _
    rw [euv, List.getElem!_cons_succ, List.getElem!_cons_zero, Nonce.fraction, var.2.1, var.2.2, cut₂, Spec.variance]
    exact Prod.ext rfl (by dsimp only; omega)
  clear var tab pr'
  have scale : g.derived.inverse_scale.val = inverseScale ρ := by rw [D.scale.2.2.2, ← D.scale.1, m0, inverseScale]
  obtain ⟨row, d, pub, st, sm, pp, per, centre⟩ := g
  obtain ⟨fmt, t, n, sg, wd, _, _, _, lv, ch, cb, pb⟩ := row
  obtain rfl : .MlDsa65 = fmt := f65
  refine ⟨ρ, hρ, A, .rfl, sizes.2.1, sizes.1, ?_, v1, v2⟩
  dsimp only at scale b cell
  unfold Programs own
  dsimp only
  rw [scale, b, show d.cell.val.toNat = 8184 by rw [cell]; decide]
  exact ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩

end Refine.Glaze.Play
