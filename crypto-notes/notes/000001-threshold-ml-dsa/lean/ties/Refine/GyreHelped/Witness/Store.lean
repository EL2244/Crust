import Refine.GyreHelped.Proof.Store.Real
import Refine.GyreHelped.Witness.Pinned
/-! # What a writer with the guard passes, and where a kept MAC does not -/
noncomputable section
namespace Refine.GyreHelped.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical
open gyre_helped

variable {K : Type} {F : Kind K} {r : Fin 256} {O : Oracles}
theorem Good.loads (h : Good F r) (R : F.Returns O) (g) {p x} (hx : F.Held p x) : ∃ (b : Slice U8) (p' : key.Public),
    bytes b.val = F.stored O g p x ∧ F.load g p.kid (F.me x) b = ok (some (p', x)) ∧ ∀ P, IsPublic p P → IsPublic p' P := by
  obtain ⟨b, hb⟩ := exists_slice (b := F.stored O g p x) (by
    rw [Small, Kind.stored, Kind.whole, List.length_append, List.length_append, mac_length, mark_length]; exact (h.starts hx).2.2.2)
  obtain ⟨p', e⟩ := R g p x b hx hb
  exact ⟨b, p', hb, e⟩
theorem Good.rewrites (h : Good F r) (R : F.Returns O) (me : ∀ x z, F.me (F.repin x z) = F.me x)
    (moves : ∀ {P P' : Setting} {x z}, F.Holds x P → P'.kid = P.kid → P'.N = P.N → P'.m = P.m → IsPin z P' → F.Holds (F.repin x z) P')
    (met : ∃ p p' P P' x, IsPublic p P ∧ IsPublic p' P' ∧ F.Holds x P ∧ P'.kid = P.kid ∧ P'.N = P.N ∧ P'.m = P.m ∧ P'.a = P.a ∧ P'.t ≠ P.t) :
    F.Rewrites O := by
  refine ⟨fun g p p' P P' x hp hp' hx k n m => ?_, met⟩
  obtain ⟨b, p'', e1, e2, same⟩ := h.loads R g ⟨P', hp', moves hx k n m hp'.pin⟩
  have kk : p'.kid = p.kid := Aeneas.Std.Array.ext _ _ (bytes_injective (hp'.kid.trans (k.trans hp.kid.symm)))
  exact ⟨b, p'', e1, by rw [← kk, ← me x (pinOf p'), e2], same P' hp'⟩
/-- An oracle that is 1 on one input and 0 on all others. -/
def spike (g : Guard) (c : Bytes) : Oracles := ⟨0, fun _ l _ => if l = [bytes g.val, c] then 1 else 0, 0⟩
theorem stops {g p x d} (hd : d = F.body p x ++ List.ofFn (0 : Fin 32 → Fin 256)) (M : F.Moved (spike g d)) : F.Stops (spike g d) g p x :=
    fun hx g' c kid me b hb ne e => by
  have whole : F.whole (spike g d) p x = d := by
    have zero (a : Bytes) : (spike g d).short (label "image") [a] = 0 := funext fun _ => if_neg fun e => by simpa using congrArg List.length e
    rw [Kind.whole, mark, zero, hd]
  refine (M g g' p x b c kid me hx hb e).2 fun h => ne ?_
  rw [whole] at h ⊢
  have := congrArg (·[0]?) h
  by_contra no
  have other : ¬ (g'.val = g.val ∧ c = d) := fun ⟨u, v⟩ => no (by rw [Aeneas.Std.Array.ext _ _ u, v])
  simp [mac, spike, other] at this
theorem rewrites : Rewrites := fun W => by
  refine ⟨fun X O hX => ?_, fun g p => ⟨fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨C, D⟩ := claim W X O hX
    obtain ⟨P, P', p, p', k, y, l, z, hp, hp', kid, a, sh, ne, hk, hl, -⟩ := Witness.falseT W
    have kid : P'.kid = P.kid := by rw [← hp.kid, ← hp'.kid, kid]
    have sh := hp'.shape.symm.trans ((congrArg (nats ·.val) sh).trans hp.shape)
    simp only [List.cons.injEq] at sh
    refine ⟨holder_good.rewrites C.2.2.1 (fun _ _ => rfl) ?_ ⟨p, p', P, P', k, hp, hp', ⟨y, hk⟩, kid, sh.1, sh.2.2.1, a, ne⟩,
      helper_good.rewrites D.2.2.1 (fun _ _ => rfl) ?_ ⟨p, p', P, P', l, hp, hp', ⟨z, hl⟩, kid, sh.1, sh.2.2.1, a, ne⟩,
      fun g p P hp => ⟨fun x s ⟨y, hx⟩ => ?_, fun x x' ⟨y, hx⟩ ⟨y', hx'⟩ => ?_⟩⟩
    · rintro ⟨⟩ ⟨⟩ x z ⟨y, hx⟩ rfl rfl rfl hz
      exact ⟨⟨y.me, y.s1, y.sigma, y.K, y.holder, y.helper⟩, hx.me, hx.s1, hx.sigma, hx.K, hx.holder, hx.helper, hx.kid, hz⟩
    · rintro ⟨⟩ ⟨⟩ x z ⟨y, hx⟩ rfl rfl rfl hz
      exact ⟨⟨y.me, y.K, y.holder, y.peer⟩, hx.me, hx.K, hx.holder, hx.peer, hx.kid, hz⟩
    · obtain ⟨v, hv⟩ := exists_words (small_ofFn s (by norm_num))
      obtain ⟨b, p', e1, e2, -⟩ := holder_good.loads C.2.2.1 g (p := p) (x := { x with s1 := v })
        ⟨P, hp, { y with s1 := s }, hx.me, hv, hx.sigma, hx.K, hx.holder, hx.helper, hx.kid, hx.pin⟩
      exact ⟨v, b, p', hv, e1, e2⟩
    · obtain ⟨b, p', e1, e2, -⟩ := helper_good.loads D.2.2.1 g (p := p) (x := { x with k := x'.k })
        ⟨P, hp, { y with K := y'.K }, hx.me, hx'.K, hx.holder, hx.peer, hx.kid, hx.pin⟩
      exact ⟨b, p', e1, e2⟩
  · let O := spike g ((@holder real).body p x ++ List.ofFn (0 : Fin 32 → Fin 256))
    exact ⟨O.ext, O, plays_ext O, stops (F := @holder O.ext) rfl (claim W _ O (.inl (plays_ext O))).1.2.2.2.2⟩
  · let O := spike g ((@helper real).body p x ++ List.ofFn (0 : Fin 32 → Fin 256))
    exact ⟨O.ext, O, plays_ext O, stops (F := @helper O.ext) rfl (claim W _ O (.inl (plays_ext O))).2.2.2.2.2⟩
end Refine.GyreHelped.Store
