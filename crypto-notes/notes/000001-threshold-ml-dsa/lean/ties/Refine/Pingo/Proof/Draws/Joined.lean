import Refine.Pingo.Statement.Joined
import Refine.Pingo.Proof.Draws
import Refine.GlazeProof.Proof.Runs
/-! # The draws meet the premises of the steps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Dr
theorem ints_inj {ty} {a b : List (IScalar ty)} (h : ints a = ints b) : a = b :=
  List.map_injective_iff.2 (fun _ _ => IScalar.eq_of_val_eq) h
theorem fn_of {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) : (fun t : Fin n => (l[t.val]!).val) = x := funext fun t => by
  have l1 : l.length = n := by have := congrArg List.length h; rwa [ints, List.length_map, List.length_ofFn] at this
  have lt : t.val < l.length := by have := t.2; omega
  have := congrArg (·[t.val]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, t.2, dif_pos, List.getElem?_eq_getElem lt, Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos l _ lt, this]
theorem len_of {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) : l.length = n := by
  have := congrArg List.length h; rwa [ints, List.length_map, List.length_ofFn] at this
theorem mem_of {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) {v} (hv : v ∈ l) : ∃ t, v.val = x t := by
  have : v.val ∈ List.ofFn x := h ▸ List.mem_map_of_mem hv
  obtain ⟨t, e⟩ := List.mem_ofFn.1 this; exact ⟨t, e.symm⟩
theorem fixed_eq {x y} (h : IsFixed x y) : x = epsilon (IsFixed · y) := by
  have h' := epsilon_spec (p := (IsFixed · y)) ⟨x, h⟩
  generalize epsilon (IsFixed · y) = z at h'
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := z
  congr 1
  exacts [alloc.vec.Vec.ext _ _ (ints_inj (h.1.trans h'.1.symm)), Std.Array.ext _ _ (ints_inj (h.2.1.trans h'.2.1.symm)),
    UScalar.eq_of_val_eq (h.2.2.trans h'.2.2.symm)]
theorem latent_eq {x y} (h : IsLatent x y) : x = epsilon (IsLatent · y) := by
  have h' := epsilon_spec (p := (IsLatent · y)) ⟨x, h⟩
  generalize epsilon (IsLatent · y) = z at h'
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := z
  congr 1
  exacts [UScalar.eq_of_val_eq (h.1.trans h'.1.symm), IScalar.eq_of_val_eq (h.2.1.trans h'.2.1.symm),
    alloc.vec.Vec.ext _ _ (ints_inj (h.2.2.trans h'.2.2.symm))]
theorem runs_map {α β γ : Type} {x : Result α} {s : Option β} {g : β → γ} {R : α → γ → Prop} (h : Runs x s fun a y => R a (g y)) :
    Runs x (s.map g) R := by cases s <;> exact h
theorem runs_some {α β : Type} {x : Result α} {s : Option β} {R : α → β → Prop} (h : Runs x s R) {y} (e : s = some y) : ∃ a, R a y := by
  subst e; obtain ⟨a, -, h⟩ := spec_imp_exists h; exact ⟨a, h⟩
theorem on_stream {α : Type} {d f i} (h : Gives d f i) (o : Option α) : onStream f i o = o := if_pos ⟨d, h⟩
theorem of_stream {α : Type} {f i} {o : Option α} {y} (h : onStream f i o = some y) : (∃ d, Gives d f i) ∧ o = some y := by
  unfold onStream at h; split at h; exacts [⟨‹_›, h⟩, nomatch h]
end Dr
open Dr in
theorem joined_draws : Joined := by
  intro _ hw Γ key K O live T S A hr ha ht hk
  have drew {x w} (h : (own O Γ.row T S (Fips204.toMat A)).Drew x w) : (∃ hat : Fin 257 → ℤ, IntsAre x.direction.val hat ∧ ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2 ∧
      x.u.val < 2 ^ 32) ∧ w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w) := by
    obtain ⟨⟨f, i, j, e⟩, tr, b, k, p, e'⟩ := h
    obtain ⟨⟨d, hd⟩, e⟩ := of_stream e
    obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨r, h1, -, h2, -, h3⟩ := runs_some (fixes hw d f i hd) e
    cases e1
    rw [← fixed_eq h1]
    exact ⟨⟨_, h1.1, h2, h1.2.2 ▸ h3⟩, ht tr b k p w e'⟩
  refine ⟨⟨⟨ha.start, ha.verdict, ha.step⟩, ha.twist, ha.steer⟩, fun d f i hd => ?_, fun d f i x w hd h => ?_, fun d f i n t l g hd hn hg h => ?_⟩
  · simp only [own, on_stream hd]
    refine runs_map ((fixes hw d f i hd).mono fun r y _ ⟨h1, h2, _, h4, h5⟩ => ⟨fixed_eq h1, h2, fun a ha => ?_, h1.2.2 ▸ h5⟩)
    obtain ⟨t, e⟩ := mem_of h1.2.1 ha; exact e ▸ h4 t
  · obtain ⟨⟨hat, h1, h2, h3⟩, h4, h5⟩ := drew h
    have := latents hw d f i x w hat (T w) hd h1 h2 h3 h4 h5
    rw [← fn_of h1] at this
    simp only [own, on_stream hd]
    refine runs_map (this.mono fun r y hy ⟨a1, a2, a3, a4, a5⟩ => ⟨latent_eq a1, a2, len_of a1.2.2, ?_, by rw [a1.1, a1.2.1]; exact a3,
      by rw [a1.1, a1.2.1]; exact a4, fun v hv => ?_⟩)
    · obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 hy
      rw [a1.1, ← e]
    · obtain ⟨t, e⟩ := mem_of a1.2.2 hv
      have := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans_lt a5
      exact e ▸ abs_lt_of_sq_lt_sq (this.trans (by norm_num)) (by norm_num)
  · obtain ⟨p1, p2, p3⟩ := hk n t hn
    obtain ⟨x, w, f', i', j, h, e⟩ := h
    obtain ⟨⟨hat, h1, h2, h3⟩, h4, h5⟩ := drew h
    obtain ⟨⟨d', hd'⟩, e⟩ := of_stream e
    obtain ⟨y, e, e1⟩ := Option.map_eq_some_iff.1 e
    rw [fn_of h1] at e
    obtain ⟨r, a1, -, -, -, a5⟩ := runs_some (latents hw d' f' i' x w hat (T w) hd' h1 h2 h3 h4 h5) e
    have hl : IsLatent l y.1 := by cases e1; exact latent_eq a1 ▸ a1
    obtain ⟨q1, q2⟩ := (nonces hw key.group.val Γ.row hr).2 A t (S n) d f i g y.1.2.2 p2 p3 hd (by rw [hg, ← show ints l.g.val = _ from hl.2.2]; exact List.map_take) a5
    simp only [own, fn_of hl.2.2]
    refine runs_map ?_
    rcases e2 : nonceAt Γ.row (S n) (Fips204.toMat A) y.1.2.2 f i with _ | z
    · exact q1 p1 e2
    refine Runs.some (spec_mono (q2 z e2) ?_)
    rintro ⟨r, d''⟩ ⟨b1, b2, b3, b4, b5, b6⟩
    refine ⟨b1, b2.ge.trans' (by norm_num), b5, fun p hp v hv => ?_, ?_, funext fun k => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
      have ha' : a < 11 := by scalar_tac
      have hc' : c < 256 := by simpa using hc
      have := b4 ⟨256 * a + c, by omega⟩
      rw [← b3, joined] at this
      dsimp only at this
      rw [show (256 * a + c) / 256 = a by omega, show (256 * a + c) % 256 = c by omega, getElem!_pos r.y.val a ha,
        getElem!_pos (r.y.val[a]).val c hc] at this
      exact this.trans (by norm_num)
    · dsimp only; rw [b6]
    · rw [← b3]; rfl

end Refine.Pingo
