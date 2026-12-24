import Refine.SeedEngine.Proof.Honest.Shares
/-! # A form less its mask is shared -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit

/-- The points of a form share the form of the values, with degree 2f if it has products. -/
theorem evaluate_shares {P : Plan} (hm : Degree (deg P)) {ring : Ring} (hr : PlainRing ring) {c s S f d : ℕ} {x : ℕ → ℕ → Vec} {v : ℕ → Vec}
    (g : Form) (hs : g.star = none) (hd : f ≤ d) (h2 : g.products.val ≠ [] → 2 * f ≤ d) (h : ∀ w ∈ formWires g, Shares P ring c s S f (fun j => x j w) (v w)) :
    Shares P ring c s S d (fun j => evaluate (x j) ring c g) (evaluate v ring c g) := by
  simp only [Terms.evaluate_plain hs]
  refine Shares.foldl hm g.products.val (g := fun p j => (x j p.1.val).mul (x j p.2.val)) (e := fun p => (v p.1.val).mul (v p.2.val))
    (fun p hp => ?_) ?_
  · exact ((h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))).mul hm
      (h _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))).mono (two_mul f ▸ h2 (List.ne_nil_of_mem hp))
  · cases e : g.linear with
    | none => exact .zero hm hr ..
    | some a => exact (h a.val (List.mem_append_right _ (by simp [e]))).mono hd
theorem add_sub_self {m c : ℕ} (hm : Degree m) {ring : Ring} {a y : Vec} (ha : a.Fills m 1 ring c) (hy : y.Fills m 1 ring c) :
    a.add (y.sub a) = y := by
  have hs := hy.sub hm (.inl rfl) ha
  refine (ha.add hm (.inl rfl) hs).ext hy (fun i _ => ?_) (fun i _ => ?_) fun i _ => ?_
  · rw [(ha.add_at hs i).1, (hy.sub_at ha i).1, add_sub_cancel]
  · rw [(ha.add_at hs i).2.1, (hy.sub_at ha i).2.1, add_sub_cancel]
  · rw [(ha.add_at hs i).2.2, (hy.sub_at ha i).2.2, add_sub_cancel]
theorem shows_out {P : Plan} {p : ℕ} {a o : Wire} (ha : (step P p).mask = some a) (ho : (step P p).out = some o)
    (hs : (step P p).also.val = []) (e : Vec × Vec) (x : Mem) :
    (Party.shows P p e x).points o.val = (x.points a.val).add e.1 := by
  unfold Party.shows
  simp only [ha, ho, hs, List.foldl_nil]
  split
  · simp
  · split <;> simp

theorem formShares_holds : FormShares := by
  intro P x v slot S h p hp s On hmask
  have hm := h.degree
  have hr : PlainRing s.ring := (h.stepsF p hp).1
  refine ⟨fun d e hd hf => ?_, fun a ha o ho y z hy => ?_⟩
  · have base : On d (fun j => s.form.elim ((x j).handed p) (evaluate (x j).points s.ring s.count.val))
        (s.form.elim e (evaluate v s.ring s.count.val)) := by
      cases c : s.form with
      | none => simpa only [c, Option.elim] using hf
      | some g =>
        simp only [c, Option.elim] at hf ⊢
        exact evaluate_shares hm hr g (h.no_star hp c) hd hf.1 hf.2
    unfold masked
    simp only [show ∀ y, pointsAt y s = _ from fun y => funext (h.pointsAt hp y)]
    cases c : s.mask with
    | none => exact base
    | some a => exact base.sub hm ((hmask a c).mono hd)
  · have hs := hmask a ha
    exact (hs.add hm (.const hm (hy.sub hm (.inl rfl) hs.1) ..)).congr (fun j _ => (shows_out ha ho (h.bare hp).2.2.2 (y.sub (v a.val), z) (x j)).symm) (add_sub_self hm hs.1 hy)

end Refine.SeedEngine.Batch.Proof
