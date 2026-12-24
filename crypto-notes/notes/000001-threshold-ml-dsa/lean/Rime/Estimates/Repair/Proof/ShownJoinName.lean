import Rime.Estimates.Proof.ShownJoinName
import Rime.Estimates.Repair.Proof.ShownJoinPre
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
section
export Rime.Estimates.Shown (noDraw_mapM eval_mapM)
end
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {Tie : Ties ρ W} {g : Table ρ W} {s : Upper ρ W} {X : Draw ρ}
  {kept : Fin ρ.n → Option (Loaded ρ W)}
export Rime.Estimates.Shown (slots_starred placed run_loads)
theorem avg_naming {gid sid vs} (h : s.group = none) (F : _ → ℝ≥0∞) : avg (fixed g (drawing C' (.name gid sid vs) (s, X))) F =
    avg (unif (Draw ρ)) fun X => avg (fixed (tab g X) (Dealt.answer C' (.name gid sid vs) s)) fun r => F (r.1, r.2, X) := by
  unfold drawing
  dsimp only
  rw [if_pos ⟨rfl, h⟩]
  exact (Hyb.avg_bind' ..).trans (congrArg _ (funext fun X => (congrArg (avg · F) ((fixed_map ..).trans
    (congrArg _ (fixed_route ..)))).trans (Hyb.avg_map ..)))
theorem fixed_ready (sid : Dig) (shares : Fin ρ.n → Option (Loaded ρ W)) : fixed (tab g X) ((parties (Gs ρ W)).mapM fun i =>
      (shares i).elim (pure true) fun a => Masked.ready i a.1 <$> (noise (.estimate sid) id i).via (Dealt.serves (T := Up ρ W) i a.2)) =
    .pure ((parties (Gs ρ W)).map fun i => (shares i).elim true fun a => Masked.ready i a.1 (strings (W := W) X (g (.inl sid)) i a.2)) := by
  have n (i k) (x) : NoDraw (Dealt.serves (T := Up ρ W) i k x) := by
    cases x <;> first | exact noDraw_call _ | (simp only [Dealt.serves]; split_ifs; exacts [noDraw_call _, noDraw_pure _])
  rw [fixed_eval _ (noDraw_mapM (fun i => ?_) _), eval_mapM]
  · refine congrArg _ (List.map_congr_left fun i _ => ?_)
    cases shares i with
    | none => rfl
    | some a => exact (eval_map ..).trans (congrArg _ ((eval_via ..).trans (eval_noise ..)))
  · cases shares i with
    | none => trivial
    | some a => exact noDraw_map _ (noDraw_via (noise_noDraw _ _ _) (n _ _))
export Rime.Estimates.Shown (named)
theorem fixed_name {gid sid vs img} (a : s.img = some img) (c : s.group = none ∧ ∀ i, Honest (G := Gs ρ W) i → (s.shares i).isSome) :
    ∃ lost, fixed (tab g X) (Dealt.answer C' (.name gid sid vs) s) =
      .pure ((), { s with group := some ⟨named gid vs s.rho s.A s.ks img, sid⟩, lost := lost }) ∧
    (lost = false → ∀ i, ∀ a ∈ s.shares i, Masked.ready i a.1 (strings (W := W) X (g (.inl sid)) i a.2)) := by
  obtain ⟨rho, A, ks, star, _, shares, lost, group, links, log⟩ := s
  cases a
  refine ⟨_, (congrArg _ (if_pos c)).trans ((fixed_map ..).trans ((congrArg _ (fixed_ready ..)).trans (PMF.pure_map ..))),
    fun e i a ha => ?_⟩
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.all_map, List.all_eq_true] at e
  simpa [show shares i = some a from ha] using e.2 i (List.mem_finRange i)
export Rime.Estimates.Shown (closing)
theorem avg_closing {gid sid vs} {u : Above ρ W} {t} (c : u.img.isSome ∧ u.hints = none ∧ ∀ i ∉ W.C, (u.kept i).isSome) (F : _ → ℝ≥0∞) :
    avg (run C' g (host C' (.name gid sid vs) u) t) F = avg (unif (Draw ρ)) fun X =>
      avg (run C' g (closing gid vs u fun i => hints C' u.y X (g (.inl sid)) i ((u.kept i).getD 0)) t) F := by
  simp only [host]
  rw [if_pos c, run_bind, run_side, PMF.pure_bind, run_bind, run_sample, Hyb.avg_bind', Hyb.avg_map]; rfl
theorem run_closing {gid vs x y img h} (a : s.star = some (some x)) (b : s.img = some img) (q : ∀ i ∉ W.C, (kept i).isSome)
    (d : ∀ i, ∀ a ∈ kept i, i ∉ W.C ∧ (∀ C ∈ held (G := Gs ρ W) i, Common.image s.A (starred C' x.2 i a.1 C) = img C) ∧
      ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheck ρ.nb ρ.nom ρ.tilt ρ.off (shareOf (starred C' x.2 i a.1) i S - ρ.guess i S.1 (h i))) :
    run C' g (closing gid vs (early s kept y).1 h) (early s kept y).2 = .pure (((), { (early s kept y).1 with hints := some h }),
      { (early s kept y).2 with
        shares := fun i => (kept i).map (placed C' x.2 h i), group := some (named gid vs s.rho s.A s.ks img) }) := by
  have l : run C' g (loads kept h (parties (Gs ρ W))) (early s kept y).2 =
      .pure ((), { (early s kept y).2 with shares := fun i => (kept i).map (placed C' x.2 h i) }) :=
    (run_loads (x := (y, x.2)) d _ (List.nodup_finRange _) _ (by simp [early, a]) b rfl fun _ _ => rfl).trans
      (by simp only [List.mem_finRange, if_true])
  obtain ⟨rho, A, ks, star, _, shares, lost, group, links, log⟩ := s
  cases b
  refine (run_bind ..).trans ((congrArg (PMF.bind · _) l).trans ((PMF.pure_bind ..).trans ((run_bind ..).trans ?_)))
  rw [run_below]
  refine (PMF.pure_bind ..).trans (congrArg (fun t => PMF.pure (_, t)) (if_pos ⟨rfl, fun i hi => Option.isSome_map.trans (q i hi)⟩))
theorem pre_name (hN : Noises) (M : Mirrors Tie) (h0 : 0 < ρ.t) (ht : ρ.t < ρ.n) (hC : W.C ⊆ C'.1) (gid sid vs) {F F'}
    (N : Next C' Tie g F F') (h : Pre C' s kept) : Bounded C' g (.name gid sid vs) s X kept F F' := by
  rcases h.shares with ⟨a, -⟩ | ⟨x, img, a, b, c, d⟩
  · refine pre_still N h () (fun _ => by simp only [Dealt.answer, a]; rfl) rfl fun y => ?_
    simp only [host]; rw [if_neg fun q => by simp [early, a] at q]; rfl
  have same (i) : (s.shares i).isSome = (kept i).isSome := (congrArg _ (d i).1).trans Option.isSome_map
  by_cases q : ¬ ∀ i ∉ W.C, (kept i).isSome
  · refine pre_still N h () (fun _ => ?_) rfl fun y => ?_
    · simp only [Dealt.answer, b]; rw [if_neg fun p => q fun i hi => same i ▸ p.2 i hi]; rfl
    · simp only [host]; rw [if_neg fun p => q p.2.2]; rfl
  replace q := not_not.1 q
  let V (y) (h : Fin ρ.n → Fin ρ.n → Pair) :=
    avg (run C' g (closing gid vs (early s kept y).1 h) (early s kept y).2) fun r => F' (r.1.1, r.1.2, r.2)
  have e : bare s = Rest.hintLaw ρ.family x.2 := by rw [bare, a]
  rw [Bounded, avg_early, avg_naming h.group, e]
  refine le_trans (Hyb.avg_mono _ fun X => ?_) ((hN ρ W C' x.2 (g (.inl sid)) (fun i => (kept i).getD 0)
    (fun h => ⨅ y, V y h) h0 ht.le hC).trans (Hyb.avg_mono _ fun y => ?_))
  swap
  · rw [avg_closing ⟨by simp [early, b], rfl, q⟩]
    exact Hyb.avg_mono _ fun X => iInf_le _ y
  obtain ⟨lost, p, ok⟩ := fixed_name (C' := C') (g := g) (X := X) (gid := gid) (sid := sid) (vs := vs) b ⟨h.group, fun i hi => (same i).trans (q i hi)⟩
  rw [p, avg_pure]
  cases lost
  swap
  · exact (N.lost _ _ _ rfl).trans_le zero_le
  have got (i a) (ha : a ∈ kept i) : (kept i).getD 0 = a := by rw [Option.mem_def.1 ha]; rfl
  replace ok (i a) (ha : a ∈ kept i) := of_decide_eq_true (ok rfl i (starred C' x.2 i a.1, a.2) ((d i).1.trans (by rw [ha]; rfl)))
  dsimp only
  rw [if_pos fun i hi j => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (q i fun p => hi (hC p))
    rw [got i a ha]; exact (ok i a ha).1 j]
  refine le_iInf fun y => le_of_le_of_eq ?_ ((congrArg (avg · _) (run_closing a b q fun i a ha =>
    ⟨((d i).2 a ha).1, (images c ..).2 ((d i).2 a ha).2, by simp only [got i a ha]; exact (ok i a ha).2⟩)).trans (avg_pure ..)).symm
  refine N.post (gr := ⟨named gid vs s.rho s.A s.ks img, sid⟩) ?_ ()
  refine ⟨⟨rfl, rfl, Option.some_ne_none _⟩, ⟨rfl, h.log.symm, rfl⟩, ⟨by simp [a],
    show s.star.map _ ≠ none by simp [a], by simp [b], show s.img ≠ none by simp [b], fun i hi => ⟨Option.isSome_iff_ne_none.1 ((same i).trans (q i hi)),
      Option.isSome_iff_ne_none.1 (q i hi)⟩⟩, fun i e => ⟨?_, fun _ => rfl⟩, fun i E k e => ?_⟩
  · have : kept i = none := by simpa using (d i).1.symm.trans e
    simp [this]
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 ((d i).1.symm.trans e)
  cases e
  have z : (fun S : SignerSet (Gs ρ W) => ρ.guess i S.1 fun j => (Masked.estimate i (starred C' x.2 i ((kept i).getD 0).1)
      (strings (W := W) X (g (.inl sid)) i ((kept i).getD 0).2) j).getD 0) =
      centre (asks g X i a.2) ⟨named gid vs s.rho s.A s.ks img, sid⟩ ⟨i, s.ks i, starred C' x.2 i a.1⟩ := by
    funext S; rw [got i a ha, centre, eval_noise]
  refine ⟨z, ?_, fun _ => h.links ▸ M.start ..⟩
  rw [← z]; exact congrArg (Option.map _) ha
end Rime.Estimates.Repair.Shown
