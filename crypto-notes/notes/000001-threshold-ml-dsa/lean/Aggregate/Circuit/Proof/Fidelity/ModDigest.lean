import Aggregate.Circuit.Proof.Fidelity.DigestJoin
import Aggregate.Circuit.Proof.Fidelity.ModJoint
import Aggregate.Inner.Proof.RingCheck.Link
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Link Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk

open Finset Aggregate.Circuit.Rounds
open scoped Classical
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Fidelity.Link hiding point pick value pushLinks weight linkEval PointAt Shows spec_point sum_clear sum_words spec_value link1 evalZero evalOne follows_link1 shows_of links_ok links_follow
open Aggregate.Iop.Inner (wordOf)

namespace Aggregate.Iop.Mod.Fidelity.DigestLink

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

variable (φ σ) in
def PointAt (n : ℕ) (u : E) (p : Point R) : Prop :=
  Agree φ σ n (fun k => if k < 6 then u ^ 2 ^ (9 + k) else 0) p.pl ∧
    Agree φ σ 9 (fun k => u ^ 2 ^ k) p.cw ∧ Agree φ σ 16 (eqv 4 fun k => u ^ 2 ^ k) p.lo ∧
    Agree φ σ 25 (eqv 5 fun k => u ^ 2 ^ (4 + k)) p.blk

theorem spec_point (u : Lc R) (n : ℕ) :
    Spec X σ (Link.point X.O u n) fun p => PointAt φ σ n (Walk.val φ σ u) p := by
  refine (spec_squares (φ := φ) 14 u).bind fun c => (V.eqFirst φ (c.take 4) 16).bind fun lo =>
    (V.eqFirst φ ((c.take 9).drop 4) 25).bind fun blk => Spec.pure fun _ hb hl hc => ?_
  have hc4 : (c.take 4).length = 4 := by simp [hc.1]
  have hc5 : ((c.take 9).drop 4).length = 5 := by simp [hc.1]
  refine ⟨⟨by simp [Tree.toList], fun k hk => ?_⟩, ⟨by simp [hc.1], fun k hk => ?_⟩,
    ⟨hl.2.1, fun k hk => ?_⟩, ⟨hb.2.1, fun k hk => ?_⟩⟩
  · rw [at'_eq, vals_toList, if_pos hk]
    change _ = Fidelity.vals φ σ (c.drop 9) k
    rw [V.vals_drop]
    beta_reduce
    split_ifs with h4
    · rw [hc.2 _ (by omega)]
    · exact (V.vals_past φ (by rw [hc.1]; omega)).symm
  · rw [at'_eq, V.vals_take, if_pos hk, hc.2 _ (by omega)]
  · rw [at'_eq, hl.2.2 k hk, hc4]
    exact Link.eqv_congr (fun b hb => by rw [V.vals_take, if_pos hb, hc.2 _ (by omega)]) k
  · rw [at'_eq, hb.2.2 k hk, hc5]
    exact Link.eqv_congr (fun b hb => by
      rw [V.vals_drop, V.vals_take, if_pos (by omega), hc.2 _ (by omega)]) k

theorem sum_clear (F : ℕ → E) : ∑ h ∈ Icc 9 14 ∪ Icc 19 24, F h =
    ∑ j ∈ range 6, F (9 + j) + ∑ j ∈ range 6, F (19 + j) := by
  rw [sum_union (by decide), show Icc 9 14 = Ico 9 15 by decide, show Icc 19 24 = Ico 19 25 by decide,
    sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]

theorem sum_words (p : ℕ → E) (G : ℕ → E) :
    ∑ x ∈ range 512, eqv 9 p x * (if IsClear x then G x else 0) =
      ∑ h ∈ Icc 9 14 ∪ Icc 19 24, (∑ i ∈ range 16, G (16 * h + i) * eqv 4 p i) *
        eqv 5 (fun k => p (4 + k)) h := by
  have e4 : Icc 9 14 ∪ Icc 19 24 ⊆ range 32 := by decide
  rw [show (512 : ℕ) = 16 * 32 from rfl, Front.sum_mul_range,
    ← sum_subset e4 fun h _ hh => sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      rw [if_neg (by unfold IsClear; rwa [show (16 * h + i) / 16 = h by omega]), mul_zero]]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have s1 : eqv 9 p (16 * h + i) = _ := Inner.FrontProof.eqv_split 4 5 p h (show i < 2 ^ 4 from hi')
  rw [if_pos (by unfold IsClear; rwa [show (16 * h + i) / 16 = h by omega]), s1]
  ring

variable [Algebra (ZMod 2) K] {β : Module.Basis (Fin 64) (ZMod 2) K}

variable (φ σ β) in
def Lists (l : InnerStmt) (words : List (Lc R)) : Prop :=
  ∀ y < 10272, algebraMap K E (wordOf β (l.words y).toNat) = Fidelity.vals φ σ words y

theorem clearWord_run (l : InnerStmt) (k s : ℕ) (hs : s < 2) {j i : ℕ} (hj : j < 6) (hi : i < 16) :
    clearWord pinned l k (16 * (9 + 10 * s + j) + i) =
      if 2 * k + s < 107 then l.words (16 * (12 * k + 6 * s + j) + i) else 0 := by
  have e : (if (16 * (9 + 10 * s + j) + i) / 16 < 19 then 0 else 1) = s := by split_ifs <;> omega
  have hE : pinned.E = 107 := rfl
  simp only [clearWord, e, hE, start]
  split_ifs
  · exact congrArg l.words (by omega)
  · rfl

theorem spec_value (g : List (Lc R)) (p : Point R) : Spec X σ (Link.value X.O g p) fun v =>
    ∀ n u (Z : InnerStmt), 6 ≤ n → PointAt φ σ n u p → Lists φ σ β Z g →
      (linkAt pinned β 6 Z u).val = Walk.val φ σ v := by
  refine (spec_need _).bind fun _ =>
    (eachDot (φ := φ) 642 (fun b => cut g (16 * b) 16) fun _ => p.lo).bind fun d =>
    (eachDot (φ := φ) 53 (fun k => cut d (12 * k) 6 ++ cut d (12 * k + 6) 6)
      fun _ => Link.pick p.blk).bind fun s =>
    (eachDot (φ := φ) 1 (fun k => cut d (12 * (53 + k)) 6) fun _ => cut p.blk 9 6).bind fun t =>
    (spec_foldList _ _).mono fun v _ hv ht hs hd hg n u Z hn hp hZ => ?_
  obtain ⟨hpl, -, hlo, hblk⟩ := hp
  have hg' : g.length = 10272 := by simpa using hg
  have h6 : (p.pl.take 6).length = 6 := by simp [hpl.1, hn]
  have hd2 : ∀ b < 642, Fidelity.vals φ σ d b = dotV φ σ (cut g (16 * b) 16) p.lo := hd.2
  have hs2 : ∀ k < 53, Fidelity.vals φ σ s k =
      dotV φ σ (cut d (12 * k) 6 ++ cut d (12 * k + 6) 6) (Link.pick p.blk) := hs.2
  have ht2 : ∀ k < 1, Fidelity.vals φ σ t k = dotV φ σ (cut d (12 * (53 + k)) 6) (cut p.blk 9 6) := ht.2
  have hpl2 : ∀ k < n, (if k < 6 then u ^ 2 ^ (9 + k) else 0) = Fidelity.vals φ σ p.pl k := hpl.2
  have hD : ∀ b < 642, Fidelity.vals φ σ d b =
      ∑ i ∈ range 16, Fidelity.vals φ σ g (16 * b + i) * eqv 4 (fun k => u ^ 2 ^ k) i := fun b hb => by
    rw [hd2 b hb, dotV_left (by omega)]
    exact sum_congr rfl fun i hi => by rw [hlo.2 i (mem_range.1 hi)]; rfl
  have hB : ∀ b < 25, Fidelity.vals φ σ p.blk b = eqv 5 (fun k => u ^ 2 ^ (4 + k)) b := fun b hb =>
    (hblk.2 b hb).symm
  rw [Walk.val, hv.2, h6, map_sum]
  change ∑ k ∈ range 64, eqv 6 (fun k => u ^ 2 ^ (9 + k)) k * ∑ x ∈ range 512,
    eqv 9 (fun k => u ^ 2 ^ k) x * (if IsClear x then
      algebraMap K E (wordOf β (clearWord pinned Z k x).toNat) else 0) = ∑ k ∈ range 64, _
  refine sum_congr rfl fun k hk => ?_
  have hk' : k < 64 := mem_range.1 hk
  rw [map_mul, V.map_eqv_evs, V.map_evs, sum_words, sum_clear]
  congr 1
  · exact Link.eqv_congr (fun b hb => by
      rw [V.vals_take, if_pos hb, ← hpl2 b (by omega), if_pos hb]) k
  have half : ∀ s < 2, ∑ j ∈ range 6, (∑ i ∈ range 16, algebraMap K E
      (wordOf β (clearWord pinned Z k (16 * (9 + 10 * s + j) + i)).toNat) *
        eqv 4 (fun k => u ^ 2 ^ k) i) * eqv 5 (fun k => u ^ 2 ^ (4 + k)) (9 + 10 * s + j) =
      if 2 * k + s < 107 then
        ∑ j ∈ range 6, Fidelity.vals φ σ d (12 * k + 6 * s + j) * Fidelity.vals φ σ p.blk (9 + 10 * s + j) else 0 := by
    intro s hs
    split_ifs with h
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [hD _ (by omega), hB _ (by omega)]
      congr 1
      exact sum_congr rfl fun i hi => by
        have := mem_range.1 hi
        rw [clearWord_run Z k s hs ‹_› ‹_›, if_pos h, hZ _ (by omega)]
    · refine sum_eq_zero fun j hj => ?_
      rw [sum_eq_zero fun i hi => by
        rw [clearWord_run Z k s hs (mem_range.1 hj) (mem_range.1 hi), if_neg h]
        simp [wordOf], zero_mul]
  have one := half 0 (by norm_num)
  have two := half 1 (by norm_num)
  simp only [mul_zero, add_zero, mul_one, Nat.reduceAdd] at one two
  rw [one, two, V.vals_append, V.vals_append, List.length_append, hs.1, ht.1]
  by_cases h53 : k < 53
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos h53, hs2 k h53, Link.pick,
      dotV_append (by
        rw [length_cut _ _ _ (by rw [hd.1]; omega), length_cut _ _ _ (by rw [hblk.1]; omega)]),
      dotV_cut (by rw [hd.1]; omega), dotV_cut (by rw [hd.1]; omega)]
  · by_cases h54 : k < 54
    · rw [if_pos (by omega), if_neg (by omega), if_pos h54, if_neg h53, ht2 _ (by omega),
        dotV_cut (by rw [hd.1]; omega), add_zero, show 53 + (k - 53) = k by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h54, add_zero, Fidelity.vals,
        List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate,
        V.val_nil]

theorem pushed [Fintype E] (n : ℕ) (l : Top.BitClaim R) (words : List (Lc R)) (hn : 6 ≤ n) :
    SpecT X σ (Link.pushLinks X.O n l words) fun m o m' =>
    ∀ Z : InnerStmt, Lists φ σ β Z words → ∃ u v,
      Runs X (link1 pinned β 6 Z) [drawE X φ 1 first] m (linkAt pinned β 6 Z u) m' ∧
      PointAt φ σ n u o.1 ∧ (linkAt pinned β 6 Z u).val = Walk.val φ σ v ∧
      o.2 = [⟨l.row, 7168, 10, l.value⟩, ⟨o.1.pl, 7168, 9, v⟩] := by
  refine monoT (bindT (t_chal steps) fun u => bindT (liftT (spec_point (φ := φ) u n)) fun p =>
    bindT (liftT (spec_value (φ := φ) (β := β) words p)) fun v => pureT _) ?_
  rintro - m _ _ ⟨u, m₁, hu, p, _, ⟨hp, rfl⟩, v, _, ⟨hv, rfl⟩, rfl, rfl⟩ Z hZ
  exact ⟨Walk.val φ σ u, v, hu.runs (φ := φ) rfl (runs_ret rfl), hp, hv n _ Z hn hp hZ, rfl⟩

omit [Algebra (ZMod 2) K] in
theorem evalZero (p : Point R) (bit word ps pj : List (Lc R)) (hj : pj.length = 10) :
    Spec X σ (Link.linkEval X.O p (bit ++ word) ps pj) fun c => bit.length = 6 → ps.length = 6 →
      Walk.val φ σ c = extension 10
        (fun b w => eqv 6 (Link.at' φ σ bit) b * eqv 10 (Link.at' φ σ word) w) (Link.at' φ σ ps) (Link.at' φ σ pj) := by
  have h := Link.evalZero (X := X) (φ := φ) (σ := σ) p bit word ps pj hj
  rw [Iop.Fidelity.Link.linkEval, if_pos hj] at h
  rwa [Link.linkEval, if_pos hj]

theorem evalOne {lb : R → ℕ → R} (L : Laws X lb) (hS : Shifts X)
    (hβ : ∀ b : Fin 64, β b = X.wd (2 ^ (b : ℕ))) (p : Point R) (here ps pj : List (Lc R))
    (hj : pj.length = 9) : Spec X σ (Link.linkEval X.O p here ps pj) fun c =>
    ∀ n u (Z : InnerStmt), PointAt φ σ n u p →
      Walk.val φ σ c = extension 9 (linkAt pinned β 6 Z u).wt (Link.at' φ σ ps) (Link.at' φ σ pj) := by
  have := V.charP φ X
  rw [Link.linkEval, if_neg (by omega)]
  refine (spec_need _).bind fun _ => (V.eqFirst φ (pj.drop 4) 25).bind fun w =>
    (V.eqEval φ (p.cw.take 4) (pj.take 4)).bind fun a => (V.dot φ (Link.pick p.blk) (Link.pick w)).bind fun b =>
    (V.prodList φ _).mono fun c h1 hc hb ha hw _ n u Z hp => ?_
  obtain ⟨-, hcw, -, hblk⟩ := hp
  have e := FrontA.link_weight K E β (X.wd 2) pinned 6 Z u (Link.at' φ σ ps) (Link.at' φ σ pj) fun b => by
    rw [hβ, wd_pow hS b b.2]
  have hcw2 : ∀ k < 9, u ^ 2 ^ k = Fidelity.vals φ σ p.cw k := hcw.2
  have h5 : (pj.drop 4).length = 5 := by simp [hj]
  have h4 : (p.cw.take 4).length = 4 := by simp [hcw.1]
  rw [extension, show (2 : ℕ) ^ 9 = 512 from rfl, e, hc, List.map_append, List.prod_append,
    List.map_map, prod_range_list, mul_assoc]
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have hlt : 2 ^ k < 64 := by interval_cases k <;> norm_num
    rw [Function.comp, V.val_add, V.val_one φ h1, V.val_scale_ck,
      L.wdXor 1 (by norm_num) _ (Nat.pow_lt_pow_right (by norm_num) hlt), X.one, wd_pow hS _ hlt,
      map_add, map_one, map_pow]
    rfl
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  · rw [ha.2, h4, eqPt]
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [V.vals_take, V.vals_take, if_pos this, if_pos this, hcw2 k (by omega)]; rfl
  · have hb2 : Walk.val φ σ b = dotV φ σ (Link.pick p.blk) (Link.pick w) := hb.2
    have hW : ∀ x < 25, Fidelity.vals φ σ w x = eqv 5 (fun k => Link.at' φ σ pj (4 + k)) x := fun x hx => by
      rw [hw.2.2 x hx, h5]
      exact Link.eqv_congr (fun b _ => by rw [V.vals_drop]; rfl) x
    rw [hb2, sum_clear, Link.pick, Link.pick, dotV_append (by
      rw [length_cut _ _ _ (by rw [hblk.1]; omega), length_cut _ _ _ (by rw [hw.2.1]; omega)]),
      dotV_cut (by rw [hblk.1]; omega), dotV_cut (by rw [hblk.1])]
    have hB : ∀ b < 25, Fidelity.vals φ σ p.blk b = eqv 5 (fun k => u ^ 2 ^ (4 + k)) b := fun b hb =>
      (hblk.2 b hb).symm
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_) <;>
      have := mem_range.1 hj <;> rw [hW _ (by omega), hB _ (by omega)]

omit [Algebra (ZMod 2) K] in
include φ in
theorem adds (p : Point R) (here ps pj : List (Lc R)) :
    Spec X σ (Link.linkEval X.O p here ps pj) fun _ => True := by
  unfold Link.linkEval
  split_ifs
  · exact (V.eqEval φ _ _).mono fun _ _ _ => trivial
  · exact (spec_need _).bind fun _ => (V.eqFirst φ (pj.drop 4) 25).bind fun w =>
      (V.eqEval φ (p.cw.take 4) (pj.take 4)).bind fun a =>
      (V.dot φ (Link.pick p.blk) (Link.pick w)).bind fun b =>
      (V.prodList φ _).mono fun _ _ _ _ _ _ _ => trivial

theorem follows [Fintype K] [Nonempty K] [Fintype E]
    (h : Function.Bijective fun v : Fin 4 → K => φ (Transcript.elem X (List.ofFn v))) (Z : InnerStmt) :
    Follows (link1 (E := E) pinned β 6 Z) [drawE X φ 1 first] :=
  .draw _ _ _ ((((LawU.of_bijective (dec := fun ws => φ (Transcript.elem X ws)) h).pi 1).map
    (Equiv.funUnique (Fin 1) E)).law rfl) fun _ => .ret _

end Aggregate.Iop.Mod.Fidelity.DigestLink

namespace Aggregate.Iop.Mod.Fidelity.Joint

open Aggregate.Iop.Mod.Fidelity.DigestLink
open Aggregate.Iop.Fields (K E4)

theorem links_all : LinksStmt := by
  intro R _ _ X φ lb Z T
  refine ⟨follows T.named.four Z.l, fun σ G Y hn hp he => ⟨fun l cw => ?_, fun q a ps pj => ?_⟩⟩
  · rw [hp, he]
    refine monoT (pushed (φ := φ) (β := Fields.β) Z.pins.n l cw hn) fun _ m r m' h l₀ h0 hs => ?_
    obtain ⟨w, hw, hs⟩ := hs
    obtain ⟨u, v, hr, hu, hv, e⟩ := h Z.l fun y hy => by
      rw [wordOf_tower, hs y hy]
      change _ = φ (ev σ (cw.getD y []))
      rw [hw.2 y hy, φ.commutes]
    obtain ⟨hrow, hval, b, w', hb, hw', hwt⟩ := h0
    refine ⟨_, _, _, hr, e, ⟨hrow, rfl, rfl, hval, fun ps pj hj => ?_⟩,
      ⟨hu.1, rfl, rfl, hv, fun ps pj hj => ?_⟩⟩
    · refine (DigestLink.evalZero (φ := φ) r.1 l.bit l.word ps pj hj).mono fun c _ hc s j hs hj' => ?_
      rw [hc hb.1 hs.1, extension]
      exact sum_congr rfl fun i hi => sum_congr rfl fun x hx => by
        rw [eqv_vals hs, eqv_vals hj', eqv_vals hb, eqv_vals hw',
          hwt i (mem_range.1 hi) x (mem_range.1 hx)]
    · refine (DigestLink.evalOne (φ := φ) T.laws (tied_shifts T) (tied_basis T) r.1 _ ps pj hj).mono
        fun c _ hc s j hs hj' => ?_
      rw [hc _ u Z.l hu, extension]
      exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by rw [eqv_vals hs, eqv_vals hj']
  · rw [he]
    exact adds (φ := φ) q a ps pj

end Aggregate.Iop.Mod.Fidelity.Joint
