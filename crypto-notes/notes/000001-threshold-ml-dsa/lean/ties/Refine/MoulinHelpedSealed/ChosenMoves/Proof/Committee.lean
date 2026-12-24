import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Wishes
import Refine.MoulinHelpedSealed.Keys.Proof.MakingBase
import Refine.MoulinHelpedSealed.Keys.Proof.Committee
/-! # The bytes of a committee, and its hash -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Refine.MoulinHelpedSealed.Keys (pointsOf)
open Moulin.Proof.Box (Ora)
open Aeneas.Std.WP
open Refine.Helped (keyIn CommitteeIs)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {ρ : ℕ} {y : Bytes}
theorem at_home (M : Machine G) : M.i ∈ G.members M.home := mem_filter.2 ⟨mem_univ _, rfl⟩
theorem point_in (hS : Laid G) {j} (hj : j ∈ G.members ρ) : 1 ≤ G.point j ∧ G.point j ≤ #(G.members ρ) := mem_Icc.1 (hS.dense ρ ▸ mem_image_of_mem G.point hj)
theorem key_length (hS : Laid G) (l : y.length = 4 + 1568 * #(G.members ρ) + 96) {j} (hj : j ∈ G.members ρ) : (Making.keyAt y j).length = 1568 := by
  have := point_in hS hj
  rw [Making.keyAt, List.length_take, List.length_drop, l]; omega
theorem formed_iff (hS : Laid G) : Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y ↔
    y.take 4 = [G.threshold ρ, #(G.members ρ), 72, G.f ρ].map (.ofNat 256) ∧ y.length = 4 + 1568 * #(G.members ρ) + 96 ∧ Set.InjOn (Making.keyAt (G := G) y) (G.members ρ) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i hi j hj e => ?_, fun h => List.Nodup.map_on (fun p hp q hq e => ?_) List.nodup_range⟩
  · have a := point_in hS hi; have c := point_in hS hj
    have := List.inj_on_of_nodup_map h (List.mem_range.2 (show G.point i - 1 < _ by omega)) (List.mem_range.2 (show G.point j - 1 < _ by omega)) e
    exact (hS.ok.2 ρ).1.injOn hi hj (by omega)
  · have at' {p} (hp : p ∈ List.range #(G.members ρ)) : ∃ j ∈ G.members ρ, G.point j = p + 1 := mem_image.1 (hS.dense ρ ▸ mem_Icc.2 ⟨by omega, List.mem_range.1 hp⟩)
    obtain ⟨a, ha, ea⟩ := at' hp; obtain ⟨c, hc, ec⟩ := at' hq
    have := h ha hc (by simp only [Making.keyAt, ea, ec, Nat.add_sub_cancel]; exact e)
    rw [this] at ea; omega
theorem listed_iff (hS : Laid G) : M.Listed y ρ ↔ Making.Lists M.pk y ρ ∧ Set.InjOn (Making.keyAt (G := G) y) (G.members ρ) :=
  ⟨fun h => let f := (formed_iff hS).1 h.formed; ⟨⟨h.manned, by have := f.2.1; omega, f.1, fun _ => key_length hS f.2.1, h.keys⟩, f.2.2⟩,
    fun ⟨⟨a, b, c, _, d⟩, e⟩ => ⟨(formed_iff hS).2 ⟨c, by omega, e⟩, a, d⟩⟩
theorem Listed.lists (hS : Laid G) (h : M.Listed y ρ) : Making.Lists M.pk y ρ := ((listed_iff hS).1 h).1
theorem Listed.brief (hS : Laid G) (h : M.Listed y ρ) : y.length < 2 ^ 60 := by have := hS.card_le ρ; rw [show y.length = _ from h.formed.2.1]; omega
theorem approved_of (h : Making.Lists M.pk y ρ) : Approved M.pk y ρ := ⟨h.1, by rw [show y.take 2 = (y.take 4).take 2 by rw [List.take_take]; rfl, h.2.2.1]; rfl,
  by rw [show y.getD 3 0 = (y.take 4).getD 3 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_take], h.2.2.1]; rfl, h.2.2.2.2⟩
theorem sizes (h : Laid G) {i} (hi : i ∈ G.members ρ) : (1 ≤ G.f ρ ∧ G.f ρ < G.threshold ρ) ∧ (G.threshold ρ ≤ #(G.members ρ) ∧ 2 * G.f ρ + 1 ≤ #(G.members ρ)) ∧ #(G.members ρ) ≤ 128 ∧ G.params ρ = .c32 := by
  obtain ⟨a, b, c⟩ := (h.ok.2 ρ).2.2.resolve_left (ne_empty_of_mem hi)
  exact ⟨a, max_le_iff.1 b, h.card_le _, c⟩
/-- The code reads bytes that list the committee with different keys, and the caller or the code refuses all others. -/
theorem reading_cases {β : Type} (h : M.Ok) (hy : y.length < 2 ^ 60) (ρ) (refused : Option β) (f : committee.Committee → Option β) :
    (∃ c, CommitteeIs (G := G) c ρ y ∧ M.Listed y ρ ∧ reading M.pk y ρ refused f = f c) ∨ ¬ M.Listed y ρ ∧ reading M.pk y ρ refused f = refused := by
  by_cases ap : Approved M.pk y ρ
  swap; · exact .inr ⟨fun u => ap (approved_of (u.lists h.laid)), if_pos ap⟩
  obtain ⟨i, hi⟩ := ap.1
  obtain ⟨s1, s2, s3, s4⟩ := sizes h.laid hi
  have hb : bytes (slice y).val = y := slice_bytes hy h.wide
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Refine.Helped.committee_read (slice y))
  have t (n) (hn : n < 2) : y.getD n 0 = ([G.threshold ρ, #(G.members ρ)].map (Fin.ofNat 256)).getD n 0 := by
    have := congrArg (·[n]?) ap.2.1
    simp only [List.getElem?_take, if_pos hn] at this
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
  have a : (y.getD 0 0).val = G.threshold ρ := by rw [t 0 (by decide)]; exact Nat.mod_eq_of_lt (by omega)
  have c : (y.getD 1 0).val = #(G.members ρ) := by rw [t 1 (by decide)]; exact Nat.mod_eq_of_lt (by omega)
  have f' : (y.getD 3 0).val = G.f ρ := by rw [ap.2.2.1]; exact Nat.mod_eq_of_lt (by omega)
  simp only [hb, a, c, f'] at hr
  rw [reading, if_neg (not_not.2 ap)]
  split at hr
  · next u => obtain ⟨c, rfl, h1, h2⟩ := hr; exact .inl ⟨c, ⟨h1, u.2.2.2.2.2, ⟨_, hi⟩, h2, s4⟩, ⟨u.2.2.2.2.2, ap.1, ap.2.2.2⟩, after_ok er _⟩
  · next u =>
    subst hr
    have n : ¬ M.Listed y ρ := fun v => u ⟨s1.1, s1.2, s2.1, s2.2, s3, v.formed⟩
    exact .inr ⟨n, (after_ok er _).trans (if_neg fun v => n ((listed_iff h.laid).2 v))⟩
theorem cx_length (M : Machine G) (y) : (M.cx y).length = 64 := List.length_ofFn
theorem rear_eq (v : Dig) : List.ofFn (fun k : Fin 62 => Moulin.Engine.nth v (k + 2)) = (List.ofFn v).drop 2 := by
  refine List.ext_getElem (by simp) fun n a c => ?_
  have : n < 62 := by simpa using a
  simp only [List.getElem_ofFn, List.getElem_drop, Moulin.Engine.nth]
  rw [dif_pos (by omega)]; congr 1; ext; simp [Nat.add_comm]
/-- The wallet after the hashes of two committees. -/
def learnt (M : Machine G) (b : Wallet G) (y y' : Bytes) (ρ ρ' : ℕ) : Wallet G :=
  { b with tops := b.tops ++ [(⟨(M.cx y).drop 2, 0, ρ, ρ⟩, (M.cx y).take 2)] ++ [(⟨(M.cx y').drop 2, 0, ρ', ρ'⟩, (M.cx y').take 2)] }
/-- The test of a start on the hashes of its committees. -/
theorem runs_admits (b : Wallet G) (t : MoulinHelped.Task G) (y y' parts) (h : Making.Lists M.pk y t.committee) (h' : Making.Lists M.pk y' (target t)) :
    M.runs b (admits t (y, y') parts) = (decide ((parts.getD 3 []).drop 2 = (M.cx y).drop 2 ∧
      if t matches .reshare .. then parts.getD 1 [] = [3] ∧ (parts.getD 6 []).drop 2 = (M.cx y').drop 2 else parts.getD 1 [] ≠ [3]), M.learnt b y y' t.committee (target t)) := by
  rw [admits, runs_bind, runs_wish, low_cohort, if_pos h, runs_bind, runs_wish, low_cohort, if_pos h']
  refine Prod.ext ?_ rfl
  show decide (_ = List.ofFn (fun k : Fin 62 => Moulin.Engine.nth _ (k + 2)) ∧ _) = _
  simp only [rear_eq]
  exact decide_eq_decide.2 (by cases t <;> exact Iff.rfl)
theorem grows_learnt (b : Wallet G) (y y' ρ ρ') : Grows b (M.learnt b y y' ρ ρ') := ⟨rfl, List.prefix_rfl, by simp [learnt]⟩
theorem knows_of {b : Wallet G} (o : Once b) (m : (⟨(M.cx y).drop 2, 0, ρ, ρ⟩, (M.cx y).take 2) ∈ b.tops) : M.Knows b y ρ := by
  unfold Knows
  cases e : b.tops.lookup ⟨(M.cx y).drop 2, 0, ρ, ρ⟩ with
  | none => simpa using List.lookup_eq_none_iff.1 e _ m
  | some v =>
    obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 e
    exact congrArg some (o.2 (_, v) (by rw [u]; simp) _ m rfl)
/-- While no name has two values, a later wallet knows both committees. -/
theorem knows_learnt {b b' : Wallet G} {y' ρ'} (g : Grows (M.learnt b y y' ρ ρ') b') (o : Once b') : M.Knows b' y ρ ∧ M.Knows b' y' ρ' :=
  ⟨knows_of o (g.2.2.subset (by simp [learnt])), knows_of o (g.2.2.subset (by simp [learnt]))⟩
theorem Knows.tells {b : Wallet G} (k : M.Knows b y ρ) (n : (G.members ρ).Nonempty) : Tells (G := G) b.tops.read (M.cx y) ρ :=
  ⟨M.cx_length y, n, by rw [Tops.read, show b.tops.lookup _ = _ from k]; rfl⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
