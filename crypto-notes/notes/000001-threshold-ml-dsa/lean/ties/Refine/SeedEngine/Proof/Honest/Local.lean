import Refine.SeedEngine.Proof.Honest.Fills
import Refine.SeedEngine.Proof.Honest.Draw
/-! # Local operations keep sharing -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.HonestLocal
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof HonestDraw
open seed_engine.program hiding Ring Unit

variable {P : Plan} {ring : Ring} {c s S d : ℕ} {Y Y' : ℕ → Vec} {v v' : Vec}
theorem congr (h : Shares P ring c s S d Y v) (e : ∀ j ∈ members S, Y j = Y' j) : Shares P ring c s S d Y' v :=
  ⟨h.1, fun j hj => e j hj ▸ h.2.1 j hj, fun i => ⟨(h.2.2 i).1.congr (fun j hj => by rw [e j hj]) rfl,
    (h.2.2 i).2.1.congr (fun j hj => by rw [e j hj]) rfl, (h.2.2 i).2.2.congr (fun j hj => by rw [e j hj]) rfl⟩⟩
theorem const (hm : Degree (deg P)) (h : v.Fills (deg P) 1 ring c) : Shares P ring c s S d (fun _ => v) v :=
  ⟨h, fun _ _ => h.up hm, fun _ => ⟨.const .., .const .., .const ..⟩⟩
theorem add (hm : Degree (deg P)) (h : Shares P ring c s S d Y v) (h' : Shares P ring c s S d Y' v') :
    Shares P ring c s S d (fun j => (Y j).add (Y' j)) (v.add v') :=
  ⟨h.1.add hm (.inl rfl) h'.1, fun j hj => (h.2.1 j hj).add hm (.inr rfl) (h'.2.1 j hj), fun i =>
    ⟨((h.2.2 i).1.add (h'.2.2 i).1).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).1.symm) (h.1.add_at h'.1 i).1.symm,
      ((h.2.2 i).2.1.add (h'.2.2 i).2.1).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).2.1.symm) (h.1.add_at h'.1 i).2.1.symm,
      ((h.2.2 i).2.2.add (h'.2.2 i).2.2).congr (fun j hj => ((h.2.1 j hj).add_at (h'.2.1 j hj) i).2.2.symm) (h.1.add_at h'.1 i).2.2.symm⟩⟩
theorem times (hm : Degree (deg P)) (h : Shares P ring c s S d Y v) (h' : v'.Fills (deg P) 1 ring c) :
    Shares P ring c s S d (fun j => (Y j).mul v') (v.mul v') :=
  ⟨h.1.mul hm (.inl rfl) h', fun j hj => (h.2.1 j hj).mul hm (.inr rfl) (h'.up hm), fun i =>
    ⟨((h.2.2 i).1.mul_right _).congr (fun j hj => ((h.2.1 j hj).mul_at h' i).1.symm) (h.1.mul_at h' i).1.symm,
      ((h.2.2 i).2.1.mul_right _).congr (fun j hj => ((h.2.1 j hj).mul_at h' i).2.1.symm) (h.1.mul_at h' i).2.1.symm,
      ((h.2.2 i).2.2.mul_right _).congr (fun j hj => ((h.2.1 j hj).mul_at h' i).2.2.symm) (h.1.mul_at h' i).2.2.symm⟩⟩
theorem fills_replicate (m c : ℕ) (b : Bool) : (Vec.k (List.replicate c (bitK b))).Fills m 1 .Bit c :=
  ⟨by simp, .inr ⟨rfl, fun y hy => ⟨b.toNat, by cases b <;> simp, by rw [(List.mem_replicate.1 hy).2]; cases b <;> simp [inE]⟩⟩⟩
theorem fold (hm : Degree (deg P)) {x : ℕ → ℕ → Vec} {u : ℕ → Vec} (l : List Wire)
    (h : ∀ a ∈ l, Shares P ring c s S d (fun j => x j a.val) (u a.val)) : ∀ {Y v}, Shares P ring c s S d Y v →
      Shares P ring c s S d (fun j => l.foldl (fun sum a => sum.add (x j a.val)) (Y j)) (l.foldl (fun sum a => sum.add (u a.val)) v) := by
  induction l with
  | nil => exact id
  | cons a l ih => exact fun h0 => ih (fun b hb => h b (by simp [hb])) (add hm h0 (h a (by simp)))

/-! ## Runs of lanes -/
/-- A sharing of bits, on lists. -/
def Lanes (P : Plan) (c s S d : ℕ) (y : ℕ → List K) (v : List K) : Prop := Shares P .Bit c s S d (fun j => .k (y j)) (.k v)
theorem eq_k {m planes : ℕ} (h : v.Fills m planes .Bit c) : v = .k v.ks := by
  cases v <;> first | rfl | exact h.elim | cases h.2
theorem Lanes.of (h : Shares P .Bit c s S d Y v) : Lanes P c s S d (fun j => (Y j).ks) v.ks := by
  unfold Lanes
  rw [← eq_k h.1]
  exact congr h fun j hj => eq_k (h.2.1 j hj)
theorem bits {m planes : ℕ} {l : List K} (h : (Vec.k l).Fills m planes .Bit c) : l.length = c ∧ ∀ y ∈ l, ∃ a < 2 ^ planes, inE m a = y :=
  ⟨h.1, (h.2.resolve_left nofun).2⟩
theorem Lanes.make {y : ℕ → List K} {v : List K} (h1 : v.length = c ∧ ∀ z ∈ v, ∃ a < 2 ^ 1, inE (deg P) a = z)
    (h2 : ∀ j ∈ members S, (y j).length = c ∧ ∀ z ∈ y j, ∃ a < 2 ^ deg P, inE (deg P) a = z)
    (h3 : ∀ i, OnCurve (pointE (deg P)) (slotE P.terms s) S d (fun j => (y j).getD i 0) (v.getD i 0)) : Lanes P c s S d y v :=
  ⟨⟨h1.1, .inr ⟨rfl, h1.2⟩⟩, fun j hj => ⟨(h2 j hj).1, .inr ⟨rfl, (h2 j hj).2⟩⟩, fun i => ⟨h3 i, .zero .., .zero ..⟩⟩
theorem getD_run (l : List K) (a b i : ℕ) : ((l.drop a).take b).getD i 0 = if i < b then l.getD (a + i) 0 else 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, *]
theorem getD_append (a b : List K) (i : ℕ) : (a ++ b).getD i 0 = if i < a.length then a.getD i 0 else b.getD (i - a.length) 0 := by
  split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_append, *]
theorem Lanes.run {y : ℕ → List K} {v : List K} (h : Lanes P c s S d y v) {a b : ℕ} (hc : a + b ≤ c) :
    Lanes P b s S d (fun j => ((y j).drop a).take b) ((v.drop a).take b) := by
  refine .make ⟨?_, fun z hz => (bits h.1).2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩
    (fun j hj => ⟨?_, fun z hz => (bits (h.2.1 j hj)).2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩) fun i => ?_
  · simp [(bits h.1).1]; omega
  · simp [(bits (h.2.1 j hj)).1]; omega
  · simp only [getD_run]
    split
    exacts [(h.2.2 _).1, .zero ..]
theorem Lanes.append {c' : ℕ} {y y' : ℕ → List K} {v v' : List K} (h : Lanes P c s S d y v) (h' : Lanes P c' s S d y' v') :
    Lanes P (c + c') s S d (fun j => y j ++ y' j) (v ++ v') := by
  refine .make ⟨by simp [(bits h.1).1, (bits h'.1).1], fun z hz => (List.mem_append.1 hz).elim ((bits h.1).2 z) ((bits h'.1).2 z)⟩
    (fun j hj => ⟨by simp [(bits (h.2.1 j hj)).1, (bits (h'.2.1 j hj)).1],
      fun z hz => (List.mem_append.1 hz).elim ((bits (h.2.1 j hj)).2 z) ((bits (h'.2.1 j hj)).2 z)⟩) fun i => ?_
  by_cases e : i < c
  · exact (h.2.2 i).1.congr (fun j hj => by rw [getD_append, (bits (h.2.1 j hj)).1, if_pos e]; rfl)
      (by rw [getD_append, (bits h.1).1, if_pos e]; rfl)
  · exact (h'.2.2 (i - c)).1.congr (fun j hj => by rw [getD_append, (bits (h.2.1 j hj)).1, if_neg e]; rfl)
      (by rw [getD_append, (bits h.1).1, if_neg e]; rfl)
theorem Lanes.flat {α : Type} (l : List α) {n : α → ℕ} {y : α → ℕ → List K} {v : α → List K} (h : ∀ a ∈ l, Lanes P (n a) s S d (y a) (v a)) :
    Lanes P (l.map n).sum s S d (fun j => l.flatMap (y · j)) (l.flatMap v) := by
  induction l with
  | nil => exact .make (by simp) (by simp) fun _ => .zero ..
  | cons a l ih => exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))

theorem _root_.Refine.SeedEngine.Batch.Proof.localShares_holds : LocalShares := by
  intro P x v u hP S hS w hw
  obtain ⟨-, -, -, hs, hn⟩ := hP.nodesF w hw
  have hm := hP.degree
  refine ⟨fun U ho hU hv hx => ?_, fun hl hU ha hp => ?_⟩
  · simp only [ho] at hn
    obtain ⟨-, lt, kn⟩ := hn
    have e : v w = .k ((List.range (node P w).count.val).map fun i => (v w).ks.getD i 0) := by
      refine (eq_k hv).trans (congrArg _ (List.ext_getElem (by simpa using (bits (eq_k hv ▸ hv)).1) fun i h1 h2 => ?_))
      simp [List.getD_eq_getElem?_getD, h1]
    have bit : ∀ i, ∃ a < 2 ^ 1, inE (deg P) a = (v w).ks.getD i 0 := fun i => by
      by_cases c : i < (v w).ks.length
      · exact (bits (eq_k hv ▸ hv)).2 _ (by simp [List.getD_eq_getElem?_getD, c])
      · exact ⟨0, by simp, by simp [List.getD_eq_getElem?_getD, not_lt.1 c, inE]⟩
    have same : ∀ j ∈ members S, ∀ i, ((x j).values w).ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U.val j =
        (v w).ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U.val j := fun j hj i => by
      by_cases c : U.val.testBit j
      · rw [phi_mem _ _ (mem_members.2 ⟨(mem_members.1 hj).1, c⟩), mul_zero, mul_zero]
      · rw [hx j hj]
        rw [Knows, kn, Nat.sub_sub, Nat.add_comm, Nat.testBit_two_pow_sub_succ lt]
        simp [c, lt_of_member hS hj]
    rw [e]
    refine shares_k (y := fun j i => (v w).ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w).slot.val) U.val j) (fun j hj => ?_)
      (.inr ⟨rfl, bit, fun j _ i => .mul hm ?_ (lies_phi hm (lies_slot hm _) _ _)⟩) fun i => ?_
    · simp only [formed, ho, Function.update_self, same j hj]
    · obtain ⟨a, -, e⟩ := bit i
      exact e ▸ lies_inE hm a
    · exact ((phi_curve _ _ S U.val _ hU fun b hb => slotE_apart hP.terms hs (lt_of_member lt hb)).mul_left _).congr (fun _ _ => rfl) (mul_one _)
  · refine congr (Y := fun j => linear (node P w) (x j).points (x j).publics) ?_ fun j _ => ?_
    swap
    · unfold formed
      dsimp only
      split
      · exact absurd ‹_› (hU _)
      · simp only [Function.update_self]
    generalize ho : (node P w).op = op at hn hl hU ha hp
    cases op <;> simp only [linear, ho, operands, coefficients, Local, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, or_false, forall_eq,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hn hl ha hp ⊢
    case OfSet U => exact absurd rfl (hU U)
    case Xor a b => exact add hm (hn.2.1.2 ▸ ha.1) (hn.2.2.2 ▸ ha.2)
    case Not a => exact add hm (hn.2.2 ▸ ha) (const hm (by simpa using fills_replicate _ _ true))
    case And a p => exact congr (times hm (hn.2.1.2 ▸ ha) hp.1) fun j hj => by rw [hp.2 j hj]
    case Flip a p => exact congr (add hm (hn.2.1.2 ▸ ha) (const hm hp.1)) fun j hj => by rw [hp.2 j hj]
    case Sum l one => exact fold hm l.val (fun a m => (hn.2.2 a m).2 ▸ ha a m) (const hm (fills_replicate ..))
    case Concat l => exact hn.2.1 ▸ Lanes.flat l.val fun a m => (Lanes.of (ha a m)).run (hn.2.2 a m).2
    case Zero => exact const hm (.zero _ _ (.inl rfl) _)

end Refine.SeedEngine.Batch.Proof.HonestLocal
