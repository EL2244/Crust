import Faest.Proof.IdealBase
import Faest.Proof.TreeOpen
import Faest.Proof.TreeMuReal
import Faest.Proof.TreeMuIdeal
import Faest.Proof.MuPrpIdeal
/-! A node below a revealed node, as a function of the cipher, and its second preimages. -/
namespace Faest.Ideal.Spr
open Prog hiding pure bind
open Ctx
variable {C : Ctx}

abbrev nb (C : Ctx) : Nat := nblk (2 * C.P.lam)

def pts (C : Ctx) (iv : Block) (tw : Nat) : List Block := (List.range (nb C)).map (ivAdd iv tw)

def child (C : Ctx) (β : Nat) (ys : List Block) : C.Key :=
  (join (2 * C.P.lam) 0 ys).extractLsb' (if β % 2 = 1 then 0 else C.P.lam) C.P.lam

theorem prg_eq (E : C.Ciph) (k : C.Key) (iv tw) :
    (C.withE E).prg k iv tw (2 * C.P.lam) = join (2 * C.P.lam) 0 ((pts C iv tw).map (E.enc k)) := by
  have := sr_join00 (C := C.withE E) iv k tw (2 * C.P.lam)
  rw [← this]; simp [realBlocks, prgSet, pts, Function.comp_def]

theorem join_inj' {b : Nat} {l l' : List Block} (h : l.length = b) (h' : l'.length = b)
    (e : join (128 * b) 0 l = join (128 * b) 0 l') : l = l' := by
  refine List.ext_getElem (by omega) fun j hj hj' => BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have a := si_join_bit (128 * b) 0 l (128 * j + i) (by omega)
  have a' := si_join_bit (128 * b) 0 l' (128 * j + i) (by omega)
  rw [e, a'] at a
  have h1 : 0 + (128 * j + i) / 128 = j := by omega
  have h2 : (128 * j + i) % 128 = i := by omega
  rw [h1, h2] at a
  simpa [hj, hj'] using a.symm

theorem pts_length (iv tw) : (pts C iv tw).length = nb C := by simp [pts]

theorem nb_le (hP : ParamsOK C.P) : nb C ≤ 4 := by have := hP.lam_le; unfold nb nblk; omega

theorem pts_nodup (hP : ParamsOK C.P) (iv) {tw} (h : tw < 2 ^ 32) : (pts C iv tw).Nodup := by
  have := nb_le hP
  unfold pts
  rw [List.Nodup, List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun ha hb hne e => hne ?_
  rw [List.mem_range] at ha hb
  exact (pi_ivAdd_inj iv h (by omega) h (by omega) e).2

/-- Key of node `β` when node `α` has key `k`, and the keys above it. -/
def desc (E : C.Ciph) (iv : Block) (α : Nat) (k : C.Key) (β : Nat) : C.Key × List C.Key :=
  if β ≤ α then (k, []) else
    let r := desc E iv α k ((β - 1) / 2)
    (child C β ((pts C iv ((β - 1) / 2)).map (E.enc r.1)), r.1 :: r.2)
termination_by β
decreasing_by omega

def Inv (C : Ctx) (iv : Block) (β : Nat) (t t' : Tab C.P.lam 128) (ps : List C.Key) : Prop :=
  WF t' ∧ ps.length ≤ depth β ∧ ∃ u, t' = u ++ t ∧ u.length ≤ ps.length * nb C ∧
    ∀ e ∈ u, e.k ∈ ps ∧ ∃ a, 2 * a + 1 ≤ β ∧ e.x ∈ pts C iv a

theorem cexp_desc {t : Tab C.P.lam 128} (ht : WF t) (iv α k) {c : Rat} (β : Nat) :
    ∀ (f : C.Key → List C.Key → C.Ciph → Rat), (∀ t' kb ps, Inv C iv β t t' ps → cexp t' (f kb ps) ≤ c) →
    cexp t (fun E => f (desc E iv α k β).1 (desc E iv α k β).2 E) ≤ c := by
  induction β using Nat.strongRecOn with
  | _ β ih =>
    intro f hf
    by_cases h : β ≤ α
    · have e (E : C.Ciph) : desc E iv α k β = (k, []) := by rw [desc, ite_eq_left h]
      simp only [e]
      exact hf t k [] ⟨ht, Nat.zero_le _, [], rfl, by simp, by simp⟩
    · have e (E : C.Ciph) : desc E iv α k β = (child C β ((pts C iv ((β - 1) / 2)).map
          (E.enc (desc E iv α k ((β - 1) / 2)).1)), (desc E iv α k ((β - 1) / 2)).1 :: (desc E iv α k ((β - 1) / 2)).2) := by
        rw [desc, ite_eq_right h]
      simp only [e]
      refine ih ((β - 1) / 2) (by omega)
        (fun kp ps E => f (child C β ((pts C iv ((β - 1) / 2)).map (E.enc kp))) (kp :: ps) E) ?_
      rintro t' kp ps ⟨w, hl, u, rfl, hu, he⟩
      rw [cexp_reveal w kp _ fun ys E => f (child C β ys) (kp :: ps) E]
      refine expect_le_on (all_reveal w kp _) ?_
      rintro r ⟨w', -, u', e', hu', he'⟩
      refine hf _ _ _ ⟨w', ?_, u' ++ u, by rw [e', List.append_assoc], ?_, ?_⟩
      · rw [sr_depth_parent (by omega : 0 < β)]; simpa using hl
      · rw [pts_length] at hu'; simp only [List.length_append, List.length_cons, Nat.add_mul]; omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨by simp [(he' x hx).1], _, by omega, (he' x hx).2⟩
        · obtain ⟨h1, a, h2, h3⟩ := he x hx
          exact ⟨by simp [h1], a, by omega, h3⟩

/-- A revealed node with its IV and key, and a node below it with its tweak. -/
structure Tgt (C : Ctx) where
  iv : Block
  k : C.Key
  α : Nat
  n : Nat × Nat

def Same (x : Tgt C) (E : C.Ciph) (k' : C.Key) : Prop :=
  k' ≠ (desc E x.iv x.α x.k x.n.1).1 ∧
    (pts C x.iv x.n.2).map (E.enc k') = (pts C x.iv x.n.2).map (E.enc (desc E x.iv x.α x.k x.n.1).1)

def Off (x : Tgt C) (E : C.Ciph) (k' : C.Key) : Prop := k' ∉ (desc E x.iv x.α x.k x.n.1).2 ∧ Same x E k'
def On (x : Tgt C) (E : C.Ciph) : Prop := ∃ k' ∈ (desc E x.iv x.α x.k x.n.1).2, Same x E k'

def Good (C : Ctx) (n : Nat × Nat) : Prop := n.2 < 2 ^ 32 ∧ n.1 < 2 * C.P.L - 1 ∧ ∀ a, 2 * a + 1 ≤ n.1 → a < n.2

def mm (C : Ctx) : Nat := (C.D + 1) * nb C
def cc (C : Ctx) : Rat := 1 / (2 ^ 128 - (mm C : Nat)) ^ nb C

theorem cc_nonneg (hm : mm C < 2 ^ 128) : 0 ≤ cc C := by
  have : ((mm C : Nat) : Rat) < (2 ^ 128 : Nat) := Rat.natCast_lt_natCast.2 hm
  have h : (0 : Rat) < (2 ^ 128 - (mm C : Nat)) ^ nb C := Rat.pow_pos (by push_cast at this; grind)
  have := Rat.le_of_lt (Rat.inv_pos.2 h)
  simpa [cc, Rat.div_def] using this

theorem cnt_le_of {κ n} {k : BitVec κ} {u v : Tab κ n} (h : ∀ e ∈ u, e.k ≠ k) : cnt k (u ++ v) ≤ v.length := by
  have : cnt k u = 0 := List.countP_eq_zero.2 fun e he => by simpa using h e he
  have h2 : cnt k v ≤ v.length := List.countP_le_length
  unfold cnt at *; rw [List.countP_append]; omega

theorem off_le (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) {t : Tab C.P.lam 128} (ht : WF t) {x : Tgt C} (hx : Good C x.n)
    {k'} (hk : ∀ e ∈ t, e.k ≠ k') : cexp t (fun E => ind (Off x E k')) ≤ cc C := by
  refine cexp_desc ht x.iv x.α x.k x.n.1 (fun kb ps E => ind (k' ∉ ps ∧ k' ≠ kb ∧
    (pts C x.iv x.n.2).map (E.enc k') = (pts C x.iv x.n.2).map (E.enc kb))) ?_
  rintro t' kb ps ⟨w, -, u, rfl, -, he⟩
  by_cases h : k' ∉ ps ∧ k' ≠ kb
  · refine Rat.le_trans (cexp_mono (g := fun E => ind ((pts C x.iv x.n.2).map (E.enc k') =
      (pts C x.iv x.n.2).map (E.enc kb))) fun E _ _ => ind_mono fun h => h.2.2) ?_
    rw [cexp_reveal w kb _ fun ys E => ind ((pts C x.iv x.n.2).map (E.enc k') = ys)]
    refine expect_le_on (all_reveal w kb _) ?_
    rintro r ⟨w', -, u', e', -, he'⟩
    have hn : ∀ e ∈ r.2, e.k ≠ k' := by
      intro e hm; rw [e'] at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm | hm
      · rw [(he' e hm).1]; exact fun e => h.2 e.symm
      · exact fun q => h.1 (q ▸ (he e hm).1)
      · exact hk e hm
    have := cexp_window w' (pts_nodup hP x.iv hx.1) (fun e hm q => absurd q (hn e hm)) (m := mm C) (by
      have := cnt_le_of (v := []) hn
      rw [List.append_nil] at this
      simp only [pts_length, mm, Nat.add_mul, List.length_nil] at *; omega) hm r.1
    rwa [pts_length] at this
  · exact cexp_le w fun E _ _ => by
      rw [ind_false fun q => h ⟨q.1, q.2.1⟩]; exact cc_nonneg hm

theorem on_le (hP : ParamsOK C.P) (hm : mm C < 2 ^ 128) {x : Tgt C} (hx : Good C x.n) :
    cexp [] (fun E => ind (On x E)) ≤ C.D * cc C := by
  refine cexp_desc WF.nil x.iv x.α x.k x.n.1 (fun kb ps E => ind (∃ k' ∈ ps, k' ≠ kb ∧
    (pts C x.iv x.n.2).map (E.enc k') = (pts C x.iv x.n.2).map (E.enc kb))) ?_
  rintro t' kb ps ⟨w, hl, u, rfl, hu, he⟩
  have hD : ps.length ≤ C.D := Nat.le_trans hl (sr_depth_mono (by have := hx.2.1; omega))
  refine Rat.le_trans (cexp_mono fun E _ _ => ind_exists_le ps _) ?_
  rw [cexp_lsum]
  refine Rat.le_trans (lsum_le_length_mul fun k' _ => ?_)
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hD) (cc_nonneg hm))
  by_cases h : k' = kb
  · exact cexp_le w fun E _ _ => by
      rw [ind_false fun q => q.1 h]; exact cc_nonneg hm
  refine Rat.le_trans (cexp_mono (g := fun E => ind ((pts C x.iv x.n.2).map (E.enc kb) =
      (pts C x.iv x.n.2).map (E.enc k'))) fun E _ _ => ind_mono fun h => h.2.symm) ?_
  rw [cexp_reveal w k' _ fun ys E => ind ((pts C x.iv x.n.2).map (E.enc kb) = ys)]
  refine expect_le_on (all_reveal w k' _) ?_
  rintro r ⟨w', -, u', e', -, he'⟩
  have hn : ∀ e ∈ u', e.k ≠ kb := fun e hm => by rw [(he' e hm).1]; exact h
  have := cexp_window w' (k := kb) (pts_nodup hP x.iv hx.1) (fun e hm q hp => by
      rw [e'] at hm
      simp only [List.append_nil, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hn e hm q
      · obtain ⟨-, a, h2, h3⟩ := he e hm
        have h4 := hx.2.2 a h2
        have := hx.1
        have := nb_le hP
        simp only [pts, List.mem_map, List.mem_range] at hp h3
        obtain ⟨i, hi, hp⟩ := hp
        obtain ⟨j, hj, h3⟩ := h3
        have := (pi_ivAdd_inj x.iv hx.1 (by omega) (by omega) (by omega) (hp.trans h3.symm)).1
        omega) (m := mm C) (by
      have := cnt_le_of (v := u ++ []) hn
      rw [← e'] at this
      have h5 := Nat.mul_le_mul_right (nb C) hD
      simp only [pts_length, mm, Nat.add_mul, List.append_nil] at *; omega) hm r.1
  rwa [pts_length] at this

end Faest.Ideal.Spr
