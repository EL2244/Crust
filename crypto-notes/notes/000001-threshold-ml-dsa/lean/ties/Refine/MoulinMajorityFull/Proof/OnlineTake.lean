import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.FipsKey
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.OnlineIs
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.Signing
open Common MoulinMajority
open _root_.Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof Finset
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)

theorem holds_spec (ts : Attempts) (i : U8) :
    ts.holds i ⦃ b => b = true ↔ ∃ tr, ts.attempts.val[i.val]? = some (some tr) ⦄ := by
  unfold Attempts.holds
  simp only [Std.lift, bind_tc_ok]
  have hc : (UScalar.cast UScalarTy.Usize i).val = i.val := by
    scalar_tac
  split
  · rename_i h
    have hl : i.val < ts.attempts.val.length := by simp [alloc.vec.Vec.len] at h; omega
    step as ⟨o1, eo⟩
    rw [List.getElem?_eq_getElem hl]
    simp only [hc] at eo
    rw [eo]; cases ts.attempts.val[i.val] <;> simp
  · rename_i h
    have hl : ¬ i.val < ts.attempts.val.length := by simp [alloc.vec.Vec.len] at h; omega
    refine (spec_ok _).2 ?_
    rw [List.getElem?_eq_none (by omega)]; simp

theorem take_loop0_spec (ts : Attempts) (numbers : alloc.vec.Vec U8) :
    Attempts.take_loop0 ⟨0#usize, numbers.len⟩ ts numbers true ⦃ r =>
      r = true ↔ ∀ n ∈ nats numbers.val, ∃ tr, ts.attempts.val[n]? = some (some tr) ⦄ := by
  unfold Attempts.take_loop0
  refine Fips.range_loop _ numbers.val.length (fun i (left : Bool) => left = true ↔
    ∀ j (hj : j < i) (hj' : j < numbers.val.length), ∃ tr, ts.attempts.val[numbers.val[j].val]? = some (some tr))
    _ _ _ (by simp [alloc.vec.Vec.len]) (by simp) (by simp) ?_ ?_
  · intro i it it' left hi e hl
    simp only [Attempts.take_loop0.body, e, bind_tc_ok]
    split
    · rename_i hleft
      step as ⟨x, ex⟩
      refine spec_bind (holds_spec ts x) fun b hb => (spec_ok _).2 ⟨b, rfl, ?_⟩
      rw [hb, ex]
      constructor
      · intro h j hj hj'
        by_cases c : j < i.val
        · exact (hl.1 hleft) j c hj'
        · obtain rfl : j = i.val := by omega
          simpa using h
      · intro h; simpa using h i.val (by omega) hi
    · rename_i hleft
      refine (spec_ok _).2 ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro h
      exact hleft (hl.2 fun j hj hj' => h j (by omega) hj')
  · intro it left e hl
    simp only [Attempts.take_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨left, rfl, ?_⟩
    rw [hl]
    constructor
    · intro h n hn
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      simp only [nats, List.getElem_map] at hj ⊢
      simp only [List.length_map] at hj
      exact h j hj hj
    · intro h j _ hj'
      exact h _ (List.mem_map.2 ⟨_, List.getElem_mem hj', rfl⟩)

theorem not_mem_take_of_nodup {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) : l[i] ∉ l.take i := by
  intro hm
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at hjv
  have hj' : j < i := by simp at hj; omega
  have := (hnd.getElem_inj_iff (hi := by omega) (hj := hi)).1 hjv
  omega

def Moved (L : List (Option Attempt)) (ns : List ℕ) (s : Attempts × alloc.vec.Vec (Option Attempt))
    (e : alloc.sync.Arc Entered) : Prop :=
  s.1.entered = e ∧ s.1.attempts.val.length = L.length ∧
  (∀ j, s.1.attempts.val[j]? = if j ∈ ns then some none else L[j]?) ∧ s.2.val = ns.map fun n => (L[n]?).getD none

theorem take_loop1_spec (ts : Attempts) (numbers : alloc.vec.Vec U8) (hnd : (nats numbers.val).Nodup)
    (hh : ∀ n ∈ nats numbers.val, ∃ tr, ts.attempts.val[n]? = some (some tr)) (acc : alloc.vec.Vec (Option Attempt))
    (hacc : acc.val = []) :
    Attempts.take_loop1 ⟨0#usize, numbers.len⟩ ts numbers acc ⦃ r =>
      Moved ts.attempts.val (nats numbers.val) r ts.entered ⦄ := by
  unfold Attempts.take_loop1
  have hlen : ∀ j (hj : j < numbers.val.length), (nats numbers.val)[j]'(by simpa [nats] using hj) = numbers.val[j].val :=
    fun j hj => by simp [nats]
  refine Fips.range_loop _ numbers.val.length (fun i s => Moved ts.attempts.val ((nats numbers.val).take i) s ts.entered)
    _ _ _ (by simp [alloc.vec.Vec.len]) (by simp) ⟨rfl, rfl, fun j => by simp, by simp [hacc]⟩ ?_ ?_
  · rintro i it it' ⟨self, tr⟩ hi e ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    simp only [Attempts.take_loop1.body, e, bind_tc_ok, Std.lift]
    step as ⟨x, ex⟩
    have hn : x.val ∈ nats numbers.val := by rw [ex]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
    obtain ⟨t0, ht0⟩ := hh _ hn
    have hxl : x.val < ts.attempts.val.length := by
      by_contra c; rw [List.getElem?_eq_none (by omega)] at ht0; cases ht0
    have hnot : x.val ∉ (nats numbers.val).take i.val := by
      have hx : (nats numbers.val)[i.val]'(by simpa [nats] using hi) = x.val := by rw [hlen _ hi, ex]
      rw [← hx]; exact not_mem_take_of_nodup hnd _
    have hcur : self.attempts.val[x.val]? = some (some t0) := by rw [h3, if_neg hnot, ht0]
    have hc : (UScalar.cast UScalarTy.Usize x).val = x.val := by scalar_tac
    have hti : (nats numbers.val).take (i.val + 1) = (nats numbers.val).take i.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [nats] using hi)]
      simp [hlen _ hi, ex]
    split
    · rename_i hlt
      step as ⟨o1, back, e1, e2⟩
      have ho1 : o1 = some t0 := by
        rw [e1]; simp only [hc]
        have := hcur; rw [List.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
      subst ho1
      simp only
      have hb : tr.val.length + 1 ≤ Usize.max := by
        have := congrArg List.length h4; simp at this; scalar_tac
      refine spec_bind (alloc.vec.Vec.push_spec tr _ hb) fun tr' etr => ?_
      refine (spec_ok _).2 ?_
      refine ⟨_, rfl, h1, ?_, ?_, ?_⟩
      · simp [e2, alloc.vec.Vec.set, h2]
      · intro j
        simp only [e2, alloc.vec.Vec.set, hc]
        simp only [hti, List.mem_append, List.mem_singleton]
        by_cases hj : j = x.val
        · subst hj; rw [if_pos (.inr rfl)]; simp [show x.val < self.attempts.val.length by omega]
        · simp [Ne.symm hj, h3 j, hj]
      · rw [etr, h4, hti, List.map_append]; simp [ht0]
    · rename_i hge
      exfalso; apply hge
      simp only [alloc.vec.Vec.len]; scalar_tac
  · rintro it s e hs
    simp only [Attempts.take_loop1.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at hs
    exact (spec_ok _).2 ⟨s, rfl, hs⟩

theorem take_loop2_spec (numbers : alloc.vec.Vec U8) (marks : alloc.vec.Vec (Option Attempt))
    (hm : ∀ n ∈ nats numbers.val, marks.val[n]? = none ∨ marks.val[n]? = some none) :
    Attempts.take_loop2 ⟨0#usize, numbers.len⟩ numbers marks true ⦃ r => r = true ⦄ := by
  unfold Attempts.take_loop2
  refine Fips.range_loop _ numbers.val.length (fun _ (c : Bool) => c = true) _ _ _ (by simp [alloc.vec.Vec.len])
    (by simp) rfl ?_ ?_
  · rintro i it it' c hi e rfl
    simp only [Attempts.take_loop2.body, e, bind_tc_ok, Std.lift, if_true]
    step as ⟨x, ex⟩
    have hc : (UScalar.cast UScalarTy.Usize x).val = x.val := by scalar_tac
    have hn : x.val ∈ nats numbers.val := by rw [ex]; exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
    split
    · exact (spec_ok _).2 rfl
    · rename_i hlt
      have hl : x.val < marks.val.length := by simp [alloc.vec.Vec.len] at hlt; omega
      step as ⟨o1, eo⟩
      simp only [hc] at eo
      rcases hm _ hn with h | h
      · rw [List.getElem?_eq_getElem hl] at h; cases h
      · rw [List.getElem?_eq_getElem hl, Option.some.injEq] at h
        rw [eo, h]; rfl
  · intro it c e hc
    simp only [Attempts.take_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, hc⟩

theorem take_spec' [X : MoulinMajority.Rust.Ext] {ts : Attempts} {p : ReadyBatch} {k : Moulin.Proof.Class} {o : Option OutputShares}
    {z : ℕ → ℕ → Fq} (h : AttemptsIs ts p k o z) (approved : Bool) (b m : Slice U8) :
    let ns := ((risingIn (bytes b.val)).getD []);
    ts.take approved b m ⦃ r => if approved ∧ ns ≠ [] ∧ ∀ n ∈ ns, (p.image n).isSome then
        ∃ w, r.1 = .Ok w ∧ OnlineIs w p k o z ns (Fips.muOf X.H ⟨p.key.rho, p.A, high p.key.t⟩ (bytes m.val)) ∧
          AttemptsIs r.2 (Pool.less p ns) k o z ∧ r.2.attempts.val.length = ts.attempts.val.length
      else r.1 = .Err (End.Failed Test.FreshAttempts) ∧ r.2 = ts ⦄ := by
  intro ns
  unfold Attempts.take
  refine spec_bind (rising_spec b) fun on hon => ?_
  rcases on with _ | numbers
  ·
    have hns : ns = [] := by simp [ns, ← hon]
    simp only [bind_tc_ok]
    refine spec_bind (take_loop0_spec ts _) fun left _ => ?_
    have hl1 : (if approved = true then (do
        let b ← alloc.vec.Vec.is_empty Global (alloc.vec.Vec.new U8)
        if b = true then ok false else ok left) else ok false) = ok false := by
      split <;> simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.new]
    rw [hl1]
    simp only [bind_tc_ok]
    rw [Check.check_eq_ite Test.FreshAttempts (b := false) (p := False) (by simp)]
    simp only [bind_tc_ok, if_false, Check.branch_err, Check.residual_err]
    refine (spec_ok _).2 ?_
    rw [if_neg (by simp [hns])]
    exact ⟨rfl, rfl⟩
  · have hnum : nats numbers.val = ns := by simp [ns, ← hon]
    have hris : Rising ns := by
      have := (risingIn_eq_some (l := nats numbers.val)).1 (by simpa using hon.symm)
      rw [← hnum]; exact this.1
    have hheld := h.held
    simp only [bind_tc_ok]
    refine spec_bind (take_loop0_spec ts numbers) fun left hleft => ?_
    have hlen : numbers.val.length = ns.length := by rw [← hnum]; simp [nats]
    have hleft' : left = true ↔ ∀ n ∈ ns, (p.image n).isSome = true := by
      rw [hleft, hnum]; exact forall₂_congr fun n _ => hheld n
    have key : (if approved = true then (do
        let b ← alloc.vec.Vec.is_empty Global numbers
        if b = true then ok false else ok left) else ok false) =
        ok (decide (approved = true ∧ ns ≠ [] ∧ ∀ n ∈ ns, (p.image n).isSome = true)) := by
      by_cases ha : approved = true
      · by_cases hz : numbers.val = []
        · have hn0 : ns = [] := by rw [← hnum, hz]; rfl
          simp [ha, alloc.vec.Vec.is_empty, hz, hn0]
        · have hn0 : ns ≠ [] := fun e => hz (List.eq_nil_of_length_eq_zero (by rw [hlen, e]; rfl))
          simp [ha, alloc.vec.Vec.is_empty, hz, hn0]
          cases left <;> simp_all
      · simp [ha]
    rw [key]
    simp only [bind_tc_ok]
    rw [Check.check_eq_ite Test.FreshAttempts (b := decide _) (p := approved = true ∧ ns ≠ [] ∧ ∀ n ∈ ns, (p.image n).isSome = true)
      (by simp)]
    split_ifs with hc
    · obtain ⟨ha, hne, hall⟩ := hc
      simp only [bind_tc_ok, Check.branch_ok]
      have hnd : (nats numbers.val).Nodup := by rw [hnum]; exact hris.2.1.imp Nat.ne_of_lt
      have hh : ∀ n ∈ nats numbers.val, ∃ tr, ts.attempts.val[n]? = some (some tr) :=
        fun n hn => (hheld n).2 (hall n (hnum ▸ hn))
      refine spec_bind (take_loop1_spec ts numbers hnd hh _ (by simp [alloc.vec.Vec.with_capacity])) ?_
      rintro ⟨self1, tries2⟩ ⟨m1, m2, m3, m4⟩
      simp only at m1 m2 m3 m4
      rw [hnum] at m3 m4
      simp only [core.hint.black_box, bind_tc_ok]
      refine spec_bind (take_loop2_spec numbers self1.attempts fun n hn => .inr (by rw [m3, if_pos (hnum ▸ hn)])) ?_
      rintro cleared rfl
      simp only [guard.hold, if_true, bind_tc_ok, alloc.sync.Arc.Insts.CoreCloneClone.clone,
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      have he := h.entered
      rw [← m1] at he
      refine spec_bind (Fips.mu_spec he.key m) fun mu hmu => ?_
      refine (spec_ok _).2 ⟨_, rfl, ⟨he, hmu, ?_, ?_⟩, ⟨⟨he.key, he.table, he.class_, he.slots, he.gm, he.sq⟩, ?_, ?_⟩, m2⟩
      · rw [m4]; simp
      · intro i hi
        obtain ⟨tr, htr⟩ := (hheld ns[i]).2 (hall _ (List.getElem_mem hi))
        obtain ⟨img, himg⟩ := Option.isSome_iff_exists.1 (hall _ (List.getElem_mem hi))
        refine ⟨tr, img, ?_, himg, h.attempts _ _ _ htr himg⟩
        rw [m4]; simp [hi, htr]
      · intro τ
        rw [m3, Pool.less]
        by_cases hτ : τ ∈ ns
        · simp [hτ]
        · simp only [hτ, if_false]; exact hheld τ
      · intro τ tr img htr himg
        rw [m3] at htr
        simp only [Pool.less] at himg
        by_cases hτ : τ ∈ ns
        · simp [hτ] at htr
        · simp only [hτ, if_false] at htr himg
          exact h.attempts τ tr img htr himg
    · simp only [bind_tc_ok, Check.branch_err, Check.residual_err]
      exact (spec_ok _).2 ⟨rfl, rfl⟩

end Refine.MoulinMajorityFull.Online
