import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.GateBase
import Refine.MoulinMajorityFull.Proof.SteerBase
import Rust.MoulinMajorityFull.Funs.Signing
open Common Moulin
open Rust moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Online
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)

theorem tab_below {l : List field.Fq} {n : ℕ} {f : ℕ → Fq} :
    Audit.Tab IsQ l n f ↔ Rust.Below q l (fun i : Fin n => f i) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (by simp [nats, h1]) fun i a b => ?_
    have := h2 i (by simpa [nats] using a)
    obtain ⟨hg, hv⟩ := this
    change FqOk _ at hg; change fqOf _ = _ at hv
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [← hv, fqOf, ZMod.val_cast_of_lt hg]
  · intro h
    have hl : l.length = n := by simpa [nats] using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have e := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn, hl ▸ hi] at e
    rw [dif_pos trivial, Option.map_some, Option.some.injEq] at e
    refine ⟨?_, ?_⟩
    · change l[i].val < q; rw [e]; exact ZMod.val_lt _
    · change ((l[i].val : ℕ) : Fq) = _; rw [e]; exact ZMod.natCast_zmod_val _

theorem tab_of_below {l : List field.Fq} {n : ℕ} {v : Fin n → Fq} (h : Rust.Below q l v) : Audit.Tab IsQ l n (nth v) :=
  tab_below.2 (by
    have e : (fun i : Fin n => nth v i) = v := funext fun i => dif_pos i.2
    rw [e]; exact h)

theorem add_into_loop_spec {w x : Slice field.Fq} {wv xv : ℕ → Fq} (hw : Audit.Tab IsQ w.val w.val.length wv)
    (hx : Audit.Tab IsQ x.val x.val.length xv) (c : Usize) (hc : c.val = min w.val.length x.val.length) :
    add_into_loop ⟨0#usize, c⟩ w x ⦃ r => Audit.Tab IsQ r.val w.val.length
      fun k => if k < c.val then wv k + xv k else wv k ⦄ := by
  unfold add_into_loop
  refine Fips.range_loop _ c.val (fun k (v : Slice field.Fq) => Audit.Tab IsQ v.val w.val.length
    fun j => if j < k then wv j + xv j else wv j) _ _ _ rfl (by simp) (hw.congr fun j _ => by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hiw : i.val < w.val.length := by omega
    have hix : i.val < x.val.length := by omega
    simp only [add_into_loop.body, e, bind_tc_ok]
    refine spec_bind (Audit.tab_slice v i hv hiw) fun a ha => ?_
    refine spec_bind (Audit.tab_slice x i hx hix) fun b hb => ?_
    rw [if_neg (lt_irrefl _)] at ha
    refine spec_bind (fq_add_spec a b ha.1 hb.1) fun s hs => ?_
    refine spec_bind (Slice.update_spec v i s (by have := hv.1; scalar_tac)) fun v' hv' => ?_
    refine (spec_ok _).2 ⟨v', rfl, ?_⟩
    rw [hv', show (v.set i s).val = v.val.set i.val s by simp [Slice.set, Slice.setAtNat]]
    refine hv.set (i := i.val) (g := fun j => if j < i.val + 1 then wv j + xv j else wv j) ⟨hs.1, ?_⟩ fun j _ hj => ?_
    · rw [if_pos (Nat.lt_succ_self _)]; change fqOf s = _; rw [hs.2]; exact congrArg₂ _ ha.2 hb.2
    · by_cases h : j < i.val
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
  · intro it v e hv
    simp only [add_into_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩

theorem tab_below_p {l : List field.Fp} {n : ℕ} {f : ℕ → Fp} :
    Audit.Tab IsP l n f ↔ Rust.Below Moulin.P l (fun i : Fin n => f i) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine List.ext_getElem (by simp [nats, h1]) fun i a b => ?_
    have := h2 i (by simpa [nats] using a)
    obtain ⟨hg, hv⟩ := this
    change FpOk _ at hg; change fpOf _ = _ at hv
    simp only [nats, List.getElem_map, List.getElem_ofFn]
    rw [← hv, fpOf, ZMod.val_cast_of_lt hg]
  · intro h
    have hl : l.length = n := by simpa [nats] using congrArg List.length h
    refine ⟨hl, fun i hi => ?_⟩
    have e := congrArg (·[i]?) h
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn, hl ▸ hi] at e
    rw [dif_pos trivial, Option.map_some, Option.some.injEq] at e
    refine ⟨?_, ?_⟩
    · change l[i].val < Moulin.P; rw [e]; exact ZMod.val_lt _
    · change ((l[i].val : ℕ) : Fp) = _; rw [e]; exact ZMod.natCast_zmod_val _

theorem tab_of_below_p {l : List field.Fp} {n : ℕ} {v : Fin n → Fp} (h : Rust.Below Moulin.P l v) : Audit.Tab IsP l n (nth v) :=
  tab_below_p.2 (by
    have e : (fun i : Fin n => nth v i) = v := funext fun i => dif_pos i.2
    rw [e]; exact h)

theorem dot_tab {a b : Slice field.Fp} {n : ℕ} {f g : ℕ → Fp} (ha : Audit.Tab IsP a.val n f) (hb : Audit.Tab IsP b.val n g)
    (hn : n < 2 ^ 32) : field.Fp.dot a b ⦃ r => IsP r (∑ i ∈ range n, f i * g i) ⦄ := by
  have oka : ∀ x ∈ a.val, FpOk x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (ha.2 i hi).1
  have okb : ∀ x ∈ b.val, FpOk x := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (hb.2 i hi).1
  refine spec_mono (fp_dot_spec a b oka okb (by rw [ha.1, hb.1, min_self]; exact hn)) fun r hr => ⟨hr.1, ?_⟩
  change fpOf r = _
  rw [hr.2, dotOf, ha.1, hb.1, min_self]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have hia : i < a.val.length := ha.1 ▸ hi
  have hib : i < b.val.length := hb.1 ▸ hi
  rw [List.getD_eq_getElem _ _ (by simpa using hia), List.getD_eq_getElem _ _ (by simpa using hib)]
  simp only [List.getElem_map]
  exact congrArg₂ _ (ha.2 i hia).2 (hb.2 i hib).2

end Refine.MoulinMajorityFull.Online
