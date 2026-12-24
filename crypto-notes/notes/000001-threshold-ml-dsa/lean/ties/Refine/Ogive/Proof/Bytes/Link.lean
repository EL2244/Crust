import Refine.Ogive.Proof.Bytes.Frame
import Refine.Ogive.Proof.Sets.Signer
/-! # Places, partners and the groups of a pool -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Gives read)
variable [X : ogive.Ext] {φ : Fns}

@[step] theorem partners_spec (fm : params.Form) (p : Usize) (h : p.val < 2 ^ 30) :
    link.partners fm p ⦃ r => nats r.val = partners (form fm) p.val ⦄ := by
  unfold link.partners partners
  have := usize_big
  simp only [form_ne, form_three, bind_tc_ok, lift]
  by_cases c : form fm = .three
  · simp only [c, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨j, hj⟩
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    simp [alloc.slice.Slice.into_vec, nats, ha, hb, hx, hy, hi, hj]
  · simp [c, alloc.slice.Slice.into_vec, nats]
theorem places_spec {x : describe.Terms} {τ : Terms} (h : IsTerms x τ) (s : U16) : link.places x s ⦃ r => nats r.val = τ.places s.val ⦄ := by
  unfold link.places Terms.places
  simp only [form_eq, form_three, bind_tc_ok, lift, h.form]
  by_cases c : τ.form = .three
  · simp only [c, decide_true, if_true]
    exact members_spec s
  · simp only [c, decide_false, Bool.false_eq_true, if_false]
    refine spec_bind (members_spec _) fun u hu => spec_bind (members_spec _) fun v hv => ?_
    have lu : u.val.length ≤ 16 := by rw [← nats_length, hu]; exact size_le _
    have lv : v.val.length ≤ 16 := by rw [← nats_length, hv]; exact size_le _
    have := usize_big
    refine spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; omega)) fun r hr => ?_
    rw [hr, deref_val, nats_append, hu, hv, ← h.team, members_and, members_and_not]
theorem place_of_spec (l : Slice U16) (i : U16) (h : i.val ∈ nats l.val) :
    link.place_of l i ⦃ r => r.val = (nats l.val).idxOf i.val ∧ (nats l.val)[r.val]? = some i.val ⦄ := by
  unfold link.place_of link.place_of_loop
  have lt : (nats l.val).idxOf i.val < l.val.length := by rw [← nats_length]; exact List.idxOf_lt_length_of_mem h
  have get (k : ℕ) (hk : k < l.val.length) : (nats l.val)[k]? = some (l.val[k]!).val := by
    rw [nats, List.getElem?_map, List.getElem?_eq_getElem hk, getElem!_pos l.val k hk]; rfl
  have top : (nats l.val)[(nats l.val).idxOf i.val]? = some i.val := List.getElem?_idxOf h
  refine loop.spec_decr_nat (fun x => l.val.length - x.val) (fun x => x.val ≤ (nats l.val).idxOf i.val) _ _ _ ?_ (by simp)
  intro a ha
  unfold link.place_of_loop.body
  refine spec_bind (Rime.Tie.slice_index l a (by omega)) fun y hy => ?_
  have g := get a.val (by omega)
  rw [← hy] at g
  split
  · rename_i c
    have c : y.val ≠ i.val := by scalar_tac
    have : a.val ≠ (nats l.val).idxOf i.val := fun e => c (by rw [← e, g] at top; exact Option.some.inj top)
    step as ⟨b, hb⟩
    exact ⟨by omega, by omega⟩
  · rename_i c
    have c : y.val = i.val := by scalar_tac
    rw [c] at g
    refine (spec_ok _).2 ⟨le_antisymm ha ?_, g⟩
    by_contra k
    obtain ⟨k1, k2⟩ := List.getElem?_eq_some_iff.1 g
    exact List.not_of_lt_findIdx (p := (· == i.val)) (xs := nats l.val) (i := a.val) (not_le.1 k) |> fun q => by simp [k2] at q
theorem link_new_spec (hX : Computes φ) {x : signer.Signer} {s : Signer} (h : IsSigner x s) (l : U16) (hl : l.val ∈ s.g.τ.parties)
    (pid : Array U8 64#usize) : link.Link.new x l pid ⦃ r => IsLink r (s.link φ l.val (bytes pid.val)) ⦄ := by
  unfold link.Link.new
  have hN := h.group.terms.fit.N
  have p1 := Terms.mem_parties.1 hl
  have p2 := Terms.mem_parties.1 h.party.2
  have e := h.party.1
  refine spec_bind (signer_key_spec h l hl) fun k hk => spec_bind (f_spec hX _ (by decide) _ _ _ _) fun key hkey => ?_
  refine spec_bind (only_spec _ (by omega)) fun a ha => spec_bind (only_spec _ (by omega)) fun b hb => ?_
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 ⟨h.group.terms.form, ?_, rfl, ?_⟩
  · rw [hk, purposes.2.2.2.1] at hkey; exact hkey
  · show (a ||| b).val = _
    rw [UScalar.val_or, ha, hb, e]; rfl
end Refine.Ogive
