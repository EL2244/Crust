import Refine.FrazilLarge.Proof.Party.Start
import Refine.Mldsa.Proof.Hash
/-! # Approvals, new parties and counts -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

def sums (l : List Held) (i : ℕ) : ℕ := (l.map fun h => (counts h)[i]!).sum
theorem count_le {p : Profile} {h : Held} (f : FitHeld p h) (i : ℕ) : (counts h)[i]! ≤ 576 := by
  have a := (List.countP_le_length (p := (·.isSome)) (l := h.attempts.val)).trans f.sizes.1
  have b := (List.countP_le_length (p := (·.isSome)) (l := h.kits.val)).trans f.sizes.2.2.1
  match i with
  | 0 => simp [counts]; omega
  | 1 => simp [counts]; omega
  | n + 2 => simp [counts]
theorem sums_le {p : Profile} {l : List Held} (f : ∀ h ∈ l, FitHeld p h) (i : ℕ) : sums l i ≤ 576 * l.length := by
  induction l with
  | nil => simp [sums]
  | cons a l ih =>
    have := ih fun h hh => f h (List.mem_cons_of_mem _ hh)
    have := count_le (f a List.mem_cons_self) i
    simp only [sums, List.map_cons, List.sum_cons, List.length_cons] at *; omega
theorem held_spec {P : Party} (h : FitParty P) : Party.held P ⦃ r =>
    nats r.val = (List.range 2).map (fun i => (P.stock.val.map fun h => (counts h)[i]!).sum) ++ [P.lists.val.length] ⦄ := by
  obtain ⟨hl, hf⟩ : P.stock.val.length ≤ 64 ∧ ∀ x ∈ P.stock.val, FitHeld _ x := h.memory.store
  unfold Party.held Party.held_loop
  refine index_loop _ (fun k (a : Array Usize 3#usize) => nats a.val =
    [sums (P.stock.val.take k) 0, sums (P.stock.val.take k) 1, P.lists.val.length]) _ _ _ _ (by simp) (by simp [nats, sums]) ?_ ?_
  · intro i it it' a hi e ha
    have hi : i.val < P.stock.val.length := by simpa using hi
    have big := usize_big
    obtain ⟨c, ec, hc⟩ := spec_imp_exists ((stocks_holds.2.2 P.stock).2.1 i _ (List.getElem?_eq_getElem hi))
    obtain ⟨x, y, z, ea⟩ := List.length_eq_three.1 (show a.val.length = 3 by simp)
    obtain ⟨u, v, ev⟩ := List.length_eq_two.1 (show c.val.length = 2 by simp)
    have s (k) := sums_le (l := P.stock.val.take i.val) (fun h hh => hf h (List.mem_of_mem_take hh)) k
    have t (k) := count_le (hf _ (List.getElem_mem hi)) k
    have s0 := s 0; have s1 := s 1; have t0 := t 0; have t1 := t 1
    rw [← hc, ev] at t0 t1
    simp only [ea, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true, List.length_take] at ha s0 s1
    simp only [nats, List.map_cons, List.getElem!_cons_zero, List.getElem!_cons_succ] at t0 t1
    obtain ⟨m, em, hm⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := u) (by omega))
    obtain ⟨n, en, hn⟩ := spec_imp_exists (Usize.add_spec (x := y) (y := v) (by omega))
    simp only [Party.held_loop.body, e, bind_tc_ok, uncurry_apply_pair, ec, show Array.index_usize a 0#usize = ok x by simp [Array.index_usize, ea],
      show Array.index_usize a 1#usize = ok y by simp [Array.index_usize, ea], show Array.index_usize c 0#usize = ok u by simp [Array.index_usize, ev],
      show Array.index_usize c 1#usize = ok v by simp [Array.index_usize, ev], em, en]
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi]
    simp only [sums, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← hc, ev] at ha ⊢
    simp [h2, h1, ea, nats, hm, hn, ha]
  · intro it it' a e ha
    simpa [Party.held_loop.body, e, List.range_succ, sums] using ha

variable [X : frazil.Ext]
theorem starts_of : Starts := by
  refine fun hX => ⟨fun g S ctx M hg => ?_, fun sh k hs hk => ?_, fun P h => ⟨rfl, rfl, held_spec h⟩⟩ <;> have W : Fact Words64 := ⟨hX.words⟩
  · have back (c : Rising g.profile.terms.n.val (nats S.val) ∧ S.val.length = g.profile.t.val) :
        signersOf g.profile (setBytes g.profile (nats S.val)) = some (nats S.val) := by
      rw [signersOf, Calls.setOf_setBytes _ hg.seated c.1, if_pos ⟨by simp, by simpa using c.2, c.1.2⟩]
    have := hg.seated.setLength_le
    unfold Approval.new
    refine spec_bind (Mldsa.mu_spec g.tr ctx M) ?_
    rintro (_ | mu) ⟨h1, h2⟩
    · simpa using .inl (by simpa using h1)
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (Calls.Profile.put_set_spec _ S hg.seated) fun v hv => ?_
    have lv : v.val.length = setLength g.profile := by simpa using congrArg List.length hv
    refine spec_bind (Calls.Profile.signers_spec _ v.deref hg.seated (by simp; omega)) fun o ho => ?_
    rw [deref_val, hv] at ho
    cases o with
    | none => simpa using .inr fun a b => by simp [back ⟨a, b⟩] at ho
    | some T =>
      simp only [branch_some, bind_tc_ok, vec_slice_eq core.cmp.PartialEqUsize (by simp)]
      obtain ⟨-, -, l, r⟩ := signersOf_some ho.symm
      split
      · have e : T.val = S.val := by simpa using ‹decide _ = true›
        exact (spec_ok _).2 ⟨rfl, hv, by rw [muOf, bytes_length, if_pos (h1.1 rfl), h2 mu rfl]; rfl, e ▸ r, by simpa [e] using l⟩
      · refine (spec_ok _).2 (.inr fun c => ‹¬ _› (decide_eq_true ?_))
        rw [back c] at ho
        exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (Option.some.inj ho)
  · unfold Party.new
    refine spec_bind (Calls.Profile.valid_spec _ (by have := hs.group.row.sizes; omega)) fun b hb => ?_
    rw [if_pos (hb.2 hs.group.row)]
    split
    · exact (spec_ok _).2 ⟨rfl, fun c => by simp_all⟩
    refine spec_bind (Calls.Share.fits_spec sh k hs hk) fun b1 hb1 => ?_
    split
    swap; · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ b1 = true› (hb1.2 c.2)⟩
    obtain ⟨s, es, f, -⟩ := spec_imp_exists ((signers_holds.2.2 hX).1 sh k hs (Bool.eq_false_iff.2 ‹_›) hk (hb1.1 ‹_›))
    obtain ⟨t, et, ht⟩ := spec_imp_exists stocks_holds.1
    simp only [Party.of, es, et, bind_tc_ok, zeroize.Zeroizing.new]
    exact (spec_ok _).2 ⟨⟨f, by constructor <;> simp [memory, ht], nofun⟩, rfl, rfl, ⟨LargeEngine.Proof.Pairs.zero_bytes _, LargeEngine.Proof.Pairs.zero_bytes _⟩, rfl, ht, rfl, rfl⟩

end Refine.FrazilLarge.Holder
