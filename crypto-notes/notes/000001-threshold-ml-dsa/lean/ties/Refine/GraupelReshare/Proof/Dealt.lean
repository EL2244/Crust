import Refine.GraupelReshare.Proof.LeadTags
import Refine.GraupelReshare.Proof.Run
/-! # The tags on a dealing -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Coord Relay
namespace Dealt
variable (C : Setting) (c : Core C.E C.L) (g : Reshare.Ring C.M.kem) (r : ℕ) (x : graupel_reshare.Run) (o : Role C.L)
/-- The tags that the old signers owe a new party. -/
def due (rid : Digest) (k : Number) : Option Key := if o.q.Old k then some (C.tagOf g r o rid .dealt rid k k) else none
theorem on_due (rid : Digest) : On (· ∈ olds o.q) (due C g r o rid) := fun k => by
  simp only [due, Lead.mem_olds]; split <;> simp_all
theorem old_place {q : Request C.L} {k : Number} (hk : k ∈ olds q) :
    k ∈ members q ∧ place (members q) k = place (olds q) k := by
  rw [Lead.olds_eq] at hk; obtain ⟨j, hj, rfl⟩ := mem_map.1 hk
  exact ⟨old_mem.2 hj, (place_old hj).trans (Lead.place_olds j).symm⟩
theorem inner_eq (it : core.ops.range.Range Usize) (reply : Slice U8) (w : U8) (j : Usize) (d : Str 32#usize) :
    graupel_reshare.dealt_hold_loop0_loop0 it reply w j d = graupel_reshare.tags_hold_loop0_loop0 it reply w j d := by
  unfold graupel_reshare.dealt_hold_loop0_loop0 graupel_reshare.tags_hold_loop0_loop0
  rfl
theorem dealt_hold_spec (reply : Slice U8) (rid : Digest) (hx : C.Joined c g r x o rid) (hme : 128 ≤ o.me.val)
    (hl : 32 * #o.q.signers ≤ reply.val.length) : @graupel_reshare.dealt_hold C.X x reply ⦃ out =>
      out = if (bytes reply.val).take (32 * #o.q.signers) = row (entries (due C g r o rid)) then .Ok () else .Err .BadTag ⦄ := by
  have := usize_big
  have ho := Lead.card_olds (q := o.q)
  have hs : x.task.signers.val.length = #(olds o.q) := by rw [← bytes_length, hx.1.2.2.1, numbers_length, ho]
  let G (n : ℕ) : Bytes := ((olds o.q).sort[n]?).elim [] fun k => List.ofFn (C.tagOf g r o rid .dealt rid k k)
  have whole : (List.range #(olds o.q)).flatMap G = row (entries (due C g r o rid)) := by
    rw [row_by_place (olds o.q) (due C g r o rid) G fun j hj => by
      simp only [G, sort_place hj, Option.elim_some, due, if_pos (Lead.mem_olds.1 hj)]]
    refine congrArg (fun l => row (entries l)) (funext fun k => ?_)
    simp only [due, Lead.mem_olds]; split <;> rfl
  have main : @graupel_reshare.dealt_hold_loop0 C.X ⟨0#usize, x.task.signers.len⟩ x.task.id x.task.old x.task.new x.task.signers
      x.place x.numbers x.lasting x.fresh x.keys x.id reply 0#u8 ⦃ w =>
      (w = 0#u8 ↔ (bytes reply.val).take (32 * #o.q.signers) = row (entries (due C g r o rid))) ⦄ := by
    unfold graupel_reshare.dealt_hold_loop0
    refine index_loop _ (fun m (w : U8) => w = 0#u8 ↔ (bytes reply.val).take (32 * m) = (List.range m).flatMap G) _ _ _ _
      (Nat.zero_le _) (by simp) ?_ ?_
    · intro i it it' w hi hn hw
      obtain ⟨k, hk, e⟩ := exists_place (S := olds o.q) (k := i.val) (by scalar_tac)
      obtain ⟨hm, hp⟩ := old_place C hk
      have hne : k ≠ o.me := fun c' => by have := (Lead.mem_olds.1 hk).1; rw [c'] at this; omega
      have hi' : i.val < #o.q.signers := by scalar_tac
      simp only [graupel_reshare.dealt_hold_loop0.body, hn, bind_tc_ok]
      step as ⟨s, hs'⟩
      refine spec_bind (tag_from_spec C c g r x o i s x.id k rid .dealt hx hm hne (by rw [hp, e]) (by rw [hs']; decide)) fun t ht => ?_
      rw [inner_eq]
      step with cmp32_spec reply i t w (by simp only [Slice.length]; omega) as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      have hG : G i.val = bytes t.val := by simp only [G, ← e, sort_place hk, Option.elim_some]; rw [ht, hx.2.1]
      rw [hw', hw, Nat.mul_succ, List.take_add, List.range_succ, List.flatMap_append, List.flatMap_singleton, hG,
        ← bytes_inj, bytes_take, bytes_drop]
      refine ⟨fun ⟨a, b⟩ => by rw [a, b], fun a => List.append_inj' a ?_⟩
      rw [List.length_take, List.length_drop, bytes_length, bytes_length]
      have : t.val.length = 32 := by simp
      omega
    · intro it it' w hn hw
      simp only [graupel_reshare.dealt_hold_loop0.body, hn, bind_tc_ok]
      refine ok_of ⟨_, rfl, ?_⟩
      rw [hw, vec_len_val, hs, whole, ho]
  unfold graupel_reshare.dealt_hold
  step with main as ⟨w, hw⟩
  step as ⟨w1, hw1⟩
  step as ⟨b, hb⟩
  by_cases hh : w = 0#u8
  · rw [if_pos (by rw [hb, hw1]; simpa using hh), if_pos (hw.1 hh)]; exact ok_of rfl
  · rw [if_neg (by rw [hb, hw1]; simpa using hh), if_neg (mt hw.2 hh)]; exact ok_of rfl
theorem dealt_tags_spec (rid : Digest) (hx : C.Joined c g r x o rid) (hme : o.me.val < 128) :
    @graupel_reshare.Run.dealt_tags C.X x ⦃ v => v.val.length = 32 * C.L.n o.q.new ∧ bytes v.val =
      row (entries fun k => if o.q.New k ∧ k ≠ o.me then some (C.tagOf g r o rid .dealt rid k o.me) else none) ⦄ := by
  have := usize_big
  have hN := (C.sizes o.q.new).2.2
  have hs : x.task.signers.val.length = #o.q.signers := by rw [← bytes_length, hx.1.2.2.1, numbers_length]
  have hnl : x.numbers.val.length = #o.q.signers + #(news o.q) := by
    have := congrArg List.length hx.1.2.2.2.2.2.2.2.1
    rwa [nats_length, List.length_map, Finset.length_sort, card_members hN, ← Lead.card_news hN] at this
  have hc := Lead.card_news (q := o.q) hN
  have ne : ∀ k ∈ news o.q, k ≠ o.me := fun k hk e => by have := (Lead.mem_news'.1 hk).1; rw [e] at this; omega
  let G (n : ℕ) : Bytes := ((news o.q).sort[n]?).elim [] fun k => List.ofFn (C.tagOf g r o rid .dealt rid k o.me)
  unfold graupel_reshare.Run.dealt_tags graupel_reshare.Run.dealt_tags_loop
  refine index_loop _ (fun m (v : alloc.vec.Vec U8) => #o.q.signers ≤ m ∧ v.val.length = 32 * (m - #o.q.signers) ∧
    bytes v.val = (List.range (m - #o.q.signers)).flatMap G) _ _ _ _ (by simp only [vec_len_val]; omega)
    (by simp [hs]) ?_ ?_
  · rintro i it it' v hi hn ⟨h1, h2, h3⟩
    have hi' : i.val - #o.q.signers < #(news o.q) := by rw [vec_len_val] at hi; omega
    obtain ⟨k, hk, e⟩ := exists_place hi'
    simp only [graupel_reshare.Run.dealt_tags_loop.body, hn, bind_tc_ok]
    step as ⟨s, hs'⟩
    refine spec_bind (tag_spec C c g r x o i s x.id k rid .dealt hx (RunProof.news_sub hk) (ne k hk)
      (by rw [RunProof.place_members_new hk, e]; omega) (by rw [hs']; decide)) fun t ht => ?_
    step as ⟨s1, hs1⟩
    have tl : s1.val.length = 32 := by rw [hs1, to_slice_val]; simp
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by omega, by rw [hv', List.length_append]; omega, ?_⟩
    rw [hv', bytes_append, h3, hs1, to_slice_val, ht, hx.2.1, Nat.succ_sub h1, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    simp only [G, ← e, sort_place hk, Option.elim_some]
  · rintro it it' v hn ⟨-, h2, h3⟩
    simp only [graupel_reshare.Run.dealt_tags_loop.body, hn, bind_tc_ok]
    rw [vec_len_val, hnl, Nat.add_sub_cancel_left] at h2 h3
    refine ok_of ⟨_, rfl, by omega, ?_⟩
    rw [h3, row_by_place (news o.q) (fun k => some (C.tagOf g r o rid .dealt rid k o.me)) G fun j hj => by
      simp only [G, sort_place hj, Option.elim_some]]
    refine congrArg (fun l => row (entries l)) (funext fun k => if_congr ?_ rfl rfl)
    exact ⟨fun h => ⟨Lead.mem_news'.1 h, ne k h⟩, fun h => Lead.mem_news'.2 h.1⟩
end Dealt
end Refine.GraupelReshare
