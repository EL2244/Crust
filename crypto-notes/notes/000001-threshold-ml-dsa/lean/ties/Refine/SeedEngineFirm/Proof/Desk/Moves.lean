import Refine.SeedEngineFirm.Proof.Desk.Places
import Refine.SeedEngineFirm.Proof.Desk.Turn
/-! # The desk: a round, Join and the lock -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Proof.Codes Refine.SeedEngine.Batch.Proof.Relay
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngineFirm.Desk (Move naming sole partAt repliesAt shownAt)
variable {P : Plan} {c : relay.Relay} {x : Desk} {r : ℕ}

/-- The result and the state of the code are those of a move. -/
def Does (P : Plan) (a : Move) (o : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) firm.Fault) (c : relay.Relay) : Prop :=
  Answers o a.1 ∧ Holds P c a.2
theorem head_spec (v : alloc.vec.Vec U8) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) v { «end» := n } ⦃ s => bytes s.val = (bytes v.val).take n.val ⦄ := by
  step as ⟨s, hs⟩
  rw [hs, ← bytes_take]; rfl

variable (W : Words64) (B : Below) (h : FirmOk P) (H : Holds P c x) (m : Messages) (hm : m.val.length = (allTargets P).length)
include W B h H hm
theorem places_spec (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (hn : c.next.val = r) (hv : x.views.length = r) (hl : x.log.length = r)
    (hc : (revealIn P r).isSome → x.commits.length = (allTargets P).length) :
    relay.firm.Relay.places_firm c m ⦃ o c' => Does P (Desk.round P x (Rust.owned m.val) r) o c' ⦄ := by
  have M := umax W
  have few := h.kind.2.2.2.2.2
  have more := appended_lt h r
  rw [cap_eq] at more
  unfold relay.firm.Relay.places_firm
  refine spec_bind (shown_spec W B h h1 h2 c H.engine.plan H.engine.targets m hm hn x H.desk.2.2.2.2) ?_
  rintro _ (⟨e, b, rfl, q, a⟩ | ⟨s, a, rfl, g, le, q, hs, ha⟩) <;> simp only [q, fault_err, fault_ok, bind_tc_ok, fault_on, Std.uncurry_apply_pair]
  · exact (spec_ok _).2 ⟨a, H⟩
  refine spec_bind (chain_spec c.next c.g) fun chain hc0 => spec_bind (tails_spec W B h h1 h2 H m hm g c.next hn a ha) ?_
  rintro ⟨u, t⟩ ⟨hu, ht⟩
  rw [hn, H.engine.g] at hc0
  simp only [Std.uncurry_apply_pair]
  step as ⟨i, hi⟩
  refine spec_bind (places_at (P := c.plan) i (r := r) (by omega) h1 (H.engine.plan ▸ h2)) fun l el => ?_
  rw [H.engine.plan] at el
  refine spec_bind (passes_spec W h h1 h2 H l.len c.next (len_nats el) hn s hs chain hc0 u hu) ?_
  rintro ⟨c1, u1, chain1⟩ ⟨H1, hc1, hu1⟩
  have R := (B.reads P).2.2.2.2.2 c.next
  have lm : c1.desk.appended.val.length = x.more.length := by rw [← bytes_length, H1.desk.2.2.2.2]
  have em : bytes c1.desk.appended.val = x.more := H1.desk.2.2.2.2
  have body (v : ℕ) : (bodyOf P r (Rust.owned m.val) (places P r) v).length < 2 ^ 44 :=
    body_length h h1 h2 (List.Subset.refl _) v ▸ h.toFramed.repliedTo_lt h1 h2 (holder P v)
  have few' : (x.more.take (appended P r)).length < 2 ^ 32 := (List.length_take_le ..).trans_lt more
  simp only [Std.uncurry_apply_pair, lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  rw [show c1.plan = P from H1.engine.plan]
  refine spec_bind R.2.1 fun n en => ?_
  rw [hn] at en R
  refine spec_bind (head_spec _ n (by omega)) fun b hb => spec_bind (Chains.absorb hc1 b) fun chain2 hc2 =>
    spec_bind (head_spec _ n (by omega)) fun b' hb' => ?_
  rw [em, en] at hb hb'
  refine spec_bind (append_all W u1.slice b' hu1 (fun v _ => (body v).trans (by norm_num)) (by rw [← bytes_length, hb']; omega)) fun u2 hu2 =>
    spec_bind (clone_log m) fun ml hml => ?_
  have ll : c1.desk.log.val.length = r := by rw [← hl, ← show _ = x.log from H1.desk.2.1, List.length_map]
  refine spec_bind (alloc.vec.Vec.push_spec _ ml (by omega)) fun lg hlg => spec_bind R.2.2.1 fun o ho => ?_
  rw [hb'] at hu2
  rw [hb] at hc2
  have H2 : Holds P { c1 with desk := { c1.desk with log := lg } }
      { x with publics := keptOf P r (Rust.owned m.val) (places P r) x.publics, log := x.log ++ [Rust.owned m.val] } :=
    ⟨H1.on _, H1.desk.1, by rw [hlg, List.map_append, show _ = x.log from H1.desk.2.1, List.map_singleton, hml]; rfl, H1.desk.2.2⟩
  rw [show c1.plan = P from H1.engine.plan] at H2
  have lt : t.val.length = (allTargets P).length := by simpa [tailsOf, ranks] using congrArg List.length ht
  refine spec_bind (Pₘ := fun y => Holds P y.1 { after P r (Rust.owned m.val) x with g := x.g, views := x.views } ∧
    Rust.owned y.2.val = (ranks P).map (firstOf P r (Rust.owned m.val) x)) ?_ ?_
  · cases o with
    | none =>
      have ho : commitIn P r = none := ho.symm
      refine (spec_ok _).2 ⟨by simpa only [after, ho, Option.isSome_none, Bool.false_eq_true, if_false] using H2, hu2.trans ?_⟩
      exact List.map_congr_left fun v _ => by simp only [firstOf, ho, Option.elim_none, List.append_nil]
    | some k =>
      have ho : commitIn P r = some k.val := ho.symm
      have hk := (commitIn_some ho).1
      have no : revealIn P r = none := Option.eq_none_iff_forall_ne_some.2 fun _ e => by simpa [ho] using (revealIn_some h e).2.2
      refine spec_bind (digest_at H1.desk.1 0#usize (by simp; omega)) fun a ha => spec_bind (B.reads P).2.2.1 fun s hs => ?_
      have : k.val < s.val.length := hs ▸ hk
      step as ⟨y, hy⟩
      refine spec_bind ((B.commits W).2 a a y.name k (Slice.from [] (by simp))).1 fun nm hn => ?_
      have hn : bytes nm.val = labelOf P x k.val := by rw [hn, ha, hy, labelOf, getElem!_pos (tallies P) _ hk]; simp only [hs]; rfl
      refine spec_bind (rooted_spec W B H2 t.deref (by rwa [deref_val]) nm fun b hb => ?_) ?_
      · rw [deref_val, ht] at hb
        rw [g.tail b hb]; simp [tails, no, ho]
      rintro ⟨root, c2⟩ ⟨e, H3⟩
      rw [deref_val, ht] at e H3
      refine spec_bind (append_all W _ root.to_slice hu2 (fun v _ => ?_) (by simp)) fun u3 hu3 => (spec_ok _).2
        ⟨by simpa only [after, ho, Option.isSome_some, if_true] using H3, hu3.trans (List.map_congr_left fun v _ => ?_)⟩
      · have := body v
        rw [List.length_append]; omega
      · simp only [firstOf, ho, Option.elim_some, to_slice_val, e, hn]
  rintro ⟨c2, u3⟩ ⟨H3, hu3⟩
  refine spec_bind (close_spec hc2) ?_
  rintro ⟨d, _⟩ ⟨hd, -⟩
  have hd : bytes d.val = chainOf P r (Rust.owned m.val) x := by rw [hd, chainOf, digest, List.append_assoc _ _ (List.take ..)]
  have lv : c2.desk.views.val.length = r := by rw [← hv, ← show _ = x.views from H3.desk.1, List.length_map]
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (alloc.vec.Vec.push_spec _ d (by omega)) fun vs hvs => ?_
  have H4 : Holds P { c2 with g := d, desk := { c2.desk with views := vs } } (after P r (Rust.owned m.val) x) :=
    ⟨⟨H3.engine.plan, H3.engine.targets, hd, H3.engine.next, H3.engine.publics, H3.engine.tags⟩,
      by rw [hvs, List.map_append, show _ = x.views from H3.desk.1, List.map_singleton, hd]; rfl, H3.desk.2⟩
  rw [show c2.plan = P from H3.engine.plan] at H4 ⊢
  refine spec_bind R.2.2.2.1 fun o ho => ?_
  unfold ending
  cases o with
  | none => rw [← ho]; exact (spec_ok _).2 ⟨hu3, H4⟩
  | some k =>
    have ho : revealIn P r = some k.val := ho.symm
    obtain ⟨k1, k2, k3⟩ := revealIn_some h ho
    have e0 : (after P r (Rust.owned m.val) x).views[0]! = x.views[0]! := by
      simp only [after, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show 0 < x.views.length by omega)]
    have e2 : (after P r (Rust.owned m.val) x).views[r - 2]! = x.views[r - 2]! := by
      simp [after, List.getElem?_append_left (show r - 2 < x.views.length by omega)]
    have := lists_spec W B h H4 c.next k k1 (by omega) (by simp [after]; omega) (by simpa [after, k3] using hc (by simp [ho])) t.deref
      (by rwa [deref_val]) (fun b hb => by rw [deref_val, ht] at hb; exact g.tail b hb ▸ tail_le h r) u3.slice hu3 fun v => by
        have := body v
        simp only [firstOf, k3, Option.elim_none, List.append_nil, List.length_append]; omega
    rw [hn, e2, labelOf, e0, ← labelOf, deref_val, ht] at this
    refine spec_bind this ?_
    rw [ho, Option.elim_some]
    rintro ⟨o, c3, u4⟩ ⟨H5, ⟨U, rfl, e⟩ | ⟨rfl, e⟩⟩ <;> simp only [Std.uncurry_apply_pair, fault_err, fault_ok, bind_tc_ok, fault_on] <;>
      exact (spec_ok _).2 ⟨by rw [e]; rfl, H5⟩
omit h in
theorem join_spec (hl : x.log.length = 1) (hc : x.commits = [] ∨ x.commits.length = (allTargets P).length) :
    relay.firm.Relay.join c m ⦃ o c' => Does P (x.join P (Rust.owned m.val)) o c' ⦄ := by
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  unfold relay.firm.Relay.join Desk.join
  refine spec_bind ((B.commits W).2 c.g c.g 0#usize firm.tally.JOIN (Slice.from [] (by simp))).1 fun nm hn => spec_bind (sized_spec H m hm 64#usize) ?_
  have hn : bytes nm.val = tallyName x.g 0 joinNo := by rw [hn, (B.commits W).1, H.engine.g]; rfl
  rintro _ (⟨rfl, good⟩ | ⟨U, rfl, q⟩) <;> simp only [fault_err, fault_ok, bind_tc_ok, fault_on]
  swap
  · exact (spec_ok _).2 ⟨by erw [q]; rfl, by erw [q]; exact H⟩
  erw [naming_good good]
  have all : ∀ b ∈ Rust.owned m.val, b.length = 64 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact getElem!_pos (Rust.owned m.val) j hj ▸ not_not.1 (good j (in_ranks.2 (by simpa [hm] using hj)))
  have emp : c.desk.commits.val.isEmpty ↔ x.commits = [] := by simp [← H.desk.2.2.1]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine spec_ite (fun d => ?_) fun d => ?_
  · rw [if_pos (emp.1 d)]
    refine spec_bind (rooted_spec W B H m hm nm all) ?_
    rintro ⟨a, c'⟩ ⟨e, H'⟩
    simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) v (vec_clone _) as ⟨o, ho⟩
    exact ⟨by simp [Answers, ho, hv, e, hn, List.map_const'], H'⟩
  rw [if_neg (mt emp.2 d)]
  refine spec_bind (clone_log m) fun ml hml => ?_
  have ll : c.desk.log.val.length = 1 := by rw [← hl, ← H.desk.2.1, List.length_map]
  step as ⟨_, back, _, hb⟩
  have H' : Holds P { c with desk := { c.desk with log := back ml } } { x with log := x.log.set 0 (Rust.owned m.val) } :=
    ⟨H.on _, H.desk.1, by simp [hb, List.map_set, ← H.desk.2.1, hml, Rust.owned], H.desk.2.2⟩
  simp only [lift, bind_tc_ok]
  have ek : (Array.make 1#usize [program.Ring.K]).to_slice.val = [.K] := by simp [Array.make]
  refine spec_bind (listed_spec W B H' m hm nm c.g _ (by simp [ek, CheckRing]) (by simp [ek]) (by rw [ek]; exact ⟨1#usize, by simp⟩)
    (hc.resolve_left (mt emp.2 d))) ?_
  rw [ek, hn, H.engine.g]
  rintro ⟨o, c'⟩ (⟨U, rfl, rfl, e⟩ | ⟨b, rfl, H'', e⟩) <;> simp only [Std.uncurry_apply_pair, fault_err, fault_ok, bind_tc_ok, fault_on, e]
  · exact (spec_ok _).2 ⟨rfl, H'⟩
  · exact spec_bind (others_spec W m (by omega) fun b hb => by rw [all b hb]; norm_num) fun v hv => (spec_ok _).2 ⟨hv, H''⟩
theorem locks_spec (hb : P.run = false) (hv : 0 < x.views.length) (ht : ∀ p ∈ locks P, ∀ u ∈ (step P p).public, (x.publics u.val).There) :
    relay.firm.Relay.locks c m ⦃ o c' => Does P (x.unlock P (Rust.owned m.val)) o c' ⦄ := by
  have l32 : (allTargets P).length ≤ 32 := listed_le _
  have ll : (locks P).length = (allTargets P).length := h.targets ▸ (h.batch hb).locks.1.length_eq
  unfold relay.firm.Relay.locks Desk.unlock relay.firm.Relay.locks_loop
  refine spec_bind (sized_spec H m hm 32#usize) ?_
  rintro _ (⟨rfl, good⟩ | ⟨U, rfl, q⟩) <;> simp only [fault_err, fault_ok, bind_tc_ok, fault_on]
  swap
  · exact (spec_ok _).2 ⟨by erw [q]; rfl, by erw [q]; exact H⟩
  erw [naming_good good]
  have all : ∀ b ∈ Rust.owned m.val, b.length = 32 := fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact getElem!_pos (Rust.owned m.val) j hj ▸ not_not.1 (good j (in_ranks.2 (by simpa [hm] using hj)))
  let bad (j : ℕ) : Prop := encode (deg P) .Bit ((step P (locks P)[j]!).public.elim .none fun u => x.publics u.val) ≠
    lockOf x.views[0]! (holder P j) (Rust.owned m.val)[j]!
  refine spec_bind (Pₘ := fun y => c = y.1 ∧ Marks P (allTargets P).length y.2.val bad) ?_ ?_
  · refine index_loop _ (fun k (U : U32) => Marks P k U.val bad) _ _ _ _ (by simp) .zero ?_ ?_
    · intro j it it' U hj q g
      have hj : j.val < m.val.length := by simpa using hj
      have hj' : j.val < c.targets.val.length := by rw [H.targets]; omega
      simp only [relay.firm.Relay.locks_loop.body, q, bind_tc_ok, Std.uncurry_apply_pair, H.engine.plan]
      refine spec_bind (B.reads P).2.2.2.1 fun s hs => ?_
      have ls : j.val < s.val.length := by rw [← nats_length, hs]; omega
      step as ⟨p, hp⟩
      have ep : (locks P)[j.val]! = p.val := by rw [← hs, getElem!_pos _ j.val (by simpa using ls)]; simp [nats, hp]
      have mem : p.val ∈ locks P := by rw [← hs, hp]; exact List.mem_map_of_mem (List.getElem_mem ls)
      obtain ⟨-, lt, -, ⟨t, k⟩, ring, count⟩ := lock_facts h mem
      refine spec_bind (step_at p lt) ?_
      rintro _ rfl
      have rule := (h.steps _ lt).2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [k] at rule
      obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 rule.2.2.2.2.2.2.2.2.2.2
      obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := rule.1 u eu
      have is := H.engine.publics.at a1 a4
      rw [a2, a3, ring, count] at is
      obtain ⟨w, e1, e2, pl⟩ := is.bit (ht _ mem u eu)
      simp only [eu]
      refine spec_bind (cell_spec c.publics u (H.engine.publics.1 ▸ a1)) fun d hd => spec_bind (words_spec d) fun ws hw => ?_
      rw [hd, e1] at hw
      refine spec_bind (put_bits_spec W _ ws 512#usize (by simp) (by rw [hw]; exact (congrArg (64 * ·) pl.1).ge) (by simp)) fun b hb =>
        spec_bind (digest_at H.desk.1 0#usize hv) fun a ha => ?_
      step as ⟨i, hi⟩
      step as ⟨v, hv⟩
      refine spec_bind ((B.commits W).2 a a i i v.deref).2.2.1 fun z hz => ?_
      rw [deref_val, hi, (target_at H.engine.targets hj').1, hv, ← owned_at hj, ha] at hz
      have eb : bytes b.val = encode (deg P) .Bit (x.publics u.val) := by
        rw [hb, e2, pl.encode h.toFramed.degree le_rfl (by have := h.toFramed.deg_bounds; omega), hw]; rfl
      have eq : alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global core.cmp.PartialEqU8 b z = ok (decide (b.val = z.val)) := by
        unfold alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq core.cmp.sameList
        split
        · exact core.cmp.listEq_lawful _ (fun _ _ => rfl) _ _
        · rename_i n
          rw [decide_eq_false fun e => n (by rw [e])]
      rw [eq, bind_tc_ok]
      refine mark_flag _ H.engine.targets j (hm ▸ hj) _ U g ?_ fun V hV => (spec_ok _).2 ⟨_, rfl, hV⟩
      simp only [bad, ep, eu, Option.elim_some, ← eb]
      erw [← hz]
      simp
    · intro it it' U q g
      simp only [relay.firm.Relay.locks_loop.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [hm] using g⟩
  rintro ⟨c', U⟩ ⟨rfl, hU⟩
  refine spec_bind (named_spec hU) ?_
  rintro _ (⟨rfl, good⟩ | ⟨rfl, q⟩) <;> simp only [fault_err, fault_ok, bind_tc_ok, fault_on]
  · rw [naming_good good]
    exact spec_bind (others_spec W m (by omega) fun b hb => by rw [all b hb]; norm_num) fun v hv => (spec_ok _).2 ⟨hv, H⟩
  · exact (spec_ok _).2 ⟨by rw [q]; rfl, by rw [q]; exact H⟩

end Refine.SeedEngineFirm.Proof.Desk
