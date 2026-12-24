import Refine.RimeStamped.Proof.BatchRead
import Refine.RimeStamped.Proof.BatchSign
import Fips204.Main
/-! # batch.rs: the signature from the Sign values -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {S : SignerSet (G φ κ)} {y : group.Group} {g : Group (G φ κ)}
  {c : Stamped.Batch ρ} {q' : Asked ρ}

/-- What attempt k gives on the sum Z of its fresh offset and its responses, if E says that all signers answered it. -/
def tryAt (O : Oracles φ κ) (g : Group (G φ κ)) (S : SignerSet (G φ κ)) (c : Stamped.Batch ρ) (q' : Asked ρ) (Z : ℕ → Vec 7 Fq) (E : ℕ → Bool)
    (k : Fin ρ.K) : Option Bytes := let C := cells g.A ρ.hidden (aimAt O g S c q' k)
  if E k then (pickAt O g S c q' k).bind fun x => signatureOf O g (stamped O g S c q') q'.msg x.ctilde x.c (Z k + shiftOf C.shift) C.w1 else none
theorem signatureOf_length {ctx msg ct ch z w s} (h : signatureOf O g ctx msg ct ch z w = some s) : s.length = 4627 := by
  have v := of_decide_eq_true (Option.filter_eq_some_iff.1 h).2
  by_contra n
  have l87 : Fips204.ml87.sigLen = 4627 := congrArg (·.2.2) Fips204.Main.lengths.2.2
  unfold Fips204.verify Fips204.verifyInternal Fips204.verifyMu at v
  split at v
  · cases v
  · rw [if_pos (.inr (by rw [l87]; exact n))] at v; cases v
variable [rime.Ext]
theorem first_true (f j : U16) : sets.first f j true ⦃ r => r = f ⦄ := by unfold sets.first; split_ifs <;> simp_all
theorem first_false (f j : U16) : sets.first f j false ⦃ r => r = if f.val = 0 then j else f ⦄ := by
  unfold sets.first; split_ifs <;> simp_all [UScalar.eq_equiv]
variable (hX : Computes φ O) (hy : Serves O y g)
include hX hy
theorem combine_spec {x : batch.Signing} (hx : IsSigning O g x S c q') (picks : Slice (Option rime.steer.Pick)) (hp : ArePicks O g S c q' picks.val)
    (sums : Slice (alloc.vec.Vec Poly)) (every : Slice U8) {Z E} (hs : Sums ρ.K sums.val Z) (he : Bits ρ.K every.val E) :
    batch.Signing.combine x y picks sums every ⦃ r _ => r.map (bytes ·.val) = (List.finRange ρ.K).findSome? (tryAt O g S c q' Z E) ⦄ := by
  let I (i : ℕ) (s : Slice (alloc.vec.Vec Poly) × Option (alloc.vec.Vec U8)) : Prop :=
    Kept (fun k v => i ≤ k → Loose v.val (Z k)) ρ.K s.1.val ∧ s.2.map (bytes ·.val) = (List.range i).findSome? (onNat (tryAt O g S c q' Z E))
  unfold batch.Signing.combine batch.Signing.combine_loop
  refine index_loop _ I _ _ _ _ (by simp) ⟨⟨hs.1, fun k hk _ => hs.2 k hk⟩, by simp⟩ ?_ ?_
  · rintro i it it' ⟨s, found⟩ hi e ⟨h1, h2⟩
    have hi : i.val < ρ.K := by simpa [hp.1] using hi
    have keep : Kept (fun k v => i.val + 1 ≤ k → Loose v.val (Z k)) ρ.K s.val := ⟨h1.1, fun k hk c => h1.2 k hk (by omega)⟩
    dsimp only at h1 h2
    unfold batch.Signing.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, I]
    rw [List.range_succ, List.findSome?_append, ← h2, List.findSome?_singleton, onNat, dif_pos hi, tryAt]
    cases found
    swap
    · exact (spec_ok _).2 ⟨_, rfl, keep, rfl⟩
    refine spec_bind (slice_index _ i (he.1 ▸ hi)) fun b hb => ?_
    have b1 := he.2 _ hi
    rw [← hb] at b1
    dsimp only at b1 ⊢
    cases d : E i.val
    · rw [d] at b1
      rw [if_neg (by scalar_tac), if_neg nofun]
      exact (spec_ok _).2 ⟨_, rfl, keep, rfl⟩
    rw [d] at b1
    rw [if_pos (by scalar_tac), if_pos rfl]
    refine spec_bind (slice_index _ i (hp.1 ▸ hi)) fun o ho => ?_
    have := h1.1
    step as ⟨v, back, hv, hback⟩
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    have old := h1.2 _ hi le_rfl
    rw [getElem!_pos _ _ (by omega), ← hv] at old
    have set (w : alloc.vec.Vec Poly) : Kept (fun k v => i.val + 1 ≤ k → Loose v.val (Z k)) ρ.K (back w).val := by
      rw [hback, Slice.set_val_eq]
      exact kept_set keep (fun c => by omega) (fun _ _ _ h => h) hi
    have rel := hp.2 ⟨_, hi⟩
    rw [← ho] at rel
    generalize pickAt O g S c q' ⟨_, hi⟩ = w at rel
    refine spec_bind (Pₘ := fun r => r.1.map (bytes ·.val) = w.bind fun p => signatureOf O g (stamped O g S c q') q'.msg p.ctilde p.c
      (Z i.val + shiftOf (cells g.A ρ.hidden (aimAt O g S c q' ⟨_, hi⟩)).shift) (cells g.A ρ.hidden (aimAt O g S c q' ⟨_, hi⟩)).w1) ?_
      fun r h => (spec_ok _).2 ⟨_, rfl, set _, h⟩
    unfold batch.combined
    cases rel with
    | none => exact (spec_ok _).2 rfl
    | some u =>
      refine spec_bind (offset_spec _ _ hy.keyed.row.level u.shift) fun a ⟨a1, a2, a3⟩ => spec_bind (add_loose _ v.slice
        (by rw [deref_val]; exact ⟨a1, fun p hp j hj => ⟨(a2 p hp j hj).1, (a2 p hp j hj).2.trans (by decide)⟩, a3⟩) old) fun z hz =>
        spec_bind (signature_spec hX hy _ _ _ _ hz u.w1.1 u.w1.2.1 u.ctilde.2) fun r hr => (spec_ok _).2 ?_
      rw [deref_val, deref_val, hx.ctx, hx.msg, u.ctilde.1, u.c.1] at hr
      rw [Option.bind_some]
      exact hr
  · rintro it it' ⟨s, found⟩ e ⟨-, h⟩
    unfold batch.Signing.combine_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show (Slice.len picks).val = ρ.K by simp [hp.1], ← List.map_coe_finRange_eq_range, List.findSome?_map] at h
    refine h.trans ?_
    congr 1; funext k; simp [onNat]
theorem signed_spec {x : batch.Signing} (hx : IsSigning O g x S c q') (v : Slice (alloc.vec.Vec U8)) : batch.Signing.signed x y v ⦃ r =>
    OnValues S v r (fun _ b => ∃ z, b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → (pickAt O g S c q' k).isSome)
      (∀ z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq), (∀ j ∈ S.1, entry v.val (listOf S.1) j = answerBytes (z j)) →
        Gives r fun out => out.map (bytes ·.val) =
          (firstSignature O g S c q' z).map ((digestOf O g S c q').bytes ++ q'.ctr.bytes ++ ·)) ⦄ := by
  have hr := hy.keyed.row
  obtain ⟨-, tn, n5, -, -, K33, -, m48, -⟩ := sizes ρ hr.mem
  obtain ⟨hd, hl⟩ := hx.l
  have := big; have ll := parties_len hl.b.signers; have hK := hr.attempts
  have len := listed_length (S := S) hr.mem c
  rw [← hl.listed, Rust.bytes_length] at len
  unfold batch.Signing.signed
  rw [ne_gid, hl.b.gid, hy.keyed.gid]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  by_cases c1 : v.val.length = ρ.t
  swap
  · rw [if_pos (by scalar_tac), spec_ok, OnValues, if_pos c1]; exact ⟨_, rfl, rfl⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨i3, h3⟩
  have h3 : i3.val = 64 * ρ.t := by simpa [ll] using h3
  step as ⟨s, hs⟩
  have hs : s.val = x.l.listed.val.drop (64 * ρ.t) := by simpa [h3] using hs
  refine spec_bind (picks_spec hX hy.keyed s (by
    rw [hs, bytes_drop, hl.listed, listedBytes, List.drop_left' (by
      have := listed_length (S := S) hr.mem c
      rw [listedBytes, List.length_append, totalBytes_length hr.mem] at this; omega)]) hx.content hx.passes) fun picks hp => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun every he => ?_
  let off (k : ℕ) : Vec 7 Fq := if h : k < ρ.K then modq (offsetAt O g S c q' ⟨k, h⟩).vec else 0
  unfold batch.Signing.signed_loop0
  refine spec_bind (push_loop _ _ (fun k w => Loose w.val (off k)) ?_ ?_) fun sums hsums => ?_
  · intro i it it' z hi e hz
    unfold batch.Signing.signed_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (fresh_spec hX hr hx.content i (hK ▸ hi)) fun w ⟨w1, w2, w3⟩ => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' =>
      (spec_ok _).2 ⟨_, _, rfl, h', w1, fun p hp j hj => ⟨(w2 p hp j hj).1, (w2 p hp j hj).2.trans (by decide)⟩, ?_⟩
    simp only [off, dif_pos (hK ▸ hi : i.val < ρ.K), ← w3]; rfl
  · intro it it' z e
    unfold batch.Signing.signed_loop0.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  rw [hK] at hsums
  let good (m : ℕ) : Prop := ∃ z : Fin ρ.K → _, Answers picks.val (bytes (v.val[m]!).val) z
  let I (i : ℕ) (s : alloc.vec.Vec (alloc.vec.Vec Poly) × alloc.vec.Vec U8 × U16) : Prop := First good x.l.b.signers.val i s.2.2 ∧
    ∃ Z E, Sums ρ.K s.1.val Z ∧ Bits ρ.K s.2.1.val E ∧ (s.2.2.val = 0 → ∀ z : ℕ → Fin ρ.K → Option (Vec 7 Fq),
      (∀ m < i, bytes (v.val[m]!).val = answerBytes (z m)) → ∀ k : Fin ρ.K,
        Z k = off k + ∑ m ∈ Finset.range i, (z m k).getD 0 ∧ (E k = true ↔ ∀ m < i, (z m k).isSome))
  unfold batch.Signing.signed_loop1
  refine spec_bind (index_loop _ I (I ρ.t) _ _ _ (by simp) ⟨First.zero, off, fun _ => true, hsums,
    ⟨he.2.trans hK, fun k hk => by dsimp only; rw [he.1, getElem!_pos _ _ (by simpa [hK] using hk), List.getElem_replicate]; rfl⟩, by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨su, ev, failed⟩ hi e ⟨h1, Z, E, h2, h3, h4⟩
    have hi : i.val < ρ.t := by simpa [c1] using hi
    dsimp only at h1 h2 h3 h4
    unfold batch.Signing.signed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (vec_index _ i (by omega)) fun j _ => spec_bind (slice_index _ i (by omega)) fun b hb =>
      spec_bind (take_spec (by omega) y hr.level.l' j _ _ (by rw [deref_val, hp.1]) su.slice ev.slice h2 h3) ?_
    rintro ⟨r, su', ev'⟩ h
    rw [deref_val, deref_val, hb] at h
    refine spec_bind (vec_index _ i (by omega)) fun j' hj => ?_
    obtain ⟨z, rfl, a1, a2, a3⟩ | ⟨⟨w, rfl⟩, a1, rfl, rfl⟩ := h
    · simp only [bind_tc_ok]
      refine spec_bind (first_true failed j') fun f hf => (spec_ok _).2 ⟨_, rfl,
        h1.next (party_ne hl.b.signers hi) (by rw [if_neg fun c => c.2 ⟨z, a1⟩]; exact hf), _, _, a2, a3, fun f0 z' hz k => ?_⟩
      obtain ⟨b1, b2⟩ := h4 (hf ▸ f0) z' (fun m hm => hz m (by omega)) k
      have : onNat z k = z' i.val k := by rw [answerBytes_inj (a1.1.symm.trans (hz _ (by omega)))]; simp [onNat]
      rw [this, b1, Finset.sum_range_succ, add_assoc, Bool.and_eq_true, b2]
      exact ⟨rfl, fun h m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (h.1 m) fun c => c ▸ h.2, fun h => ⟨fun m hm => h m (by omega), h _ (by omega)⟩⟩
    · have ne := party_ne hl.b.signers hi
      simp only [bind_tc_ok]
      refine spec_bind (first_false failed j') fun f hf =>
        (spec_ok _).2 ⟨_, rfl, h1.next ne (by rw [hf, hj]; simp [show ¬ good i.val from fun ⟨z, h⟩ => a1 z h]), Z, E, h2, h3, fun f0 => ?_⟩
      dsimp only at f0
      rw [hf, hj] at f0
      split_ifs at f0 <;> contradiction
  · rintro it it' ⟨su, ev, failed⟩ e h
    unfold batch.Signing.signed_loop1.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [c1] using h⟩
  rintro ⟨su, ev, failed⟩ ⟨h1, Z, E, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hg m (hm : m < (listOf S.1).length) : good m ↔ ∃ z, bytes (v.val[m]!).val = answerBytes z ∧
      ∀ k : Fin ρ.K, (z k).isSome → (pickAt O g S c q' k).isSome :=
    exists_congr fun z => and_congr_right' (forall_congr' fun k => by
      have := hp.2 k
      generalize pickAt O g S c q' k = w at this
      generalize picks.val[k.val]! = o at this
      cases this <;> rfl)
  refine spec_ite (fun f0 => ?_) fun f0 => ?_
  · rw [Rime.Tie.Heard.excused_eq, bind_tc_ok]
    exact (spec_ok _).2 (onValues hl.b.signers c1 hg h1 (fun e => absurd e (by scalar_tac)) fun _ => rfl)
  have f0 : failed.val = 0 := by scalar_tac
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (combine_spec hX hy hx _ (by rwa [deref_val]) su.slice _ h2 (by rwa [deref_val])) ?_
  rintro ⟨o, _⟩ ho
  have first (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq)) (hz : ∀ j ∈ S.1, entry v.val (listOf S.1) j = answerBytes (z j)) :
      o.map (bytes ·.val) = firstSignature O g S c q' z := by
    refine Eq.trans ho (congrArg (List.findSome? · _) (funext fun k => ?_))
    obtain ⟨b1, b2⟩ := h4 f0 (fun m => ((listOf S.1)[m]?).elim (fun _ => none) z) (fun m hm => by
      have hm : m < (listOf S.1).length := count S ▸ hm
      rw [List.getElem?_eq_getElem hm, ← entry_at c1 hm]; exact hz _ (mem_at hm)) k
    have every : E k = true ↔ ∀ j ∈ S.1, (z j k).isSome := b2.trans ⟨fun h j hj => by
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((mem_listOf ..).2 hj)
      have := h m (count S ▸ hm)
      rwa [List.getElem?_eq_getElem hm] at this, fun h m hm => by
      have hm : m < (listOf S.1).length := count S ▸ hm
      rw [List.getElem?_eq_getElem hm]; exact h _ (mem_at hm)⟩
    rw [tryAt, b1, ← sum_list]
    refine if_congr every (congrArg _ (funext fun p => ?_)) rfl
    simp only [signature, combined, signatureOf, off, k.isLt, dif_pos, Fin.eta]
    congr 5
    exact Finset.sum_congr rfl fun m _ => by cases (listOf S.1)[m]? <;> rfl
  have out {r} (h : ∀ z, o.map (bytes ·.val) = firstSignature O g S c q' z → Gives r fun out : Option (alloc.vec.Vec U8) => out.map (bytes ·.val) =
      (firstSignature O g S c q' z).map ((digestOf O g S c q').bytes ++ q'.ctr.bytes ++ ·)) :=
    onValues (ok := fun _ b => ∃ z, b = answerBytes z ∧ ∀ k : Fin ρ.K, (z k).isSome → (pickAt O g S c q' k).isSome) hl.b.signers c1 hg h1
      (r := r) (fun _ _ z hz => h z (first z hz)) fun e => absurd f0 e
  cases o with
  | none => exact (spec_ok _).2 (out fun z e => ⟨_, rfl, by rw [← e]; rfl⟩)
  | some sig =>
    refine spec_bind (pack_join_spec _ _ ?_) fun w hw => (spec_ok _).2 (out fun z e => ⟨_, rfl, ?_⟩)
    · obtain ⟨k, -, e⟩ := List.exists_of_findSome?_eq_some ho.symm
      obtain ⟨p, -, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
      have := signatureOf_length e
      have sl : x.c.stamp.val.length = 66 := by rw [← Rust.bytes_length, hx.content.stamp, List.length_append, length_B, length_B]
      rw [Rust.bytes_length] at this
      simp [sl, this]; omega
    · dsimp only
      rw [← e, Option.map_some, Option.map_some, Option.map_some, hw, bytes_append, deref_val, deref_val, hx.content.stamp]
end Rime.Mldsa87.StampedTie.Batch
