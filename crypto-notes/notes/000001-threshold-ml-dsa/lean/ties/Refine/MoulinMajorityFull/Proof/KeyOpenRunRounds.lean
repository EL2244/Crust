import Refine.MoulinMajorityFull.Proof.AuditLaws
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsSpread
import Refine.MoulinMajorityFull.Proof.OpenHalf
open Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority MoulinMajority.Check
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem round25_ok (hok : G.Ok) {ρ : ℕ} {H : Here G} (hH : KeygenAt H ρ 24) {keep : OutputShares}
    (hom : cut (12, 0) (keep .seedCoin) = keep .seedCoin) {fs : alloc.vec.Vec wire.Field} (hfs : key.omega_fields = ok fs)
    {e : alloc.vec.Vec U8} (he : bytes e.val = MoulinMajority.pack [(false, 12)] (keep .seedCoin)) :
    LinkRound .committed fs (vecOne e) H { entry := fun _ => if H.l.party ∈ H.l.task.parties then keep .seedCoin else 0 } H.l.task.parties
      (decide (H.l.party ∈ H.l.task.parties)) false .other := by
  obtain ⟨y, hy, c, hc1, hc2⟩ := spec_imp_exists (omega_fields_spec (G := G))
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  refine echoRound_ok hok hH (by rw [hH.count]; omega) "omega" (by decide) [(false, 12)] (by decide) ?_ hc1
    (fun kept => hc2 _ _ kept hH.zero) (by simp) (by simpa [Form.span, span] using hom) he
  rw [hH.task, hH.count]
  simp [Task.rounds, checkRounds]

theorem round26_ok (hok : G.Ok) (hw : System.Platform.numBits = 64) {ρ : ℕ} {H : Here G} (hH : KeygenAt H ρ 25)
    {keep : OutputShares} {xv : OutputShares → Vals}
    (points : secret.Secret (alloc.vec.Vec field.Fp)) (hp : Fps points.val 1536 fun c => (xv keep c).1)
    (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8))
    (hf : Formed Moulin_majority_fullOpenOpens (.Spread .Tz) 1536#usize points fs dt) :
    LinkRound .committed fs dt H (spreadBody H.l.task (1536, 0) xv keep) H.l.task.parties true true .other := by
  obtain ⟨v, fl, e, hv, hfl, he, hfs, hdt⟩ := hf
  set b := spreadBody H.l.task (1536, 0) xv keep with hb
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.batched "Tz" (false, 1536)] := by
    rw [Again.fields_of hH.attempts, hH.count, hH.task]
    simp [Task.rounds, checkRounds]
  have z := hH.zero
  have hS : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hH.party
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hnews : H.l.task.receiverList = [] := by rw [hH.task]; simp [Task.receiverList, Task.receivers]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.batched "Tz" (false, 1536)][i]? = some f →
      i = 0 ∧ f = .batched "Tz" (false, 1536) := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hvis : VecIs v (false, 1536) := by
    have hs : wire.Vector.of Moulin_majority_fullFieldScalar 1536#usize ⦃ u => VecIs u (false, 1536) ⦄ := by
      unfold wire.Vector.of
      exact spec_bind (spec_ok _ |>.2 rfl) fun bb hbb => spec_bind fpLaws.modulus fun m hm =>
        (spec_ok _).2 ⟨rfl, by subst hbb; rw [Bits.bits_p]; rfl, hm⟩
    obtain ⟨u, hu, hu'⟩ := spec_imp_exists hs
    have : u = v := by rw [← Option.some_inj]; simpa [hu] using hv
    exact this ▸ hu'
  have hfield : ∀ kept, FieldIs H.l.task H.l.n kept fl (.batched "Tz" (false, 1536)) := by
    obtain ⟨u, hu, h1, h2, -, h4, h5, h6, h7⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread wire.Name.Tz)
      (alloc.vec.Vec.from [v] (by scalar_tac)))
    have : u = fl := by rw [← Option.some_inj]; simpa [hu] using hfl
    subst this
    intro kept
    have z := hH.zero
    have hvv : u.entry.val = [v] := by rw [h4]; rfl
    simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName, nameOf]
  have htab : Audit.Tab Audit.IsP points.val 1536 (fun c => (xv keep c).1) := by
    refine ⟨hp.1, fun i hi => ?_⟩
    have := hp.2 i (by rw [← hp.1]; exact hi)
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    exact ⟨this.1, this.2⟩
  have hbytes : bytes e.val = MoulinMajority.pack [(false, 1536)] b.toCoordinator := by
    obtain ⟨u, hu, hu'⟩ := spec_imp_exists (Audit.writes.1 (alloc.vec.Vec.deref points) 1536 (fun c => (xv keep c).1)
      (by norm_num) (by rw [Audit.deref_val]; exact htab))
    have : u = e := by rw [← Option.some_inj]; simpa [hu] using he
    rw [← this, hu']
    refine Byte.pack_congr _ _ _ (fun i hi => ?_) (fun i hi => ?_)
    · simp [Form.span, span] at hi
      simp [hb, spreadBody, cut, ofP, hi]
    · simp [Form.span, span] at hi
  have hy : Yields X.toTables (H.entry b (.batched "Tz" (false, 1536))) (bytes e.val) := by
    rw [hbytes]
    simp only [Here.entry]
    exact gives_pure (X := X.toTables) _
  have hlen : dt.val.length = fs.val.length := by rw [hdt, hfs]; rfl
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry b f) (bytes (dt.val[i]'(hlen ▸ hi)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    rw [staged_entry]
    simpa [hdt] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨?_, ?_, ?_, hH.ok, hH.np, hH.small⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hfield false) .nil⟩ hlen hsent hfacts ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hfield false) .nil) rfl (by rw [hf0, hF]; simp))
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      refine ⟨by rw [hH.count]; omega, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hnd.mem_erase_iff).1 hj
      exact hH.keys j hj hne
    · intro cr i hi w' xf hf _ _ hcr
      rw [hf0, hF] at hf
      obtain ⟨rfl, h⟩ := hone hf
      cases h
      have hK : KeyOut.KQuorumFits cr H.l.task := ⟨hcr, hok, hH.ok, hnews, hw⟩
      obtain ⟨sy, hsy, hsy'⟩ := spec_imp_exists (field_symbols_spec hcr (KeyOut.ksmall hK) (hfield false))
      have hg : H.l.task.groups 1536 ≤ 1536 := by
        unfold Task.groups ceilDiv; exact Nat.div_le_of_le_mul (by omega)
      have hsb : sy.bits.val = 44 := by rw [hsy'.2.1]; rfl
      obtain ⟨ln, hln, hln'⟩ := spec_imp_exists (Bits.len_spec sy (by rw [hsy'.1, hsb]; scalar_tac))
      have hlnv : ln.val = Form.size [(false, H.l.task.groups 1536)] := by
        rw [hln', hsy'.1, hsb, Bits.size_one]; rfl
      have hd : dt.val[0]'(by rw [hdt]; simp) = e := by simp [hdt]
      obtain ⟨rows, hrows, hrows'⟩ := spec_imp_exists (KeyOut.kspread hK (hfield false) (by simp) (by norm_num)
        (alloc.vec.Vec.deref e) (v := b.toCoordinator) (by simpa using hbytes))
      have hun : MoulinMajority.unpack [(false, 1536)] (bytes (alloc.vec.Vec.deref e).val) = b.toCoordinator := by
        rw [Audit.deref_val, hbytes, Byte.unpack_pack]
        funext k; simp [hb, spreadBody, cut, Form.span, span]; intro h1 h2; omega
      have hgl : ∀ j, (MoulinMajority.pack [(false, H.l.task.groups 1536)] (codeword H.l.task.f b.toCoordinator (G.point j))).length = ln.val := by
        intro j; rw [Byte.pack_length, hlnv]
      rw [hun] at hrows'
      refine ⟨sy, ln, rows, by simpa [hfs] using hsy, hln, by simpa [hfs, hd] using hrows, ?_, fun j hj => ?_⟩
      · rw [hrows', List.length_flatMap]
        simp only [hgl, List.map_const', List.sum_replicate, smul_eq_mul]
        ring
      · have hjo : j ∈ H.l.task.parties := (Finset.mem_sort _).1 hj
        have hp' : placeOfParty H.l.task j = H.l.task.partyList.idxOf j := by simp [placeOfParty, allParties, hnews]
        have hlt : H.l.task.partyList.idxOf j < H.l.task.partyList.length := List.idxOf_lt_length_of_mem hj
        rw [hrows', hp', blockAt_flatMap ln.val _ hgl _ _ hlt, List.getElem_idxOf]
        simp [hb, spreadBody, Field.piece, hjo, Task.groups]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp
    · rw [hf0, hF]; simp [List.filter_cons, Tagged]
    · rw [hf0, hF]; simp [Listed]
    · intro f hf _ j hj _
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      simpa [Field.senders, Task.partyList] using hj
    · exact listsPass_of X.toTables H _ _ _ _ _ (fun _ h => absurd h (by simp)) (hk := fun _ _ => z)
    · have h0 : H.l.task.attempts = 0 := by rw [hH.task]; rfl
      simp [h0]
  · have hall := allParties_length_le hok hH.ok
    have hsize : entrySize H.l H.l.party (.batched "Tz" (false, 1536) : MoulinMajority.Field G) = Form.size [(false, 1536)] := by
      have := entry_length X.toTables H b (.batched "Tz" (false, 1536)) (by simpa [Field.senders] using hS)
        (by simp) (by simp) (by simp) (by simp) hy
      rw [← this, hbytes, Byte.pack_length]
    have htag : tagCount H.l.task H.l.party (.batched "Tz" (false, 1536) : MoulinMajority.Field G) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
      have : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hfield false
      rw [h2]
      have h1' := h1.length_eq
      simp only [List.length_singleton] at h1'
      rw [h1']
      have : (allParties H.l.task).length * (1 + 1 + 33) ≤ 256 * 35 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      rw [if_pos (by simpa [Field.senders] using hS), hsize]
      simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width] at *
      scalar_tac

theorem round27_ok (hok : G.Ok) {ρ : ℕ} {H : Here G} (hH : KeygenAt H ρ 26) {keep : OutputShares} {own : Vals} {more : OutputShares → Vals}
    {cr : quorum.Quorum} (hcr : QuorumIs cr H.l.task) {fs : alloc.vec.Vec wire.Field} (hfs : key.t_fields cr = ok fs)
    {e : alloc.vec.Vec U8}
    (he : bytes e.val = MoulinMajority.pack [(false, H.l.task.groups 1536), (false, 2), (false, 21), (true, 21)]
      (cat (ceilDiv 1536 (H.l.task.f + 1), ceilDiv 0 (H.l.task.f + 1)) own (more keep)))
    (hmore : cut (23, 21) (more keep) = more keep) :
    LinkRound .committed fs (vecOne e) H
      { entry := fun _ => if H.l.party ∈ H.l.task.parties then cat (ceilDiv 1536 (H.l.task.f + 1), ceilDiv 0 (H.l.task.f + 1)) own (more keep)
        else 0 } H.l.task.parties (decide (H.l.party ∈ H.l.task.parties)) false .other := by
  have hf1 : H.l.task.f + 1 ≤ Usize.max := by have := hH.small; simp only [Small, List.length_append] at this; omega
  obtain ⟨y, hy, c, hc1, hc2⟩ := spec_imp_exists (t_fields_spec hcr hf1 hH.zero)
  rw [hfs] at hy
  obtain rfl : fs = y := by simpa using hy
  have hg : H.l.task.groups 1536 ≤ 1536 := by unfold Task.groups ceilDiv; exact Nat.div_le_of_le_mul (by omega)
  have hp0 : ceilDiv 0 (H.l.task.f + 1) = 0 := by simp [ceilDiv]
  refine echoRound_ok hok hH (by rw [hH.count]; omega) "T" (by decide) _ (by simp [Form.size, width]; omega) ?_ hc1
    (fun kept => hc2 _ kept) (by simp) ?_ he
  · rw [hH.task, hH.count]
    simp [Task.rounds, checkRounds]
  · have := cut_cat (H.l.task.groups 1536) 23 21 own (more keep) hmore
    unfold Task.groups at this
    simpa [Form.span, span, hp0, Task.groups, add_assoc] using this

end Refine.MoulinMajorityFull
