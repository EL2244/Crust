import Refine.MoulinMajorityFull.Proof.LinkK1Cut
import Refine.MoulinMajorityFull.Proof.LinkK1Got
import Refine.MoulinMajorityFull.Proof.LinkK1Keyed
import Refine.MoulinMajorityFull.Proof.LinkK1Loop
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key.kem_exchange
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open scoped Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem k1_lookup_map_self {α β : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → β) (j : α) :
    (l.map fun a => (a, f a)).lookup j = if j ∈ l then some (f j) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : j = a
    · subst e; simp
    · simp [List.lookup, show (j == a) = false by simpa using e, ih, e]

omit X in
theorem k1_linkIs_congr {x : link.Link} {H H' : Here G} {s : Stage} (h : LinkIs x H s) (et : H'.l.task = H.l.task)
    (eseat : H'.l.party = H.l.party) (en : H'.l.n = H.l.n) (erid : H'.l.sid = H.l.sid) (edg : H'.l.digest = H.l.digest)
    (estart : H'.l.start = H.l.start) (eat : H'.l.runBelow = H.l.runBelow) (ekeys : H'.keys = H.keys) (eruns : H'.runs = H.runs)
    (eseeds : H'.seeds = H.seeds) (ebare : H'.bare = H.bare) : LinkIs x H' s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h8, h9, ?_, ?_, ?_⟩
  · rw [et]; exact h1
  · rw [et, eseat]; exact h2
  · rw [et, eseat, ekeys, ebare]; exact h3
  · rw [en, erid]; exact h4
  · rw [en, edg]; exact h5
  · rw [estart, en]; exact h6
  · rw [en, et, eseat, eruns]; exact h7
  · rw [eseeds]; exact h10
  · rw [h11]; simp [modeOf, ebare]
  · rw [et, en, eat]; exact h12

theorem keyedRuns_keys (H : Here G) (K : Party G → Bytes) : keyedRuns H K = keyRuns { H with keys := K } := by
  funext j
  unfold keyedRuns keyRuns
  rw [k1_lookup_map_self (f := fun j => (X.prfOf (K j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)).read 0 64)]
  split_ifs <;> rfl

omit X in
theorem xor64_length (a b : MoulinMajority.Stream) : (xor64 a b).length = 64 := by simp [xor64]

omit X in
theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) (b : β) (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases e : a = p.1
    · subst e; simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h; subst h; simp
    · simp only [List.lookup, show (a == p.1) = false by simpa using e] at h
      exact List.mem_cons_of_mem _ (ih h)

omit X in
theorem lookup_none_not_mem {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) (h : l.lookup a = none) :
    a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases e : a = p.1
    · subst e; simp [List.lookup] at h
    · simp only [List.lookup, show (a == p.1) = false by simpa using e] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨e, ih h⟩

omit X in
theorem lookup_getD_length {α : Type} [BEq α] [LawfulBEq α] (Z : List (α × Bytes)) (j : α) (d : Bytes) (w : ℕ)
    (h1 : ∀ p ∈ Z, p.2.length = w) (h2 : j ∉ Z.map Prod.fst → d.length = w) : ((Z.lookup j).getD d).length = w := by
  rcases hlk : Z.lookup j with _ | v
  · exact h2 (lookup_none_not_mem Z j hlk)
  · exact h1 _ (lookup_some_mem Z j v hlk)

omit X in
theorem k1_partners_other (t : MoulinMajority.Task G) (i : Party G) (hnd : (t.partyList ++ t.receiverList).Nodup) :
    ∀ j ∈ t.partners i, j ∈ t.partyList ++ t.receiverList ∧ j ≠ i := by
  have hds : t.dealers.Sublist (t.partyList ++ t.receiverList) := by
    unfold Task.dealers
    rcases t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · exact (List.take_sublist _ _).trans (List.sublist_append_left _ _)
    · exact (List.take_sublist _ _).trans (List.sublist_append_left _ _)
    · exact List.sublist_append_left _ _
  intro j hj
  unfold Task.partners at hj
  split_ifs at hj
  · exact ((hnd.mem_erase_iff).1 hj).symm
  · have := ((hnd.sublist hds).mem_erase_iff).1 hj
    exact ⟨hds.subset this.2, this.1⟩

abbrev atFirst (H : Here G) : Here G := { H with l := { H.l with n := 0 } }

theorem k1_keys_code (ok : G.Ok) {H' : Here G} (ht : H'.l.task.Ok)
    (hk : (∃ ρ, H'.l.task = .keygen ρ) ∨ (∃ S key ρ, H'.l.task = .reshare S key ρ)) (hnp : NewPoints H'.l.task) (hs : Small H'.l.task)
    (f : LinkFits H'.l.task) {x3 : link.Link} {K0 : Party G → Bytes} (hx3 : LinkIs x3 ({ H' with keys := K0 } : Here G) .early)
    (hn1 : H'.l.n ≠ 0) (hbare : H'.bare = false)
    (hh3 : x3.line.host.isSome) (hltr : H'.l.attempts = 0)
    {fs : alloc.vec.Vec wire.Field} {ld : link.received.Received} {y : Landing G} (hout : SendOut fs ld H' y) (hy0 : y.n = 0)
    (d : Duty G) (u : MoulinMajority.Stream)
    (hsent : ∀ j, H'.sent j = sentAt (capsList d.hostKey u (targetsOf (atFirst H'))) j)
    (sentS secS : Slice U8)
    (hsentS : bytes sentS.val = (capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0
      (madePlaces H'.l.task x3.place.val)).flatMap (·.1))
    (hsecS : bytes secS.val = (capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0
      (madePlaces H'.l.task x3.place.val)).flatMap (fun y => List.ofFn y.2))
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568)
    (context : Std.Array U8 64#usize) (hctx : bytes context.val = keyedCtx H')
    (keys : secret.Secret (alloc.vec.Vec U8)) (hkl : (bytes keys.val).length = 64 * (allParties H'.l.task).length)
    (hkb : ∀ p j, partyOfPlace H'.l.task p = some j → j ≠ H'.l.party → H'.keys j ≠ [] → blockAt 64 p (bytes keys.val) = H'.keys j)
    (hk64 : ∀ j ∈ allParties H'.l.task, j ≠ H'.l.party → j ∉ targetsOf (atFirst H') → (H'.keys j).length = 64) :
    k1_keys x3 ld context (sentS, secS) keys ⦃ x4 =>
      x4.line = (decsFold x3.line (y.x.ps.map (·.2))).2 ∧ x4.passed = x3.passed ∧
      LinkIs x4 (tailOf H' y (decsFold x3.line (y.x.ps.map (·.2))).1) .early ∧
      (∀ j ∈ allParties H'.l.task, j ≠ H'.l.party → ((tailOf H' y (decsFold x3.line (y.x.ps.map (·.2))).1).keys j).length = 64) ∧
      (bytes x4.keys.val.val).length = (bytes keys.val).length ⦄ := by
  obtain ⟨kept, common, private', hld, hfs, hpl, hcut⟩ := hout
  rw [hy0] at hld hcut
  rw [hbare, cutAt_false] at hcut
  have hplx := hx3.place
  have hp : x3.place.val < (allParties H'.l.task).length := by
    unfold partyOfPlace at hplx; exact (List.getElem?_eq_some_iff.1 hplx).1
  have hseat : (allParties H'.l.task)[x3.place.val] = H'.l.party := by
    unfold partyOfPlace at hplx; exact (List.getElem?_eq_some_iff.1 hplx).2
  have hldp : ld.place = x3.place := by
    have e1 : (allParties H'.l.task)[ld.place.val]? = some H'.l.party := hpl
    have hq : ld.place.val < (allParties H'.l.task).length := (List.getElem?_eq_some_iff.1 e1).1
    have e2 := (List.getElem?_eq_some_iff.1 e1).2
    have := ((allParties_nodup ht).getElem_inj_iff (i := ld.place.val) (j := x3.place.val) (hi := hq) (hj := hp)).1
      (e2.trans hseat.symm)
    exact UScalar.eq_of_val_eq this
  have hl0 : (atFirst H').l.fields = H'.l.task.rounds.getD 0 [] := by simp [atFirst, Link.fields, hltr]
  have hsA : H'.l.party ∈ H'.l.task.partyList ++ H'.l.task.receiverList := hseat ▸ List.getElem_mem hp
  obtain ⟨hps2, hps1⟩ := cut_round1 (atFirst H') ht hk hl0 hsA hcut
  obtain ⟨htg, hnd⟩ := targetsOf_made (atFirst H') ht hltr rfl hk hp hseat
  have hpf := k1_privateFits_of_cut hcut
  have hfl1 : ∀ f' ∈ (atFirst H').l.fields, f' = .nonces ∨ ∃ by' to', f' = .ciphertexts by' to' := by
    rw [hl0]; rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
  have hforms := round1_forms H'.l.task H'.l.party _ hfl1
  rw [round1_sources (atFirst H') ht hk hl0 hsA] at hforms
  have hplen : private'.length = 1568 * (targetsOf (atFirst H')).length := by
    have e : PrivateFits (atFirst H').l.task (atFirst H').l.party (atFirst H').l.fields private' := hpf
    unfold PrivateFits at e
    rw [← e]
    show formsSize (formsOf (privateForms H'.l.task H'.l.party) (atFirst H').l.fields) = _
    rw [hforms]; simp [formsSize, Nat.mul_comm, Form.size]
  have hflen1 : 1 ≤ (atFirst H').l.fields.length := by
    rw [hl0]; rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;> simp [hρ, Task.rounds]
  have hs1 : privSize H'.l.task H'.l.party (atFirst H').l.fields 1 = 0 := by
    unfold privSize; rw [hl0]
    rcases hk with ⟨ρ, hρ⟩ | ⟨S, key, ρ, hρ⟩ <;>
      simp [hρ, Task.rounds, formsOf, privateForms, Field.sources, Field.targets, formsSize]
  have hsn : privSize H'.l.task H'.l.party (atFirst H').l.fields (atFirst H').l.fields.length = private'.length := by
    unfold privSize; rw [List.take_length]; exact hpf
  unfold k1_keys
  simp only []
  step with landed_count_spec hld as ⟨c, hc⟩
  have hj : (allParties H'.l.task)[ld.place.val]? = some H'.l.party := hpl
  step with k1_keys_loop_spec hld hj hpf c hc hflen1 as ⟨got, hgot⟩
  rw [hs1, hsn] at hgot
  simp only [List.drop_zero, Nat.sub_zero, List.take_length] at hgot
  have htg' : targetsOf (atFirst H') = (madePlaces H'.l.task x3.place.val).map fun q => (allParties H'.l.task).getD q H'.l.party := htg
  have hm : (targetsOf (atFirst H')).length = (madePlaces H'.l.task x3.place.val).length := by rw [htg']; simp
  have hcl : ∀ (g : Bytes × Coins → Bytes) (w : ℕ), (∀ key c, (g (X.K.enc key c)).length = w) →
      ((capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0 (madePlaces H'.l.task x3.place.val)).flatMap g).length =
        w * (madePlaces H'.l.task x3.place.val).length := fun g w hg => by
    rw [List.length_flatMap]
    have e : ((capsOf (fun q => d.hostKey ((allParties H'.l.task).getD q H'.l.party)) u 0 (madePlaces H'.l.task x3.place.val)).map
        fun z => (g z).length) = List.replicate (madePlaces H'.l.task x3.place.val).length w := by
      apply List.ext_getElem (by simp [capsOf])
      intro i h1 h2; simp [capsOf, hg]
    rw [e, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hsl : sentS.val.length = 1568 * (madePlaces H'.l.task x3.place.val).length := by
    have := congrArg List.length hsentS; simp only [bytes, List.length_map] at this; rw [this]
    exact hcl _ _ (fun key c => henc key c)
  have hql : secS.val.length = 32 * (madePlaces H'.l.task x3.place.val).length := by
    have := congrArg List.length hsecS; simp only [bytes, List.length_map] at this; rw [this]
    exact hcl _ _ (fun key c => by simp)
  have hgl : got.val.length = 1568 * (madePlaces H'.l.task x3.place.val).length := by
    have := congrArg List.length hgot; simp only [bytes, List.length_map] at this; rw [this, hplen, hm]
  have hkl' : keys.val.length = 64 * (allParties H'.l.task).length := by
    have := hkl; simp only [bytes, List.length_map] at this; exact this
  refine spec_bind (pair_keys_gen_spec ok ht hnp x3 hx3.group hs hp hh3 context sentS secS got.deref keys (by omega)
    (by omega) (by simp [Code.deref_val, hgl]) hkl') fun r hr => ?_
  obtain ⟨a, link2⟩ := r
  obtain ⟨h1, h2, h3, h4⟩ := hr
  dsimp only at h1 h2 h3 h4
  subst h1
  try dsimp only
  have hgd : bytes got.deref.val = private' := by rw [← hgot, Code.deref_val]
  have hps2' : y.x.ps.map (·.2) = ctsOf (bytes got.deref.val) (madePlaces H'.l.task x3.place.val).length := by
    rw [hps2, hgd, hm]
  have hkslen : (decsFold x3.line (y.x.ps.map (·.2))).1.length = (madePlaces H'.l.task x3.place.val).length := by
    have e := decsFold_length (X := X) x3.line (y.x.ps.map (·.2))
    rw [e, hps2']; simp [ctsOf]
  have hmadeLt : ∀ q ∈ madePlaces H'.l.task x3.place.val, q < (allParties H'.l.task).length := fun q hq => by
    unfold madePlaces at hq; exact List.mem_range.1 (List.mem_of_mem_filter hq)
  have hblocks := k1_keys_blocks ok ht hp hseat d.hostKey u y.x (bytes got.deref.val)
    (decsFold x3.line (y.x.ps.map (·.2))).1 (bytes a.val) (bytes keys) (bytes context.val) hctx.symm henc hmadeLt hnd
    (fun j => by rw [hsent, htg']) (by rw [hps1, htg']) hps2' hkslen
    (fun kk hk => by rw [h3 kk hk, hsentS, hsecS, ← hps2']) h4
    (fun q hq hne hnz => hkb q _ (by unfold partyOfPlace; exact List.getElem?_eq_getElem hq) hne hnz)
  have hl1 : (decsFold x3.line (y.x.ps.map (·.2))).1.length = y.x.ps.length := by
    have e := decsFold_length (X := X) x3.line (y.x.ps.map (·.2)); rw [e]; simp
  have hlen64 : ∀ j ∈ allParties H'.l.task, j ≠ H'.l.party →
      (keyedKeys H' y.x (decsFold x3.line (y.x.ps.map (·.2))).1 j).length = 64 := by
    intro j hj hne
    refine lookup_getD_length _ j _ 64 ?_ fun hmem => hk64 j hj hne fun hm' => hmem ?_
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      simp [List.getElem_zipWith, keyedPairAt, xor64_length]
    · have hZf : (List.zipWith (fun (e : (MoulinMajority.Field G × Party G) × Bytes) k =>
          (e.1.2, keyedPairAt H' (keyedCtx H') e.1.2 e.2 k)) y.x.ps (decsFold x3.line (y.x.ps.map (·.2))).1).map
            Prod.fst = y.x.ps.map (·.1.2) := by
        apply List.ext_getElem (by simp [hl1])
        intro i h1 h2; simp [List.getElem_zipWith]
      show j ∈ (List.zipWith _ y.x.ps _).map Prod.fst
      rw [hZf, hps1]; exact hm'
  have hL : LinkIs { ({ x3 with line := (decsFold x3.line
      (ctsOf (bytes got.deref.val) (madePlaces H'.l.task x3.place.val).length)).2 } : link.Link) with keys := a }
      { H' with keys := keyedKeys H' y.x (decsFold x3.line (y.x.ps.map (·.2))).1 } .early := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hx3
    refine ⟨c1, c2, fun _ p j hpj hne hnz => ?_, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
    unfold partyOfPlace at hpj
    obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 hpj
    exact hblocks p hq hne hnz
  refine spec_mono (key_run_full (H := { H' with keys := keyedKeys H' y.x (decsFold x3.line (y.x.ps.map (·.2))).1 })
    f hL (by decide : Stage.early ≠ Stage.committed) hn1
    (fun _ j hj => hlen64 j (k1_partners_other H'.l.task H'.l.party (allParties_nodup ht) j hj).1
      (k1_partners_other H'.l.task H'.l.party (allParties_nodup ht) j hj).2)) ?_
  rintro x4 ⟨e1, e2, ek, -, e4⟩
  refine ⟨by rw [e1, ← hps2'], e2, ?_, fun j hj hne => hlen64 j hj hne, by rw [ek]; exact h2⟩
  have hL4 := e4 (by simp [hbare])
  refine k1_linkIs_congr hL4 rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl
  simp [tailOf, keyedKeys, keyedRuns_keys]
end Refine.MoulinMajorityFull
