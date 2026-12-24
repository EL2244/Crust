import Refine.MoulinMajorityFull.Proof.LinkFormGives
open Common _root_.Rust MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable {G : Setup}

structure EntryFacts (H : Here G) (step : Step) : Prop where
  (nonce : Field.nonces ∈ (H.staged step).l.fields → H.l.nonce.length = 64)
  (caps : ∀ by' to', Field.ciphertexts by' to' ∈ (H.staged step).l.fields → H.l.party ∈ by' →
    ∀ j ∈ to'.erase H.l.party, (H.sent j).1.length = 1568)
  (seeds : ∀ by', Field.octets by' ∈ (H.staged step).l.fields → H.l.party ∈ by' → H.l.n = 0 →
    H.seeds.length = H.l.task.candidates)
  (audited : ∀ by', Field.octets by' ∈ (H.staged step).l.fields → H.l.party ∈ by' → 2 ≤ H.l.n →
    H.l.audited.card = H.l.task.audits ∧ ∀ c ∈ H.l.audited, (H.seeds.getD c []).length = 64)

private def someLine : Line := { past := [], host := none }

private theorem length_read (u : MoulinMajority.Stream) (a n : ℕ) : (u.read a n).length = n := by simp [Stream.read]

theorem entry_length (X : Tables) (H : Here G) (b : Message G) (f : MoulinMajority.Field G) (hj : H.l.party ∈ f.senders H.l.task)
    (hnonce : f = .nonces → H.l.nonce.length = 64)
    (hcaps : ∀ by' to', f = .ciphertexts by' to' → ∀ j ∈ to'.erase H.l.party, (H.sent j).1.length = 1568)
    (hseeds : ∀ by', f = .octets by' → H.l.n = 0 → H.seeds.length = H.l.task.candidates)
    (haud : ∀ by', f = .octets by' → 2 ≤ H.l.n →
      H.l.audited.card = H.l.task.audits ∧ ∀ c ∈ H.l.audited, (H.seeds.getD c []).length = 64)
    {y : Bytes} (hy : Yields X (H.entry b f) y) : y.length = entrySize H.l H.l.party f := by
  have same {z : Bytes} (hz : Yields X (H.entry b f) z) : y = z := Yields.unique X someLine hy hz
  have pl : ∀ (f : Form) v, (MoulinMajority.pack f v).length = f.size := Byte.pack_length
  have hj' : ¬ H.l.party ∉ f.senders H.l.task := not_not.2 hj
  cases f with
  | nonces =>
    rw [same (gives_pure X H.l.nonce)]
    simp [entrySize, sentForm, hj', sizeOf', tagCount, Form.size, hnonce rfl]
  | ciphertexts by' to' =>
    rw [same (gives_pure X _)]
    have e : ∀ j ∈ (Field.ciphertexts by' to' : MoulinMajority.Field G).targets H.l.task H.l.party, ((H.sent j).1).length = 1568 :=
      fun j hj => hcaps by' to' rfl j (by simpa [Field.targets] using hj)
    simp only [entrySize, List.length_flatMap, List.map_congr_left e, List.map_const', List.sum_replicate, smul_eq_mul]
    ring
  | deal d =>
    rw [same (gives_pure X _)]
    simp only [entrySize, List.length_flatMap, pl, sentForm, if_neg hj', tagCount]
    simp [sizeOf', Field.piece, List.sum_replicate]
  | sum by' x =>
    rw [same (gives_pure X _)]
    simp [entrySize, sentForm, hj', tagCount, sizeOf', pl]
  | toCoordinator by' x =>
    rw [same (gives_pure X _)]
    simp [entrySize, sentForm, hj', tagCount, sizeOf', pl]
  | list x =>
    rw [same (gives_pure X _)]
    simp [entrySize, sentForm, hj', tagCount, sizeOf', pl, Field.targets]
  | echo w by' to' x more =>
    rw [same (gives_pure X _)]
    simp only [entrySize, tagCount, pl]
    unfold sentForm
    rw [if_neg hj']
    simp [sizeOf', Field.entry, Form.size]
    omega
  | batched w x =>
    rw [same (gives_pure X _)]
    simp [entrySize, sentForm, hj', tagCount, sizeOf', pl, Field.targets, Form.size]
    omega
  | word n => simp [Field.senders] at hj
  | image n => simp [Field.senders] at hj
  | clear n => simp [Field.senders] at hj
  | packed n =>
    rw [same (gives_pure X _)]
    simp only [entrySize, tagCount, sentForm, if_neg hj', List.length_flatMap, pl, sizeOf', List.map_map]
    unfold packing
    split <;> simp [Function.comp_def]
  | octets by' =>
    rcases hn : H.l.n with _ | _ | n
    ·
      have hz : Yields X (H.entry b (.octets by')) ((H.seeds.zipIdx.map fun p =>
          (X.call (.g (label "seed") (encode (p.1 :: [H.l.nonce, MoulinMajority.le 2 (H.l.task.number H.l.party), MoulinMajority.le 2 p.2])))).read 0 192).flatten) := by
        unfold Here.entry; rw [hn]
        exact gives_map X (gives_mapM X _ fun p _ => by obtain ⟨a, c⟩ := p; exact gives_map X (gives_fn X _) _) _
      rw [same hz]
      have hs := hseeds by' rfl hn
      simp [List.length_flatten, Function.comp_def, length_read, entrySize, sentForm, hj', hn, tagCount,
        sizeOf', Form.size, List.sum_replicate, hs]
    ·
      have hz : Yields X (H.entry b (.octets by')) (((H.l.task.partners H.l.party).map fun j =>
          (X.call (.g (label "key") (encode (H.runs j :: H.l.sid :: (H.l.ends j).map (MoulinMajority.le 2 ∘ H.l.task.number))))).read 0 192).flatten) := by
        unfold Here.entry; rw [hn]
        exact gives_map X (gives_mapM X _ fun j _ => gives_map X (gives_fn X _) _) _
      rw [same hz]
      simp [List.length_flatten, Function.comp_def, length_read, entrySize, sentForm, hj', hn, tagCount,
        sizeOf', Form.size]
    ·
      have hz : Yields X (H.entry b (.octets by')) ((H.l.audited.sort (· ≤ ·)).flatMap fun c => H.seeds.getD c []) := by
        unfold Here.entry; rw [hn]; exact gives_pure X _
      rw [same hz]
      obtain ⟨hc, h64⟩ := haud by' rfl (by omega)
      have e : ∀ c ∈ H.l.audited.sort (· ≤ ·), (H.seeds.getD c []).length = 64 := fun c hc' =>
        h64 c ((Finset.mem_sort _).1 hc')
      simp only [List.length_flatMap, List.map_congr_left e, List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]
      simp [entrySize, sentForm, hj', hn, tagCount, sizeOf', Form.size, hc, List.sum_replicate]

theorem round_of_formed (X : Tables) {H : Here G} {step : Step} {b : Message G} {echo : Finset (Party G)}
    {lists spread : Bool} {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hfields : ∃ kept, List.Forall₂ (FieldIs H.l.task H.l.n kept) fs.val (H.staged step).l.fields)
    (hlength : dt.val.length = fs.val.length)
    (hsent : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X ((H.staged step).entry b f) (bytes (dt.val[i]'(hlength ▸ hi)).val))
    (hfacts : EntryFacts H step)
    (htags : ∀ (i : ℕ) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task → 0 < tagCount H.l.task H.l.party f →
      H.bare = false → H.l.n ≠ 0 ∧ ∀ j ∈ f.targets H.l.task H.l.party, (H.keys j).length = 64)
    (hrows : ∀ (cr : quorum.Quorum) i (hi : i < fs.val.length) w xf, (H.staged step).l.fields[i]? = some (.batched w xf) →
      H.l.party ∈ (Field.batched w xf : MoulinMajority.Field G).senders H.l.task → H.bare = false → QuorumIs cr H.l.task →
      SpreadRows (fs.val[i]) cr (dt.val[i]'(hlength ▸ hi)) H.l.task fun j => MoulinMajority.pack ((Field.batched w xf : MoulinMajority.Field G).piece H.l.task).1 (b.entry j))
    (hnamed : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → (f matches .echo .. | .batched ..) →
      bytes (fs.val[i]).named.val = (H.staged step).l.picks) :
    Round X fs dt H b echo lists spread step := by
  refine ⟨hfields, hlength, hsent, fun i hi f hf hs => ?_, htags, hrows, hnamed⟩
  have hmem : f ∈ (H.staged step).l.fields := List.mem_of_getElem? hf
  have e := entry_length X (H.staged step) b f hs
    (fun h => hfacts.nonce (h ▸ hmem))
    (fun by' to' h => by subst h; exact hfacts.caps by' to' hmem (by simpa [Field.senders] using hs))
    (fun by' h => by subst h; exact hfacts.seeds by' hmem (by simpa [Field.senders] using hs))
    (fun by' h => by subst h; exact hfacts.audited by' hmem (by simpa [Field.senders] using hs))
    (hsent i hi f hf hs)
  have seat : (H.staged step).l.party = H.l.party := rfl
  rw [seat] at e
  simpa [bytes] using e
end Refine.MoulinMajorityFull
