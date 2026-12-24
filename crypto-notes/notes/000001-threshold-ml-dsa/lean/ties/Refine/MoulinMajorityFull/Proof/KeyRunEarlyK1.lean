import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.KeyShareCommittee
import Refine.MoulinMajorityFull.Proof.ReshareStages
import Refine.MoulinMajorityFull.Proof.StartOpen
open Common _root_.Rust MoulinMajority
open moulin_majority_full.key_share moulin_majority_full.quorum moulin_majority_full.rounds
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem key_first_spec : key.first ⦃ v => ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 →
    List.Forall₂ (FieldIs t n kept) v.val [.nonces, .ciphertexts t.partyList t.partyList] ⦄ := by
  unfold key.first
  refine spec_bind (rounds_nonces_spec (G := G)) fun f hf => ?_
  refine spec_bind (vector_bytes_spec _) fun v hv => ?_
  refine spec_bind (field_new_spec _ _) fun f1 ⟨k, nm, e, oe, fr, tt⟩ => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  intro t n kept hk
  show List.Forall₂ _ [f, f1] _
  refine .cons (hf t n kept) (.cons ?_ .nil)
  refine ⟨by rw [fr]; rfl, fun _ => by rw [fr, tt]; simp [routeFrom, routeTo], ?_, ?_, oe, by rw [tt]; rfl, hk⟩
  · simpa [routeKind] using k
  · exact ⟨v, by simpa using e, by simpa [CIPHERTEXT] using hv⟩

omit X in
theorem key_first_from : key.first ⦃ v => ∀ c ∈ v.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New ⦄ := by
  unfold key.first rounds.nonces
  step*
  refine spec_bind (field_new_spec _ _) fun a ⟨_, _, _, _, fr, _⟩ => ?_
  simp only [Std.lift, bind_tc_ok, spec_ok]
  intro c hc
  change c ∈ [_, _] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rw [f_post]; simp
  · rw [fr]; simp [routeFrom]

omit X in
theorem key_keys_spec (ok : G.Ok) {c : quorum.Quorum} {t : MoulinMajority.Task G} (ht : t.Ok) (hc : QuorumIs c t) (hs : Small t) (i : Party G)
    (d : Duty G) (hdk : d.keys = fun _ => []) :
    (do
      let i1 ← Quorum.len c
      let i2 ← link.PAIR_KEY * i1
      let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
      secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe U8.Insts.ZeroizeDefaultIsZeroes) v) ⦃ keys =>
      (bytes keys.val).length = 64 * (allParties t).length ∧ ∀ p j, partyOfPlace t p = some j → j ≠ i → d.keys j ≠ [] →
        blockAt 64 p (bytes keys.val) = d.keys j ⦄ := by
  have hP : link.PAIR_KEY.val = 64 := by unfold link.PAIR_KEY; simp
  have hlen := allParties_length_le ok ht
  simp only [allParties, List.length_append] at hlen
  step*
  refine ⟨?_, fun p j _ _ hne => absurd (by rw [hdk]) hne⟩
  simp_all [bytes, allParties]

omit X in
theorem key_hosts (roster : Committee) {d : Duty G} {t : MoulinMajority.Task G} (hr : bytes roster.val = d.committee)
    (hfits : CommitteeFits d.committee) (hkey : ∀ i, d.hostKey i = hostAt d.committee (G.point i - 1))
    (hpt : ∀ j ∈ allParties t, 1 ≤ G.point j ∧ G.point j ≤ committeeSize d.committee) (seat : Party G) (place : ℕ) :
    ∀ q, q < (allParties t).length → q ≠ place → ∀ s : U8, s.val = G.point ((allParties t).getD q seat) →
      Committee.key (if t.partyList.length ≤ q then (Array.repeat 2#usize roster).val[1]!
        else (Array.repeat 2#usize roster).val[0]!) s ⦃ k => bytes k.val = d.hostKey ((allParties t).getD q seat) ⦄ := by
  intro q hq _ s hs
  have hget : (allParties t).getD q seat = (allParties t)[q] := List.getD_eq_getElem _ _ hq
  rw [hget] at hs ⊢
  obtain ⟨h1, h2⟩ := hpt _ (List.getElem_mem hq)
  have hro : (if t.partyList.length ≤ q then (Array.repeat 2#usize roster).val[1]! else (Array.repeat 2#usize roster).val[0]!) = roster := by
    split_ifs <;> rfl
  rw [hro]
  refine spec_mono (committee_key_spec (by rw [hr]; exact hfits) s (by rw [hs]; exact h1) (by rw [hs, hr]; exact h2))
    fun k hk => ?_
  rw [hk, hkey, hr, hs]

theorem key_ctx {H : Here G} {task1 : task.Task} {roster : Committee} {d : Duty G} {a1 : Std.Array U8 64#usize}
    (hnew : H.l.task.receivers = ∅) (hparts : H.l.parts = (asked task1).parts) (hr : bytes roster.val = d.committee)
    (hnamed : bytes task1.committee.val = X.hashed "cohort" [d.committee]) (ha1 : bytes a1.val = X.hashed "cohort" [bytes roster.val]) :
    bytes a1.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else List.ofFn (X.hashOf "task" H.l.parts) := by
  rw [if_pos hnew, ha1, hr, ← hnamed, hparts]
  simp [Asked.parts, asked]

omit X in
theorem key_k64 {H : Here G} {ρ : ℕ} (hk : H.l.task = .keygen ρ) (htr : H.l.attempts = 0) (hn : H.l.n = 0)
    (hi : H.l.party ∈ H.l.task.parties) (d : Duty G) :
    ∀ j ∈ allParties H.l.task, j ≠ H.l.party → j ∉ targetsOf H → (d.keys j).length = 64 := by
  have hso : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hi
  have hnews : H.l.task.receiverList = [] := by rw [hk]; simp [Task.receiverList, Task.receivers]
  have hF : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.partyList] := by
    rw [Coordinator.Again.fields_of htr, hn, hk]; simp [Task.rounds]
  intro j hj hne hnt
  exfalso
  apply hnt
  unfold targetsOf
  rw [hF]
  have hjo : j ∈ H.l.task.partyList := by simpa [allParties, hnews] using hj
  simp [Field.senders, Field.targets, hso, hnews]
  exact (olds_nodup H.l.task).mem_erase_iff.2 ⟨hne, hjo⟩

theorem key_class (roster : Committee) {d : Duty G} {ρ : ℕ} (hr : bytes roster.val = d.committee) (hfits : CommitteeFits d.committee)
    (hlaid : Laid G ρ d.committee) :
    (do
      let i ← Committee.params roster
      let o ← params.named i
      core.option.Option.ok_or o End.NoRun) ⦃ r => ∃ cls, r = .Ok cls ∧ ClassReads cls (G.params ρ) ⦄ := by
  have h3 : d.committee.getD 2 0 = Fin.ofNat 256 (Up.most (G.params ρ) + 65) := by
    have e := congrArg (fun l => l.getD 2 0) hlaid.1
    have hl : 3 ≤ d.committee.length := by have := hlaid.2.1; omega
    have e2 : (d.committee.take 3).getD 2 0 = d.committee.getD 2 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [← e2]
    exact e.trans (by simp)
  have hc : committeeClass d.committee = Up.most (G.params ρ) := by
    unfold committeeClass
    rw [h3]
    cases G.params ρ <;> decide
  refine spec_bind (committee_class_spec (by rw [hr]; exact hfits)) fun c hcv => ?_
  rw [hr, hc] at hcv
  refine spec_bind (named_spec c) fun o ho => ?_
  rw [hcv] at ho
  cases e : G.params ρ
  · rw [e] at ho
    simp only [show Up.most Class.c32 = 32 by decide, if_true] at ho
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, classes_read⟩
  · exact absurd (hc.symm.trans hfits.cls) (by rw [e]; decide)

omit X in
theorem key_degree (hok : G.Ok) {c : quorum.Quorum} {ρ : ℕ} {dr : Bytes} (hc : QuorumIs c (Task.keygen ρ : MoulinMajority.Task G))
    (hlaid : Laid G ρ dr) {j : Party G} (hj : j ∈ G.members ρ) : c.f.val = (committeeThreshold dr - 1) / 2 := by
  have ht : G.threshold ρ ≤ 128 := by
    rcases (hok.2 ρ).2.2 with h | ⟨-, h, -⟩
    · rw [h] at hj; simp at hj
    · exact h.trans (card_on_le hok ρ)
  have h0 : dr.getD 0 0 = Fin.ofNat 256 (G.threshold ρ) := by
    have e := congrArg (fun l => l.getD 0 0) hlaid.1
    have e2 : (dr.take 3).getD 0 0 = dr.getD 0 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [← e2]
    exact e.trans (by simp)
  rw [hc.f, committeeThreshold, h0]
  simp [Task.f, Task.committee, Setup.f, Fin.ofNat, Nat.mod_eq_of_lt (show G.threshold ρ < 256 by omega)]

theorem mrel_k1 (ok : G.Ok) {ρ : ℕ} {j : Party G} {parts : List Bytes} {x1 : link.Link} {H1 : Here G}
    (hx1 : LinkIs x1 H1 .early) (hsh1 : ShortLine x1.line) (hK1 : K1Frame (Here.begin j (.keygen ρ) parts) H1)
    (hAG1 : ArcsGood H1) (hlf : LinkFits (Task.keygen ρ : MoulinMajority.Task G)) (htok : (Task.keygen ρ : MoulinMajority.Task G).Ok) :
    MRel .early false (.keygen ρ) j x1 H1 := by
  have et : H1.l.task = .keygen ρ := hK1.t
  have es : H1.l.party = j := hK1.party
  refine ⟨⟨hx1, by rw [hK1.n]; omega, hK1.bare, hsh1⟩, et, es, hK1.start, hlf, hAG1, fun _ f hf => ?_, ?_, hK1.attempts,
    ?_, fun _ i hi => ?_⟩
  · refine showArcs_of_named ok H1 f hf fun i hi => ?_
    have hne : i ≠ H1.l.party := fun e => by subst e; exact (dealers_nodup H1.l.task).not_mem_erase hi
    have hid : i ∈ H1.l.task.dealers := List.mem_of_mem_erase hi
    have hia : i ∈ allParties (Here.begin j (.keygen ρ) parts : Here G).l.task := by
      simp only [Here.begin, allParties]
      rw [et] at hid
      exact List.mem_append_left _ ((Finset.mem_sort _).2 (dealers_subset _ (List.mem_toFinset.2 hid)))
    exact hK1.named i hia (by show i ≠ j; rw [← es]; exact hne)
  · intro i hi
    exact hK1.runs i (by simpa [Here.begin, es] using hi)
  · rw [hK1.seeds]
    have hpl := reshare_partners_le ok htok j
    simp only [List.flatten_nil, List.nil_append, List.length_flatMap]
    rw [List.map_congr_left (g := fun _ => 64) (fun i hi => hK1.runs i (by simpa [Here.begin] using hi))]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    scalar_tac
  · obtain ⟨hne, hio⟩ := (olds_nodup _).mem_erase_iff.1 hi
    exact hK1.keys i (by simp [Here.begin, allParties]; exact Or.inl hio) (by show i ≠ j; exact hne)

end Refine.MoulinMajorityFull
