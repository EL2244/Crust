import Refine.MoulinMajorityFull.Proof.BatchCoordinatorCarried
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkFormed
import Refine.MoulinMajorityFull.Proof.LinkSendSpec
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.ReshareDeal
import MoulinMajority.Proof.PostPlan
open Common Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Check (Lands)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem lands_party_head (ok : G.Ok) {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) (hn : H.l.n ≠ 0)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {m : Outgoing G (PartyState G)}
    (hF : Round X.toTables fs dt H (m.body H.own) m.echo m.lists m.spread m.step)
    (hok : RoundOk H s (m.body H.own) m.echo m.lists m.spread m.step) (hfit : FormFits fs H m.step)
    (htf : TradeFits fs H s m.step) (hsh : ShortLine x.line) {T : Here G → Landing G → Here G}
    (htail : ∀ y H'', HeadFrame H H'' m.spread y → ((Here.takeTail X.K y).run H'').run = pure (.ok ((y.r, y.lst), T H'' y)))
    (hT : ∀ H'' y x', LinkIs x' H'' s → LinkIs x' (T H'' y) s) :
    Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs dt) m H x.line fun ld x' _ _ H' =>
      LinkIs x' H' s ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧
        ∃ y H'', SendOut fs ld H'' y ∧ HeadFrame H H'' m.spread y ∧ H' = T H'' y := by
  refine Check.lands_of_head (Q' := fun d x' y H'' => LinkIs x' H'' s ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧
    x'.keys = x.keys ∧ SendOut fs d H'' y ∧ HeadFrame H H'' m.spread y) ?_ ?_
  · simp only [partyRole]
    exact meets_weaken (Link.send_kept_spec ok hx hn ht hnp hs hF hok hfit htf hsh) (fun _ _ a => a)
      fun _ _ _ ⟨a, g, d, y, b, c, e, f, _, k⟩ => ⟨d, y, b, c, a, g, k.passed, k.keys, e, f⟩
  · rintro d x' y H'' ⟨hL, hS, hP, hK, hO, hH⟩
    exact ⟨T H'' y, T H'' y, htail y H'' hH, rfl, hT H'' y x' hL, hS, hP, hK, y, H'', hO, hH, rfl⟩

omit X in
theorem linkIs_tail {x : link.Link} {H : Here G} {s : Stage} (h : LinkIs x H s) (tk : ℕ) (nm : Party G → Option (PairStreams × PairStreams))
    (hd : Bool → Party G → Vals) (dt : ℕ → Pair) (wd : Vals) (p : List (Broadcast G)) :
    LinkIs x { H with l := { H.l with taken := tk }, streams := nm, received := hd, dither := dt, wide := wd, past := p } s :=
  ⟨h.group, h.place, h.keys, h.sid, h.digest, h.round, h.runs, h.erased, h.early, h.seeds, h.mode, h.showing⟩

omit X in
theorem reshare_deal_sent_le (gok : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ok : (Task.reshare S key ρ : MoulinMajority.Task G).Ok)
    (l : Link G) (hl : l.task = Task.reshare S key ρ) (j : Party G) (b : Bool) :
    sizeOf' (sentForm l j (.deal b)) ≤ 2 ^ 23 := by
  rw [sentForm_deal]
  split_ifs with hj
  · rw [← List.map_const', sizeOf'_const, hl]
    have hall := allParties_length_le gok ok
    have ht : (Field.targets (Task.reshare S key ρ : MoulinMajority.Task G) j (.deal b)).length ≤ 256 := by
      simp only [Field.targets]
      refine (List.length_filter_le _ _).trans (le_trans ?_ hall)
      cases b <;> simp [Task.holders, Task.dealers, allParties, Task.partyList, Task.receiverList, Task.parties, Task.receivers]
      all_goals (by_cases hρ : G.members ρ = ∅ <;> simp [hρ])
    have p1 := per_le ((Task.plan (Task.reshare S key ρ : MoulinMajority.Task G)).count (Task.reshare S key ρ) b).1 (Task.reshare S key ρ : MoulinMajority.Task G).width
    have p2 := per_le ((Task.plan (Task.reshare S key ρ : MoulinMajority.Task G)).count (Task.reshare S key ρ) b).2 (Task.reshare S key ρ : MoulinMajority.Task G).width
    have hs : (dealForm (Task.reshare S key ρ : MoulinMajority.Task G) b).size ≤ 2 ^ 15 := by
      simp only [dealForm, Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      simp only [Plan.count] at p1 p2 ⊢
      cases b <;> simp at p1 p2 ⊢ <;> omega
    calc _ ≤ 256 * ((dealForm (Task.reshare S key ρ : MoulinMajority.Task G) b).size + 0) := Nat.mul_le_mul_right _ ht
      _ ≤ 2 ^ 23 := by omega
  · simp [sizeOf']

omit X in
theorem reshare_per_le (gok : G.Ok) {t : MoulinMajority.Task G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ht : t.Ok)
    (hk : t = .reshare S key ρ) :
    ∀ b, ceilDiv (t.plan.count t b).1 t.width ≤ 2 ^ 21 ∧
      ceilDiv (t.plan.count t b).2 t.width ≤ 2 ^ 21 := by
  have hall := allParties_length_le gok ht
  have hw : t.width ≤ 256 := by
    unfold Task.width
    subst hk
    simp only [allParties, List.length_append, Task.dealers] at hall ⊢
    have : (Task.reshare S key ρ : MoulinMajority.Task G).partyList = S.sort (· ≤ ·) := rfl
    rw [this] at hall
    omega
  intro b
  have d1 := Nat.div_le_self ((t.plan.count t b).1 + t.width - 1) t.width
  have d2 := Nat.div_le_self ((t.plan.count t b).2 + t.width - 1) t.width
  simp only [ceilDiv] at d1 d2 ⊢
  subst hk
  cases b <;> simp only [Plan.count, Bool.false_eq_true, if_false, if_true] at d1 d2 ⊢ <;>
    constructor <;> omega

theorem deal_round_ok (gok : G.Ok) {x : link.Link} {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (hk : H.l.task = .reshare S key ρ) (hx : LinkIs x H .early) (hn : H.l.n = 1) (htries : H.l.attempts = 0)
    (ht : H.l.task.Ok) (hs : Small H.l.task) (hnp : NewPoints H.l.task) (f : LinkFits H.l.task)
    (hkeys : ∀ b, DealKeys H b) (hu : ∀ b, DealUnspent H b)
    (hruns : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (h64 : System.Platform.numBits = 64)
    {ds : dealt.Deals} (hd : DealsAre ds H.l.task)
    {own : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
      ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)))}
    {data : alloc.vec.Vec (alloc.vec.Vec U8)} (hsend : ds.send x = ok (own, data))
    {fs : alloc.vec.Vec wire.Field} (hfs : ds.fields x.quorum.val = ok fs) :
    Round X.toTables fs data H ((dealSent H.l.task H.l.party).body H.own) (dealSent H.l.task H.l.party).echo
      (dealSent H.l.task H.l.party).lists (dealSent H.l.task H.l.party).spread (dealSent H.l.task H.l.party).step ∧
    RoundOk H .early ((dealSent H.l.task H.l.party).body H.own) (dealSent H.l.task H.l.party).echo
      (dealSent H.l.task H.l.party).lists (dealSent H.l.task H.l.party).spread (dealSent H.l.task H.l.party).step ∧
    FormFits fs H (dealSent H.l.task H.l.party).step := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.deal false, .deal true] := by rw [Again.fields_of htries, hn, hk]; rfl
  obtain ⟨r, er, hlen, hdeal, hnon⟩ := spec_imp_exists (dealt_send_spec gok f hx (by decide) (by omega) ht hs hnp hd hkeys hu hruns
    (reshare_per_le gok ht hk) h64)
  rw [hsend] at er; simp only [Result.ok.injEq] at er; subst er
  obtain ⟨fs', ef, hfs'⟩ := spec_imp_exists (dealt_fields_spec gok ht hs hd hx.group H.l.n false)
  rw [hfs] at ef; simp only [Result.ok.injEq] at ef; subst ef
  have hfl : fs.val.length = 2 := by simpa using hfs'.length_eq
  have hdl : data.val.length = 2 := hlen
  have two : ∀ {i : ℕ} {g : MoulinMajority.Field G}, [Field.deal false, Field.deal true][i]? = some g →
      (i = 0 ∧ g = .deal false) ∨ (i = 1 ∧ g = .deal true) := by
    intro i g h
    rcases i with _ | _ | i <;> simp at h
    · exact .inl ⟨rfl, h.symm⟩
    · exact .inr ⟨rfl, h.symm⟩
  have hb : ((dealSent H.l.task H.l.party).body H.own) = dealBody H.l.task H.l.party H.own := rfl
  have hst : (dealSent H.l.task H.l.party).step = .other := rfl
  have hls : (dealSent H.l.task H.l.party).lists = false := rfl
  have hsp : (dealSent H.l.task H.l.party).spread = false := rfl
  rw [hb, hst, hls, hsp]
  refine ⟨?_, ?_, ?_⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF]; exact hfs'⟩ (by rw [hdl, hfl]) ?_ ?_ ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF]; exact hfs') rfl (by rw [hf0, hF]; simp [*]))
    · intro i hi g hg hsnd
      rw [hf0, hF] at hg
      rw [staged_entry]
      have hdl' : H.l.party ∈ H.l.task.dealers := by
        rcases two hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simpa [Field.senders] using hsnd
      obtain ⟨d0, d1⟩ := hdeal hdl' false, hdeal hdl' true
      rcases two hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [getElem!_pos, hdl] using d0.2.2.2.2
      · simpa [getElem!_pos, hdl] using d1.2.2.2.2
    · refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
    · intro i g hg _ htc
      rw [hf0, hF] at hg
      rcases two hg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [tagCount] at htc
    · intro cr i hi w xf hg
      rw [hf0, hF] at hg
      rcases two hg with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply; rw [hf0, hF]; rfl
    · rw [hf0, hF]; simp [Tagged]
    · rw [hf0, hF]; simp [Listed]
    · intro g hg htg; rw [hf0, hF] at hg; simp at hg; rcases hg with rfl | rfl <;> cases htg
    · unfold ListsPass; simp [sentRun]
    · simp [hk, Task.attempts]
  · have hall := allParties_length_le gok ht
    refine ⟨by scalar_tac, fun c hc => ?_, fun g hg => .inl fun s e => ?_, ?_⟩
    · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hc
      have := List.Forall₂.get hfs' hk' (by simpa [hfs'.length_eq] using hk')
      have e : fs.val[k].entry.val.length = 2 ∧ fs.val[k].other_entry = fs.val[k].entry := by
        rcases k with _ | _ | k
        · obtain ⟨-, -, -, h1, h2, -⟩ := this; exact ⟨by simpa [dealForm] using h1.length_eq, h2⟩
        · obtain ⟨-, -, -, h1, h2, -⟩ := this; exact ⟨by simpa [dealForm] using h1.length_eq, h2⟩
        · simp [hfl] at hk'
      rw [e.2, e.1]
      have : (allParties H.l.task).length * (2 + 2 + 33) ≤ 256 * 37 := Nat.mul_le_mul_right _ hall
      scalar_tac
    · rw [hf0, hF] at hg; simp at hg; rcases hg with rfl | rfl <;> cases e
    · rw [hf0, hF]
      have a : ∀ b, (if H.l.party ∈ (Field.deal b : MoulinMajority.Field G).senders H.l.task then entrySize H.l H.l.party (.deal b) +
          32 * tagCount H.l.task H.l.party (.deal b) else 0) ≤ 2 ^ 23 := fun b => by
        split_ifs
        · have := reshare_deal_sent_le gok (hk ▸ ht) H.l hk H.l.party b
          simp only [entrySize, tagCount]; omega
        · omega
      have a0 := a false
      have a1 := a true
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      scalar_tac

theorem commit_round_ok (gok : G.Ok) {H : Here G} {s : Stage} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (hk : H.l.task = .reshare S key ρ) (hn : H.l.n = 2) (htries : H.l.attempts = 0) (hsh : s ≠ .shows) (ht : H.l.task.Ok)
    (hseat : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList)
    (htags : H.bare = false → ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, (H.keys j).length = 64)
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 → FieldIs t n kept c (.echo "dealt" (t.partyList ++ t.receiverList) (t.partyList ++ t.receiverList))) :
    Round X.toTables fs (vecOne (alloc.vec.Vec.new U8)) H ((commitSent H.l.task).body H.own) (commitSent H.l.task).echo
      (commitSent H.l.task).lists (commitSent H.l.task).spread (commitSent H.l.task).step ∧
    RoundOk H s ((commitSent H.l.task).body H.own) (commitSent H.l.task).echo
      (commitSent H.l.task).lists (commitSent H.l.task).spread (commitSent H.l.task).step ∧
    FormFits fs H (commitSent H.l.task).step := by
  have hf0 : (H.staged .commit).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.echo "dealt" (H.l.task.partyList ++ H.l.task.receiverList) (H.l.task.partyList ++ H.l.task.receiverList)] := by
    rw [Again.fields_of htries, hn, hk]; rfl
  have hst : (commitSent H.l.task).step = .commit := rfl
  have hls : (commitSent H.l.task).lists = false := rfl
  have hsp : (commitSent H.l.task).spread = false := rfl
  have hec : (commitSent H.l.task).echo = H.l.task.parties ∪ H.l.task.receivers := rfl
  rw [hst, hls, hsp, hec]
  replace hc := fun kept => hc H.l.task H.l.n kept (by rw [hk]; rfl)
  set A := H.l.task.partyList ++ H.l.task.receiverList with hA
  have one : ∀ {i : ℕ} {g : MoulinMajority.Field G}, [Field.echo "dealt" A A][i]? = some g → i = 0 ∧ g = .echo "dealt" A A := by
    intro i g h
    rcases i with _ | i <;> simp at h
    exact ⟨rfl, h.symm⟩
  have hent : (H.entry ((commitSent H.l.task).body H.own) (.echo "dealt" A A)) = pure [] := by
    simp [Here.entry, Field.entry, MoulinMajority.pack]
  refine ⟨?_, ?_, ?_⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by rw [hfs]; rfl) ?_ ?_ ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl (by rw [hf0, hF]; simp))
    · intro i hi g hg _
      rw [hf0, hF] at hg
      obtain ⟨rfl, rfl⟩ := one hg
      rw [staged_entry, hent]
      have hv : (vecOne (alloc.vec.Vec.new U8)).val = [alloc.vec.Vec.new U8] := rfl
      have e : Rust.bytes ((vecOne (alloc.vec.Vec.new U8)).val[0]'(by rw [hv]; simp)).val = [] := by
        simp only [hv, List.getElem_cons_zero]; rfl
      rw [e]
      exact gives_pure (X := X.toTables) _
    · refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
    · intro i g hg hs' _ hb
      rw [hf0, hF] at hg
      obtain ⟨rfl, rfl⟩ := one hg
      refine ⟨by omega, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      exact htags hb j hj
    · intro cr i hi w xf hg
      rw [hf0, hF] at hg
      obtain ⟨-, h⟩ := one hg
      cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply; rw [hf0, hF]; simp [hseat]
    · rw [hf0, hF]; exact (List.length_filter_le _ _).trans (by simp)
    · rw [hf0, hF]; exact (List.length_filter_le _ _).trans (by simp)
    · intro g hg _ j hj _
      rw [hf0, hF] at hg
      simp at hg; subst hg
      simp only [Field.senders] at hj
      simpa [Task.partyList, Task.receiverList, Finset.mem_union, List.mem_append, hA] using hj
    · unfold ListsPass; simp [sentRun]
    · simp [hk, Task.attempts, hsh]
  · have hall := allParties_length_le gok ht
    have hlenA : A.length ≤ 256 := by simpa [allParties, hA] using hall
    refine ⟨by scalar_tac, fun c' hc' => ?_, fun g hg => .inl fun s' e => ?_, ?_⟩
    · rw [hfs, List.mem_singleton] at hc'
      rw [hc']
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      have l1 : c.entry.val.length = 0 := by simpa using h1.length_eq
      have l2 : c.other_entry.val.length = 0 := by simpa using h2.length_eq
      rw [l1, l2]
      have : (allParties H.l.task).length * (0 + 0 + 33) ≤ 256 * 33 := Nat.mul_le_mul_right _ hall
      scalar_tac
    · rw [hf0, hF] at hg; simp at hg; subst hg; cases e
    · rw [hf0, hF]
      have ht' : (Field.targets H.l.task H.l.party (.echo "dealt" A A : MoulinMajority.Field G)).length ≤ 256 := by
        simp only [Field.targets]; exact (List.length_erase_le).trans hlenA
      have e : entrySize H.l H.l.party (.echo "dealt" A A : MoulinMajority.Field G) = 0 := by
        simp [entrySize, sentForm, sizeOf', Form.size, Field.entry, tagCount]
        split_ifs <;> simp [List.sum_replicate, Nat.mul_comm]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size, e, tagCount]
      split_ifs <;> scalar_tac

end Refine.MoulinMajorityFull
