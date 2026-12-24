import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.LinkK1
import Refine.MoulinMajorityFull.Proof.ReshareTrade
import MoulinMajority.Proof.PostPut
open Common Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem round1_ok (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0) (hn : H.l.n = 0)
    {cs : List (MoulinMajority.Field G)} (hcs : ∀ f ∈ cs, ∃ a b, f = .ciphertexts a b ∧ b.length ≤ 256) (hlen : cs.length ≤ 2)
    (hfl : H.l.task.rounds.getD 0 [] = .nonces :: cs) {fields : alloc.vec.Vec wire.Field}
    (hfields : ∃ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fields.val (.nonces :: cs)) :
    RoundOk H .early ({} : Message G) ∅ false false .other ∧ FormFits fields H .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = .nonces :: cs := by rw [Again.fields_of htr, hn, hfl]
  have hnot : ∀ f ∈ cs, ¬ (Tagged f = true) ∧ Listed f = false ∧ (∀ s, f ≠ .octets s) := by
    intro f hf
    obtain ⟨a, b, rfl, -⟩ := hcs f hf
    refine ⟨by simp [Tagged], by simp [Listed], fun s h => by simp at h⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold HasReply
    rw [hf0, hF]
    simp only [List.any_cons, Bool.false_or]
    exact List.any_eq_false.2 fun f hf => by obtain ⟨a, b, rfl, -⟩ := hcs f hf; simp
  · rw [hf0, hF]
    have : (cs.filter Tagged) = [] := List.filter_eq_nil_iff.2 fun f hf => (hnot f hf).1
    simp [Tagged, this]
  · rw [hf0, hF]
    have : (cs.filter fun f => Listed f && decide (H.l.party ∈ f.senders H.l.task)) = [] :=
      List.filter_eq_nil_iff.2 fun f hf => by simp [(hnot f hf).2.1]
    simp only [List.filter_cons, this]
    split <;> simp
  · intro f hf htag
    rw [hf0, hF] at hf
    rcases List.mem_cons.1 hf with rfl | hf
    · simp [Tagged] at htag
    · exact absurd htag (hnot f hf).1
  · exact listsPass_of X.toTables H _ _ _ _ _ fun h _ => absurd h (by simp)
  · simp [htt]
  · obtain ⟨kept, hk⟩ := hfields
    have hall := allParties_length_le hok ht
    have hone : ∀ c f, f ∈ Field.nonces :: cs → FieldIs H.l.task 0 kept c f →
        c.entry.val.length = 1 ∧ c.other_entry = c.entry := by
      intro c f hf hc
      rcases List.mem_cons.1 hf with rfl | hf
      · obtain ⟨-, -, -, ⟨v, e, -⟩, ho⟩ := hc
        exact ⟨by rw [e]; rfl, ho⟩
      · obtain ⟨a, b, rfl, -⟩ := hcs f hf
        obtain ⟨-, -, -, ⟨v, e, -⟩, ho, -⟩ := hc
        exact ⟨by rw [e]; rfl, ho⟩
    have hlen1 : ∀ c ∈ fields.val, c.entry.val.length = 1 ∧ c.other_entry.val.length = 1 := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < (Field.nonces :: cs).length := by rw [← hk.length_eq]; exact hi
      obtain ⟨h1, h2⟩ := hone _ _ (List.getElem_mem hi') (hk.get hi hi')
      simp only [List.get_eq_getElem] at h1 h2
      exact ⟨h1, by rw [h2]; exact h1⟩
    have hterm : ∀ f ∈ cs, (if H.l.party ∈ f.senders H.l.task then
        entrySize H.l H.l.party f + 32 * tagCount H.l.task H.l.party f else 0) ≤ 1568 * 256 := by
      intro f hf
      obtain ⟨a, b, rfl, hb⟩ := hcs f hf
      split
      · simp only [entrySize, tagCount, Field.targets, Nat.mul_zero, Nat.add_zero]
        have := List.length_erase_le (l := b) (a := H.l.party)
        omega
      · omega
    have hsum := List.sum_le_card_nsmul (cs.map fun f => if H.l.party ∈ f.senders H.l.task then
        entrySize H.l H.l.party f + 32 * tagCount H.l.task H.l.party f else 0) (1568 * 256) (by
      intro y hy
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy
      exact hterm f hf)
    have hnon : (if H.l.party ∈ (Field.nonces : MoulinMajority.Field G).senders H.l.task then
        entrySize H.l H.l.party (.nonces : MoulinMajority.Field G) + 32 * tagCount H.l.task H.l.party .nonces else 0) ≤ 64 := by
      split
      · rename_i h
        simp [entrySize, tagCount, ByteBlame.sentForm, h, sizeOf', Form.size]
      · omega
    refine ⟨by scalar_tac, fun c hc => ?_, fun f _ => .inl fun s h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hlen1 c hc
      rw [h1, h2]
      have : (allParties H.l.task).length * (1 + 1 + 33) ≤ 256 * 35 := Nat.mul_le_mul hall le_rfl
      scalar_tac
    · rw [hf0, hF] at *
      rename_i hf
      rcases List.mem_cons.1 hf with h' | h'
      · rw [h] at h'; cases h'
      · exact (hnot f h').2.2 s h
    · rw [hf0, hF]
      simp only [List.map_cons, List.sum_cons, staged_size]
      simp only [List.length_map, smul_eq_mul] at hsum
      have : cs.length * (1568 * 256) ≤ 2 * (1568 * 256) := Nat.mul_le_mul_right _ hlen
      scalar_tac

omit X in
theorem tradeFits_first (hok : G.Ok) {H : Here G} (ht : H.l.task.Ok) (htr : H.l.attempts = 0) (htt : H.l.task.attempts = 0)
    (hn : H.l.n = 0) {cs : List (MoulinMajority.Field G)} (hcs : ∀ f ∈ cs, ∃ a b, f = .ciphertexts a b ∧ a.length ≤ 256 ∧ b.length ≤ 256)
    (hlen : cs.length ≤ 2) (hfl : H.l.task.rounds.getD 0 [] = .nonces :: cs) {fields : alloc.vec.Vec wire.Field}
    (hfrom : ∀ c ∈ fields.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New) (hne : fields.val ≠ [])
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max) :
    TradeFits fields H .early .other := by
  have hbig := Code.usize_big
  have hall := allParties_length_le hok ht
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = .nonces :: cs := by rw [Again.fields_of htr, hn, hfl]
  have hnt : ∀ f ∈ Field.nonces :: cs, Tagged f = false := by
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · rfl
    · obtain ⟨a, b, rfl, -⟩ := hcs f hf; rfl
  have hcom : (H.l.fields).flatMap (·.common H.l.task) = (allParties H.l.task).map fun _ => (([] : Form), 64) := by
    rw [hF, List.flatMap_cons]
    have : cs.flatMap (·.common H.l.task) = [] := List.flatMap_eq_nil_iff.2 fun f hf => by
      obtain ⟨a, b, rfl, -⟩ := hcs f hf; rfl
    rw [this, List.append_nil]
    simp [Field.common, allParties]
  have hpf : ∀ f ∈ Field.nonces :: cs, ∃ n y, privateForms H.l.task H.l.party f = (List.range n).map (fun _ => y) ∧
      n ≤ 256 ∧ y.1 = [] ∧ y.2 ≤ 1568 := by
    intro f hf
    refine ⟨(f.sources H.l.task H.l.party).length, f.piece H.l.task, ?_, ?_, ?_, ?_⟩
    · have pl : ∀ j, f.pieceAt H.l.task j = f.piece H.l.task := fun j => by
        rcases List.mem_cons.1 hf with rfl | hf
        · rfl
        · obtain ⟨a, b, rfl, -⟩ := hcs f hf; rfl
      simp only [← sources_pieceAt, pl]
      exact List.ext_getElem (by simp) fun k h1 h2 => by simp
    · rcases List.mem_cons.1 hf with rfl | hf
      · simp [Field.sources, Field.targets]
      · obtain ⟨a, b, rfl, ha, -⟩ := hcs f hf
        exact (List.length_filter_le _ _).trans (by simpa [Field.senders] using ha)
    · rcases List.mem_cons.1 hf with rfl | hf
      · rfl
      · obtain ⟨a, b, rfl, -⟩ := hcs f hf; rfl
    · rcases List.mem_cons.1 hf with rfl | hf
      · simp [Field.piece]
      · obtain ⟨a, b, rfl, -⟩ := hcs f hf; simp [Field.piece]
  have hpriv : ∀ L : List (MoulinMajority.Field G), (∀ f ∈ L, f ∈ Field.nonces :: cs) →
      Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) L) ≤ 256 * L.length ∧
        sizeOf' (formsOf (privateForms H.l.task H.l.party) L) ≤ (256 * 1568) * L.length := by
    intro L
    induction L with
    | nil => intro _; simp [formsOf, Loops.piecesCount, sizeOf']
    | cons a L ih =>
      intro hL
      obtain ⟨n, y, e, hn', hy1, hy2⟩ := hpf a (hL a (by simp))
      obtain ⟨i1, i2⟩ := ih (fun f hf => hL f (by simp [hf]))
      have h1 : Loops.piecesCount (privateForms H.l.task H.l.party a) ≤ 256 := by
        rw [e, piecesCount_const, hy1]; simp; omega
      have h2 : sizeOf' (privateForms H.l.task H.l.party a) ≤ 256 * 1568 := by
        rw [e, sizeOf'_const, hy1]; simp [Form.size]; exact Nat.mul_le_mul (by simpa using hn') hy2
      simp only [formsOf, List.flatMap_cons, List.length_cons] at i1 i2 ⊢
      simp only [Loops.piecesCount, sizeOf', List.map_append, List.sum_append] at i1 i2 h1 h2 ⊢
      constructor <;> nlinarith
  have hrep : ∀ bare : Bool, ∀ f ∈ replyFieldsOf bare (Field.nonces :: cs), f ∈ Field.nonces :: cs := by
    intro bare f hf
    cases bare
    · simp only [replyFieldsOf, Bool.false_eq_true, if_false] at hf; exact hf
    · simp only [replyFieldsOf, if_true] at hf; exact (List.mem_filter.1 hf).1
  have hrepl : ∀ bare : Bool, (replyFieldsOf bare (Field.nonces :: cs)).length ≤ 3 := by
    intro bare
    cases bare
    · simp [replyFieldsOf]; omega
    · refine (List.length_filter_le _ _).trans ?_; simp; omega
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  refine { fromParty := ⟨c, hc, by rcases hfrom c hc with h | h | h <;> simp [h]⟩,
           newRounders := fun _ c' hc' => by rcases hfrom c' hc' with h | h | h <;> simp [h],
           pieces := fun bare => ⟨?_, ?_⟩, forms := fun bare => ⟨?_, ?_⟩, shows := hshow,
           runs := fun h => by simp at h, first := ?_, sorted := fun h => absurd htt h,
           keys := fun _ f hf htag => ?_, tagN := fun f hf htag => ?_ }
  · rw [hf0, hcom, piecesCount_const]; simp; omega
  · rw [hf0, hF]; have := (hpriv _ (hrep bare)).1; have := hrepl bare; omega
  · rw [hf0]; simp only [formsOf]; rw [hcom, sizeOf'_const]; simp [Form.size]; omega
  · rw [hf0, hF]; have := (hpriv _ (hrep bare)).2; have := hrepl bare; omega
  · intro i f hf htag
    rw [hf0, hF] at hf
    exact absurd htag (by rw [hnt f (List.mem_of_getElem? hf)]; simp)
  · rw [hf0, hF] at hf; exact absurd htag (by rw [hnt f hf]; simp)
  · rw [hf0, hF] at hf; exact absurd htag (by rw [hnt f hf]; simp)

theorem k1_start (ok : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (hn : H.l.n = 0)
    (hb : H.bare = false) (hk : (∃ ρ, H.l.task = .keygen ρ) ∨ (∃ S key ρ, H.l.task = .reshare S key ρ)) (htr : H.l.attempts = 0)
    (htt : H.l.task.attempts = 0) (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task)
    (hkem : ∀ y, X.valid y = decide (X.K.key y)) (hct : ∀ y : Bytes, y.length = 1568 → X.K.ct y)
    (henc : ∀ key c, (X.K.enc key c).1.length = 1568) (hbig : 1568 * (allParties H.l.task).length ≤ 2 ^ 25)
    (hout : x.line.out = none) (hhostl : x.line.host.isSome)
    (task : task.Task) (rosters : Std.Array key_share.Committee 2#usize) (context : Std.Array U8 64#usize)
    (fields : alloc.vec.Vec wire.Field) (keys : secret.Secret (alloc.vec.Vec U8)) (d : Duty G)
    (hhost : ∀ q, q < (allParties H.l.task).length → q ≠ x.place.val → ∀ s : U8,
      s.val = G.point ((allParties H.l.task).getD q H.l.party) →
      key_share.Committee.key (if H.l.task.partyList.length ≤ q then rosters.val[1]! else rosters.val[0]!) s
        ⦃ k => bytes k.val = d.hostKey ((allParties H.l.task).getD q H.l.party) ⦄)
    (hkeys : (bytes keys.val).length = 64 * (allParties H.l.task).length ∧ ∀ p j, partyOfPlace H.l.task p = some j → j ≠ H.l.party →
      d.keys j ≠ [] → blockAt 64 p (bytes keys.val) = d.keys j)
    (hk64 : ∀ j ∈ allParties H.l.task, j ≠ H.l.party → j ∉ targetsOf H → (d.keys j).length = 64)
    (hctx : bytes context.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else List.ofFn (X.hashOf "task" H.l.parts))
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    {cs : List (MoulinMajority.Field G)} (hcs : ∀ f ∈ cs, ∃ a b, f = .ciphertexts a b ∧ a.length ≤ 256 ∧ b.length ≤ 256) (hlen : cs.length ≤ 2)
    (hfl : H.l.task.rounds.getD 0 [] = .nonces :: cs)
    (hfields : ∃ kept, List.Forall₂ (FieldIs H.l.task 0 kept) fields.val (.nonces :: cs))
    (hfrom : ∀ c ∈ fields.val, c.from = .Old ∨ c.from = .All ∨ c.from = .New)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hshort : ShortLine x.line)
    (hruns : ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes x.run_keys.val) = H.runs j) (hstart : H.l.start = 0) :
    Meets X.toTables (·.line) endKind (moulin_majority_full.key.kem_exchange.exchange_keys x task (rosters, context) fields keys)
      (StateT.run (setup X.K d *> Here.send X.K ({} : Message G) ∅ false false .other) H) x.line
      (fun t x' v => t = .Ok () ∧ LinkIs x' v.2 .early ∧ ShortLine x'.line ∧ x'.passed = x.passed ∧
        (bytes x'.keys.val.val).length = 64 * (allParties H.l.task).length ∧ K1Frame H v.2 ∧ ∃ y, v.1 = Last.done y) := by
  obtain ⟨hok, hfit⟩ := round1_ok ok ht htr htt hn (cs := cs) (fun f hf => let ⟨a, b, e, _, hb'⟩ := hcs f hf; ⟨a, b, e, hb'⟩)
    hlen hfl hfields
  have hne : fields.val ≠ [] := by
    obtain ⟨_, h⟩ := hfields; intro e; rw [e] at h; cases h
  have htf := tradeFits_first ok ht htr htt hn hcs hlen hfl hfrom hne hshow
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = .nonces :: cs := by rw [Again.fields_of htr, hn, hfl]
  exact greet.k1_spec ok hx hn hb hk htr ht hnp hs hkem hct henc hbig hout hhostl task rosters context fields keys d hhost
    hkeys hk64 hctx hrid (by rw [hf0, hF]; exact hfields) hok hfit htf hshort hruns hstart (by rw [hf0, hF]; rfl)

end Refine.MoulinMajorityFull
