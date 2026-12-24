import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyShow
import Refine.MoulinMajorityFull.Proof.KeyRunOnBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.WireRounds
open Common _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem pieces_zeros (n : ℕ) (m : ℕ) (d : Bytes) :
    pieces (n :: List.replicate m 0) d = d.take n :: List.replicate m [] := by
  simp only [pieces]
  congr 1
  generalize d.drop n = e
  induction m generalizing e with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, pieces, ih]

omit X in
theorem cut_sum_echo {l : Link G} {b : Bool} {common private' : Bytes} {x : Cut G} {s : List (Party G)} {φ : Form}
    {w : String} {S T : List (Party G)} (hf : l.fields = [.sum s φ, .echo w S T [] []])
    (h : cutAt b l common private' = some x) :
    MoulinMajority.pack φ (MoulinMajority.unpack φ common) = common ∧ φ.size = common.length ∧
      ∀ (l' : Link G) w' a c, (l'.common x w' a c).sum = MoulinMajority.unpack φ common := by
  have e := cut_common_forms l.task [.sum s φ, .echo w S T [] []]
  simp only [cutAt, hf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨p, hp, q, -, rfl⟩ := h
  rw [e] at hp
  have hforms : formsOf (·.common l.task) [.sum s φ, .echo w S T [] []] = (φ, 0) :: List.replicate S.length ([], 0) := by
    simp [formsOf, Field.common, Field.senders, Field.entry, List.map_const']
  rw [hforms] at hp
  unfold cutBy at hp
  dsimp only at hp
  split_ifs at hp with c
  simp only [List.map_cons, List.map_replicate] at c hp
  have hsz0 : Form.size ([] : Form) = 0 := by simp [Form.size]
  simp only [hsz0, add_zero, pieces_zeros] at c hp
  obtain rfl := Option.some.inj hp
  obtain ⟨c1, c2⟩ := c
  have ht : common.take φ.size = common := by simpa using c1
  obtain ⟨⟨hl, hpk⟩, -⟩ := List.forall₂_cons.1 c2
  rw [ht] at hl hpk
  have hl' : φ.size = common.length := by simpa using hl.symm
  rw [show common.take φ.size = common by rw [hl']; exact List.take_length] at hpk
  refine ⟨hpk, hl', fun l' w' a c' => ?_⟩
  cases s <;> simp [Link.common, Cut.find, Field.senders, Field.common, ht]

omit X in
theorem party_sums3 {k : ℕ} {fs fs' : alloc.vec.Vec wire.Field} {ld : link.received.Received} {H' : Here G} {y : Landing G}
    (hfs : rounds.empty wire.Name.Dealt = ok fs) (hb : BesideFields k fs fs') (hO : MOut fs' ld H' y) :
    SumsAt ld k y.r ∧ ∀ n, k ≤ n → (y.r.sum n).1 = 0 := by
  obtain ⟨n, rfl, f, ef, e⟩ := hb
  obtain ⟨⟨kept, common, private', hL, hfs', -, hcut⟩, ⟨w, a, cc, hr⟩, -⟩ := hO
  obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
  obtain rfl : f' = f := by simpa [e'] using ef
  obtain ⟨y0, hy0, c0, hc0a, hc0b⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Dealt)
  rw [hfs] at hy0
  obtain rfl : fs = y0 := by simpa using hy0
  have hF : ({ H'.l with n := y.n } : Link G).fields =
      [.sum H'.l.task.dealers [(false, n.val)], .echo "dealt" H'.l.task.partyList (targetParties H'.l.task .Old) [] []] := by
    have fa := hL.fields
    rw [hfs', e, hc0a] at fa
    generalize ({ H'.l with n := y.n } : Link G).fields = u at fa
    rcases fa with _ | ⟨fa1, fa⟩
    rcases fa with _ | ⟨fa2, fa⟩
    rcases fa with _ | ⟨-, -⟩
    rw [fa1.unique (shown_fieldIs sp _ _), fa2.unique (by simpa [nameOf] using hc0b _ _ _)]
  obtain ⟨hpk, hsz, hsum⟩ := cut_sum_echo hF hcut
  rw [hF] at hL
  have hc : CommonFits H'.l.task [.sum H'.l.task.dealers [(false, n.val)], .echo "dealt" H'.l.task.partyList (targetParties H'.l.task .Old) [] []] common := by
    simp only [CommonFits, formsOf, Field.common, Field.senders, Field.entry, formsSize]
    rw [← hsz]
    simp [Form.size]
  refine ⟨?_, fun m hm => ?_⟩
  · refine spec_mono (landed_values_p_spec hL hc 0#usize (by simp) (m := n.val) (by simp [fieldForms, Field.common]))
      fun r h => ?_
    obtain ⟨ha, e2⟩ := Bits.holdsP_iff.1 h
    refine ⟨ha, e2.trans ?_⟩
    have hby : bytesOf (·.common H'.l.task) [.sum H'.l.task.dealers [(false, n.val)], .echo "dealt" H'.l.task.partyList (targetParties H'.l.task .Old) [] []]
        0 common = common := by
      have hl : common.length ≤ Form.size [(false, n.val)] := le_of_eq hsz.symm
      simp [bytesOf, formsOf, fieldForms, formsSize, Field.common, Form.size] at hl ⊢
      exact hl
    rw [hr, landedSums, hsum H'.l w a cc]
    simp only [show ((0#usize : Usize) : ℕ) = 0 from rfl, hby]
    simp [Bits.wordsOf, Function.comp_def]
  · rw [hr, hsum H'.l w a cc]
    simp [MoulinMajority.unpack, cat, span, hm]

theorem partyShowLaws (hG : G.Ok) (bare : Bool) (ρ : ℕ) (i : Party G) :
    Key.ShowLaws (partyRole X.K) (MRel .early bare (.keygen ρ) i) (fun H => H.l.n + 1) (.keygen ρ) i (LinkRoundK .early) MOut
      (MShown (.keygen ρ) i) := by
  refine ⟨partyShowParty hG .early (by decide) bare _ i (fun h _ => absurd (show (Task.keygen ρ : MoulinMajority.Task G).attempts = 0 from rfl) h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro H k e fs fs' dt' b ⟨x, hR⟩ rfl hfs hbf hd he hn
    obtain ⟨⟨hx, hn0, hbare, hsl⟩, ht, hs, hst, hfit, -, -, -, htr, hlen, hk64⟩ := hR
    have hkeys64 : H.bare = false → ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64 := fun hb j hj hne =>
      hk64 (hbare ▸ hb) j (by rw [← ht, ← hs]; exact (List.mem_erase_of_ne hne).2 hj)
    have hn2 : H.l.n = 2 := by change H.l.n + 1 = 3 at hn; omega
    have big := showUsizeBig
    obtain ⟨n, hn', f, ef, efs⟩ := hbf
    obtain ⟨f', e', sp⟩ := spec_imp_exists (field_shown_spec n)
    obtain rfl : f' = f := by simpa [e'] using ef
    obtain ⟨y0, hy0, c0, hc0a, hc0b⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Dealt)
    rw [hfs] at hy0
    obtain rfl : fs = y0 := by simpa using hy0
    have hfs' : fs'.val = [f', c0] := by rw [efs, hc0a]
    have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
    have hF : H.l.fields = [.sum H.l.task.dealers [(false, 30984)], .echo "dealt" H.l.task.partyList H.l.task.partyList [] []] := by
      rw [Link.fields, if_pos htr, hn2, ht]; simp [Task.rounds, checkRounds]
    rw [← ht]
    have hfis : List.Forall₂ (FieldIs H.l.task H.l.n false) fs'.val H.l.fields := by
      rw [hfs', hF]
      exact .cons (hn' ▸ shown_fieldIs sp _ _) (.cons (by simpa [nameOf, targetParties_zero (show H.l.task.slots = 0 by rw [ht]; rfl), sideParties] using hc0b H.l.task H.l.n false) .nil)
    have hlen' : dt'.val.length = fs'.val.length := by rw [hd, hfs']; rfl
    have hnews : H.l.task.receiverList = [] := by rw [ht]; simp [Task.receiverList, Task.receivers]
    have hS : H.l.party ∈ H.l.task.partyList := by
      have hp := hx.place
      rw [partyOfPlace_eq] at hp
      have hm : H.l.party ∈ allParties H.l.task := List.mem_of_getElem? hp
      simpa [allParties, hnews] using hm
    have hsent : ∀ j (hj : j < fs'.val.length) g, (H.staged .other).l.fields[j]? = some g → H.l.party ∈ g.senders H.l.task →
        Yields X.toTables ((H.staged .other).entry b g) (bytes (dt'.val[j]'(hlen' ▸ hj)).val) := by
      intro j hj g hg hsd
      rw [hf0, hF] at hg
      rw [staged_entry]
      rcases j with _ | _ | j
      · simp at hg; subst hg
        have hdl : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hsd
        simp only [hd, List.getElem_cons_zero, he, hs, ← ht, if_pos (hs ▸ hdl), Here.entry]
        exact gives_pure (X := X.toTables) _
      · simp at hg; subst hg
        simp only [hd, List.getElem_cons_succ, List.getElem_cons_zero, Here.entry]
        simp only [Field.entry, List.append_nil, ite_self]
        exact (show MoulinMajority.pack ([] : Form) (b.entry H.l.party) = bytes (alloc.vec.Vec.new U8).val from rfl) ▸
          gives_pure (X := X.toTables) _
      · simp at hg
    have hfacts : EntryFacts H .other := by
      refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
    have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
    have hFl : Round X.toTables fs' dt' H b H.l.task.parties false false .other :=
      round_of_formed X.toTables ⟨false, hfis⟩ hlen' hsent hfacts
        (fun j g hg hsd htc hb => by
          rw [hf0, hF] at hg
          rcases j with _ | _ | j
          · simp at hg; subst hg; simp [tagCount] at htc
          · simp at hg; subst hg
            refine ⟨hn0, fun o ho => ?_⟩
            simp only [Field.targets] at ho
            obtain ⟨hne, ho⟩ := (hnd.mem_erase_iff).1 ho
            exact hkeys64 hb o ho hne
          · simp at hg)
        (fun _ j _ _ _ hg => by
          rw [hf0, hF] at hg
          rcases j with _ | _ | j <;> simp at hg)
        (named_plain hfis rfl (by rw [hf0, hF]; simp))
    have hall := allParties_length_le hG (ht ▸ hfit.task)
    have hlen2 : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max := by rw [ht, hs]; exact hlen
    obtain ⟨-, -, -, hve, hoe, hfr, -⟩ := sp
    have hel : f'.entry.val.length = 1 := hve.length_eq
    obtain ⟨-, -, hc0c⟩ := hc0b H.l.task 0 false
    refine linkRoundK_of hx (ht ▸ hfit) (fun h => absurd (by rw [ht]; rfl) h) hlen2 (fun h => by cases h) (by omega) hFl
      ?_ ?_ ?_ ?_ ?_ (fun h => by cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try simp only [hf0, hF, staged_size]
    · simp [HasReply, Field.targets, Field.senders, hf0, hF, hS]
    · simp [List.filter_cons, Tagged]
    · simp only [List.filter_cons, List.filter_nil, Listed]
      split_ifs <;> simp_all
    · intro g hg htg o ho hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [Tagged] at htg
      · have ho' : o ∈ H.l.task.partyList := by simpa [Field.senders] using ho
        exact (Finset.mem_sort _).1 ho'
    · simp [ListsPass, sentRun]
    · intro c hc
      rw [hfs'] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [hoe, hel]; omega
      · rw [hc0c.2.2.1.length_eq, hc0c.2.2.2.1.length_eq]; simp; omega
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact .inl fun _ h => by cases h
    · have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      have her := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
      simp [entrySize, tagCount, ByteBlame.sentForm, Field.senders, Field.targets, sizeOf', Form.size, width, Field.entry]
      split_ifs <;> simp <;> omega
    · exact ⟨f', by rw [hfs']; simp, by rw [hfr]; exact fun h => by cases h⟩
    · rintro ⟨c, hc, hcn⟩
      rw [hfs'] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [hfr] at hcn; cases hcn
      · exact absurd hcn ((hc0b H.l.task 0 false).2.1 (by rw [ht]; rfl)).1
    · intro bare
      have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      have hsrc : (Field.sources H.l.task H.l.party (.echo "dealt" H.l.task.partyList H.l.task.partyList [] [] : MoulinMajority.Field G)).length ≤ 256 :=
        le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hol)
      cases bare <;> simp [Loops.piecesCount, Field.common, formsOf, privateForms, replyFieldsOf, Field.pieceAt, Field.piece, Field.entry,
        Field.senders] <;> simp [Field.sources, Field.targets] at hsrc ⊢ <;> omega
    · intro bare
      have hol : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      have hsrc : (Field.sources H.l.task H.l.party (.echo "dealt" H.l.task.partyList H.l.task.partyList [] [] : MoulinMajority.Field G)).length ≤ 256 :=
        le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hol)
      cases bare <;> simp [sizeOf', Field.common, formsOf, privateForms, replyFieldsOf, Field.pieceAt, Field.piece, Field.entry,
        Field.senders, Form.size, width] <;> simp [Field.sources, Field.targets] at hsrc ⊢ <;> omega
    · intro j g hg htg j' hj' g' hg'
      rcases j with _ | _ | j
      · simp at hg; subst hg; simp [Tagged] at htg
      · obtain rfl : j' = 0 := by omega
        simp at hg'; subst hg'; simp [Listed]
      · simp at hg
    · intro h; exact absurd (by rw [ht]; rfl) h
    · intro hb g hg htg o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [Tagged] at htg
      · simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at ho
        exact hkeys64 hb o ho.1 (fun e => by subst e; exact (hnd.not_mem_erase) (of_decide_eq_true ho.2))
    · intro _ _ _; exact hn0
  · rintro k fs fs' ld s' y hfs hb - - hO
    exact (party_sums3 hfs hb hO).1
  · rintro k fs fs' ld s' y hfs hb - - hO m hm
    exact (party_sums3 hfs hb hO).2 m hm
  · intro b s l l' y s' h
    obtain ⟨h1, h2⟩ := sendHead_n X.toTables b _ false false .other s s' y l l' h
    exact ⟨show s'.l.n + 1 = s.l.n + 1 + 1 by omega, sendHead_own X.toTables b _ false false .other s s' y l l' h,
      show y.n + 2 = s'.l.n + 1 by omega⟩
  · intro _; rfl
  · rintro fs ld s' y ⟨x, hR⟩ ⟨-, ⟨w, a, c, hr⟩, -⟩
    rw [hr]
    simp only [Link.common, hR.2.1]
    show (audited a 0 (List.range (2 * 0)) 0).1 = ∅
    rfl
  · intro y σ hy h4 h17
    have hy' : y.n + 2 = σ.l.n + 1 := hy
    have h4' : 4 ≤ σ.l.n + 1 := h4
    have h17' : σ.l.n + 1 ≤ 17 := h17
    have hq := party_quiet X.K y σ (by omega) (by rintro ⟨e, -⟩; omega)
    refine ⟨_, ExceptT.ext (hq.trans rfl), fun z hz => ?_, rfl, fun z hz => ?_⟩
    swap
    · have e : σ.l.task.receives y.n σ.received (σ.l.received y.x) = σ.received := by
        rw [Task.receives, if_pos (by rw [hz.2.1]; rfl), if_neg (by omega)]
      simp only [partyRole, Here.own, e]
    obtain ⟨⟨hl, hn, hb, hsl⟩, ht, hs, hst, hfit, harcs, hshow, hruns, htr, hseeds, hk64⟩ := hz
    exact ⟨⟨⟨hl.group, hl.place, hl.keys, hl.sid, hl.digest, hl.round, hl.runs, hl.erased, hl.early, hl.seeds, hl.mode, hl.showing⟩,
      hn, hb, hsl⟩, ht, hs, hst, hfit, harcs.keep rfl rfl rfl rfl rfl,
      fun hi f hf => (hshow hi f hf).keep rfl rfl rfl rfl, hruns, htr, hseeds, hk64⟩

end Refine.MoulinMajorityFull
