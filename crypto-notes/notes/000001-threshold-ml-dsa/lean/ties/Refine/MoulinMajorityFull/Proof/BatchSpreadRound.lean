import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.BatchSpreadRun
import Refine.MoulinMajorityFull.Proof.BatchStaged
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateFit
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsBase
import Refine.MoulinMajorityFull.Proof.KeyOpenRunRoundsSpread
import Refine.MoulinMajorityFull.Proof.PackedSumsList
open Refine.MoulinMajorityFull.Coordinator _root_.Rust MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Spread
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {F : Type} {m : ℕ} [Fact m.Prime]

omit X in
theorem vector_of_is {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool}
    (hS : Sided OpI L h q') (count : Usize) :
    wire.Vector.of OpI.fieldScalarInst count ⦃ u => VecIs u (q', count.val) ⦄ := by
  obtain ⟨b, hB, hbw⟩ := hS.bits
  unfold wire.Vector.of
  rw [hB, bind_tc_ok]
  exact spec_bind L.modulus fun mm hm => (spec_ok _).2 ⟨rfl, hbw, by rw [hm, hS.modulus]⟩

theorem spreadRound_ok (hok : G.Ok) (hw : System.Platform.numBits = 64) {OpI : open.Opens F}
    {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} (hS : Sided OpI L h q') {s : Stage} {H : Here G}
    (hn0 : H.l.n ≠ 0) (hbare : H.bare = false) (hs : s ≠ .shows) (hat : ¬ (H.l.task.attempts ≠ 0 ∧ H.l.runBelow.isLeft))
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hsm : Small H.l.task) (hnew : H.l.task.receiverList = []) (hk0 : H.l.task.slots = 0)
    (hseat : H.l.party ∈ H.l.task.parties) (hkeys : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
    {step : MoulinMajority.Step} (hgv : ∀ c, step ≠ .testValue c) {sp : wire.Name} {count : Usize}
    (hcount : 0 < count.val) (hfew : count.val < 2 ^ 22)
    (hf1 : (H.staged step).l.fields = [.batched (nameOf sp) (q', count.val)])
    {keep : OutputShares} {xv : OutputShares → Vals} (points : secret.Secret (alloc.vec.Vec F)) (hpts : Goods L points.val)
    (hval : points.val.map L.val = halfRow h (cut (nOf q' count.val) (xv keep)) count.val)
    (hcnt : h.cnt (nOf q' count.val) = count.val)
    (hshow : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8))
    (hf : Formed OpI (.Spread sp) count points fs dt) :
    LinkRoundK s fs dt H (spreadBody H.l.task (nOf q' count.val) xv keep) H.l.task.parties true true step := by
  wlog hf0 : H.staged step = H generalizing H with W
  · refine linkRoundK_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  obtain ⟨v, fl, e, hv, hfl, he, hfs, hdt⟩ := hf
  set b := spreadBody H.l.task (nOf q' count.val) xv keep with hb
  have hF : H.l.fields = [.batched (nameOf sp) (q', count.val)] := by rw [← hf1, hf0]
  have hSe : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hseat
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.batched (nameOf sp) (q', count.val)][i]? = some f →
      i = 0 ∧ f = .batched (nameOf sp) (q', count.val) := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hvis : VecIs v (q', count.val) := by
    obtain ⟨u, hu, hu'⟩ := spec_imp_exists (vector_of_is hS count)
    have : u = v := by rw [← Option.some_inj]; simpa [hu] using hv
    exact this ▸ hu'
  have hfield : ∀ kept, FieldIs H.l.task H.l.n kept fl (.batched (nameOf sp) (q', count.val)) := by
    obtain ⟨u, hu, h1, h2, -, h4, h5, h6, h7, h8⟩ := spec_imp_exists (field_of_spec (wire.Route.Spread sp)
      (alloc.vec.Vec.from [v] (by scalar_tac)))
    have : u = fl := by rw [← Option.some_inj]; simpa [hu] using hfl
    subst this
    intro kept
    have hvv : u.entry.val = [v] := by rw [h4]; rfl
    simp_all [FieldIs, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName]
  obtain ⟨bw, hB, hbw⟩ := hS.bits
  have hb64 : bw.val ≤ 64 := by rw [hbw]; unfold width; split <;> omega
  have hlen0 : points.val.length = count.val := by
    have := congrArg List.length hval; simpa [halfRow] using this
  have hres : Bits.residues L points.val = Bits.wordsOf q' count.val b.toCoordinator := by
    have e1 := congrArg (List.map ZMod.val) hval
    simp only [List.map_map, halfRow] at e1
    unfold Bits.residues Bits.wordsOf
    rw [show (fun a => (L.val a).val) = ZMod.val ∘ L.val from rfl, e1]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp, hS.val, hb, spreadBody]
  have hbytes : bytes e.val = MoulinMajority.pack [(q', count.val)] b.toCoordinator := by
    have big := Out.wide hw
    obtain ⟨u, hu, hu'⟩ := spec_imp_exists (Bits.write_values_spec L hB hb64 (alloc.vec.Vec.deref points)
      (fun a ha => hpts a (by simpa [Audit.deref_val] using ha)) (by
        rw [Audit.deref_val, hlen0, big]; have := Nat.mul_le_mul hfew.le hb64; omega))
    have : u = e := by rw [← Option.some_inj]; simpa [hu] using he
    rw [← this, hu', Audit.deref_val, hres, hbw, Bits.pack_one]
  have hy : Yields X.toTables (H.entry b (.batched (nameOf sp) (q', count.val))) (bytes e.val) := by
    rw [hbytes]
    simp only [Here.entry]
    exact gives_pure (X := X.toTables) _
  have hlen : dt.val.length = fs.val.length := by rw [hdt, hfs]; rfl
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged step).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged step).entry b f) (bytes (dt.val[i]'(hlen ▸ hi)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    rw [hf0]
    simpa [hdt] using hy
  have hfacts : EntryFacts H step := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨⟨?_, ?_, ?_, ht, hnp, hsm⟩, ?_⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hfield false) .nil⟩ hlen hsent hfacts ?_ ?_
      (named_plain (kept := false) (n := H.l.n) (t := H.l.task) (by rw [hf1, hfs]; exact .cons (hfield false) .nil)
        (by cases step <;> first | rfl | exact absurd rfl (hgv _)) (by rw [hf1]; simp))
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hnd.mem_erase_iff).1 hj
      exact hkeys j hj hne
    · intro cr i hi w' xf hf _ _ hcr
      rw [hf0, hF] at hf
      obtain ⟨rfl, h'⟩ := hone hf
      cases h'
      have hK : KeyOut.KQuorumFits cr H.l.task := ⟨hcr, hok, ht, hnew, hw⟩
      obtain ⟨sy, hsy, hsy'⟩ := spec_imp_exists (field_symbols_spec hcr (KeyOut.ksmall hK) (hfield false))
      have hg : H.l.task.groups count.val ≤ count.val := by
        unfold Task.groups ceilDiv
        exact Nat.div_le_of_le_mul (by rw [Nat.add_mul, one_mul]; have := Nat.le_mul_of_pos_right H.l.task.f hcount; omega)
      have hsb : sy.bits.val = width q' := by rw [hsy'.2.1]
      obtain ⟨ln, hln, hln'⟩ := spec_imp_exists (Bits.len_spec sy (by first | (rw [hsy'.1]; done) | (rw [hsy'.1, hsb]; unfold width; split <;> scalar_tac)))
      have hlnv : ln.val = Form.size [(q', H.l.task.groups count.val)] := by
        rw [hln', hsy'.1, hsb, Bits.size_one]; try ring_nf
      have hd : dt.val[0]'(by rw [hdt]; simp) = e := by simp [hdt]
      obtain ⟨rows, hrows, hrows'⟩ := spec_imp_exists (KeyOut.kspread hK (hfield false) (by simp; omega) (by simpa using hfew)
        (alloc.vec.Vec.deref e) (v := b.toCoordinator) (by simpa using hbytes))
      have hun : MoulinMajority.unpack [(q', count.val)] (bytes (alloc.vec.Vec.deref e).val) = b.toCoordinator := by
        rw [Audit.deref_val, hbytes, Byte.unpack_pack]
        funext k
        cases q' <;> simp [hb, spreadBody, cut, Form.span, span, nOf] <;> intro h1 h2 <;> omega
      have hgl : ∀ j, (MoulinMajority.pack [(q', H.l.task.groups count.val)] (codeword H.l.task.f b.toCoordinator (G.point j))).length = ln.val := by
        intro j; rw [Byte.pack_length, hlnv]
      rw [hun] at hrows'
      refine ⟨sy, ln, rows, by simpa [hfs] using hsy, hln, by simpa [hfs, hd] using hrows, ?_, fun j hj => ?_⟩
      · rw [hrows', List.length_flatMap]
        simp only [hgl, List.map_const', List.sum_replicate, smul_eq_mul]
        ring
      · have hjo : j ∈ H.l.task.parties := (Finset.mem_sort _).1 hj
        have hp' : placeOfParty H.l.task j = H.l.task.partyList.idxOf j := by simp [placeOfParty, allParties, hnew]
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
    · exact listsPass_of X.toTables H _ _ _ _ _ (fun _ h => absurd h (by simp)) fun _ _ => hk0
    · constructor
      · rintro ⟨h1, -⟩; exact absurd h1 hs
      · rintro ⟨htr, -, hl, -, -⟩; exact absurd ⟨htr, hl⟩ hat
  · have hall := allParties_length_le hok ht
    have hsize : entrySize H.l H.l.party (.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G) = Form.size [(q', count.val)] := by
      have := entry_length X.toTables H b (.batched (nameOf sp) (q', count.val)) (by simpa [Field.senders] using hSe)
        (by simp) (by simp) (by simp) (by simp) hy
      rw [← this, hbytes, Byte.pack_length]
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
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [if_pos (by simpa [Field.senders] using hSe), hsize]
      simp only [Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
      have : width q' ≤ 44 := by unfold width; split <;> omega
      have : count.val * width q' ≤ 2 ^ 22 * 44 := Nat.mul_le_mul hfew.le this
      have htag : tagCount H.l.task H.l.party (.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G) ≤ 256 := by
        simp only [tagCount, Field.targets]
        have := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
        have : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
        omega
      have big := Out.wide hw
      rw [big]
      omega
  ·
    have hall := allParties_length_le hok ht
    have hl : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
    have hg : H.l.task.groups count.val ≤ count.val := by
      unfold Task.groups ceilDiv
      exact Nat.div_le_of_le_mul (by rw [Nat.add_mul, one_mul]; have := Nat.le_mul_of_pos_right H.l.task.f hcount; omega)
    have hnewE : H.l.task.receivers = ∅ := by
      have := congrArg List.length hnew; simpa [Task.receiverList] using this
    obtain ⟨hside, hnn, -⟩ := hfield false
    have hfrom : fl.from ≠ .Coordinator := by
      intro e'
      rw [e'] at hside
      simp [sideParties, Field.senders] at hside
      rw [hside] at hSe
      simp at hSe
    have hsrcs : ∀ j ∈ (Field.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G).sources H.l.task H.l.party,
        j ∈ H.l.task.partyList ∧ j ≠ H.l.party := by
      intro j hj
      simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter] at hj
      exact ⟨hj.1, fun e' => by subst e'; exact (hnd.not_mem_erase) (of_decide_eq_true hj.2)⟩
    have hs' : (Field.sources H.l.task H.l.party (.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G)).length ≤ 256 :=
      le_trans (List.length_filter_le _ _) (by simpa [Field.senders] using hl)
    have big := Out.wide hw
    have hw44 : width q' ≤ 44 := by unfold width; split <;> omega
    have hrep : ∀ bare : Bool, replyFieldsOf bare [(Field.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G)] =
        [Field.batched (nameOf sp) (q', count.val)] := fun bare => by cases bare <;> simp [replyFieldsOf]
    refine ⟨⟨fl, by simp [hfs], hfrom⟩, fun ⟨c'', hc'', h''⟩ c' hc' => ?_, fun bare => ?_, fun bare => ?_, hshow,
      fun h' => absurd h' hs, fun i f' hf' _ i' hi' => ?_, fun _ f' hf' _ => ?_, fun _ f' hf' _ j hj => ?_,
      fun _ _ _ => hn0⟩
    · rw [hfs, List.mem_singleton] at hc''
      subst hc''
      exact absurd h'' (hnn hnewE).1
    · rw [hf0, hF, hrep]
      have e2 : (Field.sources H.l.task H.l.party (.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G)).length *
          ((H.l.task.groups count.val * width q' + 7) / 8 + 32) ≤ 256 * ((2 ^ 22 * 44 + 7) / 8 + 32) :=
        Nat.mul_le_mul hs' (by have := Nat.mul_le_mul (le_trans hg hfew.le) hw44; omega)
      refine ⟨?_, ?_⟩ <;> simp [Field.common, privateForms, Field.piece, Loops.piecesCount, sizeOf', formsOf, Form.size] <;>
        scalar_tac
    · rw [hf0, hF, hrep]
      have e2 : (Field.sources H.l.task H.l.party (.batched (nameOf sp) (q', count.val) : MoulinMajority.Field G)).length *
          ((H.l.task.groups count.val * width q' + 7) / 8 + 32) ≤ 256 * ((2 ^ 22 * 44 + 7) / 8 + 32) :=
        Nat.mul_le_mul hs' (by have := Nat.mul_le_mul (le_trans hg hfew.le) hw44; omega)
      refine ⟨?_, ?_⟩ <;> simp [Field.common, privateForms, Field.piece, Loops.piecesCount, sizeOf', formsOf, Form.size] <;>
        scalar_tac
    · rw [hf0, hF] at hf'
      rcases i with _ | i
      · omega
      · simp at hf'
    · rw [hf0, hF, List.mem_singleton] at hf'
      subst hf'
      simp only [Field.sources, Field.senders, Field.targets]
      exact (((olds_pairwise H.l.task).and (olds_nodup H.l.task)).imp fun h => lt_of_le_of_ne h.1 h.2).filter _
    · rw [hf0, hF, List.mem_singleton] at hf'
      subst hf'
      obtain ⟨hj1, hj2⟩ := hsrcs j hj
      exact hkeys j hj1 hj2
end Spread
end Refine.MoulinMajorityFull
