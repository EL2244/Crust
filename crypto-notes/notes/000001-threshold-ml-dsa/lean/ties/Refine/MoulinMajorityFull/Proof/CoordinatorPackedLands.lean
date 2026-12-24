import Refine.MoulinMajorityFull.Proof.CoordinatorPackedBoard
import Refine.MoulinMajorityFull.Proof.CoordinatorPackedCargo
open Common _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.coordinator moulin_majority_full.field.Fp.Insts moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {D : RunState G} {c : quorum.Quorum} {w : Bytes} {k : Cargo} {r : Inbound} {y : Received}
  {fs : alloc.vec.Vec wire.Field}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.PackedRun
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open MoulinMajority.ByteBlame.Road (Batch)
namespace AtRunState'
theorem tabP {l : List field.Fp} {m v} (h : HoldsP l m v) : Audit.Tab IsP l m fun j => (v j).1 := by
  obtain ⟨a1, a2⟩ := Bits.holdsP_iff.1 h
  exact Audit.tab_of_map (L := fpLaws) a1 (a2.trans (by simp [Bits.wordsOf, Function.comp_def]))
theorem tabQ {l : List field.Fq} {m v} (h : HoldsQ l m v) : Audit.Tab IsQ l m fun j => (v j).2 := by
  obtain ⟨a1, a2⟩ := Bits.holdsQ_iff.1 h
  exact Audit.tab_of_map (L := fqLaws) a1 (a2.trans (by simp [Bits.wordsOf, Function.comp_def]))
theorem plen (f : Form) (v : Vals) : (MoulinMajority.pack f v).length = f.size := Byte.pack_length f v
def heardAt (X : Tables) (D : RunState G) (k : Cargo) : Broadcast G := match (landed X D false k).1 with | .done z => z.1 | .last _ => {}
structure Gave (D : RunState G) (n : ℕ) (w : Bytes) (y : Received) (fs : alloc.vec.Vec wire.Field) (k : Cargo) (r : Inbound) : Prop where
  (la : LandedRaw D.l.task D.l.task y fs (earlyBoard D w) k r) (sd : (earlyBoard D w).Sound D.l.task) (group : ∃ c, QuorumFits c D.l.task) (packed : D.l.task.slots ≠ 0)
  (before : Before D) (next : D.l.n + 1 = n) (past : D.past.length = D.l.n) (lo : 3 ≤ n) (hi : n ≤ 11)
variable {n : ℕ}
theorem Gave.bf (h : Gave D n w y fs k r) : (earlyBoard D w).fields = D.l.fields := (if_pos h.before.attempts).symm
theorem Gave.fields (h : Gave D n w y fs k r) : (earlyBoard D w).fields = D.l.task.rounds.getD (n - 1) [] := by rw [← h.next]; rfl
theorem Gave.now (h : Gave D n w y fs k r) (X : Tables) : (landed X D false k).2.past.getD (n - 1) {} = k := by
  rw [← h.next, Nat.add_sub_cancel, ← h.past]; exact past_new _ _
theorem Gave.is (h : Gave D n w y fs k r) (n11 : n ≠ 11) : LandedIs y D.l.task (earlyBoard D w).n (earlyBoard D w).summed (earlyBoard D w).fields k.common [] := by
  have a := h.la.is
  have u := no_eleven a.fields (.inr (show D.l.n ≠ 10 by have := h.next; omega))
  have : ∀ e, Field.clear e ∉ (earlyBoard D w).fields := fun e m => by
    have := (clear_fields (h.bf ▸ m)).1
    rw [h.bf, this] at u; simp [codeFields] at u
  rw [code_plain this] at a u; exact ⟨a, u⟩
theorem Gave.joined (h : Gave D n w y fs k r) : Coordinator.joined ((cargoOf r).held.getD (giveAt n) []) = k.held.getD (giveAt n) [] ∧
    (∀ a ≠ giveAt n, k.held.getD a [] = (cargoOf r).held.getD a []) ∧ ∃ v, k.held.getD (giveAt n) [] = [MoulinMajority.pack [(false, D.l.task.slots * openedIn D.l.task n)] v] := by
  obtain ⟨c, hc⟩ := h.group
  obtain ⟨g1, -, -, -, -⟩ := give_fields hc.batch h.packed h.lo h.hi
  rw [← h.fields] at g1
  have nx := h.next; have lo := h.lo; have hi := h.hi
  obtain ⟨e, -⟩ := raw_held h.la h.packed (show 2 ≤ D.l.n ∧ D.l.n ≤ 10 by omega) (by rintro u; simp [u] at g1)
  have ea : (if (earlyBoard D w).n = 6 then 1 else 0) = giveAt n := by
    show (if D.l.n = 6 then 1 else 0) = if n = 7 then 1 else 0; split_ifs <;> omega
  have lt : giveAt n < k.held.length := held_length h.la.brings ▸ (List.getElem?_eq_some_iff.1 g1).1
  rw [ea] at e
  refine ⟨?_, fun a u => ?_, ?_⟩
  · rw [e] at lt ⊢; rw [List.length_modify] at lt; simp [List.getD_eq_getElem?_getD, List.getElem?_modify, lt]
  · rw [e]; simp [List.getD_eq_getElem?_getD, List.getElem?_modify, u.symm]
  · obtain ⟨m, -, e⟩ := h.la.brings
    refine ⟨ofP fun x => (earlyBoard D w).read D.l.task m (x / D.l.task.slots) (x % D.l.task.slots), ?_⟩
    rw [e, Board.cargo, Board.held, h.fields]
    obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := hc.batch.form
    · exact (h.packed (by rw [q]; rfl)).elim
    generalize earlyBoard D w = b
    rw [q]; interval_cases n <;> rfl
end AtRunState'
variable [X : MoulinMajority.Rust.Ext] {n : ℕ}
theorem lands_clear (h : Gave D n w y fs k r) (a : Usize) (ea : a.val = giveAt n) : Received.values Moulin_majority_fullFieldScalar y a
    ⦃ v => Audit.Tab IsP v.val (if n = 11 then D.l.task.slots * openedIn D.l.task 11 else 0) fun j => ((heardAt X.toTables D k).word j).1 ⦄ := by
  obtain ⟨c, hc⟩ := h.group
  obtain ⟨g1, -, -, -, -⟩ := give_fields hc.batch h.packed h.lo h.hi
  rw [← h.fields, ← ea] at g1
  have lt := (List.getElem?_eq_some_iff.1 g1).1
  split_ifs with n11
  · subst n11
    obtain ⟨l', m, -, ef, -, ec, cut⟩ := cut_cargo hc.batch h.sd h.bf h.la.brings
    have F : D.l.fields = [.packed 11, .clear (D.l.task.slots * openedIn D.l.task 11), .echo "held" D.l.task.partyList (holders D.l.task true)] := by
      rw [← h.bf, h.fields]
      obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := hc.batch.form
      exacts [(h.packed (by rw [q]; rfl)).elim, by rw [q]; rfl]
    have sa : said (earlyBoard D w) D.l.task m = MoulinMajority.pack [(false, D.l.task.slots * openedIn D.l.task 11)]
        (ofP fun x => (earlyBoard D w).read D.l.task m (x / D.l.task.slots) (x % D.l.task.slots)) := if_pos ⟨_, by rw [h.bf, F]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    refine spec_mono (landed_values_p_at h.la.is h.la.fitsAt a lt (m := D.l.task.slots * openedIn D.l.task 11) (by rw [fieldForms, g1]; simp [commonAt, Field.common]))
      fun v u => ?_
    have e1 : bytesOf (commonAt D.l.task) (codeFields (earlyBoard D w).fields) a.val k.common = said (earlyBoard D w) D.l.task m := by
      rw [show a.val = 0 from ea, sa, ec, bytesOf, Board.cargo, Board.common, h.bf, F]
      simp only [List.zipIdx_cons, List.flatMap_cons, List.take_zero, formsOf, List.flatMap_nil, formsSize, List.map_nil, List.sum_nil, List.drop_zero, List.nil_append]
      exact List.take_left' (by simp [plen, fieldForms, codeFields, commonAt, Field.common])
    have e2 : (heardAt X.toTables D k).word = MoulinMajority.unpack [(false, D.l.task.slots * openedIn D.l.task 11)] (said (earlyBoard D w) D.l.task m) := by
      simp only [heardAt, landed, Link.common, cut, Cut.find, Road.csOf', ef, F, List.zipIdx_cons, List.flatMap_cons, Road.csAt]
      rfl
    rw [e2, ← e1]; exact tabP u
  · unfold Received.values
    refine spec_bind (landed_common_at h.la.is h.la.fitsAt a lt) fun s hs => ?_
    have hl : s.val.length = Form.size [(false, 0)] := by
      rw [← bytes_length, hs, bytesOf, fieldForms, g1]; simp [commonAt, n11, Field.common, formsSize, Form.size]
    exact spec_mono (Bits.read_p s hl (by rw [hl]; simp [Form.size]; scalar_tac)) fun v u => (tabP u).congr fun _ q => absurd q (Nat.not_lt_zero _)
theorem lands_held (h : Gave D n w y fs k r) (a : Usize) (ea : a.val = giveAt n) : ∃ s, Received.impl.held y a = ok s ∧
    (∀ e ∈ s.val, e.val.length < 2 ^ 32) ∧
    (n = 6 → ∀ b < D.l.task.attempts / 4, (owned s.val)[b]? = some (heldOf D.l.task (landed X.toTables D false k).2.read b)) := by
  obtain ⟨c, hc⟩ := h.group
  obtain ⟨g1, -, -, -, -⟩ := give_fields hc.batch h.packed h.lo h.hi
  rw [← h.fields] at g1
  obtain ⟨s, es, hs⟩ := raw_at h.la a (ea ▸ (List.getElem?_eq_some_iff.1 g1).1)
  obtain ⟨j1, -, v, j3⟩ := h.joined
  rw [ea] at hs; rw [← hs] at j1
  have len := joined_length (j1.trans j3)
  refine ⟨s, es, fun e m => ?_, ?_⟩
  · have := entry_small (List.mem_map_of_mem (f := fun x : alloc.vec.Vec U8 => bytes x.val) m)
    have := shown_le hc h.packed n
    rw [bytes_length] at *; erw [len] at *; omega
  rintro rfl b hb
  obtain ⟨-, form⟩ := raw_held h.la h.packed (show 2 ≤ D.l.n ∧ D.l.n ≤ 10 by have := h.next; omega) (by rintro u; simp [u] at g1)
  replace form := form (show D.l.n = 5 by have := h.next; omega)
  rw [show (cargoOf r).held.getD 0 [] = owned s.val from hs.symm] at form
  set m := D.l.task.slots * (44 * polysPerUnit D.l.task) with em
  have each : ∀ i ≤ b, ∃ x ∈ (owned s.val)[i]?, 8 * x.length / 44 = m := fun i hi => by
    obtain ⟨x, u, e⟩ := form i (by omega)
    refine ⟨x, u, ?_⟩
    rw [e, Byte.pack_length, size_p, em]; omega
  obtain ⟨x, u, e⟩ := form b hb
  rw [u, e, heldOf, ← em]
  refine congrArg some (Byte.pack_congr _ _ _ (fun i hi => ?_) fun i hi => by simp [Form.span, span] at hi)
  replace hi : i < m := by simpa [Form.span, span] using hi
  have at' := values_at each u hi
  have lt := (List.getElem?_eq_some_iff.1 at').1
  have k0 : 0 < D.l.task.slots := Nat.pos_of_ne_zero h.packed
  show _ = RunState.read _ _ _
  rw [RunState.read, show (landed X.toTables D false k).2.past.getD 5 {} = k from h.now _, show k.held.getD 0 [] = _ from j1.symm, joined_eq]
  show _ = (MoulinMajority.unpack [(false, D.l.task.slots * openedIn D.l.task 6)] (MoulinMajority.pack _ _) (D.l.task.slots * (44 * polysPerUnit D.l.task * b + i / D.l.task.slots) + i % D.l.task.slots)).1
  rw [show D.l.task.slots * (44 * polysPerUnit D.l.task * b + i / D.l.task.slots) + i % D.l.task.slots = m * b + i by rw [em, mul_add, add_assoc, Nat.div_add_mod]; ring, len,
    Byte.unpack_pack]
  rw [len] at lt
  generalize D.l.task.slots * openedIn D.l.task 6 = z at lt
  simp [cut, Form.span, span, lt, ofP, List.getD_eq_getElem?_getD, at']
omit X in
theorem served_of_good {X : Tables} (hb : Batch t) {y} (h : ¬ Bad X (.inr (.g (label "audit") (encode y)))) : Audit.Served (X.gOf "audit" y) t.audits t.candidates 0 := by
  have K := attempts_le hb
  have K4 : 4 ≤ t.attempts := by obtain ⟨S, key, K, rfl⟩ := hb.form; exact hb.1.2.2.2.1
  by_contra u
  exact h ⟨by decide, .inr (.inr (.inr ⟨rfl, t.attempts, t.audits, by omega, K, by unfold Task.audits; split <;> omega, u⟩))⟩
theorem lands_three (h : Gave D 3 w y fs k r) (cb : Computes X.toTables D.boarding (earlyBoard D w))
    (good : ¬ Bad X.toTables (.inr (.g (label "audit") (encode [D.l.sid, D.dr])))) : let E := (landed X.toTables D false k).2
    heardAt X.toTables D k = E.drawn ∧ (∃ dr : Slice U8, Received.common y 3#usize = ok dr ∧
      Audit.Served (X.gOf "audit" [E.l.sid, bytes dr.val]) D.l.task.audits D.l.task.candidates 0 ∧
      (heardAt X.toTables D k).audited = (audited (X.gOf "audit" [E.l.sid, bytes dr.val]) D.l.task.audits (List.range D.l.task.candidates) 0).1 ∧
      (heardAt X.toTables D k).rows = rowsAt D.l.task (X.gOf "audit" [E.l.sid, bytes dr.val])) ∧
    ∃ s, Received.impl.held y 2#usize = ok s ∧ owned s.val = [MoulinMajority.pack [(true, 2816 * D.l.task.candidates)] (ofQ E.dy)] := by
  obtain ⟨c, hc⟩ := h.group
  have n : D.l.n = 2 := by have := h.next; omega
  obtain ⟨w0, w1, w2⟩ := word_last hc.batch h.before (.inr n) cb h.sd h.la.brings
  rw [if_neg (by omega)] at w0 w1
  rw [if_neg (by omega)] at w1 w2
  have is := h.is (by decide)
  obtain ⟨s, es, hs⟩ := spec_imp_exists (landed_common_spec is h.la.fits 3#usize (by simp [w0]))
  obtain ⟨s', es', hs'⟩ := raw_at h.la 2#usize (by rw [codeFields_eq is.fields]; simp [w0])
  obtain ⟨x, h2, v, ev⟩ := third_held hc.batch n h.before.attempts h.bf rfl rfl h.la.brings
  intro E
  have rd : E.l.sid = D.l.sid := if_neg (by omega)
  refine ⟨(if_pos (show D.l.n + 1 = 3 by omega)).symm, ⟨s, es, ?_⟩, s', es', ?_⟩
  · rw [rd, show bytes s.val = D.dr from hs.trans w1]
    refine ⟨served_of_good hc.batch good, ?_⟩
    simp only [heardAt, landed, Link.common, n, w2, OfNat.ofNat_ne_zero, if_false, if_true]
    exact ⟨trivial, rfl⟩
  · rw [hs', show (2#usize).val = 2 from rfl, ← h.joined.2.1 2 (by decide), h2, ev]
    refine congrArg (· :: []) (Byte.pack_congr _ _ _ (fun i hi => by simp [Form.span, span] at hi) fun i hi => ?_)
    replace hi : i < 2816 * D.l.task.candidates := by simpa [Form.span, span] using hi
    show _ = E.dy i
    rw [dy_eq (D := E) (e := x) (by rw [show E.past.getD 2 {} = k from h.now _]; exact h2), ev]
    erw [Byte.unpack_pack]; simp [cut, Form.span, span, show i < 2816 * E.l.task.candidates from hi]
theorem lands_seven (h : Gave D 7 w y fs k r) : (heardAt X.toTables D k).word = MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] w ∧ (heardAt X.toTables D k).word = (landed X.toTables D false k).2.seventh ∧
    Received.values Moulin_majority_fullFieldScalar y 0#usize ⦃ v => Audit.Tab IsP v.val (256 * D.l.task.attempts) fun j => ((heardAt X.toTables D k).sum j).1 ⦄ ∧
    Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar y 2#usize ⦃ v => Audit.Tab IsQ v.val (1536 * D.l.task.attempts) fun j => ((heardAt X.toTables D k).word j).2 ⦄ := by
  obtain ⟨c, hc⟩ := h.group
  have is := h.is (by decide)
  obtain ⟨l', m, -, ef, -, ec, cut⟩ := cut_cargo hc.batch h.sd h.bf h.la.brings
  have F : D.l.fields = [.sum D.l.task.dealers [(false, 256 * D.l.task.attempts)], .packed 7, .image (1536 * D.l.task.attempts)] := by
    rw [← h.bf, h.fields]
    obtain ⟨S, key, ⟨K, _ | k, v⟩, q⟩ := hc.batch.form
    exacts [(h.packed (by rw [q]; rfl)).elim, by rw [q]; rfl]
  rw [said_plain (by simp [h.bf, F])] at cut
  let v := (D.l.task.dealers.map fun j => MoulinMajority.unpack [(false, 256 * D.l.task.attempts)] ((pieceAt m j 0).headD [])).sum
  have cm : k.common = MoulinMajority.pack [(false, 256 * D.l.task.attempts)] v ++ w := by
    rw [ec, Board.cargo, Board.common, h.bf, F]; simp [List.zipIdx_cons, v]; rfl
  have fits := h.la.fits
  have wl : w.length = Form.size [(true, 1536 * D.l.task.attempts)] := by
    rw [CommonFits, h.bf, F, cm] at fits; simpa [formsOf, formsSize, Field.common, plen] using fits.symm
  have e1 : (heardAt X.toTables D k).sum = MoulinMajority.unpack [(false, 256 * D.l.task.attempts)] (MoulinMajority.pack [(false, 256 * D.l.task.attempts)] v) ∧
      (heardAt X.toTables D k).word = MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] w := by
    simp only [heardAt, landed, Link.common, cut, Cut.find, Road.csOf', ef, F, List.zipIdx_cons, List.flatMap_cons, Road.csAt]
    exact ⟨rfl, rfl⟩
  refine ⟨e1.2, ?_, spec_mono (landed_values_p_spec is fits 0#usize (by simp [h.bf, F]) (m := 256 * D.l.task.attempts) (by simp [fieldForms, h.bf, F, Field.common])) fun s u => ?_,
    spec_mono (landed_values_q_spec is fits 2#usize (by simp [h.bf, F]) (m := 1536 * D.l.task.attempts) (by simp [fieldForms, h.bf, F, Field.common])) fun s u => ?_⟩
  · rw [e1.2, RunState.seventh, show (landed X.toTables D false k).2.past.getD 6 {} = k from h.now _, cm]
    erw [List.drop_left' (Byte.pack_length _ _)]; rfl
  · rw [e1.1]; convert tabP u using 4
    rw [bytesOf, h.bf, F, cm]; simp [formsOf, fieldForms, formsSize, Field.common, ← Byte.pack_length _ v]
  · rw [e1.2]; convert tabQ u using 4
    rw [bytesOf, h.bf, F, cm]; simp [formsOf, fieldForms, formsSize, Field.common, ← wl, List.drop_left' (plen _ v)]
end Refine.MoulinMajorityFull.Coordinator
