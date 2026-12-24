import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateBase
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateFit
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyFirst
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
open Common MoulinMajority MoulinMajority.ByteBlame
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : _root_.MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {F : Type} {m : ℕ} [Fact m.Prime] {b : Board G} {l : Link G} {x : Bool × ℕ} {k : Cargo}
variable {OpI : open.Opens F} {L : Laws OpI.fieldScalarInst m} {h : Half m} {q' : Bool} {count : ℕ}
open MoulinMajority.ByteBlame.Road (Batch Fitted atN at_fits)
open MoulinMajority.Linking.Keep (mem_olds)
namespace AtRunState'
theorem unpack_zero (x : Bool × ℕ) (y : Bytes) {n} (u : x.2 ≤ n) : _root_.MoulinMajority.unpack [x] y n = 0 := by
  obtain ⟨_ | _, c⟩ := x <;> refine Prod.ext ?_ ?_ <;> simp [_root_.MoulinMajority.unpack, cat, span, not_lt.2 u]
theorem fitted_one {f} (F' : l.fields = [f]) (hb : b.fields = l.fields) (no : ∀ s, f ≠ .octets s) (br : b.Brings l.task k) :
    b.On l ∧ ∃ m, Fitted l m ∧ k = b.cargo l.task m := by
  have on : b.On l := ⟨hb, fun j g u => by
    rw [F', List.mem_singleton] at u; subst u
    cases g <;> first | rfl | exact (no _ rfl).elim⟩
  obtain ⟨m, hm, e⟩ := br
  exact ⟨on, m, fitted_of on hm, e⟩
theorem head_length (hb : Batch l.task) {m f rest} (ft : Fitted l m) (F' : l.fields = [f]) (u : j ∈ f.senders l.task)
    (e : sentForm l j f = ([x], 0) :: rest) : ((atN m j 0).headD []).length = Form.size [x] ∧ (rest = [] → (atN m j 0).flatten = (atN m j 0).headD []) := by
  have v := at_fits (n := 0) hb ft (by simp [F']) u
  rw [e] at v
  generalize atN m j 0 = y at v
  cases v with | cons a r => exact ⟨fills_length a, fun z => by subst z; cases r; simp⟩
theorem echo_cargo (hb : Batch l.task) {w} (F' : l.fields = [.echo w l.task.partyList l.task.partyList [x] []]) (hf : b.fields = l.fields) (br : b.Brings l.task k) :
    ∃ e : Party G → Bytes, (∀ j ∈ l.task.partyList, (e j).length = Form.size [x]) ∧ k.common = l.task.partyList.flatMap e ∧ ∀ j,
      ((cutCommon l k.common).listed j).elim 0 (fun y => _root_.MoulinMajority.unpack (y.1.entry l.task j) y.2) = _root_.MoulinMajority.unpack [x] (if j ∈ l.task.parties then e j else []) := by
  obtain ⟨on, m, ft, rfl⟩ := fitted_one F' hf nofun br
  have en (j) : (Field.echo w l.task.partyList l.task.partyList [x] []).entry l.task j = [x] := by simp [Field.entry]
  refine ⟨fun j => (atN m j 0).headD [], fun j u => (head_length hb ft F' u ((if_neg (not_not.2 u)).trans (congrArg (fun z => (z, 0) :: _) (en j)))).1,
    by simp only [Board.cargo, Board.common, hf, F']; simp [Field.senders, pieceAt, atN], fun j => ?_⟩
  rw [show (b.cargo l.task m).common = _ from common_said on m, said_plain (by simp [hf, F']), cutCommon_formed hb ft ⟨by simp [F'], by simp [F'], by simp [F']⟩]
  split_ifs with c
  · obtain ⟨y, hy⟩ := Road.listed_some (m := m) (word := b.word) (ps := []) (f := .echo w l.task.partyList l.task.partyList [x] []) (F' ▸ List.mem_singleton_self _) trivial (mem_olds.2 c)
    obtain ⟨n, a, -, -, rfl⟩ := Road.listed_spec hy
    obtain rfl : n = 0 := by simpa [F'] using a
    rw [hy, Option.elim, en]
  · rcases u : (⟨Road.csOf' l m b.word, []⟩ : Cut G).listed j with _ | ⟨f, y⟩
    · exact (Road.unpack_nil _).symm
    · obtain ⟨n, a, -, v, -⟩ := Road.listed_spec u
      exact (c (Road.senders_old hb (List.fst_mem_of_mem_zipIdx a) v)).elim
theorem held_cargo (hb : Batch l.task) {f} (F' : l.fields = [f]) (kind : (∃ w, f = .batched w x) ∨ f = .toCoordinator l.task.partyList [x] ∧ b.logged = false)
    (hf : b.fields = l.fields) (br : b.Brings l.task k) : k.held = [l.task.partyList.map (k.entry l.task 0)] ∧ ∀ j ∈ l.task.partyList, (k.entry l.task 0 j).length = Form.size [x] := by
  obtain ⟨on, m, ft, rfl⟩ := fitted_one F' hf (by rcases kind with ⟨_, rfl⟩ | ⟨rfl, -⟩ <;> nofun) br
  have ln : ∀ j ∈ l.task.partyList, ((atN m j 0).headD []).length = Form.size [x] ∧ (f = .toCoordinator l.task.partyList [x] → (atN m j 0).flatten = (atN m j 0).headD []) := by
    intro j u
    rcases kind with ⟨w, rfl⟩ | ⟨rfl, -⟩
    · exact ⟨(head_length hb ft F' u (if_neg (not_not.2 u))).1, nofun⟩
    · have := head_length (rest := []) hb ft F' u (if_neg (not_not.2 u))
      exact ⟨this.1, fun _ => this.2 rfl⟩
  have hd : (b.cargo l.task m).held = [l.task.partyList.map fun j => (atN m j 0).headD []] := by
    rcases kind with ⟨w, rfl⟩ | ⟨rfl, lg⟩
    · simp only [Board.cargo, Board.held, hf, F']; rfl
    · simp only [Board.cargo, Board.held, hf, F', lg, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, Bool.false_eq_true, false_and, if_false]
      exact congrArg (· :: []) (List.map_congr_left fun j u => (ln j u).2 rfl)
  have en : ∀ j ∈ l.task.partyList, (b.cargo l.task m).entry l.task 0 j = (atN m j 0).headD [] := fun j u => by
    rw [Cargo.entry, hd]; exact Early.getD_idxOf _ _ u
  exact ⟨by rw [hd, List.map_congr_left en], fun j u => en j u ▸ (ln j u).1⟩
variable [X : Rust.Ext]
theorem echo_rows (S : Sided OpI L h q') (hc : QuorumFits c t) {ld fs w} (la : LandedAt t ld fs b k) (F' : b.fields = [.echo w t.partyList t.partyList [(q', count)] []])
    {e : Party G → Bytes} (len : ∀ j ∈ t.partyList, (e j).length = Form.size [(q', count)]) (ek : k.common = t.partyList.flatMap e) (few : count < 2 ^ 22)
    {r} (hr : Spans t r t.partyList) : open.rows_at OpI.fieldScalarInst ld c 0#usize 0#usize r ⦃ v =>
      Goods L v.val ∧ v.val.map L.val = rowsOf h t (fun j => _root_.MoulinMajority.unpack [(q', count)] (e j)) count ⦄ := by
  obtain ⟨bits, hB, eb⟩ := S.bits
  have big := Out.wide hc.wide
  have n128 := Out.few hc
  have w44 : width q' ≤ 44 ∧ 0 < width q' := by unfold width; split_ifs <;> omega
  have cw : count * width q' ≤ 2 ^ 22 * 44 := Nat.mul_le_mul few.le w44.1
  have r0 : r.start.val = 0 ∧ r.end.val = t.partyList.length := by
    obtain ⟨a1, a2, a3⟩ := hr; have := congrArg List.length a3; simp at this; omega
  have is := la.is; have ft := la.fits
  rw [F'] at is ft
  obtain ⟨fl, efl, -, -, -, -, v1, v2, -⟩ : ∃ fl, ld.fields.val = [fl] ∧ FieldIs t b.n b.summed fl (.echo w t.partyList t.partyList [(q', count)] []) := by
    have := is.fields; generalize ld.fields.val = u at this
    cases this with | cons a r => cases r; exact ⟨_, rfl, a⟩
  have fr : placesOf t fl.from = (0, t.partyList.length) := by
    have a := (show FieldIs t b.n b.summed fl _ by have := is.fields; rw [efl] at this; cases this; assumption)
    have s := congrArg List.length a.1
    have ne := (a.2.1 (by obtain ⟨_, _, _, q⟩ := hc.batch.form; rw [q]; rfl)).1
    rw [← placesOf_parties, Out.news hc] at s
    have f1 := f_lt_olds hc.batch.1
    have de : dealersEnd t ≤ t.partyList.length := by unfold dealersEnd; split <;> omega
    have kl := signers_le t
    revert s ne; cases fl.from <;> simp [placesOf, Field.senders, Out.news hc] <;> omega
  have one {u : alloc.vec.Vec wire.Vector} (a : VecsAre u [(q', count)]) : ∃ v, u.val = [v] ∧ VecIs v (q', count) := by
    unfold VecsAre at a; generalize u.val = z at a; cases a with | cons a r => cases r; exact ⟨_, rfl, a⟩
  have ent (p) : ∃ v, entryFormAt t fl p = [v] ∧ VecIs v (q', count) := by unfold entryFormAt; split_ifs; exacts [one v1, one v2]
  let R (p : ℕ) := halfRow h (_root_.MoulinMajority.unpack [(q', count)] (t.partyList[p]?.elim [] e)) count
  refine spec_mono (open_rows_at_spec L ld c _ _ r R (fun p _ hp out go room => ?_) ?_) fun v ⟨g, ev⟩ => ⟨g, ?_⟩
  · have hp : p.val < t.partyList.length := r0.2 ▸ hp
    obtain ⟨v, ev, vi⟩ := ent p.val
    have lv : Bits.lenOf v = Form.size [(q', count)] := Bits.lenOf_form vi
    have pc : MoulinMajorityFull.pieceAt (fieldForms (·.common t) [.echo w t.partyList t.partyList [(q', count)] []] 0) p.val
        (bytesOf (·.common t) [.echo w t.partyList t.partyList [(q', count)] []] 0 k.common) = e t.partyList[p.val] := by
      have cm : fieldForms (·.common t) [.echo w t.partyList t.partyList [(q', count)] []] 0 = List.replicate t.partyList.length ([(q', count)], 0) := by
        simp [fieldForms, Field.common, Field.entry, List.map_const', Field.senders]
      rw [bytesOf, pieceAt_take, cm, pieceAt_replicate _ _ _ hp, ek, List.flatMap_def, Nat.add_zero, mul_comm]
      show ((List.flatten _).drop _).take _ = _
      rw [Early.piece_of_flatten (by simpa using len)]; simp [hp]
    have g0 : ld.fields.val[(0#usize).val]'(by simp [efl]) = fl := by simp [efl]
    rw [r0.1, Nat.sub_zero] at room ⊢
    have lp := len _ (List.getElem_mem hp)
    simp only [R, halfRow_length] at room
    refine spec_mono (open_append_entry_spec L S.copy hB (by omega) (by omega) is ft c hc.is (Out.small hc) 0#usize (by simp) (.inr ⟨_, _, _, _, _, rfl⟩) p.val hp p
      (by rw [g0, fr]; simp) 0#usize (by rw [g0, ev]; simp) (by rw [g0, ev]; simp [vi.1, vi.2.1]; omega)
      (by rw [g0, ev]; simp [Bits.lenAll, lv, Bits.size_one]; omega) (by rw [g0, ev]; simp [Bits.lenAll, lv]; exact (pc ▸ lp).ge) out
      (by rw [g0, ev]; simp [lv, Bits.size_one]; omega) (by rw [g0, ev]; simpa [lv, eb, Bits.count_of_size] using room)) fun r ⟨l, a1, a2, a3⟩ => ⟨l, a1, a2, ?_⟩
    have vb' : vectorBytes [v] 0 (e t.partyList[p.val]) = e t.partyList[p.val] := by simp [vectorBytes, Bits.lenAll, lv, ← lp]
    rw [g0, ev] at a3
    rw [a3, show (0#usize).val = 0 from rfl, pc, vb', eb, lp, Bits.count_of_size, S.taken _ _ lp]
    simp [R, hp]
  · have : count * t.partyList.length ≤ 2 ^ 22 * 128 := Nat.mul_le_mul few.le n128
    simp only [R, halfRow_length, r0.1, r0.2, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul, Nat.sub_zero]
    rw [mul_comm]; omega
  · rw [ev, r0.1, r0.2, Nat.sub_zero, rowsOf, List.flatMap_def, List.flatMap_def]
    exact congrArg _ (List.ext_getElem (by simp) fun p a _ => by simp [R, show p < t.partyList.length by simpa using a])
end AtRunState'
variable [X : Rust.Ext]
theorem sided_p : Sided field.Fp.Insts.Moulin_majority_fullOpenOpens fpLaws halfP false where
  column v g := (spec_ok _).2 (congrArg _ (List.map_congr_left fun a u => (ZMod.val_natCast_of_lt (g a u)).symm))
  val _ := rfl
  ext _ _ a b e := Prod.ext e (a.trans b.symm)
  sym f x e g o := ⟨by simpa [halfP, codeword, curve_apply, Prod.snd_sum] using Finset.sum_eq_zero fun k _ => by simp [show (x _).2 = 0 from o _],
    by simp [halfP, codeword, curve_apply, Prod.fst_sum]⟩
  bits := ⟨_, rfl, Bits.bits_p⟩
  taken n y hl := List.ext_getElem (by simp [halfRow, Bits.taken]) fun i a _ => by
    simp [halfRow, halfP, Bits.taken_unpack false hl (show i < _ by simpa using a)]
  other n y k := by simp [halfP, _root_.MoulinMajority.unpack, cat, span]
  modulus := rfl
  copy _ := rfl
  half _ := Iff.rfl
theorem sided_q : Sided field.Fq.Insts.Moulin_majority_fullOpenOpens fqLaws halfQ true where
  column v g := (spec_ok _).2 (congrArg _ (List.map_congr_left fun a u => (ZMod.val_natCast_of_lt (g a u)).symm))
  val _ := rfl
  ext _ _ a b e := Prod.ext (a.trans b.symm) e
  sym f x e g o := ⟨by simpa [halfQ, codeword, curve_apply, Prod.fst_sum] using Finset.sum_eq_zero fun k _ => by simp [show (x _).1 = 0 from o _],
    by simp [halfQ, codeword, curve_apply, Prod.snd_sum]⟩
  bits := ⟨_, rfl, Bits.bits_q⟩
  taken n y hl := List.ext_getElem (by simp [halfRow, Bits.taken]) fun i a _ => by
    simp [halfRow, halfQ, Bits.taken_unpack true hl (show i < _ by simpa using a)]
  other n y k := by simp [halfQ, _root_.MoulinMajority.unpack, cat, span]
  modulus := rfl
  copy _ := rfl
  half _ := Iff.rfl
end Refine.MoulinMajorityFull.Coordinator
