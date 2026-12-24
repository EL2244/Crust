import Refine.MoulinMajorityFull.Proof.BatchEarlyPure
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateEarly
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateOnline
import Refine.MoulinMajorityFull.Proof.DealSend
open Common MoulinMajority MoulinMajority.ByteBlame
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : coordinator.Relay} {D : RunState G} {b : Board G} {k : Cargo}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open MoulinMajority.ByteBlame.Road (Batch)
namespace AtRunState'
variable {X : Tables}
theorem word_early (h : Before D) : (D.l.n = 1 → Computes X D.word D.nu) ∧ (D.l.n = 2 → Computes X D.word D.dr) := by
  unfold RunState.word; dsimp only
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [if_neg (by simp [h.attempts]), if_pos n]; exact computes_pure _
  · rw [if_neg (by simp [h.attempts]), if_neg (by omega), if_pos n]; exact computes_pure _
theorem word_last (hb : Batch D.l.task) (h : Before D) (n : D.l.n = 1 ∨ D.l.n = 2) (cb : Computes X D.boarding b) (sd : b.Sound D.l.task) (br : b.Brings D.l.task k) :
    let w := if D.l.n = 1 then D.nu else D.dr
    b.fields.length = (if D.l.n = 1 ∧ D.l.task.slots ≠ 0 then 2 else 3) + 1 ∧
      bytesOf (·.common D.l.task) b.fields (if D.l.n = 1 ∧ D.l.task.slots ≠ 0 then 2 else 3) k.common = w ∧ (cutCommon D.l k.common).word = w := by
  obtain ⟨w, hw, eb⟩ := boarding_eq cb
  have bf : b.fields = D.l.fields := by rw [eb]
  have ew : b.word = if D.l.n = 1 then D.nu else D.dr := by
    rw [show b.word = w by rw [eb]]
    rcases n with n | n
    · rw [if_pos n]; exact computes_eq hw ((word_early h).1 n)
    · rw [if_neg (by omega)]; exact computes_eq hw ((word_early h).2 n)
  have wl : b.word.length = 64 := by rw [ew]; split_ifs; exacts [h.nu, h.dr]
  have ft := common_fits hb sd br
  obtain ⟨l', m, lt, ef, -, ec, cut⟩ := cut_cargo hb sd bf br
  obtain ⟨pre, F, pl, nw, nc⟩ : ∃ pre, D.l.fields = pre ++ [.word 64] ∧ pre.length = (if D.l.n = 1 ∧ D.l.task.slots ≠ 0 then 2 else 3) ∧
      (∀ f ∈ pre, ∀ c, f ≠ .word c) ∧ ∀ e, Field.clear e ∉ D.l.fields := by
    rw [Link.fields, if_pos h.attempts]
    obtain ⟨S, key, ⟨K, _ | k, v⟩, e⟩ := hb.form <;> rcases n with n | n <;> rw [e, n] <;>
      first
      | exact ⟨[_, _, _], rfl, by simp [Task.slots], by simp, by simp [Task.rounds]⟩
      | exact ⟨[_, _], rfl, by simp [Task.slots], by simp, by simp [Task.rounds]⟩
  intro w; rw [show w = b.word from ew.symm, ← pl]
  refine ⟨by simp [bf, F], ?_, ?_⟩
  · obtain ⟨p, e⟩ : ∃ p, k.common = p ++ b.word := by
      rw [ec, Board.cargo, Board.common, bf, F, List.zipIdx_append, List.flatMap_append]
      exact ⟨_, by simp; rfl⟩
    rw [CommonFits, bf, F, e, formsOf, List.flatMap_append, formsSize_append] at ft
    have one : formsSize (Field.common D.l.task (.word 64)) = 64 := by simp [formsSize, Field.common, Form.size]
    simp only [List.flatMap_cons (xs := []), List.flatMap_nil, List.append_nil, one, List.length_append, wl] at ft
    rw [bytesOf, bf, F, e, show fieldForms (·.common D.l.task) (pre ++ [.word 64]) pre.length = Field.common D.l.task (.word 64) by simp [fieldForms], one,
      List.take_left' rfl, List.drop_left' (by simpa [formsOf] using (Nat.add_right_cancel ft).symm), List.take_of_length_le wl.le]
  · rw [cut, said_plain (bf ▸ nc), Cut.word, Cut.find, Road.csOf', ef, F, List.zipIdx_append, List.flatMap_append, List.map_append,
      List.findSome?_append, List.findSome?_eq_none_iff.2]
    · simp [Road.csAt]
    · intro y u
      obtain ⟨z, u', rfl⟩ := List.mem_map.1 u
      clear u
      obtain ⟨⟨f, a⟩, v, u⟩ := List.mem_flatMap.1 u'
      have := nw f (List.fst_mem_of_mem_zipIdx v)
      cases f <;> simp only [Road.csAt, List.mem_singleton, List.mem_map, List.not_mem_nil] at u <;>
        first | exact (this _ rfl).elim | (subst u; rfl) | (obtain ⟨_, -, rfl⟩ := u; rfl)
theorem audit_asked (e : RunStateIn tt d D) (h : Before D) (n : D.l.n = 2) (cb : Computes X D.boarding b) (sd : b.Sound D.l.task) {v l}
    (ex : exec X ((RunState.oneRound false .other).run D).run (runStateLine tt d) = (.ok (.ok v), l)) :
    (.inr (.g (label "audit") (encode [D.l.sid, D.dr])) : Point) ∈ pointsAsked X ((RunState.oneRound false .other).run D).run (runStateLine tt d) := by
  obtain ⟨w, -, eb⟩ := boarding_eq cb
  have last : b.last = false := by rw [eb]; simp [h.attempts]
  rw [send_run] at ex ⊢
  rw [exec_prg_bind, show exec X (D.lively .other).boarding.run _ = _ from cb _, line_clear e.clear] at ex
  refine asked_right (p := (D.lively .other).boarding) cb ?_
  rw [line_clear e.clear]
  cases hp : d.channel.past with
  | nil => rw [hp] at ex; cases ex
  | cons c rest =>
    rw [hp] at ex
    by_cases br : b.Brings D.l.task (cargoAt tt d.channel.taken c)
    swap
    · replace ex : exec X ((RunState.landing b false (cargoAt tt d.channel.taken c).got).run D).run _ = _ := ex
      rw [landing_spent br] at ex; cases ex
    have wd := (word_last e.group.batch h (.inr n) cb sd br).2.2
    rw [if_neg (by omega)] at wd
    show _ ∈ pointsAsked X ((RunState.landing b false (cargoAt tt d.channel.taken c).got).run D).run _
    unfold RunState.landing Cargo.got
    simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
    rw [if_neg (not_not.2 br), last, if_neg Bool.false_ne_true]
    simp only [n, wd, OfNat.ofNat_ne_zero, if_false, if_true, up, StateT.run_bind, StateT.run_lift, LawfulMonad.bind_assoc, pure_bind]
    exact asked_right (Lifted.computes_hashAt _ _) (asked_left _ List.mem_cons_self)
theorem meets_good {T L β} {line : L → Line} {kind : T → Halt → Prop} {c : Result (T × L)} {p : Prg β} {l R} (m : Meets X line kind c p l R) {z}
    (r : Risky z) (u : ∀ v l', exec X p.run l = (.ok (.ok v), l') → z ∈ pointsAsked X p.run l) :
    Meets X line kind c p l fun t L v => R t L v ∧ ¬ Bad X z := fun hg => by
  have h := m hg
  rcases he : exec X p.run l with ⟨(e | v) | _ | _, l'⟩ <;> rw [he] at h
  · exact h
  · obtain ⟨t, L', h1, h2, h3⟩ := h; exact ⟨t, L', h1, h2, h3, hg z (u v l' he) r⟩
  · exact h
  · trivial
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem dy_spec (hw : System.Platform.numBits = 64) (hd : Slice (alloc.vec.Vec U8)) {e : Bytes} {n : ℕ} (eh : owned hd.val = [e])
    (le : e.length = Form.size [(true, n)]) (few : n < 2 ^ 22) : batch.early_loop0 ⟨0#usize, hd.len⟩ hd (alloc.vec.Vec.new field.Fq) ⦃ dy =>
      Audit.Tab Audit.IsQ dy.val n fun k => (MoulinMajority.unpack [(true, n)] e k).2 ⦄ := by
  have big := Out.wide hw
  have hl : hd.val.length = 1 := by simpa [owned] using congrArg List.length eh
  unfold batch.early_loop0
  refine Plan.span_loop _ (fun k r => if k = 0 then r.val = [] else Audit.Tab Audit.IsQ r.val n fun k => (MoulinMajority.unpack [(true, n)] e k).2) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro k it it' r _ hk nx hr
    have k0 : k.val = 0 := by simp [hl] at hk; omega
    rw [if_pos k0] at hr
    simp only [batch.early_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, ev⟩
    have ee : bytes v.val = e := by
      have := congrArg (·[0]?) eh
      simp only [owned, List.getElem?_map, List.getElem?_eq_getElem (show 0 < hd.val.length by omega)] at this
      simpa [ev, k0] using this
    have vl : v.val.length = Form.size [(true, n)] := by rw [← le, ← ee]; simp [bytes]
    refine spec_bind (Bits.read_q v.deref (by simpa using vl) (by rw [Plan.deref_val, vl, Bits.size_one]; simp [width]; omega)) fun w hw => ?_
    rw [Plan.deref_val, ee] at hw
    obtain ⟨a1, a2⟩ := Bits.holdsQ_iff.1 hw
    have wl : w.val.length = n := by simpa [Bits.wordsOf] using congrArg List.length a2
    refine spec_bind (pts_vec_extend_spec _ (fun _ => rfl) r w.deref (by simp [hr, wl]; omega)) fun r' er => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [if_neg (by omega), er, hr, Plan.deref_val, List.nil_append]
    exact Audit.tab_of_map (L := fqLaws) a1 (a2.trans (by simp [Bits.wordsOf, Function.comp_def]))
  · intro it r nx hr
    simp only [batch.early_loop0.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rwa [if_neg (by simp [hl])] at hr
theorem images_word (hw : System.Platform.numBits = 64) (k0 : D.l.task.slots = 0) (h : Before D) (n : D.l.n = 3) {pk : fips.PublicKey} {T}
    (hk : PublicKeyIs pk D.key.rho (X.ora (.a D.key.rho)) T) {drawn : audit.Drawn} (hd : Audit.DrawnIs drawn D.l.task D.drawn.audited D.drawn.rows)
    {dy : alloc.vec.Vec field.Fq} (hy : Audit.Tab Audit.IsQ dy.val (5632 * D.l.task.attempts) D.dy) {images v}
    (ei : batch.images_of pk dy.deref drawn.live.deref = ok images) (ev : wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar images.deref = ok v) :
    Computes X.toTables D.word (bytes v.val) := by
  have big := Out.wide hw
  have cd := cands_plain k0
  replace hd := hd.toDrawnOf
  rw [audits_plain k0] at hd
  have most := hd.most
  have live' := hd.live; have within := hd.within
  rw [← two_mul] at live' within
  have ll : drawn.live.val.length = D.l.task.attempts := by
    have := congrArg List.length live'
    rw [nats, List.length_map] at this
    have c := Finset.card_sdiff_of_subset within
    rw [this, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), show ((List.range _).filter (· ∉ D.drawn.audited)).toFinset =
      Finset.range (2 * D.l.task.attempts) \ D.drawn.audited by ext; simp, c, hd.card, Finset.card_range]; omega
  have im := of_spec ei (Batch.images_of_spec hk (K := 2 * D.l.task.attempts) (dyv := D.dy) (by rw [Plan.deref_val, ← mul_assoc]; exact hy) (live := drawn.live.deref)
    (fun j hj => by
      have : drawn.live.deref.val[j].val ∈ nats drawn.live.val := List.mem_map_of_mem (by simpa using List.getElem_mem hj)
      rw [live'] at this; exact List.mem_range.1 (List.mem_filter.1 this).1) (by rw [Plan.deref_val, ll]; omega))
  rw [Plan.deref_val, ll, show drawn.live.val.map (·.val) = _ from live'] at im
  unfold RunState.word; dsimp only
  rw [if_neg (by simp [h.attempts]), if_neg (by omega), if_neg (by omega), if_neg (not_not.2 k0), if_pos n]
  refine (?_ : _ = bytes v.val) ▸ (computes_ora (.a D.key.rho)).map _
  refine (of_spec ev (Bits.write_q (n := 1536 * D.l.task.attempts) (Bits.holdsQ_iff.2 ⟨fun a u => ?_, ?_⟩) (by omega))).symm
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show a ∈ images.val by simpa using u); exact (im.2 j hj).1
  · rw [Plan.deref_val]
    refine List.ext_getElem (by simp [Bits.wordsOf, im.1]) fun j a _ => ?_
    have hj : j < images.val.length := by simpa using a
    have jl : j / 1536 < ((List.range (2 * D.l.task.attempts)).filter (· ∉ D.drawn.audited)).length := by
      rw [← live', nats, List.length_map, ll]; rw [im.1] at hj; omega
    rw [List.getElem_map, show fqOf images.val[j] = _ from (im.2 j hj).2]
    simp only [Bits.wordsOf, Batch.imagesOf, byAttempt, ofQ, candidateOf, cd, List.getElem?_eq_getElem jl, List.getD_eq_getElem?_getD, List.getElem_map, List.getElem_range,
      if_true, ZMod.natCast_val, ZMod.cast_id', id, Option.elim, Option.getD_some]
    rfl
end Refine.MoulinMajorityFull.Coordinator
