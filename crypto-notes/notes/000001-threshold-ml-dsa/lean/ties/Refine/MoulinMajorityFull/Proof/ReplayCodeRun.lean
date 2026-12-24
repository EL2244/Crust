import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundLong
import Refine.MoulinMajorityFull.Proof.ReplayCodeFirst
import Refine.MoulinMajorityFull.Proof.ReplayCodeMeets
open Common _root_.Rust MoulinMajority
open moulin_majority_full.coordinator.channel
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {B : replay.Inquiry} {I : Inquiry G} {p : Usize} {K : Kem}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop)

theorem start_short (X : Tables) (h : QuorumFits c t) (hn : (I.log.nonce t i).length = 64) {m}
    (e : (exec X (I.steps t K i).run (taped [])).2.out = some (some m)) : m.length ≤ 2 ^ 20 :=
  first_short X h.batch hn (by rw [seedsOf, pieces_seeds]; simpa using many_le h) e
def tail (p : Replay) : Option (Option Bytes) → core.result.Result Unit End →
    Result (core.result.Result (link.line.Stand (Option (alloc.vec.Vec U8)) Unit) End × Replay)
  | some (some m), _ => do
    let m ← vec m
    ok (.Ok (.Waiting (some m)), p)
  | some none, _ => ok (.Ok (.Waiting none), p)
  | none, .Ok _ => ok (.Ok (.Done ()), p)
  | none, .Err e => ok (.Err e, p)
def verdict (tape : List Got) : Option (Option Bytes) → Option Bytes → Mo (Next × List Got)
  | none, _ => pure (.ended, tape)
  | some (some m), some sent => if 2 ^ 60 ≤ m.length then failure else
      (fun h => (if h = sent then .met m else .differs, tape)) <$> compute (longHash m)
  | some (some m), none => if 2 ^ 60 ≤ m.length then failure else pure (.differs, tape)
  | some none, none => pure (.met [], tape)
  | some none, some _ => pure (.differs, tape)
variable [X : MoulinMajority.Rust.Ext]
theorem run_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : (I.disclosures i).length = disclosureLength t i)
    (hn : (I.log.nonce t i).length = 64) {r tape} (hr : ReplayIs t B.log I i r tape) (answer : Option (Option link.Reply)) {y l}
    (cl : Clean X.toTables (asked X.toTables (I.steps t K i).run (taped (tape ++ (answer.map gotOf).toList))))
    (ex : exec X.toTables (I.steps t K i).run (taped (tape ++ (answer.map gotOf).toList)) = (y, l)) (ns : y ≠ .spent) (st : y = .stop → l.out ≠ none)
    (short : ∀ m, l.out = some (some m) → m.length ≤ Usize.max)
    (brief : ∀ y p n, some (y, p, n) ∈ (answer.map gotOf).toList → y.length ≤ 2 ^ 44 ∧ p.length ≤ 2 ^ 44 ∧ n ≤ 32) :
    r.run answer ⦃ s r' => ReplayIs t B.log I i r' (tape ++ (answer.map gotOf).toList) ∧ match l.out with
      | some (some m) => ∃ v, s = .Ok (.Waiting (some v)) ∧ bytes v.val = m
      | some none => s = .Ok (.Waiting none)
      | none => s = .Ok (.Done ()) ∨ ∃ z, s = .Err z ⦄ := by
  replace brief : ∀ y p n, some (y, p, n) ∈ tape ++ (answer.map gotOf).toList → y.length ≤ 2 ^ 44 ∧ p.length ≤ 2 ^ 44 ∧ n ≤ 32 :=
    fun y p n m => (List.mem_append.1 m).elim (hr.tape ▸ hr.brief y p n) (brief y p n)
  generalize ht : tape ++ (answer.map gotOf).toList = tape' at *
  have hr' : ReplayIs t B.log I i { r with tape := tape' } tape' := ⟨hr.task, hr.group, hr.cls, hr.place, hr.nonce, hr.seeds, hr.keys, rfl, hr.deals, brief⟩
  have m := law G c t B.log I i _ tape' h e.log w hn hr' cl.points
  rw [ex] at m
  obtain ⟨z, L', run, el⟩ : ∃ z L', (do
      let l ← link.Link.replaying (taped tape') r.group r.place (alloc.vec.Vec.deref r.keys) r.deals
      batch.replayed_on l r.task r.class r.nonce r.seeds) = ok (z, L') ∧ (L'.line : Line) = l := by
    rcases y with (_ | _) | _ | _
    · obtain ⟨z, L', a, b, -⟩ := m; exact ⟨z, L', a, b⟩
    · obtain ⟨z, L', a, b, -⟩ := m; exact ⟨z, L', a, b⟩
    · obtain ⟨z, L', a, b, -⟩ := m (st rfl); exact ⟨z, L', a, b⟩
    · exact (ns rfl).elim
  have eq : r.run answer = (do
      let l ← link.Link.replaying (taped tape') r.group r.place (alloc.vec.Vec.deref r.keys) r.deals
      batch.replayed_on l r.task r.class r.nonce r.seeds) >>= fun x => tail { r with tape := tape' } (Line.out x.2.line) x.1 := by
    rw [bind_assoc_eq, ← ht, ← hr.tape]
    unfold Replay.run
    refine congrArg (Bind.bind _) (funext fun l => congrArg (Bind.bind _) (funext fun ⟨a, b⟩ => ?_))
    rfl
  rw [eq, run, bind_tc_ok]
  dsimp only
  rw [el]
  rcases eo : l.out with _ | _ | m
  · rcases z with _ | z
    · exact (spec_ok _).2 ⟨hr', .inl rfl⟩
    · exact (spec_ok _).2 ⟨hr', .inr ⟨z, rfl⟩⟩
  · exact (spec_ok _).2 ⟨hr', rfl⟩
  · exact spec_bind (vec_spec m (short m eo)) fun v hv => (spec_ok _).2 ⟨hr', v, rfl, hv⟩
def NextIs : replay.Replayed → Next → Prop
  | .Met m, .met m' => bytes m.val = m' | .Differs, .differs => True | .Ended, .ended => True | _, _ => False
theorem private_spec (h : QuorumFits c t) (e : InquiryIs c t B I) (hp : At t p i) (a : Usize) (ha : a.val < I.log.commons.length) :
    B.private_of a p ⦃ o => o.map (bytes ·.val) = I.log.privates.getD a.val (fun _ => none) i ∧ ∀ v ∈ o, v.val.length ≤ 2 ^ 44 ⦄ := by
  have := huge h
  have l1 := e.log.privates.length_eq; have l2 := e.log.count; have l3 := e.given.length_eq
  have lt := at_lt hp
  unfold replay.Inquiry.private_of
  step as ⟨x, hx⟩
  have kx := (List.forall₂_iff_get.1 e.log.privates).2 a.val (by omega) (by omega)
  have gx := (List.forall₂_iff_get.1 e.given).2 a.val (by omega) (by omega)
  simp only [List.get_eq_getElem, ← hx] at kx gx
  rw [List.getD_eq_getElem _ _ (by omega)]
  rcases kx with ⟨z, -, u⟩ | ⟨pl, od, -, -, u⟩
  · rw [if_pos (by scalar_tac), u]; exact (spec_ok _).2 ⟨rfl, nofun⟩
  obtain ⟨l, fl, el, sl⟩ := u p i hp
  have lo : x.odd.val.length = t.partyList.length := by simp [od]
  rw [if_neg (by scalar_tac)]
  step as ⟨o, ho⟩
  obtain rfl : o = none := by simp [ho, od]
  have ll := fl.length_eq; have lg := gx.length_eq
  have : replay.Inquiry.private_of_loop ⟨0#usize, x.parts.len⟩ B.given a p x.parts (alloc.vec.Vec.new U8) ⦃ v => bytes v.val = l.flatten ⦄ := by
    unfold replay.Inquiry.private_of_loop
    refine span_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = (l.take k).flatten) _ _ _ _ (by simp) rfl (fun k it it' v _ hk nx hs => ?_) fun it v nx hs => ?_
    · have hk : k.val < x.parts.val.length := by simpa using hk
      have pg := (List.forall₂_iff_get.1 fl).2 k.val hk (by omega)
      have sg := (List.forall₂_iff_get.1 gx).2 k.val (by omega) hk
      have tk := List.take_succ_eq_append_getElem (show k.val < l.length by omega)
      have sz : v.val.length + l[k.val].length ≤ 2 ^ 44 := by
        have := ((List.take_sublist (k.val + 1) l).flatten).length_le
        rw [tk, List.flatten_append, ← hs] at this; simp at this sl; omega
      simp only [List.get_eq_getElem] at pg sg
      simp only [replay.Inquiry.private_of_loop.body, nx, bind_tc_ok]
      step as ⟨q, hq⟩
      step as ⟨g, hg⟩
      step as ⟨o, ho⟩
      rw [← hq] at pg sg
      simp only [← hg, ← ho] at sg
      rw [tk, List.flatten_append, ← hs]
      cases q with
      | Bytes b =>
        obtain ⟨w, ew, hw⟩ := Option.map_eq_some_iff.1 pg
        obtain ⟨lw, rfl⟩ := List.getElem?_eq_some_iff.1 ew
        have := congrArg List.length hw
        rw [bytes_length] at this
        step as ⟨z, hz⟩
        step as ⟨r, hr⟩
        · simp [hz]; omega
        simp [hr, hz, ← hw, bytes]
      | Given gs s hh =>
        obtain ⟨z, u, w, ez, ew, hw⟩ := pg
        obtain ⟨z', u', rfl, ez'⟩ := sg
        obtain ⟨rfl, -⟩ : z = z' ∧ u = u' := by simpa using ez.symm.trans ez'
        have := congrArg List.length hw
        rw [bytes_length] at this
        simp only [deref_arc, ew, bind_tc_ok]
        step as ⟨r, hr⟩
        · simp; omega
        simp [hr, ← hw, bytes]
    · simp only [replay.Inquiry.private_of_loop.body, nx, bind_tc_ok]; exact (spec_ok _).2 (by simpa [ll] using hs)
  exact spec_bind this fun v hv => (spec_ok _).2 ⟨by rw [el, ← hv]; rfl, by rintro _ ⟨⟩; rw [← bytes_length, hv]; exact sl⟩
theorem next_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (hp : At t p i) (seat : replay.Waiting) {tape}
    (hr : ReplayIs t B.log I i seat.steps tape) (pv : seat.private.val.length ≤ 2 ^ 44) (flight : Usize) (f2 : 2 ≤ flight.val) (fl : flight.val ≤ I.log.sent.length) {b}
    (y : Yields X.toTables (I.next t K i tape (bytes seat.private.val) flight.val) b) :
    B.next seat p flight ⦃ n s' => NextIs n b.1 ∧ ReplayIs t B.log I i s'.steps b.2 ∧ s'.private.val = [] ⦄ := by
  have hi := mem_olds.1 (at_mem hp)
  obtain ⟨nn, -, hn, ln⟩ := spec_imp_exists (nonce_spec h e.log e.whole hp)
  have hn : (I.log.nonce t i).length = 64 := by rw [← hn, bytes_length, ln]
  obtain ⟨-, w2, -⟩ := e.whole
  replace w2 : I.log.sent.length ≤ I.log.commons.length + 1 := by omega
  have n : B.log.commons.val.length = I.log.commons.length := by simpa using congrArg List.length e.log.commons
  have ns := e.log.sent.length_eq
  have := huge h
  unfold Inquiry.next at y
  generalize hw : (I.log.privates.getD (flight.val - 2) (fun _ => none) i).getD (bytes seat.private.val) = own at y
  obtain ⟨⟨x, l⟩, u, y⟩ := y.bind
  obtain ⟨ex, cl⟩ := u.onTape
  have nsp : x ≠ .spent := by rintro rfl; exact y.failure
  have nst : x = .stop → l.out ≠ none := by
    rintro rfl u
    obtain ⟨_, _, _, out, _, _⟩ := l
    cases u; exact y.failure
  replace y : Yields X.toTables (verdict (tape ++ [some (I.log.commons.getD (flight.val - 2) [], own, flight.val - 1)]) l.out
      (I.log.sent.getD (flight.val - 1) (fun _ => none) i)) b := by
    generalize I.log.sent.getD (flight.val - 1) (fun _ => none) i = o at y ⊢
    obtain ⟨_, _, _, out, _, _⟩ := l
    rcases x with _ | _ | _
    · rcases out with _ | _ | _ <;> cases o <;> exact y
    · rcases out with _ | _ | _
      · exact (nst rfl rfl).elim
      all_goals cases o <;> exact y
    · exact (nsp rfl).elim
  unfold replay.Inquiry.next
  simp only [core.mem.replace]
  step as ⟨a0, ha0⟩
  refine spec_bind (private_spec h e hp a0 (by omega)) fun o ⟨ho, so⟩ => ?_
  refine spec_bind (Pₘ := fun pr => bytes pr.val = own ∧ pr.val.length ≤ 2 ^ 44) ?_ fun pr ⟨hpr, spr⟩ => ?_
  · rw [← hw, ← ha0, ← ho]
    cases o
    exacts [(spec_ok _).2 ⟨rfl, pv⟩, (spec_ok _).2 ⟨rfl, so _ rfl⟩]
  step as ⟨a, ha⟩
  step as ⟨cm, hc⟩
  simp only [clone_arc, bind_tc_ok]
  step as ⟨a1, h1⟩
  have eg : (Option.map gotOf (some (some ⟨cm, pr, a1⟩))).toList =
      [some (I.log.commons.getD (flight.val - 2) [], own, flight.val - 1)] := by
    rw [← e.log.commons, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, hc, ← h1, ← hpr]; simp only [ha]; rfl
  have short (m) (u : l.out = some (some m)) : m.length < 2 ^ 60 := by
    rw [u] at y
    by_contra z
    generalize I.log.sent.getD (flight.val - 1) (fun _ => none) i = o at y
    cases o <;> (rw [verdict, if_pos (by omega)] at y; exact y.failure)
  refine spec_bind (run_spec law h e (w i hi) hn hr _ (eg ▸ cl) (eg ▸ ex.symm) nsp nst (fun m u => by have := short m u; omega) fun y' p' n' m => ?_) ?_
  · rw [eg, List.mem_singleton] at m
    cases m
    have := e.log.short
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact ⟨e.log.brief _ (List.getElem_mem _), by simpa [← hpr] using spr, by omega⟩
  rintro ⟨s, r'⟩ ⟨hr', hs⟩
  rw [eg] at hr'
  have sent : ∀ {β} (k : Option (Array U8 64#usize) → Result β) (P : β → Prop), (∀ o, o.map (bytes ·.val) = I.log.sent.getD (flight.val - 1) (fun _ => none) i →
      k o ⦃ P ⦄) → (do
        let i2 ← flight - 1#usize
        let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec (Option (Array U8 64#usize)))) B.log.sent i2
        let o ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option (Array U8 64#usize))) v1 p
        k o) ⦃ P ⦄ := by
    intro β k P u
    step as ⟨i2, h2⟩
    step as ⟨v1, hv⟩
    have r := (List.forall₂_iff_get.1 e.log.sent).2 i2.val (by omega) (by omega)
    simp only [List.get_eq_getElem, ← hv] at r
    obtain ⟨lt, ev⟩ := map_at r hp
    step as ⟨o, ho⟩
    exact u o (by rw [ho, ev, ← h2, List.getD_eq_getElem _ _ (by omega)])
  rcases eo : l.out with _ | _ | m <;> rw [eo] at y hs <;> dsimp only at hs
  · obtain rfl := Yields.pure y
    rcases hs with rfl | ⟨z, rfl⟩ <;> exact (spec_ok _).2 ⟨trivial, hr', rfl⟩
  · subst hs
    refine sent _ _ fun o ho => ?_
    rw [← ho] at y
    cases o <;> obtain rfl := Yields.pure y
    exacts [(spec_ok _).2 ⟨rfl, hr', rfl⟩, (spec_ok _).2 ⟨trivial, hr', rfl⟩]
  · obtain ⟨v, rfl, rfl⟩ := hs
    have sh := short _ eo
    refine sent _ _ fun o ho => ?_
    rw [← ho] at y
    cases o with
    | none =>
      simp only [Option.map_none, verdict, if_neg sh.not_ge] at y
      obtain rfl := Yields.pure y
      exact (spec_ok _).2 ⟨trivial, hr', rfl⟩
    | some d =>
      simp only [Option.map_some, verdict, if_neg sh.not_ge] at y
      obtain ⟨z, u, rfl⟩ := y.map
      obtain rfl := u.compute (Cf.computes_longHash _)
      dsimp only
      refine spec_bind (hash_long_spec (spells_toStr "message" (by decide +kernel)) _) fun a2 h2 => ?_
      have h2 : bytes a2.val = X.hashed "message" (X.longParts (bytes v.val)) := by rw [h2, Code.deref_val]; exact bytes_arr 64#usize _
      rw [Code.array_eq, bind_tc_ok, ← h2]
      by_cases q : bytes a2.val = bytes d.val
      · rw [if_pos q, decide_eq_true (by rw [Rust.fixed, Rust.fixed, q]), if_pos rfl]; exact (spec_ok _).2 ⟨rfl, hr', rfl⟩
      · rw [if_neg q, decide_eq_false fun u => q (by rw [(fixed_inj a2.property d.property).1 u]), if_neg Bool.false_ne_true]
        exact (spec_ok _).2 ⟨trivial, hr', rfl⟩
theorem follow_spec (law : Replays X K) (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (hp : At t p i) (last : Usize)
    (hl : last.val ≤ I.log.sent.length) (seat : replay.Waiting) {tape} (hr : ReplayIs t B.log I i seat.steps tape) (pv : seat.private.val.length ≤ 2 ^ 44) {b}
    (y : Yields X.toTables (I.follow t K i (last.val - 2) 3 tape (bytes seat.private.val)) b) :
    B.follow seat p last ⦃ o => o.map (·.val) = b ∧ ∀ n ∈ b, 3 ≤ n ∧ n ≤ last.val ⦄ := by
  have := e.log.short; have := big
  unfold replay.Inquiry.follow replay.Inquiry.follow_loop
  refine loop.spec_decr_nat (fun x => last.val + 1 - x.2.val) (fun x => 3 ≤ x.2.val ∧ x.1.private.val.length ≤ 2 ^ 44 ∧ ∃ tape, ReplayIs t B.log I i x.1.steps tape ∧
    Yields X.toTables (I.follow t K i (last.val + 1 - x.2.val) x.2.val tape (bytes x.1.private.val)) b) _ _ _ ?_
    ⟨by simp, pv, tape, hr, by rwa [show last.val + 1 - (3#usize).val = last.val - 2 by simp]⟩
  rintro ⟨s, f⟩ ⟨f3, pv, tape, hr, y⟩
  dsimp only at f3 pv hr y
  simp only [replay.Inquiry.follow_loop.body]
  split
  · rename_i le
    have le : f.val ≤ last.val := (UScalar.le_equiv ..).1 le
    rw [show last.val + 1 - f.val = last.val - f.val + 1 by omega, Inquiry.follow] at y
    obtain ⟨⟨n', tape'⟩, u, y⟩ := y.bind
    refine spec_bind (next_spec law h e w hp s hr pv f (by omega) (by omega) u) ?_
    rintro ⟨n, s'⟩ ⟨hn, hr', hz⟩
    dsimp only at hn hr' hz ⊢
    cases n <;> cases n' <;> try exact hn.elim
    · step as ⟨f1, h1⟩
      refine ⟨by omega, by simp [hz], ⟨tape', hr', ?_⟩, by omega⟩
      rwa [hz, h1, show last.val + 1 - (f.val + 1) = last.val - f.val by omega]
    · obtain rfl := Yields.pure y
      exact (spec_ok _).2 ⟨rfl, by simp; omega⟩
    · obtain rfl := Yields.pure y
      exact (spec_ok _).2 ⟨rfl, by simp⟩
  · rename_i le
    have le : ¬ f.val ≤ last.val := (UScalar.le_equiv ..).not.1 le
    rw [show last.val + 1 - f.val = 0 by omega, Inquiry.follow] at y
    obtain rfl := Yields.pure y
    exact (spec_ok _).2 ⟨rfl, by simp⟩
end Rc
end Refine.MoulinMajorityFull.Coordinator
