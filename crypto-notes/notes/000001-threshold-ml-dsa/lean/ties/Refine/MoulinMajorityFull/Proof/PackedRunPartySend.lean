import Refine.MoulinMajorityFull.Proof.LinkFormed
import Refine.MoulinMajorityFull.Proof.LinkSendSpec
import Refine.MoulinMajorityFull.Proof.PackedRunPartyAt
import Refine.MoulinMajorityFull.Proof.PackedRunPartyHead
import Refine.MoulinMajorityFull.Proof.PackedRunPartySizes
open _root_.Rust MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun.Party
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Common
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}
variable {x₀ x : link.Link} {H₀ H : Here G} {n : ℕ}

omit X in
theorem sum_le {α : Type} {F : List α} (h4 : F.length ≤ 4) {g : α → ℕ} {b : ℕ} (h : ∀ f ∈ F, g f ≤ b) : (F.map g).sum ≤ 4 * b :=
  (List.sum_le_card_nsmul _ b fun x m => by obtain ⟨f, mf, rfl⟩ := List.mem_map.1 m; exact h f mf).trans
    (by simpa using Nat.mul_le_mul_right b h4)
omit X in
theorem rows_le {F : List (MoulinMajority.Field G)} (h4 : F.length ≤ 4) {φ : MoulinMajority.Field G → List (Form × ℕ)} (h : ∀ f ∈ F, Tame (φ f)) :
    sizeOf' (F.flatMap φ) ≤ 2 ^ 45 ∧ Loops.piecesCount (F.flatMap φ) ≤ 2 ^ 13 := by
  have a : sizeOf' (F.flatMap φ) = (F.map fun f => sizeOf' (φ f)).sum := by simp [sizeOf', List.map_flatMap, List.flatMap_def, List.sum_flatten, Function.comp_def]
  have b : Loops.piecesCount (F.flatMap φ) = (F.map fun f => Loops.piecesCount (φ f)).sum := by
    simp [Loops.piecesCount, List.map_flatMap, List.flatMap_def, List.sum_flatten, Function.comp_def]
  have := sum_le h4 fun f m => (h f m).size.1; have := sum_le h4 fun f m => (h f m).size.2
  omega
omit X in
theorem audited_facts {s : MoulinMajority.Stream} : ∀ (k : ℕ) (l : List ℕ) (start : ℕ), l.Nodup → Audit.Served s k l.length start →
    (audited s k l start).1.card = k ∧ ∀ c ∈ (audited s k l start).1, c ∈ l
  | 0, _, _, _, _ => ⟨rfl, nofun⟩
  | k + 1, l, start, nd, ⟨u, h⟩ => by
    have lt := (Audit.head_lt u).1
    obtain ⟨a, b⟩ := audited_facts k (l.eraseIdx ((s.kept l.length start).headD 0).1) _ (nd.eraseIdx _)
      (by rw [List.length_eraseIdx_of_lt lt]; exact h)
    simp only [audited, List.getD_eq_getElem _ _ lt]
    refine ⟨(Finset.card_insert_of_notMem fun m => ?_).trans (by rw [a]), fun c m => ?_⟩
    · obtain ⟨i, hi, ne, e⟩ := List.mem_eraseIdx_iff_getElem.1 (b _ m)
      exact ne (nd.getElem_inj_iff.1 e)
    · exact (Finset.mem_insert.1 m).elim (fun e => e ▸ List.getElem_mem lt) fun m => List.mem_of_mem_eraseIdx (b c m)
omit X in
theorem dither_congr (r : Row) {s s' : ℕ → MoulinMajority.Stream} (h : ∀ j < 8, s j = s' j) : ditherOf r s = ditherOf r s' := by
  simp only [ditherOf, drawGa, Prod.mk.injEq, after]
  exact ⟨funext fun i => by rw [h _ (by omega)], funext fun i => by rw [h _ (by omega)]⟩
theorem At.fields (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) : (H.staged .other).l.fields = H₀.l.task.rounds.getD (n - 1) [] := by
  have := h.count.1
  simp only [Here.staged, Link.fields, h.frame.attempts, hS.attempts, h.frame.t, if_true]
  congr 1; omega
omit X in
theorem reply_cons (H : Here G) (r : Broadcast G) (H' : Here G) (e : H'.past = r :: H.past) (j : ℕ) (h1 : 1 ≤ j) :
    H'.reply j = if j = H.past.length + 1 then r else H.reply j := by
  unfold Here.reply
  rw [e, List.reverse_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy j (H.past.length + 1) with c | c | c
  · rw [if_neg (by omega), List.getElem?_append_left (by simp; omega)]
  · rw [if_pos c, List.getElem?_append_right (by simp; omega)]; simp [c]
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

structure Staged (fs : alloc.vec.Vec wire.Field) (H : Here G) (ld : link.received.Received) (y : Landing G) (H' : Here G) : Prop where
  (out : SendOutC fs ld H' y) (frame : HeadFrame H H' false y) (sets : Sets H H' y) (held : ∀ e ∈ ld.held.val, e.val = [])
  (fields : { H'.l with n := y.n }.fields = (H.staged .other).l.fields)

theorem send_party (hS : Start x₀ H₀) (h : At x₀ H₀ n x H) (h17 : n ≤ 17) {fs : alloc.vec.Vec wire.Field}
    {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {b : Message G} {echo : Finset (Party G)} {lists kept : Bool}
    (hf : List.Forall₂ (FieldIs H₀.l.task (n - 1) kept) fs.val (codeFields (H₀.l.task.rounds.getD (n - 1) [])))
    (thin : ∀ c ∈ fs.val, c.entry.val.length ≤ 5 ∧ c.other_entry.val.length ≤ 5) (len : dt.val.length = fs.val.length)
    (sent : ∀ i (hi : i < fs.val.length) f, (codeFields (H₀.l.task.rounds.getD (n - 1) []))[i]? = some f → H₀.l.party ∈ f.senders H₀.l.task →
      Yields X.toTables ((H.staged .other).entry b f) (bytes (dt.val[i]'(len ▸ hi)).val))
    (he : (∃ f ∈ H₀.l.task.rounds.getD (n - 1) [], Tagged f = true) → echo = Packed.echo H₀.l.task H₀.l.party)
    (hl : lists = true → ∃ f, firstListed H₀.l.task (H₀.l.task.rounds.getD (n - 1) []) H₀.l.party = some f ∧
      PackedField f ∧ cut (Form.span (f.entry H₀.l.task H₀.l.party)) (b.entry H₀.l.party) = b.entry H₀.l.party) :
    Meets X.toTables (·.line) endKind (x.exchange fs dt) (((partyRole X.K).oneRound b echo lists false .other).run H) x.line fun r x' v =>
      ∃ ld y H', r = .Ok ld ∧ v.1 = .done (y.r, y.lst) ∧ v.2 = tailed H' y ∧ At x₀ H₀ (n + 1) x' v.2 ∧ Staged fs H ld y H' := by
  obtain ⟨c1, c2⟩ := h.count
  have et := h.frame.t; have es := h.frame.party
  have ht := hS.packed
  have big := wide_max hS.wide
  have eF := h.fields hS
  have sh := shape_at ht (n := n - 1) (by omega) (by omega)
  have new := (Packed.sizes G _ ht).sizes.2.2.2.2.2.2.2.2.2
  have all : (allParties H₀.l.task).length ≤ 128 := by have := olds_len ht; simpa [allParties, Task.receiverList, new] using this
  have en : n - 1 = H.l.n := by omega
  have sub : ∀ j ∈ holders H₀.l.task true, j ∈ H₀.l.task.partyList := fun j m =>
    (Finset.mem_sort _).2 ((Packed.sizes G _ ht).sizes.2.2.2.2.2.2.1 ((Finset.mem_sort _).1 m))
  have nd : H₀.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have key (hb : H.bare = false) (j) (m : j ∈ H₀.l.task.partyList) (ne : j ≠ H₀.l.party) : (H.keys j).length = 64 := by
    rw [h.frame.keys]; exact hS.keys (h.frame.bare ▸ hb) j ((List.mem_erase_of_ne ne).2 m)
  have hC : RoundC X.toTables fs dt H b echo lists false .other := by
    refine ⟨by rw [eF, et]; exact sh.cleared, ⟨kept, by rw [eF, et, ← en]; exact hf⟩, len, by rw [eF, et, es]; exact sent,
      fun i hi f e m => ?_, ?_, ?_, ?_⟩
    · have y := sent i hi f (eF ▸ e) (et ▸ es ▸ m)
      have mf := (codeFields_sub _).subset (List.mem_of_getElem? e)
      rw [← bytes_length]
      refine entry_length X.toTables (H.staged .other) b f m (fun e => ?_) (fun _ _ e => ?_) (fun _ _ e => absurd e (show H.l.n ≠ 0 by omega))
        (fun s e h2 => ?_) y
      · subst e; rw [eF, rounds_pk ht.packed] at mf; interval_cases n <;> simp at mf
      · subst e; rw [eF, rounds_pk ht.packed] at mf; interval_cases n <;> simp at mf
      · subst e
        have h2 : 2 ≤ H.l.n := h2
        rw [eF, rounds_pk ht.packed] at mf
        have : n = 4 ∧ s = H₀.l.task.rounders.sort (· ≤ ·) := by interval_cases n <;> simp at mf <;> first | omega | exact ⟨rfl, mf⟩
        obtain ⟨rfl, rfl⟩ := this
        obtain ⟨-, a2, a3⟩ := h.audited le_rfl
        have sd := hS.seeded (by simpa [Field.senders, es] using m)
        refine ⟨a2, fun c mc => ?_⟩
        have lt : c < H₀.seeds.length := by rw [sd.1, ← et]; exact a3 c mc
        show (H.seeds.getD c []).length = 64
        rw [h.frame.seeds, List.getD_eq_getElem _ _ lt]; exact sd.2 _ (List.getElem_mem _)
    · intro f mf _ tc hb
      rw [eF] at mf
      obtain ⟨w, φ, ψ, rfl, -⟩ := sh.echo f mf (by cases f <;> first | rfl | simp [tagCount] at tc)
      refine ⟨by omega, fun j mj => ?_⟩
      rw [es] at mj
      have := ((Finset.sort_nodup _ _).mem_erase_iff (l := holders H₀.l.task true)).1 mj
      exact key hb j (sub j this.2) this.1
    · intro cr i hi w xf e
      have mf := (codeFields_sub _).subset (List.mem_of_getElem? e)
      rw [eF] at mf
      obtain ⟨_, _, _, e, -⟩ := sh.echo _ mf rfl; cases e
    · rw [eF]
      exact named_plain hf rfl fun A B u v m => by
        obtain ⟨_, _, _, e, -, g⟩ := sh.echo _ ((codeFields_sub _).subset m) rfl; cases e; exact g rfl
  have src (f) (mf : f ∈ H₀.l.task.rounds.getD (n - 1) []) (tg : Tagged f = true) (j) (m : j ∈ f.sources H₀.l.task H₀.l.party) :
      j ∈ H₀.l.task.partyList ∧ j ≠ H₀.l.party ∧ H₀.l.party ∈ H₀.l.task.signers := by
    obtain ⟨w, φ, ψ, rfl, -⟩ := sh.echo f mf tg
    obtain ⟨a, c⟩ := List.mem_filter.1 m
    have := ((Finset.sort_nodup _ _).mem_erase_iff (l := holders H₀.l.task true)).1 (of_decide_eq_true c)
    exact ⟨a, this.1.symm, (Finset.mem_sort _).1 this.2⟩
  have hO : RoundOkS H .shows b echo lists false .other := by
    refine ⟨?_, eF ▸ sh.tagged, ?_, ?_, listsPass_of _ _ _ _ _ _ _ (fun l _ => by rw [eF, et, es]; exact hl l) nofun,
      ⟨fun a => ⟨(h.link.showing rfl).1, by omega, (h.link.showing rfl).2.2, nofun, a.2⟩, fun a => ⟨rfl, a.2.2.2.2⟩⟩⟩
    · unfold HasReply
      rw [eF, List.any_eq_false]
      intro f mf
      cases f with
      | echo w a b' φ ψ =>
        obtain ⟨_, _, _, e, g, -⟩ := sh.echo _ mf rfl; cases e
        have : (H.staged .other).l.task.slots ≠ 0 := et ▸ ht.packed
        simp only [decide_eq_true_eq, this, g, or_self, and_false, not_false_eq_true]
      | toCoordinator => simp [show (H.staged .other).l.attempts = 0 from h.frame.attempts.trans hS.attempts]
      | _ => simp
    · rw [eF]; refine le_trans ?_ sh.listed
      exact (List.monotone_filter_right _ fun f e => (Bool.and_eq_true _ _ ▸ e).1).length_le
    · rw [eF, et, es]
      intro f mf tg j m _
      obtain ⟨a, -, c⟩ := src f mf tg j m
      rw [he ⟨f, mf, tg⟩, Packed.echo, if_pos c]; exact (Finset.mem_sort _).1 a
  have hW : FormFits fs H .other := by
    refine ⟨by rw [et]; omega, fun c m => ?_, fun _ _ => .inr (et ▸ new), ?_⟩
    · have := thin c m; rw [et]; exact (Nat.mul_le_mul all (show _ ≤ 43 by omega)).trans (by omega)
    · rw [eF]
      have := sum_le sh.short (b := 2 ^ 44) (g := fun f => if H.l.party ∈ f.senders H.l.task then
        entrySize (H.staged .other).l H.l.party f + 32 * tagCount H.l.task H.l.party f else 0) fun f m => by
          split; exacts [et ▸ (sh.mild f m).sent _ _ et, Nat.zero_le _]
      omega
  have rp (bare : Bool) := rows_le (F := replyFieldsOf bare (H₀.l.task.rounds.getD (n - 1) [])) (φ := privateForms H₀.l.task H₀.l.party)
    (by unfold replyFieldsOf; split; exacts [(List.length_filter_le _ _).trans sh.short, sh.short])
    fun f m => (sh.mild f (by unfold replyFieldsOf at m; split at m; exacts [List.mem_of_mem_filter m, m])).part _
  have rc := rows_le (φ := (·.common H₀.l.task)) sh.short fun f m => (sh.mild f m).common
  have hT : TradeFits fs H .shows .other := by
    refine ⟨?_, fun ⟨c, m, e⟩ => ?_, fun bare => ?_, fun bare => ?_, ?_, fun _ => ?_, eF ▸ sh.first, fun _ => ?_, fun hb => ?_, fun _ _ _ => by omega⟩
    · obtain ⟨f, m, ne⟩ := sh.head
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      have a := hf.get (hf.length_eq ▸ hi) hi
      exact ⟨_, List.get_mem _ ⟨i, hf.length_eq ▸ hi⟩, fun e => ne (a.1.symm.trans (by rw [e]; rfl))⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact absurd e ((hf.get hi (hf.length_eq ▸ hi)).2.1 new).1
    · rw [eF, et, es]; have := rp bare; exact ⟨by omega, by unfold formsOf; omega⟩
    · rw [eF, et, es]; have := rp bare; unfold formsOf; omega
    · rw [h.frame.seeds, et, es, h.frame.runs]; exact hS.showLen
    · rw [et, es, h.frame.runs]; exact hS.runs
    · rw [eF, et, es]
      intro f mf tg
      obtain ⟨w, φ, ψ, rfl, -⟩ := sh.echo f mf tg
      exact (Finset.sortedLT_sort _).pairwise.filter _
    · rw [eF, et, es]
      exact fun f mf tg j m => key hb j (src f mf tg j m).1 (src f mf tg j m).2.1
  have fit := hS.fits
  refine meets_weaken (meets_send (Q := fun ld x' y H' => LinkIs x' H' .shows ∧ ShortLine x'.line ∧ SendOutC fs ld H' y ∧
      HeadFrame H H' false y ∧ SendKept x x' H H' b .other y ∧ ∀ e ∈ ld.held.val, e.val = [])
    (meets_weaken (Link.send_clear_spec fit.ok h.link (by omega) (et ▸ fit.task) (et ▸ fit.points) (et ▸ fit.small) hC hO hW hT h.short)
      (fun _ _ a => a) fun r x' v ⟨a1, a2, ld, y, a3, a4, a5, a6, _, a8, a9⟩ =>
        ⟨ld, y, a3, a4, by rw [a6.n]; omega, a1, a2, a5, a6, a8, a9⟩)) (fun _ _ a => a) ?_
  rintro r x' v ⟨ld, y, H', rfl, e1, ⟨a1, a2, a3, fr, kp, a6⟩, st, e2⟩
  refine ⟨ld, y, H', rfl, e1, e2, ?_, a3, fr, st, a6, kp.fields⟩
  rw [e2]
  have yn : y.n + 1 = n := by rw [fr.n]; exact c1
  have rid := fr.sid (by omega)
  have F := h.frame
  have rep (j) (hj : 1 ≤ j) := reply_cons H y.r (tailed H' y) (by show y.r :: H'.past = _; rw [fr.past]) j hj
  refine ⟨⟨a1.group, a1.place, a1.keys, a1.sid, a1.digest, a1.round, a1.runs, a1.erased, a1.early, a1.seeds, a1.mode, a1.showing⟩, a2,
    ⟨fr.t.trans F.t, fr.party.trans F.party, fr.attempts.trans F.attempts, fr.start.trans F.start, rid.trans F.sid, kp.at'.trans F.at',
      fr.parts.trans F.parts, fr.bare.trans F.bare, fr.keys.trans F.keys, fr.runs.trans F.runs, fr.seeds.trans F.seeds,
      fr.named.trans F.named, fr.sent.trans F.sent, fr.report.trans F.report⟩, ⟨by show H'.l.n + 1 = _; rw [fr.next]; omega, by omega⟩,
    by show (y.r :: H'.past).length = H'.l.n; rw [List.length_cons, fr.past, h.past, fr.next, fr.n],
    ⟨kp.passed.trans h.code.1, kp.keys.trans h.code.2.1, kp.deals.trans h.code.2.2.1, kp.out.trans h.code.2.2.2⟩, fun _ hr c hc => ?_, fun h4 => ?_⟩
  · show (tailed H' y).dither c = Audit.dithersOf _ H'.l.task.roundingRow H'.l.sid H'.l.ditherSalt (H'.seeds.getD c []) (H'.l.task.number H'.l.party) c
    by_cases e : y.n = 1
    · have lt : c < H'.seeds.length := by
        rw [fr.seeds, F.seeds, (hS.seeded (by rw [← es, ← et, ← fr.party, ← fr.t]; exact hr)).1, ← et, ← fr.t]; exact hc
      simp only [tailed, if_pos e]
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, List.getElem_zipIdx, List.getD_eq_getElem _ _ lt, Nat.zero_add]
      refine dither_congr _ fun j hj => ?_
      simp only [nth, dif_pos hj, Tables.gOf, Link.dither]; rfl
    · simp only [tailed, if_neg e]
      rw [fr.dither, fr.t, rid, st.nu, if_neg (fr.n ▸ e), fr.seeds, fr.party]
      exact h.dither (by omega) (by rw [← fr.party, ← fr.t]; exact hr) c (fr.t ▸ hc)
  · show H'.l.audited = _ ∧ H'.l.audited.card = H'.l.task.audits ∧ ∀ c ∈ H'.l.audited, c < H'.l.task.candidates
    rw [st.audited, rep 3 (by omega), h.past, fr.t]
    by_cases e : H.l.n = 2
    · obtain ⟨b1, b2, -⟩ := st.audit e (h.link.showing rfl).1
      have sv := served_packed (et ▸ ht : Packed.Ok H.l.task) b1
      rw [if_pos e, if_pos (by omega), b2]
      have := audited_facts _ (List.range H.l.task.candidates) 0 List.nodup_range (by rw [List.length_range]; exact sv)
      exact ⟨rfl, this.1, fun c m => List.mem_range.1 (this.2 c m)⟩
    · rw [if_neg e, if_neg (by omega)]; exact h.audited (by omega)
end Refine.MoulinMajorityFull.PackedRun.Party
