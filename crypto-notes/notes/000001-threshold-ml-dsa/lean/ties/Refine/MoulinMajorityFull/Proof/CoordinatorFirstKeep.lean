import Refine.MoulinMajorityFull.Proof.CheckRunState
import Refine.MoulinMajorityFull.Proof.CoordinatorFirst
open _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {D E : RunState G} {b : Board G} {l : Link G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState'
open MoulinMajority.ByteBlame.Road (Batch Fitted atN at_fits)
open MoulinMajority.Linking.Keep (mem_olds)
open Finset

structure FourthIs (t : MoulinMajority.Task G) (y : link.received.Received) (k : Cargo) : Prop where
  seeds : link.received.Received.impl.held y 1#usize ⦃ h => owned h.val = k.held.getD 1 [] ⦄
  rows : link.received.Received.impl.held y 2#usize ⦃ h => owned h.val = k.held.getD 2 [] ⦄
  seeds_length : ∀ i ∈ t.rounders, (k.entry t 1 i).length = 64 * t.audits
  rows_count : (k.held.getD 2 []).length = #t.parties
  rows_length : ∀ e ∈ (k.held.getD 2 []).take #t.signers, e.length = 335
theorem fourth_fields (hb : Batch l.task) (n : l.n = 3) (z : l.attempts = 0) : ∃ f rest, l.fields =
    f :: .octets (l.task.rounders.sort (· ≤ ·)) :: .toCoordinator (holders l.task true) [(false, 40), (true, 40)] :: rest ∧ ∀ e, Field.clear e ∉ l.fields := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, e⟩ := hb.form <;> rw [Link.fields, if_pos z, n, e] <;> exact ⟨_, _, rfl, by simp [Task.rounds]⟩
theorem fourth_of (hb : Batch l.task) (n : l.n = 3) (z : l.attempts = 0) {y k} (hf : b.fields = l.fields) (hn : b.n = l.n) (br : b.Brings l.task k)
    (h1 : link.received.Received.impl.held y 1#usize ⦃ h => owned h.val = k.held.getD 1 [] ⦄)
    (h2 : link.received.Received.impl.held y 2#usize ⦃ h => owned h.val = k.held.getD 2 [] ⦄) : FourthIs l.task y k := by
  obtain ⟨f, rest, F, nc⟩ := fourth_fields hb n z
  have rows : (k.held.getD 2 []).length = #l.task.parties ∧ ∀ e ∈ (k.held.getD 2 []).take #l.task.signers, e.length = 335 := by
    obtain ⟨x, hm, rfl⟩ := br
    have ft := fitted_of (on_early hf hn) hm
    have e : (b.cargo l.task x).held.getD 2 [] = l.task.partyList.map fun j => (atN x j 2).flatten := by
      rw [Board.cargo, Board.held, hf, List.filter_eq_self.2 fun x m => by
        have := List.fst_mem_of_mem_zipIdx m; rcases x with ⟨f, _⟩; cases f <;> first | rfl | exact (nc _ this).elim]
      simp only [F, hn, n, List.zipIdx_cons, List.map_cons]; simp; intro _ _; rfl
    rw [e]
    refine ⟨by simp [Task.partyList], fun y m => ?_⟩
    rw [← List.map_take, ← signers_sort] at m
    obtain ⟨j, u, rfl⟩ := List.mem_map.1 m
    have v := at_fits (n := 2) (f := .toCoordinator (holders l.task true) [(false, 40), (true, 40)]) hb ft (by simp [F, List.zipIdx_cons]) u
    rw [sentForm, if_neg (not_not.2 (show j ∈ Field.senders l.task (.toCoordinator (holders l.task true) _) from u))] at v
    generalize atN x j 2 = p at v
    cases v with | cons a r => cases r; simpa using (fills_length a).trans (by decide)
  refine ⟨h1, h2, fun i hi => ?_, rows.1, rows.2⟩
  exact octets_entry hb hf hn br (n := 1) (by rw [F]; rfl) ((mem_sort _).2 hi) (rounders_old hi) (m := l.task.audits) (w := 64)
    (by simp [sentForm, Field.senders, hi, n]) nc
theorem fourth_is (hb : Batch l.task) (n : l.n = 3) (z : l.attempts = 0) {y fs k} (hf : b.fields = l.fields) (hn : b.n = l.n) (la : LandedAt l.task y fs b k) :
    FourthIs l.task y k := by
  obtain ⟨f, rest, F, -⟩ := fourth_fields hb n z
  exact fourth_of hb n z hf hn la.brings (held_at la 1#usize (by simp [hf, F])) (held_at la 2#usize (by simp [hf, F]))
theorem audits_of (hc : QuorumIs c D.l.task) {y y' k k'} (h : FirstIs D.l.task y k) (h' : FourthIs D.l.task y' k') (e : D.past.getD 0 {} = k) (e' : D.past.getD 3 {} = k') :
    Audit.Audits D c y y' := by
  subst e e'
  exact ⟨hc, h.nonce, h.hashes, h'.seeds, h'.rows, h.length, h'.seeds_length, h'.rows_count, h'.rows_length⟩
theorem third_held (hb : Batch l.task) (n : l.n = 2) (z : l.attempts = 0) {k} (hf : b.fields = l.fields) (hn : b.n = l.n) (lg : b.logged = true)
    (br : b.Brings l.task k) : ∃ e, k.held.getD 2 [] = [e] ∧ ∃ v, e = MoulinMajority.pack [(true, 2816 * l.task.candidates)] v := by
  obtain ⟨x, -, rfl⟩ := br
  obtain ⟨f, g, F, nf, ng⟩ : ∃ f g, l.fields = [f, g, .toCoordinator (l.task.rounders.sort (· ≤ ·)) [(true, 2816 * l.task.candidates)], .word 64] ∧
      (f matches .clear _) = false ∧ (g matches .clear _) = false := by
    obtain ⟨S, key, ⟨K, _ | k, w⟩, e⟩ := hb.form <;> rw [Link.fields, if_pos z, n, e]
    · exact ⟨_, _, by rw [show 2816 * (Task.batch S key ⟨K, 0, w⟩).candidates = 5632 * K by simp [Task.candidates, Task.audits, Task.slots, Task.attempts]; omega]; rfl, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl⟩
  refine ⟨_, ?_, ((l.task.rounders.sort (· ≤ ·)).map fun j => MoulinMajority.unpack [(true, 2816 * l.task.candidates)] ((pieceAt x j 2).headD [])).sum, rfl⟩
  rw [Board.cargo, Board.held, hf, List.filter_eq_self.2 fun x m => by
    simp only [F, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [by cases f <;> first | rfl | (cases nf), by cases g <;> first | rfl | (cases ng), rfl, rfl]]
  simp only [F, hn, n, lg, List.zipIdx_cons, List.map_cons]; simp
theorem dy_eq {e} (h : (D.past.getD 2 {}).held.getD 2 [] = [e]) (n) : D.dy n = (MoulinMajority.unpack [(true, 2816 * D.l.task.candidates)] e n).2 := by
  rw [RunState.dy, h]; rfl
def RunState.images (D : RunState G) : Vals := MoulinMajority.unpack [(true, 1536 * D.l.task.attempts)] ((D.past.getD 3 {}).common.drop (Form.size [(false, 3136 * D.l.task.attempts)]))
theorem fourth_bytes (hb : Plain l.task) (n : l.n = 3) (z : l.attempts = 0) {common} (fits : CommonFits l.task l.fields common) :
    bytesOf (·.common l.task) l.fields 3 common = common.drop (Form.size [(false, 3136 * l.task.attempts)]) := by
  rw [CommonFits, (Early.fields_first hb z).2.2.2 n] at fits
  rw [bytesOf, (Early.fields_first hb z).2.2.2 n]
  simp only [formsOf, fieldForms, Field.common, formsSize, List.flatMap_cons, List.flatMap_nil, List.take, List.append_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.nil_append, List.cons_append, Nat.add_zero] at fits ⊢
  exact List.take_of_length_le (by simp; omega)
theorem fourth_word {X : Tables} (hb : Plain D.l.task) (n : D.l.n = 3) (z : D.l.attempts = 0) (st : D.l.start = 0) (kp : D.kept = false) (p : D.past.length = 3) (cb : Computes X D.boarding b)
    (sd : b.Sound D.l.task) {k} (br : b.Brings D.l.task k) {r lst} (e : (landed X D false k).1 = .done (r, lst)) : r.word = (landed X D false k).2.images := by
  obtain ⟨w, -, eb⟩ := boarding_eq cb
  obtain ⟨-, -, l', -, on', wf, -⟩ := sd
  have hf : b.fields = D.l.fields := by rw [eb]
  have F := (Early.fields_first hb z).2.2.2 n
  have wf : Road.WordFits D.l b.word := by rw [Road.WordFits, ← hf, on'.1]; exact wf
  have on : b.On D.l := on_early hf (by rw [eb, st, kp]; rfl)
  obtain ⟨m, hm, rfl⟩ := br
  have ft := fitted_of on hm
  have ec : (b.cargo D.l.task m).common = (ByteBlame.formReply D.l m b.word).common :=
    (common_said on m).trans (by rw [said_plain fun _ u => Bool.noConfusion (unpacked (l := D.l) hb.k _ (hf ▸ u))])
  have v := Early.word_fourth hb z ft n wf X
  cases e
  rw [RunState.images, show (landed X D false (b.cargo D.l.task m)).2.past.getD 3 {} = b.cargo D.l.task m by
    show (D.past ++ [_]).getD 3 {} = _; rw [List.getD_append_right _ _ _ _ p.le, p]; rfl, ec]
  refine Eq.trans ?_ v
  simp only [Early.took, Link.common, ec, cutCommon_formed hb.batch ft wf, Road.cut_formed hb.batch ft wf rfl rfl, Option.getD_some]
  rfl
structure Keeps (E D : RunState G) : Prop where
  (t : D.l.task = E.l.task) (party : D.l.party = E.l.party) (key : D.key = E.key) (drawn : D.drawn = E.drawn) (zs : D.zs = E.zs) (due : D.due = E.due)
  (past : E.past <+: D.past) (four : 4 ≤ E.past.length)
theorem Keeps.refl (h : 4 ≤ E.past.length) : Keeps E E := ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.prefix_rfl, h⟩
theorem Keeps.getD (h : Keeps E D) {n} (hn : n < 4) : D.past.getD n {} = E.past.getD n {} := by
  obtain ⟨s, e⟩ := h.past
  rw [← e, List.getD_append _ _ _ _ (by have := h.four; omega)]
theorem Keeps.dy (h : Keeps E D) : D.dy = E.dy := funext fun n => by rw [RunState.dy, RunState.dy, h.getD (by decide), h.t]
theorem Keeps.images (h : Keeps E D) : D.images = E.images := by rw [RunState.images, RunState.images, h.getD (by decide), h.t]
theorem keeps_stays (E : RunState G) : Check.Stays (Keeps E) := fun _ _ _ _ h =>
  ⟨h.t, h.party, h.key, h.drawn, h.zs, h.due, h.past.trans (List.prefix_append _ _), h.four⟩
theorem Keeps.landed {X : Tables} (h : Keeps E D) (n : D.l.n ≠ 2) (step s k) : Keeps E (AtRunState'.landed X (D.lively step) s k).2 :=
  ⟨h.t, h.party, h.key, (if_neg (show ¬ D.l.n + 1 = 3 by omega)).trans h.drawn, h.zs, h.due, h.past.trans (List.prefix_append _ _), h.four⟩
end Refine.MoulinMajorityFull.Coordinator
