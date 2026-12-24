import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Pick.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Proof.OraclesFips
import Refine.MoulinHelped.Proof.Short.Flow
import Refine.MoulinHelped.Proof.Wire.Back
import Refine.MoulinHelped.Proof.Wire.Tasks
import Refine.MoulinHelped.Statement.Game
import Shared.Games.Base.Mean
open Shared.Gauss MoulinMajority MoulinMajority.Check MoulinHelped
/-! # How an online phase ends, as the relay reads it from public bytes -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common Refine.Helped.Sign Moulin.Proof.Box
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {δ : Type}

/-- The phase k has taken n replies and takes left more at most. Its messages have two bytes or more, it ends with no
message only where fits holds, and a step fails only where fits does not. -/
def Runs (fits : ℕ → Bytes → Prop) : ℕ → ℕ → Waiting G (Last δ) → Prop
  | 0, _, _ => False
  | left + 1, n, k => ∀ y L, match next X (k (some y)) L with
    | .wait m k' _ => 1 < (m.getD []).length ∧ Runs fits left (n + 1) k'
    | .done (.ok (.last m, _)) _ => 1 < m.length ∧ left = 0
    | .done (.ok (.done _, _)) _ => fits (n + 1) y.1
    | .done (.error e) _ => (∃ w, e = .failed w) → ¬ fits (n + 1) y.1
def FitsAt (S : Finset (Party G)) (f n : ℕ) (common : Bytes) : Prop :=
  (n = 3 ∨ n = 5) ∧ ∃ count, let x : Form := [(n = 3, count)]; common.length = #S * x.size ∧
    (fit G.point S f fun j => MoulinHelped.unpack x ((common.drop (x.size * (S.sort (· ≤ ·)).idxOf j)).take x.size)).isSome

theorem fit_some_congr {S : Finset (Party G)} {f} {l l' : Party G → Vals} (h : ∀ j ∈ S, l j = l' j) :
    (fit G.point S f l).isSome ↔ (fit G.point S f l').isSome := by
  have : (∃ c, ∀ j ∈ S, l j = curve f c (G.point j)) ↔ ∃ c, ∀ j ∈ S, l' j = curve f c (G.point j) :=
    exists_congr fun _ => forall₂_congr fun j hj => by rw [h j hj]
  unfold fit
  by_cases c : ∃ c, ∀ j ∈ S, l j = curve f c (G.point j)
  · rw [dif_pos c, dif_pos (this.1 c)]; simp
  · rw [dif_neg c, dif_neg (mt this.2 c)]
theorem size_inj {h : Bool} {a b : ℕ} (e : Form.size [(h, a)] = Form.size [(h, b)]) : a = b := by
  cases h <;> simp only [Form.size, width, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e <;> simp at e <;> omega
theorem pack_size (f : Form) (v : Vals) : (MoulinHelped.pack f v).length = f.size := Byte.pack_length f v
theorem piece_flat {α : Type} [DecidableEq α] (B : α → Bytes) (z : ℕ) : ∀ (s : List α), (∀ j ∈ s, (B j).length = z) → ∀ j ∈ s,
    ((s.flatMap B).drop (z * s.idxOf j)).take z = B j
  | a :: s, h, j, hj => by
    have la := h a List.mem_cons_self
    by_cases e : a = j
    · subst e; simp [← la]
    · have m := (List.mem_cons.1 hj).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne _ e, List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← la, List.drop_left, la]
      exact piece_flat B z s (fun i hi => h i (List.mem_cons_of_mem _ hi)) j m

/-- The state H lies r replies into a phase of six rounds on the attempts ts. -/
structure On (t : MoulinHelped.Task G) (i : Party G) (ts : List ℕ) (r : ℕ) (H : Here G) : Prop where
  (t : H.l.task = t) (party : H.l.party = i) (n : H.l.n = H.l.start + r) (late : 3 ≤ H.l.start) (attempts : H.l.attempts = ts.length)
  (live : H.l.live ≤ 32) (long : H.l.fast = false)
/-- What the phase takes of its batch and request. -/
structure Base (t : MoulinHelped.Task G) (i : Party G) (ts : List ℕ) : Prop where
  (sound : Sound t) (new : t.receivers = ∅) (k : t.slots = 0) (old : i ∈ t.parties) (ne : ts ≠ []) (le : ts.length ≤ 32) (low : ∀ τ ∈ ts, τ < 32)
  (nodup : ts.Nodup)
variable {X} {t : MoulinHelped.Task G} {i : Party G} {ts : List ℕ} {r : ℕ} {H : Here G} {keep : OutputShares} {p : ReadyBatch} {mu : Bytes}
theorem On.fields (h : On t i ts r H) (b : Base t i ts) : H.l.fields = (onlineRounds t ts.length H.l.live H.l.taken).getD r [] := by
  rw [Link.fields, if_neg (h.attempts ▸ by simpa using b.ne), h.long, h.t, h.attempts, h.n, Nat.add_sub_cancel_left]; rfl
theorem On.sending (h : On t i ts r H) (y e a s step) : On t i ts r (H.sending y e a s step) :=
  ⟨h.t, h.party, h.n, h.late, h.attempts, by
    show (H.staged step).l.live ≤ 32
    cases step <;> first | exact h.live | exact List.countP_le_length.trans (by simp), h.long⟩
theorem On.afterAt (h : On t i ts r H) (o x common) : On t i ts (r + 1) (H.afterAt X o x common) ∧
    (H.afterAt X o x common).l.live = H.l.live ∧ (H.afterAt X o x common).l.taken =
      (fit G.point t.parties t.f (H.landingAt X x common).r.list).elim 0 fun c => (List.range H.l.live).countP fun n => (c 0 n).1 = 1 := by
  have n0 : ¬ H.l.n = 0 := by have := h.n; have := h.late; omega
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg n0, Here.linkAt, Here.ridAt]
  exacts [h.t, h.party, by rw [h.n]; omega, h.late, h.attempts, h.live, h.long, by rw [h.t]]
theorem On.ok (h : On t i ts r H) (b : Base t i ts) (hr : r < 5) : RoundOk H.l := by
  have := b.le; have := h.live; have := h.attempts
  have s : Sound H.l.task := h.t ▸ b.sound
  have u : RoundOk ({ H.l with taken := 0 } : Link G) := roundOk_online s (h.t ▸ b.new) (h.t ▸ b.k) (h.attempts ▸ by simpa using b.ne) h.long
    ⟨by dsimp only; omega, by dsimp only; omega, by simp⟩
  have e : ({ H.l with taken := 0 } : Link G).fields = H.l.fields := by
    have h' : On t i ts r { H with l := { H.l with taken := 0 } } := ⟨h.t, h.party, h.n, h.late, h.attempts, h.live, h.long⟩
    rw [h.fields b]; refine (h'.fields b).trans ?_
    interval_cases r <;> rfl
  exact ⟨⟨s, e ▸ u.few, e ▸ u.senders, e ▸ u.targets, e ▸ u.small⟩, e ▸ u.nodup, e ▸ u.once, e ▸ u.spread, e ▸ u.sums, e ▸ u.rounds⟩
theorem Base.others (b : Base t i ts) : t.partyList.erase i ≠ [] := fun e => by
  have := congrArg List.length e
  have := b.sound.olds_pos
  rw [List.length_erase_of_mem (mem_olds.2 b.old), List.length_nil] at *
  omega
/-- A tagged message is long, and is not the last. -/
theorem tagged (h : On t i ts r H) (b : Base t i ts) {f : MoulinHelped.Field G} (hf : H.l.fields = [f])
    (hs : (∃ w F, f = .echo w t.partyList t.partyList F) ∨ ∃ w x, f = .batched w x) (y : MoulinHelped.Message G) :
    ¬ H.IsLast ∧ 1 < ((if H.Sends then some (H.messageAt X y) else none).getD []).length := by
  have m := mem_olds.2 b.old
  obtain ⟨j, l, e⟩ := List.exists_cons_of_ne_nil b.others
  rw [Here.message_getD]
  rcases hs with ⟨w, F, rfl⟩ | ⟨w, x, rfl⟩ <;> refine ⟨by simp [Here.IsLast, hf, h.party, m], ?_⟩ <;>
    simp [Here.messageAt, Here.tagsAt, Here.tagAt, hf, h.party, h.t, Field.senders, Field.targets, m, e, Stream.read] <;> omega
/-- A reply in the late steps halts on a test of the wire, or the steps go on. -/
theorem step_late {kf : Sign.Rest G} (h : On t i ts r H) (rb : H.ReadsBack X) (y : Bytes × Bytes) (L : Line) :
    (∃ e L', next X (lateK X H keep kf false pure (some y)) L = .done (.error e) L' ∧ ∀ w, e ≠ .failed w) ∨
    ∃ x, H.l.cut y.1 y.2 = some x ∧ next X (lateK X H keep kf false pure (some y)) L = next X ((late X.K keep (serve keep)
      (kf (H.landingAt X x y.1).r (H.landingAt X x y.1).lst) >>= pure).run (H.afterAt X L.host x y.1)).run (H.lineAfter L) := by
  have := h.n; have := h.late
  rw [lateK_reply X H L keep kf false pure rb y.1 y.2 (by omega)]
  rcases e : H.testAt X y.1 y.2 with ⟨a, w⟩ | x
  · refine .inl ⟨a, _, rfl, fun z c => ?_⟩
    subst c
    unfold Here.testAt at e
    repeat' split at e
    all_goals cases e
  · exact .inr ⟨x, H.cut_of_test X e, if_neg fun c => by have := c.1; omega⟩
/-- The listed entries of a reply to an echo, as the relay reads them. -/
theorem fits_iff (h : On t i ts r H) (b : Base t i ts) (hr : r = 2 ∨ r = 4) {w n} (hf : H.l.fields = [.echo w t.partyList t.partyList [(r + 1 = 3, n)]])
    (hs : H.spread = false) {x common q} (hc : H.l.cut common q = some x) :
    FitsAt t.parties t.f (r + 1) common ↔ (fit G.point t.parties t.f (H.landingAt X x common).lst).isSome := by
  have ok := h.ok b (by omega)
  have m : Field.echo w t.partyList t.partyList [(r + 1 = 3, n)] ∈ H.l.fields := hf ▸ List.mem_singleton_self _
  have en (j) : (Field.echo w t.partyList t.partyList [(r + 1 = 3, n)] : MoulinHelped.Field G).entry H.l.task j = [(decide (r + 1 = 3), n)] := by simp [Field.entry]
  obtain ⟨C, e, -, e'⟩ := bytes_eq ok hc
  have ec : common = t.partyList.flatMap x.bytes := by
    rw [e, hf, List.flatMap_singleton, (e' _ m rfl).1]; rfl
  have len (j) (hj : j ∈ t.partyList) : (x.bytes j).length = Form.size [(r + 1 = 3, n)] := by
    have := (bytes_fit ok hc m rfl hj).length
    rwa [if_neg nofun, en, Nat.add_zero] at this
  have total : common.length = #t.parties * Form.size [(r + 1 = 3, n)] := by
    rw [ec, List.length_flatMap, List.map_congr_left len, List.map_const', List.sum_replicate, Task.partyList, length_sort]; rfl
  have same (j) (hj : j ∈ t.parties) : MoulinHelped.unpack [(r + 1 = 3, n)] ((common.drop (Form.size [(r + 1 = 3, n)] * (t.parties.sort (· ≤ ·)).idxOf j)).take
      (Form.size [(r + 1 = 3, n)])) = (H.landingAt X x common).lst j := by
    have := piece_flat x.bytes _ t.partyList len j (mem_olds.2 hj)
    rw [← ec] at this
    simp only [Here.landingAt, hs, Bool.false_eq_true, if_false]
    rw [list_eq ok hc (l' := H.linkAt X x common) rfl _ _ _ m rfl (mem_olds.2 hj), en, ← this]; rfl
  refine ⟨fun ⟨_, c, a1, a2⟩ => ?_, fun a => ⟨by omega, n, total, (fit_some_congr same).2 a⟩⟩
  obtain rfl : c = n := size_inj (Nat.eq_of_mul_eq_mul_left (card_pos.2 ⟨i, b.old⟩) (a1.symm.trans total))
  exact (fit_some_congr same).1 a2
theorem back_echo (h : On t i ts r H) (b : Base t i ts) (hr : r < 5) {w z} (hf : H.l.fields = [.echo w t.partyList t.partyList [z]])
    (hs : H.spread = false) (hc : H.l.last.entry i = cut (span z) (H.l.last.entry i)) : H.ReadsBack X :=
  back_of_cut X (h.ok b hr) hs (f := .echo w t.partyList t.partyList [z]) (hf ▸ List.mem_singleton_self _) rfl nofun (h.party ▸ mem_olds.2 b.old)
    (by rw [h.party]; simpa [Field.entry, Form.span] using hc)
theorem cut_single (l : List ℕ) (f : ℕ → ℕ → Moulin.Fp) : ofP (byAttempt l 1 f) = cut (span (false, l.length)) (ofP (byAttempt l 1 f)) := by
  funext k
  by_cases h : k < l.length <;> simp [cut, ofP, span, byAttempt, h]
theorem spend_next (A m) (L : Line) : ∃ mu, next X ((serve keep (.spend p.key A m)).run H).run L = .done (.ok (mu, H)) L :=
  ⟨_, Ev.bind' (Ev.bind' (Ev.ora' _) (Ev.bind' (Ev.ora' _) (Ev.pure' _))) (Ev.pure' _)⟩
theorem picks_next (r A wt) (L : Line) : ∃ pick : ℕ → Option Pick, next X ((serve keep (.offsets r A mu wt)).run H).run L = .done (.ok (pick, H)) L ∧
    ∀ τ, pick τ ≠ none → wt τ ≠ none := by
  have st (w) : GivesOn X L (pickOffset r (fun y => query (.ora (.h y))) A mu w) (.ok (Steer.steerOf r X.core.H A mu w)) := by
    rw [X.core_H_fun]
    exact Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.bind' (Ev.each' _ _ fun _ => Ev.map' _ (Ev.ora' _)) (Ev.pure' _))
  have := Ev.map' (X := X) (l := L) (fun (v : Fin 32 → Option Pick) τ => if h : τ < 32 then v ⟨τ, h⟩ else none)
    (Ev.each' 32 (f := fun τ => (wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
      (fun τ => (wt τ).elim none (Steer.steerOf r X.core.H A mu)) fun τ => by
        cases wt τ
        exacts [Ev.pure' _, st _])
  refine ⟨_, Ev.bind' this (Ev.pure' _), fun τ h c => h ?_⟩
  dsimp only
  split
  · rw [c]; rfl
  · rfl
theorem live_count {f : ℕ → Option Chal} (b : Base t i ts) (h : ∀ τ, f τ ≠ none → τ ∈ ts) :
    (List.range 32).countP (f · ≠ none) = (ts.filter (f · ≠ none)).length := by
  rw [List.countP_eq_length_filter]
  refine ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (b.nodup.filter _)).2 fun τ => ?_).length_eq
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun c => ⟨h τ c.2, c.2⟩, fun c => ⟨b.low τ c.1, c.2⟩⟩
theorem mem_of_digits {β : Type} {f : ℕ → β} {τ} (h : (ts.idxOf? τ).map f ≠ none) : τ ∈ ts := by
  by_contra c
  exact h (by rw [List.idxOf?_eq_none_iff.2 c]; rfl)
abbrev Sixes (X : Tables) (t : MoulinHelped.Task G) := Runs (G := G) (δ := Bool) X (FitsAt t.parties t.f)
theorem not_fits {n common} (h : n ≠ 3 ∧ n ≠ 5) : ¬ FitsAt t.parties t.f n common := fun c => c.1.elim h.1 h.2

variable (b : Base t i ts)
include b
theorem shaped5 {l : List ℕ} {c} (h : On t i ts 4 H) (hl : H.l.live = l.length) (hs : H.spread = false)
    (hc : H.l.last.entry i = cut (span (false, l.length)) (H.l.last.entry i)) : Sixes X t 1 4 (lateK X H keep (after5 t l c) false pure) := by
  have hf : H.l.fields = [.echo "acc" t.partyList t.partyList [(false, l.length)]] := by rw [h.fields b, hl]; rfl
  intro y L
  rcases step_late (X := X) (keep := keep) (kf := after5 t l c) h (back_echo h b (by omega) hf hs hc) y L with ⟨e, L', q, z⟩ | ⟨x, hx, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  have F := fits_iff (X := X) h b (.inr rfl) (w := "acc") (n := l.length) hf hs hx
  obtain ⟨h', a1, a2⟩ := h.afterAt (X := X) L.host x y.1
  have lst : (H.landingAt X x y.1).lst = (H.landingAt X x y.1).r.list := by simp only [Here.landingAt, hs]; rfl
  unfold after5
  rcases ea : fit G.point t.parties t.f (H.landingAt X x y.1).lst with _ | a <;> rw [ea] at F <;> simp only [Option.elim]
  · rw [late_fail]; exact fun _ v => nomatch F.1 v
  by_cases ne : takenOf l (a 0) = []
  · rw [if_pos ne, late_done]; exact F.2 rfl
  rw [if_neg ne]
  obtain ⟨τ, hτ⟩ := List.exists_mem_of_ne_nil _ ne
  have pos : 0 < (H.afterAt X L.host x y.1).l.taken := by
    rw [a2, ← lst, ea, hl]
    exact List.countP_pos_iff.2 ⟨_, List.mem_range.2 (List.idxOf_lt_length_of_mem (List.mem_filter.1 hτ).1), (List.mem_filter.1 hτ).2⟩
  rw [sixth, late_send]
  dsimp only
  generalize H.afterAt X L.host x y.1 = H' at h' pos
  have h2 := h'.sending { toCoordinator := zPoints (takenOf l (a 0)) c keep } ∅ false false .other
  have f2 : (H'.sending { toCoordinator := zPoints (takenOf l (a 0)) c keep } ∅ false false .other).l.fields = [.toCoordinator t.partyList [(true, 1280 * H'.l.taken)]] :=
    h2.fields b
  rw [if_pos (by simp [Here.IsLast, f2, h2.attempts, b.ne])]
  refine ⟨?_, trivial⟩
  simp [Here.messageAt, f2, h2.party, Field.senders, mem_olds.2 b.old, Here.entryAt, Here.tagsAt, pack_size, Form.size, width]
  omega
theorem shaped4 {l : List ℕ} {c} (h : On t i ts 3 H) (hl : H.l.live = l.length) (hs : H.spread = false)
    (hc : H.l.last.entry i = cut (span (false, l.length)) (H.l.last.entry i)) : Sixes X t 2 3 (lateK X H keep (after4 t i l c) false pure) := by
  have hf : H.l.fields = [.echo "gv" t.partyList t.partyList [(false, l.length)]] := by rw [h.fields b, hl]; rfl
  intro y L
  rcases step_late (X := X) (keep := keep) (kf := after4 t i l c) h (back_echo h b (by omega) hf hs hc) y L with ⟨e, L', q, z⟩ | ⟨x, hx, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', a1, -⟩ := h.afterAt (X := X) L.host x y.1
  unfold after4
  rcases fit G.point t.parties t.f (H.landingAt X x y.1).lst with _ | a <;> simp only [Option.elim]
  · rw [late_fail]; exact fun _ => not_fits (by decide)
  rw [late_send]
  dsimp only
  generalize H.afterAt X L.host x y.1 = H' at h' a1
  set m := Sign.listSent t i (accPoints t l (a 0)) (.accept (Sign.gvOf l (a 0)))
  have h2 := h'.sending (m.body keep) m.echo m.lists m.spread m.step
  have lv : (H'.sending (m.body keep) m.echo m.lists m.spread m.step).l.live = l.length := a1.trans hl
  obtain ⟨z1, z2⟩ := tagged (X := X) h2 b (f := .echo "acc" t.partyList t.partyList [(false, l.length)]) (by rw [h2.fields b, lv]; rfl) (.inl ⟨_, _, rfl⟩) (m.body keep)
  rw [if_neg z1]
  refine ⟨z2, shaped5 b h2 lv rfl ?_⟩
  show (m.body keep).entry i = cut _ ((m.body keep).entry i)
  rw [show (m.body keep).entry i = accPoints t l (a 0) keep from if_pos b.old]; exact cut_single ..
theorem shaped3 (h : On t i ts 2 H) (hs : H.spread = false)
    (hc : H.l.last.entry i = cut (span (true, t.groups (1536 * ts.length))) (H.l.last.entry i)) :
    Sixes X t 3 2 (lateK X H keep (after3 t i p ts mu) false pure) := by
  have hf : H.l.fields = [.echo "w listed" t.partyList t.partyList [(true, t.groups (1536 * ts.length))]] := h.fields b
  intro y L
  rcases step_late (X := X) (keep := keep) (kf := after3 t i p ts mu) h (back_echo h b (by omega) hf hs hc) y L with ⟨e, L', q, z⟩ | ⟨x, hx, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  have F := fits_iff (X := X) h b (.inl rfl) (w := "w listed") (n := t.groups (1536 * ts.length)) hf hs hx
  obtain ⟨h', -⟩ := h.afterAt (X := X) L.host x y.1
  unfold after3
  rcases ea : fit G.point t.parties t.f (H.landingAt X x y.1).lst with _ | a <;> rw [ea] at F <;> simp only [Option.elim]
  · rw [late_fail]; exact fun _ v => nomatch F.1 v
  generalize H.afterAt X L.host x y.1 = H' at h'
  obtain ⟨pick, e, hp⟩ := picks_next (X := X) (keep := keep) (mu := mu) (H := H') t.row p.A (digitsOf t p ts a) (H.lineAfter L)
  rw [late_ask X H' _ keep _ _ _ e, fourth]
  by_cases ne : liveOf ts pick = []
  · rw [if_pos ne, late_done]; exact F.2 rfl
  rw [if_neg ne, late_send]
  dsimp only
  set m := Sign.listSent t i (gvPoints t p (liveOf ts pick) (chosen pick)) (.testValue (chosen pick))
  have h2 := h'.sending (m.body keep) m.echo m.lists m.spread m.step
  have lv : (H'.sending (m.body keep) m.echo m.lists m.spread m.step).l.live = (liveOf ts pick).length :=
    live_count b fun τ c => mem_of_digits (hp τ fun z => c (by rw [chosen, z]; rfl))
  obtain ⟨z1, z2⟩ := tagged (X := X) h2 b (f := .echo "gv" t.partyList t.partyList [(false, (liveOf ts pick).length)]) (by rw [h2.fields b, lv]; rfl)
    (.inl ⟨_, _, rfl⟩) (m.body keep)
  rw [if_neg z1]
  refine ⟨z2, shaped4 b h2 lv rfl ?_⟩
  show (m.body keep).entry i = cut _ ((m.body keep).entry i)
  rw [show (m.body keep).entry i = gvPoints t p (liveOf ts pick) (chosen pick) keep from if_pos b.old]; exact cut_single ..
theorem shaped2 (h : On t i ts 1 H) (hs : H.spread = true) : Sixes X t 4 1 (lateK X H keep (after2 t i p ts mu) false pure) := by
  intro y L
  rcases step_late (X := X) (keep := keep) (kf := after2 t i p ts mu) h (back_of_spread X hs (h.t ▸ b.k)) y L with ⟨e, L', q, z⟩ | ⟨x, hx, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', -⟩ := h.afterAt (X := X) L.host x y.1
  unfold after2
  rcases fit G.point t.parties t.f (H.landingAt X x y.1).lst with _ | a <;> simp only [Option.elim]
  · rw [late_fail]; exact fun _ => not_fits (by decide)
  rw [late_send]
  dsimp only
  generalize H.afterAt X L.host x y.1 = H' at h'
  set m := Sign.listSent t i (fun _ => cat (ceilDiv 0 (t.f + 1), t.groups (1536 * ts.length)) (a 0) 0) .other
  have h2 := h'.sending (m.body keep) m.echo m.lists m.spread m.step
  obtain ⟨z1, z2⟩ := tagged (X := X) h2 b (h2.fields b) (.inl ⟨_, _, rfl⟩) (m.body keep)
  rw [if_neg z1]
  refine ⟨z2, shaped3 b h2 rfl ?_⟩
  show (m.body keep).entry i = cut _ ((m.body keep).entry i)
  rw [show (m.body keep).entry i = cat (ceilDiv 0 (t.f + 1), t.groups (1536 * ts.length)) (a 0) 0 from if_pos b.old,
    show ceilDiv 0 (t.f + 1) = 0 by simp [ceilDiv]]
  funext k; simp only [cut, cat, span]; by_cases u : k < t.groups (1536 * ts.length) <;> simp [u]
theorem shaped1 (h : On t i ts 0 H) (hs : H.lists = false) : Sixes X t 5 0 (lateK X H keep (after1 t i p ts mu) false pure) := by
  intro y L
  rcases step_late (X := X) (keep := keep) (kf := after1 t i p ts mu) h (back_of_quiet X hs) y L with ⟨e, L', q, z⟩ | ⟨x, hx, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', -⟩ := h.afterAt (X := X) L.host x y.1
  rw [after1, late_send]
  dsimp only
  generalize H.afterAt X L.host x y.1 = H' at h'
  set m := spreadSent t p ts
  have h2 := h'.sending (m.body keep) m.echo m.lists m.spread m.step
  obtain ⟨z1, z2⟩ := tagged (X := X) h2 b (h2.fields b) (.inr ⟨_, _, rfl⟩) (m.body keep)
  rw [if_neg z1]
  exact ⟨z2, shaped2 b h2 rfl⟩
/-- The steps of six rounds, from the state in which they start. -/
theorem shaped_six (h : On t i ts 0 H) (msg L) : ∃ m k L', next X ((late X.K keep (serve keep) (signingHere t i p ts msg)).run H).run L = .wait m k L' ∧
    Sixes X t 5 0 k := by
  obtain ⟨mu, e⟩ := spend_next (X := X) (keep := keep) (p := p) (H := H) p.A msg L
  rw [← bind_pure (late X.K keep (serve keep) (signingHere t i p ts msg)), signingHere_eq, late_ask X H L keep _ _ _ e, late_send]
  dsimp only
  have h2 := h.sending {} t.parties false false .other
  rw [if_neg (tagged (X := X) h2 b (h2.fields b) (.inl ⟨_, _, rfl⟩) {}).1]
  exact ⟨_, _, _, rfl, shaped1 b h2 rfl⟩
omit b

/-! ## The short phase -/
/-- The state H lies r replies into a short phase on the attempts ts. -/
structure OnShort (t : MoulinHelped.Task G) (i : Party G) (ts : List ℕ) (r : ℕ) (H : Here G) : Prop where
  (t : H.l.task = t) (party : H.l.party = i) (n : H.l.n = H.l.start + r) (late : 3 ≤ H.l.start) (attempts : H.l.attempts = ts.length) (brisk : H.l.fast = true)
theorem OnShort.briefing (h : OnShort t i ts r H) (s) : OnShort t i ts r (H.briefing X s keep) := ⟨h.t, h.party, h.n, h.late, h.attempts, h.brisk⟩
theorem OnShort.afterAt (h : OnShort t i ts r H) (o x common) : OnShort t i ts (r + 1) (H.afterAt X o x common) ∧ (H.afterAt X o x common).l.live = H.l.live := by
  have n0 : ¬ H.l.n = 0 := by have := h.n; have := h.late; omega
  have e : (H.landingAt X x common).n = H.l.n := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [Here.afterAt, Here.tailAt, e, if_neg n0, Here.linkAt, Here.ridAt]
  exacts [h.t, h.party, by rw [h.n]; omega, h.late, h.attempts, h.brisk]
theorem OnShort.long (h : OnShort t i ts r H) (b : Base t i ts) (m : i ∈ t.signers) (hr : r < 4) (hl : r ≠ 0 → H.l.live ≠ 0) (y : MoulinHelped.Message G) :
    (H.IsLast ↔ r = 3) ∧ 1 < (H.messageAt X y).length := by
  have e : H.l.fields = (fastRounds t ts.length H.l.live).getD r [] := by
    rw [Link.fields, if_neg (h.attempts ▸ by simpa using b.ne), h.brisk, h.t, h.attempts, h.n, Nat.add_sub_cancel_left]; rfl
  have ne : ts.length ≠ 0 := by simpa using b.ne
  interval_cases r <;> refine ⟨by simp [Here.IsLast, e, fastRounds, h.brisk, h.n], ?_⟩ <;>
    simp [Here.messageAt, e, fastRounds, h.party, h.t, b.new, Field.senders, m, Here.entryAt, Here.tagsAt, pack_size, Form.size, width] at hl ⊢ <;> omega
/-- How a short phase ends, as an online phase. -/
abbrev closing : Last Unit → Run G (Last Bool) := fun a => pure (match a with | .done _ => .done false | .last m => .last m)
abbrev Briskly (X : Tables) := Runs (G := G) (δ := Bool) X fun _ _ => True
theorem step_short {kf : Short.Rest G} (h : OnShort t i ts r H) (hl : H.lists = false) (y : Bytes × Bytes) (L : Line) :
    (∃ e L', next X (shortK X H keep kf closing (some y)) L = .done (.error e) L' ∧ ∀ w, e ≠ .failed w) ∨
    ∃ x, next X (shortK X H keep kf closing (some y)) L = next X ((lateShort X.K keep (serve keep)
      (kf (H.landingAt X x y.1).r (H.landingAt X x y.1).lst) >>= closing).run (H.afterAt X L.host x y.1)).run (H.lineAfter L) := by
  have := h.n; have := h.late
  rw [shortK_reply X H L keep kf closing (back_of_quiet X hl) y.1 y.2 (by omega)]
  rcases e : H.testAt X y.1 y.2 with ⟨a, w⟩ | x
  · refine .inl ⟨a, _, rfl, fun z c => ?_⟩
    subst c
    unfold Here.testAt at e
    repeat' split at e
    all_goals cases e
  · exact .inr ⟨x, if_neg fun c => by have := c.1; omega⟩
variable (b : Base t i ts) (m : i ∈ t.signers) {a : ℕ} {l : List ℕ} {c : ℕ → Option Chal}
include b m
theorem brisk3 {x} (h : OnShort t i ts 2 H) (hq : H.lists = false) (hl : H.l.live ≠ 0) : Briskly X 1 2 (shortK X H keep (Short.after3 t a l c x) closing) := by
  intro y L
  rcases step_short (X := X) (keep := keep) (kf := Short.after3 t a l c x) h hq y L with ⟨e, L', q, z⟩ | ⟨u, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', a1⟩ := h.afterAt (X := X) L.host u y.1
  rw [Short.after3, short_send]
  dsimp only
  obtain ⟨z1, z2⟩ := (h'.briefing (X := X) (keep := keep) (Short.fourth t a l c x (H.landingAt X u y.1).r.sum)).long (X := X) b m (by omega)
    (fun _ => a1 ▸ hl) _
  rw [if_pos (z1.2 rfl)]
  exact ⟨z2, rfl⟩
theorem brisk2 (h : OnShort t i ts 1 H) (hq : H.lists = false) (hl : H.l.live ≠ 0) : Briskly X 2 1 (shortK X H keep (Short.after2 t a l c) closing) := by
  intro y L
  rcases step_short (X := X) (keep := keep) (kf := Short.after2 t a l c) h hq y L with ⟨e, L', q, z⟩ | ⟨u, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', a1⟩ := h.afterAt (X := X) L.host u y.1
  rw [Short.after2, short_send]
  dsimp only
  have h2 := h'.briefing (X := X) (keep := keep) (Short.third t a l c (H.landingAt X u y.1).r.sum)
  obtain ⟨z1, z2⟩ := h2.long (X := X) b m (by omega) (fun _ => a1 ▸ hl) _
  rw [if_neg (by rw [z1]; omega)]
  exact ⟨by rw [Here.message_getD]; exact z2, brisk3 b m h2 rfl (a1 ▸ hl)⟩
theorem brisk1 (h : OnShort t i ts 0 H) (hq : H.lists = false) : Briskly X 3 0 (shortK X H keep (Short.after1 t a p ts mu) closing) := by
  intro y L
  rcases step_short (X := X) (keep := keep) (kf := Short.after1 t a p ts mu) h hq y L with ⟨e, L', q, z⟩ | ⟨u, q⟩ <;> rw [q]
  · exact fun ⟨w, v⟩ => absurd v (z w)
  obtain ⟨h', -⟩ := h.afterAt (X := X) L.host u y.1
  generalize H.afterAt X L.host u y.1 = H' at h'
  generalize H.landingAt X u y.1 = w
  obtain ⟨pick, e, hp⟩ := picks_next (X := X) (keep := keep) (mu := mu) (H := H') t.row p.A (Short.digits p ts w.r.sum) (H.lineAfter L)
  rw [Short.after1, short_ask X H' _ keep _ _ _ e, Short.onPicks]
  by_cases ne : liveOf ts pick = []
  · rw [if_pos ne, short_fail]; trivial
  rw [if_neg ne, short_send]
  dsimp only
  have h2 := h'.briefing (X := X) (keep := keep) (Short.second t p ts (liveOf ts pick) (chosen pick) w.r.sum)
  have lv : (H'.briefing X (Short.second t p ts (liveOf ts pick) (chosen pick) w.r.sum) keep).l.live = (liveOf ts pick).length :=
    live_count b fun τ c => mem_of_digits (hp τ fun z => c (by rw [chosen, z]; rfl))
  have pos := lv ▸ mt List.length_eq_zero_iff.1 ne
  obtain ⟨z1, z2⟩ := h2.long (X := X) b m (by omega) (fun _ => pos) _
  rw [if_neg (by rw [z1]; omega)]
  exact ⟨by rw [Here.message_getD]; exact z2, brisk2 b m h2 rfl pos⟩
/-- The steps of four rounds, from the state in which they start. -/
theorem shaped_short (h : OnShort t i ts 0 H) (msg L) : ∃ y k L',
    next X ((lateShort X.K keep (serve keep) (fastSigning t i p ts msg) >>= closing).run H).run L = .wait y k L' ∧ Briskly X 3 0 k := by
  obtain ⟨mu, e⟩ := spend_next (X := X) (keep := keep) (p := p) (H := H) p.A msg L
  rw [Short.short_eq, short_ask X H L keep _ _ _ e, short_send]
  dsimp only
  have h2 := h.briefing (X := X) (keep := keep) (Short.first p ts)
  rw [if_neg (by rw [(h2.long (X := X) b m (by omega) (by omega) {}).1]; omega)]
  exact ⟨_, _, _, rfl, brisk1 b m h2 rfl⟩
omit b m

/-! ## Both phases -/
theorem lifted {α : Type} {q : Prg α} {a} {L} (h : GivesOn X L q (.ok a)) : next X ((lift q : Run G α).run H).run L = .done (.ok (a, H)) L :=
  Ev.bind' h (Ev.pure' _)
/-- The request passes the tests of an online phase. -/
def OnlinePasses (H : Here G) (p : ReadyBatch) (request : Bytes) : Prop := ∃ sid ts msg kind, decodeParts request = some [sid, ts, msg, [kind]] ∧
  let numbers := ts.tail.map (·.val)
  sid = H.l.sid ∧ ts = counted numbers ∧ (kind = 1 ∨ kind = 2) ∧ numbers.length ∈ Icc 1 32 ∧ numbers.Pairwise (· < ·) ∧
    (∀ τ ∈ numbers, p.image τ ≠ none) ∧ (kind = 1 → H.l.party ∈ H.l.task.signers)
theorem online_fails {request : Bytes} (no : ¬ OnlinePasses H p request) (L : Line) :
    next X ((onlineRun X.K keep p request).run H).run L = .done (.error .refused) L := by
  unfold onlineRun
  rw [Ev.get_bind]
  split
  · rename_i sid ts msg kind e
    rw [Ev.run_bind, show next X ((lift _ : Run G Unit).run H).run L = .done (.error .refused) L from Ev.bind_err (Ev.need_not fun u => ?_)]
    exact no ⟨sid, ts, msg, kind, e, by simpa only [decide_eq_true_eq] using u⟩
  · rfl
variable (s : Sound H.l.task) (hk : H.l.task.slots = 0) (ht : H.l.task.attempts ≠ 0) (old : H.l.party ∈ H.l.task.parties) (hn : 3 ≤ H.l.n) (low : ∀ τ, p.image τ ≠ none → τ < 32)
include s hk ht old hn low
theorem online_waits {request : Bytes} (yes : OnlinePasses H p request) (L : Line) : ∃ m f L',
    next X ((onlineRun X.K keep p request).run H).run L = .wait m f L' ∧
      Runs X (if part request 3 = [1] then fun _ _ => True else FitsAt H.l.task.parties H.l.task.f) (if part request 3 = [1] then 3 else 5) 0 f := by
  obtain ⟨sid, ts, msg, kind, e, u⟩ := yes
  have pk : part request 3 = [kind] := by rw [part, e]; rfl
  have b : Base H.l.task H.l.party (ts.tail.map (·.val)) := ⟨s, by rcases c : H.l.task with _ | _ | _ <;> first | rfl | exact absurd (c ▸ rfl) ht, hk, old,
    List.length_pos_iff.1 (mem_Icc.1 u.2.2.2.1).1, (mem_Icc.1 u.2.2.2.1).2, fun τ c => low τ (u.2.2.2.2.2.1 τ c), u.2.2.2.2.1.imp ne_of_lt⟩
  unfold onlineRun
  rw [Ev.get_bind]
  simp only [e, pk, List.cons.injEq, and_true]
  rw [Ev.run_bind, lifted (Ev.need_of (by simpa only [decide_eq_true_eq] using u))]
  dsimp only
  rw [Ev.run_bind, lifted (Ev.hash' ..)]
  dsimp only
  rw [Ev.set_bind]
  by_cases c : kind = 1
  · simp only [if_pos c, decide_eq_true c, if_true, ← bind_pure_comp]
    refine shaped_short b (u.2.2.2.2.2.2 c) ?_ msg L
    exact ⟨rfl, rfl, rfl, hn, by simp, rfl⟩
  · simp only [if_neg c, decide_eq_false c, Bool.false_eq_true, if_false]
    refine shaped_six b ?_ msg L
    exact ⟨rfl, rfl, rfl, hn, by simp, Nat.zero_le _, rfl⟩
theorem online_runs {request : Bytes} {L L' : Line} {m f} (e : next X ((onlineRun X.K keep p request).run H).run L = .wait m f L') :
    Runs X (if part request 3 = [1] then fun _ _ => True else FitsAt H.l.task.parties H.l.task.f) (if part request 3 = [1] then 3 else 5) 0 f := by
  by_cases yes : OnlinePasses H p request
  · obtain ⟨_, _, _, e', h⟩ := online_waits (X := X) (keep := keep) s hk ht old hn low yes L
    cases e.symm.trans e'; exact h
  · cases e.symm.trans (online_fails yes L)
end Refine.Helped
