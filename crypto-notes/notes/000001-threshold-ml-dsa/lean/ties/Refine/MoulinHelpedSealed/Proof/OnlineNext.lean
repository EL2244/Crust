import Refine.MoulinHelpedSealed.Proof.OnlineReply
/-! # The next message of an online phase, on both sides -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.Helped (mem_olds afterAt_eq hashed)
open Refine.MoulinHelpedSealed.Ev (tookLate)
namespace Online
def liveAt : Step → ℕ | .testValue y => (List.range 32).countP (y · ≠ none) | .accept y | .release y => (List.range 32).countP (y · ≠ none) | _ => 0
def takenAt (t : MoulinHelped.Task G) (r : Broadcast G) : ℕ := (fit G.point t.parties t.f r.list).elim 0 fun y => (List.range 32).countP fun n => (y 0 n).1 = 1
def picksAt : Step → Bytes | .testValue y => Here.picksOf y | _ => []
/-- The run has taken the replies X since its request. -/
structure Since (c : Sessions.Phase G) (ts : List ℕ) (X : List (Broadcast G)) : Prop where
  (ne : ts ≠ []) (quiet : ∀ x ∈ X, x.request.1 = []) (past : ∃ msg rest, c.transcript.past = X ++ { request := (ts, msg) } :: rest)
theorem Since.link {c : Sessions.Phase G} {ts X m b} (h : Since c ts X) (hh : c.log.head? = some (m, b)) : (faceAt c).depth = X.length ∧ ∀ j,
    (linkOf (faceAt c) j).fields = (onlineRounds c.transcript.task ts.length (liveAt m.step) (takenAt c.transcript.task (c.transcript.past.headD {}))).getD X.length [] ∧
    (linkOf (faceAt c) j).picks = picksAt m.step := by
  obtain ⟨msg, rest, e⟩ := h.past
  have ef : faceAt c = ⟨c.transcript.task, c.transcript.past, m.step, m.echo, m.lists, m.spread⟩ := by unfold faceAt; rw [hh]
  have d : (faceAt c).depth = X.length := by
    rw [ef, Face.depth, e, List.findIdx_append, List.findIdx_eq_length.2 fun x hx => by simp [h.quiet x hx], if_neg (lt_irrefl _), List.findIdx_cons]
    simp [h.ne]
  refine ⟨d, fun j => ?_⟩
  have lt : X.length < (faceAt c).past.length := by rw [ef, e]; simp
  have rq : ((faceAt c).past.getD X.length {}).request.1 = ts := by rw [ef, e]; simp
  unfold linkOf
  dsimp only
  have nf : ((faceAt c).past.getD X.length {}).fast = false := by rw [ef, e]; simp
  rw [d, if_pos lt, rq, nf]
  refine ⟨?_, by rw [ef]; dsimp only; cases m.step <;> rfl⟩
  rw [Link.fields, if_neg (by simpa using h.ne), ef]
  dsimp only
  congr 2
theorem staged_picks (H : Here G) (b e l s) (st : Step) : (H.sending b e l s st).l.picks = picksAt st := by cases st <;> rfl
theorem picks_le (st : Step) : (picksAt st).length ≤ 8192 := by
  cases st
  case testValue y =>
    rw [picksAt, Here.picksOf, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 256 fun n hn => ?_).trans (by rw [List.length_map, List.length_range]; decide)
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hn
    cases y τ
    · exact Nat.zero_le _
    · rw [Option.elim_some, List.length_ofFn]
  all_goals simp [picksAt]
theorem count_live {l : List ℕ} (hr : l.Pairwise (· < ·)) (lo : ∀ τ ∈ l, τ < 32) {β : Type} (y : ℕ → Option β) (hy : ∀ τ < 32, y τ ≠ none ↔ τ ∈ l) :
    (List.range 32).countP (y · ≠ none) = l.length := by
  rw [List.countP_eq_length_filter, ← rising_eq hr fun τ => ⟨fun u => ⟨lo τ u, decide_eq_true ((hy τ (lo τ u)).2 u)⟩, fun u => (hy τ u.1).1 (of_decide_eq_true u.2)⟩]
theorem fit_cut {t : MoulinHelped.Task G} (s : Refine.Helped.Sound t) {u : Party G → Vals} {a n} (e : fit G.point t.parties t.f u = some a)
    (hu : ∀ j ∈ t.parties, u j = cut (n, 0) (u j)) {k} (hk : n ≤ k) : (a 0 k).1 = 0 := by
  have := fit_unique (c' := fun d => cut (n, 0) (a d)) (((s.setup.2 t.committee).1.injOn).mono (Finset.coe_subset.2 s.task.1)) (fun j _ => (s.setup.1 j).2)
    (by have := s.olds_pos.1; rw [Task.partyList, Finset.length_sort] at this; omega) e (fun j hj => ?_) 0 (Nat.zero_le _)
  · rw [this]; exact if_neg (by omega)
  rw [hu j hj, fit_spec e j hj]
  funext i
  refine Prod.ext ?_ ?_
  · simp only [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum]; split <;> simp
  · simp [cut, curve, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_sum]
variable {F : Fixed G V} {pub H0 keep p ts mu r wt s H k} {c : Sessions.Phase G} {v v' : Dig} {m X y q z} {b : sign.Batch}
/-- The step after a reply that passes sends a message of the next shape, or the last one. -/
theorem next_shape (hs : SignAt (G := G) F.X .live pub H0 keep p ts mu r wt s H k) (hb : Refine.Helped.Sign.Loaded .live b H0 keep p) (h : Beside F c H v m) (sh : Shape H r)
    (since : Since c ts X) (hX : X.length = r) (hc : H.l.cut y q = some z) {r₁ : Broadcast G} (h1 : r₁.request.1 = []) (h2 : H.spread = false → r₁.list = (H.landingAt F.X z y).lst)
    (hv : List.ofFn v' = hashed F.X "view" [H.l.digest, y]) (o) {m' k'} (e : answered F.X (k (H.landingAt F.X z y).r (H.landingAt F.X z y).lst) = .send m' k') (w) :
    let H' := (H.afterAt F.X o z y).sending (m'.body keep) m'.echo m'.lists m'.spread m'.step
    let c' : Sessions.Phase G := { tookLate c r₁ with wait := w, log := (m', m'.body keep) :: c.log }
    Beside F c' H' v' m' ∧ Since c' ts (r₁ :: X) ∧ if H'.IsLast then m'.echo = ∅ ∧ ∃ n, n ≠ 0 ∧ H'.l.fields = [.toCoordinator H'.l.task.partyList [(true, 1280 * n)]]
      else Shape H' (r + 1) ∧ H'.echo = H'.l.task.parties := by
  intro H' c'
  have n0 := hs.ne hb
  have ph : InPhase H0 ts (r + 1) H' := (hs.after hb o z y).sending ..
  have t0 := hs.phase.t
  have sn : Since c' ts (r₁ :: X) := ⟨since.ne, by simpa [h1] using since.quiet, by obtain ⟨a, b, e⟩ := since.past; exact ⟨a, b, congrArg (r₁ :: ·) e⟩⟩
  obtain ⟨-, lk⟩ := sn.link (m := m') (b := m'.body keep) rfl
  have ct : c'.transcript.task = H0.l.task := h.task.trans t0
  have fs := ph.fields hs.asked
  have old := hb.old
  have h32 := hs.asked.le
  obtain ⟨lv, -, tk⟩ := afterAt_parts (X := F.X) n0 o z y
  have key : (onlineRounds H0.l.task ts.length (liveAt m'.step) (takenAt H0.l.task r₁)).getD (r + 1) [] = H'.l.fields ∧
      if H'.IsLast then m'.echo = ∅ ∧ ∃ n, n ≠ 0 ∧ H'.l.fields = [.toCoordinator H'.l.task.partyList [(true, 1280 * n)]] else Shape H' (r + 1) ∧ H'.echo = H'.l.task.parties := by
    have ls (x step) (e : m' = listSent H0.l.task H0.l.party x step) : H'.lists = true ∧ H'.spread = false ∧ H'.echo = H'.l.task.parties ∧
        (∀ j, H'.l.last.entry j = H'.l.last.entry H'.l.party) ∧ H'.l.last.entry H'.l.party = x keep := by
      subst e; exact ⟨decide_eq_true old, rfl, ph.t ▸ rfl, fun _ => rfl, if_pos old⟩
    have hh := hs.holds
    cases hh with
    | one =>
      cases e
      have f1 : H'.l.fields = [.batched "w" (true, 1536 * ts.length)] := fs
      refine ⟨f1.symm, ?_⟩
      rw [if_neg (by simp [Here.IsLast, f1])]
      refine ⟨.spread _ rfl h32 f1 rfl rfl rfl fun j hj => ?_, ph.t ▸ rfl⟩
      rw [ph.t] at hj ⊢
      show (if j ∈ _ then _ else _) = cut _ (if j ∈ _ then _ else _)
      rw [if_pos hj]; exact symbols_cut ..
    | two =>
      unfold after2 at e
      cases q : fit G.point H0.l.task.parties H0.l.task.f (H.landingAt F.X z y).lst <;> rw [q] at e <;> cases e
      obtain ⟨a1, a2, a3, a4, a5⟩ := ls _ _ rfl
      have f1 : H'.l.fields = [.echo "w listed" H0.l.task.partyList H0.l.task.partyList [(true, H0.l.task.groups (1536 * ts.length))]] := fs
      refine ⟨f1.symm, ?_⟩
      rw [if_neg (not_last f1 ph.party hb)]
      refine ⟨.listed _ true _ (by simp) ((groups_le ..).trans (by omega)) (ph.t ▸ f1) a1 a2 (.inl ⟨rfl, rfl, rfl⟩) a4 ?_, a3⟩
      rw [a5, ph.t]; funext n
      have z0 : Check.ceilDiv 0 (H0.l.task.f + 1) = 0 := by simp [Check.ceilDiv]
      simp only [cat, cut, span, z0, if_true, Nat.not_lt_zero, if_false]; split <;> rfl
    | three =>
      unfold after3 at e
      cases q : fit G.point H0.l.task.parties H0.l.task.f (H.landingAt F.X z y).lst <;> rw [q] at e
      · cases e
      change fourth _ _ _ _ _ = _ at e
      unfold fourth at e
      split at e <;> cases e
      obtain ⟨a1, a2, a3, a4, a5⟩ := ls _ _ rfl
      refine ⟨fs.symm, ?_⟩
      have f1 : H'.l.fields = [.echo "gv" H0.l.task.partyList H0.l.task.partyList [(false, H'.l.live)]] := fs
      rw [if_neg (not_last f1 ph.party hb)]
      refine ⟨.listed _ false _ (by simp) (ph.live.trans (by omega)) (ph.t ▸ f1) a1 a2 (.inr (.inl ⟨rfl, rfl⟩)) a4 ?_, a3⟩
      rw [a5, show H'.l.live = _ from count_live (hs.asked.rises.filter _) (fun τ u => hs.asked.low τ (List.mem_of_mem_filter u)) _ fun τ _ => ?_]
      · exact cut_byAttempt_one ..
      · refine ⟨fun u => List.mem_filter.2 ⟨by_contra fun c => u ?_, decide_eq_true u⟩, fun u => of_decide_eq_true (List.mem_filter.1 u).2⟩
        simp [chosen, pickAt, digitsOf, List.idxOf?_eq_none_iff.2 c]
    | four el _ _ _ _ hl =>
      unfold after4 at e
      cases q : fit G.point H0.l.task.parties H0.l.task.f (H.landingAt F.X z y).lst <;> rw [q] at e <;> cases e
      obtain ⟨a1, a2, a3, a4, a5⟩ := ls _ _ rfl
      have l' : H'.l.live = _ := lv.trans hl
      have f1 : H'.l.fields = [.echo "acc" H0.l.task.partyList H0.l.task.partyList [(false, H'.l.live)]] := fs
      refine ⟨?_, ?_⟩
      · rw [f1, l']
        subst el
        refine congrArg (fun n => [Field.echo "acc" H0.l.task.partyList H0.l.task.partyList [(false, n)]])
          (count_live (hs.asked.rises.filter _) (fun τ u => hs.asked.low τ (List.mem_of_mem_filter u)) _ fun τ _ => ?_)
        simp [Refine.Helped.Sign.gvOf, List.idxOf?_eq_none_iff, Refine.Helped.Sign.liveOf]
      rw [if_neg (not_last f1 ph.party hb)]
      refine ⟨.listed _ false _ (by simp) (ph.live.trans (by omega)) (ph.t ▸ f1) a1 a2 (.inr (.inr ⟨rfl, rfl, rfl⟩)) a4 ?_, a3⟩
      rw [a5, l']; exact cut_byAttempt_one ..
    | five el _ _ _ sp hl =>
      rename_i l _ _ _
      unfold after5 at e
      cases q : fit G.point H0.l.task.parties H0.l.task.f (H.landingAt F.X z y).lst <;> rw [q] at e
      · cases e
      rename_i a
      dsimp only [Option.elim] at e
      split at e <;> cases e
      rename_i ne
      have f1 : H'.l.fields = [.toCoordinator H0.l.task.partyList [(true, 1280 * H'.l.taken)]] := fs
      have lst : (H.landingAt F.X z y).r.list = (H.landingAt F.X z y).lst := by simp only [Here.landingAt, sp]; rfl
      have t1 : H'.l.taken = (List.range l.length).countP fun n => (a 0 n).1 = 1 := by
        refine tk.trans ?_; rw [t0, lst, q, hl]; rfl
      have l32 : l.length ≤ 32 := hl ▸ hs.phase.live
      obtain ⟨f, w, x, hn, -, sp', -, -, hx⟩ := sh.named
      have t2 : takenAt H0.l.task r₁ = H'.l.taken := by
        rw [takenAt, h2 sp, q, t1, Option.elim, show List.range 32 = List.range l.length ++ List.range' l.length (32 - l.length) by
          rw [List.range_eq_range', List.range_eq_range', show List.range' l.length (32 - l.length) = List.range' (0 + 1 * l.length) (32 - l.length) by simp,
            List.range'_append, Nat.add_sub_cancel' l32], List.countP_append, (List.countP_eq_zero (l := List.range' l.length _)).2 fun n hn' => ?_, Nat.add_zero]
        have f0 : H.l.fields = [.echo "acc" H.l.task.partyList H.l.task.partyList [(false, l.length)]] := by rw [hs.phase.fields hs.asked, hl, t0]; rfl
        have li : H.lists = true := by
          cases sh with
          | quiet a => cases a
          | spread _ a => cases a
          | listed _ _ _ _ _ _ l => exact l
        have ex : x = (false, l.length) := by have := hn.fields.symm.trans f0; rw [(hx li sp).2] at this; exact (by simpa using this : _ ∧ _).2
        rw [fit_cut (t0 ▸ h.sound) q (fun j hj => ?_) (List.mem_range'_1.1 hn').1]
        · simp
        · have := (lst_at h hn hs.flies.ok hc sp' (t0 ▸ hj) (by simp [sp])).1
          rwa [ex] at this
      refine ⟨by rw [f1, t2]; rfl, ?_⟩
      rw [if_pos (by simp [Here.IsLast, f1, ph.attempts, hs.asked.ne])]
      refine ⟨rfl, _, fun u => ne ?_, ph.t ▸ f1⟩
      rw [t1, List.countP_eq_zero] at u
      exact List.filter_eq_nil_iff.2 fun τ hτ => u _ (List.mem_range.2 (List.idxOf_lt_length_of_mem hτ))
  obtain ⟨kk, -, -, _, el⟩ := afterAt_eq (X := F.X) z y n0 o
  refine ⟨⟨⟨h.party.1, ph.party.trans (hs.phase.party.symm.trans h.party.2)⟩, ct.trans ph.t.symm, rfl, rfl, rfl, rfl, fun j => ?_,
    fun j => (lk j).2.trans (staged_picks ..).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sn, key.2⟩
  · rw [(lk j).1, ct, List.length_cons, hX]; exact key.1
  · show (H.afterAt F.X o z y).l.digest = _
    rw [el, hv]; simp only [Here.linkAt, if_neg n0]
  · rw [ph.t, ← t0, ph.keys, ← hs.phase.keys]; exact h.keys
  · rw [ph.t, ← t0]; exact h.home
  · rw [ph.t, ← t0]; exact h.plain
  · rw [ph.t, ← t0]; exact h.mem
  · rw [ph.t, ← t0]; exact h.sound
  · rw [staged_picks]; exact picks_le _
end Online
end Refine.MoulinHelpedSealed
