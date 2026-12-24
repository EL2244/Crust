import Refine.MoulinHelped.Proof.Packed.State
import Refine.MoulinHelped.Proof.Wire.Back
import MoulinHelped.Proof.Packed.ShapeAll
open Common MoulinMajority MoulinMajority.Check MoulinHelped MoulinHelped.Packed
/-! # The model's steps of a packed batch, reply by reply -/
noncomputable section
namespace Refine.Helped.Packed
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
open MoulinHelped.Packed.Frame (heardTo tail)
variable {G : Setup} {X : Tables} {t : MoulinHelped.Task G} {i : Party G} {H H' : Here G} {x : Cut G} {common : Bytes}
  {γ γ' : ℕ → Broadcast G} {o : PartyState G}

/-- A call meets a claim for each a at once if it meets it for each a, and there is one. -/
theorem spec_all {α ι : Type} {m : Result α} {A : ι → Prop} {P : ι → α → Prop} {a₀ : ι} (h₀ : A a₀) (h : ∀ a, A a → m ⦃ P a ⦄) :
    m ⦃ r => ∀ a, A a → P a r ⦄ := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (h a₀ h₀)
  rw [e, spec_ok]
  intro a ha
  have := h a ha
  rwa [e, spec_ok] at this

/-- The fields of the rounds of a packed batch. -/
theorem rounds_eq (hk : t.slots ≠ 0) : t.rounds = let S := t.partyList; let R := t.rounders.sort (· ≤ ·); let W := dealtTo t true; let P := plan t
    [[.nonces, .octets R], [.packed 2, .octets S, .word 64], [.packed 3, .echo "dealt" S W, .toCoordinator R [(true, 2816 * t.candidates)], .word 64],
     [.packed 4, .octets R, .toCoordinator W [(false, 40), (true, 40)]], [.packed 5], [.packed 6],
     [.sum t.dealers [(false, 256 * t.attempts)], .packed 7, .image (1536 * t.attempts)], [.packed 8], [.packed 9], [.packed 10],
     [.packed 11, .clear (t.slots * openedIn t 11), .echo "held" S W], [.list [(false, 8), (false, 8), (true, 16)]],
     [.sum S [(false, 16 * P.k1 - 16)]], [.list [(false, 8)]], [.sum S [(false, 16 * P.k2)]], [.list [(false, 8)]],
     [.echo "gate" S W [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)]], [.echo "locked" S W]] := by
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed hk
  rfl
theorem fields_at {l : Link G} (h0 : l.attempts = 0) {n : ℕ} (hn : l.n = n) : l.fields = l.task.rounds.getD n [] := by
  rw [← hn]; exact if_pos h0

theorem reply_took (T : Took X H x common H') (hp : H'.past.length = H'.l.n) :
    (∀ e, 1 ≤ e → e ≤ H.l.n → H'.reply e = H.reply e) ∧ H'.reply (H.l.n + 1) = (H.landingAt X x common).r := by
  have l : H.past.reverse.length = H.l.n := by have := T.n; rw [T.past] at hp; simp at hp ⊢; omega
  simp only [Here.reply, T.past, List.reverse_cons]
  exact ⟨fun e h1 h2 => List.getD_append _ _ _ _ (by omega), by rw [List.getD_append_right _ _ _ _ (by omega)]; simp [l]⟩
theorem Later.self (H : Here G) : Later H H.reply H.own := ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
theorem Later.sent {s} (h : Later (H.sent' s) γ o) : Later H γ o := ⟨h.replies, h.keys, h.dith, h.handed⟩
/-- What agrees with a session after a reply agrees with it before. -/
theorem Later.before (h : Later H' γ o) (T : Took X H x common H') (hp : H'.past.length = H'.l.n) (hk : H.l.task.slots ≠ 0) : Later H γ o := by
  have n := T.n
  refine ⟨fun e h1 h2 => ?_, fun h0 => ?_, fun h2 => ?_, fun b y hy => ?_⟩
  · rw [h.replies e h1 (by omega), (reply_took T hp).1 e h1 h2]
  · rw [h.keys (by omega)]; simp only [Here.own, (T.kept h0).1]
  · rw [h.dith (by omega), T.dith (by omega)]
  · have := h.handed b y (by rw [T.t]; exact hy.trans_le (place_mono _ _ (by omega)))
    rw [T.party] at this
    rw [this, T.handed, Task.receives, if_neg hk]
    exact if_neg (by omega)
/-- What the reply hands the party fills the places of that reply. -/
theorem Later.fills (h : Later H' γ o) (T : Took X H x common H') (hk : H.l.task.slots ≠ 0) (b : Bool) {y : ℕ}
    (hy : y < gives H.l.task b (H.l.n + 1)) :
    o.received b H.l.party (place H.l.task b (H.l.n + 1) + y) = (H.linkAt X x common).received x b H.l.party y := by
  have e : place H.l.task b (H.l.n + 2) = _ := place_succ H.l.task b (H.l.n + 1)
  have := h.handed b (place H.l.task b (H.l.n + 1) + y) (by rw [T.t, T.n, show H.l.n + 1 + 1 = H.l.n + 2 from rfl]; omega)
  rw [T.party] at this
  rw [this, T.handed, Task.receives, if_neg hk]
  simp only [if_pos (show place H.l.task b (H.l.n + 1) ≤ place H.l.task b (H.l.n + 1) + y ∧
    place H.l.task b (H.l.n + 1) + y < place H.l.task b (H.l.n + 2) from ⟨by omega, by omega⟩), Nat.add_sub_cancel_left]

theorem heardTo_congr {n : ℕ} (h : ∀ e, 1 ≤ e → e ≤ n → γ e = γ' e) : heardTo γ n = heardTo γ' n :=
  List.map_congr_left fun e he => by rw [List.mem_range'_1] at he; rw [h e he.1 (by omega)]
theorem steps_of (ok : Ok t) (γ : ℕ → Broadcast G) (h : Test t γ 3) : ∀ n < 8, ∃ k, prog t n = .step (claimsAt t (n + 4)) k :=
  (shaped ok γ h).steps
theorem goes_of_send (ok : Ok t) {n s k} (h : (t.plan.party t i).after (heardTo γ n) = .send s k) : Packed.Goes t γ n := by
  by_contra c
  rw [Frame.after_fails ok.packed (steps_of ok γ) t.plan c] at h
  cases h
/-- After n replies the steps wait at k. On reply n + 1 they fail its test, or go on to round n + 2. -/
theorem flow_step (ok : Ok t) {n s k} (hn : n < 17) (h : (t.plan.party t i).after (heardTo γ n) = .send s k) :
    if Test t γ (n + 1) then k (γ (n + 1)) (γ (n + 1)).list = tail t i γ (n + 1) ∧
      ∃ k', tail t i γ (n + 1) = .send (sentAt t γ i (n + 2)) k' ∧
        (t.plan.party t i).after (heardTo γ (n + 1)) = .send (sentAt t γ i (n + 2)) k'
    else k (γ (n + 1)) (γ (n + 1)).list = .fail := by
  have go := goes_of_send ok h
  obtain ⟨k₀, e1, e2⟩ := Frame.steps_all (i := i) (steps_of ok γ) (by omega) go
  rw [(Frame.after_goes ok.packed (steps_of ok γ) t.plan go).1, e1] at h
  obtain rfl : k₀ = k := by injection h
  split_ifs at e2 ⊢ with c
  · have go' : Packed.Goes t γ (n + 1) := fun e he => (Nat.lt_or_eq_of_le he).elim (fun l => go e (by omega)) fun l => l ▸ c
    obtain ⟨k', e3, -⟩ := Frame.steps_all (i := i) (steps_of ok γ) (by omega) go'
    exact ⟨e2, k', e3, by rw [(Frame.after_goes ok.packed (steps_of ok γ) t.plan go').1, e3]⟩
  · exact e2

/-- Rounds 2 to 17 are plain steps, and none is the last. -/
theorem sent_plain {n : ℕ} (h2 : 2 ≤ n) (h17 : n ≤ 17) : (sentAt t γ i n).step = .other ∧ (sentAt t γ i n).spread = false := by
  interval_cases n <;> exact ⟨rfl, rfl⟩
theorem not_last (hk : H.l.task.slots ≠ 0) (h0 : H.l.attempts = 0) (h1 : 1 ≤ H.l.n) (h16 : H.l.n ≤ 16) (hl : H.l.fast = false) (s)
    (hs : s.step = .other) : ¬ (H.sent' s).IsLast := by
  have el : (H.sent' s).l.fast = false := hl
  have en : (H.sent' s).l.n = H.l.n := rfl
  have ew : (H.sent' s).l.task.receivers = ∅ := Task.new_packed hk
  have e : (H.sent' s).l.fields = H.l.task.rounds.getD H.l.n [] := fields_at (l := (H.sent' s).l) h0 rfl
  have e0 : (H.sent' s).l.attempts = 0 := h0
  have ek : (H.sent' s).l.task.slots ≠ 0 := hk
  rw [Here.IsLast, e, rounds_eq hk, en]
  generalize H.l.n = n at h1 h16
  interval_cases n <;> simp [e0, ek, el, ew]
theorem echoes (hk : H.l.task.slots ≠ 0) (h0 : H.l.attempts = 0) (h1 : 1 ≤ H.l.n) (h16 : H.l.n ≤ 16) :
    ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ (sentAt H.l.task γ H.l.party (H.l.n + 1)).echo := by
  have key (w F M) : ∀ j ∈ (Field.echo w H.l.task.partyList (dealtTo H.l.task true) F M : MoulinHelped.Field G).sources H.l.task H.l.party, j ∈ echo H.l.task H.l.party := by
    intro j hj
    simp only [Field.sources, Field.senders, Field.targets, Bool.false_eq_true, if_false, List.mem_filter, decide_eq_true_eq] at hj
    rw [echo, if_pos (by simpa [dealtTo] using List.mem_of_mem_erase (of_decide_eq_true hj.2))]
    exact mem_olds.1 hj.1
  rw [fields_at h0 rfl, rounds_eq hk]
  generalize H.l.n = n at h1 h16
  interval_cases n <;> simp [isTagged] <;> exact key _ _ _
theorem cut_of {v : Vals} {a b : ℕ} (h1 : ∀ i, a ≤ i → (v i).1 = 0) (h2 : ∀ i, b ≤ i → (v i).2 = 0) : v = cut (a, b) v := by
  funext n; simp only [cut]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs
  exacts [rfl, h1 n (by omega), rfl, h2 n (by omega)]
theorem narrow_p (y : Kp × Kq) {n : ℕ} (h : 8 ≤ n) : (narrow y n).1 = 0 := dif_neg (by omega)
theorem narrow_q (y : Kp × Kq) {n : ℕ} (h : 16 ≤ n) : (narrow y n).2 = 0 := dif_neg (by omega)
theorem narrow_q0 (y : Kp) (n : ℕ) : (narrow (y, 0) n).2 = 0 := by simp [narrow, nth]
/-- A party reads its own listed entries back from the reply. -/
theorem reads_back (s : Sound H.l.task) (hk : H.l.task.slots ≠ 0) (h0 : H.l.attempts = 0) (h1 : 1 ≤ H.l.n) (h16 : H.l.n ≤ 16) :
    (H.sent' (sentAt H.l.task γ H.l.party (H.l.n + 1))).ReadsBack X := by
  have ok (z) : RoundOk (H.sent' z).l := roundOk_session s h0 (.inl (Task.new_packed hk))
  have e (z) : (H.sent' z).l.fields = H.l.task.rounds.getD H.l.n [] := fields_at (l := (H.sent' z).l) h0 rfl
  have listed (S E y f) (hf : f ∈ H.l.task.rounds.getD H.l.n []) (hl : isListed f) (hn : f ≠ .nonces) (hs : H.l.party ∈ S → H.l.party ∈ f.senders H.l.task)
      (hc : H.l.party ∈ S → y H.own = cut (Form.span (f.entry H.l.task H.l.party)) (y H.own)) :
      (H.sent' (listSent H.l.party S E y)).ReadsBack X := by
    by_cases m : H.l.party ∈ S
    · refine back_of_cut X (ok _) rfl (by rw [e]; exact hf) hl hn (hs m) ?_
      show (if H.l.party ∈ S then y H.own else 0) = cut _ (if H.l.party ∈ S then y H.own else 0)
      rw [if_pos m]; exact hc m
    · exact back_of_quiet X (decide_eq_false m)
  rw [rounds_eq hk] at listed
  generalize H.l.n = n at h1 h16 listed
  interval_cases n
  on_goal 11 =>
    refine listed _ _ _ (.list [(false, 8), (false, 8), (true, 16)]) (by simp) rfl (by simp) (by simp [Field.senders]) fun _ =>
      cut_of (a := 16) (b := 16) (fun i h => ?_) fun i h => ?_
    · simp only [cat, if_neg (show ¬ i < 8 by omega)]; exact narrow_p _ (by omega)
    · simp only [cat, Nat.not_lt_zero, if_false]; exact narrow_q _ (by omega)
  on_goal 12 =>
    exact listed _ _ _ (.list [(false, 8)]) (by simp) rfl (by simp) (by simp [Field.senders]) fun _ =>
      cut_of (a := 8) (b := 0) (fun i h => narrow_p _ h) fun i _ => narrow_q0 _ i
  on_goal 13 =>
    exact listed _ _ _ (.list [(false, 8)]) (by simp) rfl (by simp) (by simp [Field.senders]) fun _ =>
      cut_of (a := 8) (b := 0) (fun i h => narrow_p _ h) fun i _ => narrow_q0 _ i
  on_goal 13 =>
    refine listed _ _ _ (.echo "gate" H.l.task.partyList (dealtTo H.l.task true) [(false, 16), (false, 8)] [(false, 24), (false, 8), (true, 16)])
      (by simp) rfl (by simp) (fun m => mem_olds.2 m) fun _ => ?_
    simp only [Field.entry, if_neg hk, gate]
    by_cases m : H.l.party ∈ H.l.task.holders
    · rw [if_pos m, if_pos (mem_kept.2 m)]
      refine cut_of (a := 56) (b := 16) (fun i h => ?_) fun i h => ?_
      · simp only [cat, if_neg (show ¬ i < 24 by omega), if_neg (show ¬ i - 24 < 24 by omega)]; exact narrow_p _ (by omega)
      · simp only [cat, Nat.not_lt_zero, if_false]; exact narrow_q _ (by omega)
    · rw [if_neg m, if_neg (mem_kept.not.2 m)]
      refine cut_of (a := 24) (b := 0) (fun i h => ?_) fun i h => ?_
      · simp only [cat, if_neg (show ¬ i < 24 by omega)]; rfl
      · simp only [cat, Nat.not_lt_zero, if_false]; rfl
  all_goals exact back_of_quiet X rfl
end Refine.Helped.Packed
