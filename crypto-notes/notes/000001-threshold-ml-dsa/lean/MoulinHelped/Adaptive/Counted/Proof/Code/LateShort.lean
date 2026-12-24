-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateShort`.
import MoulinHelped.Adaptive.Counted.Proof.Code.LateField
import MoulinHelped.Adaptive.Counted.Proof.Code.LateSign
open Common Cost Shared.Gauss Moulin MoulinMajority MoulinHelped.MacField MoulinHelped.Adaptive.MacField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {t : Task G} {i : Party G} {o : OutputShares}

theorem ev_nought (M : ℕ) : Ev E v 0 (upto M) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, Nat.zero_le _⟩, le_rfl⟩
theorem ev_gate {l : List ℕ} {s : ℕ × ℕ} {N N' a b : ℕ} {y : Vals} {own : ℕ → Prop} {holds : Vals → Prop} {c₁ c₂ c₃ c₄ c₅ c₆ c₇ m₁ m₂ m₃ m₄ m₅ m₆ m₇}
    (e : ∀ k, own k ↔ ownAt N a b k) (e' : ∀ v, holds v ↔ ∀ k, ownAt N' a b k → (y k).2 + (v k).2 = 0) (h₁ : Ev E v l tried c₁ m₁)
    (h₂ : Ev E v s (_root_.Cost.both (upto 1536) (upto 1536)) c₂ m₂) (h₃ : Ev E v N (upto (2 ^ 16)) c₃ m₃) (h₄ : Ev E v N' (upto (2 ^ 16)) c₄ m₄)
    (h₅ : Ev E v a (upto 128) c₅ m₅) (h₆ : Ev E v b (upto 128) c₆ m₆) (h₇ : Ev E v y vals c₇ m₇) :
    Ev E v () (fun _ => gated holds fun v => cut (s.1 * l.length, s.2 * l.length) fun k => ((v k).1, if own k then 0 else (v k).2))
      (.comp gate_made.code (.pair c₁ (.pair c₂ (.pair c₃ (.pair c₄ (.pair c₅ (.pair c₆ (.pair c₇ (.num 0)))))))))
      (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + 2 ^ 13 + 9) :=
  ((ev_pair h₁ (ev_pair h₂ (ev_pair h₃ (ev_pair h₄ (ev_pair h₅ (ev_pair h₆ (ev_pair h₇ (y := ()) (r' := any) (evEnd.as fun _ _ => trivial)))))))).comp
    (gate_made.spec E l s N N' a b y own holds e e')).le (by omega)
theorem ev_inRow {l : List ℕ} {s : ℕ × ℕ} {x : ℕ → Vals} (h₁ : Ev E v l tried c m) (h₂ : Ev E v s (_root_.Cost.both (upto 1536) (upto 1536)) c' m')
    (h₃ : Ev E v x (lower 32 cellsT) c'' m'') :
    Ev E v (inRow l s x) vals (.comp inRow_made.code (.pair c (.pair c' (.pair c'' (.num 0))))) (m + m' + m'' + 2 ^ 31 + 5) :=
  ((ev_pair h₁ (ev_pair h₂ (ev_pair h₃ (y := ()) (r' := any) (evEnd.as fun _ _ => trivial)))).comp (inRow_made.spec E l s x)).le (by omega)
theorem owned_made : Made (2 ^ 9) fun c => ∀ E (n : ℕ) (l : List ℕ) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both tried any) (n, l, ()) w →
    Ev E w (8 * n * l.length) (upto (2 ^ 16)) c (2 ^ 12) := by
  apply Exists.intro
  refine ⟨fun E n l w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · exact Ev.wantCode.upto ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 h.1.2) h.2.1.1).trans (by decide))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def shutting (t : Task G) (i : Party G) (c : ℕ → Option Chal) (live : List ℕ) (gv : ℕ → Option Fp) (x : Vals) : PostCommit G Unit := do
  let own (k : ℕ) := k < 8 * #t.signers * live.length ∧ k % #t.signers = (t.signers.sort (· ≤ ·)).idxOf i
  let y ← summed live (4, 8 * #t.signers) (fun o τ => MacField.narrow (testGap t ((c τ).getD 0) ((gv τ).getD 0) τ o - (MacField.wide (macOf t τ o)).1, 0) +
    ofQ fun k => (depositOf t τ o (8 + k) + macTimes t τ o (MacField.element x (live.idxOf τ)) k).2) (.accept gv) own
  let _ ← summed live (1280, 0) (fun o τ => lifted ((c τ).getD 0) τ o + skip (1508, 0) (depositOf t τ o) +
    macTimes t τ o (MacField.element y (live.idxOf τ))) (.release gv) (holds := fun v => ∀ k, own k → (y k).2 + (v k).2 = 0)
  .fail
def weighing (t : Task G) (i : Party G) (d : ℕ → Fp) (ts : List ℕ) (w : Vals) (c : ℕ → Option Chal) (live : List ℕ) : PostCommit G Unit := do
  require (live ≠ [])
  let x ← summed live (1, 8) (fun o τ => ofP (fun _ => testShare t d ((c τ).getD 0) τ o) +
    ofQ fun k => (depositOf t τ o k - inner (o .macKeys) (skip (0, 1536 * ts.idxOf τ) w) k - macOf t τ o k).2) (.testValue c)
  shutting t i c live (fun τ => (live.idxOf? τ).map fun n => (x n).1) x
theorem shutting_made : Made (2 ^ 17 + 2 ^ 15) fun c => ∀ (G : Setup) (E : Library) (β : ℕ) (t : Task G) (i : Party G) (o : OutputShares) (n b : ℕ)
    (ch : ℕ → Option Chal) (live : List ℕ) (gs : ℕ → Option Fp) (x : Vals), #t.signers = n → (t.signers.sort (· ≤ ·)).idxOf i = b → ∀ w,
    _root_.Cost.both row (_root_.Cost.both (upto 128) (_root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both chals (_root_.Cost.both tried (_root_.Cost.both (fits (2 ^ 24) (table (maybe fp))) (_root_.Cost.both vals any)))))))
      (t.row, n, b, o, ch, live, gs, x, ()) w →
    PlaysLate β E t o w (shutting t i ch live gs x) any c (5 * 2 ^ 35) := by
  apply Exists.intro
  refine ⟨fun G E β t i o n b ch live gs x hn hb w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; have h7 := var 7 h.2.2.2.2.2.2.2.1
    have e : n ≤ 128 := h.2.1.2
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    unfold shutting
    simp only [gateGap_eq, guarded_eq, macOf, depositOf, hn, hb]
    generalize t.row = r at h0 ⊢
    apply Plays.le
    · have g3 : Ev E w (4, 8 * n) (_root_.Cost.both (upto 1536) (upto 1536)) _ _ :=
        ev_pair ((ev_upto (N := 4) (by decide)).as fun _ q => ⟨q.1, by decide⟩) (Ev.wantCode.upto (by omega))
      apply playSummed
      · rw [inRow_cut]; exact ev_inRow Ev.want g3 (calls (fourth_field.spec E r n o ch gs live x))
      · exact step_acc
      · exact ev_gate (N' := 0) (y := 0) (fun _ => Iff.rfl) (by simp [ownAt]) Ev.want g3 (calls (owned_made.spec E n live)) (ev_nought _) Ev.want Ev.want ev_vals0
      intro y
      apply playSummed
      · apply evHave (calls (answers_made.spec E ch o)); intro _
        rw [inRow_cut]
        exact ev_inRow Ev.want (ev_lens 1280 0) (calls (fifth_field.spec E n o
          (fun τ => (fun k => (o (.nonce τ) k).2 + scale ((ch τ).getD 0) (fun k => (o .key k).2) k : Vec 5 Fq)) live y.a.1.sum))
      · exact step_shut
      · exact ev_gate (N := 0) (a := n) (b := b) (by simp [ownAt]) (fun _ => Iff.rfl) Ev.want (ev_lens 1280 0) (ev_nought _)
          (calls (owned_made.spec E n live)) Ev.want Ev.want Ev.want
      exact fun _ => Plays.fail
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem weighing_made : Made (2 ^ 18) fun c => ∀ (G : Setup) (E : Library) (β : ℕ) (t : Task G) (i : Party G) (o : OutputShares) (n b : ℕ)
    (d : ℕ → Fp) (ts : List ℕ) (x : Vals) (ch : ℕ → Option Chal) (live : List ℕ), #t.signers = n → (t.signers.sort (· ≤ ·)).idxOf i = b → ∀ w,
    _root_.Cost.both row (_root_.Cost.both (upto 128) (_root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both cellsP (_root_.Cost.both tried (_root_.Cost.both vals (_root_.Cost.both (fits (2 ^ 24) (table (maybe chal)))
      (_root_.Cost.both tried any)))))))) (t.row, n, b, o, d, ts, x, ch, live, ()) w →
    PlaysLate β E t o w (weighing t i d ts x ch live) any c (10 * 2 ^ 37 + 2 ^ 33) := by
  apply Exists.intro
  refine ⟨fun G E β t i o n b d ts x ch live hn hb w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1; have h7 := var 7 h.2.2.2.2.2.2.2.1; have h8 := var 8 h.2.2.2.2.2.2.2.2.1
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8
    unfold weighing
    simp only [macOf, depositOf, hn]
    apply Plays.le
    · apply playGuard (calls (some_made.spec E live)); intro _
      apply playSummed
      · apply (calls (gvs_made.spec E G t d ch o)).keep; intro u q
        have : Has _ (fun τ => testShare t d ((ch τ).getD 0) τ o) u := ⟨q⟩
        rw [inRow_cut]
        exact ev_inRow Ev.want (ev_lens 1 8) (calls (third_field.spec E n o (fun τ => testShare t d ((ch τ).getD 0) τ o) ts x))
      · exact step_gv
      · exact ev_gate (N := 0) (N' := 0) (a := 0) (b := 0) (y := 0) (by simp [ownAt]) (by simp [ownAt]) Ev.want (ev_lens 1 8) (ev_nought _) (ev_nought _) (ev_nought _) (ev_nought _) ev_vals0
      intro y
      apply playHave (calls (gated_made.spec E live y.a.1.sum)); intro _
      exact playOn (shutting_made.spec G E β t i o n b ch live _ y.a.1.sum hn hb)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem short_eq (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : fastSigning t i p ts m = (do
    let mu ← ask (.spend p.key p.A m)
    let x ← summed ts (0, 1536) (fun o τ => ofQ (imaged p.A τ o)) (.w p.A fun τ => if τ ∈ ts then (p.image τ).getD 0 else 0)
    let pk ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k =>
      (x (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k)
    weighing t i p.maskedKey ts x (fun τ => (pk τ).map (·.c)) (ts.filter fun τ => (pk τ).map (·.c) ≠ none)) := by
  unfold fastSigning weighing shutting
  dsimp only
theorem shortOn_made : Made (2 ^ 18 + 2 ^ 16) fun c => ∀ (G : Setup) (E : Library) (β : ℕ) (t : Task G) (i : Party G) (o : OutputShares) (n b : ℕ)
    (p : ReadyBatch) (ts : List ℕ) (y : Bytes), #t.signers = n → (t.signers.sort (· ≤ ·)).idxOf i = b → ∀ w,
    _root_.Cost.both row (_root_.Cost.both (upto 128) (_root_.Cost.both (upto 128) (_root_.Cost.both keep (_root_.Cost.both pool (_root_.Cost.both tried (_root_.Cost.both (sized β) any)))))) (t.row, n, b, o, p, ts, y, ()) w →
    PlaysLate β E t o w (fastSigning t i p ts y) any c (10 * 2 ^ 37 + 2 ^ 34) := by
  apply Exists.intro
  refine ⟨fun G E β t i o n b p ts y hn hb w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1
    have h5 := var 5 h.2.2.2.2.2.1; have h6 := var 6 h.2.2.2.2.2.2.1
    dsimp only at h0 h1 h2 h3 h4 h5 h6
    rw [short_eq]
    apply Plays.le
    · apply playAsk ask_spend; intro mu
      apply playOnce (got_mu mu p.key p.A y); intro _ _
      apply playOnce (calls (images_made.spec E ts p.image)); intro _ _
      apply playSummed
      · exact ev_inRow Ev.want (ev_lens 0 1536) (calls (second_field.spec E p.A o))
      · exact step_w
      · exact ev_gate (N := 0) (N' := 0) (a := 0) (b := 0) (y := 0) (by simp [ownAt]) (by simp [ownAt]) Ev.want (ev_lens 0 1536) (ev_nought _) (ev_nought _) (ev_nought _) (ev_nought _) ev_vals0
      intro x
      apply playAsk (ask_picks (calls (tilde_made.spec E ts x.a.1.sum fun τ => if τ ∈ ts then (p.image τ).getD 0 else 0))); intro z
      have e0 := picks_end z t.row p.A (Answer.get (.spend p.key p.A y) mu.a)
        fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (x.a.1.sum (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k
      apply playHave (got_picks z t.row p.A (Answer.get (.spend p.key p.A y) mu.a)
        fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (x.a.1.sum (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k)
      intro g
      generalize Answer.get (.offsets ..) z.a = pk at e0 g ⊢
      apply playOnce (calls (challenges_made.spec E pk e0)); intro _ g1
      clear g e0
      apply playHave (calls (live_made.spec E ts fun τ => (pk τ).map (·.c))); intro _
      apply playOn (weighing_made.spec G E β t i o n b p.maskedKey ts x.a.1.sum (fun τ => (pk τ).map (·.c)) (ts.filter fun τ => (pk τ).map (·.c) ≠ none) hn hb)
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code.Late
