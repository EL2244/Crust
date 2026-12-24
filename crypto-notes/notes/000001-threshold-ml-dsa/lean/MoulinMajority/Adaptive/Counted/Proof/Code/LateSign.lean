-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.LateSign`.
import MoulinMajority.Adaptive.Counted.Proof.Code.LateAsk
import MoulinMajority.Adaptive.Counted.Proof.Code.LateGate
open Common Cost Shared.Gauss Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Late
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
variable {o : OutputShares}

theorem step_w {A : Mat} {x : ℕ → Vec 6 Fq} [h : Want E v A matrix c m] [h' : Want E v x (fits (2 ^ 24) (table vecQ)) c' m'] :
    Ev E v (Step.w A x) step (.pair (.num 2) (.pair c c')) (m + m' + 5) :=
  (((h.out.two h'.out).tag 2 (by
    rintro _ ⟨_, _, rfl, g, g'⟩
    have := g.2; have := g'.2
    exact ⟨by simp only [Val.size, show Nat.size 2 = 2 by decide]; omega, rfl, g, g'.1⟩))).le (by rw [show Nat.size 2 = 2 by decide]; omega)
theorem step_gv {x : ℕ → Option Chal} [h : Want E v x (fits (2 ^ 24) (table (maybe chal))) c m] :
    Ev E v (Step.testValue x) step (.pair (.num 3) c) (m + 4) :=
  (h.out.tag 3 fun _ g => ⟨by have := g.2; simp only [Val.size, show Nat.size 3 = 2 by decide]; omega, rfl, g.1⟩).le
    (by rw [show Nat.size 3 = 2 by decide]; omega)
theorem step_acc {x : ℕ → Option Fp} [h : Want E v x (fits (2 ^ 24) (table (maybe fp))) c m] :
    Ev E v (Step.accept x) step (.pair (.num 4) c) (m + 5) :=
  (h.out.tag 4 fun _ g => ⟨by have := g.2; simp only [Val.size, show Nat.size 4 = 3 by decide]; omega, rfl, g.1⟩).le
    (by rw [show Nat.size 4 = 3 by decide]; omega)
theorem ask_spend {key : KeyInfo} {A : Mat} {y : Bytes} [h : Want E v key record c m] [h' : Want E v A matrix c' m'] [h'' : Want E v y (sized β) c'' m''] :
    Ev E v (Ask.spend key A y) (asked β o) (.pair (.num 2) (.pair c (.pair c' (.pair c'' (.num 0))))) (m + m' + m'' + 8) :=
  ((h.out.two (h'.out.two (h''.out.two evEnd))).tag 2 (by
    rintro _ ⟨_, _, rfl, g, _, _, rfl, g', _, _, rfl, g'', rfl⟩; exact ⟨_, _, _, rfl, g, g', g''⟩)).le (by rw [show Nat.size 2 = 2 by decide]; omega)
theorem ask_picks {r : Row} {A : Mat} {y : Bytes} {x : ℕ → Option Digits} [h : Want E v r row c m] [h' : Want E v A matrix c' m']
    [h'' : Want E v y (sized 520) c'' m''] (g : Ev E v x (table (maybe (table (sized 15)))) d j) :
    Ev E v (Ask.offsets r A y x) (asked β o) (.pair (.num 3) (.pair c (.pair c' (.pair c'' (.pair d (.num 0)))))) (m + m' + m'' + j + 9) :=
  ((h.out.two (h'.out.two (h''.out.two (g.two evEnd)))).tag 3 (by
    rintro _ ⟨_, _, rfl, g, _, _, rfl, g', _, _, rfl, g'', _, _, rfl, g''', rfl⟩; exact ⟨_, _, _, _, rfl, g, g', g'', g'''⟩)).le
    (by rw [show Nat.size 3 = 2 by decide]; omega)
theorem length_made : Made (2 ^ 8) fun c => ∀ E (l : List ℕ) w,
    _root_.Cost.both tried any (l, ()) w →
    Ev E w (0, 1536 * l.length) counts c (2 ^ 12) := by
  apply Exists.intro
  refine ⟨fun E l  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · have g : Ev E w (1536 * l.length) _ _ _ := Ev.wantCode
      have : l.length ≤ 32 := h.1.1
      exact ev_pair ((ev_num 0 1).upto (by decide)) (g.upto (by unfold most; omega))
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem some_made : Made (2 ^ 6) fun c => ∀ E (l : List ℕ) w,
    _root_.Cost.both tried any (l, ()) w →
    Ev E w (l ≠ []) (sized 2) c (2 ^ 6) := by
  apply Exists.intro
  refine ⟨fun E l  w h => ?_, ?_⟩
  · have h0 := var 0 h.1; dsimp only at h0
    apply Ev.le
    · exact Ev.want
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
def closing (t : Task G) (i : Party G) (c : ℕ → Option Chal) (live : List ℕ) (gv : ℕ → Option Fp) : PostCommit G Unit := do
  let acc ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ =>
    ∑ j ∈ range 120 with Admitted t.row ((gv τ).getD 0) j, (o (.noise τ) (1 + j)).1)) (.accept gv)
  let taken := live.filter fun τ => (acc (live.idxOf τ)).1 = 1
  require (taken ≠ [])
  let z (o : OutputShares) (τ : ℕ) : Vec 5 Fq := fun k => (o (.nonce τ) k).2 + scale ((c τ).getD 0) (fun k => (o .key k).2) k
  .send { body := fun o => { toCoordinator := ofQ (byAttempt taken 1280 fun τ => nth (z o τ)) } } fun _ _ => .fail
def gating (t : Task G) (i : Party G) (d : ℕ → Fp) (c : ℕ → Option Chal) (live : List ℕ) : PostCommit G Unit := do
  require (live ≠ [])
  let v ← openChecked t i (fun o => ofP (byAttempt live 1 fun τ _ => testShare t d ((c τ).getD 0) τ o)) (.testValue c)
  closing t i c live fun τ => (live.idxOf? τ).map fun n => (v n).1
theorem closing_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (ch : ℕ → Option Chal) (live : List ℕ) (gs : ℕ → Option Fp), t.Ok → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both chals (_root_.Cost.both tried (_root_.Cost.both (fits (2 ^ 24) (table (maybe fp))) any)))) (see t i, o, ch, live, gs, ()) w →
    PlaysLate β E t o w (closing t i ch live gs) any c (202 * 2 ^ 38 + 256 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o ch live gs ht w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Plays.le
    · apply playThen
      · apply playHave (calls (accs_made.spec E t.row gs o)); intro _
        apply playHave (calls (single_made.spec E live
          fun τ => ∑ j ∈ range 120 with Admitted t.row ((gs τ).getD 0) j, (o (.noise τ) (1 + j)).1)); intro _
        apply playHave (step_acc (x := gs)); intro _
        exact playOn ((opened_made k).spec E β π t i o _ _ ht)
      intro acc
      apply playHave (calls (kept_made.spec E live acc.a)); intro _
      apply playGuard (calls (some_made.spec E _)); intro _
      apply playHave (calls (answers_made.spec E ch o)); intro _
      apply playHave (calls (rows5_made.spec E (live.filter fun τ => (acc.a (live.idxOf τ)).1 = 1)
        fun τ => (fun k => (o (.nonce τ) k).2 + scale ((ch τ).getD 0) (fun k => (o .key k).2) k : Vec 5 Fq))); intro g5
      exact Plays.fly (ev_plain (ev_summed ev_vals0 g5)) fun _ => Plays.fail
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem gating_made (k : Kit G) : Made (2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (d : ℕ → Fp) (ch : ℕ → Option Chal) (live : List ℕ), t.Ok → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both cellsP (_root_.Cost.both (fits (2 ^ 24) (table (maybe chal))) (_root_.Cost.both tried any)))) (see t i, o, d, ch, live, ()) w →
    PlaysLate β E t o w (gating t i d ch live) any c (409 * 2 ^ 38 + 512 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o d ch live ht w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Plays.le
    · apply playGuard (calls (some_made.spec E live)); intro _
      apply playThen
      · apply playHave (calls (gvs_made.spec E G t d ch o)); intro _
        apply playHave (calls (single_made.spec E live fun τ => testShare t d ((ch τ).getD 0) τ o)); intro _
        apply playHave (step_gv (x := ch)); intro _
        exact playOn ((opened_made k).spec E β π t i o _ _ ht)
      intro gv
      apply playHave (calls (gated_made.spec E live gv.a)); intro _
      exact playOn ((closing_made k).spec E β π t i o _ _ _ ht)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem signing_eq (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : signing t i p ts m = (do
    let mu ← ask (.spend p.key p.A m)
    let _ ← exchange { echo := t.parties }
    let x ← openBatched t i (0, 1536 * ts.length) (fun o => ofQ (byAttempt ts 1536 fun τ => nth (imageOf p.A fun k => (o (.nonce τ) k).2))) 0
      (.w p.A fun τ => if τ ∈ ts then (p.image τ).getD 0 else 0)
    let pk ← ask (.offsets t.row p.A mu fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k =>
      (x.1 (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k)
    gating t i p.maskedKey (fun τ => (pk τ).map (·.c)) (ts.filter fun τ => (pk τ).map (·.c) ≠ none)) := by
  unfold signing gating closing
  dsimp only
theorem signing_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (p : ReadyBatch) (ts : List ℕ) (y : Bytes), t.Ok → ∀ w,
    _root_.Cost.both seen (_root_.Cost.both keep (_root_.Cost.both pool (_root_.Cost.both tried (_root_.Cost.both (sized β) any)))) (see t i, o, p, ts, y, ()) w →
    PlaysLate β E t o w (signing t i p ts y) any c (819 * 2 ^ 38 + 1280 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o p ts y ht w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    rw [signing_eq]
    apply Plays.le
    · apply playAsk ask_spend; intro mu
      apply playOnce (got_mu mu p.key p.A y); intro _ _
      apply playFlight (ev_sent ev_body0 Ev.want old_seats (ev_bool false) (ev_bool false) ev_other); intro _
      apply playOnce (calls (images_made.spec E ts p.image)); intro _ _
      apply playThen
      · apply playHave (calls (nonces_made.spec E p.A o)); intro _
        apply playHave (calls (rows6_made.spec E ts fun τ => imageOf p.A fun k => (o (.nonce τ) k).2)); intro g
        rw [← cut_rows] at g
        apply playHave (calls (length_made.spec E ts)); intro _
        apply playHave (step_w (A := p.A) (x := fun τ => if τ ∈ ts then (p.image τ).getD 0 else 0)); intro _
        exact playOn ((spread_made k).spec E β π t i o _ _ _ _ ht fun _ _ => rfl)
      intro x
      apply playAsk (ask_picks (calls (tilde_made.spec E ts x.a.1 fun τ => if τ ∈ ts then (p.image τ).getD 0 else 0))); intro z
      have e0 := picks_end z t.row p.A (Answer.get (.spend p.key p.A y) mu.a)
        fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (x.a.1 (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k
      apply playHave (got_picks z t.row p.A (Answer.get (.spend p.key p.A y) mu.a)
        fun τ => (ts.idxOf? τ).map fun n => enc' 14 fun k => (x.a.1 (1536 * n + k)).2 + (if τ ∈ ts then (p.image τ).getD 0 else 0) k)
      intro g
      generalize Answer.get (.offsets ..) z.a = pk at e0 g ⊢
      apply playOnce (calls (challenges_made.spec E pk e0)); intro _ g1
      clear g e0
      apply playHave (calls (live_made.spec E ts fun τ => (pk τ).map (·.c))); intro _
      apply playOn ((gating_made k).spec E β π t i o p.maskedKey (fun τ => (pk τ).map (·.c)) (ts.filter fun τ => (pk τ).map (·.c) ≠ none) ht)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Adaptive.Code.Late
