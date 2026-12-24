import Ogive.Proof.Three.HideCountSec
import Ogive.Proof.Three.TidyShapeStep
import Ogive.Proof.Three.MarksOnce
/-! # The calls of the box that cost, along a whole run -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Logic
variable {Γ : Setting} {α : Type} (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid d₁ : Hash)

theorem one : Weighs (f := .three) (Γ := Γ) (fun _ => true) 1 := weighs_one _
theorem off {p : Prop} [Decidable p] {x y : C Γ α} {m : ℕ} (n : ¬ p) (h : onC.U y m) : onC.U (if p then x else y) m := onIte (fun k => absurd k n) fun _ => h
theorem pays_H (x : Point .three Γ) : onC.U (run (H x)) 2 := pays_run (uses_H one x)
theorem pays_drawnOf (S : Seats Γ) (toss j g) : onC.U (drawnOf late A S pid toss j g) 8 := by
  unfold drawnOf
  exact onIte (fun k => absurd k.1 (by decide)) fun _ => pays_run (onRun (uses_drawn one _ _ _ _ _ _))
theorem pays_commit (a K) : onC.U (commit late A β e i P pid a K) 1546 := by
  unfold commit
  refine off (by decide) (next (a := 10) (b := 64 * (3 * 8)) (pays_sec _ le_rfl) fun _ => onElim ret fun _ _ => ?_)
  exact Logic.last (onEach fun _ => onEach fun _ => onIte (fun _ => pays_drawnOf _ _ _ _ _ _) fun _ => ret) fun _ => trivial
theorem pays_complete (a K cm sum) : onC.U (complete late A β P pid a K cm sum) 10 := off (by decide) (Logic.last (pays_sec _ le_rfl) fun _ => trivial)
theorem pays_open' (a K cm sum) : onC.U («open» late A β e i P pid a K cm sum) 25 :=
  onIte (fun _ => next (a := 3 * 1) (b := 22) (void (onEach fun _ => pays_sec _ le_rfl)) fun _ => next (a := 2) (b := 20) (pays_H _) fun _ =>
    onIte (fun _ => next (a := 10) (b := 10) (pays_sec _ le_rfl) fun _ => onIte (fun _ => umap (pays_complete _ _ _ _ _ _ _ _)) fun _ => ret)
      fun _ => ret) fun _ => ret
theorem pays_take (a K o sd) : onC.U (take β e i P pid a K o sd) 3 :=
  next (a := 3 * 1) (b := 0) (onEach fun _ => pays_open (uses_H one _)) fun _ => onElim ret fun _ _ => onIte (fun _ => ret) fun _ => ret
theorem all_naming (pk r places) : allCalls.U (naming (Γ := Γ) pk r places) 3 :=
  next (a := 2) (b := 1) (uses_digest _ _) fun _ => Logic.last (uses_H one _) fun _ => trivial
theorem pays_list (s t pk r) {places : List Attempt} (h : places.length ≤ 64) : onC.U (list late A β e i P s t pk r places) 88 := by
  refine next (a := 3) (b := 85) (pays_open (all_naming _ _ _)) ?_
  rintro ⟨mu, d⟩
  have k (β' : Books Γ) (e' : Extra Γ) : onC.U ((·, β', e') <$> run (own P.p fun g => halfOf r.pid P.S d g P.p)) 12 :=
    umap (pays_run (uses_own fun _ => uses_halfOf one _ _ _ _ _))
  refine onIte (fun _ => onIte (fun _ => next (a := 73) (b := 12) (pays_sec _ (by show 9 + _ ≤ 73; omega)) fun _ => off (by decide) ?_) fun _ => ?_) fun _ => ret
  · exact k _ _
  · exact (k _ _).le (by omega)
theorem pays_coin (c) : onC.U (coin β e i P pid d₁ c) 48 :=
  onIte (fun _ => umap (pays_run (uses_own fun _ => uses_halves one _ _ _ _))) fun _ =>
    next (a := 48) (b := 0) (pays_sec _ (by show 10 ≤ 48; omega)) fun _ => onIte (fun _ => ret) fun _ => ret
theorem pays_shows (l value) : onC.U (shows β e i P d₁ l value) 10 :=
  onIte (fun _ => ret) fun _ => next (a := 10) (b := 0) (pays_sec _ le_rfl) fun _ => onIte (fun _ => ret) fun _ => ret
variable (r : Γ.Party → Pair) (x₀ : Option Pair)
theorem all_toldOf (st told claimed n) : allCalls.U (toldOf P pid st told claimed n) 1152 := Logic.last (uses_pieces one _ _ _) fun _ => trivial
theorem all_realO (kit places g) : allCalls.U (realO A P pid r x₀ kit places g) 320 :=
  uses_staged (a := 1 + 4 * 1) fun _ _ => next (uses_mask one _ _ _ _ _) fun _ => Logic.last (uses_count one _ _ _ _ _ _) fun _ => trivial
theorem pays_byDigest (rq coin d₂ places noted) : onC.U (scoreByDigest late A β e i P pid r x₀ d₁ rq coin d₂ places noted) 6544 := by
  unfold scoreByDigest
  generalize rq.sizes = y
  obtain ⟨n, kit⟩ := y
  refine next (a := 2 * (1152 + 1)) (b := 4238) ?_ ?_
  · split
    · exact pays_run (next (all_toldOf _ _ _ _ _ _) fun _ => Logic.last (uses_H one _) fun _ => trivial)
    · exact ret
  rintro ⟨told, d₀⟩
  refine next (a := 2) (b := 4236) (pays_H _) fun _ => onIte (fun _ => ?_) fun _ => ret
  refine next (a := 2 * (3 * 320)) (b := 2 * (1152 * 1 + 3 * (2 * 1))) (pays_run (uses_own fun _ => all_realO _ _ _ _ _ _ _ _)) fun _ => off (by decide) ?_
  refine Logic.last (pays_run (next (uses_pieces one _ _ _) fun _ => ?_)) fun _ => trivial
  exact Logic.last (uses_own fun _ => uses_stream one _ _ _ _) fun _ => trivial
theorem pays_score (t l) (rq : Request Γ) (h : rq.sizes.1 ≤ 64) : onC.U (score late A β e i P r x₀ t d₁ l rq) 8148 := by
  unfold score
  generalize rq.sizes = y at h
  obtain ⟨n, kit⟩ := y
  refine next (a := 2 * 1) (b := 8146) (pays_run (by cases rq; exacts [umap (uses_H one _), ret, ret])) ?_
  rintro ⟨coin, d₂, done, pb⟩
  refine next (a := 2) (b := 8144) (pays_H _) fun _ => next (a := 64 * 1 + 1024) (b := 7056) (pays_open (uses_picks one _ _ _ _ _ _ h).any) fun _ =>
    off (by decide) (next (a := 6544) (b := 512) (pays_byDigest _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ => onElim ret ?_)
  rintro ⟨o, T, β', e'⟩ -
  exact next (a := 2 * (128 * 1)) (b := 2 * (128 * 1)) (pays_run (uses_veils one _ _ _ _ _ _)) fun _ =>
    Logic.last (pays_run (uses_veils one _ _ _ _ _ _)) fun _ => trivial
theorem pays_realHalves (x c lb) : onC.U (realHalves A P pid r x₀ x c lb) 22 :=
  next (a := 2 * (3 * (2 * 1))) (b := 10) (pays_run (onEach fun _ => umap (uses_nonce one _ _ _ _ _ _))) fun _ =>
    onIte (fun _ => Logic.last (T.le (pays_run (next (uses_F one _) fun _ => uses_H one _)) (by omega)) fun _ => trivial)
      fun _ => Logic.last (pays_sec _ le_rfl) fun _ => trivial
theorem pays_onLabel (x c pb lb noted last) : onC.U (onLabel late A β i P pid r x₀ d₁ x c pb lb noted last) 50 := by
  have k : (((honest P.S).filter (· ≠ P.p)).filterMap fun q => (β.gave (P.S q, d₁)).map (·.pb, q)).length ≤ 3 :=
    (List.length_filterMap_le _ _).trans ((List.length_filter_le _ _).trans (length_honest _))
  refine off (by decide) (next (a := 2 * (9 * 1)) (b := 32) (pays_run (uses_covered one _ _ _ _)) fun _ => onIte (fun _ => ?_) fun _ => off (by decide) ?_)
  · refine next (a := 22) (b := 10) (pays_realHalves _ _ _ _ _ _ _ _) fun _ => off (by decide) ?_
    exact next (a := 9) (b := 1) (pays_sec _ (by show 6 + _ ≤ 9; omega)) fun _ => Logic.last (pays_open (uses_H one _)) fun _ => trivial
  · exact next (a := 22) (b := 10) (pays_realHalves _ _ _ _ _ _ _ _) fun _ => next (a := 10) (b := 0) (pays_sec _ le_rfl) fun _ => ret
theorem pays_release (l n told) : onC.U (release late A β e i P r x₀ d₁ l n told) 2360 := by
  refine next (a := 2) (b := 2358) (pays_H _) fun _ => off (by decide) (onElim ret ?_)
  rintro ⟨y, z, x, pk⟩ -
  exact next (a := 2 * 1152) (b := 54) (pays_run (all_toldOf _ _ _ _ _ _)) fun _ =>
    next (a := 2 * (1 + 1)) (b := 50) (pays_run (next (uses_H one _) fun _ => uses_H one _)) fun _ =>
    onIte (fun _ => umap (pays_onLabel _ _ _ _ _ _ _ _ _ _ _ _ _ _)) fun _ => ret

/-! ## Calls of the vault -/
/-- What a call of the vault costs. -/
def toll (x : Op Γ) : ℕ := if isOra x then 1 else if isLight x then 48 else 24580
/-- All lists have at most 64 places. -/
def Brief (β : Books Γ) : Prop := ∀ y l, β.lists y = some l → l.places.length ≤ 64
variable {β e}
theorem pays_step (a) (x : Op Γ) (b : Brief β) (p : Pre β e x) : onC.U (step late a x₀ x β e) (toll x) := by
  cases x with
  | ora z => exact umap (pays_open (uses_answer one z))
  | deal rest => exact ret
  | toss pid S J named => exact umap (pays_sec _ (by have := p.2.2.2.1; show 4 + J * 6 ≤ 24580; omega))
  | commit i pid b K => exact onElim ret fun _ _ => (pays_commit _ _ _ _ _ _ _ _).le (by show _ ≤ 24580; omega)
  | «open» i pid b K cm sum => exact onElim ret fun _ _ => (pays_open' _ _ _ _ _ _ _ _ _ _).le (by show _ ≤ 24580; omega)
  | take i pid b K sd => simp only [step]; split; exacts [(pays_take _ _ _ _ _ _ _ _ _).le (by show _ ≤ 24580; omega), ret]
  | name r places => exact umap (onElim ret fun _ _ => (pays_open (all_naming _ _ _)).le (by show _ ≤ 48; omega))
  | list i r places =>
    obtain ⟨-, -, -, -, -, h, -⟩ := p
    simp only [step]; split; exacts [(pays_list _ _ _ _ _ _ _ _ _ h).le (by show _ ≤ 24580; omega), ret]
  | coin i d₁ c => exact onElim ret fun ⟨_, _⟩ _ => pays_coin _ _ _ _ _ _ _
  | score i d₁ rq =>
    obtain ⟨l, hl, -, -, h, -⟩ := p
    have := b _ _ hl
    simp only [step]; split; exacts [(pays_score _ _ _ _ _ _ _ _ _ _ _ (by omega)).le (by show _ ≤ 24580; omega), ret]
  | release i d₁ n told => simp only [step]; split; exacts [(pays_release _ _ _ _ _ _ _ _ _ _ _).le (by show _ ≤ 24580; omega), ret]
  | shows i d₁ value => exact onElim ret fun ⟨_, _⟩ _ => (pays_shows _ _ _ _ _ _ _).le (by show _ ≤ 24580; omega)
theorem Brief.next {v a x₀} {x : Op Γ} {y β' e'} (b : Brief β) (p : Pre β e x) (n : Next v a x₀ β e x y β' e') (fine : e'.Fine) : Brief β' := by
  have new {i r places d mu} (p : Pre β e (.list i r places)) (y l) (h : update β.lists (i, d) (some ⟨r.pid, mu, places, r⟩) y = some l) : l.places.length ≤ 64 := by
    obtain ⟨-, -, -, -, -, k, -⟩ := p
    by_cases c : y = (i, d)
    · rw [c, update_self] at h; cases h; exact k
    · rw [update_of_ne c] at h; exact b y l h
  cases n with
  | dead d => exact absurd fine d
  | list => exact fun y l h => new p y l (by simpa only [noteList] using h)
  | opening => exact fun y l h => new p y l (by simpa only [noteList] using h)
  | idle => exact b
  | _ => exact fun y l h => b y l (by simpa only [noteOpen, noteStage, noteGave, unsealed] using h)
theorem pays_serve (x : Op Γ) (s : Mine Γ) (h : s.2.2.2.Fine → Brief s.2.2.1) : onX.T (serve x s) (toll x) fun r => r.2.2.2.2.Fine → Brief r.2.2.2.1 := by
  refine onMap ⟨?_, lv_via (lv_mono (lv_answer late s.1 s.2.1 x s.2.2.1 s.2.2.2) fun y hy f =>
    (h (hy f).1).next ((hy f).2.1.1 (by decide)) (hy f).2.2 f) _⟩
  exact (onIte (L := onC) (fun _ => ret) fun k => onIte (fun al => pays_step _ _ x (h (not_or.1 k)) (al.1 (by decide))) fun _ => ret).1
theorem pays_last (o : Forgery) (s : Mine Γ) : (last o s).Calls isPaid 6 :=
  (onIte (L := onC) (fun _ => ret) fun _ => onIte (fun _ => ret) fun _ => onElim ret fun _ _ => pays_open
    (next (a := 4 * 1) (b := 2) (of_calls (Prog.Calls.accepts (k := 1) (fun y => (uses_fips y).1) _ _ _ _)) fun _ => Logic.last (uses_digest _ _) fun _ => trivial)).1
/-- Three kinds of calls, each with its toll. -/
theorem spends_tolls {p : Prog (Op Γ) Op.Reply α} {q n m N : ℕ} (hq : Law.Calls isOra p q) (hn : Law.Calls isLight p n)
    (hm : Law.Calls (fun x => !isOra x && !isLight x) p m) {s : Mine Γ} (hs : s.2.2.2.Fine → Brief s.2.2.1) (l : q + 48 * n + 24580 * m + 6 ≤ N) :
    Law.Spends isPaid (p.serve serve s) N fun _ k => 6 ≤ k := by
  induction p generalizing q n m s N with
  | ret a => show 6 ≤ N; omega
  | draw d k ih => exact fun b hb => ih b (hq b hb) (hn b hb) (hm b hb) hs l
  | ask x k ih =>
    have c : toll x + ((q - (isOra x).toNat) + 48 * (n - (isLight x).toNat) + 24580 * (m - (!isOra x && !isLight x).toNat) + 6) ≤ N := by
      have := hq.1; have := hn.1; have := hm.1
      unfold toll
      cases c : isOra x <;> cases c' : isLight x <;> simp_all <;> omega
    exact Law.spends_bind.2 (((pays_serve x s hs).spends (by omega)).imp fun r j y =>
      ih r.1 (hq.2 _) (hn.2 _) (hm.2 _) y.1 (by have := y.2; beta_reduce; omega))
theorem counts : Counts := fun Γ B q n c => by
  refine Law.calls_bind.2 ?_
  intro a _ x _
  refine Law.calls_bind.2 ((spends_tolls (c a).1 (c a).2.1 (c a).2.2 (fun _ _ _ h => by simp [Books.start] at h) (by unfold hashes; omega)).imp fun r k h => ?_)
  exact Law.calls_mono (pays_last _ _).law h
end Ogive.Three.Proof.Hide
