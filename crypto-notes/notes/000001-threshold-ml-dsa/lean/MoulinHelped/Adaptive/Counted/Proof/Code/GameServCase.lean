-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameServCase`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameLists
import MoulinHelped.Adaptive.Counted.Proof.Code.GameServBase
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β π f : ℕ} {E : Library} {δ : ℝ≥0∞} {v w : Val} {c c' c'' : Code} {a b m m' m'' n : ℕ}

def answered (x : Ask) : _root_.Cost.Rep x.Ans := fun y w => ∃ z : Answer, Answer.get x z = y ∧ answer z w
abbrev served [Bad] (β n : ℕ) (s : State G) (x : Ask) : _root_.Cost.Rep (x.Ans × State G) :=
  fun y w => answered x y.1 w.fst ∧ state β (n + 1) y.2 w.snd ∧ y.2.runs = s.runs ∧ y.2.fast = s.fast
def Serves (G : Setup) (P : Ask → Prop) (a b k : ℕ) (c : Code) : Prop := ∀ E β δ f n [Bad] (s : State G) (r : OnlineRun G) x ws wa wx, 2 ^ 20 ≤ β →
  n < 2 ^ 299 → state β n s ws → lateRun β r wa → asked β r.own.2 x wx → (lateKind β G).ok x → P x →
  _root_.Cost.Ex E δ (oraPort β f) (tuple [ws, wa, wx]) (s.serve r x) (served β n s x) c (a + b * β + k * f)
theorem ev_served [Bad] {s s' : State G} {x : Ask} {y : x.Ans} {γ : Type} {z : γ} {r : _root_.Cost.Rep γ} (t : ℕ) (ht : t < 8) (h : Ev E v z r c m)
    (h' : Ev E v s' (state β (n + 1)) c' m') (e : s'.runs = s.runs ∧ s'.fast = s.fast) (g : ∀ u, r z u → answered x y (pair (num t) u)) :
    Ev E v (y, s') (served β n s x) (.pair (.pair (.num t) c) c') (m + m' + 6) :=
  (((h.tag t g).two h').as fun _ ⟨_, _, e', p, p'⟩ => e' ▸ ⟨p, p', e⟩).le (by have := Nat.size_le.2 (show t < 2 ^ 3 from ht); omega)
section
variable {ws wa wx : Val} {γ : Type} {x : γ} {r : _root_.Cost.Rep γ}
theorem at0 (h : r x ws) : Ev E (tuple [ws, wa, wx]) x r .fst 1 := ⟨_, _, rfl, h, le_rfl⟩
theorem at1 (h : r x wa) : Ev E (tuple [ws, wa, wx]) x r (placeCode 1) 3 := ⟨_, _, run_place 1 _, h, le_rfl⟩
theorem at2 (h : r x wx) : Ev E (tuple [ws, wa, wx]) x r (placeCode 2) 5 := ⟨_, _, run_place 2 _, h, le_rfl⟩
theorem arg (i : ℕ) (h : r x (place i wx)) : Ev E (tuple [ws, wa, wx]) x r (.comp (placeCode i) (placeCode 2)) (5 + (2 * i + 1) + 1) :=
  part i h (at2 rfl)
end
theorem exMap' {Q α γ : Type} {R : Q → Type} {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep γ} {p : Prog Q R α} {g : α → γ} (h : _root_.Cost.Ex E δ J v p r c n)
    (h' : ∀ z : Held r, Ev E (pair v z.w) (g z.a) r' c' m) : _root_.Cost.Ex E δ J v (g <$> p) r' (.comp c' (.pair .id c)) (n + m + 3) :=
  Ex.map (s := fun _ => r')
theorem serve_matrix (G : Setup) : Made (2 ^ 12) (Serves G (· matches .matrix _) (2 ^ 26) 0 1) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨rho, rfl⟩ : ∃ y, x = .matrix y := by cases x <;> simp at e ⊢
    have f₁ : Ev E (tuple [ws, wa, wx]) rho bytes32 (.comp .snd (placeCode 2)) (5 + 1 + 1) :=
      (at2 (x := ()) (r := same wx) rfl).comp fun _ p => ⟨_, _, rfl, by rw [show _ = wx from p, show wx = _ from hx]; exact ⟨rfl, Small.out rho⟩, le_rfl⟩
    have f₂ := exMap' (g := (·, s)) (ex_matrix' (δ := δ) (β := β) (f := f) f₁) fun z => ev_served (x := .matrix rho) (n := n) 0 (by omega) (ev_snd z.ok) (at0 (hs.mono n.le_succ)).inRound ⟨rfl, rfl⟩
      fun _ p => ⟨.mat z.a, rfl, rfl, p⟩
    exact f₂.mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem serve_weights (G : Setup) : Made (2 ^ 12) (Serves G (· matches .weights ..) (2 ^ 33) 0 1) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨y, ω, rfl⟩ : ∃ y ω, x = .weights y ω := by cases x <;> simp at e ⊢
    have f₁ : Ev E (tuple [ws, wa, wx]) (y, ω) (sized 2000) (.comp .snd (placeCode 2)) (5 + 1 + 1) :=
      (at2 (x := ()) (r := same wx) rfl).comp fun _ p => ⟨_, _, rfl, by
        rw [show _ = wx from p, show wx = _ from hx]; exact ⟨rfl, (Small.out (y, ω)).trans (by decide +kernel)⟩, le_rfl⟩
    have f₂ : Ev E (tuple [ws, wa, wx]) (Ora.tie y ω) (sized 2004) _ _ := f₁.tag 2 fun u p =>
      ⟨by rw [p.1]; rfl, by have := p.2; change Nat.size 2 + 1 + u.size + 1 ≤ _; rw [show Nat.size 2 = 2 from rfl]; omega⟩
    have f₃ := exMap' (g := (·, s)) ((ex_ora (δ := δ) (β := β) (f := f) f₂ (by unfold big; omega)).recode fun z => loadWeights_made.spec E z.a z.w z.ok) fun z =>
      ev_served (x := .weights y ω) (n := n) 1 (by omega) (ev_snd z.ok) (at0 (hs.mono n.le_succ)).inRound ⟨rfl, rfl⟩
      fun _ p => ⟨.wts z.a, rfl, rfl, p⟩
    exact f₃.mono (fun _ _ => id) (by rw [show Nat.size 2 = 2 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
theorem serve_spend (G : Setup) : Made (2 ^ 15) (Serves G (· matches .spend ..) (2 ^ 31) (2 ^ 7) 2) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨key, A, y, rfl⟩ : ∃ key A y, x = .spend key A y := by cases x <;> simp at e ⊢
    obtain ⟨a, b, d, rfl, h₁, h₂, h₃⟩ := hx
    have f₄ := ex_digest (δ := δ) (f := f) (use2 (E := E) (v := tuple [ws, wa, tuple [num 2, a, b, d]]) (arg 1 h₁)
      (arg 2 (r := mat) (matrix_mat h₂)) (pk_made.spec E key A)) (arg 3 h₃)
    have f₅ (z : Held (sized 514 : _root_.Cost.Rep Bytes)) : Ev E (pair (tuple [ws, wa, tuple [num 2, a, b, d]]) z.w)
        (z.a, { s with sessions := (key.keyNo, r.transcript, y, z.a) :: s.sessions }) (served β n s (.spend key A y)) _ _ :=
      have f₀ : Ev E (pair (tuple [ws, wa, tuple [num 2, a, b, d]]) z.w) s (state β n) _ _ := (at0 hs).inRound
      have f₁ : Ev E (pair (tuple [ws, wa, tuple [num 2, a, b, d]]) z.w) r (lateRun β) _ _ := (at1 hr).inRound
      have f₂ := ev_snd (E := E) (v := tuple [ws, wa, tuple [num 2, a, b, d]]) (sized_le (b := 520) (by omega) z.ok)
      have f₃ := ev_pair (ev_recOf (arg 1 h₁).inRound) (ev_pair (ev r.transcript) (ev_pair (arg 3 h₃).inRound f₂))
      ev_served (x := .spend key A y) 2 (by omega) f₂ (ev_state (s := { s with sessions := (key.keyNo, r.transcript, y, z.a) :: s.sessions })
        (hs.1.1.trans (by omega)) (hs.1.2.trans (by omega)) (ev s.runs) (ev s.tags) (ev s.stored) (ev s.reports) (b := n + 1)
        ((f₃.two (ev s.sessions)).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ many.cons (r := spent β) p p') (state_flags f₀) (ev s.fast)) ⟨rfl, rfl⟩
        fun _ p => ⟨.mu z.a, rfl, rfl, p⟩
    have f₆ := exMap' (g := fun mu => (mu, { s with sessions := (key.keyNo, r.transcript, y, mu) :: s.sessions })) f₄ f₅
    exact f₆.mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem serve_store (G : Setup) : Made (2 ^ 10) (Serves G (· matches .store ..) (2 ^ 19) 0 0) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨key, y, rfl⟩ : ∃ key y, x = .store key y := by cases x <;> simp at e ⊢
    obtain ⟨a, b, rfl, h₁, h₂⟩ := hx
    have f₀ : Ev E (tuple [ws, wa, tuple [num 4, a, b]]) s (state β n) _ _ := at0 hs
    have f₁ : Ev E (tuple [ws, wa, tuple [num 4, a, b]]) r (lateRun β) _ _ := at1 hr
    have := hs.1.2
    exact (Ex.pure (h := ev_served (x := .store key y) (y := ()) 4 (by omega) evEnd
      (ev_state (s := { s with stored := (r.party, key, y r.own.2) :: s.stored }) (hs.1.1.trans (by omega)) (by simp only [List.length_cons]; omega)
        (ev s.runs) (ev s.tags) (use2 (ev s.stored) (ev_pair (ev r.party) (ev_pair (arg 1 h₁) (arg 2 h₂))) fun _ _ p p' =>
          (recPush_made G).spec E _ _ _ _ p p' (by omega)) (ev s.reports) (ev s.sessions) (state_flags f₀) (ev s.fast)) ⟨rfl, rfl⟩
      fun _ _ => ⟨.none, rfl, rfl⟩)).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem serve_report (G : Setup) : Made (2 ^ 10) (Serves G (· matches .report _) (2 ^ 10) 0 0) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨key, rfl⟩ : ∃ key, x = .report key := by cases x <;> simp at e ⊢
    obtain ⟨a, rfl, h₁⟩ := hx
    have f₀ : Ev E (tuple [ws, wa, tuple [num 5, a]]) s (state β n) _ _ := at0 hs
    have f₁ : Ev E (tuple [ws, wa, tuple [num 5, a]]) r (lateRun β) _ _ := at1 hr
    exact (Ex.pure (h := ev_served (x := .report key) (y := ()) 4 (by omega) evEnd
      (ev_state (s := { s with reports := (r.party, key) :: s.reports }) (hs.1.1.trans (by omega)) (hs.1.2.trans (by omega))
        (ev s.runs) (ev s.tags) (ev s.stored) (a := n + 1) (((ev_pair (ev r.party) (arg 1 h₁)).two (ev s.reports)).as
          fun _ ⟨_, _, e, p, p'⟩ => e ▸ many.cons (r := reported) ⟨p, ok⟩ p') (ev s.sessions) (state_flags f₀) (ev s.fast)) ⟨rfl, rfl⟩
      fun _ _ => ⟨.none, rfl, rfl⟩)).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem steerAt_made : Made (2 ^ 18) fun g => ∀ E β δ f (x : Row × Mat × Bytes) (wt : ℕ → Option Digits) (τ : Fin 32) u w, 2 ^ 20 ≤ β →
    _root_.Cost.both row (_root_.Cost.both mat (sized 520)) x u.fst → table (maybe (table (sized 15))) wt u.snd → sized 7 τ w →
    _root_.Cost.Ex E δ (oraPort β f) (pair u w) ((wt τ).elim (pure none) (pickOffset x.1 hash x.2.1 x.2.2)) (maybe pick) g (2 ^ 42 + 2 ^ 20 + 32 * f) :=
  ⟨_, fun E β δ f x wt τ u w hβ hx hw hτ => by
    have f₁ : Ev E (pair u w) wt _ (.comp .snd .fst) 3 := ⟨_, _, rfl, hw, le_rfl⟩
    have H (z : Held (table (sized 15) : _root_.Cost.Rep Digits)) : _root_.Cost.Ex E δ (oraPort β f) (pair (pair u w) z.w)
        (pickOffset x.1 hash x.2.1 x.2.2 z.a) (maybe pick) _ _ :=
      have f₂ : Ev E (pair (pair u w) z.w) x _ (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, hx, le_rfl⟩
      have f₃ : Ev E (pair (pair u w) z.w) x.2 _ _ _ := inferInstance
      Box.exSteer (H := via_ora (2 ^ 14) (by unfold big; omega)) (l := ⟨le_rfl⟩) (s := ⟨fun _ _ => id⟩)
        (h := ev_pair (ev x.1) (ev_pair (ev x.2.1) (ev_pair (ev x.2.2) ((ev_snd z.ok).as (r' := pad 14) fun _ p i =>
          sized_le (by rw [wd_eq]; decide) (p i)))))
    exact (Ex.caseOption (fun o : Option Digits => o.elim (pure none) (pickOffset x.1 hash x.2.1 x.2.2))
      (table.get f₁ (x := τ.val) (ev_snd hτ)) (Ex.pure (h := evNone)) H).mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem serve_picks (G : Setup) : Made (2 ^ 19) (Serves G (· matches .offsets ..) (2 ^ 47 + 2 ^ 30) 0 (2 ^ 10)) :=
  ⟨_, fun E β δ f n _ s r x ws wa wx hβ hn hs hr hx ok e => by
    obtain ⟨ρ, A, y, wt, rfl⟩ : ∃ ρ A y wt, x = .offsets ρ A y wt := by cases x <;> simp at e ⊢
    obtain ⟨a, b, d, g, rfl, h₁, h₂, h₃, h₄⟩ := hx
    have f₁ := ev_pair (E := E) (v := tuple [ws, wa, tuple [num 3, a, b, d, g]])
      (ev_pair (arg 1 h₁) (ev_pair (arg 2 (r := mat) (matrix_mat h₂)) (arg 3 h₃))) (arg 4 h₄)
    have f₂ := Ex.from (δ := δ) (J := oraPort β f) f₁ fun u p => Ex.each (f := fun τ : Fin 32 => (wt τ).elim (pure none) (pickOffset ρ hash A y))
      (s := fun _ => maybe pick) (N := 32) (hk := ⟨evFixedUpto⟩) (h := fun i =>
      steerAt_made.spec E β δ f (ρ, A, y) wt i.a u i.w hβ p.1 p.2 (sized_le (by rw [wd_eq]; decide) i.ok))
    have f₃ := exMap' (g := fun v => (fun τ => if h : τ < 32 then v ⟨τ, h⟩ else none, s)) f₂ fun z => ev_served (x := .offsets ρ A y wt) (n := n) 3 (by omega) (z := fun τ : ℕ => if h : τ < 32 then z.a ⟨τ, h⟩ else none)
      (ev_table (n := 32) (N := 32) (d := .num 32) (j := 7) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩ (fun i e =>
        (table.get (x := (⟨i.a, e⟩ : Fin 32)) (b := 7) (ev_snd z.ok).inRound
          (ev_snd ⟨i.ok.1, i.ok.1 ▸ size_le_of_lt (d := 6) (by omega)⟩)).as fun _ p => by rw [dif_pos e]; exact p)
        fun i e => by rw [dif_neg (not_lt.2 e)]; rfl)
      (at0 (hs.mono n.le_succ)).inRound ⟨rfl, rfl⟩ fun _ p => ⟨.picks _, rfl, rfl, p, fun τ e => dif_neg (not_lt.2 e)⟩
    exact f₃.mono
      (fun _ _ => id) (by simp only [wd_eq, show Nat.size 32 = 6 from rfl]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
