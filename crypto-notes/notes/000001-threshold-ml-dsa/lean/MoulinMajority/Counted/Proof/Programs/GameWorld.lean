import MoulinMajority.Counted.Proof.Programs.GameOwn
import MoulinMajority.Counted.Proof.Programs.GameWPass
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Game MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
variable {G : Setup} {β : ℕ} {E : Library} {v : Val} {c₀ c₁ c₂ c₃ : Code} {m₀ m₁ m₂ m₃ n : ℕ} {ideal : Bool}

theorem Numbered.again {l : List (PrepRun G)} {c : ℕ} {a a' : PrepRun G} (h : Numbered ideal (l.set c a)) (e : a'.party = a.party)
    (e' : a'.transcript.past.getLast? = a.transcript.past.getLast?) : Numbered ideal (l.set c a') := fun i j b g => by
  by_cases u : c = j
  · subst u
    obtain ⟨hc, rfl⟩ : c < l.length ∧ a' = b := by simpa [List.getElem?_set] using g
    rw [e, e']; exact h i c a (by simp [hc])
  · exact h i j b (by rwa [List.getElem?_set_ne u] at g ⊢)
theorem Numbered.same {l : List (PrepRun G)} {c : ℕ} {a : PrepRun G} (h : Numbered ideal l) (e : l[c]? = some a) : Numbered ideal (l.set c a) := by
  obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 e; rwa [List.set_getElem_self]
theorem ev_placed {z : World G} {c : ℕ} {a : PrepRun G} {t : List (Tag G)} (h₀ : Ev E v z (world β ideal n) c₀ m₀) (h₁ : Ev E v c cnt c₁ m₁)
    (h₂ : Ev E v a (earlyRun β) c₂ m₂) (h₃ : Ev E v t tagged c₃ m₃) (e : ∃ a₀ ∈ z.runs[c]?, a.party = a₀.party ∧ a.transcript.task = a₀.transcript.task)
    (e' : Numbered ideal (z.runs.set c a)) : Ev E v ({ z with runs := z.runs.set c a, tags := t } : World G) (world β ideal n)
      (five (.comp (earlySet_made G).code (three (.comp (placeCode 0) c₀) c₁ c₂)) c₃ (.comp (placeCode 2) c₀) (.comp (placeCode 3) c₀) (.num 0))
      (3 * m₀ + m₁ + m₂ + m₃ + 2 ^ 13) :=
  (ev_world (z := { z with runs := z.runs.set c a, tags := t }) e' (by simpa using h₀.fact fun _ u => u.1.2.1) (h₀.fact fun _ u => u.1.2.2)
    (use3 (ev z.runs) h₁ h₂ fun _ _ _ p p' p'' => (earlySet_made G).spec E β _ c a _ _ _ p p' p'' e) h₃ (ev z.tables) (ev z.committed)).le
    (by omega)
section
variable {α γ Q : Type} {R : Q → Type} {δ : ℝ≥0∞} {J : Port Q R} {x : α} {r' : Cost.Rep γ} {p : Prog Q R γ}
theorem exCases {w : Val} {t o} {s : Cost.Rep α} (y : PreCommit G α) (h : front (A := Empty) β t o never never s (y, []) w)
    (h₀ : ∀ b, y = .done b → Cost.Ex E δ J (pair v w) p r' c₀ n) (h₁ : y = .fail → Cost.Ex E δ J (pair v w) p r' c₁ n)
    (h₂ : ∀ m j, y = .send m j → Cost.Ex E δ J (pair v w) p r' c₂ n) :
    Cost.Ex E δ J (pair v w) p r' (Cost.pick (.comp (.comp .fst .fst) .snd) [c₀, c₁, c₂] 0) (n + 64) := by
  cases y with
  | done b => exact exLe (Ex.pick (k := 0) (m := 5) (by rw [← h.2.1]; rfl) rfl (h₀ b rfl)) (by simp only [sizes]; omega)
  | fail => exact exLe (Ex.pick (k := 1) (m := 5) (by rw [← show w.fst.fst = num 1 from h.2]; rfl) rfl (h₁ rfl)) (by simp only [sizes]; omega)
  | send m j => exact exLe (Ex.pick (k := 2) (m := 5) (by rw [← h.2.1]; rfl) rfl (h₂ m j rfl)) (by simp only [sizes]; omega)
  | ask x => exact x.elim
end
variable (k : Kit G)

def doneFee {γ : Type} (n : ℕ) : PreCommit G γ → ℕ | .done _ => n | _ => 0
theorem onwards_made (H W B F : Code) : Made (2 ^ 28 + 3 * H.size + W.size + 3 * B.size + F.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ i n (z : World G) s (c : ℕ) (a : PrepRun G) p wz ws wc wa wp, i < 2 ^ 299 → n + 4 < 2 ^ 299 →
    world β ideal i z wz → state β n s ws → cnt c wc → earlyRun β a wa → going β (earlyKind G) a.transcript a.party 3 p wp →
    (∃ a₀ ∈ z.runs[c]?, a.party = a₀.party ∧ a.transcript.task = a₀.transcript.task) → Numbered ideal (z.runs.set c a) →
    Cost.Ex E δ J (pair u (pair (pair wz ws) (tuple [wc, wa, wp]))) ((z.settle (mode η first) c a p).run s)
           (Cost.both (Cost.both said (world β ideal (i + 1))) (state β (n + 4))) g
           (earlySteps + earlyBoxes * π + 169 * 2 ^ 38 + 700 * π + doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) p) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk i n z s c a p wz ws wc wa wp hi hn h₀ h₁ h₂ h₃ h₄ e₀ e₁ => by
    rw [tuple3]
    have : Has _ a wa := ⟨h₃⟩
    obtain ⟨_, l, _, _, rfl, q₀, q₁, -⟩ := id h₄
    refine' exLe (exKeep (use2 (fetch h₀) (fetch h₃) ((own_made k).spec E β π ideal i z a)) fun wo ho => exKeep (x := (p, []))
      (use2 (ev_three (ev a.transcript.task) (ev a.party) (fetch ho)) ((part_of wp).comp (c' := .snd) (r' := same wp.snd) (e' := ())
        fun _ e => ⟨_, 1, rfl, by rw [e]; rfl, le_rfl⟩) ?ga) fun wf hf => ?gb) ?gc
    case ga =>
      rintro _ _ ⟨_, _, _, rfl, p₀, ⟨rfl, -⟩, p₂⟩ rfl
      exact q₁ ▸ ((early_made k).spec E β π _ a.party _ _ _ p₀ h₃.1.1 p₂).out l _ q₀
    case gb =>
      have g : ∀ w, Ev E (pair w wf) () (same wf.fst.snd) (.comp (.comp .snd .fst) .snd) 5 := fun _ => ⟨_, _, rfl, rfl, le_rfl⟩
      refine' exCases (n := 168 * 2 ^ 38 + 2 ^ 37 + 356 * π + doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) p) p hf
        (fun κ e => ?gd) (fun e => ?ge) fun y j e => ?gf
      case gd =>
        subst e
        have h₃' : earlyRun β { a with result := κ } wa := ⟨⟨h₃.1.1, fun e => ⟨(h₃.1.2 e).1, trivial⟩⟩, h₃.2.1, h₃.2.2.1, h₃.2.2.2.1, h₃.2.2.2.2.1, h₃.2.2.2.2.2.1, trivial⟩
        refine' exLe (exUse2 ((part_of u).two (fetch h₁)) (((ev_placed (fetch h₀) (fetch h₂) (fetch h₃') ((fetch h₀).place 1 fun _ u => u.2.2.1)
          e₀ (e₁.again rfl rfl)).two (part_of wp)).two ((part_of wa).two ((g _).two (part_of wo)))) ?gg) ?gh
        case gg =>
          rintro _ _ ⟨_, _, rfl, rfl, p₀⟩ ⟨_, _, rfl, ⟨_, _, rfl, p₁, rfl⟩, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
          exact (pass_made k H W B F).spec E β π δ Q R J ideal η first _ f nW nB nF hk i n _ s _ κ _ _ _ _ _ _ hi hn p₁ p₀ h₃' h₄ hf.2.2 ho
        case gh => clear * -; simp only [doneFee]; omega
      case ge =>
        subst e
        exact exLe (exPure (ev_pair (ev_pair ev_quiet ((ev_placed (fetch h₀) (fetch h₂) (fetch h₃) ((fetch h₀).place 1 fun _ u => u.2.2.1)
          e₀ e₁).as fun _ q => q.mono (by omega))) ((fetch h₁).as fun _ q => q.mono (by omega)))) (by omega)
      case gf =>
        subst e
        have hy : flown a.transcript.task (y, y.body (z.own a)) wf.fst.snd := ⟨_, hf.2.2, rfl⟩
        refine' exLe (exPure (Ev.keep (use2 ((part_of wa).two (g _)) ((part_of wp).two ((fetch h₀).place 1 fun _ u => u.2.2.1))
          (e := a.send y (y.body (z.own a)) j z.tags) (s := Cost.both (earlyRun β) tagged) ?gg) fun wx hx => ev_pair (ev_pair (Game.ev_sent
            ((g _).inRound.place (r' := body) 0 fun _ e => by obtain ⟨_, _, _, e', q, -⟩ := hf.2.2; rw [e, e']; exact q))
            ((ev_placed (fetch h₀) (fetch h₂) ((ev_snd hx).comp (c' := .fst) fun _ q => ⟨_, 1, rfl, q.1, le_rfl⟩)
              ((ev_snd hx).comp (c' := .snd) fun _ q => ⟨_, 1, rfl, q.2, le_rfl⟩) e₀ (e₁.again rfl rfl)).as fun _ q => q.mono (by omega)))
            ((fetch h₁).as fun _ q => q.mono (by omega)))) ?gh
        case gg =>
          rintro _ _ ⟨_, _, rfl, rfl, rfl⟩ ⟨_, _, rfl, rfl, p₀⟩
          exact (send_made k).spec E β π _ _ _ _ _ _ _ _ _ a (y, y.body (z.own a)) j _ 3 _ _ _ _ h₃ trivial hy h₄ p₀
        case gh => clear * -; omega
    case gc => clear * -; omega,
  by exact Sized.out.trans (by simp only [Nat.zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem onward_made (H W B F : Code) : Made (2 ^ 28 + 3 * H.size + W.size + 3 * B.size + F.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (z : World G) s (c : ℕ) (a : PrepRun G) p wz ws wc wa wp, n + 4 < 2 ^ 299 →
    world β ideal n z wz → state β n s ws → cnt c wc → earlyRun β a wa → going β (earlyKind G) a.transcript a.party 3 p wp →
    (∃ a₀ ∈ z.runs[c]?, a.party = a₀.party ∧ a.transcript.task = a₀.transcript.task) → Numbered ideal (z.runs.set c a) →
    Cost.Ex E δ J (pair u (pair (pair wz ws) (tuple [wc, wa, wp]))) ((z.settle (mode η first) c a p).run s)
           (Cost.both (Cost.both said (world β ideal (n + 1))) (state β (n + 4))) g
           (earlySteps + earlyBoxes * π + 169 * 2 ^ 38 + 700 * π + doneFee (1664 * 2 ^ 38 + 3904 * π + nW + nB + nF a.transcript.task) p) :=
  ⟨_, fun E β π _ δ Q R J ideal η first u f nW nB nF hk n z s c a p wz ws wc wa wp hn =>
    (onwards_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n n z s c a p wz ws wc wa wp (by omega) hn, Sized.out⟩
end MoulinMajority.Counted.Programs
