import Rime.Counted.Proof.Sums.Call
import Rime.Counted.Proof.Sums.IdBind
import Rime.Counted.Proof.Sums.Law
open Cost Rime.Counted.Library.Programs
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}

section
variable {Q : Type} {R : Q → Type} {J : Port Q R} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} {n' n'' : ℕ}
theorem next {p : Prog Q R α} {k : α → Prog Q R β} (h : _root_.Cost.Ex E δ J v p r c n) (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (k z.a) r' c' n') :
    _root_.Cost.Ex E δ J v (p >>= k) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.bind (f := fun _ => r') (e := ⟨rfl⟩)
theorem orNone {o : Option α} {p : Prog Q R β} {k : α → Prog Q R β} (h : Ev E v o (maybe r) c n) (h' : _root_.Cost.Ex E δ J v p r' c' n')
    (h'' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (k z.a) r' c'' n'') : _root_.Cost.Ex E δ J v (o.elim p k) r' (orElse c c'' c') (n + max n' n'' + 11) :=
  Ex.caseOption (fun o => o.elim p k) h h' h''
theorem given {P : Prop} {_ : Decidable P} {p p' : Prog Q R α} (h : Ev E v P (sized b) c n) (h' : P → _root_.Cost.Ex E δ J v p r c' n')
    (h'' : _root_.Cost.Ex E δ J v p' r c'' n'') : _root_.Cost.Ex E δ J v (if P then p else p') r (.ite c c' c'') (n + max n' n'' + 1) :=
  Ex.dite (p := fun _ => p) (p' := fun _ => p') (f := fun _ => r) (f' := fun _ => r) (h' := fun e => h' e.down) (e := ⟨rfl⟩) (e' := ⟨rfl⟩)
    (j := ⟨fun _ _ => id, fun _ _ => id⟩)
end
def asCode (y : α) : α := y
instance [Data α] {y : α} [h : WantCode E v y b c m] : Ev E v (asCode y) (sized b) c m := h.out
abbrev Stage (x : Caps) := Group x.G × Fin x.ρ.n × (Fin x.ρ.n → Key) × Above x.ρ x.W × Room × Share.Link x.ρ x.W
abbrev stage (a : Val) (j : ℕ) : _root_.Cost.Rep (Stage x) := both group (both (sized 4) (both (table (sized 258)) (both (above a j) (both roomAt tied))))
abbrev Done (x : Caps) (α : Type) := (Option α × Share.Link x.ρ x.W × List (Note x.G)) × Above x.ρ x.W
abbrev done [Data α] (b : ℕ) (a : Val) (j : ℕ) : _root_.Cost.Rep (Done x α) := both (both exact (both tied (fine b))) (above a (j + 1))
abbrev asked (y : Stage x) (z : Masked.Req x.ρ x.W) := Share.request y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 z y.2.2.2.2.2
def idle (y : Stage x) : Done x α := ((none, y.2.2.2.2.2, []), y.2.2.2.1)
instance evIdle [Data α] [Fact (j < 2 ^ 290)] {y : Stage x} [h : Ev E v y (stage a j) c m] : Ev E v (idle y : Done x α) (done 1 a j)
    (.comp (.pair (.pair (.num 0) (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd)))) (.num 0))) (.comp .fst (.comp .snd (.comp .snd .snd)))) c)
    (m + 21 + 1) := h.comp fun _ p => ⟨_, _, rfl, ⟨⟨rfl, p.2.2.2.2.2, ⟨rfl, le_rfl⟩, by simp [idle]⟩, Sub.out _ _ p.2.2.2.1⟩, le_rfl⟩
def gone (y : Stage x) : Done x α := ((none, ⟨y.2.2.2.2.2.offer, none⟩, []), y.2.2.2.1)
instance evGone [Data α] [Fact (j < 2 ^ 290)] {y : Stage x} [h : Ev E v y (stage a j) c m] : Ev E v (gone y : Done x α) (done 1 a j)
    (.comp (.pair (.pair (.num 0) (.pair (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))) (.num 0)) (.num 0)))
      (.comp .fst (.comp .snd (.comp .snd .snd)))) c) (m + 25 + 1) :=
  h.comp fun _ p => ⟨_, _, rfl, ⟨⟨rfl, ⟨p.2.2.2.2.2.1, rfl⟩, ⟨rfl, le_rfl⟩, by simp [gone]⟩, Sub.out _ _ p.2.2.2.1⟩, le_rfl⟩
theorem done_le [Data α] (h : b ≤ k) (y : Done x α) (w : Val) (p : done b a j y w) : done k a j y w := ⟨⟨p.1.1, p.1.2.1, Signing.fine.mono p.1.2.2 h⟩, p.2⟩
theorem seed_ex [Flips E] {Q : Type} {R : Q → Type} {J : Port Q R} (v : Val) : _root_.Cost.Ex E δ J v (sample (unif Seed)) (sized 386) (bytes_fixed 48).code 2040 :=
  ((bytes_fixed 48).spec E δ Q R J v).mono (fun _ _ => id) (by decide +kernel)

def handle (x : Caps) : U x.ρ x.W Dig := sample (unif Seed) >>= fun r => Share.side (.s (.handle r))
theorem handle_made : Made 600 fun c => ∀ (x : Caps) [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Flips E] δ (θ : Ghost x) φ v,
    _root_.Cost.Ex E δ (beneath θ φ) v (handle x) (sized 514) c (2500 + φ.call + 395 * φ.bit) := by
  apply Exists.intro; refine ⟨fun x _ E _ δ θ φ v => ?_, ?_⟩
  · exact (Ex.bind (h := seed_ex v)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
instance exNew [Fact (x.ρ ∈ Rime.rows)] [Flips E] : _root_.Cost.Ex E δ (beneath θ φ) v (handle x) (sized 514) handle_made.code (2500 + φ.call + 395 * φ.bit) :=
  handle_made.spec x E δ θ φ v
def offerOn (y : Stage x) : U x.ρ x.W (Done x Dig) :=
  if y.2.2.2.2.1.offer then handle x >>= fun u => pure ((some u, ⟨some u, y.2.2.2.2.2.other⟩, [.offer]), y.2.2.2.1) else pure (idle y)
theorem asked_offer (y : Stage x) : asked y .offer = offerOn y := rfl
theorem offer_made (x : Caps) : Made 800 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Flips E] δ θ φ a j [Fact (j < 2 ^ 290)] y t, stage a j y t →
    _root_.Cost.Ex E δ (beneath θ φ) t (offerOn (x := x) y) (done 10 a j) c (2600 + φ.call + 395 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E _ δ θ φ a j _ y t h => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : _root_.Cost.Le 5 10 := ⟨by omega⟩
    exact (branch inferInstance (Key.Ex.into inferInstance) ((Ex.pure (h := evIdle)).mono (done_le (by omega)) le_rfl)).mono
      (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

theorem wraps_made (ρ : Row) : Made 700 fun c => ∀ [Fact (ρ ∈ Rime.rows)] (E : Library) [Dice E] δ (Q : Type) (R : Q → Type) (J : Port Q R) v,
    _root_.Cost.Ex E δ J v (sample (unif (Masked.Wraps ρ))) wraps c (388060 * ρ.K + 46000) := by
  apply Exists.intro; refine ⟨fun E _ δ Q R J v => ?_, ?_⟩
  · exact (Ex.recode (unifK ((wrap_made ρ).spec E δ Q R J)) fun z => evOut (h := ev_id z.ok)).mono (fun _ _ => id)
      (by norm_num [show Nat.size 244 = 8 by decide]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem blank_made (x : Caps) : Made 3300 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] φ δ [Gauss E x δ φ] (θ : Ghost x) n w, cnt n w →
    _root_.Cost.Ex E δ (beneath θ φ) w (Share.blank Share.side n) (maybe tok) c (388060 * x.ρ.K + 60000 + φ.cell) := by
  apply Exists.intro; refine ⟨fun E _ φ δ _ θ n w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    have := (wraps_made x.ρ).spec E δ _ _ (beneath θ φ)
    exact (Fix.voided (Ex.bind (f := fun _ => maybe tok) (h := Fix.exKnown) (h' := fun z =>
      branch inferInstance inferInstance (Ex.pure (h := evNone))))).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
def commitOn (y : Stage x) (u : Dig) : U x.ρ x.W (Done x (Dig × Masked.Wraps x.ρ × Dig)) :=
  if y.2.2.2.2.2.offer = some u ∧ y.2.2.2.2.1.offer ∧ y.2.2.2.2.1.commit then
    Share.blank Share.side (Share.commits y.2.2.2.1.log) >>= fun o => o.elim (pure ((none, ⟨none, y.2.2.2.2.2.other⟩, [.commit]), y.2.2.2.1))
      fun a => handle x >>= fun u' => pure ((some (asCode (a.cm, a.sw, u')), ⟨some u', some ((u, a), none)⟩, [.offer, .commit]), y.2.2.2.1)
  else pure (idle y)
theorem asked_commit (y : Stage x) (u z) : asked y (.commit u z) = commitOn y u := rfl
theorem commit_made (x : Caps) : Made 4500 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] (E : Library) [Dice E] [Flips E] φ δ [Gauss E x δ φ] θ a j
    [Fact (j < 2 ^ 290)] y u t p, stage a j y t → sized 514 u p → _root_.Cost.Ex E δ (beneath θ φ) (pair t p) (commitOn (x := x) y u) (done 10 a j) c
      (388060 * x.ρ.K + 65000 + φ.cell + φ.call + 395 * φ.bit) := by
  apply Exists.intro; refine ⟨fun E _ _ φ δ _ θ a j _ y u t p h g => ?_, ?_⟩
  · have : Has _ _ t := ⟨h⟩; have : Has _ _ p := ⟨g⟩; have : _root_.Cost.Le 6 10 := ⟨by omega⟩
    exact (branch inferInstance (next (Ex.from inferInstance ((blank_made x).spec E φ δ θ _)) fun o => orNone (ev_snd o.ok)
        (Ex.pure (h := Ev.into inferInstance)) fun _ => Key.Ex.into inferInstance)
      ((Ex.pure (h := evIdle)).mono (done_le (by omega)) le_rfl)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
