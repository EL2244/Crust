import Cost.Proof.EachServe
import Cost.Proof.ShapeSet
import Moulin.Counted.MathPad
import Moulin.Counted.PhiKept
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost Moulin.Proof
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' : Code} {a b m m' m'' n s B f : ℕ}

instance (priority := 420) subFits {r r' : _root_.Cost.Rep α} [h : _root_.Cost.Sub r r'] : _root_.Cost.Sub (fits b r) r' := ⟨fun _ _ g => h.out _ _ g.1⟩
instance (priority := 600) subFits' {r r' : _root_.Cost.Rep α} [h : _root_.Cost.Sub r r'] [l : Le' a b] : _root_.Cost.Sub (fits a r) (fits b r') :=
  ⟨fun _ _ g => ⟨h.out _ _ g.1, g.2.trans l.out⟩⟩
instance (priority := 440) subFq : _root_.Cost.Sub (sized (wd q) : _root_.Cost.Rep Fq) fq := ⟨fun _ _ => sized_le (by rw [wd_eq]; decide)⟩
abbrev refitCode (n : ℕ) (c : Code) : Code :=
  upTo n (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c (ap .get (.comp .fst .fst) (.comp .snd .fst)))))
theorem refitBy {g : Fin n → β} {r r' : _root_.Cost.Rep β} (h : Ev E v g (table r) c m) (h' : ∀ z : Held r, Ev E z.w z.a r' c' m')
    [N : Narrow' r' s] : Ev E v g (fits (n * (4 * wd n + s) + 1) (table r')) (.comp (refitCode n c') c)
      (m + (n * (m' + 6 * wd n + 40) + wd n + 12) + 1) := by
  refine h.comp fun t ht => (Ev.upTo (x := ()) (r := fun _ w => w = num 0) (m := m' + 4 * n.size + 21)
    (fun i u => (∀ j : Fin n, j.val < i → r' (g j) (u.get (code j).path)) ∧ u.size ≤ i * (4 * wd n + s) + 1)
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ ⟨fun _ e => absurd e (Nat.not_lt_zero _), by simp [Val.size]⟩) (fun i e u hu => ?_)
    fun _ hu => ⟨fun j => hu.1 j j.isLt, hu.2⟩).le (by simp only [wd_eq, Nat.size_zero]; nlinarith)
  obtain ⟨w, j, h1, h2, h3⟩ := (h' ⟨g ⟨i, e⟩, _, ht ⟨i, e⟩⟩).out
  have := Nat.size_le_size e.le
  refine ⟨u.put (num i).path w, 1 + (3 + (3 + 3 + 1 + 2 * (i.size + 1) + 1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_,
    ⟨fun z hz => ?_, ?_⟩, by omega⟩
  · simp only [run]; show ((((run E c' (t.get (num i).path)).bind _).bind _).bind _).bind _ = _
    rw [show run E c' (t.get (num i).path) = _ from h1]; rfl
  · rw [get_put]; split_ifs with e'
    · rw [show z = ⟨i, e⟩ from Fin.ext (Val.num.inj e')]; exact h2
    · exact hu.1 z (lt_of_le_of_ne (by omega) fun e'' => e' (congrArg num e''))
  · have := size_put w (num i).path u; have := length_path (num i); have := N.out _ _ h2; have := hu.2
    simp only [Val.size, wd_eq] at *; rw [Nat.succ_mul]; omega
theorem refit {g : Fin n → β} {r : _root_.Cost.Rep β} (h : Ev E v g (table r) c m) [N : Narrow' r s] :
    Ev E v g (fits (n * (4 * wd n + s) + 1) (table r)) (.comp (refitCode n .id) c) (m + (n * (1 + 6 * wd n + 40) + wd n + 12) + 1) :=
  refitBy h fun z => ev_id z.ok
theorem fits_le {r : _root_.Cost.Rep α} {x w} (e : a ≤ b) (h : fits a r x w) : fits b r x w := ⟨h.1, h.2.trans e⟩

def hashPort (B f : ℕ) : Port Bytes fun _ => Out := ⟨fun y u => u = .inl (code y) ∧ (code y).size ≤ B, fun _ => out256', fun _ => f⟩
instance asksHash {y : Bytes} [l : Le' b B] : Asks (hashPort B f) y (sized b) b f :=
  ⟨fun w h => ⟨⟨by rw [h.1], h.1 ▸ h.2.trans l.out⟩, h.2, le_rfl⟩⟩
theorem via_hash {hash : Bytes → Prog Q R Out} {x : α} {r : _root_.Cost.Rep α} (h : Ev E v x r c m) (e : n + 7 ≤ f)
    (H : ∀ t, r x t → ∀ y : Bytes, (code y).size ≤ B → _root_.Cost.Ex E δ J (pair t (code y)) (hash y) out256' c' n) :
    Via E δ J v hash (hashPort B f) c c' m :=
  Via.of h fun t ht => Vias.of (fun _ _ g => by cases g.1) fun y u g => by
    obtain rfl := Sum.inl.inj g.1
    exact ⟨n, H t ht y g.2, e⟩

instance evRow {k : Moulin.Proof.Class} [h : Ev E v k (sized a) c m] : Ev E v k.row row c m := h.as fun _ g => ⟨k, rfl, g.1⟩
abbrev rowCode (g : Row → ℕ) (c : Code) : Code := .ite c (.num (g Class.c128.row)) (.num (g Class.c32.row))
theorem rowField (g : Row → ℕ) {r : Row} (h : Ev E v r row c m) (e : ∀ k : Moulin.Proof.Class, g k.row < 2 ^ b) :
    Ev E v (g r) (sized (b + 1)) (rowCode g c) (m + (b + 1) + 1) := by
  obtain ⟨w, j, h1, ⟨k, rfl, rfl⟩, h3⟩ := h.out
  have := Nat.size_le.2 (e k)
  refine ⟨num (g k.row), j + ((g k.row).size + 1) + 1, ?_, ⟨rfl, by simp only [Val.size]; omega⟩, by omega⟩
  cases k
  · exact run_else h1 rfl
  · exact run_then h1 (by simp [code]) rfl
section
variable {r : Row} [h : Ev E v r row c m]
instance evSc1 : Ev E v r.sc1 (sized 6) (rowCode Row.sc1 c) (m + 6 + 1) := rowField _ h fun k => by cases k <;> decide
instance evSc2 : Ev E v r.sc2 (sized 6) (rowCode Row.sc2 c) (m + 6 + 1) := rowField _ h fun k => by cases k <;> decide
instance evLift1 : Ev E v r.lift1 (sized 19) (rowCode Row.lift1 c) (m + 19 + 1) := rowField _ h fun k => by cases k <;> decide
instance evLift2 : Ev E v r.lift2 (sized 19) (rowCode Row.lift2 c) (m + 19 + 1) := rowField _ h fun k => by cases k <;> decide
instance evCap0 : Ev E v r.cap0 (sized 33) (rowCode Row.cap0 c) (m + 33 + 1) := rowField _ h fun k => by cases k <;> decide
instance evCap1 : Ev E v r.cap1 (sized 33) (rowCode Row.cap1 c) (m + 33 + 1) := rowField _ h fun k => by cases k <;> decide
instance evWlo : Ev E v r.wlo (sized 45) (rowCode Row.wlo c) (m + 45 + 1) := rowField _ h fun k => by cases k <;> decide
instance evWhi : Ev E v r.whi (sized 45) (rowCode Row.whi c) (m + 45 + 1) := rowField _ h fun k => by cases k <;> decide
instance evNear : Ev E v r.near (sized 8) (rowCode Row.near c) (m + 8 + 1) := rowField _ h fun k => by cases k <;> decide
end

section
variable {p : Pick} [h : Ev E v p pick c m]
instance evPickC : Ev E v p.c chal (.comp (.comp .fst (.comp .snd .snd)) c) (m + 5 + 1) :=
  h.comp fun _ ⟨_, e, _, g⟩ => e ▸ ⟨_, _, rfl, g, le_rfl⟩
end
end MoulinMajority.Counted.Programs.Box
