import Rime.Counted.Proof.Plan
import Rime.Counted.Proof.Upper.One
import Rime.Counted.Proof.Upper.ServeBase
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Upper
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call)
open Cost.Data (code)
open scoped ENNReal
open Rime.Counted.Protocol
variable {x : Caps} {θ : Ghost x} {φ : Fees} {E : Library} {δ : ℝ≥0∞} {v : Val} {c c' c'' c₁ c₂ c₃ c₄ : Code} {a a' b k m n n' n'' n₁ n₂ n₃ n₄ s : ℕ}
  {α β : Type} {J : Port (Keygen.Op x.T) Keygen.Op.Reply} [U : Under J θ φ] [L : Lends E x φ] {p : Description x.G} {i j : Party x.G}

def nameP (x : Caps) : Price := { a := 31 }
theorem serveName_made (x : Caps) : Made 134 fun c => Given x fun E φ θ δ J => ∀ r j (p : Description x.G) v (s : Keygen.Up x.T) t,
    (callPort θ φ).call (.name p) (.inl v) → state θ φ j s t → j < 2 ^ 290 →
    _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.name p) s) (both ((callPort θ φ).reply (.name p)) (state θ φ (j + 1))) c ((nameP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U r j p v s t hv hs hj => ?_, ?_⟩
  · obtain ⟨P, rfl, hP⟩ := held_call hv
    have : Has (state θ φ j) s t := ⟨hs⟩
    have : Has (sized 2) (Keyed θ p) (code (Keyed θ p)) := ⟨rfl, Small.out (α := Prop) _⟩
    change _root_.Cost.Ex E δ J (pair (pair (num 1) (pair P (pair (code (Keyed θ p)) (num 0)))) t) (pure ((), @ite _ _ (_) _ _)) _ _ _
    apply Ex.mono (r := both any (state θ φ (j + 1)))
    · refine Ex.pure (h := evBoth (r := any) (c := .num 0) (m := 1) ⟨_, _, rfl, trivial, le_rfl⟩ (Ev.branch (p := s.params = none ∧ Keyed θ p) Ev.wantCode
        (fun _ => test_zero) (c' := .pair (.pair (.num 1) (.comp .fst (.comp .snd .fst))) (.comp .snd .snd)) (m' := 12) (fun g => ?_)
        (c'' := .snd) (m'' := 1) fun g => ?_))
      · rw [if_pos ⟨g.1, by simp [hs.1.2.1], g.2.1, hs.1.1 ▸ g.2.2⟩]
        exact ⟨_, _, rfl, ⟨hs.next.1, ⟨rfl, hP⟩, hs.next.2.2⟩, by decide⟩
      · rw [if_neg fun e => g ⟨e.1, e.2.2.1, hs.1.1 ▸ e.2.2.2⟩]; exact ev_snd hs.next
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [nameP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

omit U L in
theorem away_eq {s : Keygen.Up x.T} (r : ℕ) (d : Dig) (K : Key) : serve (G := x.G) (T := x.T) x.U x.dl r (.away i (.ack d K)) s =
    if Honest i then (·, s) <$> (@OptionT.run (Mid x.T) (Shake.Mark Bytes) (text i 0 (identitySign 0 "ack" d K))) else pure (none, s) := by
  simp only [serve, Away.root, reduceCtorEq, ne_eq, not_false_eq_true, implies_true, and_true]; rfl
omit U L in
theorem mark_held {d K} (o w) (g : maybe Protocol.mark o w) : (callPort θ φ).reply (.away i (.ack d K)) o w := by
  obtain rfl := maybe_exact o w g
  cases o with
  | none => exact ⟨⟨rfl, by decide⟩, nofun⟩
  | some y => exact ⟨⟨rfl, by have := mark_size g.2.2; change 2 + (code y).size + 1 ≤ _; omega⟩, fun _ e => by cases e; exact g.2.2⟩
def awayP (x : Caps) : Price := { a := 830, call := 1, op := 1, bit := 267 }
theorem serveAway_made (x : Caps) : Made 1220 fun c => Given x fun E φ θ δ J => ∀ r j (i : Party x.G) y v (s : Keygen.Up x.T) t,
    (callPort θ φ).call (.away i y) (.inl v) → state θ φ j s t → j < 2 ^ 290 →
    _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.away i y) s) (both ((callPort θ φ).reply (.away i y)) (state θ φ (j + 1))) c ((awayP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U r j i y v s t hv hs hj => ?_, ?_⟩
  · have hv := held_call hv
    rcases y with _ | _ | _ | _ | ⟨d, K⟩
    iterate 4 exact hv.elim
    obtain rfl : v = _ := hv
    have : Has (state θ φ (j + 1)) s t := ⟨hs.next⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have : Has (sized 514) d (code d) := ⟨fits _⟩
    have : Has (sized 258) K (code K) := ⟨fits _⟩
    change _root_.Cost.Ex E δ J (pair (pair (num 6) (pair (code i) (pair (code d) (code K)))) t) _ _ _ _
    rw [away_eq]
    apply Ex.mono (r := both (maybe Protocol.mark) (state θ φ (j + 1)))
    · exact sub inferInstance
    · exact fun _ _ h => ⟨mark_held _ _ h.1, h.2⟩
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [awayP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit U L in
theorem state_zero : state θ φ 0 (⟨θ.vk, none, [], [], [], none, none, [], fun _ => x.T.empty, []⟩ : Keygen.Up x.T) (num 0) :=
  ⟨⟨rfl, rfl, rfl, le_rfl, le_rfl⟩, rfl, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨by simp [upParts, Other, code, Val.fst, Val.snd], by decide⟩,
    fun _ => get_zero _, fun _ => get_zero _, rfl, rfl, ⟨rfl, by decide⟩, fun _ => get_zero _,
    fun _ => (get_zero _).symm ▸ Blank.out (r := linked) (x := x.T.empty), Blank.out (r := logAt 0) (x := [])⟩
def firstP (x : Caps) : Price := { a := 3580, call := 5, op := 5, bit := 1340 }
theorem first_made (x : Caps) : Made 1130 fun c => Given x fun E φ θ δ J => ∀ w,
    _root_.Cost.Ex E δ J w (opening x) (fun y z => seeds x y.1 z.fst ∧ ∀ τ, state ⟨τ, y.1⟩ φ 0 y.2 z.snd) c ((firstP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U w => ?_, ?_⟩
  · unfold opening
    apply Ex.mono (r := fun y z => seeds x y.1 z.fst ∧ ∀ τ, state ⟨τ, y.1⟩ φ 0 y.2 z.snd)
    · apply thenP (r := table (maybe (sized (α := Key) 258)))
      · exact sub inferInstance
      intro z; apply pureP
      exact (evBoth (ev_snd z.ok).unload (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E _ () (fun _ w => w = num 0) (.num 0) 1)).as fun u g =>
        ⟨⟨z.a, rfl, listed_exact g.1⟩, fun τ => by rw [g.2]; exact state_zero (θ := ⟨τ, _⟩)⟩
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [firstP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
