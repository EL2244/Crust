import Rime.Counted.Proof.Upper.LateRunFour
import Rime.Counted.Proof.Upper.LateRunThree
import Rime.Counted.Proof.Upper.LateThree
import Rime.Counted.Proof.Upper.Reply
import Rime.Counted.Proof.Upper.RunTwo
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

attribute [local irreducible] Price.at
omit U L in
theorem andThen' {Q : Type} {R : Q → Type} {J : Port Q R} {y : Prog Q R α} {f : α → Prog Q R β} {r r'} (h : _root_.Cost.Ex E δ J v y r c n)
    (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a) r' c' n') : _root_.Cost.Ex E δ J v (y >>= f) r' (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.bind (f := fun _ => r')
def Kind (k : ℕ) (y : Run x.G) (r : Rime.Reply x.G) : Prop := (code y).fst = num k ∧ (code r).fst = num k
abbrev kindC (k : ℕ) : Code := .ite (ap .eq (.comp .fst (.comp .fst .snd)) (.num k)) (ap .eq (.comp .fst (.comp .snd .snd)) (.num k)) (.num 0)
omit U L in
theorem ev_kind (k : ℕ) (y : Run x.G) (r : Rime.Reply x.G) (hk : k < 8 := by decide) :
    Ev E (pair v (pair (code y) (code r))) (Kind k y r) (sized 2) (kindC k) 50 := by
  have := Nat.size_le.2 (show k < 2 ^ 3 from hk); have z : Nat.size 4 = 3 ∧ Nat.size 3 = 2 ∧ Nat.size 2 = 2 := by decide +kernel
  have one {u : Val} {d : Code} (e : run E d (pair v (pair (code y) (code r))) = pure (u, 5)) (g : u.size ≤ 4) :
      Ev E (pair v (pair (code y) (code r))) (u = num k) (sized 2) (ap .eq d (.num k)) 20 :=
    ⟨_, _, by simp only [run, e]; rfl, ⟨rfl, Small.out (α := Prop) _⟩, by change 5 + (k.size + 1) + 1 + (u.size + (k.size + 1)) + 1 ≤ _; omega⟩
  refine ((one (u := (code y).fst) rfl ?_).andThen fun _ => one (u := (code r).fst) rfl ?_).le (by decide)
  · cases y <;> simp only [code, Val.fst, Val.size, z, Nat.size_one] <;> omega
  · cases r <;> simp only [code, Val.fst, Val.size, z, Nat.size_one] <;> omega
abbrev moved' : _root_.Cost.Rep (Message x.G × Option (Run x.G) × Keygen.Run x.G) := both message (both (maybe inst) runAt)
def onRunP (x : Caps) : Price := Price.add { a := 160 } (Price.top (run2P x) (Price.top (run3P x) (run4P x)))
theorem onRun_made (x : Caps) : Made 520000 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) m R y r P I M Rw,
    named θ φ p P → sized 4 i I → sized 301 m M → runAt R Rw → InstOk y → (code r).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair P (pair I (pair M Rw))) (pair (code y) (code r))) (onRun (T := x.T) x.U x.dl p i m R y r).run (maybe moved') c ((onRunP x).at φ) := by
  refine ⟨.ite (kindC 2) (run2_made x).code (.ite (kindC 3) (run3_made x).code (.ite (kindC 4) (run4_made x).code (.num 0))),
    fun E φ L θ δ J U p i m R y r P I M Rw g₀ g₁ g₂ g₃ g₄ g₅ => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (exCase (n := (run2P x).at φ) (ev_kind 2 y r) (fun h => ?_) fun h₂ => exCase (n := (run3P x).at φ) (ev_kind 3 y r) (fun h => ?_) fun h₃ =>
    exCase (n := (run4P x).at φ) (n' := 1) (ev_kind 4 y r) (fun h => ?_) fun h₄ => ?_).mono (fun _ _ => id) ?_
  · cases y <;> cases r <;> first | (have := num.inj h.1; dsimp only at this; omega) | (have := num.inj h.2; dsimp only at this; omega) | skip
    exact (run2_made x).spec E φ θ δ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅
  · cases y <;> cases r <;> first | (have := num.inj h.1; dsimp only at this; omega) | (have := num.inj h.2; dsimp only at this; omega) | skip
    exact (run3_made x).spec E φ θ δ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅
  · cases y <;> cases r <;> first | (have := num.inj h.1; dsimp only at this; omega) | (have := num.inj h.2; dsimp only at this; omega) | skip
    exact (run4_made x).spec E φ θ δ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅
  · cases y <;> cases r <;> first | exact (h₂ ⟨rfl, rfl⟩).elim | exact (h₃ ⟨rfl, rfl⟩).elim | exact (h₄ ⟨rfl, rfl⟩).elim | exact nothing
  · unfold onRunP; generalize run2P x = A, run3P x = B, run4P x = C
    have := Price.le_top (φ := φ) B C; have := Price.le_top (φ := φ) A (B.top C)
    simp only [Price.add_at, Price.mk_at]; omega
variable {y : Run x.G} {r : Rime.Reply x.G}
instance exOnRun {R} {c₅ n₅} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized 4) c' n'] [h'' : Ev E v m (sized 301) c'' n''] [h₁ : Ev E v R runAt c₁ n₁]
    [h₂ : Ev E v y inst c₂ n₂] [h₃ : Ev E v r (sized φ.β) c₅ n₅] : _root_.Cost.Ex E δ J v (onRun (T := x.T) x.U x.dl p i m R y r).run (maybe moved')
      (.comp (onRun_made x).code (.pair (.pair c (.pair c' (.pair c'' c₁))) (.pair c₂ c₅)))
      (n + (n' + (n'' + n₁ + 1) + 1) + 1 + (n₂ + n₅ + 1) + 1 + (onRunP x).at φ + 1) :=
  Ex.from ((h.two (h'.two (h''.two h₁))).two (h₂.two h₃)) fun _ ⟨_, _, e₀, ⟨P, _, e₁, g₀, I, _, e₂, g₁, M, W, e₃, g₂, g₃⟩, _, _, e₄, g₄, g₅⟩ => by
    rw [e₀, e₁, e₂, e₃, e₄, g₄.1, g₅.1]; exact (onRun_made x).spec E φ θ δ J p i m R y r P I M W g₀ g₁ g₂ g₃ g₄.2 (g₅.1 ▸ g₅.2)

def offRun (p : Description x.G) (i : Party x.G) (m : ℕ) : Run x.G → Rime.Reply x.G → W x.T (Message x.G × Option (Run x.G))
  | .three _ _ _ V₂ e₁ rho sid k mine, .three e parcel => replyThree p i m V₂ e₁ rho sid k mine e parcel
  | y, r => text i m (y.step p 0 i r)
def offP (x : Caps) : Price := Price.add { a := 400 } (Price.top (threeP x) (Price.add { β := 5 } (stepPrice x)))
theorem off_made (x : Caps) : Made 330000 fun c => Given x fun E φ θ δ J => ∀ (p : Description x.G) (i : Party x.G) m y r P I M,
    named θ φ p P → sized 4 i I → sized 301 m M → InstOk y → (code r).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair P (pair I M)) (pair (code y) (code r))) (offRun p i m y r).run (maybe (both message (maybe inst))) c ((offP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U p i m y r P I M g₀ g₁ g₂ g₄ g₅ => ?_, ?_⟩
  · apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply exCase (c' := (three_made x).code) (n := (threeP x).at φ) (ev_kind 3 y r)
      · intro h
        cases y <;> cases r <;> first | (have := num.inj h.1; dsimp only at this; omega) | (have := num.inj h.2; dsimp only at this; omega) | skip
        exact (three_made x).spec E φ θ δ J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₄ g₅
      intro h
      have := Has.mk g₀; have := Has.mk g₁; have := Has.mk g₂
      have : Has inst y (code y) := ⟨rfl, g₄⟩
      have : Has (sized φ.β) r (code r) := ⟨rfl, g₅⟩
      rw [show offRun p i m y r = text i m (y.step p 0 i r) by cases y <;> cases r <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim]
      exact inferInstance
    unfold offP; generalize threeP x = A, stepPrice x = B
    have := Price.le_top (φ := φ) A (Price.add { β := 5 } B)
    simp only [Price.add_at, Price.mk_at] at *; omega
  · exact Sized.out.trans (by decide +kernel)
instance exOff {c₅ n₅} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized 4) c' n'] [h'' : Ev E v m (sized 301) c'' n'']
    [h₂ : Ev E v y inst c₂ n₂] [h₃ : Ev E v r (sized φ.β) c₅ n₅] : _root_.Cost.Ex E δ J v (offRun p i m y r).run (maybe (both message (maybe inst)))
      (.comp (off_made x).code (.pair (.pair c (.pair c' c'')) (.pair c₂ c₅))) (n + (n' + n'' + 1) + 1 + (n₂ + n₅ + 1) + 1 + (offP x).at φ + 1) :=
  Ex.from ((h.two (h'.two h'')).two (h₂.two h₃)) fun _ ⟨_, _, e₀, ⟨P, _, e₁, g₀, I, M, e₂, g₁, g₂⟩, _, _, e₄, g₄, g₅⟩ => by
    rw [e₀, e₁, e₂, e₄, g₄.1, g₅.1]; exact (off_made x).spec E φ θ δ J p i m y r P I M g₀ g₁ g₂ g₄.2 (g₅.1 ▸ g₅.2)

def going (p : Description x.G) (i : Party x.G) (m : ℕ) (s : Keygen.Up x.T) (ours : Option (Keygen.Run x.G)) :
    Run x.G → Rime.Reply x.G → W x.T (Message x.G × Option (Run x.G) × Option (Keygen.Run x.G))
  | .one _ _ mine, .one e => stepOne p i m s ours mine e
  | y, r => ours.elim ((fun z => (z.1, z.2, s.run)) <$> offRun p i m y r) fun R => (fun z => (z.1, z.2.1, some z.2.2)) <$> onRun (T := x.T) x.U x.dl p i m R y r
abbrev stepped' : _root_.Cost.Rep (Message x.G × Option (Run x.G) × Option (Keygen.Run x.G)) := both message (both (maybe inst) (maybe runAt))
def settled (p : Description x.G) (i : Party x.G) (m : ℕ) (s : Keygen.Up x.T) (y : Run x.G) (r : Rime.Reply x.G) (ours : Option (Keygen.Run x.G)) :=
  (going p i m s ours y r).run >>= fun o => o.elim (if ours.isSome ∨ s.mine = some m then (quit : W x.T _).run else pure none) fun z => pure (some z)
omit U L in
theorem settle {P : Prop} {d : Decidable P} {g g' q : W x.T α} (e : g = g') : (@ite _ P d (g <|> q) g).run =
    g'.run >>= fun o => o.elim (@ite _ P d q.run (pure none)) fun z => pure (some z) := by
  subst e; split_ifs
  · exact congrArg (Prog.bind g.run) (funext fun o => by cases o <;> rfl)
  · exact (Sim.bind_ret _).symm.trans (congrArg (Prog.bind g.run) (funext fun o => by cases o <;> rfl))
omit U L in
theorem step_eq (s : Keygen.Up x.T) : (Keygen.step (T := x.T) x.U x.dl p i m s y r).run = settled p i m s y r (s.run.filter fun R => R.ms i = m) := by
  unfold Keygen.step settled
  dsimp only
  generalize s.run.filter (fun R => R.ms i = m) = ours
  exact settle (by cases y <;> cases r <;> cases ours <;> rfl)
def stepP (x : Caps) : Price := Price.add { a := 2500, op := 1 } (Price.top (oneP x) (Price.top (offP x) (onRunP x)))
theorem step_made (x : Caps) : Made 900000 fun c => Given x fun E φ θ δ J => ∀ j (p : Description x.G) (i : Party x.G) m s y r P I M S,
    named θ φ p P → sized 4 i I → sized 301 m M → state θ φ j s S → InstOk y → (code r).size ≤ φ.β →
    _root_.Cost.Ex E δ J (pair (pair (pair P (pair I M)) S) (pair (code y) (code r))) (Keygen.step (T := x.T) x.U x.dl p i m s y r).run (maybe stepped') c ((stepP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j p i m s y r P I M S g₀ g₁ g₂ g₃ g₄ g₅ => ?_, ?_⟩
  · have := Has.mk g₀; have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃
    have : Has inst y (code y) := ⟨rfl, g₄⟩
    have : Has (sized φ.β) r (code r) := ⟨rfl, g₅⟩
    rw [step_eq]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      apply Ex.once (settled p i m s y r) (r := maybe runAt)
      · exact inferInstance
      intro o; unfold settled; apply andThen' (r := maybe stepped')
      case h' => exact fun _ => sub inferInstance
      apply Ex.after (u := pair (pair (pair P (pair I M)) (pair S o.w)) (pair (code y) (code r))) (k := 17)
        (c' := .pair (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .snd (.comp .fst .fst)) .snd)) (.comp .snd .fst)) (e := rfl)
      apply exCase (n := (oneP x).at φ + 17 + 1) (c' := .comp (one_made x).code
        (.pair .fst (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd)))) (.comp .snd (.comp .snd .snd))))) (ev_kind 1 y r)
      · intro h
        obtain ⟨a, b, mine, e, rfl, rfl⟩ : ∃ a b mine e, y = .one a b mine ∧ r = .one e := by
          cases y <;> cases r <;> first | (have := num.inj h.1; dsimp only at this; omega) | (have := num.inj h.2; dsimp only at this; omega) | skip
          exact ⟨_, _, _, _, rfl, rfl⟩
        have : Has one mine (code mine) := ⟨rfl, g₄⟩
        exact ((one_made x).spec E φ θ δ J j p i m s o.a mine e P I M S o.w (code mine) (code e) ⟨rfl, (le_pair g₅).2⟩).after rfl
      intro h
      rw [show going p i m s o.a y r = o.a.elim ((fun z => (z.1, z.2, s.run)) <$> offRun p i m y r) fun R => (fun z => (z.1, z.2.1, some z.2.2)) <$>
        onRun (T := x.T) x.U x.dl p i m R y r by cases y <;> cases r <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim]
      exact sub inferInstance
    unfold stepP; generalize oneP x = A, offP x = B, onRunP x = C
    have := Price.le_top (φ := φ) B C; have := Price.le_top (φ := φ) A (B.top C)
    simp only [Price.add_at, Price.mk_at, Nat.reduceAdd, Nat.zero_mul, Nat.add_zero]
    simp (disch := omega) only [max_eq_left, max_eq_right]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
