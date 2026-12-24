import Rime.Counted.Proof.Upper.LateSpill
import Rime.Counted.Proof.Upper.ServeBase
import Rime.Counted.Proof.Upper.Step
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
def after (s : Keygen.Up x.T) (m : ℕ) (y : Party x.G × Option (Run x.G)) (R : Option (Keygen.Run x.G)) : Keygen.Up x.T :=
  { s with insts := s.insts.set m y, run := R }
omit U L in
theorem after_parties {s : Keygen.Up x.T} {y o} (h : s.insts[m]? = some (i, y)) : (s.insts.set m (i, o)).map (·.1) = s.insts.map (·.1) := by
  rw [List.map_set]; refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_set]; split_ifs with e g
  · subst e; simp [h]
  · subst e; simp at g; simp [g]
  · rfl
omit U L in
theorem after_parts {s : Keygen.Up x.T} {y o R} (h : s.insts[m]? = some (i, y)) : upParts (after s m (i, o) R) =
    (s.params, s.insts.length, starts s, Other s, Function.update (instAt s) m (some (i, o)), firstAt s.firsts, s.mine, R, s.signers.length,
      signerAt s, s.links, s.log) := by
  have e := after_parties (o := o) h
  have lt : m < s.insts.length := (List.getElem?_eq_some_iff.1 h).1
  simp only [upParts, after, List.length_set, Prod.mk.injEq, true_and]
  refine ⟨?_, propext (exists_congr fun n => ?_), funext fun n => ?_, rfl, trivial⟩
  · have q (l : List (Party x.G × Option (Run x.G))) : l.countP (·.1 = x.G.W.h) = (l.map (·.1)).countP (· = x.G.W.h) := by rw [List.countP_map]; rfl
    unfold starts; rw [q, q, e]
  · rw [← List.getElem?_map, ← List.getElem?_map, e]
  · unfold instAt; rw [List.getElem?_set, Function.update_apply]; split_ifs <;> first | rfl | omega
omit U L in
theorem ev_after {s : Keygen.Up x.T} {y o R} (e : s.insts[m]? = some (i, y)) (g : Kept θ k s)
    (h : Ev E v (s.params, s.insts.length, starts s, Other s, Function.update (instAt s) m (some (i, o)), firstAt s.firsts, s.mine, R, s.signers.length,
      signerAt s, s.links, s.log) (upOf θ φ k) c n) : Ev E v (after s m (i, o) R) (state θ φ (k + 1)) c n :=
  h.as fun _ u => state.next ⟨⟨g.1, g.2.1, g.2.2.1.trans (List.length_set ..).symm, (List.length_set ..).trans_le g.2.2.2.1, g.2.2.2.2⟩, after_parts e ▸ u⟩
omit U L in
theorem caseSome {Q : Type} {R : Q → Type} {J : Port Q R} {o : Option α} {y : Prog Q R β} {f : α → Prog Q R β} {r r'} (h : Ev E v o (maybe r) c n)
    (h' : Cost.Ex E δ J v y r' c' n') (h'' : ∀ z : Cost.Held r, o = some z.a → Cost.Ex E δ J (pair v z.w) (f z.a) r' c'' n'') :
    Cost.Ex E δ J v (o.elim y f) r' (Cost.orElse c c'' c') (n + max n' n'' + 11) :=
  Ex.elim (r := fun a w => r a w ∧ o = some a) (f := fun _ => r') (h := h.as fun w g => by cases o; exacts [g, ⟨g.1, g.2, rfl⟩]) (h' := h')
    (h'' := fun z => h'' ⟨z.a, z.w, z.ok.1⟩ z.ok.2)
omit U L in
theorem serve_step (r m : ℕ) (z : Rime.Reply x.G) (s : Keygen.Up x.T) : serve (G := x.G) (T := x.T) x.U x.dl r (.step m z) s =
    s.params.elim (pure (none, s)) fun p => s.insts[m]?.elim (pure (none, s)) fun y => y.2.elim (pure (none, s)) fun a =>
      (Keygen.step (T := x.T) x.U x.dl p y.1 m s a z).run >>= fun o => o.elim (Keygen.spill y.1 m a z).run (fun t => pure (some t.1)) >>= fun t =>
        pure (t, after s m (y.1, o.bind (·.2.1)) ((o.map (·.2.2)).getD s.run)) := by
  simp only [serve, after]
  rcases s.params with _ | p <;> rcases s.insts[m]? with _ | ⟨i, _ | a⟩ <;> rfl
variable {y : Run x.G} {r : Rime.Reply x.G}
instance exStep' {s} {c₅ n₅} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized 4) c' n'] [h'' : Ev E v m (sized 301) c'' n''] [h₁ : Ev E v s (state θ φ k) c₁ n₁]
    [h₂ : Ev E v y inst c₂ n₂] [h₃ : Ev E v r (sized φ.β) c₅ n₅] : Cost.Ex E δ J v (Keygen.step (T := x.T) x.U x.dl p i m s y r).run (maybe stepped')
      (.comp (step_made x).code (.pair (.pair (.pair c (.pair c' c'')) c₁) (.pair c₂ c₅)))
      (n + (n' + n'' + 1) + 1 + n₁ + 1 + (n₂ + n₅ + 1) + 1 + (stepP x).at φ + 1) :=
  Ex.from (((h.two (h'.two h'')).two h₁).two (h₂.two h₃)) fun _ ⟨_, _, e₀, ⟨_, S, e₁, ⟨P, _, e₂, g₀, I, M, e₃, g₁, g₂⟩, g₃⟩, _, _, e₄, g₄, g₅⟩ => by
    rw [e₀, e₁, e₂, e₃, e₄, g₄.1, g₅.1]; exact (step_made x).spec E φ θ δ J k p i m s y r P I M S g₀ g₁ g₂ g₃ g₄.2 (g₅.1 ▸ g₅.2)
instance exSpill' [h' : Ev E v i (sized 4) c' n'] [h'' : Ev E v m (sized 301) c'' n''] [h₂ : Ev E v y inst c₂ n₂] [h₃ : Ev E v r (sized φ.β) c₃ n₃] :
    Cost.Ex E δ J v (Keygen.spill i m y r).run (maybe message) (.comp (spill_made x).code (.pair (.pair c' c'') (.pair c₂ c₃)))
           (n' + n'' + 1 + (n₂ + n₃ + 1) + 1 + (spillP x).at φ + 1) :=
  Ex.from ((h'.two h'').two (h₂.two h₃)) fun _ ⟨_, _, e₀, ⟨I, M, e₃, g₁, g₂⟩, _, _, e₄, g₄, g₅⟩ => by
    rw [e₀, e₃, e₄, g₄.1, g₅.1]; exact (spill_made x).spec E φ θ δ J i m y r I M g₁ g₂ g₄.2 (g₅.1 ▸ g₅.2)
def serveStepP (x : Caps) : Price := Price.add { a := 1500, β := 2 } (Price.add (stepP x) (spillP x))
theorem serveStep_made (x : Caps) : Made 930000 fun c => Given x fun E φ θ δ J => ∀ j (r m : ℕ) (z : Rime.Reply x.G) s v t,
    (callPort θ φ).call (.step m z) (.inl v) → state θ φ j s t → j < 2 ^ 290 → Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.step m z) s)
      (both ((callPort θ φ).reply (.step m z)) (state θ φ (j + 1))) c ((serveStepP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j r m z s v t ⟨_, e, ⟨g₀, g₁⟩, _⟩ g₂ hj => ?_, ?_⟩
  · cases e; subst g₀
    have : Has (state θ φ j) s t := ⟨g₂⟩
    have : Has (sized φ.β) z (code z) := ⟨rfl, (le_pair (le_pair g₁).2).2⟩
    have stay {u c n} (h : Ev E u s (state θ φ j) c n) : Cost.Ex E δ J u (pure (none, s) : Mid x.T (Option (Message x.G) × _))
      (both (maybe message) (state θ φ (j + 1))) (.pair (.num 0) c) (1 + n + 1) := Ex.pure (h := evBoth evNone (h.as fun _ => state.next))
    change Cost.Ex E δ J (pair (pair (num 3) (pair (code m) (code z))) t) _ (both (maybe message) _) _ _
    rw [serve_step]
    apply Ex.mono (hr := fun _ _ => id)
    case h =>
      have h₀ : Has (sized φ.β) m (code m) := ⟨rfl, (le_pair (le_pair g₁).2).1⟩
      apply caseSome (r := named θ φ)
      · exact inferInstance
      · exact stay inferInstance
      intro p _; apply caseSome (r := both (sized 4) (maybe inst))
      · exact inferInstance
      · exact stay inferInstance
      intro y hy
      have : Has (sized 301) m (code m) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (by
        have := (List.getElem?_eq_some_iff.1 hy).1; have := g₂.1.2.2.2.1; omega))⟩
      clear h₀
      apply caseSome (r := inst)
      · exact inferInstance
      · exact stay inferInstance
      intro a _; apply andThen' (r := maybe stepped')
      · exact inferInstance
      intro o; apply andThen' (r := maybe message)
      · exact inferInstance
      intro t; exact Ex.pure (h := evBoth inferInstance (ev_after (y := y.a.2) hy g₂.1 Ev.want))
    unfold serveStepP; generalize stepP x = A, spillP x = B
    simp only [Price.add_at, Price.mk_at, Nat.reduceAdd, Nat.reduceMul, Nat.zero_mul, Nat.add_zero]
    simp (disch := omega) only [max_eq_left, max_eq_right]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
