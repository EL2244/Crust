import Rime.Counted.Proof.Upper.LateBase
import Rime.Counted.Proof.Upper.ServeBase
import Rime.Counted.Proof.Upper.Start
import Rime.Counted.Witness.Proof.Code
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

def begun (i : Party x.G) (s : Keygen.Up x.T) (mine : Prop) (e : Option FirstEntry) : Keygen.Up x.T :=
  { s with insts := s.insts ++ [(i, e.map (.one 0 0))], firsts := s.firsts ++ [(i, e.getD ⟨0, 0, []⟩)]
           mine := if mine then some s.insts.length else s.mine }
def begin (r : ℕ) (i : Party x.G) (s : Keygen.Up x.T) (p : Description x.G) : Mid x.T (Option (Message x.G) × Keygen.Up x.T) :=
  if Honest i ∧ s.insts.length < x.G.W.qRun ∧ (i = x.G.W.h → starts s < x.G.W.qG) then
    (fun e => (e.map .one, begun i s (i = x.G.W.h ∧ starts s = r) e)) <$>
      (Keygen.start (G := x.G) (T := x.T) x.U p i s.insts.length (decide (i = x.G.W.h ∧ starts s = r))).run
  else pure (none, s)
section
omit U L
variable {t : Keygen.Up x.T} {mine : Prop} {e : Option FirstEntry}
theorem begin_eq (r : ℕ) : serve (G := x.G) (T := x.T) x.U x.dl r (.start i) t = t.params.elim (pure (none, t)) (begin r i t) := by
  unfold serve begin begun starts; dsimp only
  rcases t.params with _ | p
  · rfl
  · by_cases h : i = x.G.W.h
    · subst h; simp only [Option.elim]
    · simp only [h, false_and, false_imp_iff, Option.elim]
theorem at_snoc (l : List α) (y : α) : (fun n => (l ++ [y])[n]?) = Function.update (fun n : ℕ => l[n]?) l.length (some y) := funext fun n => by
  rcases lt_trichotomy n l.length with h | rfl | h
  · rw [Function.update_of_ne h.ne, List.getElem?_append_left h]
  · simp
  · rw [Function.update_of_ne h.ne', List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le]
theorem first_snoc (l : List α) (y : α) : firstAt (l ++ [y]) = if firstAt l y = none then Function.update (firstAt l) y (some l.length) else firstAt l :=
  funext fun z => by
    unfold firstAt
    by_cases h : z ∈ l
    · have : (l ++ [y]).idxOf z = l.idxOf z := List.idxOf_append_of_mem h
      by_cases g : y ∈ l
      · simp [h, g, this]
      · have : z ≠ y := fun e => g (e ▸ h)
        simp [*]
    · by_cases g : z = y
      · subst g; simp [h, List.idxOf_append_of_notMem h]
      · by_cases g' : y ∈ l <;> simp [h, g, g']
theorem starts_pos : 0 < starts t ↔ ∃ n : ℕ, t.insts[n]?.map (·.1) = some x.G.W.h := by
  simp only [starts, List.countP_pos_iff, List.mem_iff_getElem?, decide_eq_true_eq, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, ⟨n, h⟩, g⟩ => ⟨n, a, h, g⟩, fun ⟨n, a, h, g⟩ => ⟨a, ⟨n, h⟩, g⟩⟩
theorem other_begun : (mine ∧ 0 < starts t ∨ ¬ mine ∧ (Other t ∨ i = x.G.W.h ∧ ¬ t.mine = some t.insts.length)) ↔ Other (begun i t mine e) := by
  have k (n : ℕ) : (begun i t mine e).insts[n]? = _ := congrFun (at_snoc t.insts _) n
  have z : t.insts[t.insts.length]? = none := by simp
  unfold Other; simp only [k, starts_pos]
  by_cases h : mine <;> simp only [begun, h, if_true, if_false, true_and, false_and, not_true, not_false_iff, or_false, false_or]
  · refine ⟨fun ⟨n, g⟩ => ?_, fun ⟨n, g, g'⟩ => ⟨n, by rwa [Function.update_of_ne fun e => g' (by rw [e])] at g⟩⟩
    have : n ≠ t.insts.length := fun e => by simp [e] at g
    exact ⟨n, by rwa [Function.update_of_ne this], fun e => this (Option.some.inj e).symm⟩
  · refine ⟨?_, fun ⟨n, g, g'⟩ => ?_⟩
    · rintro (⟨n, g, g'⟩ | ⟨g, g'⟩)
      · exact ⟨n, by rwa [Function.update_of_ne fun e => by simp [e] at g], g'⟩
      · exact ⟨_, by simp [g], g'⟩
    · by_cases e : n = t.insts.length
      · subst e; exact .inr ⟨by simpa using g, g'⟩
      · exact .inl ⟨n, by rwa [Function.update_of_ne e] at g, g'⟩
theorem begun_parts : upParts (begun i t mine e) = (t.params, t.insts.length + 1, (if i = x.G.W.h then starts t + 1 else starts t),
    (mine ∧ 0 < starts t ∨ ¬ mine ∧ (Other t ∨ i = x.G.W.h ∧ ¬ t.mine = some t.insts.length)),
    Function.update (instAt t) t.insts.length (some (i, e.map (.one 0 0))), firstAt (t.firsts ++ [(i, e.getD ⟨0, 0, []⟩)]),
    (if mine then some t.insts.length else t.mine), (upParts t).2.2.2.2.2.2.2) := by
  simp only [upParts, Prod.mk.injEq]
  refine ⟨rfl, by simp [begun], ?_, propext other_begun.symm, at_snoc t.insts _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [starts, begun, List.countP_append, List.countP_singleton]; split_ifs <;> simp_all
end
instance (priority := 1200) evNoOne : Ev E v (⟨0, 0, []⟩ : FirstEntry) one (Protocol.fixed (⟨0, 0, []⟩ : FirstEntry) 775) 775 :=
  ev_fixed (by change (code ((0 : Key), (0 : Dig), ([] : List Dig))).size ≤ _; simp only [pair_size, dig_size, key_size]; decide) ⟨rfl, Nat.zero_le _⟩
omit U L in
theorem keepAs {y : α} (f : α → β) {r r'} (h : Ev E v y r c n) (h' : ∀ z : _root_.Cost.Held r, Ev E (pair v z.w) (f z.a) r' c' n') :
    Ev E v (f y) r' (.comp c' (.pair .id c)) (1 + n + 1 + n' + 1) := h.keep fun u g => h' ⟨y, u, g⟩
def begunP (x : Caps) : Price := { a := 15700 }
theorem begun_made (x : Caps) : Made 2290 fun c => Given x fun E φ θ _ _ => ∀ j (i : Party x.G) (s : Keygen.Up x.T) mine e t u w o
    [Has (sized 4) i t] [Has (state θ φ j) s u] [Has (sized 2) mine w] [Has (maybe one) e o], j < 2 ^ 290 →
    Ev E (pair (pair t u) (pair w o)) (begun i s mine e) (state θ φ (j + 1)) c ((begunP x).at φ) := by
  apply Exists.intro; refine ⟨fun E φ L θ δ J U j i s mine e t u w o _ hs _ _ hj => ?_, ?_⟩
  · obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := hs.out.1
    have ks : starts s ≤ s.insts.length := List.countP_le_length
    apply Ev.le
    · apply Ev.as (r := upOf θ φ (j + 1)) (e := upParts (begun i s mine e)) (hr := fun _ g =>
        ⟨⟨k₁, k₂, by simp [begun, k₃], by simp only [begun, List.length_append, List.length_singleton]; omega, k₅.trans (Nat.le_succ _)⟩, g⟩)
      rw [begun_parts, first_snoc, k₃]
      exact evBoth (into _) (evBoth (count_le Ev.wantCode (by omega)) (evBoth (count_le Ev.wantCode (by split_ifs <;> omega))
        (evBoth Ev.want (evBoth (into _) (evBoth
          (keepAs (fun y => if firstAt s.firsts y = none then @Function.update _ _ (fun a b => propDecidable (a = b)) (firstAt s.firsts) y
            (some s.insts.length) else firstAt s.firsts)
            (codePair (h := party4 Ev.wantCode) (h' := sizedOne (h := Ev.want))) fun _ => into _)
          (evBoth (into _) (Ev.as (e := (upParts s).2.2.2.2.2.2.2) inferInstance fun _ g => ⟨g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.mono (by omega)⟩)))))))
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [begunP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance exStart' {mine : Bool} [h : Ev E v p (named θ φ) c n] [h' : Ev E v i (sized a) c' n'] [h₁ : Ev E v m (sized 301) c₁ n₁]
    [h₂ : Ev E v mine (sized 2) c₂ n₂] : _root_.Cost.Ex E δ J v (Keygen.start (T := x.T) x.U p i m mine).run (maybe one)
      (.comp (start_made x).code (.pair (.pair c c') (.pair c₁ c₂))) (n + n' + 1 + (n₁ + n₂ + 1) + 1 + (startP x).at φ + 1) :=
  Ex.from ((h.two (party4 h')).two (h₁.two h₂)) fun _ ⟨_, _, e₀, ⟨t, u, e₁, g₁, g₂⟩, w, o, e₂, g₃, g₄⟩ => e₀ ▸ e₁ ▸ e₂ ▸
    have := Has.mk g₁; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄
    (start_made x).spec E φ θ δ J p i m mine t u w o
include U in
theorem ev_begun {s : Keygen.Up x.T} {mine e} (hj : k < 2 ^ 290) [h : Ev E v i (sized a) c n] [h' : Ev E v s (state θ φ k) c' n']
    [h₁ : Ev E v mine (sized 2) c₁ n₁] [h₂ : Ev E v e (maybe one) c₂ n₂] : Ev E v (begun i s mine e) (state θ φ (k + 1))
      (.comp (begun_made x).code (.pair (.pair c c') (.pair c₁ c₂))) (n + n' + 1 + (n₁ + n₂ + 1) + 1 + ((begunP x).at φ) + 1) :=
  ((h.two h').two (h₁.two h₂)).comp fun _ ⟨_, _, e₀, ⟨t, u, e₁, g₁, g₂⟩, w, o, e₂, g₃, g₄⟩ => e₀ ▸ e₁ ▸ e₂ ▸
    have : Has (sized 4) i t := ⟨g₁.1, g₁.1 ▸ Snug.out (E := E) i⟩; have := Has.mk g₂; have := Has.mk g₃; have := Has.mk g₄
    (begun_made x).spec E φ θ 0 J k i s mine e t u w o hj
def beginP (x : Caps) : Price := { a := 41600 + 5170 * hold x, β := 1, call := 7 + 4 * hold x, long := 1, bit := 9680 + 2150 * hold x, op := 6 + 4 * hold x }
theorem serveStart_made (x : Caps) (r : ℕ) : Made 16100 fun c => r < x.W.qG → Given x fun E φ θ δ J => ∀ j (i : Party x.G) v (s : Keygen.Up x.T) t,
    (callPort θ φ).call (.start i) (.inl v) → state θ φ j s t → j < 2 ^ 290 →
    _root_.Cost.Ex E δ J (pair v t) (serve (G := x.G) (T := x.T) x.U x.dl r (.start i) s) (both ((callPort θ φ).reply (.start i)) (state θ φ (j + 1))) c ((beginP x).at φ) := by
  apply Exists.intro; refine ⟨fun hr E φ L θ δ J U j i v s t hv hs hj => ?_, ?_⟩
  · obtain rfl : v = _ := held_call hv
    have : Has (state θ φ j) s t := ⟨hs⟩
    have : Has (sized 4) i (code i) := ⟨rfl, Snug.out (E := E) i⟩
    have hr' : ∀ v, Ev E v r (sized 257) (cst 256 r) 257 := fun _ => ev_cap (by have := L.caps; omega)
    change _root_.Cost.Ex E δ J (pair (pair (num 2) (code i)) t) _ _ _ _
    rw [begin_eq]
    apply Ex.mono (r := both (maybe message) (state θ φ (j + 1)))
    · apply Ex.caseOption (fun o => o.elim (pure (none, s)) (begin r i s))
      · exact inferInstance
      · exact Ex.pure (h := evBoth evNone (Ev.as inferInstance fun _ => state.next))
      intro p; change _root_.Cost.Ex _ _ _ _ (begin r i s p.a) _ _ _; unfold begin
      apply exCase (P := Honest i ∧ s.insts.length < x.G.W.qRun ∧ (i = x.G.W.h → starts s < x.G.W.qG))
      · exact inferInstance
      · intro g; rw [if_pos g]
        exact mapP inferInstance fun z => evBoth (into _) (ev_begun (J := J) hj)
      · intro g; rw [if_neg g]
        exact Ex.pure (h := evBoth evNone (Ev.as inferInstance fun _ => state.next))
    · exact fun _ _ h => h
    · rcases hold_cases x with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp only [beginP, startP, begunP, Price.add_at, Price.times_at, h, wd_eq, imageSteps, blockSteps] <;>
        exact paid₀ (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Upper
