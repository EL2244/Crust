import NistP.Machine.Strict.StepSound
/-! # Runs of the checker against runs of the plain and of the watched machine -/
namespace Isa.Strict
open Isa.Core X86
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Marks -/

theorem foldl_set_getD' {α} (f : Nat → α) (o : Nat) (d : α) : ∀ (n : Nat) (a : Array α) (q : Nat),
    ((List.range n).foldl (fun a j => a.set! (o + j) (f j)) a).getD q d =
      if o ≤ q ∧ q < o + n ∧ q < a.size then f (q - o) else a.getD q d
  | 0, a, q => by simp; intro h1 h2; omega
  | n + 1, a, q => by
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [getD_set!, foldl_set_size, foldl_set_getD' f o d n a q]
    by_cases e : o + n = q
    · subst e; by_cases h : o + n < a.size <;> simp [h]
    · by_cases h2 : o ≤ q ∧ q < o + n ∧ q < a.size
      · simp [e, h2, show o ≤ q ∧ q < o + (n + 1) ∧ q < a.size by omega]
      · simp [e, h2, show ¬ (o ≤ q ∧ q < o + (n + 1) ∧ q < a.size) by omega]

theorem getD_in {α} (a : Array α) (i : Nat) (d d' : α) (h : i < a.size) : a.getD i d = a.getD i d' := by
  simp [Array.getD, h]

/-- A mark set on bytes that were not marked leaves the other marks as they are. -/
theorem markAll_keep {ms : Array (Array Nat)} {i o size v : Nat} (hz : allZero ms i o size = true) (i' o' : Nat)
    (h : (ms.getD i' #[]).getD o' 0 ≠ 0) : ((markAll ms i o size v).getD i' #[]).getD o' 0 = (ms.getD i' #[]).getD o' 0 := by
  unfold markAll
  rw [getD_modify]
  split
  · rename_i hi
    obtain ⟨rfl, -⟩ := hi
    rw [foldl_set_getD' (fun _ => v)]
    by_cases hr : o ≤ o' ∧ o' < o + size ∧ o' < (ms.getD i #[]).size
    · rw [if_pos hr]
      exfalso
      unfold allZero at hz
      have := List.all_eq_true.1 hz (o' - o) (List.mem_range.2 (by omega))
      simp only [beq_iff_eq] at this
      rw [show o + (o' - o) = o' by omega] at this
      apply h
      have hlt : o' < (ms.getD i #[]).size := hr.2.2
      rw [getD_in _ _ 0 1 hlt]; exact this
    · rw [if_neg hr]
  · rfl

/-- What one access does to the marks. -/
theorem access_marks {C : Cfg} {S : St} {sp : Nat} {ins : Instr} {acc : Option Access} {ld : Array V} {stk' : Array Cell}
    {marks' : Array (Array Nat)} {wrote' : Bool} {low' : Nat} (h : access C S sp ins acc = some (ld, stk', marks', wrote', low')) :
    (∀ i o, (S.marks.getD i #[]).getD o 0 ≠ 0 → (marks'.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0) ∧
    (S.wrote = true → wrote' = true ∧
      ∀ i a o, C.g.args[i]? = some a → a.out = false → (marks'.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0) ∧
    (C.once = false → marks' = S.marks) ∧
    ((∀ i o, (S.marks.getD i #[]).getD o 0 ≤ S.t) → ∀ i o, (marks'.getD i #[]).getD o 0 ≤ S.t + 1) := by
  have keep : (∀ i o, (S.marks.getD i #[]).getD o 0 ≤ S.t) → ∀ i o, (S.marks.getD i #[]).getD o 0 ≤ S.t + 1 :=
    fun h i o => Nat.le_succ_of_le (h i o)
  cases acc with
  | none =>
    simp only [access, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl, -⟩ := h
    exact ⟨fun _ _ _ => rfl, fun hw => ⟨hw, fun _ _ _ _ _ => rfl⟩, fun _ => rfl, keep⟩
  | some x =>
    simp only [access] at h
    split at h
    · rename_i o _
      unfold accStk at h
      by_cases hc : o.toNat + x.size ≤ (if x.store.isEmpty then C.g.stack + 8 else C.g.stack) ∧ o.toNat < C.g.stack + 8 ∧
          redLine sp ≤ o.toNat ∧ (0 < x.size → o.toNat < C.g.stack → S.low ≤ o.toNat + pageSize)
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, rfl, -⟩ := h
        exact ⟨fun _ _ _ => rfl, fun hw => ⟨hw, fun _ _ _ _ _ => rfl⟩, fun _ => rfl, keep⟩
      · rw [if_neg hc] at h; cases h
    · rename_i j o _
      unfold accDat at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl, -⟩ := h
          exact ⟨fun _ _ _ => rfl, fun hw => ⟨hw, fun _ _ _ _ _ => rfl⟩, fun _ => rfl, keep⟩
        · cases h
      · cases h
    · rename_i i o _
      unfold accArg at h
      cases ha : C.g.args[i]? with
      | none => rw [ha] at h; cases h
      | some a =>
        rw [ha] at h
        simp only at h
        by_cases hc : o.toNat + x.size ≤ a.size ∧ 0 < x.size
        · rw [if_pos hc] at h
          by_cases hon : C.once = false
          · rw [if_pos hon] at h
            by_cases hc2 : (storesV C S x (if x.load then sames x.size else #[])).all (!·.isJunk) = true ∧ (x.store ≠ [] → a.out = true)
            · rw [if_pos hc2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl, rfl, -⟩ := h
              exact ⟨fun _ _ _ => rfl, fun hw => ⟨hw, fun _ _ _ _ _ => rfl⟩, fun _ => rfl, keep⟩
            · rw [if_neg hc2] at h; cases h
          · rw [if_neg hon] at h
            by_cases hout : a.out = true
            · rw [if_pos hout] at h
              by_cases hc3 : x.store ≠ [] ∧ x.load = false ∧ (storesV C S x #[]).all (!·.isJunk) = true ∧
                  allZero S.marks i o.toNat x.size = true
              · rw [if_pos hc3] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl, rfl, -⟩ := h
                refine ⟨fun i' o' h' => markAll_keep hc3.2.2.2 i' o' h', fun _ => ⟨rfl, fun i' a' o' ha' hin => ?_⟩,
                  fun h => absurd h hon, fun h => markAll_le (fun i o => Nat.le_succ_of_le (h i o)) _ _ _ _ (by omega)⟩
                unfold markAll
                rw [getD_modify]
                split
                · rename_i hi; obtain ⟨rfl, -⟩ := hi; rw [ha] at ha'; cases ha'; rw [hout] at hin; cases hin
                · rfl
              · rw [if_neg hc3] at h; cases h
            · rw [if_neg hout] at h
              by_cases hc4 : x.store = [] ∧ x.load = true ∧ S.wrote = false ∧ allZero S.marks i o.toNat x.size = true
              · rw [if_pos hc4] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl, rfl, -⟩ := h
                exact ⟨fun i' o' h' => markAll_keep hc4.2.2.2 i' o' h', fun hw => (by rw [hc4.2.2.1] at hw; cases hw),
                  fun h => absurd h hon, fun h => markAll_le (fun i o => Nat.le_succ_of_le (h i o)) _ _ _ _ (by omega)⟩
              · rw [if_neg hc4] at h; cases h
        · rw [if_neg hc] at h; cases h
    · cases h


theorem step_marks {C : Cfg} {S S' : St} (h : step C S = some S') :
    S'.t = S.t + 1 ∧
    (∀ i o, (S.marks.getD i #[]).getD o 0 ≠ 0 → (S'.marks.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0) ∧
    (S.wrote = true → S'.wrote = true ∧
      ∀ i a o, C.g.args[i]? = some a → a.out = false → (S'.marks.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0) ∧
    (C.once = false → S'.marks = S.marks) ∧
    ((∀ i o, (S.marks.getD i #[]).getD o 0 ≤ S.t) → ∀ i o, (S'.marks.getD i #[]).getD o 0 ≤ S'.t) := by
  obtain ⟨i, μ, sp, r, -, -, -, -, -, -, hcore, haft⟩ := step_spec h
  obtain ⟨ld, regs1, hacc, -⟩ := stepCore_spec hcore
  obtain ⟨-, -, a3, a4, a5, -⟩ := after_spec haft
  have := access_marks hacc
  rw [a4, a5, a3]
  exact ⟨rfl, this.1, this.2.1, this.2.2.1, this.2.2.2⟩

/-- Steps of the checker, without the test for the end. -/
def iter (C : Cfg) : Nat → St → Option St
  | 0, S => some S
  | n + 1, S => (step C S).bind (iter C n)

theorem iter_add (C : Cfg) : ∀ (a b : Nat) (S X Y : St), iter C a S = some X → iter C b X = some Y → iter C (a + b) S = some Y
  | 0, b, S, X, Y, h1, h2 => by simp only [iter, Option.some.injEq] at h1; subst h1; simpa using h2
  | a + 1, b, S, X, Y, h1, h2 => by
    simp only [iter, Option.bind_eq_some_iff] at h1
    obtain ⟨S1, e1, e2⟩ := h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [iter, Option.bind_eq_some_iff]
    exact ⟨S1, e1, iter_add C a b S1 X Y e2 h2⟩

/-- The check reaches marks T from S. -/
def Fut (C : Cfg) (T : Array (Array Nat)) (S : St) : Prop := ∃ m Sf, iter C m S = some Sf ∧ Sf.marks = T

theorem Fut.step {C : Cfg} {T : Array (Array Nat)} {S S1 : St} (h : step C S = some S1) {m : Nat} {Sf : St}
    (hm : iter C m S1 = some Sf) (hT : Sf.marks = T) : Fut C T S :=
  ⟨m + 1, Sf, by simp only [iter, h, Option.bind_some]; exact hm, hT⟩

theorem fut_marks {C : Cfg} {T : Array (Array Nat)} : ∀ {m : Nat} {S Sf : St}, iter C m S = some Sf → Sf.marks = T →
    ∀ i o, (S.marks.getD i #[]).getD o 0 ≠ 0 → (T.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0
  | 0, S, Sf, h, hT, i, o, _ => by simp only [iter, Option.some.injEq] at h; subst h; rw [hT]
  | m + 1, S, Sf, h, hT, i, o, hn => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    have k := (step_marks e1).2.1 i o hn
    rw [fut_marks e2 hT i o (by rw [k]; exact hn), k]

theorem fut_frozen {C : Cfg} {T : Array (Array Nat)} : ∀ {m : Nat} {S Sf : St}, iter C m S = some Sf → Sf.marks = T →
    S.wrote = true → ∀ i a o, C.g.args[i]? = some a → a.out = false → (T.getD i #[]).getD o 0 = (S.marks.getD i #[]).getD o 0
  | 0, S, Sf, h, hT, _, i, a, o, _, _ => by simp only [iter, Option.some.injEq] at h; subst h; rw [hT]
  | m + 1, S, Sf, h, hT, hw, i, a, o, ha, hin => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    obtain ⟨w1, k⟩ := (step_marks e1).2.2.1 hw
    rw [fut_frozen e2 hT w1 i a o ha hin, k i a o ha hin]

theorem fut_once {C : Cfg} {T : Array (Array Nat)} (hon : C.once = false) : ∀ {m : Nat} {S Sf : St}, iter C m S = some Sf →
    Sf.marks = T → S.marks = T
  | 0, S, Sf, h, hT => by simp only [iter, Option.some.injEq] at h; subst h; exact hT
  | m + 1, S, Sf, h, hT => by
    simp only [iter, Option.bind_eq_some_iff] at h
    obtain ⟨S1, e1, e2⟩ := h
    rw [← (step_marks e1).2.2.2.1 hon]; exact fut_once hon e2 hT

theorem mark_le {R : Run} {k : Nat} (h : ∀ i a o, R.g.args[i]? = some a → a.out = false → (R.T.getD i #[]).getD o 0 ≤ k)
    (y : W) : R.mark y ≤ k := by
  unfold Run.mark
  split
  · rename_i e he
    have hp := List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp
    exact h _ _ _ hm hp.1
  · exact Nat.zero_le _


/-! ## Runs -/

theorem sim {R : Run} {C : Cfg} (RO : R.Ok) (FC : Fits C R) (K : C.Ok R.X) :
    ∀ (k : Nat) (S Sk : St) (P H : State) (w : Watch) (u : Nat → Loc → W) (P' : State) (tr : List Event),
      Inv R C S P H w → iter C k S = some Sk → Fut C R.T Sk → Isa.Core.run R.env k u P = some (P', tr) →
      ∃ H' w', watched R.env R.p R.g R.s.reg k u (fun j => R.a (S.t + j)) H w = some (H', tr, w') ∧ Inv R C Sk P' H' w'
  | 0, S, Sk, P, H, w, u, P', tr, I, hi, _, hr => by
    simp only [iter, Option.some.injEq] at hi; subst hi
    simp only [Isa.Core.run, Option.some.injEq, Prod.mk.injEq] at hr; obtain ⟨rfl, rfl⟩ := hr
    exact ⟨H, w, rfl, I⟩
  | k + 1, S, Sk, P, H, w, u, P', tr, I, hi, hF, hr => by
    simp only [iter, Option.bind_eq_some_iff] at hi
    obtain ⟨S1, e1, e2⟩ := hi
    cases hps : Isa.Core.step R.env (u 0) P with
    | none => simp only [Isa.Core.run, hps] at hr; cases hr
    | some q =>
      obtain ⟨P1, e⟩ := q
      cases hrs : Isa.Core.run R.env k (fun t => u (t + 1)) P1 with
      | none => simp only [Isa.Core.run, hps, hrs] at hr; cases hr
      | some q2 =>
        obtain ⟨P'', es⟩ := q2
        simp only [Isa.Core.run, hps, hrs, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨m, Sf, hm, hT⟩ := hF
        have hmf : iter C (k + m) S1 = some Sf := iter_add C k m S1 Sk Sf e2 hm
        have hT1 := fut_marks hmf hT
        have hmk : S1.wrote = true → S.wrote = false → ∀ y, R.mark y ≤ S.t + 1 := by
          intro hw _
          apply mark_le
          intro i a o ha hin
          rw [fut_frozen hmf hT hw i a o (by rw [FC.g]; exact ha) hin]
          have := (step_marks e1).2.2.2.2 I.mle i o
          rw [(step_marks e1).1] at this; exact this
        obtain ⟨H1, w1, hw1, I1⟩ := step_sound RO FC K I e1 hT1 hmk hps
        obtain ⟨H', w', hw', I'⟩ := sim RO FC K k S1 Sk P1 H1 w1 (fun t => u (t + 1)) P'' es I1 e2 ⟨m, Sf, hm, hT⟩ hrs
        refine ⟨H', w', ?_, I'⟩
        have ha : (fun t => R.a (S.t + (t + 1))) = (fun j => R.a (S1.t + j)) := by
          funext t; rw [(step_marks e1).1]; congr 1; omega
        simp only [watched, Nat.add_zero, hw1]
        rw [ha, hw']

end Isa.Strict
