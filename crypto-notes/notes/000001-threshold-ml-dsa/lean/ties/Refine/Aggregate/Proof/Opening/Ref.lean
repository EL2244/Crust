import Refine.Aggregate.Proof.Rounds.WordsWords
open Aggregate.Iop.WordReading Aggregate.Reader

namespace Refine.Aggregate.Opening
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

noncomputable def points : Act (Fin 5 → E2 × E2) := do
  let pt ← pull (Decode.points e2 5)
  need (Distinct pt)
  pure pt

noncomputable def foldRound : ℕ → St E2 5 → Act (St E2 5)
  | 0, st => Ref.folds 0 st
  | c + 1, st => do
    let m ← recv (four e2)
    let d ← Ref.ground (powG 4) (((Decode.elem e2).pair (Decode.elem e2)).pair (Decode.points e2 5))
    need (d.1.1 ≠ 1 ∧ Distinct d.2)
    let hv ← recv (Decode.points e2 5)
    let η ← Ref.ground (powG 1) (Decode.pi 5 (Decode.elem e2))
    pure (St.merge { st.fold (c + 1) m d.1.1 d.1.2 d.2 with hv := hv } η)

noncomputable def folds : ℕ → St E2 5 → Act (St E2 5)
  | 0, st => pure st
  | c + 1, st => foldRound c st >>= folds c

theorem folds_succ : ∀ (c : ℕ) (st : St E2 5), folds (c + 1) st = Ref.folds c st
  | 0, st => by simp only [folds, foldRound]; exact bind_pure _
  | c + 1, st => by
    rw [folds, foldRound, Ref.folds]
    simp only [bind_assoc, pure_bind, folds_succ c]

noncomputable def queries (gq t depth c : ℕ) :
    Act ((Fin t → Fin (2 ^ depth)) × (Fin 5 → E2) × (Fin c → E2)) :=
  Ref.ground gq ((Decode.rows t depth).pair ((Decode.pi 5 (Decode.elem e2)).pair (Decode.pi c (Decode.elem e2))))

noncomputable def inner (cols i n : ℕ) (lv : Lv) (root : Dig) (st : St E2 5) : Act (Dig × St E2 5) := do
  let ro ← recv (quad.pair (reads e2 lv.k))
  let pt ← Ref.points
  let hv ← recv (Decode.points e2 5)
  let d ← queries lv.gq lv.t (n + lv.rate) lv.t
  let rows ← (distinct d.1).mapM (Ref.nextRow cols i lv.k)
  climb (treeOf i) (n + lv.rate) rows root
  let s := (st.merge d.2.1).close n lv.k (pt0 ro.2)
  pure (ro.1, { s with
    claim := s.claim + ∑ h, d.2.2 h * (above n lv.k (pt0 ro.2) (cm (d.1 h)) + ∑ j ∈ range (2 ^ lv.k),
      cj lv.k st.cf (cm (d.1 h)) j * rowAt cols i ((rows.lookup (d.1 h).val).getD []) j)
    out := s.out ++ List.ofFn fun h => (n, d.2.2 h, cm (d.1 h))
    pt := pt
    hv := hv })

noncomputable def last (cols i n : ℕ) (lv : Lv) (root : Dig) (st : St E2 5) : Act ((ℕ → E2) × St E2 5) := do
  let Go ← recv ((WordReading.map (list e2 (2 ^ n)) pt0).pair (WordReading.map (reads e2 lv.k) pt0))
  let d ← queries lv.gq lv.t (n + lv.rate) 0
  let rows ← (distinct d.1).mapM (Ref.lastRow cols n lv.k Go.1 Go.2 st.cf)
  climb (treeOf i) (n + lv.rate) rows root
  pure (Go.1, (st.merge d.2.1).close n lv.k Go.2)

noncomputable def levels (cols : ℕ) : ℕ → ℕ → List Lv → Dig → St E2 5 → Act ((ℕ → E2) × St E2 5)
  | _, _, [], _, _ => refuse
  | i, before, [lv], root, st => folds lv.k st >>= last cols i (before - lv.k) lv root
  | i, before, lv :: lv' :: more, root, st => do
    let st ← folds lv.k st
    let x ← inner cols i (before - lv.k) lv root st
    levels cols (i + 1) (before - lv.k) (lv' :: more) x.1 x.2

noncomputable def finals : ℕ → St E2 5 → Act (St E2 5)
  | 0, st => pure st
  | i + 1, st => do
    let (m, r) ← Ref.round (two e2) 2
    finals i { st with claim := m.1 + r * (st.claim + m.2 + r * m.2), ro := r :: st.ro }

noncomputable def rounds (cols mu : ℕ) (lvs : List Lv) (root : Dig) (st : St E2 5) : Act ((ℕ → E2) × St E2 5) := do
  let x ← levels cols 0 mu lvs root st
  let st ← finals (lastVars mu lvs) x.2
  pure (x.1, st)

theorem final_eq (om0 : (ℕ → E2) → E2) (n : ℕ) (G : ℕ → E2) :
    ∀ (i : ℕ) (st : St E2 5), Ref.final om0 n G i st = finals i st >>= Ref.final om0 n G 0
  | 0, st => by rw [finals, pure_bind]
  | i + 1, st => by
    rw [Ref.final, finals, bind_assoc]
    exact congrArg _ (funext fun x => final_eq om0 n G i _)

theorem queries_zero (gq t depth : ℕ) :
    Ref.ground gq (Ref.lastDraws t depth) = queries gq t depth 0 >>= fun d => pure (d.1, d.2.1) := by
  have h : draws gq (Decode.word.pair (Ref.lastDraws t depth)) = draws gq (Decode.word.pair ((Decode.rows t depth).pair
      ((Decode.pi 5 (Decode.elem e2)).pair (Decode.pi 0 (Decode.elem e2))))) >>= fun x => pure (x.1, x.2.1, x.2.2.1) := by
    unfold draws
    refine Eq.trans ?_ (bind_assoc (m := Act) _ _ _).symm
    refine congrArg _ (funext fun _ => funext fun tx => ?_)
    refine Eq.trans ?_ (Act.bind_apply _ _ _).symm
    beta_reduce
    by_cases hw : (Decode.word.pair (Ref.lastDraws t depth)).w ≤ 102
    · rw [dif_pos hw, dif_pos (by exact hw)]
      rfl
    · rw [dif_neg hw, dif_neg (by exact hw)]
      rfl
  simp only [queries, Ref.ground, h, bind_assoc, pure_bind]

theorem levels_eq (cols : ℕ) (om0 : (ℕ → E2) → E2) : ∀ (lvs : List Lv) (i before : ℕ) (root : Dig) (st : St E2 5),
    (∀ lv ∈ lvs, 1 ≤ lv.k) → Ref.levels cols om0 i before lvs root st = levels cols i before lvs root st >>= fun x =>
      Ref.final om0 (lastVars before lvs) x.1 (lastVars before lvs) x.2
  | [], _, _, _, _, _ => by rw [Ref.levels, levels, refuse_bind]
  | [lv], i, before, root, st, h => by
    obtain ⟨c, hc⟩ : ∃ c, lv.k = c + 1 := ⟨lv.k - 1, by have := h lv (by simp); omega⟩
    have : folds lv.k st = Ref.folds (lv.k - 1) st := by rw [hc, folds_succ]; rfl
    rw [Ref.levels, levels, Ref.lastLevel, this]
    simp only [last, queries_zero, bind_assoc, pure_bind, lastVars, List.foldl]
  | lv :: lv' :: more, i, before, root, st, h => by
    obtain ⟨c, hc⟩ : ∃ c, lv.k = c + 1 := ⟨lv.k - 1, by have := h lv (by simp); omega⟩
    have : folds lv.k st = Ref.folds (lv.k - 1) st := by rw [hc, folds_succ]; rfl
    rw [Ref.levels, levels, Ref.nextLevel, this]
    simp only [inner, queries, Ref.nextDraws, bind_assoc, pure_bind,
      levels_eq cols om0 (lv' :: more) _ _ _ _ fun l hl => h l (List.mem_cons_of_mem _ hl)]
    rfl

theorem rounds_eq (cols mu : ℕ) (om0 : (ℕ → E2) → E2) (lvs : List Lv) (root : Dig) (st : St E2 5)
    (h : ∀ lv ∈ lvs, 1 ≤ lv.k) : Ref.levels cols om0 0 mu lvs root st =
      rounds cols mu lvs root st >>= fun x => Ref.final om0 (lastVars mu lvs) x.1 0 x.2 := by
  rw [levels_eq _ _ _ _ _ _ _ h, rounds]
  simp only [bind_assoc, pure_bind]
  exact congrArg _ (funext fun x => final_eq _ _ _ _ _)

end Refine.Aggregate.Opening
