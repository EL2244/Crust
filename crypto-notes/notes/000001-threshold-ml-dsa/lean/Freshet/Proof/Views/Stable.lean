import Freshet.Proof.Views.Trace
import Freshet.Proof.Views.NotarizeObl
/-! # Two locks: a binding whose points are in the table

When the points that a view's binding reads are in the table, a larger table gives the same binding
(`bindingVia_stable`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

theorem lookH_ext {T T' : PTab St} (hE : Extends T T') {p : Bytes} (h : T (.h p) ≠ none) : lookH T' p = lookH T p := by
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 h
  simp [lookH, hw, hE _ _ hw]

/-- **A binding whose points are in the table does not change as the table grows.** -/
theorem bindingVia_stable (a : Rho × Mat) (s : State St) (T : PTab St) (v : ℕ) (M : Bytes) (dig : Dig) (i : Fin St.N)
    (n : Fin St.L) (w1 : Vec 6 (ZMod 16)) (k : Key St) (P : Fin 4 → St.F → St.F → St.F) (α : Fin 2 → St.F) (salt : Core.Salt)
    (he : entOf s i v = some (n, w1)) (hk : s.keys (v / St.L) = some k) (hl : s.locks v = some P)
    (hm : T (.g (.mult dig)) = some α) (hs : T (.g (.salt dig (keyPoly (firstLock P α)))) = some salt)
    (h1 : T (.h (PK.of a k.t).encode) ≠ none)
    (h2 : T (.h (take 64 (lookH T (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ≠ none)
    (h3 : T (.h (take 64 (lookH T (take 64 (lookH T (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ++ w1Encode w1)) ≠ none)
    (h4 : T (.h (take 48 (lookH T (take 64 (lookH T (take 64 (lookH T (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ++
      w1Encode w1)))) ≠ none)
    (T' : PTab St) (hE : Extends T T') : bindingVia a s T' v M dig i = bindingVia a s T v M dig i := by
  have hk' : keyOf s T' v dig = keyOf s T v dig := by simp [keyOf, hl, hm, hE _ _ hm]
  have hkT : keyOf s T v dig = some (keyPoly (firstLock P α)) := by simp [keyOf, hl, hm]
  simp only [bindingVia, he, hk, hk', hkT, hs, hE _ _ hs, Option.map_some]
  rw [lookH_ext hE h1, lookH_ext hE h2, lookH_ext hE h3, lookH_ext hE h4]

/-- **What a notarize vote leaves.** Refused, it leaves the state and table; recorded, it leaves the vote, and the digest
and multipliers in the table. -/
theorem step_notarize_trace (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : State St) (T : PTab St)
    (y : ((Move.notarize (St := St) i v M).Reply × State St) × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (step St a (.notarize i v M) s) T).support) :
    (y.1.1 = none ∧ y.1.2 = s ∧ y.2 = T) ∨
    (∃ dig α chk P tab ent, y.1.1.isSome ∧ y.1.2 = addV1 i v (M, dig, chk) s ∧ s.locks v = some P ∧
      s.tabs i (v / St.L) = some (tab, ent) ∧ (entAt ent v).isSome ∧ i ∉ St.C ∧ St.view M = v ∧ s.v1 i v = none ∧
      y.2 (.g (.digest (List.ofFn tab ++ M))) = some dig ∧ y.2 (.g (.mult dig)) = some α) := by
  simp only [step] at hy
  split at hy
  · rename_i P tab ent hl ht
    split_ifs at hy with hc
    · obtain ⟨dig, hd, -, -, hy⟩ := ro_call_seq _ hy
      obtain ⟨α, hα, -, -, hy⟩ := ro_call_seq _ hy
      obtain ⟨tags, -, hy⟩ := ro_skip_seq _ hy
      obtain ⟨chk, -, -, -, hy⟩ := ro_call_seq _ hy
      rw [mem_lawWith_pure] at hy
      subst hy
      exact Or.inr ⟨dig, α, chk, P, tab, ent, rfl, rfl, hl, ht, hc.2.2.2, hc.1, hc.2.1, hc.2.2.1, hd, hα⟩
    · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [mem_lawWith_pure] at hy; subst hy; exact Or.inl ⟨rfl, rfl, rfl⟩

/-- **What the early reads leave**: the salt at the salt point, and the four points of `H` that the binding reads. -/
theorem touch_trace (a : Rho × Mat) (s1 : State St) (i : Fin St.N) (v : ℕ) (M : Bytes) (dig : Dig) (T1 : PTab St)
    {β : Type} (r : β) (y : β × PTab St)
    (hy : y ∈ (lawWith (ro Point.law) (touch a s1 i v M dig >>= fun _ => pure r) T1).support) :
    y.1 = r ∧ Extends T1 y.2 ∧ ∀ P k tab ent n w1 α, s1.locks v = some P → s1.keys (v / St.L) = some k →
      s1.tabs i (v / St.L) = some (tab, ent) → entAt ent v = some (n, w1) → T1 (.g (.mult dig)) = some α →
      ∃ salt, y.2 (.g (.salt dig (keyPoly (firstLock P α)))) = some salt ∧ y.2 (.h (PK.of a k.t).encode) ≠ none ∧
        y.2 (.h (take 64 (lookH y.2 (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ≠ none ∧
        y.2 (.h (take 64 (lookH y.2 (take 64 (lookH y.2 (PK.of a k.t).encode) ++ Core.formatted salt (St.body M))) ++
          w1Encode w1)) ≠ none ∧
        y.2 (.h (take 48 (lookH y.2 (take 64 (lookH y.2 (take 64 (lookH y.2 (PK.of a k.t).encode) ++
          Core.formatted salt (St.body M))) ++ w1Encode w1)))) ≠ none := by
  have hE := ro_extends Point.law _ T1 y hy
  simp only [touch] at hy
  split at hy
  · rename_i P k w0 w1 hl hk he
    obtain ⟨α', hα', hα0, -, hy⟩ := ro_call_seq _ hy
    obtain ⟨salt, hsalt, -, -, hy⟩ := ro_call_seq _ hy
    simp only [digest, LawfulMonad.bind_assoc] at hy
    obtain ⟨h1, hh1, -, -, hy⟩ := ro_call_seq _ hy
    obtain ⟨h2, hh2, -, -, hy⟩ := ro_call_seq _ hy
    simp only [LawfulMonad.pure_bind, challengeOf, LawfulMonad.bind_assoc] at hy
    obtain ⟨h3, hh3, -, -, hy⟩ := ro_call_seq _ hy
    obtain ⟨h4, hh4, -, -, hy⟩ := ro_call_seq _ hy
    simp only [LawfulMonad.pure_bind] at hy
    rw [mem_lawWith_pure] at hy
    refine ⟨by rw [hy], hE, fun P' k' tab ent n w1' α hl' hk' ht he' hm => ?_⟩
    rw [hl'] at hl; cases hl
    rw [hk'] at hk; cases hk
    rw [ht] at he; simp only [Option.bind_some, he'] at he; cases he
    have hα : α = α' := hα0 α hm
    subst hα
    have e1 : lookH y.2 (PK.of a k.t).encode = h1 := by simp [lookH, hh1]
    have e2 : lookH y.2 (take 64 h1 ++ Core.formatted salt (St.body M)) = h2 := by simp [lookH, hh2]
    have e3 : lookH y.2 (take 64 h2 ++ w1Encode w1) = h3 := by simp [lookH, hh3]
    refine ⟨salt, hsalt, by simp [hh1], ?_, ?_, ?_⟩
    · rw [e1]; simp [hh2]
    · rw [e1, e2]; simp [hh3]
    · rw [e1, e2, e3]; simp [hh4]
  · simp only [LawfulMonad.pure_bind] at hy
    rw [mem_lawWith_pure] at hy
    refine ⟨by rw [hy], hE, fun P k tab ent n w1 α hl hk ht he hm => ?_⟩
    rename_i hno
    exfalso; exact hno P k n w1 hl hk (by rw [ht]; simp [he])
end Freshet.Views
