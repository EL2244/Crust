import NistP.GoSmall.Seam.All
import NistP.GoSmall.Seam.Ends
import NistP.GoSmall.Trace.Files.P384Words.Verify
import NistP.GoSmall.Trace.Files.P521Trios.Verify
import NistP.GoSmall.Trace.Files.P521Trios.VerifyDER
/-! # The entries that `Runs` and `Ends` choose are functions of the package, and their runs end -/
namespace NistP.GoSmall.Seam
set_option exponentiation.threshold 600
open Isa Words Trace Trace.Link Trace.Ssa Classical

section
variable {p : ℕ} {I : Impl p} {P : Linked} {Φ Ψ : Call → St I → Option (St I)}

/-- The calls l, made from s on, come to the call k in the state σ. -/
inductive Comes (Φ : Call → St I → Option (St I)) (k : Call) (σ : St I) : List Call → St I → Prop
  | here {l} : Comes Φ k σ (k :: l) σ
  | next {c l s t} : Trace.step Φ s c = some t → Comes Φ k σ l t → Comes Φ k σ (c :: l) s

theorem step_mono (le : ∀ c s t, Ψ c s = some t → Φ c s = some t) {s c t} (e : Trace.step Ψ s c = some t) : Trace.step Φ s c = some t := by
  unfold Trace.step at *; split at e <;> first | exact le _ _ _ e | exact e

theorem fold_mono (le : ∀ c s t, Ψ c s = some t → Φ c s = some t) : ∀ {l : List Call} {s t}, l.foldlM (Trace.step Ψ) s = some t → l.foldlM (Trace.step Φ) s = some t
  | [], _, _, e => e
  | _ :: _, _, _, e => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    exact e.imp fun _ x => ⟨step_mono le x.1, fold_mono le x.2⟩

theorem run_mono (le : ∀ c s t, Ψ c s = some t → Φ c s = some t) {s σ l v τ} (r : Run P Ψ s σ l v τ) : Run P Φ s σ l v τ := by
  induction r with
  | go e _ ih => exact .go e ih
  | ask e a _ ih => exact .ask e (fold_mono le a) ih
  | ret e a => exact .ret e (fold_mono le a)

theorem run_fold {s σ l v τ} (r : Run P Φ s σ l v τ) : l.foldlM (Trace.step Φ) σ = some τ := by
  induction r with
  | go _ _ ih => exact ih
  | ask _ a _ ih => rw [List.foldlM_append, a]; exact ih
  | ret _ a => exact a

theorem blocked (le : ∀ c s t, Ψ c s = some t → Φ c s = some t) {k σ l s} (c : Comes Φ k σ l s) (prim : k.kind = .prim) (n : Ψ k σ = none) {τ} : l.foldlM (Trace.step Ψ) s ≠ some τ := by
  induction c with
  | here => simp [List.foldlM_cons, Trace.step, prim, n]
  | next e _ ih =>
    intro x
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at x
    obtain ⟨u, a, b⟩ := x
    cases (step_mono le a).symm.trans e
    exact ih b
end

variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool} {T : Target}

/-- STATUS: no entry is idle: at each call of the run that is neither an operator, nor built in, nor assumed, `Executes` refuses a function that gives no result. -/
theorem Ends.real {files D main keep out inputs ι Q} (H : Ends h lanes T files D main keep out inputs ι Q) :
    ∃ (L : List Call) (E : Call → (ℕ → Data) → Entry), files.Makes F main L ∧ (∃ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), ∀ c ∈ L, Really T Φ c D E) ∧
      ∀ Φ : Call → St (impl h lanes) → Option (St (impl h lanes)), (∀ c ∈ L, Really T Φ c D E) → ∀ s : St (impl h lanes), s.Kept keep → (∀ i ∈ inputs, (impl h lanes).is (s.env i) (ι i)) →
        ∃ l vs τ r, Run (link F.prims files.whole files.package) Φ (start files.package ("main_" ++ main)) s l vs τ ∧ List.Forall₂ τ.Has vs r ∧ Q r ∧
          ∀ k σ, Comes Φ k σ l s → k.kind = .prim → ¬ isPlain F lanes k → ¬ isAssumed k → ¬ Executes T (fun _ _ => none) k σ (E k σ.env) := by
  obtain ⟨L, E, m, w, H⟩ := H
  refine ⟨L, E, m, w, fun Φ a s kept ins => ?_⟩
  obtain ⟨l, vs, τ, r, x, -, -, y, z⟩ := H Φ a s kept ins
  refine ⟨l, vs, τ, r, x, y, z, fun k σ cm prim np na idle => ?_⟩
  let Ψ : Call → St (impl h lanes) → Option (St (impl h lanes)) := fun c t => if c = k ∧ t = σ then none else Φ c t
  have le (c s t) (e : Ψ c s = some t) : Φ c s = some t := by
    simp only [Ψ] at e; split at e; exacts [(nomatch e), e]
  have b (c) (hc : c ∈ L) : Really T Ψ c D E := by
    by_cases q : c = k
    · replace q := q.symm
      subst q
      have := a k hc
      rw [Really, ite_eq_right np, ite_eq_right na] at this ⊢
      intro t
      show Executes T (fun _ _ => Ψ k t) k t _
      by_cases u : t = σ
      · subst u; rw [show Ψ k t = none by simp [Ψ]]; exact idle
      · rw [show Ψ k t = Φ k t by simp [Ψ, u]]; exact this t
    · show Really T (fun _ => Ψ c) c D E
      rw [show Ψ c = Φ c from funext fun t => by simp [Ψ, q]]; exact a c hc
  obtain ⟨l', vs', τ', -, x', -⟩ := H Ψ b s kept ins
  cases (x.unique (run_mono le x')).1
  exact blocked le cm prim (by simp [Ψ]) (run_fold x')

/-- STATUS: such an entry is a function of the package that takes the arguments, and in every layout its run ends and changes nothing else. -/
theorem entered {k} {s : St (impl h lanes)} {e : Entry} (n : ¬ Executes T (fun _ _ => none) k s e) :
    e.package ∈ T.packages ∧ e.decl ∈ e.package.funcs ∧ ∃ p gs r, F.prims.lookup k.name = some p ∧ bind F.name e.package e.decl e.static p k = some (gs, r) ∧
      (e.decl.body = .none → e.code ∈ T.texts ∧ ¬ RunsCode T (fun _ _ => none) k s e gs) ∧
      (e.decl.body ≠ .none → ∀ X m L, Serving T e.package X → e.program.Loaded m → Laid s.mem s.env gs (held m) L →
        (∀ i g, gs[i]? = some g → g.pointer → m.ok ⟨(L.object i).1, L.low i, L.high i, (L.object i).2⟩ (g.bytes s.env) g.unit ∧ (!g.data || g.back.isSome → m.opened (L.object i).1) ∧
          ∀ n ∈ g.length s.env, L.high i = (L.object i).2 + g.off + g.unit * n) →
        ∃ v m', Edge.Ran e.program X (key e.decl.name e.static []) (passed s.env gs L) m v m' ∧ ∀ b < m.size, ∀ o, Own s.env gs L (b, o) ∨ m'.cell b o = m.cell b o) := by
  unfold Executes at n
  simp only [Classical.not_imp, not_forall] at n
  obtain ⟨a, b, p, gs, r, c, d, -, n⟩ := n
  refine ⟨a, b, p, gs, r, c, d, fun q => ?_, fun q X m L s1 s2 s3 s4 => ?_⟩
  · rw [ite_eq_left q] at n; exact ⟨by_contra fun x => n fun y => absurd y x, fun x => n fun _ _ => x⟩
  · rw [ite_eq_right q] at n
    by_contra x
    exact n ⟨X, m, L, s1, s2, s3, s4, fun v m' y z => absurd ⟨v, m', y, z⟩ x⟩

variable {files : Ssa.Source} {R : ℕ} {U : Use} (w : OnMemory h lanes T files) (e : R = 2 ^ (64 * F.words))
include w e
theorem verifies (k : Trace.Verifies C R files F U) : By.Verifies (Ends h lanes T files) C R U := by
  subst e; exact fun _ a _ _ _ b c d f g i j l => ends h lanes T (w _ _ _ _ _ _ _ _ (k _ a _ _ _ b c d f g i j l))
theorem verifiesDER (k : Trace.VerifiesDER C R files F U) : By.VerifiesDER (Ends h lanes T files) C R U := by
  subst e; exact fun _ a _ _ _ b c d f g i j l => ends h lanes T (w _ _ _ _ _ _ _ _ (k _ a _ _ _ b c d f g i j l))
omit w e

/-- STATUS: the checks of signatures, as runs on memory. -/
theorem verify_onMemory (arm b) : By.Verifies (Ends P384Words.pair false (target arm b) P384Words.files) P384 (2 ^ 384) P384Words.publicUse ∧
    By.Verifies (Ends P521Trios.pair true (arm64 b) P521Trios.files) P521 (2 ^ 576) P521Trios.publicUse ∧
    By.VerifiesDER (Ends P521Trios.pair true (arm64 b) P521Trios.files) P521 (2 ^ 576) P521Trios.publicUse :=
  ⟨verifies (P384Words.onMemory arm b _ (.head _)) rfl P384Words.verify, verifies (P521Trios.onMemory b _ (.head _)) rfl P521Trios.verify,
    verifiesDER (P521Trios.onMemory b _ (.head _)) rfl P521Trios.verifyDER⟩

end NistP.GoSmall.Seam
