import Sylvanite.Proof.Math.Final.Early
/-! The unforgeability game as a run followed by an honest judge. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α τ G σ : Type} {RG : G → Type}

/-- Handlers that agree on the calls of weight zero serve alike an adversary that makes no other call. -/
theorem Model.serve_congr_calls {w : G → ℕ} {h h' : ∀ q, σ → Comp Q R (RG q × σ)}
    (e : ∀ q, w q = 0 → h q = h' q) {A : M.Adv G RG α} (hA : Calls A w 0) (s : σ) :
    serve h A s = serve h' A s := by
  unfold Calls at hA
  induction A generalizing s with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hA.of_query
    have ih' := fun r s => ih r ((h2 r).mono (Nat.sub_le ..)) s
    cases q with
    | inl q => exact congrArg (Comp.query q) (funext fun r => ih' r s)
    | inr q =>
      show hon (h q s) >>= (fun o => serve h (k o.1) o.2) = hon (h' q s) >>= fun o => serve h' (k o.1) o.2
      rw [e q (Nat.le_zero.1 h1)]
      exact congrArg _ (funext fun o => ih' _ _)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (hA.of_sample b) s)

/-- A measure of the state that grows by at most the weight of each call. -/
theorem Model.serve_measure {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)
    {h : ∀ q, σ → Comp Q R (RG q × σ)} {w : G → ℕ} (μ : σ → ℕ)
    (hμ : ∀ q s, ∀ o ∈ ((h q s).eval H).support, μ o.2 ≤ μ s + w q) {A : M.Adv G RG α} {n}
    (hA : Calls A w n) (s : σ) :
    ∀ o ∈ ((M.at H e t₀).run (serve h A s)).support, μ o.2 ≤ μ s + n := by
  intro o ho
  rw [serve_eq_drive, at_run] at ho
  obtain ⟨o₁, h₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  rw [run_drive (M := M.at H e t₀)] at h₁
  obtain ⟨o₂, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₁
  refine Cost.run_measure (fun x : σ × τ => μ x.1) ?_ hA (s, t₀) o₂ h₂
  rintro (q | q) s o ho <;> obtain ⟨o₃, h₃, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact le_rfl
  · rw [at_hon'] at h₃
    obtain ⟨o₄, h₄, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h₃
    exact hμ _ _ o₄ h₄

namespace Scheme
variable (S : Scheme Q R Leak)

/-- All pairs pass the test under the key. -/
def passes (k : Option (S.SK × Bytes)) (t : Bytes) (l : List (Bytes × Bytes)) : Comp Q R Bool :=
  every (l.map fun io => k.elim (.pure false) fun k => Prod.snd <$> S.verify k.1 t io.1 io.2)

open Classical in
noncomputable def omuJudge (f : Forgery) (b : Book) (s : S.Servers) : Comp Q R Bool :=
  if S.OneMore b f then S.passes s.keys[f.1]?.join f.2.1 f.2.2 else .pure false

theorem serve_checks (i t) (l : List (Bytes × Bytes)) (s : S.Servers) :
    serve (M := M) S.servers (every (l.map fun io =>
      Prod.snd <$> call (RG := Srv.Ans Leak) (.check i t io.1 io.2))) s =
      (·, s) <$> hon (S.passes s.keys[i]?.join t l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [passes] at ih
    simp only [List.map_cons, every_cons, serve_bind, serve_map, serve_call, passes, servers, onKey]
    rcases h : s.keys[i]? with _ | _ | k <;> simp [h] at ih ⊢ <;> simp [ih] <;> rfl

theorem real_omu (A : M.Adv Srv (Srv.Ans Leak) Forgery) (s : S.Servers) :
    Prod.fst <$> serve S.servers (S.omu A) s =
      serve S.servers (wrap S.noted A {}) s >>= fun o => hon (S.omuJudge o.1.1 o.1.2 o.2) := by
  simp only [omu, serve_bind, map_bind]
  congr 1; funext o
  unfold omuJudge
  split_ifs
  · rw [serve_checks]; simp
  · rfl

/-- The handler `h` with the book kept beside it. -/
def withBook (h : ∀ q : Srv, S.Servers → Comp Q R (q.Ans Leak × S.Servers)) (q : Srv)
    (s : Book × S.Servers) : Comp Q R (q.Ans Leak × Book × S.Servers) :=
  (fun o => (o.1, S.note s.1 q o.1, o.2)) <$> h q s.2

theorem serve_withBook (h) (A : M.Adv Srv (Srv.Ans Leak) α) (b : Book) (s : S.Servers) :
    serve h (wrap S.noted A b) s =
      (fun o => ((o.1, o.2.1), o.2.2)) <$> serve (S.withBook h) A (b, s) :=
  serve_wrap_of _ _ _ (fun q s => by simp [noted, withBook]) A b s

theorem passes_none {H : ∀ q, R q} (t) {l : List (Bytes × Bytes)} (hl : l ≠ []) :
    (S.passes none t l).eval H true = 0 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [passes, every_cons]

end Scheme
end Sylvanite.Final
