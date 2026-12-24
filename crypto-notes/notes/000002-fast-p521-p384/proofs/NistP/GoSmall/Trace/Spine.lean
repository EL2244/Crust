import NistP.GoSmall.Trace.Meaning
import NistP.GoSmall.Check.TraceSecret
/-! # Runs that are not refused make the same calls -/
namespace NistP.GoSmall.Trace
variable {p : ℕ} {I : Impl p}

/-- The calls that a run makes, in their order and with their arguments. -/
def path (Φ : Call → St I → Option (St I)) : Tree → St I → List Call
  | .more, _ => []
  | .ret a _, _ => a
  | .fork a h y n, s => a ++ ((a.foldlM (step Φ) s).map fun t => if I.truth (t.env h) then path Φ y t else path Φ n t).getD []

/-- The calls on the side of each fork that does not refuse.  They are read off the tree alone. -/
def Tree.spine : List String → Tree → List Call
  | f :: r, .fork a _ y n => a ++ if f == "!" then y.spine r else n.spine r
  | _, .ret a _ => a
  | _, _ => []

/-- What a refusal returns: nil, and no data. -/
def Refusal (v : List Arg) : Prop := .items 0 ∈ v ∧ ∀ h, .dat h ∉ v

theorem refuses_refusal {L T} {t : Tree} (r : t.refuses L T) {Φ : Call → St I → Option (St I)} {s v s'} (e : eval Φ t s = some (v, s')) : Refusal v := by
  cases t with
  | more => cases e
  | fork => simp [Tree.refuses] at r
  | ret b w =>
    simp only [eval, Option.map_eq_some_iff, Prod.mk.injEq] at e
    obtain ⟨_, -, rfl, -⟩ := e
    simp only [Tree.refuses, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at r
    exact ⟨r.1.1, fun h m => by simpa using r.1.2 _ m⟩

/-- STATUS: under `discreet`, every run that ends without a refusal makes the calls of the spine, whatever the secrets, the memory and the primitives are. -/
theorem discreet_path {L secrets forks} {t : Tree} (g : t.discreet L secrets forks) {Φ : Call → St I → Option (St I)} {s v s'}
    (e : eval Φ t s = some (v, s')) (k : ¬ Refusal v) : path Φ t s = t.spine forks := by
  unfold Tree.discreet at g
  generalize (⟨.of secrets, 0⟩ : Secrets) = T at g
  induction t generalizing T forks s with
  | more => cases e
  | ret a w => cases forks <;> rfl
  | fork a h y n iy in' =>
    cases forks with
    | nil => simp [Tree.guards] at g
    | cons f r =>
      simp only [eval, Option.bind_eq_some_iff] at e
      obtain ⟨u, eu, e⟩ := e
      simp only [Tree.guards, Option.any_eq_true, Bool.and_eq_true] at g
      obtain ⟨T', -, -, g⟩ := g
      simp only [path, Tree.spine, eu, Option.map_some, Option.getD_some]
      congr 1
      by_cases c : (f == "!") = true <;> by_cases b : I.truth (u.env h) = true <;>
        simp only [c, b, if_true, if_false, Bool.and_eq_true, Bool.false_eq_true] at e g ⊢
      · exact iy e _ g.2
      · exact absurd (refuses_refusal g.1 e) k
      · exact absurd (refuses_refusal g.1 e) k
      · exact in' e _ g.2

/-- The calls below the side no of every fork. -/
def Tree.noes : Tree → List Call
  | .fork a _ _ n => a ++ n.noes
  | .ret a _ => a
  | .more => []

/-- STATUS: the same under `steady`, where a refusal returns nil first. -/
theorem steady_path {forks} {t : Tree} (g : t.steady forks) {Φ : Call → St I → Option (St I)} {s v s'}
    (e : eval Φ t s = some (v, s')) (k : v.head? ≠ some (.items 0)) : path Φ t s = t.noes := by
  induction forks generalizing t s with
  | nil => cases t <;> simp_all [Tree.steady, path, Tree.noes]
  | cons f r ih =>
    unfold Tree.steady at g
    split at g
    · simp_all
    · rename_i f' r' a h b w n e1
      cases e1
      simp only [eval, Option.bind_eq_some_iff] at e
      obtain ⟨u, eu, e⟩ := e
      simp only [Bool.and_eq_true] at g
      simp only [path, Tree.noes, eu, Option.map_some, Option.getD_some]
      congr 1
      by_cases b : I.truth (u.env h) = true <;> simp only [b, if_true, if_false, Bool.false_eq_true] at e ⊢
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨_, -, rfl, -⟩ := e
        exact absurd rfl k
      · exact ih g.1.2 e
    · cases g

/-- The calls of a run that keeps draw number j. -/
def Tree.drawn : ℕ → Tree → List Call
  | 0, .fork a _ _ (.fork b _ _ (.ret d _)) => a ++ (b ++ d)
  | j + 1, .fork a _ t _ => a ++ t.drawn j
  | _, _ => []

/-- STATUS: under `draws`, the calls of a run that returns data follow from the number of draws. -/
theorem draws_path {n} {t : Tree} (g : t.draws n) {Φ : Call → St I → Option (St I)} {s v s' x}
    (e : eval Φ t s = some (v, s')) (k : .dat x ∈ v) : ∃ j < n, path Φ t s = t.drawn j := by
  induction n generalizing t s with
  | zero => cases t <;> simp_all [Tree.draws, eval]
  | succ n ih =>
    unfold Tree.draws at g
    split at g
    · simp_all
    · rename_i n' a h y b k' c w d w' e1
      cases e1
      simp only [eval, Option.bind_eq_some_iff] at e
      obtain ⟨u, eu, e⟩ := e
      simp only [Bool.and_eq_true] at g
      by_cases q : I.truth (u.env h) = true <;> simp only [q, if_true, if_false, Bool.false_eq_true] at e
      · obtain ⟨j, lt, p⟩ := ih g.2 e
        exact ⟨j + 1, by omega, by simp [path, Tree.drawn, eu, q, p]⟩
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨u', eu', e⟩ := e
        by_cases q' : I.truth (u'.env k') = true <;> simp only [q', if_true, if_false, Bool.false_eq_true, Option.map_eq_some_iff, Prod.mk.injEq] at e
        · obtain ⟨_, -, rfl, -⟩ := e
          simpa using List.all_eq_true.1 g.1.2 _ k
        · exact ⟨0, by omega, by simp [path, Tree.drawn, eu, q, eu', q']⟩
    · cases g

/-- A tree that forks on a bit of a secret and returns data on both sides is refused, under any list of forks. -/
theorem leak_refused (L forks a h x y) : ¬ (Tree.fork a h (.ret [] [.dat x]) (.ret [] [.dat y])).discreet L [0] forks ∧
    ¬ (Tree.fork a h (.ret [] [.dat x]) (.ret [] [.dat y])).steady forks := by
  cases forks <;> simp [Tree.discreet, Tree.guards, Tree.refuses, Tree.steady]

end NistP.GoSmall.Trace
