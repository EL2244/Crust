import RobustTables.Proof.Coded.Yields

/-! # Private tables: drawn whole, and under other names -/
noncomputable section
namespace RobustTables.Coded
open Common Function Classical
open Adaptive.Records (Scheme)
open scoped ENNReal

section Held
variable {Q Z α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The program with private oracles that start from the table `T`. -/
def held (c : Prog (Q ⊕ Z) (Two R V) α) (T : Tab V) : Prog Q R α := Prod.fst <$> c.serve (keeps ν) T
theorem held_ret (a : α) (T) : held (R := R) ν (.ret a) T = .ret a := rfl
theorem held_draw {γ : Type} (l : PMF γ) (k : γ → Prog (Q ⊕ Z) (Two R V) α) (T) : held ν (.draw l k) T = .draw l fun b => held ν (k b) T := rfl
theorem held_left (x : Q) (k : R x → Prog (Q ⊕ Z) (Two R V) α) (T) : held ν (.ask (.inl x) k) T = .ask x fun v => held ν (k v) T := rfl
theorem held_some {z : Z} (k : V z → Prog (Q ⊕ Z) (Two R V) α) {T : Tab V} {v} (h : T z = some v) : held ν (.ask (.inr z) k) T = held ν (k v) T := by
  rw [held, Prog.serve, keeps, h]; rfl
theorem held_none {z : Z} (k : V z → Prog (Q ⊕ Z) (Two R V) α) {T : Tab V} (h : T z = none) :
    held ν (.ask (.inr z) k) T = .draw (ν z) fun v => held ν (k v) (update T z (some v)) := by
  rw [held, Prog.serve, keeps, h]; rfl
end Held

section Whole
variable {Q S α σ : Type} {R : Q → Type} {U : S → Type} [Fintype S] [∀ s, Fintype (U s)] [∀ s, Nonempty (U s)]
theorem mean_update (c : S) (g : ((s : S) → U s) → ℝ≥0∞) :
    mean (unif ((s : S) → U s)) g = mean (unif (U c)) fun v => mean (unif ((s : S) → U s)) fun O => g (update O c v) := by
  let e : Equiv.Perm (U c × ((s : S) → U s)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
/-- The table in place of the second family of calls. -/
def fromTable (O : (s : S) → U s) : (z : Q ⊕ S) → Prog Q R (Two R U z) | .inl z => call z | .inr s => pure (O s)
theorem held_whole (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ S) (Two R U) α) (T : Tab U) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (held (fun s => unif (U s)) P T) s) φ =
      mean (unif ((s : S) → U s)) fun O => mean (lawWith h (P.via (fromTable fun c => (T c).getD (O c))) s) φ := by
  induction P generalizing T s with
  | ret a => simp [held_ret, Prog.via, lawWith]
  | draw l k ih =>
    simp only [held_draw, Prog.via, lawWith, mean_bind, ih]
    exact mean_comm _ _ _
  | ask x k ih =>
    rcases x with x | c
    · have e (O) : (Prog.ask (R := Two R U) (.inl x) k).via (fromTable O) = .ask x fun r => (k r).via (fromTable O) := rfl
      simp only [held_left, e, lawWith, mean_bind, ih]
      exact mean_comm _ _ _
    · have e (O) : (Prog.ask (R := Two R U) (.inr c) k).via (fromTable O) = (k (O c)).via (fromTable O) := rfl
      rcases hT : T c with _ | v
      · rw [held_none _ _ hT, mean_update c]
        simp only [lawWith, mean_bind, ih, e]
        refine congrArg _ (funext fun v => congrArg _ (funext fun O => ?_))
        have : (fun x => (update T c (some v) x).getD (O x)) = fun x => (T x).getD (update O c v x) := by
          funext x; by_cases hx : x = c
          · subst hx; simp [hT]
          · simp [hx]
        simp only [this, hT, Option.getD_none, update_self]
      · rw [held_some _ _ hT, ih]
        simp only [e, hT, Option.getD_some]
end Whole

theorem eager : Eager := fun Q S α R U _ _ _ P σ h s => ext_mean fun φ => by
  rw [mean_lawWith_sample_seq]
  refine (held_whole h P (fun _ => none) s φ).trans (congrArg _ (funext fun O => ?_))
  congr 3

section Names
variable {Q Z Z' α σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z' → Z}
  (m : (z : Z') → V (e z) → V' z)
/-- The table under the other names. -/
def seen (T : Tab V) : Tab V' := fun z => (T (e z)).map (m z)
theorem seen_update (inj : Injective e) (T : Tab V) (z : Z') (v : V (e z)) : seen m (update T (e z) (some v)) = update (seen m T) z (some (m z v)) := by
  funext y
  by_cases hy : y = z
  · subst hy; simp [seen]
  · rw [update_of_ne hy, seen, update_of_ne (inj.ne hy)]; rfl
/-- The calls under the other names. -/
def named (e : Z' → Z) (m : (z : Z') → V (e z) → V' z) : (z : Q ⊕ Z') → Prog (Q ⊕ Z) (Two R V) (Two R V' z)
  | .inl z => call (R := Two R V) (.inl z) | .inr z => m z <$> call (R := Two R V) (.inr (e z))
theorem held_named (inj : Injective e) (law : ∀ z, (ν (e z)).map (m z) = ν' z) (h : (x : Q) → σ → PMF (R x × σ)) (P : Prog (Q ⊕ Z') (Two R V') α)
    (T : Tab V) (s : σ) : lawWith h (held ν' P (seen m T)) s = lawWith h (held ν (P.via (named e m)) T) s := by
  induction P generalizing T s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T s)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg (h x s).bind (funext fun r => ih r.1 T r.2)
    · have d : (Prog.ask (R := Two R V') (.inr z) k).via (named e m) = .ask (.inr (e z)) fun v => (k (m z v)).via (named e m) := rfl
      rw [d]
      rcases hT : T (e z) with _ | v
      · rw [held_none _ _ hT, held_none _ _ (show seen m T z = none by rw [seen, hT]; rfl), ← law]
        show (PMF.map _ _).bind _ = PMF.bind _ _
        rw [PMF.bind_map]
        exact congrArg _ (funext fun v => (congrArg (fun U => lawWith h (held ν' (k (m z v)) U) s) (seen_update m inj T z v).symm).trans (ih _ _ s))
      · rw [held_some _ _ hT, held_some _ _ (show seen m T z = some (m z v) by rw [seen, hT]; rfl)]
        exact ih _ T s
theorem random_named (inj : Injective e) (law : ∀ z, (ν (e z)).map (m z) = ν' z) (z : Z') (T : Tab V) :
    ((Env.random ν).answer (e z) T).map (fun r => (m z r.1, seen m r.2)) = (Env.random ν').answer z (seen m T) := by
  rcases hT : T (e z) with _ | v
  · have h' : seen m T z = none := by rw [seen, hT]; rfl
    simp only [Env.random, hT, h', ← law, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => by simp only [Function.comp, seen_update m inj])
  · have h' : seen m T z = some (m z v) := by rw [seen, hT]; rfl
    simp only [Env.random, hT, h', PMF.pure_map]
end Names

theorem renames : Renames := fun Q Z Z' α R V V' ν ν' e m inj law P σ h s => by
  refine (held_named m inj law h P (fun _ => none) s).trans ?_
  unfold aside held
  congr 4

section Beside
variable {Γ : Scheme} {n : ℕ} (logs : Prop)
/-- The law of an answer of the service for signatures. -/
def answered : (x : Γ.Call n) → Γ.Book n → PMF (x.Reply × Γ.Book n)
  | .keys, b => .pure (fun j => (b.key j).1, b)
  | .sign j m, b => (Γ.sign (b.key j).2 m).map (·, { b with signed := (j, m) :: b.signed })
  | .check j m s, b => .pure (Γ.checks (b.key j).1 m s ∧ ¬ (logs ∧ b.Forged j m s), b)
  | .show j, b => .pure ((b.key j).2, { b with shown := insert j b.shown })
/-- The service calls nothing below. -/
theorem serve_still {G τ : Type} {RG : G → Type} (g : (y : G) → τ → PMF (RG y × τ)) (x : Γ.Call n) (b : Γ.Book n) (t : τ) :
    lawWith g (Scheme.serve logs x b) t = (answered logs x b).map (·, t) := by
  cases x with
  | sign j m =>
    simp only [Scheme.serve, Scheme.serveBy, answered, lawWith_map, lawWith_sample, PMF.map_comp]
    rfl
  | _ => rw [answered, PMF.pure_map]; rfl
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- Random oracles as a host on tables. -/
def oracle (z : Z) (T : Tab V) : PMF (V z × Tab V) := (Env.random ν).answer z T
/-- Random oracles beside the service. -/
def jointHost : (x : Z ⊕ Γ.Call n) → Γ.Book n × Tab V → PMF (Two V (Scheme.Call.Reply Γ n) x × Γ.Book n × Tab V)
  | .inl y, u => (oracle ν y u.2).map fun r => (r.1, u.1, r.2)
  | .inr x, u => (answered logs x u.1).map fun r => (r.1, r.2, u.2)
theorem beside_law {α : Type} (P : Prog (Z ⊕ Γ.Call n) (Two V (Scheme.Call.Reply Γ n)) α) :
    (Γ.beside n logs (Env.random ν)).law P = (Γ.start n).bind fun b => (lawWith (jointHost logs ν) P (b, fun _ => none)).map Prod.fst := by
  have e : (Γ.beside n logs (Env.random ν)).answer = jointHost logs ν := by
    funext x u
    rcases x with y | x
    · rfl
    · exact (congrArg (PMF.map _) (serve_still logs (oracle ν) x u.1 u.2)).trans (PMF.map_comp ..)
  have s : (Γ.beside n logs (Env.random ν)).start = (Γ.start n).map fun b => ((b, fun _ => none) : Γ.Book n × Tab V) :=
    congrArg (Γ.start n).bind (funext fun b => PMF.pure_map _ _)
  rw [Env.law, e, s]
  exact PMF.bind_map ..
end Beside

theorem renamesBeside : RenamesBeside := fun Z Z' V V' ν ν' e m inj law Γ n logs α P => by
  rw [beside_law, beside_law]
  refine congrArg _ (funext fun b => ?_)
  rw [lawWith_via]
  refine (congrArg (PMF.map Prod.fst) (lawWith_abs (h' := jointHost logs ν') (fun u : Γ.Book n × Tab V => (u.1, seen m u.2)) (fun x u => ?_) P
    (b, fun _ => none)).symm).trans (PMF.map_comp ..)
  rcases x with z | y
  · have := random_named m inj law z u.2
    rw [lawWith_map, lawWith_call, jointHost, jointHost, oracle, oracle, ← this]
    simp only [PMF.map_comp]
    exact PMF.map_comp ..
  · rw [lawWith_call, jointHost, jointHost, PMF.map_comp]
    rfl

end RobustTables.Coded
