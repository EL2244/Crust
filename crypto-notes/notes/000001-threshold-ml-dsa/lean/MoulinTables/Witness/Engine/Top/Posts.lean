import MoulinTables.Witness.Engine.Top.World

/-! # Beside the host of a stage, the calls of honest code are steps of the engine on one table -/
noncomputable section
namespace MoulinTables.Top
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness Opened
open Keyed.Proof (Inv Going dressed IsFix stepped_engine)
variable {G : Setting} [G.Chosen] {V : Build G} {X : G.Profile} {τ run g val κ} (Z : Stage V X τ run g val κ) (P : G.Program) {α β γ δ : Type}

/-- The state of the host, and the state of the engine on the table of values. All runs hold the program `P`. -/
def Rel (u : Z.σ) (y : G.Real) : Prop := ∃ x, (Inv X x ∧ x.known.isSome) ∧ u = Z.at' x ∧
  y = dressed x (values g val P).table (some fun _ => (values g val P).table) ∧ ∀ i n L, Going (x.runs i n) L → L.req.prog = P
/-- Each end of the first program beside the host has a twin among the ends of the second beside the engine. -/
def Sims (R : α → β → Prop) (m : V.Game α) (m' : Prog G.Call (Call.Ans G) β) : Prop := ∀ u y, Rel Z P u y → ∀ r ∈ (lawWith Z.host m u).support,
  ∃ r' ∈ (lawWith (fun c y => fixed (typed g) (engine X c y)) m' y).support, R r.1 r'.1 ∧ Rel Z P r.2 r'.2
variable {Z P}
theorem rel_first : Rel Z P (Z.at' { Real.first Z.idle with known := some fun _ => Z.idle })
    { Real.first (values g val P).table with known := some fun _ => (values g val P).table } :=
  ⟨_, ⟨(Inv.first Z.idle).dressed Z.idle fun _ => rfl, rfl⟩, rfl, rfl, fun _ _ _ h => by rcases h with h | h <;> cases h⟩
namespace Sims
variable {R : α → β → Prop} {R' : γ → δ → Prop}
theorem pure {a b} (h : R a b) : Sims Z P R (pure a) (pure b) := fun u y i r hr => by
  obtain rfl := mem_lawWith_pure.1 hr
  exact ⟨(b, y), mem_lawWith_pure.2 rfl, h, i⟩
theorem bind {m m'} {f : α → V.Game γ} {f' : β → Prog G.Call (Call.Ans G) δ} (h : Sims Z P R m m') (k : ∀ a b, R a b → Sims Z P R' (f a) (f' b)) :
    Sims Z P R' (m >>= f) (m' >>= f') := fun u y i r hr => by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x', hx', a, b⟩ := h u y i x hx
  obtain ⟨r', hr', c⟩ := k _ _ a _ _ b r hr
  exact ⟨r', mem_lawWith_seq.2 ⟨x', hx', hr'⟩, c⟩
theorem map {m m'} {f : α → γ} {f' : β → δ} (h : Sims Z P R m m') (k : ∀ a b, R a b → R' (f a) (f' b)) : Sims Z P R' (f <$> m) (f' <$> m') :=
  h.bind fun a b e => pure (k a b e)
theorem forM {ι : Type} {f : ι → V.Game Unit} {f' : ι → Prog G.Call (Call.Ans G) Unit} (h : ∀ i, Sims Z P Eq (f i) (f' i)) (l : List ι) :
    Sims Z P Eq (l.forM f) (l.forM f') := by
  induction l with
  | nil => exact pure rfl
  | cons i l ih => exact (h i).bind fun _ _ _ => ih
/-- A program that leaves the host as it is. -/
theorem still {m : V.Game α} {a : α} (h : ∀ x, lawWith Z.host m (Z.at' x) = .pure (a, Z.at' x)) {f : α → V.Game γ} {m'} (k : Sims Z P R' (f a) m') :
    Sims Z P R' (m >>= f) m' := fun u y i r hr => by
  obtain ⟨x, -, e, -⟩ := id i
  rw [lawWith_seq, e, h, PMF.pure_bind, ← e] at hr
  exact k u y i r hr
theorem call (hP : P.Shape X) (plain : V.I = ⟨fun _ _ _ _ => [], fun _ _ _ _ e => e⟩) (c : G.Call) (hc : ¬ IsFix c) (peek : ∀ i n l, c ≠ .peek i n l)
    (start : ∀ i x priv, c = .start i x priv → ∀ y, X.parse x = some y → y.prog = P) : Sims Z P Eq (raise V c) (call c) := by
  rintro _ _ ⟨x, hx, rfl, rfl, runs⟩ r hr
  rw [Z.acts c x hx, PMF.mem_support_map_iff] at hr
  obtain ⟨r, hr, rfl⟩ := hr
  have A := acts_of (I := V.I) g val hP Z.beside (H := parties' X V.I g val Z.beside) id id (fun _ => rfl) fun c x _ => (PMF.map_id _).symm
  obtain ⟨_, k, rfl⟩ := A.keep c x ⟨x, hx, rfl⟩ r hr
  have s := A.sim c x ⟨x, hx, rfl⟩ hc (fun Q e => by
    cases c
    case start i z priv =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
      exact start _ _ _ rfl y hy
    case peek => exact absurd rfl (peek _ _ _)
    case join i n _ _ | reply i n _ _ | verdict i n _ =>
      simp only [Call.program] at e
      split at e
      · rename_i L h; cases e; exact runs i n L (.inl h)
      · rename_i L h; cases e; exact runs i n L (.inr h)
      · cases e
    all_goals cases e) r hr
  have same (y : G.Real) : taken X V.I c y = engine X c y := by
    rw [plain]
    cases c <;> try rfl
    simp only [taken]
    split <;> rfl
  rw [same] at s
  refine ⟨(r.1, _), by rw [lawWith_call]; exact s, rfl, r.2, k, rfl, rfl, fun i n L hL => ?_⟩
  obtain ⟨ρ, st⟩ := fixed_leaves _ (stepped_engine c _) _ s
  rcases st.runs i n L hL with ⟨L₀, a, b, -⟩ | ⟨z, priv, rfl, a, -⟩
  · exact b ▸ runs i n L₀ a
  · exact start _ _ _ rfl _ a
end Sims
/-- Calls of the engine's hash, as the specification makes them. -/
theorem expand_still (z : G.Hash) (x) : lawWith Z.host ((V.Y.expand z).via fun w => V.top (.hash w)) (Z.at' x) = .pure (typed g z, Z.at' x) := by
  rw [code_still (fun w => Z.hash w x), fixed_of (expand_pure g z), PMF.pure_map]
/-- The reads of all layer keys of a party. -/
theorem ring_still {n : ℕ} (f : Fin n → V.Game α) (a : Fin n → α) (x) (h : ∀ i, lawWith Z.host (f i) (Z.at' x) = .pure (a i, Z.at' x)) :
    lawWith Z.host (each n f) (Z.at' x) = .pure (a, Z.at' x) := by
  induction n with
  | zero => exact congrArg (fun b => PMF.pure (b, _)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, h, PMF.pure_bind, lawWith_seq, ih _ (fun i => a i.succ) fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun b => PMF.pure (b, _)) (Fin.cons_self_tail a)

end MoulinTables.Top
