import SeedEngine.Specified.Proof.DealerKeys
import SeedEngine.Setup.Proof.Promise
/-! The ideal step on dealt pair keys reads one table of keys by name, and the entry of a name may be drawn at its deal. -/
noncomputable section
namespace SeedEngine.Specified.Proof.Deals
open Finset Classical Common
open Function hiding eval
open SeedEngine.Keyed (fetch)
open Setup Setup.Setting Setup.Proof Dealing
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {P : Setup.Setting} (D : Dealing P) {β : Type}

/-- Programs that ask for all keys under a name. -/
abbrev Naming (P : Setup.Setting) := Prog P.Dg fun _ => Dealt P → P.K
/-- The values of the ideal step, from the keys under a name. -/
def value : (z : P.Draw) → (Dealt P → P.K) → Draw.Ans P z
  | .inl _, t => fun U => t (.inr U)
  | .inr z, t => D.F (t (.inl z.2.1)) ((z.1, z.2.1), z.2.2)
/-- The name in a call. -/
def nameOf : P.Draw → P.Dg := Sum.elim id Prod.fst
/-- The call for them. -/
def low (z : P.Draw) : Naming P (Draw.Ans P z) := .ask (nameOf z) fun t => .ret (value D z t)

/-- The two tables: keys of sets by name, and keys of pairs by name and pair. -/
abbrev Cell (P : Setup.Setting) := P.Dg ⊕ P.Dg × Sym2 P.H
/-- Their entries. -/
abbrev Cell.Ans : Cell P → Type := Two (fun _ => P.S → P.K) fun _ => P.K
instance : (z : Cell P) → Fintype z.Ans
  | .inl _ => inferInstanceAs (Fintype (P.S → P.K))
  | .inr _ => inferInstanceAs (Fintype P.K)
instance : (z : Cell P) → Nonempty z.Ans
  | .inl _ => inferInstanceAs (Nonempty (P.S → P.K))
  | .inr _ => inferInstanceAs (Nonempty P.K)
/-- The values of the ideal step, from these tables. -/
def cells : (z : P.Draw) → Prog (Cell P) Cell.Ans (Draw.Ans P z)
  | .inl n => .ask (.inl n) .ret
  | .inr z => .ask (.inr (z.1, z.2.1)) fun k => .ret (D.F k ((z.1, z.2.1), z.2.2))
/-- Both tables as one. -/
def oneTable : (P.Dg → Dealt P → P.K) ≃ ((z : Cell P) → z.Ans) where
  toFun t := fun | .inl n => fun U => t n (.inr U) | .inr z => t z.1 (.inl z.2)
  invFun u n := fun | .inl a => u (.inr (n, a)) | .inr U => u (.inl n) U
  left_inv t := by funext n y; cases y <;> rfl
  right_inv u := by funext z; cases z <;> rfl

theorem dealt_eager (p : Prog P.Draw (Draw.Ans P) β) (φ : β → ℝ≥0∞) :
    mean (lawWith (byKey D.F) (p.serve (Setup.Setting.dealing id) fun _ => none) fun _ => none) (fun r => φ r.1.1) =
      mean (unif (P.Dg → Dealt P → P.K)) fun t => mean (fixed t (p.via (low D))) φ := by
  have a : mean (lawWith (byKey D.F) (p.serve (Setup.Setting.dealing id) fun _ => none) fun _ => none) (fun r => φ r.1.1) =
      mean (lawWith (ro fun z : Cell P => unif z.Ans) (p.via (cells D)) fun _ => none) fun r => φ r.1 := by
    rw [mean_lawWith_serve, lawWith_via]
    refine Stored.run_joint (Inv := fun u T => (∀ n, T (.inl n) = u.1 n) ∧ ∀ z, T (.inr z) = u.2 z) ?_ p φ ⟨fun _ => rfl, fun _ => rfl⟩
    rintro (n | z) ⟨t, U⟩ T ⟨a, b⟩ <;> dsimp only at a b
    · simp only [under, Setup.Setting.dealing, lawWith_fetch, cells, lawWith, Many.ro_pick, PMF.map_comp, a, PMF.bind_map, comp_def]
      refine .map _ fun v _ => ⟨fun n' => ?_, fun z => by simpa using b z⟩
      by_cases c : n' = n
      · subst c; simp
      · simpa [c] using a n'
    · simp only [under, Setup.Setting.dealing, lawWith, byKey, cells, Many.ro_pick, PMF.bind_map, PMF.map_bind, comp_def, PMF.pure_map, b,
        PMF.map_comp]
      refine .map _ fun v _ => ⟨fun n => by simpa using a n, fun z' => ?_⟩
      by_cases c : z' = (z.1, z.2.1)
      · subst c; simp
      · simpa [c] using b z'
  rw [a, ro_eager, ← mean_unif_congr oneTable]
  refine mean_congr _ fun t _ => congrArg (mean · φ) ?_
  rw [Stored.fixed_via (g' := fun z => value D z (t (nameOf z))) _ fun z => by cases z <;> rfl,
    Stored.fixed_via (g' := fun z => value D z (t (nameOf z))) _ fun z => rfl]

/-- The state of simulator and ideal step. -/
abbrev Far := (St P × Tab (Hash.Ans D)) × P.Func
/-- The first state. -/
def Far.first : Far D := (((0, fun _ => .unused), fun _ => none), ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩)
/-- The simulator in front of the ideal step. -/
def fronting (c : D.Post ⊕ P.Look) (s : St P × Tab (Hash.Ans D)) : P.Uses (Two Post.Ans Look.Ans c × St P × Tab (Hash.Ans D)) :=
  front Post.opens (dealtSimulator D) c s
/-- Simulator and ideal step as one host. -/
def world (c : D.Post ⊕ P.Look) (s : Far D) : Prog P.Draw (Draw.Ans P) (Two Post.Ans Look.Ans c × Far D) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (fronting D c s.1).serve step s.2
/-- The name that a deal shows. -/
def shownName : (c : D.Post ⊕ P.Look) → Two Post.Ans Look.Ans c → Option P.Dg
  | .inl (.deal ..), a => a.map Prod.fst
  | _, _ => none
/-- The same host, which asks for the keys under a name as it is dealt. -/
def touching (c : D.Post ⊕ P.Look) (s : Far D) : Naming P (Two Post.Ans Look.Ans c × Far D) :=
  (world D c s).via (low D) >>= fun r => (shownName D c r.1).elim (pure r) fun n => .ask n fun _ => .ret r

theorem dealt_eq (A : D.Network Prop) : (underKeys D.F).law (dealt Post.opens (dealtSimulator D) id A) True =
    mean (lawWith (under (ro fun _ => unif (Dealt P → P.K)) (touching D)) A (Far.first D, fun _ => none)) fun r => ind r.1 := by
  rw [underKeys_law, dealt, mean_lawWith_sample_seq]
  refine (mean_pure ..).trans ?_
  rw [mean_lawWith_map]
  refine (dealt_eager D _ fun r : (Prop × (dealtSimulator D).σ) × P.Func => ind r.1.1).trans ?_
  refine Eq.trans ?_ ((mean_lawWith_serve _ _ A _ _ fun r => ind r.1.1).symm.trans
    (ro_eager (A.serve (touching D) (Far.first D)) (fun _ => none) fun r => ind r.1)).symm
  refine mean_congr _ fun t _ => ?_
  show mean (fixed t (((A.serve (fronting D) (Far.first D).1).serve step (Far.first D).2).via (low D))) (fun r => ind r.1.1) = _
  rw [serve_serve_pair, via_map, Stored.fixed_map, mean_map, via_serve, Marking.fixed_serve, Marking.fixed_serve]
  congr 2
  funext c s
  rw [touching, Stored.fixed_seq]
  refine (PMF.bind_pure _).symm.trans (congrArg _ (funext fun r => ?_))
  cases shownName D c r.1 <;> rfl

end SeedEngine.Specified.Proof.Deals
