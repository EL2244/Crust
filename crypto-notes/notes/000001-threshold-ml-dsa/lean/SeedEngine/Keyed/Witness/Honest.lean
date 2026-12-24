import SeedEngine.Keyed.Witness.Reads
import SeedEngine.Keyed.Proof.Exposed
import SeedEngine.Keyed.Proof.KeepsStep
import SeedEngine.Witness.GameHonest
/-! # From keys to streams: an honest batch passes on keys -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting Keyed.Proof
open scoped ENNReal
variable {G : Setting} [G.Chosen] {K : G.Keying} {X : G.Profile}

/-- An environment of `Statement.Real` that names the keys or streams `k` where it would name a table. -/
def onKeys (k : K.Named) : (c : G.Call) → K.Holder (Call.Ans G c)
  | .fix _ => call (R := KCall.Ans K) (.fix k)
  | c => call (R := KCall.Ans K) (.run c)

theorem serve_named {α : Type} (t : G.Program → G.Table) (A : Prog G.Call (Call.Ans G) α) {s : G.Real} (hs : s.known.isSome) :
    (A.via (naming t)).serve (engine X) s = A.serve (engine X) s := by
  have keep (c : G.Call) (s : G.Real) (h : s.known.isSome) : Common.Leaves (fun r => r.2.known.isSome) (engine X c s) :=
    Ends.mono (stepped_engine c s) fun _ ⟨_, e⟩ => e.known h
  have e := serve_abs_inv (I := fun s : G.Real => s.known.isSome) id (h := engine X)
    (h' := fun c s => (naming t c).serve (engine X) s) (fun c s h => ?_) keep A hs
  · rw [serve_via]; exact e.symm.trans (id_map _)
  · refine (id_map _).trans ?_
    cases c with
    | fix k =>
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
      simp only [naming, serve_call, engine, id, hu, Option.getD_some]
    | _ => exact (serve_call _ _ _).symm

/-- Named tables matter at programs of the profile only. -/
theorem serve_known {α : Type} (hX : X.Shaped) {k k' : G.Program → G.Table} (e : ∀ P, Parsed X P → k P = k' P) (h : G.Table)
    (A : Prog G.Call (Call.Ans G) α) {s : G.Real} (hs : Inv X s) (h₀ : s.known.isSome) :
    Prod.fst <$> A.serve (engine X) (dressed s h (some k)) = Prod.fst <$> A.serve (engine X) (dressed s h (some k')) := by
  have one (c : G.Call) (s : G.Real) (i : Inv X s ∧ s.known.isSome) (l : G.Program → G.Table) (el : ∀ P, Parsed X P → k P = l P) :
      (fun r => (r.1, dressed r.2 h (some l))) <$> (asks X c s).via (give fun P => entries (h.mix (k P))) =
        engine X c (dressed s h (some l)) := by
    by_cases hc : IsFix c
    · obtain ⟨t, rfl⟩ := hc
      simp only [asks, hashOnly_give, engine, map_pure]; rfl
    · exact step hX i.1 hc _ h _ i.2.symm fun _ P _ u p _ _ => by rw [Option.getD_some, el P p]
  have keep (c : G.Call) (s : G.Real) (i : Inv X s ∧ s.known.isSome) :
      Common.Leaves (fun r => Inv X r.2 ∧ r.2.known.isSome) ((asks X c s).via (give fun P => entries (h.mix (k P)))) :=
    Ends.via (Ends.and (inv_asks i.1 c) (Ends.mono (stepped_asks c s) fun _ ⟨_, e⟩ => e.known i.2)) _
  rw [← serve_abs_inv (fun s => dressed s h (some k)) (fun c s i => one c s i k fun _ _ => rfl) keep A ⟨hs, h₀⟩,
    ← serve_abs_inv (fun s => dressed s h (some k')) (fun c s i => one c s i k' e) keep A ⟨hs, h₀⟩, Functor.map_map, Functor.map_map]

/-- **An honest batch passes on keys.** Take any keyed function, any named keys and a plan whose known streams are those of the function
under these keys. If all programs of the profile read alike and no replies of honest code are refused, all honest targets get a result in the
engine with keys, but for the chance that the coin of a level meets a node. -/
theorem honest_passes (ok : G.Ok) (hX : X.Shaped) (N : G.Matching) (p : G.Plan) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (P : G.Program) (hP : K.Alike X P) (F : K.Fn) (k : K.Named)
    (hk : p.known = Answers.table fun u => K.read P u (k.at F (.inl u))) :
    mean (keyed X {G.plus} F ((p.run X).via (onKeys k))) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance := by
  rw [keyed, mean_bind]
  refine mean_le _ fun k' _ => ?_
  let g : K.Streams := fun l => F (k' (K.keyOf l)) l
  let g₀ : K.Streams := fun l => match l with
    | .inl u => k.at F (.inl u)
    | .inr y => g (.inr y)
  let h : G.Table := Answers.table fun u => K.read P u (g (.inl u))
  let t (Q : G.Program) : G.Table := Answers.table fun u => K.read Q u (k.at F (.inl u))
  have e : (exposed X {G.plus} F ((p.run X).via (onKeys k))).via (answering g) = Prod.fst <$> (p.run X).serve (engine X) (.first h) := by
    have named : ((p.run X).via (onKeys k)).via (dress {G.plus} F g₀) = (p.run X).via (naming t) := by
      rw [via_via]
      congr 1
      funext c
      cases c with
      | fix _ =>
        simp only [onKeys, via_call, dress, naming]
        congr 2
        exact funext fun Q => congrArg Answers.table (funext fun u => congrArg _ (ite_self _))
      | _ => rfl
    have same : veiled X {G.plus} F g ((p.run X).via (onKeys k)) = veiled X {G.plus} F g₀ ((p.run X).via (onKeys k)) := by
      have r : routeV {G.plus} F g = routeV {G.plus} F g₀ := by
        funext κ c
        rcases c with z | ⟨j, Q, u⟩
        · rfl
        · simp only [routeV]; split_ifs <;> rfl
      have o : openedV X {G.plus} F g = openedV X {G.plus} F g₀ := by
        funext c s
        cases c with
        | run c => cases c <;> simp only [openedV, r]
        | _ => rfl
      rw [veiled, veiled, o]
    rw [exposed_veiled (mem_singleton_self _) F (g := g) fun _ _ => rfl, same,
      veiled_tables hX F g₀ h _
        fun P' u ⟨x, y, hy, e⟩ _ => by rw [entries_table, ← e, hP x y hy], named]
    obtain ⟨f, hf⟩ : ∃ f, p.run X = .ask (.fix fun _ => p.known) f := ⟨_, rfl⟩
    rw [hf]
    refine (congrArg _ (serve_named t (f ()) (s := { Real.first h with known := some t }) rfl)).trans ?_
    exact serve_known hX (k := t) (k' := fun _ => p.known) (fun Q ⟨x, y, hy, e⟩ => by rw [hk, ← e]; simp only [t, hP x y hy]) h (f ())
      (s := { Real.first h with known := some t }) ((Inv.first h).dressed h fun _ => rfl) rfl
  rw [runOn, e, Env.law_serve, Env.mean_law]
  refine (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans (le_trans ?_ (SeedEngine.Proof.Honest.passes G ok X N p good fits h)))
  refine mean_ind_mono _ fun r _ h k => h fun j hj => ?_
  obtain ⟨-, -, g, y, -, out⟩ := k.resolve_right (no _ _)
  rw [out j hj]
  rfl

/-- **The premises can be met.** On four holders with `f = 1`, a corrupt preparer and an outsider, a batch with one input always passes in
the engine with keys, for each keyed function to strings of bits and all named keys. -/
theorem small_passes (F : (bitKeying Witness.Small.G).Fn) (k : (bitKeying Witness.Small.G).Named) (x : Fin 4 → Witness.Small.Z) :
    let X := Witness.Small.profile fun _ => Witness.Small.inputProgram
    let p := Witness.Small.plan (Answers.table fun u => (bitKeying _).read Witness.Small.inputProgram u (k.at F (.inl u))) x
    mean (keyed X {Witness.Small.G.plus} F ((p.run X).via (onKeys k))) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) = 0 := by
  intro X p
  refine le_antisymm ((honest_passes Witness.Small.ok (fun _ y h => ?_) _ p Witness.Small.input_good (Witness.Small.plan_fits _ x)
    (Witness.Small.not_refused _ x) _ (fun _ _ _ => rfl) F k rfl).trans (le_of_eq ?_)) zero_le
  · obtain rfl := Option.some.inj h
    exact Witness.Small.input_good.shape
  · simp [Program.nodeChance, p, Witness.Small.plan, Witness.Small.inputProgram]

end SeedEngine.Keyed.Witness
