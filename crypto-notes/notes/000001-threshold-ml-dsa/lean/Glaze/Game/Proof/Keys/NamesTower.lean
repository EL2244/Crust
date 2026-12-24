import Glaze.Game.Proof.Keys.NamesDefs
/-! # Names: the layers below the adversary as one host, with the table of names apart -/
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game (B32)
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Ora₆ Ora₆.Ans Peers VeilInput Veil Widest Caller layered Tight Valid Clash Upper layer)
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] (s : Crs G) (ρ : Rules G) (Ψ : Wider Φ)

/-- The host `top` with the names in its own table. -/
def inTable : (x : (Move F Φ ⊕ Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) → Tabs F Φ × Between Φ →
    Code F Φ (Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x × Tabs F Φ × Between Φ)
  | .inl x, u => (fun r => (r.1, u.1, r.2)) <$> lower s Ψ x u.2
  | .inr z, u => (u.1 z).elim ((fun v => (v, @update _ _ (fun _ _ => propDecidable _) u.1 z (some v), u.2)) <$> sample (laws z)) fun v => pure (v, u)
theorem tower (p : Upper F Φ β) (T : Tabs F Φ) (b : Book Φ) (Tp) (D : Desk G) :
    (((((p.serve (keeps laws) T).serve (paddingParts Ψ) b).via merge).serve
      (keeps (V' := fun _ : Peers G × PadInput G => Pad) fun _ => Common.unif _) Tp).via unpart).serve (wire limits s.W) D =
    (fun r => ((((r.1, r.2.1), r.2.2.1), r.2.2.2.1), r.2.2.2.2)) <$> p.serve (inTable s Ψ) (T, b, Tp, D) := by
  induction p using Prog.induction_do generalizing T b Tp D with
  | hp a => rfl
  | hs γ l f ih => exact congrArg (Prog.draw l) (funext fun c => ih c ..)
  | hc x f ih =>
    rcases x with x | z
    · simp only [serve_seq, serve_call, keeps, inTable, lower, bind_map_left, via_bind, ih, _root_.map_bind, Functor.map_map]
    · simp only [serve_seq, serve_call, keeps, inTable]
      cases T z
      · exact congrArg (Prog.draw _) (funext fun c => ih c (@update _ _ (fun _ _ => propDecidable _) T z (some c)) b Tp D)
      · exact ih _ T b Tp D

/-- The table with the names `N`. -/
def put (T : Tabs F Φ) (N : Last G → Option F.W) : Tabs F Φ | .inl (.name y) => N y | z => T z
variable (g : (x : Op F ⊕ Prim Φ) → τ → PMF (Two (Op.Ans F) (Prim.Ans Φ) x × τ))
/-- A host beside the table of names. -/
def withNames : (x : (Op F ⊕ Prim Φ) ⊕ Last G) → τ × (Last G → Option F.W) →
    PMF (Two (Two (Op.Ans F) (Prim.Ans Φ)) (fun _ => F.W) x × τ × (Last G → Option F.W))
  | .inl x, u => (g x u.1).map fun r => (r.1, r.2, u.2)
  | .inr y, u => (value (Common.unif F.W) u.2 y).map fun r => (r.1, u.1, r.2)
theorem withNames_left (q : Code F Φ β) (t : τ) (N) :
    lawWith (withNames g) (q.via fun y => .ask (.inl y) .ret) (t, N) = (lawWith g q t).map fun r => (r.1, r.2, N) := by
  rw [lawWith_via, ← lawWith_abs (h := g) (fun t => (t, N)) fun x t => ?_]
  exact (PMF.bind_pure _).symm
theorem put_other (T : Tabs F Φ) (N) (z) (hz : ∀ y, z ≠ .inl (.name y)) (v) (i i') :
    put T N z = T z ∧ put (@update _ _ i T z v) N = @update _ _ i' (put T N) z v := by
  refine ⟨by rcases z with (_ | _ | _ | _ | y) | _ <;> first | rfl | exact absurd rfl (hz y), funext fun w => ?_⟩
  by_cases e : w = z
  · subst e
    rw [@update_self _ _ i']
    rcases w with (_ | _ | _ | _ | y) | _ <;> first | exact @update_self _ _ i _ _ _ | exact absurd rfl (hz y)
  · rw [@update_of_ne _ _ i' _ _ e]
    rcases w with (_ | _ | _ | _ | y) | _ <;> first | rfl | exact @update_of_ne _ _ i _ _ e _ _
theorem put_name (T : Tabs F Φ) (N : Last G → Option F.W) (y : Last G) (v : F.W) (i i') :
    put T (@update _ _ i N y (some v)) = @update _ _ i' (put T N) (.inl (.name y)) (some v) := funext fun w => by
  by_cases e : w = .inl (.name y)
  · subst e; rw [@update_self _ _ i']; exact @update_self _ (fun _ => Option F.W) i y _ N
  · rw [@update_of_ne _ _ i' _ _ e]
    rcases w with (_ | _ | _ | _ | y') | _
    any_goals rfl
    exact @update_of_ne _ (fun _ => Option F.W) i _ _ (fun c => e (congrArg (fun a => Sum.inl (Ora₆.name a)) c)) _ N
theorem open_names (x) (u : (Tabs F Φ × Between Φ) × τ × (Last G → Option F.W)) :
    (under (withNames g) (top s Ψ) x u).map (fun r => (r.1, (put r.2.1.1 r.2.2.2, r.2.1.2), r.2.2.1)) =
      under g (inTable s Ψ) x ((put u.1.1 u.2.2, u.1.2), u.2.1) := by
  obtain ⟨⟨T, b⟩, t, N⟩ := u
  have other (z) (hz : ∀ y, z ≠ .inl (.name y)) (e : top s Ψ (.inr z) (T, b) =
      (T z).elim ((fun v => (v, update T z (some v), b)) <$> sample (laws z)) fun v => pure (v, T, b)) :
      (under (withNames g) (top s Ψ) (.inr z) ((T, b), t, N)).map (fun r => (r.1, (put r.2.1.1 r.2.2.2, r.2.1.2), r.2.2.1)) =
      under g (inTable s Ψ) (.inr z) ((put T N, b), t) := by
    simp only [under, e, inTable, (put_other T N z hz none inferInstance inferInstance).1]
    cases T z
    · simp only [Option.elim, lawWith_map, lawWith_sample, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => congrArg (fun T => (v, (T, b), t)) (put_other T N z hz _ _ _).2)
    · simp only [Option.elim, lawWith_pure, PMF.pure_map]
  rcases x with x | (_ | _ | _ | _ | y) | _
  · simp only [under, top, inTable, lawWith_map, withNames_left, PMF.map_comp]; rfl
  any_goals exact other _ nofun rfl
  have e : lawWith (withNames g) (top s Ψ (.inr (.inl (.name y))) (T, b)) (t, N) =
      (value (Common.unif F.W) N y).map fun r => ((r.1, T, b), t, r.2) := by
    show (withNames g (.inr y) (t, N)).bind _ = _
    rw [withNames, PMF.bind_map]; rfl
  simp only [under, e, inTable, PMF.map_comp, value]
  show _ = PMF.map _ (lawWith g ((N y).elim _ _) t)
  cases h : N y
  · simp only [Option.elim, lawWith_map, lawWith_sample, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => congrArg (fun T => (v, (T, b), t)) (put_name ..))
  · simp only [Option.elim, lawWith_pure, PMF.pure_map, Function.comp, ← h, update_eq_self]

variable (K : After F α)
/-- The parties, the later game with its oracles, and the tags and ciphertexts, in front of the tosses and the names. -/
def bottom : (x : (Op F ⊕ Prim Φ) ⊕ Last G) → ((Parties G × K.σ) × Tab K.V) × Gadgets Φ →
    Prog (Tosses.Call Φ.plan ⊕ Last G) (Two (Tosses.Call.Ans Φ.plan) fun _ => F.W)
      (Two (Two (Op.Ans F) (Prim.Ans Φ)) (fun _ => F.W) x × ((Parties G × K.σ) × Tab K.V) × Gadgets Φ)
  | .inl (.inl x), u => (fun r => (r.1, r.2, u.2)) <$> sample (ops ρ K s x u.1)
  | .inl (.inr (.toss x)), u => .ask (.inl x) fun r => .ret (r, u)
  | .inl (.inr x), u => (fun r => (r.1, u.1, r.2)) <$> sample (gadgets x u.2)
  | .inr y, u => .ask (.inr y) fun r => .ret (r, u)
theorem open_tosses (x) (u : (((Parties G × K.σ) × Tab K.V) × Gadgets Φ) × Tosses.State Φ.plan × (Last G → Option F.W)) :
    (under (Glaze.Game.OnKeys.beside Φ.plan) (bottom s ρ K) x u).map
      (fun r => (r.1, ((r.2.1.1.1, { r.2.1.2 with toss := r.2.2.1 }), r.2.1.1.2), r.2.2.2)) =
    withNames (under (ro K.ν) (mid ρ s K)) x (((u.1.1.1, { u.1.2 with toss := u.2.1 }), u.1.1.2), u.2.2) := by
  obtain ⟨⟨⟨P, e⟩, z⟩, t, N⟩ := u
  rcases x with (x | x) | y
  · simp only [under, bottom, withNames, mid, ops, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · cases x <;> simp only [under, bottom, withNames, mid, gadgets, lawWith_map, lawWith_sample, PMF.map_comp, PMF.pure_map] <;> (try split_ifs) <;>
      first | rfl | simp only [lawWith, Glaze.Game.OnKeys.beside, PMF.pure_map, PMF.map_comp, PMF.map_bind, PMF.bind_map, Function.comp_def] <;> rfl
  · simp only [under, bottom, withNames, lawWith, Glaze.Game.OnKeys.beside, PMF.pure_map, PMF.map_comp, PMF.map_bind, PMF.bind_map, Function.comp_def]; rfl
theorem bottom_named (x) (u : (((Parties G × K.σ) × Tab K.V) × Gadgets Φ) × Tosses.State Φ.plan × (Last G → Option F.W)) :
    ∀ r ∈ (under (Glaze.Game.OnKeys.beside Φ.plan) (bottom s ρ K) x u).support,
      named s ρ x ((u.1.1.1.1, u.2.1), u.2.2) r.1 ((r.2.1.1.1.1, r.2.2.1), r.2.2.2) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with (x | x) | y
  · obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
    obtain ⟨ha, e⟩ := mem_lawWith_sample.1 ha
    obtain ⟨c, hc, e'⟩ := (PMF.mem_support_map_iff ..).1 ha
    rw [lawWith_serve] at hc
    obtain ⟨d, hd, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    refine ⟨⟨congrArg (·.1) e, fun E h => ?_⟩, congrArg (·.2) e⟩
    dsimp only
    rw [← e']
    exact lawWith_leaves h _ d hd
  · have still (x : Prim Φ) {y} (hy : y ∈ (lawWith (Glaze.Game.OnKeys.beside Φ.plan) ((fun r => (r.1, u.1.1, r.2)) <$> sample (gadgets x u.1.2) :
        Prog (Tosses.Call Φ.plan ⊕ Last G) (Two (Tosses.Call.Ans Φ.plan) fun _ => F.W) _) u.2).support) : y.1.2.1 = u.1.1 ∧ y.2 = u.2 := by
      obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨rfl, (mem_lawWith_sample.1 ha).2⟩
    cases x
    case toss x =>
      obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
      cases mem_lawWith_pure.1 hy
      exact ⟨⟨rfl, hc⟩, rfl⟩
    all_goals exact ⟨by obtain ⟨a, b⟩ := still _ hy; simp only [lowly, a, b], congrArg (·.2) (still _ hy).2⟩
  · obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    cases mem_lawWith_pure.1 hy
    exact ⟨rfl, hc⟩

end MoulinUnaided.EngineWire.PoolNames
