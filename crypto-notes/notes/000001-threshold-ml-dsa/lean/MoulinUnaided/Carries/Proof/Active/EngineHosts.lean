import MoulinUnaided.Carries.Proof.Active.EnginePlan
import MoulinUnaided.Proof.Active.EngineHosts
/-! # The channel code on fixed common streams, with cuts and without -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (s : Crs G) (K : After F α) (g : Handle G × In G → Γ.Tag × Dealt)

def codeLC (x : Op F ⊕ Prim Γ) (z : Base K Γ × Left Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × Base K Γ × Left Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (bottomC ρ s K (.inl x) z.1).serve (primL K g) z.2
def codeRC (x : Op F ⊕ Prim Γ) (z : Base K Γ × Named Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × Base K Γ × Named Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (bottomC ρ s K (.inl x) z.1).serve (primR K g) z.2
/-- The parties' own step over the later game. -/
def stepOfC (x : Op F) (b : Base K Γ) : Prog K.Z K.V (x.Ans × Base K Γ) :=
  (fun r => (r.1.1, (r.1.2, r.2), b.2)) <$> (ofCoins (partiesC ρ s x b.1.1)).serve K.around b.1.2
variable {ρ s K g}
theorem opLC (x : Op F) (z) : (op x).serve (codeLC ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> stepOfC ρ s K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeLC, bottomC, serve_map, inl_serve K (fun _ _ => rfl), stepOfC]; simp only [Functor.map_map]
theorem opRC (x : Op F) (z) : (op x).serve (codeRC ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> stepOfC ρ s K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeRC, bottomC, serve_map, inl_serve K (fun _ _ => rfl), stepOfC]; simp only [Functor.map_map]
theorem tossLC (x) (z) : (prim (.toss x)).serve (codeLC ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> tossOf K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeLC, bottomC, serve_map, closed_serve, tossOf]; simp only [Functor.map_map]
theorem tossRC (x) (z) : (prim (.toss x)).serve (codeRC ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> tossOf K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeRC, bottomC, serve_map, closed_serve, tossOf]; simp only [Functor.map_map]
theorem look_eqC (b : Base K Γ) : stepOfC ρ s K .look b = pure (b.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), b) := rfl
theorem keyLC (n i j y) (z) : (prim (.key n i j y)).serve (codeLC ρ s K g) z = pure ((), z.1, z.2.1.set n i j y, z.2.2) := rfl
theorem keyRC (n i j y) (z) : (prim (.key n i j y)).serve (codeRC ρ s K g) z = pure ((), z.1, z.2.set n i j y) := rfl

/-! ## Streams -/
theorem readLC {x : Prim Γ} {i} (hx : x.reader = some i) (e : ∀ u, primTwo K (.inr x) u = readAll K x u) (e' : ∀ b, bottomC ρ s K (.inl (.inr x)) b =
    .ask (.inr x) fun r => .ret (r, b)) (z) : (prim x).serve (codeLC ρ s K g) z =
      (fun r => (r.1.1, z.1, r.1.2, r.2)) <$> (keyed x z.2.1).serve (fixedBy K g i) z.2.2 := by
  refine (serve_call ..).trans ?_
  rw [codeLC, e']
  show _ <$> ((primL K g (.inr x) z.2).bind _) = _
  rw [primL, e, readAll, hx, via_map, via_map, via_serve, via_serve]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
theorem readRC {x : Prim Γ} (e' : ∀ b, bottomC ρ s K (.inl (.inr x)) b = .ask (.inr x) fun r => .ret (r, b)) (z) :
    (prim x).serve (codeRC ρ s K g) z = (fun r => (r.1, z.1, r.2)) <$>
      ((keyed x z.2).via fun y => (.ask (.inr y) .ret : Open K Γ _)).via (fixing g) := by
  refine (serve_call ..).trans ?_
  rw [codeRC, e']
  show _ <$> ((primR K g (.inr x) z.2).bind _) = _
  rw [primR, primThree]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
variable {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {i j : Party G}
theorem tagRC (e d x) : (prim (.tag e i j d x)).serve (codeRC ρ s K g) (b, k) = pure ((val g k i j (tagIn e i j d x)).1, b, k) := by
  rw [readRC fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem testRC (e d x t) : (prim (.test e j i d x t)).serve (codeRC ρ s K g) (b, k) = pure ((val g k i j (tagIn e j i d x)).1 = t, b, k) := by
  rw [readRC fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem encryptRC (n m) : (prim (.encrypt n i j m)).serve (codeRC ρ s K g) (b, k) = pure (m + (val g k i j (.inr (n, i, j))).2, b, k) := by
  rw [readRC fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem tagL_onC {e d x} (h : ¬ Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeLC ρ s K g) (b, k, T, U) =
    pure ((val g k i j (tagIn e i j d x)).1, b, k, seen T i j (tagIn e i j d x), U) := by
  rw [readLC rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem tagL_offC {e d x} (h : Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeLC ρ s K g) (b, k, T, U) =
    (fun r => (r.1.1, b, k, T.mark i (handle (tagIn e i j d x)), r.2)) <$> lookup U (i, tagIn e i j d x) := by
  rw [readLC rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_off h, Functor.map_map]
theorem encryptL_onC {n m} (h : ¬ Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeLC ρ s K g) (b, k, T, U) =
    pure (m + (val g k i j (.inr (n, i, j))).2, b, k, seen T i j (.inr (n, i, j)), U) := by
  rw [readLC rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem encryptL_offC {n m} (h : Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeLC ρ s K g) (b, k, T, U) =
    (fun r => (m + r.1.2, b, k, T.mark i (handle (.inr (n, i, j))), r.2)) <$> lookup U (i, .inr (n, i, j)) := by
  rw [readLC rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_off h, Functor.map_map]
theorem testLC (hj : j ≠ i) (e d x t) : (prim (.test e j i d x t)).serve (codeLC ρ s K g) (b, k, T, U) =
    pure (¬ Off T i j (tagIn e j i d x) ∧ (val g k i j (tagIn e j i d x)).1 = t, b, k, seen T i j (tagIn e j i d x), U) := by
  refine (serve_call ..).trans ?_
  show _ <$> ((primL K g (.inr (.test e j i d x t)) (k, T, U)).bind _) = _
  rw [primL, primTwo]
  dsimp only
  split_ifs with c
  · rw [seen, if_neg c.1, eq_false fun q : ¬ Off T i j (tagIn e j i d x) ∧ _ => q.1 ⟨c.1, c.2.2⟩]; rfl
  · have h : ¬ Off T i j (tagIn e j i d x) := fun q => c ⟨q.1, hj, q.2⟩
    rw [readAll, via_map, via_map, via_serve, via_serve, keyed, primitives, serve_map, serve_map]
    erw [streamL_on h]
    rw [eq_true h, true_and]; rfl
theorem listRC {ι : Type} {f : ι → Code F Γ β} {v : ι → β} (l : List ι) (h : ∀ y ∈ l, (f y).serve (codeRC ρ s K g) (b, k) = pure (v y, b, k)) :
    (l.mapM f).serve (codeRC ρ s K g) (b, k) = pure (l.map v, b, k) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.mapM_cons, serve_seq, h y (.head _), pure_bind, ih fun y m => h y (.tail _ m), serve_pure, List.map_cons]
theorem receiveRC (n sum) : (prim (.receive n i sum)).serve (codeRC ρ s K g) (b, k) = pure (received g k n i sum, b, k) := by
  have (l : List (Party G)) : ((l.mapM fun j => (·.2) <$> stream k i j (.inr (n, j, i))).via fun y => (.ask (.inr y) .ret : Open K Γ _)).via (fixing g) =
      pure (l.map fun j => (val g k i j (.inr (n, j, i))).2) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.mapM_cons, via_bind, via_map, streamR, ih, via_pure, map_pure, pure_bind, List.map_cons]
  rw [readRC fun _ => rfl, keyed, primitives]; simp only [via_map, this]; rfl
theorem receiveLC {n} (sum) (h : ∀ j ∈ n.1.old.erase i, ¬ Off T i j (.inr (n, j, i))) : ∃ T', (prim (.receive n i sum)).serve (codeLC ρ s K g) (b, k, T, U) =
    pure (received g k n i sum, b, k, T', U) ∧ Grow T T' := by
  obtain ⟨T', e, q, -⟩ := listL (host := fixedBy K g i) (·, U) (f := fun j => (·.2) <$> stream k i j (.inr (n, j, i)))
    (v := fun j => (val g k i j (.inr (n, j, i))).2) (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) ((n.1.old.erase i).sort (· ≤ ·)) (T := T)
    fun j m T' q => ⟨_, by rw [serve_map, streamL_on fun o => h j ((mem_sort _).1 m) ⟨o.1, q.1 ▸ o.2⟩]; rfl, grow_seen .., trivial⟩
  refine ⟨T', ?_, q⟩
  rw [readLC rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, e]; rfl
end MoulinUnaided.EngineWire.Apart
