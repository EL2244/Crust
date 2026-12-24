import Graupel.Keygen.Links.Proof.Cut.Plan
import MoulinUnaided.Proof.Active.EngineHosts
/-! # The channel code on fixed common streams, with cuts

This follows MoulinUnaided.Proof.Active.EngineHosts, with a side named by its session. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.BySession
open Common Common.Channels Moulin.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (s : Crs G) (K : After F α) (g : Handle G × In G → Γ.Tag × Dealt)

abbrev Left (Γ : Suite G) := Named Γ × Marks G × Own Γ
def primL (y : K.Z ⊕ Prim Γ) (u : Left Γ) : Prog K.Z K.V (Two K.V (Prim.Ans Γ) y × Left Γ) := ((primTwo K y u).via refuse).via (fixing g)
def codeL (x : Op F ⊕ Prim Γ) (z : Base K Γ × Left Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × Base K Γ × Left Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (bottom ρ s K (.inl x) z.1).serve (primL K g) z.2
variable {ρ s K g}
theorem opL (x : Op F) (z) : (op x).serve (codeL ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> stepOf ρ s K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeL, bottom, serve_map, inl_serve K (fun _ _ => rfl), stepOf]; simp only [Functor.map_map]
theorem tossL (x) (z) : (prim (.toss x)).serve (codeL ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> tossOf K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeL, bottom, serve_map, closed_serve, tossOf]; simp only [Functor.map_map]
theorem keyL (n i j y) (z) : (prim (.key n i j y)).serve (codeL ρ s K g) z = pure ((), z.1, z.2.1.set n i j y, z.2.2) := rfl
/-- More sides have read. -/
def Grow (T T' : Marks G) : Prop := T'.cut = T.cut ∧ (T'.late ↔ T.late) ∧ ∀ i h, T.read i h → T'.read i h
theorem Grow.refl (T : Marks G) : Grow T T := ⟨rfl, .rfl, fun _ _ => id⟩
theorem Grow.trans {T T' T'' : Marks G} (a : Grow T T') (b : Grow T' T'') : Grow T T'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun i h r => b.2.2 i h (a.2.2 i h r)⟩
theorem Grow.mark (T : Marks G) (i h) : Grow T (T.mark i h) := ⟨rfl, .rfl, fun _ _ => .inl⟩
/-- The honest peer `j`, from which `i` is cut in the session of `x`. -/
def Off (T : Marks G) (i j : Party G) (x : In G) : Prop := j ∉ G.C ∧ T.cut i (session (.inl x))
def seen (T : Marks G) (i j : Party G) (x : In G) : Marks G := if j ∈ G.C then T else T.mark i (session (.inl x))
theorem grow_seen (T : Marks G) (i j x) : Grow T (seen T i j x) := by unfold seen; split_ifs; exacts [.refl _, .mark ..]
theorem read_seen (T : Marks G) (i) {j} (h : j ∉ G.C) (x) : (seen T i j x).read i (session (.inl x)) := by rw [seen, if_neg h]; exact .inr ⟨rfl, rfl⟩
variable (K g) in
def fixedBy (i : Party G) (y : Handle G × In G) (u : Marks G × Own Γ) := ((readBy K i y u).via refuse).via (fixing g)
theorem streamL_on {k : Named Γ} {i j x T U} (h : ¬ Off T i j x) :
    (stream k i j x).serve (fixedBy K g i) (T, U) = pure (val g k i j x, seen T i j x, U) := by
  unfold stream val seen
  split_ifs with c
  · rfl
  · rw [serve_call, fixedBy, readBy, Option.filter, if_neg (by simpa using fun q => h ⟨c, q⟩)]; rfl
theorem streamL_off {k : Named Γ} {i j x T U} (h : Off T i j x) :
    (stream k i j x).serve (fixedBy K g i) (T, U) = (fun r => (r.1, T.mark i (session (.inl x)), r.2)) <$> lookup U (i, x) := by
  rw [stream, if_neg h.1, serve_call, fixedBy, readBy, Option.filter, if_pos (by simpa using h.2), Option.elim, via_map, via_map, lookup_via, lookup_via]
theorem readL {x : Prim Γ} {i} (hx : x.reader = some i) (e : ∀ u, primTwo K (.inr x) u = readAll K x u) (e' : ∀ b, bottom ρ s K (.inl (.inr x)) b =
    .ask (.inr x) fun r => .ret (r, b)) (z) : (prim x).serve (codeL ρ s K g) z =
      (fun r => (r.1.1, z.1, r.1.2, r.2)) <$> (keyed x z.2.1).serve (fixedBy K g i) z.2.2 := by
  refine (serve_call ..).trans ?_
  rw [codeL, e']
  show _ <$> ((primL K g (.inr x) z.2).bind _) = _
  rw [primL, e, readAll, hx, via_map, via_map, via_serve, via_serve]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
variable {b : Base K Γ} {k : Named Γ} {T : Marks G} {U : Own Γ} {i j : Party G}
theorem tagL_on {e d x} (h : ¬ Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeL ρ s K g) (b, k, T, U) =
    pure ((val g k i j (tagIn e i j d x)).1, b, k, seen T i j (tagIn e i j d x), U) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem tagL_off {e d x} (h : Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeL ρ s K g) (b, k, T, U) =
    (fun r => (r.1.1, b, k, T.mark i (session (.inl (tagIn e i j d x))), r.2)) <$> lookup U (i, tagIn e i j d x) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_off h, Functor.map_map]
theorem encryptL_on {n m} (h : ¬ Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeL ρ s K g) (b, k, T, U) =
    pure (m + (val g k i j (.inr (n, i, j))).2, b, k, seen T i j (.inr (n, i, j)), U) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem encryptL_off {n m} (h : Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeL ρ s K g) (b, k, T, U) =
    (fun r => (m + r.1.2, b, k, T.mark i (session (.inl (.inr (n, i, j)))), r.2)) <$> lookup U (i, .inr (n, i, j)) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_off h, Functor.map_map]
theorem testL (hj : j ≠ i) (e d x t) : (prim (.test e j i d x t)).serve (codeL ρ s K g) (b, k, T, U) =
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
theorem listL {Q σ ι : Type} {R : Q → Type} {host : (x : Q) → σ → Prog K.Z K.V (R x × σ)} (put : Marks G → σ) {f : ι → Prog Q R β} {v : ι → β}
    {P : ι → Marks G → Prop} (hP : ∀ y T T', P y T → Grow T T' → P y T') (l : List ι) {T : Marks G}
    (h : ∀ y ∈ l, ∀ T', Grow T T' → ∃ T'', (f y).serve host (put T') = pure (v y, put T'') ∧ Grow T' T'' ∧ P y T'') :
    ∃ T', (l.mapM f).serve host (put T) = pure (l.map v, put T') ∧ Grow T T' ∧ ∀ y ∈ l, P y T' := by
  induction l generalizing T with
  | nil => exact ⟨T, rfl, .refl _, nofun⟩
  | cons y l ih =>
    obtain ⟨T₁, e₁, g₁, p₁⟩ := h y (.head _) T (.refl _)
    obtain ⟨T₂, e₂, g₂, p₂⟩ := ih (T := T₁) fun y m T' q => h y (.tail _ m) T' (g₁.trans q)
    refine ⟨T₂, by simp only [List.mapM_cons, serve_seq, e₁, pure_bind, e₂, serve_pure, List.map_cons], g₁.trans g₂, fun y' m => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    exacts [hP _ _ _ p₁ g₂, p₂ _ m]
theorem receiveL {n} (sum) (h : ∀ j ∈ n.1.old.erase i, ¬ Off T i j (.inr (n, j, i))) : ∃ T', (prim (.receive n i sum)).serve (codeL ρ s K g) (b, k, T, U) =
    pure (received g k n i sum, b, k, T', U) ∧ Grow T T' := by
  obtain ⟨T', e, q, -⟩ := listL (host := fixedBy K g i) (·, U) (f := fun j => (·.2) <$> stream k i j (.inr (n, j, i)))
    (v := fun j => (val g k i j (.inr (n, j, i))).2) (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) ((n.1.old.erase i).sort (· ≤ ·)) (T := T)
    fun j m T' q => ⟨_, by rw [serve_map, streamL_on fun o => h j ((mem_sort _).1 m) ⟨o.1, q.1 ▸ o.2⟩]; rfl, grow_seen .., trivial⟩
  refine ⟨T', ?_, q⟩
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, e]; rfl
end MoulinUnaided.EngineWire.Apart.BySession
