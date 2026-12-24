import Block.Active.Proof.Apart.Plan
import Block.Active.Proof.Apart.Runs
import Block.Active.Proof.Wire.IdealLink
import Block.Active.Proof.Wire.MidBase
import Block.Active.Proof.Wire.Pads
/-! # The channel code on fixed common streams, with cuts and without -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Apart
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open Suite (lookup)
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (s : Crs G) (K : After F α) (g : Handle G × In G → Γ.Tag × Dealt)

section
variable {Q : Type} {R : Q → Type} {P : β → Prop}
theorem Link.leaves {p : Prog Q R β} (h : Leaves P p) : Link (fun a b => a = b ∧ P a) p p := fun σ k t f f' _ hf => by
  rw [one_mul, add_zero]
  exact mean_mono _ fun r hr => hf r r ⟨⟨rfl, lawWith_leaves h t r hr⟩, rfl⟩
theorem link_draw {Y Y' : Type} {μ : PMF Y} {μ' : PMF Y'} (φ : Y → Y') (e : μ.map φ = μ') :
    Link (fun a b => φ a = b) (sample μ : Prog Q R Y) (sample μ') := fun σ k t f f' _ hf => by
  rw [one_mul, add_zero, lawWith_sample, lawWith_sample, ← e, PMF.map_comp, mean_map, mean_map]
  exact mean_mono _ fun a _ => hf _ _ ⟨rfl, rfl⟩
theorem lookup_via {Q' X Y : Type} {R' : Q' → Type} [Fintype Y] [Nonempty Y] (k : (x : Q) → Prog Q' R' (R x)) (T : X → Option Y) (x : X) :
    (lookup T x : Prog Q R _).via k = lookup T x := by unfold lookup; split <;> rfl
end

abbrev Left (Γ : Suite G) := Named Γ × Sides G × Own Γ
def primL (y : K.Z ⊕ Prim Γ) (u : Left Γ) : Prog K.Z K.V (Two K.V (Prim.Ans Γ) y × Left Γ) := ((primTwo K y u).via refuse).via (fixing g)
def primR (y : K.Z ⊕ Prim Γ) (k : Named Γ) : Prog K.Z K.V (Two K.V (Prim.Ans Γ) y × Named Γ) := (primThree K y k).via (fixing g)
def codeL (x : Op F ⊕ Prim Γ) (z : Base K Γ × Left Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × Base K Γ × Left Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (bottom ρ s K (.inl x) z.1).serve (primL K g) z.2
def codeR (x : Op F ⊕ Prim Γ) (z : Base K Γ × Named Γ) : Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × Base K Γ × Named Γ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (bottom ρ s K (.inl x) z.1).serve (primR K g) z.2
theorem inl_serve {σ : Type} {h : (y : K.Z ⊕ Prim Γ) → σ → Prog K.Z K.V (Two K.V (Prim.Ans Γ) y × σ)}
    (e : ∀ y u, h (.inl y) u = .ask y fun r => .ret (r, u)) (p : Prog K.Z K.V β) (u : σ) :
    (p.via fun y => .ask (.inl y) .ret).serve h u = (·, u) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x f ih =>
    show (h (.inl x) u).bind _ = _
    rw [e]; exact congrArg (Prog.ask x) (funext ih)
/-- The parties' own step over the later game. -/
def stepOf (x : Op F) (b : Base K Γ) : Prog K.Z K.V (x.Ans × Base K Γ) :=
  (fun r => (r.1.1, (r.1.2, r.2), b.2)) <$> (ofCoins (parties ρ s x b.1.1)).serve K.around b.1.2
def tossOf (x : Tosses.Call Γ.plan) (b : Base K Γ) : Prog K.Z K.V (x.Ans × Base K Γ) := (fun r => (r.1.1, b.1, r.1.2, r.2)) <$>
  (Tosses.steps _ _ true x b.2.1).serve (fun c t => sample (Parts.byParts c t)) b.2.2
variable {ρ s K g}
theorem opL (x : Op F) (z) : (op x).serve (codeL ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> stepOf ρ s K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeL, bottom, serve_map, inl_serve K (fun _ _ => rfl), stepOf]; simp only [Functor.map_map]
theorem opR (x : Op F) (z) : (op x).serve (codeR ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> stepOf ρ s K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeR, bottom, serve_map, inl_serve K (fun _ _ => rfl), stepOf]; simp only [Functor.map_map]
theorem tossL (x) (z) : (prim (.toss x)).serve (codeL ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> tossOf K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeL, bottom, serve_map, closed_serve, tossOf]; simp only [Functor.map_map]
theorem tossR (x) (z) : (prim (.toss x)).serve (codeR ρ s K g) z = (fun r => (r.1, r.2, z.2)) <$> tossOf K x z.1 := by
  refine (serve_call ..).trans ?_
  rw [codeR, bottom, serve_map, closed_serve, tossOf]; simp only [Functor.map_map]
theorem look_eq (b : Base K Γ) : stepOf ρ s K .look b = pure (b.1.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), b) := rfl
theorem keyL (n i j y) (z) : (prim (.key n i j y)).serve (codeL ρ s K g) z = pure ((), z.1, z.2.1.set n i j y, z.2.2) := rfl
theorem keyR (n i j y) (z) : (prim (.key n i j y)).serve (codeR ρ s K g) z = pure ((), z.1, z.2.set n i j y) := rfl

/-! ## Streams -/
variable (g) in
def val (k : Named Γ) (i j : Party G) (x : In G) : Γ.Tag × Dealt := if j ∈ G.C then k.read i j x else g (handle x, x)
/-- More sides have read. -/
def Grow (T T' : Sides G) : Prop := T'.cut = T.cut ∧ (T'.late ↔ T.late) ∧ ∀ i h, T.read i h → T'.read i h
theorem Grow.refl (T : Sides G) : Grow T T := ⟨rfl, .rfl, fun _ _ => id⟩
theorem Grow.trans {T T' T'' : Sides G} (a : Grow T T') (b : Grow T' T'') : Grow T T'' :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun i h r => b.2.2 i h (a.2.2 i h r)⟩
theorem Grow.mark (T : Sides G) (i h) : Grow T (T.mark i h) := ⟨rfl, .rfl, fun _ _ => .inl⟩
/-- The honest peer `j`, from which `i` is cut on the key of `x`. -/
def Off (T : Sides G) (i j : Party G) (x : In G) : Prop := j ∉ G.C ∧ T.cut i (handle x)
def seen (T : Sides G) (i j : Party G) (x : In G) : Sides G := if j ∈ G.C then T else T.mark i (handle x)
theorem grow_seen (T : Sides G) (i j x) : Grow T (seen T i j x) := by unfold seen; split_ifs; exacts [.refl _, .mark ..]
theorem read_seen (T : Sides G) (i) {j} (h : j ∉ G.C) (x) : (seen T i j x).read i (handle x) := by rw [seen, if_neg h]; exact .inr ⟨rfl, rfl⟩
variable (K g) in
def fixedBy (i : Party G) (y : Handle G × In G) (u : Sides G × Own Γ) := ((readBy K i y u).via refuse).via (fixing g)
theorem streamL_on {k : Named Γ} {i j x T U} (h : ¬ Off T i j x) :
    (stream k i j x).serve (fixedBy K g i) (T, U) = pure (val g k i j x, seen T i j x, U) := by
  unfold stream val seen
  split_ifs with c
  · rfl
  · rw [serve_call, fixedBy, readBy, Option.filter, if_neg (by simpa using fun q => h ⟨c, q⟩)]; rfl
theorem streamL_off {k : Named Γ} {i j x T U} (h : Off T i j x) :
    (stream k i j x).serve (fixedBy K g i) (T, U) = (fun r => (r.1, T.mark i (handle x), r.2)) <$> lookup U (i, x) := by
  rw [stream, if_neg h.1, serve_call, fixedBy, readBy, Option.filter, if_pos (by simpa using h.2), Option.elim, via_map, via_map, lookup_via, lookup_via]
theorem streamR {k : Named Γ} {i j x} : ((stream k i j x).via fun y => (.ask (.inr y) .ret : Open K Γ _)).via (fixing g) = pure (val g k i j x) := by
  unfold stream val; split_ifs <;> rfl
theorem readL {x : Prim Γ} {i} (hx : x.reader = some i) (e : ∀ u, primTwo K (.inr x) u = readAll K x u) (e' : ∀ b, bottom ρ s K (.inl (.inr x)) b =
    .ask (.inr x) fun r => .ret (r, b)) (z) : (prim x).serve (codeL ρ s K g) z =
      (fun r => (r.1.1, z.1, r.1.2, r.2)) <$> (keyed x z.2.1).serve (fixedBy K g i) z.2.2 := by
  refine (serve_call ..).trans ?_
  rw [codeL, e']
  show _ <$> ((primL K g (.inr x) z.2).bind _) = _
  rw [primL, e, readAll, hx, via_map, via_map, via_serve, via_serve]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
theorem readR {x : Prim Γ} (e' : ∀ b, bottom ρ s K (.inl (.inr x)) b = .ask (.inr x) fun r => .ret (r, b)) (z) :
    (prim x).serve (codeR ρ s K g) z = (fun r => (r.1, z.1, r.2)) <$>
      ((keyed x z.2).via fun y => (.ask (.inr y) .ret : Open K Γ _)).via (fixing g) := by
  refine (serve_call ..).trans ?_
  rw [codeR, e']
  show _ <$> ((primR K g (.inr x) z.2).bind _) = _
  rw [primR, primThree]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
variable {b : Base K Γ} {k : Named Γ} {T : Sides G} {U : Own Γ} {i j : Party G}
abbrev tagIn (e : Echo) (i j : Party G) (d : Digest G) (x : List ℕ) : In G := .inl (e, i, j, between i j d, x)
theorem tagR (e d x) : (prim (.tag e i j d x)).serve (codeR ρ s K g) (b, k) = pure ((val g k i j (tagIn e i j d x)).1, b, k) := by
  rw [readR fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem testR (e d x t) : (prim (.test e j i d x t)).serve (codeR ρ s K g) (b, k) = pure ((val g k i j (tagIn e j i d x)).1 = t, b, k) := by
  rw [readR fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem encryptR (n m) : (prim (.encrypt n i j m)).serve (codeR ρ s K g) (b, k) = pure (m + (val g k i j (.inr (n, i, j))).2, b, k) := by
  rw [readR fun _ => rfl, keyed, primitives]; simp only [via_map, streamR]; rfl
theorem tagL_on {e d x} (h : ¬ Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeL ρ s K g) (b, k, T, U) =
    pure ((val g k i j (tagIn e i j d x)).1, b, k, seen T i j (tagIn e i j d x), U) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem tagL_off {e d x} (h : Off T i j (tagIn e i j d x)) : (prim (.tag e i j d x)).serve (codeL ρ s K g) (b, k, T, U) =
    (fun r => (r.1.1, b, k, T.mark i (handle (tagIn e i j d x)), r.2)) <$> lookup U (i, tagIn e i j d x) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_off h, Functor.map_map]
theorem encryptL_on {n m} (h : ¬ Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeL ρ s K g) (b, k, T, U) =
    pure (m + (val g k i j (.inr (n, i, j))).2, b, k, seen T i j (.inr (n, i, j)), U) := by
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, streamL_on h]; rfl
theorem encryptL_off {n m} (h : Off T i j (.inr (n, i, j))) : (prim (.encrypt n i j m)).serve (codeL ρ s K g) (b, k, T, U) =
    (fun r => (m + r.1.2, b, k, T.mark i (handle (.inr (n, i, j))), r.2)) <$> lookup U (i, .inr (n, i, j)) := by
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
theorem listR {ι : Type} {f : ι → Code F Γ β} {v : ι → β} (l : List ι) (h : ∀ y ∈ l, (f y).serve (codeR ρ s K g) (b, k) = pure (v y, b, k)) :
    (l.mapM f).serve (codeR ρ s K g) (b, k) = pure (l.map v, b, k) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.mapM_cons, serve_seq, h y (.head _), pure_bind, ih fun y m => h y (.tail _ m), serve_pure, List.map_cons]
theorem listL {Q σ ι : Type} {R : Q → Type} {host : (x : Q) → σ → Prog K.Z K.V (R x × σ)} (put : Sides G → σ) {f : ι → Prog Q R β} {v : ι → β}
    {P : ι → Sides G → Prop} (hP : ∀ y T T', P y T → Grow T T' → P y T') (l : List ι) {T : Sides G}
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
def received (g : Handle G × In G → Γ.Tag × Dealt) (k : Named Γ) (n : Name G) (i : Party G) (sum : Dealt) : Dealt :=
  sum - (((n.1.old.erase i).sort (· ≤ ·)).map fun j => (val g k i j (.inr (n, j, i))).2).sum
theorem receiveR (n sum) : (prim (.receive n i sum)).serve (codeR ρ s K g) (b, k) = pure (received g k n i sum, b, k) := by
  have (l : List (Party G)) : ((l.mapM fun j => (·.2) <$> stream k i j (.inr (n, j, i))).via fun y => (.ask (.inr y) .ret : Open K Γ _)).via (fixing g) =
      pure (l.map fun j => (val g k i j (.inr (n, j, i))).2) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.mapM_cons, via_bind, via_map, streamR, ih, via_pure, map_pure, pure_bind, List.map_cons]
  rw [readR fun _ => rfl, keyed, primitives]; simp only [via_map, this]; rfl
theorem receiveL {n} (sum) (h : ∀ j ∈ n.1.old.erase i, ¬ Off T i j (.inr (n, j, i))) : ∃ T', (prim (.receive n i sum)).serve (codeL ρ s K g) (b, k, T, U) =
    pure (received g k n i sum, b, k, T', U) ∧ Grow T T' := by
  obtain ⟨T', e, q, -⟩ := listL (host := fixedBy K g i) (·, U) (f := fun j => (·.2) <$> stream k i j (.inr (n, j, i)))
    (v := fun j => (val g k i j (.inr (n, j, i))).2) (P := fun _ _ => True) (fun _ _ _ _ _ => trivial) ((n.1.old.erase i).sort (· ≤ ·)) (T := T)
    fun j m T' q => ⟨_, by rw [serve_map, streamL_on fun o => h j ((mem_sort _).1 m) ⟨o.1, q.1 ▸ o.2⟩]; rfl, grow_seen .., trivial⟩
  refine ⟨T', ?_, q⟩
  rw [readL rfl (fun _ => rfl) fun _ => rfl, keyed, primitives]; simp only [serve_map, e]; rfl
end MoulinBlock.EngineWire.Apart
