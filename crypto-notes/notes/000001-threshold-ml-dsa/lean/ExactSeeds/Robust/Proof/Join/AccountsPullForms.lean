import ExactSeeds.Robust.Proof.Join.AccountsDefs
/-! A statement that is read through a map of hands. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common
open RobustTools (Quad Claim Checks Mask Affine)

section OneRing
variable {η η' K : Type} [CommRing K] (φ : η' → η) (x : Claim η K)
theorem eval_pull (q : Quad η K) (u : η') : (pull φ q).eval u = q.eval (φ u) := by
  simp only [Quad.eval, pull, List.map_map, comp_def]
theorem all_pull : (pullClaim φ x).all = x.all.map (Prod.map (pull (Prod.map φ id)) id) := by
  have e : (x.inner.map (pull φ)).mapIdx (fun i q => q.less i) = (x.inner.mapIdx fun i q => q.less i).map (pull (Prod.map φ id)) := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, Quad.less, pull, List.map_map, comp_def]
    rfl
  simp only [Claim.all, pullClaim, e, ← List.map_append, List.zipIdx_map]
theorem products_pull : (pullClaim φ x).products = x.products.map fun y => (y.1, y.2.1 ∘ Prod.map φ id, y.2.2 ∘ Prod.map φ id) := by
  simp only [Claim.products, all_pull, List.flatMap_map, List.map_flatMap, List.map_map, pull, comp_def, Prod.map, id]
theorem plain_pull : (pullClaim φ x).Plain ↔ x.Plain := by simp only [Claim.Plain, products_pull, List.map_eq_nil_iff]
theorem ok_pull {cap : ℕ} : (pullClaim φ x).Ok cap ↔ x.Ok cap := by
  simp only [Claim.Ok, all_pull, products_pull, plain_pull, List.length_map]
  rfl
theorem wires_pull (h : η' × (Mask → K)) (e : ℕ → K) : Prod.map φ id ((pullClaim φ x).wires h e) = x.wires (φ h.1, h.2) e := by
  simp only [Claim.wires, pullClaim, List.length_map, Prod.map, id]
theorem holds_pull (v) : (pullClaim φ x).Holds v ↔ x.Holds (Prod.map φ id v) := by
  simp only [Claim.Holds, all_pull, List.forall_mem_map, Prod.map_fst, eval_pull]
theorem start_pull (ω v x₀) : (pullClaim φ x).start ω v x₀ = x.start ω (Prod.map φ id v) x₀ := by
  simp only [Claim.start, all_pull, products_pull, List.map_map, comp_def, pull, Prod.map_fst, Prod.map_snd, id]
theorem affine_pull {I : Type} {A : Submodule K (η → K)} {A' : Submodule K (η' → K)} (h : ∀ a ∈ A, a ∘ φ ∈ A') {ψ : η × (I → K) → K}
    (k : Affine A ψ) : Affine A' (ψ ∘ Prod.map φ id) := let ⟨a, ha, l, e⟩ := k; ⟨_, h a ha, l, fun u v => e (φ u) v⟩
end OneRing

/-- The same checks on other hands. -/
abbrev other (C : Checks) (η : C.Rg → Type) (F : ∀ c, Submodule (C.K c) (η c → C.K c)) : Checks := { C with η := η, forms := F }
namespace Other
variable {C : Checks} {η : C.Rg → Type} {F : ∀ c, Submodule (C.K c) (η c → C.K c)} (φ : ∀ c, η c → C.η c) (S : C.Statement)
/-- The statement and the hand, read through the map. -/
def pulls : (other C η F).Statement := fun c => pullClaim (φ c) (S c)
def hand (h : (other C η F).Hand) : C.Hand := fun c => (φ c (h c).1, (h c).2)
theorem depth : Checks.depth (pulls (F := F) φ S) = Checks.depth S := rfl
theorem valid (v : Checks.Valid S) : Checks.Valid (pulls (F := F) φ S) := fun c => (ok_pull _ _).2 (v c)
theorem straight (k : ∀ c, ∀ a ∈ C.forms c, a ∘ φ c ∈ F c) (v : Checks.Straight S) : Checks.Straight (pulls (F := F) φ S) := fun c y hy => by
  rw [pulls, all_pull] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  obtain ⟨a, b⟩ := v c z hz
  refine ⟨fun p hp => ?_, affine_pull _ (k c) b⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨affine_pull _ (k c) (a q hq).1, affine_pull _ (k c) (a q hq).2⟩
theorem folded (t : C.Talk) (c) (h : (other C η F).Held c) (n : ℕ) :
    Checks.folded (pulls (F := F) φ S) t c h n = Checks.folded S t c (φ c h.1, h.2) n := by
  induction n with
  | zero => exact (start_pull _ _ _ _ _).trans (congrArg ((S c).start _ · _) (wires_pull _ _ h _))
  | succ n ih => exact congrArg (SeedEngine.Triple.next · _ _ _ _ _ _) ih
theorem used (c n m) : Checks.Used (pulls (F := F) φ S) c n m ↔ Checks.Used S c n m := by
  simp only [Checks.Used, pulls, plain_pull, depth]
  simp only [pullClaim, List.length_map]
theorem delta (t : C.Talk) (c) (h : (other C η F).Held c) : Checks.delta (pulls (F := F) φ S) t c h = Checks.delta S t c (φ c h.1, h.2) := by
  simp only [Checks.delta, folded]
  exact if_congr (plain_pull _ _) rfl rfl
theorem part (t : C.Talk) (h : (other C η F).Hand) : Checks.part (pulls (F := F) φ S) t h = Checks.part S t (hand φ h) := by
  funext c m
  simp only [Checks.part, folded]
  refine if_congr (used φ S c _ m) (if_congr Iff.rfl ?_ rfl) rfl
  simp only [pulls, pullClaim, List.getElem?_map, Option.map_map, comp_def, eval_pull, hand]
theorem sound (h : (other C η F).Hand) (e) : Checks.Sound (pulls (F := F) φ S) h e ↔ Checks.Sound S (hand φ h) e :=
  forall_congr' fun c => (holds_pull _ _ _).trans (by rw [pulls, wires_pull]; rfl)
variable {Q D : Type} {R : Q → Type} (hash : ℕ → D → C.Part → Prog Q R (D × C.Coins))
theorem talk (next : C.Talk → Prog Q R C.Part) (n g t) :
    Checks.talk (pulls (F := F) φ S) hash next n g t = Checks.talk S hash next n g t := by
  induction n generalizing g t with
  | zero => rfl
  | succ n ih =>
    simp only [Checks.talk, ih]
    rfl
theorem prove (h : (other C η F).Hand) (g) : Checks.prove (pulls (F := F) φ S) hash h g = Checks.prove S hash (hand φ h) g := by
  simp only [Checks.prove, part, talk, depth]
  exact if_congr (sound φ S h _) rfl rfl
end Other
end ExactSeeds.Robust.Join.Proof.Acc
