import Ml87.Glaze.Centred.Game.Proof.Argument.SaltsRel
-- A copy of `Glaze.Centred.Game.Proof.Argument.SaltsCommit` at the constants of ML-DSA-87.
/-! # Salted leaves that are hidden: a commitment -/
noncomputable section
namespace Glaze.Game.Argument.Salted
open Common hiding Vec
open Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type} (id : B32) (i : Party Γ.ρ) (B : Shape) (e : ℕ → Leaf)
attribute [local irreducible] fold each HashTree.grow rowOf through pointAt poly coeffs held

def entryOf (blocks : Fin B.blocks → Sealed × Front) (n : ℕ) : Opened := fun c =>
  (e n).entries c - (if h : n / B.K < B.blocks then some (blocks ⟨_, h⟩) else none).elim 0 fun y => held y.1.col c
def madeOf (blocks : Fin B.blocks → Sealed × Front) (leaves : Fin B.size → (Opened × B24) × Seed) (tree : HashTree Dig) : Made :=
  ⟨B, e, fun b => if h : b < B.blocks then some (blocks ⟨b, h⟩) else none, fun n => if h : n < B.size then (leaves ⟨n, h⟩).1 else 0, tree⟩
def poolTree (ds : Fin B.blocks → Seed) (leaves : Fin B.size → Seed) : Code₃ Γ (HashTree Dig) :=
  HashTree.grow (fun l r => ora₃ (.tree l r)) (depth B) (poolLeaves B.blocks _ ds leaves)
def readEntry (blocks : Fin B.blocks → Sealed × Front) (n : Fin B.size) (salt : B24) : Code₃ Γ ((Opened × B24) × Seed) :=
  ((entryOf B e blocks n, salt), ·) <$> ora₃ (.entries (id, i, n / B.K) (n % B.K) (entryOf B e blocks n) salt)
/-- The commitment with given salts. -/
def commitWith (a : Fin B.blocks → Fin 8192 → B24) (t : Fin B.size → B24) : Code₃ Γ Made := do
  let blocks ← each B.blocks fun b => do let x ← sample (sealing (e 0).1.κ); (resalt x (a b), ·) <$> (resalt x (a b)).commit (id, i, b)
  let leaves ← each B.size fun n => readEntry id i B e blocks n (t n)
  madeOf B e blocks leaves <$> poolTree B (fun b => (blocks b).2.digest) fun n => (leaves n).2
theorem sealing_resalt (κ) : sealing κ = (Common.unif _).bind fun t => (sealing κ).map (resalt · t) := ext_mean fun g => by
  simp only [sealing, mean_bind, mean_bind', mean_pure', mean_map, resalt, mean_const]
  exact (mean_congr _ fun _ _ => (mean_congr _ fun _ _ => mean_comm _ _ _).trans (mean_comm _ _ _)).trans (mean_comm _ _ _)
theorem commit_same : (commitPool id i B e).Same (sample (Common.unif _) >>= fun a => sample (Common.unif _) >>= commitWith id i B e a) := by
  have : commitPool id i B e = (each B.blocks fun b => sample (sealing (e 0).1.κ) >>= fun x => (x, ·) <$> x.commit (id, i, b)) >>= fun blocks =>
      (each B.size fun n => sample (Common.unif B24) >>= readEntry id i B e blocks n) >>= fun leaves =>
      madeOf B e blocks leaves <$> poolTree B (fun b => (blocks b).2.digest) fun n => (leaves n).2 := rfl
  rw [this, ← each_unif B.blocks, ← each_unif B.size]
  have blocks : (each B.blocks fun b => sample (sealing (e 0).1.κ) >>= fun x => (x, ·) <$> x.commit (id, i, (b : ℕ))).Same
      (sample (each B.blocks fun _ => Common.unif _) >>= fun a => each B.blocks fun b => sample (sealing (e 0).1.κ) >>= fun x =>
        (resalt x (a b), ·) <$> (resalt x (a b)).commit (id, i, (b : ℕ))) := by
    refine .trans (each_same fun b => ?_) (each_draws _ fun b t => sample (sealing (e 0).1.κ) >>= fun x =>
      (resalt x t, ·) <$> (resalt x t).commit (id, i, (b : ℕ)))
    conv_lhs => rw [sealing_resalt]
    exact (Prog.Same.sample_bind _ _ _).trans (.right _ fun t => Prog.Same.sample_map _ _ _)
  refine (blocks.left _).trans ?_
  rw [bind_assoc]
  refine .right _ fun a => .trans (.right _ fun bl => ?_) (Prog.Same.sample_comm _ _ fun (t : Fin B.size → B24) bl =>
    (each B.size fun n => readEntry id i B e bl n (t n)) >>= fun leaves =>
      madeOf B e bl leaves <$> poolTree B (fun b => (bl b).2.digest) fun n => (leaves n).2).symm
  rw [← bind_assoc]; exact (each_draws _ _).left _

abbrev Raw (Γ : Setting) (B : Shape) := (Fin B.blocks → Sealed × (Fin 8192 → Seed) × Front) × (Fin B.size → Seed) × HashTree Dig
def halfRaw : Pen Γ (Raw Γ B) := do
  let blocks ← each B.blocks fun b => do
    let x ← sample (sealing (e 0).1.κ); let ds ← each 8192 fun _ => sample (Common.unif Seed)
    (x, ds, ·) <$> reading (front (id, i, b) ds fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
  let leaves ← each B.size fun _ => sample (Common.unif Seed)
  (blocks, leaves, ·) <$> reading (poolTree B (fun b => (blocks b).2.2.digest) leaves)
def halfOf (y : Raw Γ B) : Half :=
  ⟨B, e, fun b => if h : b < B.blocks then some (y.1 ⟨b, h⟩) else none, fun n => if h : n < B.size then y.2.1 ⟨n, h⟩ else 0, y.2.2⟩
theorem half_same : (halfPool id i B e).Same (halfOf B e <$> halfRaw id i B e) := by
  simp only [halfRaw, map_bind, Functor.map_map]
  exact .bind (each_same fun b => .right _ fun x => (each_sample _ _).symm.left _) fun _ => (each_sample _ _).symm.left _

/-! ## The two loops -/
def leafLab (b : Fin B.blocks) (p : Fin 8192) : Lab Γ := ((id, i, b), .inl p)
def entryLab (n : Fin B.size) : Lab Γ := ((id, i, n / B.K), .inr (n % B.K))
theorem entryLab_inj : Injective (entryLab id i B) := fun n m h => by
  simp only [entryLab, Prod.mk.injEq, true_and, Sum.inr.injEq] at h
  exact Fin.ext (by rw [← Nat.div_add_mod n B.K, h.1, h.2, Nat.div_add_mod])
theorem entryLab_small (hB : B.size < 2 ^ 16) (n) : entryLab id i B n ∈ Small Γ :=
  ⟨(Nat.div_le_self ..).trans_lt (n.2.trans hB), fun _ h => Sum.inr.inj h ▸ (Nat.mod_le ..).trans_lt (n.2.trans hB)⟩
theorem leafLab_small (hB : B.blocks < 2 ^ 16) (b p) : leafLab id i B b p ∈ Small Γ := ⟨b.2.trans hB, fun _ h => by cases h⟩
def lift (a : Fin B.blocks → Fin 8192 → B24) (blocks : Fin B.blocks → Sealed × (Fin 8192 → Seed) × Front) (b : Fin B.blocks) : Sealed × Front :=
  (resalt (blocks b).1 (a b), (blocks b).2.2)
theorem entryOf_lift (a blocks n) : entryOf B e (lift B a blocks) n = entryOf B e (lift B 0 blocks) n := by
  unfold entryOf; split_ifs <;> rfl
def hideBlock (b : Fin B.blocks) (x : Sealed) (ds : Fin 8192 → Seed) : Cells Γ → Cells Γ :=
  fold 8192 fun p g => update g (leafLab id i B b p) (some (leafCell (id, i, b) x (ds p) p))
def hideEntry (blocks : Fin B.blocks → Sealed × (Fin 8192 → Seed) × Front) (n : Fin B.size) (d : Seed) (g : Cells Γ) : Cells Γ :=
  update g (entryLab id i B n) (some (entryCell (id, i, n / B.K) (n % B.K) (entryOf B e (lift B 0 blocks) n) d))
def hideBlocks (blocks : Fin B.blocks → Sealed × (Fin 8192 → Seed) × Front) : Cells Γ → Cells Γ :=
  fold B.blocks fun b => hideBlock id i B b (blocks b).1 (blocks b).2.1
def hidePool (H : Cells Γ) (y : Raw Γ B) : Cells Γ :=
  fold B.size (fun n => hideEntry id i B e y.1 n (y.2.1 n)) (hideBlocks id i B y.1 H)
theorem fold_update {L X : Type} [DecidableEq L] {n : ℕ} {l : Fin n → L} (inj : Injective l) (v : Fin n → X) (g : L → X) :
    (∀ j, fold n (fun j g => update g (l j) (v j)) g (l j) = v j) ∧
      ∀ c, (∀ j, c ≠ l j) → fold n (fun j g => update g (l j) (v j)) g c = g c :=
  have this (c) := fold_apply (u := fun j g => update g (l j) (v j)) (D := fun j c => c = l j) (v := fun j _ => v j)
    (fun _ _ _ h => h ▸ update_self ..) (fun _ _ _ h => update_of_ne h ..) (fun _ _ _ a b => inj (a.symm.trans b)) g c
  ⟨fun j => (this _).1 j rfl, fun c h => (this c).2 h⟩
theorem leafLab_inj (b) : Injective (leafLab id i B b) := fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)
theorem leafLab_block {b b' p p'} (h : leafLab id i B b p = leafLab id i B b' p') : b = b' := Fin.ext (congrArg (·.1.2.2) h)
theorem hideBlocks_apply (blocks) (g : Cells Γ) :
    (∀ b p, hideBlocks id i B blocks g (leafLab id i B b p) = some (leafCell (id, i, b) (blocks b).1 ((blocks b).2.1 p) p)) ∧
      ∀ c, (∀ b p, c ≠ leafLab id i B b p) → hideBlocks id i B blocks g c = g c :=
  have this (c) := fold_apply (u := fun b => hideBlock id i B b (blocks b).1 (blocks b).2.1) (D := fun b c => ∃ p, c = leafLab id i B b p)
    (v := fun b c => c.2.elim (fun p => some (leafCell (id, i, b) (blocks b).1 ((blocks b).2.1 p) p)) fun _ => none)
    (fun b g _ ⟨p, h⟩ => h ▸ (fold_update (leafLab_inj id i B b) _ g).1 p)
    (fun b g c h => (fold_update (leafLab_inj id i B b) _ g).2 c fun p a => h ⟨p, a⟩)
    (fun _ _ _ ⟨_, a⟩ ⟨_, b⟩ => leafLab_block id i B (a.symm.trans b)) g c
  ⟨fun b p => (this _).1 b ⟨p, rfl⟩, fun c h => (this c).2 fun b ⟨p, a⟩ => h b p a⟩

variable {σ : Lab Γ → B24} {k : Table₃ Γ}
/-- The tables fit, and the book holds the salted points that it held at the start. -/
def Kept (σ : Lab Γ → B24) (k : Table₃ Γ) (g : Cells Γ) (T : Table₃ Γ) (u : Book Γ × Table₃ Γ) : Prop :=
  Tabs g σ T u ∧ ∀ y, salted y ≠ none → u.1.table y = k y
theorem Kept.fresh {g T u} (t : Kept σ k g T u) {c} (new : g c = none) {f : Seed → B24 → Σ z : Ora₃ Γ, z.Ans}
    (hf : ∀ d s, salted (f d s).1 = some (c, s)) (free : ∀ y, salted y = some (c, σ c) → k y = none) {p : Code₃ Γ Seed}
    (hp : T (f 0 (σ c)).1 = none → lawWith (oracle Γ) p T =
      (Common.unif Seed).map fun d => (d, update T (f d (σ c)).1 (some (f d (σ c)).2))) :
    Tied (fun r r' => r.1 = r'.1 ∧ Kept σ k (update g c (some (f r'.1))) r.2 r'.2) (lawWith (oracle Γ) p T)
      (lawWith (pen Γ) (sample (Common.unif Seed)) u) := by
  have this (d) := t.1.hide new (hf d) ((t.2 _ (by simp [hf])).trans (free _ (hf ..)))
  rw [hp (this 0).1, lawWith_sample]
  exact Tied.maps _ fun d => ⟨rfl, (this d).2, t.2⟩
theorem read_entry (b : Name Γ) (n x s) (T : Table₃ Γ) (h : T (entryCell b n x 0 s).1 = none) : lawWith (oracle Γ) (ora₃ (.entries b n x s)) T =
    (Common.unif Seed).map fun d => (d, update T (entryCell b n x d s).1 (some (entryCell b n x d s).2)) :=
  (lawWith_call ..).trans (ro_none _ h)
theorem calls_front (b : Name Γ) (l t) : (front b l t).Calls (fun z => (salted z).isSome) 0 :=
  Prog.Calls.bind_le (a := 0) (b := 0) (calls_grow (fun l r => .call_zero (x := Ora₃.node l r) rfl _) _ _)
    (fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) le_rfl
theorem calls_tree (ds l) : (poolTree (Γ := Γ) B ds l).Calls (fun z => (salted z).isSome) 0 :=
  calls_grow (fun l r => .call_zero (x := Ora₃.tree l r) rfl _) _ _
theorem commit_tied (hB : B.size < 2 ^ 16) (hK : 0 < B.K) {H T u} (t : Kept σ k H T u) (new : ∀ c, c.pool = (id, i) → H c = none)
    (free : ∀ y c, salted y = some (c, σ c) → c.pool = (id, i) → c ∈ Small Γ → k y = none) :
    let a b p := σ (leafLab id i B b p)
    Tied (fun r y => r.1 = madeOf B e (lift B a y.1.1) (fun n => ((entryOf B e (lift B 0 y.1.1) n, σ (entryLab id i B n)), y.1.2.1 n))
        y.1.2.2 ∧ Kept σ k (hidePool id i B e H y.1) r.2 y.2)
      (lawWith (oracle Γ) (commitWith id i B e a fun n => σ (entryLab id i B n)) T) (lawWith (pen Γ) (halfRaw id i B e) u) := by
  intro a
  have hB' : B.blocks < 2 ^ 16 := (Nat.le_mul_of_pos_right B.blocks hK).trans_lt hB
  refine (Tied.each (Inv := Kept σ k) (Rel := fun b r (r' : Sealed × (Fin 8192 → Seed) × Front) => r = (resalt r'.1 (a b), r'.2.2))
    (Pre := fun b g => ∀ p, g (leafLab id i B b p) = none) (u := fun b r' => hideBlock id i B b r'.1 r'.2.1)
    (fun b b' r' g ne pre p => ((fold_update (leafLab_inj id i B b) _ g).2 _ fun _ h => ne (leafLab_block id i B h).symm).trans (pre p))
    (fun b g T u pre t => Tied.draw _ fun x => ?_) (fun b p => new _ rfl) t).seq ?_
  · rw [Sealed.commit, map_bind]
    refine (Tied.each (Inv := Kept σ k) (Rel := fun _ d d' => d = d') (Pre := fun p g => g (leafLab id i B b p) = none)
      (u := fun p d g => update g (leafLab id i B b p) (some (leafCell (id, i, b) x d p)))
      (fun p p' d g ne pre => (update_of_ne (fun h => ne (leafLab_inj id i B b h).symm) ..).trans pre)
      (fun p g T u pre t => t.fresh pre (f := fun d => leafCell (id, i, b) x d p) (fun _ _ => rfl)
        (fun y h => free y _ h rfl (leafLab_small id i B hB' b p)) fun h => (lawWith_call ..).trans (ro_none _ h)) pre t).seq ?_
    rintro ⟨ds, T⟩ ⟨ds', u⟩ ⟨same, t⟩
    obtain rfl : ds = ds' := funext same
    refine Tied.fmap ((t.1.plain (calls_front (id, i, (b : ℕ)) ds fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))
      t.2).mono fun r r' c => ⟨congrArg (resalt x (a b), ·) c.1, ?_⟩)
    exact c.2
  rintro ⟨bl₀, T⟩ ⟨bl, u⟩ ⟨same, t⟩
  obtain rfl : bl₀ = lift B a bl := funext same
  refine (Tied.each (Inv := Kept σ k) (Rel := fun n r d => r = ((entryOf B e (lift B 0 bl) n, σ (entryLab id i B n)), d))
    (Pre := fun n g => g (entryLab id i B n) = none) (u := hideEntry id i B e bl)
    (fun n n' d g ne pre => (update_of_ne (fun h => ne (entryLab_inj id i B h).symm) ..).trans pre)
    (fun n g T u pre t => ?_) (fun n => ((hideBlocks_apply id i B bl H).2 _ fun _ _ h => Sum.inr_ne_inl (congrArg Prod.snd h)).trans (new _ rfl)) t).seq ?_
  · dsimp only; rw [readEntry, entryOf_lift B e a bl, lawWith_map]
    refine .left ((t.fresh pre (f := entryCell (id, i, n / B.K) (n % B.K) (entryOf B e (lift B 0 bl) n)) (fun _ _ => rfl)
      (fun y h => free y _ h rfl (entryLab_small id i B hB n)) ?_).mono fun r r' c => ⟨by rw [c.1], c.2⟩)
    exact read_entry _ _ _ _ _
  rintro ⟨l₀, T⟩ ⟨l, u⟩ ⟨same, t⟩
  obtain rfl : l₀ = fun n : Fin B.size => ((entryOf B e (lift B 0 bl) n, σ (entryLab id i B n)), l n) := funext same
  exact Tied.fmap ((t.1.plain (calls_tree ..) t.2).mono fun r r' c => ⟨by rw [c.1], c.2⟩)

end Glaze.Game.Argument.Salted
