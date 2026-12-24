import Glaze.Game.Quantum.Proof.Argument.SaltedHosts
import Glaze.Game.Proof.Argument.Salts
/-! # Salts as hidden names: the argument is the game with names drawn early -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Cells
open Common hiding Vec under
open Polynomial Function Classical
open _root_.Quantum.Extract (Call)
open Game.Argument hiding runOne one zero Costs
open Game.Argument.Salted (resalt entryOf poolTree Raw halfOf halfRaw madeOf Pays)
open scoped ENNReal
open Game.Argument.Salted (readEntry fold_update withSalts)
variable {Γ : Setting} {α β : Type}
attribute [local irreducible] fold each HashTree.grow rowOf through pointAt poly coeffs held work HashTree.path

theorem long_brief (id : B32) (i : Party Γ.ρ) {b : ℕ} (h : b < 2 ^ 16) : long (brief id i b) = (id, i, b) :=
  congrArg (fun n => (id, i, n)) (Nat.mod_eq_of_lt h)
theorem brief_inj {id : B32} {i : Party Γ.ρ} {b b' : ℕ} (h : b < 2 ^ 16) (h' : b' < 2 ^ 16) (e : brief id i b = brief id i b') : b = b' :=
  congrArg (·.2.2) ((long_brief id i h).symm.trans ((congrArg long e).trans (long_brief id i h')))
/-- The places of a pool. -/
def leafAt (id : B32) (i : Party Γ.ρ) (b : ℕ) (p : Fin 8192) : Place Γ := (brief id i b, .inl p)
def entryAt (id : B32) (i : Party Γ.ρ) {B : ℕ} (n : Fin (B * Γ.ρ.K)) : Place Γ := (brief id i (n / Γ.ρ.K), .inr n.modNat)
def poolOf (h : Place Γ) : B32 × Party Γ.ρ := (h.1.1, h.1.2.1)
theorem leafAt_inj (id : B32) (i : Party Γ.ρ) (b) : Injective (leafAt id i b) := fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)
theorem entryAt_inj (id : B32) (i : Party Γ.ρ) {B : ℕ} (hB : B * Γ.ρ.K < 2 ^ 16) : Injective (entryAt id i (B := B)) := fun n m h => by
  have a := brief_inj ((Nat.div_le_self ..).trans_lt (n.2.trans hB)) ((Nat.div_le_self ..).trans_lt (m.2.trans hB)) (congrArg Prod.fst h)
  have b : n.val % Γ.ρ.K = m.val % Γ.ρ.K := congrArg Fin.val (Sum.inr.inj (congrArg Prod.snd h))
  exact Fin.ext (by rw [← Nat.div_add_mod n Γ.ρ.K, a, b, Nat.div_add_mod])
/-- Values set at the leaves of all blocks of a pool. -/
theorem fold_leaves {X : Type} (id : B32) (i : Party Γ.ρ) {B : ℕ} (hB : B < 2 ^ 16) (v : Fin B → Fin 8192 → X) (g : Place Γ → X) :
    let g' := fold B (fun b => fold 8192 fun p g => update g (leafAt id i b p) (v b p)) g
    (∀ (b : Fin B) p, g' (leafAt id i b p) = v b p) ∧ ∀ c, (∀ (b : Fin B) p, c ≠ leafAt id i b p) → g' c = g c :=
  have this (c) := fold_apply (u := fun b : Fin B => fold 8192 fun p g => update g (leafAt id i b p) (v b p))
    (D := fun b c => ∃ p, c = leafAt id i b p) (v := fun b c => c.2.elim (v b) fun _ => v b 0)
    (fun b g _ ⟨p, h⟩ => h ▸ (fold_update (leafAt_inj id i b) _ g).1 p)
    (fun b g c h => (fold_update (leafAt_inj id i b) _ g).2 c fun p a => h ⟨p, a⟩)
    (fun b b' _ ⟨_, a⟩ ⟨_, a'⟩ => Fin.ext (brief_inj (b.2.trans hB) (b'.2.trans hB) (congrArg Prod.fst (a.symm.trans a')))) g c
  ⟨fun b p => (this _).1 b ⟨p, rfl⟩, fun c h => (this c).2 fun b ⟨p, a⟩ => h b p a⟩
theorem each_still {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} {s : σ}
    (e : ∀ j, lawWith h (f j) s = .pure (v j, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [each_zero, lawWith_pure]; exact congrArg (fun w => PMF.pure (w, s)) (Subsingleton.elim ..)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih fun j => e j.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)

theorem tied_fst {σ τ : Type} {Inv : σ → τ → Prop} {p : PMF (Prop × σ)} {p' : PMF (Prop × τ)}
    (c : Tied (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) p p') : mean p (fun r => ind r.1) ≤ mean p' fun r => ind r.1 := by
  simpa using c.mean_fst_le (fun _ _ c => c.1) ind_le_one

/-! ## Reads -/
variable {G : (z : All Γ) → z.Ans}
/-- The host of the argument's code. -/
def flat (G : (z : All Γ) → z.Ans) (z : Ora₃ Γ) (u : Unit) : PMF (z.Ans × Unit) := .pure (seen G {} z, u)
theorem seen_leaf (a : Short Γ) (p v s) : seen G {} (.leaf (long a) p v s) = narrow (G (.inr (cellAt (.inl (a, p, v)) (some s)))) := by
  unfold seen; rw [Bench.read, short_long]; rfl
theorem seen_entries (a : Short Γ) (k : Fin Γ.ρ.K) (v s) :
    seen G {} (.entries (long a) k v s) = narrow (G (.inr (cellAt (.inr (a, k, v)) (some s)))) := by
  unfold seen; rw [Bench.read, dif_pos k.2, short_long]; rfl
theorem early_read (hG : ∀ z, G z ∈ z.law.support) (z : Ora₃ Γ) (T) : lawWith (boxed G earlyLock) (rd z) ((), T) = .pure (seen G {} z, (), T) := by
  induction z using call_cases with
  | leaf a p v s => rw [rd_leaf, lawWith_map, early_ask, PMF.pure_map, seen_leaf]
  | entries a k v s => rw [rd_entries, lawWith_map, early_ask, PMF.pure_map, seen_entries]
  | plain z h =>
    obtain ⟨y, m, e, -⟩ := h
    rw [rd_plain (e _ rfl rfl), lawWith_map, boxed_near G hG, PMF.pure_map, seen, e _ rfl rfl]
    cases y <;> rfl
theorem early_reads (hG : ∀ z, G z ∈ z.law.support) (p : Code₃ Γ α) (T) :
    lawWith (boxed G earlyLock) (rds p) ((), T) = (lawWith (flat G) p ()).map fun r => (r.1, (), T) := by
  rw [rds, lawWith_via]
  exact (lawWith_abs (fun u => (u, T)) (fun z u => (PMF.pure_map ..).trans (early_read hG z T).symm) p ()).symm

/-! ## A commitment -/
section Pool
variable (id : B32) (i : Party Γ.ρ) (B : ℕ) (e : ℕ → Leaf)
/-- The commitment, with each salt drawn where it is used. -/
def drawnPool : Code₃ Γ Made := do
  let blocks ← each B fun b => do
    let x ← sample (sealing (e 0).1.κ)
    let y ← each 8192 fun p => sample (Common.unif B24) >>= fun s => (s, ·) <$> ora₃ (.leaf (id, i, b) p (valuesAt x p) s)
    (resalt x fun p => (y p).1, ·) <$> front (id, i, b) (fun p => (y p).2) fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)
  let leaves ← each (B * Γ.ρ.K) fun n => sample (Common.unif B24) >>= readEntry id i B e blocks n
  madeOf B e blocks leaves <$> poolTree B (fun b => (blocks b).2.digest) fun n => (leaves n).2
theorem commit_drawn : (commitPool id i B e).Same (drawnPool id i B e) := by
  refine .left (each_same fun b => ?_) _
  conv_lhs => rw [Salted.sealing_resalt]
  refine (Prog.Same.sample_bind _ _ _).trans (.trans (.right _ fun t => Prog.Same.sample_map _ _ _) (.trans (Prog.Same.sample_swap _ _ _)
    (.right _ fun x => .symm (.trans ((each_draws _ _).left _) (.of_eq ?_)))))
  simp only [each_unif, LawfulMonad.bind_assoc, each_map, bind_map_left, Sealed.commit, _root_.map_bind]
  rfl
/-- What a party keeps of a pool in the two games, where `nm` holds the names drawn so far. -/
structure Kin (nm : Place Γ → Option B24) (M : Made) (m : Half) : Prop where
  B : M.B = m.B
  values : M.values = m.values
  tree : M.tree = m.tree
  lacks : ∀ b, m.block b = none → M.block b = none
  block : ∀ (n : Fin (m.B * Γ.ρ.K)) z, m.block (n / Γ.ρ.K) = some z → ∃ t s, M.block (n / Γ.ρ.K) = some (resalt z.1 t, z.2.2) ∧
    (∀ p, nm (leafAt id i (n / Γ.ρ.K) p) = some (t p)) ∧ M.leaf n = (fun c => (m.values n).entries c - held z.1.col c, s) ∧
    nm (entryAt id i n) = some s
def Names (nm : Place Γ → Option B24) (_ : Unit) (s : Unit × Kept Γ) : Prop := ∀ h, s.2 (.name h) = nm h
theorem names_new (hG : ∀ z, G z ∈ z.law.support) {nm s} (h : Names nm () s) (x : Filled Γ) (new : nm (place x) = none) {γ : Type}
    {p : B24 → Code₃ Γ γ} {f : B24 → γ} (hp : ∀ t, lawWith (flat G) (p t) () = .pure (f t, ())) :
    Tied (fun r r' => ∃ t, r.1 = f t ∧ r'.1 = narrow (G (.inr (cellAt x (some t)))) ∧ Names (update nm (place x) (some t)) () r'.2)
      (lawWith (flat G) (sample (Common.unif B24) >>= p) ()) (lawWith (boxed G earlyLock) (hide x) s) := by
  rw [lawWith_sample_seq, funext hp, early_new G x ((h _).trans new)]
  refine Tied.maps (f := fun t => (f t, ())) _ fun t => ⟨t, rfl, rfl, fun c => ?_⟩
  by_cases a : c = place x
  · subst a; dsimp only; rw [update_self, update_self]
  · dsimp only
    rw [update_of_ne a, update_of_ne fun b => a (by cases b; rfl)]
    exact h c
theorem names_reads (hG : ∀ z, G z ∈ z.law.support) {nm s} (h : Names nm () s) (p : Code₃ Γ α) :
    Tied (fun r r' => r.1 = r'.1 ∧ Names nm () r'.2) (lawWith (flat G) p ()) (lawWith (boxed G earlyLock) (rds p) s) := by
  rw [early_reads hG]
  exact .right (Tied.mono (Coupled.refl _) fun _ _ e => ⟨e ▸ rfl, h⟩)
theorem commit_early (hG : ∀ z, G z ∈ z.law.support) (hB : B * Γ.ρ.K < 2 ^ 16) (hK : 0 < Γ.ρ.K) {nm s} (h : Names nm () s)
    (new : ∀ c, poolOf c = (id, i) → nm c = none) :
    Tied (fun r y => ∃ nm', Names nm' () y.2 ∧ Kin id i nm' r.1 (halfOf B e y.1) ∧ ∀ c, poolOf c ≠ (id, i) → nm' c = nm c)
      (lawWith (flat G) (drawnPool id i B e) ()) (lawWith (boxed G earlyLock) (keyedRaw id i B e) s) := by
  have hB' : B < 2 ^ 16 := (Nat.le_mul_of_pos_right B hK).trans_lt hB
  refine (tied_each (Inv := Names) (Rel := fun b (r : Sealed × Front) (r' : Sealed × (Fin 8192 → Seed) × Front) => r = (resalt r'.1 r.1.salt, r'.2.2))
    (Pre := fun b g => ∀ p, g (leafAt id i b p) = none) (u := fun b r => fold 8192 fun p g => update g (leafAt id i b p) (some (r.1.salt p)))
    (fun b b' r g ne pre p => ((fold_update (leafAt_inj id i b) _ g).2 _ fun _ h =>
      ne (Fin.ext (brief_inj (b'.2.trans hB') (b.2.trans hB') (congrArg Prod.fst h))).symm).trans (pre p))
    (fun b g _ s pre t => Tied.draw _ fun x => ?_) (fun b p => new _ rfl) h).seq ?_
  · refine (tied_each (Inv := Names) (Rel := fun _ (y : B24 × Seed) d => y.2 = d) (Pre := fun p g => g (leafAt id i b p) = none)
      (u := fun p y g => update g (leafAt id i b p) (some y.1))
      (fun p p' d g ne pre => (update_of_ne (fun h => ne (leafAt_inj id i b h).symm) ..).trans pre)
      (fun p g _ s pre t => (names_new hG t (.inl (brief id i b, p, valuesAt x p)) pre (f := fun t => (t, seen G {} (.leaf (id, i, b) p (valuesAt x p) t)))
        (p := fun s => (s, ·) <$> ora₃ (.leaf (id, i, b) p (valuesAt x p) s)) fun _ => PMF.pure_bind ..).mono ?_) pre t).seq ?_
    · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨t, rfl, rfl, c⟩
      exact ⟨by rw [← long_brief id i (b.2.trans hB'), seen_leaf], c⟩
    rintro ⟨y, _⟩ ⟨ds, s⟩ ⟨same, t⟩
    obtain rfl : (fun p => (y p).2) = ds := funext same
    exact Tied.fmap ((names_reads hG t _).mono fun r r' c => ⟨by rw [c.1]; rfl, c.2⟩)
  rintro ⟨bl₀, _⟩ ⟨bl, s⟩ ⟨same, t⟩
  have lf := fold_leaves id i hB' (fun b p => some ((bl₀ b).1.salt p)) nm
  dsimp only at same t ⊢
  have hb : bl₀ = Salted.lift B (fun b => (bl₀ b).1.salt) bl := funext same
  refine (tied_each (Inv := Names) (Rel := fun n (r : (Opened × B24) × Seed) d => r.1.1 = entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n ∧ r.2 = d)
    (Pre := fun n g => g (entryAt id i n) = none) (u := fun n r g => update g (entryAt id i n) (some r.1.2))
    (fun n n' d g ne pre => (update_of_ne (fun h => ne (entryAt_inj id i hB h).symm) ..).trans pre)
    (fun n g _ s pre t => ?_) (fun n => (lf.2 _ fun _ _ h => Sum.inr_ne_inl (congrArg Prod.snd h)).trans (new _ rfl)) t).seq ?_
  · have en : entryOf (Γ := Γ) B e bl₀ n = entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n := by rw [hb, Salted.entryOf_lift]
    refine (names_new hG t (.inr (brief id i (n / Γ.ρ.K), n.modNat, entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n)) pre
      (f := fun t => ((entryOf (Γ := Γ) B e bl₀ n, t), seen G {} (.entries (id, i, n / Γ.ρ.K) (n % Γ.ρ.K) (entryOf (Γ := Γ) B e bl₀ n) t)))
      (p := readEntry id i B e bl₀ n) fun _ => PMF.pure_bind ..).mono ?_
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨t, rfl, rfl, c⟩
    exact ⟨⟨en, by rw [← long_brief id i ((Nat.div_le_self ..).trans_lt (n.2.trans hB)), en]; exact seen_entries _ n.modNat ..⟩, c⟩
  rintro ⟨l₀, _⟩ ⟨l, s⟩ ⟨same', t⟩
  obtain rfl : (fun n => (l₀ n).2) = l := funext fun n => (same' n).2
  have en := fold_update (entryAt_inj id i hB) (fun n => some (l₀ n).1.2)
    (fold B (fun b => fold 8192 fun p g => update g (leafAt id i b p) (some ((bl₀ b).1.salt p))) nm)
  have dg : (fun b => (bl₀ b).2.digest) = fun b => (bl b).2.2.digest := funext fun b => by rw [same b]
  refine Tied.fmap (dg ▸ (names_reads hG t _).mono fun r r' c => ⟨_, c.2, ⟨rfl, rfl, c.1, fun b hb => ?_, fun n z hz => ?_⟩, fun c hc =>
    (en.2 c fun _ a => hc (a ▸ rfl)).trans (lf.2 c fun _ _ a => hc (a ▸ rfl))⟩)
  · by_cases lt : b < B
    · cases (dif_pos lt).symm.trans hb
    · exact dif_neg lt
  · have lt : n.val / Γ.ρ.K < B := (Fin.divNat (m := B) n).2
    obtain rfl : bl ⟨_, lt⟩ = z := Option.some.inj ((dif_pos lt).symm.trans hz)
    refine ⟨_, (l₀ n).1.2, (dif_pos lt).trans (congrArg some (same _)), fun p => (en.2 _ fun _ h => Sum.inl_ne_inr (congrArg Prod.snd h)).trans
      (lf.1 ⟨_, lt⟩ p), (dif_pos n.2).trans (Prod.ext ((same' n).1.trans ?_) rfl), en.1 n⟩
    unfold entryOf; rw [dif_pos lt]; rfl

/-! ## An opening -/
variable {id i}
theorem prove_early (hG : ∀ z, G z ∈ z.law.support) {M m} {T : Kept Γ} (h : Kin id i (fun c => T (.name c)) M m) (c : FullClaim Γ) (r : ℤ) :
    lawWith (boxed G earlyLock) (keyedProve m id i c r) ((), T) = (lawWith (flat G) (M.prove id i c r) ()).map fun y => (y.1, (), T) := by
  simp only [keyedProve, Made.prove, h.B, h.values, h.tree]
  by_cases able : Able m.B (m.values c.n) c r
  swap
  · rw [dif_neg able]; erw [dif_neg able]; rw [lawWith_pure, lawWith_pure, PMF.pure_map]
  rw [dif_pos able]; erw [dif_pos able]
  rcases hz : m.block (c.n / Γ.ρ.K) with _ | z
  · rw [h.lacks _ hz, Option.elim_none, Option.elim_none, lawWith_pure, lawWith_pure, PMF.pure_map]
  obtain ⟨t, s, blk, lv, lf, en⟩ := h.block ⟨c.n, able.1⟩ z hz
  have en := early_show G (h := (brief id i (c.n / Γ.ρ.K), .inr (Fin.modNat ⟨c.n, able.1⟩))) en
  have loop (π : Proof) : lawWith (boxed G earlyLock) (each 8192 (showAt (brief id i (c.n / Γ.ρ.K)) π)) ((), T) =
      .pure ((withSalts t π).shown, (), T) := each_still fun p => by
    simp only [showAt, withSalts]
    rcases π.shown p with _ | y
    · rfl
    · exact (lawWith_map ..).trans ((congrArg (PMF.map _) (early_show G (lv p))).trans (PMF.pure_map ..))
  simp only [blk, lf, Option.elim_some, keyedOpen, Salted.resalt_prove, lawWith_map, lawWith_seq, en, PMF.pure_bind, early_reads hG,
    PMF.bind_map, PMF.map_bind, comp_def, loop, PMF.pure_map, lawWith_pure]
  rfl

/-! ## The run -/
def Early (s : (Noted Γ × (B32 × Party Γ.ρ → Option Made)) × Unit) (t : (Noted Γ × Halves Γ) × Unit × Kept Γ) : Prop :=
  s.1.1 = t.1.1 ∧ (∀ x, Option.Rel (Kin x.1 x.2 fun c => t.2.2 (.name c)) (s.1.2 x) (t.1.2 x)) ∧
    ∀ c, poolOf c ∉ t.1.1.committed → t.2.2 (.name c) = none
theorem Kin.congr {nm nm' M m} (h : Kin id i nm M m) (e : ∀ c, poolOf c = (id, i) → nm' c = nm c) : Kin id i nm' M m :=
  ⟨h.B, h.values, h.tree, h.lacks, fun n z hz => let ⟨t, s, a, b, c, d⟩ := h.block n z hz
    ⟨t, s, a, fun p => (e _ rfl).trans (b p), c, (e _ rfl).trans d⟩⟩
end Pool
theorem early_use (hG : ∀ z, G z ∈ z.law.support) (hK : 0 < Γ.ρ.K) {C cap} {n : Noted Γ} {x} (ok : n.Allows C cap x) {M m T}
    (h : Early ((n, M), ()) ((n, m), (), T)) :
    Tied (fun r r' => r.1.1 = r'.1.1 ∧ Early ((n.after x, r.1.2), ()) ((n.after x, r'.1.2), r'.2))
      (lawWith (flat G) (arguing n x M) ()) (lawWith (boxed G earlyLock) (keyedUse n x m) ((), T)) := by
  cases x with
  | commit id i B e =>
    refine Tied.fmap ?_
    rw [commit_drawn]
    refine (commit_early id i B e hG ok.2.2.2.1 hK (nm := fun c => T (.name c)) (fun _ => rfl) fun c hc => h.2.2 c (hc ▸ ok.2.1)).mono ?_
    rintro r y ⟨nm, names, kin, off⟩
    obtain rfl := funext names
    refine ⟨congrArg HashTree.top kin.tree, rfl, fun x => ?_, fun c hc => (off c fun a => hc (.inl a)).trans (h.2.2 c fun a => hc (.inr a))⟩
    by_cases a : x = (id, i)
    · subst a; simp only [update_self]; exact .some kin
    · simp only [update_of_ne a]
      exact Salted.rel_mono (h.2.1 x) fun _ _ k => k.congr fun c hc => off c (hc ▸ a)
  | accept r B => exact Tied.ret ⟨rfl, rfl, h.2⟩
  | prove id i c r =>
    refine Tied.fmap ?_
    have := h.2.1 (id, i)
    rcases hm : m (id, i) with _ | m₁ <;> simp only [hm] at this
    · rw [Salted.rel_none this]; exact Tied.ret ⟨rfl, rfl, h.2⟩
    · obtain ⟨m₀, e, k⟩ := Salted.rel_some this
      rw [e, Option.elim_some, Option.elim_some, prove_early hG k]
      exact .right (Tied.mono (Coupled.refl _) fun _ _ e => ⟨e ▸ rfl, rfl, h.2⟩)
  | verify r c o =>
    refine Tied.fmap ?_
    rw [early_reads hG]
    exact .right (Tied.mono (Coupled.refl _) fun _ _ e => ⟨e ▸ rfl, rfl, h.2⟩)
theorem zero_le_early (row : Γ.ρ ∈ rows) (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Plays Γ) : truly (zero C cap) D id ≤
    (Hop.Keyed.early (N := B24) lies fun _ => Common.unif Dig).chance ((saltLayer C cap).run fun _ => D) := by
  have hK : 0 < Γ.ρ.K := by
    have : ∀ ρ ∈ rows, 0 < ρ.K := by simp [rows]
    exact this _ row
  rw [truly_eq, early_eq]
  refine le_trans (ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (lazy_le_of_support _ _ _ _ _ fun G hG => ?_)) (chance_box C cap () earlyLock D).ge
  rw [mean_keyed, run_zero, fixed_reads]
  refine le_trans (mean_map _ (·, ()) fun r : Prop × Unit => ind r.1).ge ?_
  rw [← law_fixed, mean_lawWith_map, mean_lawWith_serve]
  refine tied_fst (Tied.run (Inv := Early) (o := fun _ => false) (h := Common.under (flat G) _) ?_ (Prog.Calls.none D 0)
    ⟨rfl, fun _ => .none, fun _ _ => rfl⟩)
  rintro x ⟨⟨n, M⟩, _⟩ ⟨⟨_, m⟩, _, T⟩ - h
  obtain rfl : n = _ := h.1
  refine Coupled.map ?_
  rcases x with z | x
  · refine Tied.fmap (Tied.fmap ?_)
    rw [early_read hG, ora₃, lawWith_call]
    exact Coupled.pure ⟨rfl, h⟩
  · simp only [keyedHost, serving]
    split_ifs with ok
    exacts [Tied.fmap (early_use hG hK ok h), Tied.ret ⟨rfl, h⟩]

end Glaze.Game.Quantum.Argument.Cells
