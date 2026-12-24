import HelpedWhiteout.Witness.RunAlgebra
/-! # What surely holds of a run on fixed oracles -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
variable {G : Setting} {α β : Type} {w : ℕ} (g : (x : Point G) → x.Ans)

/-- Each result of the code `c` and each state of the secrets after it meet `P`. -/
def Vault (c : Code G α) (k : Secrets G) (P : α → Secrets G → Prop) : Prop := ∀ r ∈ (fixed g (c.serve real k)).support, P r.1 r.2
/-- The code gives `v` and keeps the secrets. -/
structure Det (k : Secrets G) (c : Code G α) (v : α) : Prop where eq : fixed g (c.serve real k) = .pure (v, k)
variable {g} {k : Secrets G}
theorem vault_bind {c : Code G α} {f : α → Code G β} {P} (h : Vault g c k fun a k' => Vault g (f a) k' P) : Vault g (c >>= f) k P := by
  intro r hr
  rw [serve_seq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨a, ha, hr⟩ := hr
  exact h a ha r hr
theorem Vault.mono {c : Code G α} {P P'} (h : Vault g c k P) (i : ∀ a k, P a k → P' a k) : Vault g c k P' := fun r hr => i _ _ (h r hr)
theorem Det.vault {c : Code G α} {v P} (h : Det g k c v) (p : P v k) : Vault g c k P := fun r hr => by
  rw [h.eq, PMF.mem_support_pure_iff] at hr; exact hr ▸ p
theorem det_pure (a : α) : Det g k (pure a) a := ⟨rfl⟩
theorem vault_pure {a : α} {P} (p : P a k) : Vault g (pure a) k P := (det_pure a).vault p
theorem vault_map {c : Code G α} {f : α → β} {P} (h : Vault g c k fun a k' => P (f a) k') : Vault g (f <$> c) k P :=
  vault_bind (f := fun a => pure (f a)) (h.mono fun _ _ => vault_pure)
theorem vault_sample {l : PMF α} {P} (h : ∀ a ∈ l.support, P a k) : Vault g (sample l) k P := fun r hr => by
  obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  exact (PMF.mem_support_pure_iff _ _).1 hr ▸ h a ha
theorem Det.bind {c : Code G α} {f : α → Code G β} {v u} (h : Det g k c v) (h' : Det g k (f v) u) : Det g k (c >>= f) u :=
  ⟨by rw [serve_seq, fixed_bind, h.eq, PMF.pure_bind]; exact h'.eq⟩
theorem Det.map {c : Code G α} (f : α → β) {v} (h : Det g k c v) : Det g k (f <$> c) (f v) := h.bind (f := fun a => pure (f a)) (det_pure _)
theorem Det.each {n : ℕ} {f : Fin n → Code G α} {v : Fin n → α} (h : ∀ i, Det g k (f i) (v i)) : Det g k (each n f) v := by
  induction n with
  | zero => exact Subsingleton.elim v Fin.elim0 ▸ det_pure _
  | succ n ih => exact (h 0).bind ((ih fun i => h i.succ).bind (Fin.cons_self_tail v ▸ det_pure _))
theorem Det.row {V : Type} [Zero V] {J : Finset (Party G)} {f : Party G → Code G V} {v : Party G → V} (h : ∀ i, Det g k (f i) (v i)) :
    Det g k (row J f) fun i => if i ∈ J then v i else 0 := Det.each fun i => by split_ifs; exacts [h i, det_pure _]
theorem det_call {x : Hook G} {v} (h : fixed g (real x k) = .pure (v, k)) : Det g k (call x) v := ⟨by rw [serve_call, h]⟩
theorem det_ask (x : Point G) : Det g k (call (Hook.ask x)) (g x) := det_call rfl
theorem det_hash (y : Bytes) : Det g k (hashH y) (g (.h y)) := det_ask (.h y)
theorem det_tag (x : Word G) : Det g k (call (Hook.tag x)) (cellAt g k.key (.word x)) := det_call rfl
theorem det_check (x : Word G) (v : Tag) : Det g k (call (Hook.check x v)) (cellAt g k.key (.word x) = v) := det_call rfl
theorem det_allTrue {J : Finset (Party G)} {x : Party G → Word G} {tag : Party G → Tag}
    (h : ∀ j ∈ J, cellAt g k.key (.word (x j)) = tag j) : Det g k (allTrue J x tag) True := by
  have := (Det.each (g := g) (k := k) (f := fun j => if j ∈ J then call (Hook.check (x j) (tag j)) else pure True) (v := fun _ => True)
    fun j => by split_ifs with m; exacts [eq_true (h j m) ▸ det_check (x j) (tag j), det_pure _]).map (∀ j, · j)
  rwa [eq_true (p := ∀ _ : Party G, True) fun _ => trivial] at this
variable (g) in
/-- The hash of the standard on the oracles. -/
abbrev hashAt (y : Bytes) : Out := g (.h y)
/-- The verifier's test of one signature. -/
def PassAt (H : Bytes → Out) (pk : PK) (msg : Bytes) (s : Sig) : Prop :=
  size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 (H ((readAt H pk msg s).1 ++ w1Encode (readAt H pk msg s).2.1))
theorem det_verified (pk : PK) (f : Output w) : Det g k (verified hashH pk f)
    (∀ i, PassAt (hashAt g) pk f.msg (f.sig i), fun i => readAt (hashAt g) pk f.msg (f.sig i)) := by
  have r (s : Sig) : Det g k (recompute hashH pk f.msg s) (readAt (hashAt g) pk f.msg s) := by
    unfold recompute digest readAt
    refine Det.bind (v := take 64 (hashAt g (take 64 (hashAt g pk.encode) ++ f.msg))) ((det_hash _).bind ((det_hash _).bind ?_))
      ((det_hash _).bind ?_) <;> exact det_pure _
  exact (Det.each (v := fun i => PassAt (hashAt g) pk f.msg (f.sig i)) fun i => (r _).bind ((det_hash _).bind ⟨rfl⟩)).bind
    ((Det.each fun i => r _).bind ⟨rfl⟩)

/-! ## Runs of a coordinator -/
variable (g) in
/-- Each result of the coordinator's code `p`, with the public states and the secrets after it, meets `P`. -/
def Runs (tr : Bytes) (p : Lead G α) (s : Mem G) (k : Secrets G) (P : α → Mem G → Secrets G → Prop) : Prop :=
  Vault g (p.serve (fun x s => step tr s x) s) k fun r k' => P r.1 r.2 k'
variable {tr : Bytes} {s : Mem G}
theorem runs_bind {p : Lead G α} {f : α → Lead G β} {P} (h : Runs g tr p s k fun a s' k' => Runs g tr (f a) s' k' P) :
    Runs g tr (p >>= f) s k P := by rw [Runs, serve_seq]; exact vault_bind h
theorem Runs.mono {p : Lead G α} {P P'} (h : Runs g tr p s k P) (i : ∀ a s k, P a s k → P' a s k) : Runs g tr p s k P' :=
  Vault.mono h fun _ _ => i _ _ _
theorem Runs.bind {p : Lead G α} {f : α → Lead G β} {P P'} (h : Runs g tr p s k P) (h' : ∀ a s k, P a s k → Runs g tr (f a) s k P') :
    Runs g tr (p >>= f) s k P' := runs_bind (h.mono h')
theorem runs_pure {a : α} {P} (p : P a s k) : Runs g tr (pure a) s k P := vault_pure p
theorem runs_call {x : Move G} {P} (h : Vault g (step tr s x) k fun r k' => P r.1 r.2 k') : Runs g tr (call x) s k P := by
  rw [Runs, serve_call]; exact h
theorem runs_ask (x : Point G) {f : x.Ans → Lead G β} {P} (h : Runs g tr (f (g x)) s k P) : Runs g tr (call (Move.ask x) >>= f) s k P :=
  runs_bind (runs_call (((det_ask x).map (·, s)).vault h))
theorem runs_peek {f : Mem G → Lead G β} {P} (h : Runs g tr (f s) s k P) : Runs g tr (call Move.peek >>= f) s k P :=
  runs_bind (runs_call (vault_pure h))
theorem runs_asks {n : ℕ} (f : Fin n → Lead G α) (v : Fin n → α) (h : ∀ i P, P (v i) s k → Runs g tr (f i) s k P) {P} (p : P v s k) :
    Runs g tr (each n f) s k P := by
  induction n with
  | zero => exact runs_pure (Subsingleton.elim v Fin.elim0 ▸ p)
  | succ n ih =>
    exact runs_bind (h 0 _ (runs_bind (ih _ (fun i => v i.succ) (fun i => h i.succ) (runs_pure ((Fin.cons_self_tail v).symm ▸ p)))))
/-- An event that holds on each path, on all oracles, has probability 1. -/
theorem odds_one (𝒜 : Adversary G w) (E : Event G w) (h : ∀ (g : (x : Point G) → x.Ans) a, ∀ y ∈ (dealer a).support,
    Runs g (take 64 (hashAt g (PK.of y.1.a y.1.t).encode)) (𝒜 y.1) .start y.2 fun f s _ =>
      E f (∀ i, PassAt (hashAt g) (.of y.1.a y.1.t) f.msg (f.sig i)) (fun i => readAt (hashAt g) (.of y.1.a y.1.t) f.msg (f.sig i)) s) :
    odds 𝒜 E = 1 := by
  refine le_antisymm (chance_le_one ..) ?_
  rw [odds, vault, chance_on]
  have := lazy_le Point.law (pure true) (play (sample (unif _ >>= dealer)) real (fun b _ => pure b) ((desk (judge E)).run 𝒜))
    (pure false) 1 0 fun g => by
      refine le_trans (PMF.coe_le_one _ _) (le_trans (ge_of_eq ?_) (le_self_add.trans le_self_add))
      rw [one_mul, PMF.apply_eq_one_iff]
      refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun b hb => ?_⟩
      obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
      obtain ⟨a, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
      have v : Vault g ((desk (judge E)).run 𝒜 y.1) y.2 fun b _ => b = true := by
        rw [desk_run]
        exact vault_bind ((det_hash _).vault (vault_bind (Vault.mono (h g a y hy) fun r k e =>
          ((det_verified _ r.1).map _).vault (decide_eq_true e))))
      have hb : b ∈ (fixed g (((desk (judge E)).run 𝒜 y.1).serve real y.2 >>= fun r => pure r.1)).support := hb
      rw [fixed_bind, PMF.mem_support_bind_iff] at hb
      obtain ⟨r, hr, hb⟩ := hb
      exact ((PMF.mem_support_pure_iff _ _).1 hb).trans (v r hr)
  simp only [lazy_pure, PMF.pure_apply, one_mul, add_zero, if_true, Bool.true_eq_false, if_false] at this
  exact (ENNReal.toReal_one.symm.le).trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) this)

/-! ## Rounds, in which each party touches only its own state -/
abbrev Log (G : Setting) := List (Book.Event G.N Dig (Fin 128) (Bytes × Pad G.b) Bytes)
/-- The process, the disk and the tokens of one party. -/
structure View (G : Setting) where
  (proc : Option (Book.Proc G.N Dig (Fin 128) (Bytes × Pad G.b))) (disk : Book.Saved G.N Dig (Fin 128)) (tok : Label G → Share G × Seed)
def view (s : Mem G) (k : Secrets G) (i : Party G) : View G := ⟨s.procs i, s.disk i, fun x => k.token (i, x)⟩
/-- A step of party `i` keeps `Inv`, adds to the log, leaves the other parties alone, and gives `Post`. -/
def After (Inv : Mem G → Secrets G → Prop) (i : Party G) (Post : α → View G → Log G → Prop) (s : Mem G) (k : Secrets G) :
    α → Mem G → Secrets G → Prop := fun r s' k' =>
  Inv s' k' ∧ s.log ⊆ s'.log ∧ (∀ j, j ≠ i → view s' k' j = view s k j) ∧ Post r (view s' k' i) s'.log
theorem runs_each (V : Party G → View G) (y : Party G → Lead G α) (Inv : Mem G → Secrets G → Prop)
    (Post : Party G → α → View G → Log G → Prop) (mono : ∀ i r v l l', l ⊆ l' → Post i r v l → Post i r v l')
    (one : ∀ i s k, Inv s k → view s k i = V i → Runs g tr (y i) s k (After Inv i (Post i) s k))
    (n : ℕ) (e : Fin n → Party G) (inj : Injective e) (s k) (inv : Inv s k) (pre : ∀ i, view s k (e i) = V (e i)) :
    Runs g tr (each n fun i => y (e i)) s k fun r s' k' => Inv s' k' ∧ s.log ⊆ s'.log ∧
      (∀ j, (∀ i, j ≠ e i) → view s' k' j = view s k j) ∧ ∀ i, Post (e i) (r i) (view s' k' (e i)) s'.log := by
  induction n generalizing s k with
  | zero => exact runs_pure ⟨inv, List.Subset.refl _, fun _ _ => rfl, fun i => i.elim0⟩
  | succ n ih =>
    have ne (i : Fin n) : e i.succ ≠ e 0 := inj.ne (Fin.succ_ne_zero i)
    refine (one (e 0) s k inv (pre 0)).bind fun r s₁ k₁ ⟨i₁, l₁, f₁, p₁⟩ => ?_
    refine (ih (fun i => e i.succ) (inj.comp (Fin.succ_injective n)) s₁ k₁ i₁ fun i => (f₁ _ (ne i)).trans (pre _)).bind
      fun v s₂ k₂ ⟨i₂, l₂, f₂, p₂⟩ => runs_pure ⟨i₂, List.Subset.trans l₁ l₂, fun j hj => (f₂ j fun i => hj _).trans (f₁ j (hj 0)), ?_⟩
    refine Fin.cases ?_ p₂
    rw [f₂ _ fun i => (ne i).symm]
    exact mono _ _ _ _ _ l₂ p₁
theorem runs_round (J : Finset (Party G)) (x : Party G → Lead G (Option (Reply G))) (Inv : Mem G → Secrets G → Prop)
    (Post : Party G → Reply G → View G → Log G → Prop) (mono : ∀ i r v l l', l ⊆ l' → Post i r v l → Post i r v l') (inv : Inv s k)
    (one : ∀ i ∈ J, ∀ s' k', Inv s' k' → view s' k' i = view s k i →
      Runs g tr (x i) s' k' (After Inv i (fun r => Post i (r.getD {})) s' k')) :
    Runs g tr (round J x) s k fun r s' k' => Inv s' k' ∧ s.log ⊆ s'.log ∧
      (∀ j ∉ J, view s' k' j = view s k j) ∧ ∀ i ∈ J, Post i (r i) (view s' k' i) s'.log := by
  refine Runs.mono (runs_each (view s k) (fun i => if i ∈ J then (·.getD {}) <$> x i else pure {}) Inv
    (fun i r v l => (i ∉ J → v = view s k i) ∧ (i ∈ J → Post i r v l)) (fun i r v l l' h p => ⟨p.1, fun m => mono _ _ _ _ _ h (p.2 m)⟩)
    (fun i s' k' iv e => ?_) _ id injective_id s k inv fun _ => rfl)
    fun r s' k' h => by exact ⟨h.1, h.2.1, fun j m => (h.2.2.2 j).1 m, fun j m => (h.2.2.2 j).2 m⟩
  split_ifs with m
  · refine runs_bind (f := fun a => pure (Option.getD a {})) ((one i m s' k' iv e).mono fun r _ _ ⟨a, b, c, d⟩ => runs_pure ?_)
    exact ⟨a, b, c, fun n => absurd m n, fun _ => d⟩
  · refine runs_pure ?_
    exact ⟨iv, List.Subset.refl _, fun _ _ => rfl, fun _ => e, fun n => absurd n m⟩
end HelpedWhiteout.Wit
