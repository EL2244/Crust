import LargeFew.Proof.Wire.Sampled.Cells
import LargeTables.Proof.Signer.Sampled.Games

/-! # Noise that is read early is the noise of the game with exact draws -/
noncomputable section
namespace LargeFew.Wire.Sampling
open Common Common.KeyOnly Function Classical Finset Ends
open MoulinTables (Name Shares Shift)
open LargeTables (exactNoise)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {α β σ τ : Type} {g : Bytes → Out} {C C' : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key}

theorem and_left {Rel : α → β → Prop} {l : PMF α} {l' : PMF β} {E : α → Prop} (c : Coupled Rel 1 0 l l') (h : ∀ a ∈ l.support, E a) :
    Coupled (fun a b => Rel a b ∧ E a) 1 0 l l' := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun a => if E a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b ⟨r, e⟩, zero_le]
theorem each_fresh {Z W : Type} (law : Z → PMF W) (d : W) {n : ℕ} (z : Fin n → Z) (inj : Injective z) (S : Fin n → Prop) [DecidablePred S] (U : Tab fun _ : Z => W)
    (h : ∀ i, U (z i) = none) : Coupled (fun r v => r.1 = v ∧ (∀ i, ¬ S i → r.2 (z i) = some (v i)) ∧ ∀ c, (∀ i, c ≠ z i) → r.2 c = U c) 1 0
      (lawWith (ro law) (each n fun i => if S i then pure d else call (z i)) U) (each n fun i => if S i then pure d else law (z i)) := by
  induction n generalizing U with
  | zero => exact .pure ⟨rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    rw [each_cons, each_succ, lawWith_seq]
    have first : Coupled (fun r v => r.1 = v ∧ (¬ S 0 → r.2 (z 0) = some v) ∧ ∀ c, c ≠ z 0 → r.2 c = U c) 1 0
        (lawWith (ro law) (if S 0 then pure d else call (z 0)) U) (if S 0 then pure d else law (z 0)) := by
      split_ifs with c
      · exact .pure ⟨rfl, fun e => (e c).elim, fun _ _ => rfl⟩
      · rw [lawWith_call, ro_none _ (h 0), ← PMF.map_id (law (z 0)), PMF.map_comp]
        exact coupled_self _ fun a _ => ⟨rfl, fun _ => by simp, fun c e => tab_ne _ e _⟩
    refine bind₀ first ?_
    rintro ⟨_, U'⟩ v ⟨rfl, a, b⟩
    rw [bind_pure_comp, lawWith_map]
    refine Coupled.map ((ih (z ∘ Fin.succ) (inj.comp (Fin.succ_injective _)) (S ∘ Fin.succ) U' fun i =>
      (b _ (inj.ne (Fin.succ_ne_zero i))).trans (h _)).mono ?_ le_rfl le_rfl)
    rintro ⟨_, U''⟩ w ⟨rfl, a', b'⟩
    refine ⟨rfl, fun i => Fin.cases (fun e => (b' _ fun i => inj.ne (Fin.succ_ne_zero i).symm).trans (a e)) a' i, fun c e => (b' c fun i => e _).trans (b c (e 0))⟩
theorem resample {γ : Type} {a b : ℕ} (μ : PMF γ) (z : Fin a × Fin b) (F : (Fin a → Fin b → γ) → ℝ≥0∞) :
    mean (each a fun _ => each b fun _ => μ) F = mean μ fun d => mean (each a fun _ => each b fun _ => μ) fun δ => F (update δ z.1 (update (δ z.1) z.2 d)) := by
  rw [mean_each_update _ z.1, mean_each_update _ z.2]
  refine mean_congr _ fun d _ => ?_
  rw [mean_each_update _ z.1 fun δ => F (update δ z.1 (update (δ z.1) z.2 d))]
  simp only [update_idem, update_self]
theorem fold_resample {γ : Type} {a b : ℕ} (μ : PMF γ) (f : σ → Fin a × Fin b → γ → PMF σ) (l : List (Fin a × Fin b)) (nd : l.Nodup) (s : σ) :
    ((each a fun _ => each b fun _ => μ).bind fun δ => l.foldlM (fun s z => f s z (δ z.1 z.2)) s) = l.foldlM (fun s z => μ.bind (f s z)) s := by
  induction l generalizing s with
  | nil => exact PMF.bind_const ..
  | cons z l ih =>
    have nd' := List.nodup_cons.1 nd
    have same (δ : Fin a → Fin b → γ) (d) (s) : l.foldlM (fun s y => f s y (update δ z.1 (update (δ z.1) z.2 d) y.1 y.2)) s = l.foldlM (fun s y => f s y (δ y.1 y.2)) s := by
      have out := nd'.1
      clear ih nd nd'
      induction l generalizing s with
      | nil => rfl
      | cons y l ih =>
        have ne : y ≠ z := fun e => out (e ▸ List.mem_cons_self)
        have : update δ z.1 (update (δ z.1) z.2 d) y.1 y.2 = δ y.1 y.2 := by
          by_cases e : y.1 = z.1
          · rw [e, update_self, update_of_ne fun e' => ne (Prod.ext e e')]
          · rw [update_of_ne e]
        simp only [List.foldlM_cons, this, ih _ fun m => out (List.mem_cons_of_mem _ m)]
    refine ext_mean fun φ => ?_
    simp only [List.foldlM_cons, bind, mean_bind]
    rw [resample μ z]
    refine mean_congr _ fun d _ => ?_
    simp only [update_self, same]
    rw [mean_comm]
    exact mean_congr _ fun s' _ => by rw [← ih nd'.2, mean_bind]

abbrev Moves (R : Rings p) := Fin p.most → Slot R → Fin p.T₂ → Shift
def shift (y : Named R) (δ : Moves R) : Named R := { y with split := fun n => let z := n.unpair.2.unpair
  if h : z.1 < p.most ∧ z.2 < R.κ then { y.split n with move₁ := fun t => (δ ⟨_, h.1⟩ ⟨_, h.2⟩ t).1, move₂ := fun t => (δ ⟨_, h.1⟩ ⟨_, h.2⟩ t).2 } else y.split n }
def relay (μ : PMF Shift) : (x : Bytes ⊕ Move R) → Player R (Ans R x)
  | .inr (.hand a x y) => do call (R := Ans R) (.inr (.hand a x (shift y (← sample (each p.most fun _ => each R.κ fun _ => each p.T₂ fun _ => μ)))))
  | x => call (R := Ans R) x
theorem moving_eq (μ) (A : Player R α) : moving μ A = A.via (relay μ) := by
  unfold moving
  refine congrArg (Prog.via · A) (funext fun x => ?_)
  rcases x with x | x
  · rfl
  · cases x <;> rfl
/-- The desk after a Commit with the noise v. -/
def stored (x : p.Req) (n : Name) (W : Desk R) (v : Fin p.T₂ → Pair) : Desk R :=
  ⟨marked (insert (x, n) W.book.committed) W.book, W.named, noised (update W.vault.noise x (update (W.vault.noise x) n v)) W.vault⟩
/-- One Commit, with the law L for the noise. -/
def commits (x : p.Req) (W : Desk R) (z : Fin p.most × Slot R) (L : PMF (Fin p.T₂ → Pair)) : PMF (Desk R) := let n := nameOf x.attempts z.1 z.2
  if n ∈ x.allAttempts ∧ (x, n) ∉ W.book.committed then L.map (stored x n W) else .pure W
variable (C) in
def exact (y : Named R) (X : Name → Pair) (x : p.Req) (z : Fin p.most × Slot R) : PMF (Fin p.T₂ → Pair) := let n := nameOf x.attempts z.1 z.2
  each p.T₂ fun t => if t ∈ corrupt C x n then pure 0 else ((y.split n).fixed (corrupt C x n) n).noise n X t
theorem fold_commits (y : Named R) (X x) (l : List (Fin p.most × Slot R)) (W : Desk R) (hk : W.book.key ≠ none) (hh : ∃ a, (a, x) ∈ W.book.handed) (hX : W.vault.nonces = X) :
    (hashed g (l.foldlM (fun W z => (·.2) <$> booked C Cs Q key True (.commit x (nameOf x.attempts z.1 z.2) (y.split (nameOf x.attempts z.1 z.2))) W) W)).Same
      (sample (l.foldlM (fun W z => commits x W z (exact C y X x z)) W)) := by
  induction l generalizing W with
  | nil => exact (Prog.Same.sample_pure _ pure).symm
  | cons z l ih =>
    rw [List.foldlM_cons, List.foldlM_cons, hashed_bind, ← bind_pure (sample (_ >>= _))]
    refine Prog.Same.trans ?_ (Prog.Same.sample_bind _ _ _).symm
    have one : (hashed g ((·.2) <$> booked C Cs Q key True (.commit x (nameOf x.attempts z.1 z.2) (y.split (nameOf x.attempts z.1 z.2))) W)).Same
        (sample (commits x W z (exact C y X x z))) := by
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
      subst hX
      rw [booked_eq (g := g), step_some hk, commits]
      simp only [Book.act, hh, true_and]
      split_ifs
      · simp only [serve_map, vault, serve_call, Ends.served, hashed, via_map, via_sample, Functor.map_map, Vault.answer]
        rw [← bind_pure_comp, ← bind_pure (sample (PMF.map _ _))]
        refine (Prog.Same.sample_bind _ _ _).trans (Prog.Same.trans (Prog.Same.right _ fun v => Prog.Same.sample_pure _ _) (Prog.Same.sample_map _ _ _).symm)
      · exact (Prog.Same.sample_pure _ pure).symm
    refine (one.left _).trans (Prog.Same.sample_right _ fun W' hW => (ih W' ?_ ?_ ?_).trans (.of_eq (bind_pure _).symm))
    all_goals
      unfold commits at hW; dsimp only at hW; split_ifs at hW
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hW; assumption
      · rw [(PMF.mem_support_pure_iff ..).1 hW]; assumption
theorem wired_hand (a x y) (D : Desk R) (T : Cells R) : under (ro Table.law) (wired g C C' Cs Q key) (.inr (.hand a x y)) (D, T) = if Goes Q D.book a x then
      ((univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => commits x W z (exact C ((D.named x).getD y) D.vault.nonces x z))
        ⟨D.book.handing a x, update D.named x (some ((D.named x).getD y)), D.vault⟩).bind fun W =>
        (lawWith (ro Table.law) (message C C' Cs key W.vault ((D.named x).getD y) x a) T).map fun r => (some r.1, W, r.2)
    else .pure (none, D, T) := by
  simp only [under, wired, move]
  rw [booked_hand]
  by_cases c : Goes Q D.book a x
  · rw [if_pos c, if_pos c]
    simp only [pure_bind, if_true]
    rw [hashed_bind, (fold_commits _ D.vault.nonces x _ ⟨D.book.handing a x, _, D.vault⟩ c.1 ⟨a, Set.mem_insert ..⟩ rfl).left _ _ _ T, lawWith_sample_seq, PMF.map_bind]
    refine congrArg _ (funext fun W => ?_)
    erw [hashed_message (f := fun m => (some m, W))]
    rw [lawWith_map, PMF.map_comp]; rfl
  · rw [if_neg c, if_neg c]; simp only [pure_bind, if_false]; exact PMF.pure_map ..

variable {μ : PMF Shift}
variable (p) in
/-- A move of the centre, and then the exact draw. -/
def blurred (μ : PMF Shift) (a : Shares) : PMF Pair := μ.bind (exactNoise p.dev a)
variable (C μ) in
def allLaw (y : Named R) (X : Name → Pair) (x : p.Req) (n : Name) : PMF (Fin p.T₂ → Pair) :=
  each p.T₂ fun t => if t ∈ corrupt C x n then pure 0 else blurred p μ (shareOf C y X x n t)
theorem moved_fold (y : Named R) (X x) (W : Desk R) : ((each p.most fun _ => each R.κ fun _ => each p.T₂ fun _ => μ).bind fun δ =>
    (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => commits x W z (exact C (shift y δ) X x z)) W) =
    (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => commits x W z (allLaw C μ y X x (nameOf x.attempts z.1 z.2))) W := by
  let E (z : Fin p.most × Slot R) (d : Fin p.T₂ → Shift) : PMF (Fin p.T₂ → Pair) := each p.T₂ fun t =>
    if t ∈ corrupt C x (nameOf x.attempts z.1 z.2) then pure 0 else exactNoise p.dev (shareOf C y X x (nameOf x.attempts z.1 z.2) t) (d t)
  have e (δ : Moves R) (z) : exact C (shift y δ) X x z = E z (δ z.1 z.2) := by
    have : (shift y δ).split (nameOf x.attempts z.1 z.2) = LargeTables.Signer.Sampling.shifted (y.split (nameOf x.attempts z.1 z.2)) (δ z.1 z.2) := by
      simp only [shift, nameOf, Nat.unpair_pair, Fin.is_lt, and_self, dite_true, Fin.eta]; rfl
    simp only [exact, this, LargeTables.Signer.Sampling.fx, LargeTables.Signer.Sampling.noise_eq]; rfl
  simp only [e]
  rw [fold_resample _ (fun W z d => commits x W z (E z d)) _ (nodup_toList _)]
  congr 1; funext W z
  have : (each p.T₂ fun _ => μ).bind (E z) = allLaw C μ y X x (nameOf x.attempts z.1 z.2) := by
    rw [← Ladder.each_bind (fun _ => μ) fun t d => if t ∈ corrupt C x (nameOf x.attempts z.1 z.2) then pure 0 else exactNoise p.dev (shareOf C y X x _ t) d]
    unfold allLaw; congr 1; funext t; split_ifs; exacts [PMF.bind_const .., rfl]
  simp only [commits]
  split_ifs
  · rw [← this, PMF.map_bind]
  · exact PMF.bind_const ..
variable (C) in
/-- The cells hold the noise of all honest makers of the attempt n. -/
def Done (y : Named R) (X : Name → Pair) (x : p.Req) (n : Name) (W : Desk R) (U : Spots p) : Prop := (x, n) ∈ W.book.committed ∧
  ∀ t ∉ corrupt C x n, U (spot C y X x n t) = some (W.vault.noise x n t) ∧ trim t (W.vault.noise x n t) = W.vault.noise x n t
def Equal (x : p.Req) (n : Name) (W W' : Desk R) (U U' : Spots p) : Prop := ((x, n) ∈ W'.book.committed ↔ (x, n) ∈ W.book.committed) ∧
  W'.vault.noise x n = W.vault.noise x n ∧ ∀ t a, U' (x, n, t, a) = U (x, n, t, a)
theorem trim_support {y : Named R} {X x n t} {u : Pair} (h : u ∈ (blurred p μ (shareOf C y X x n t)).support) : trim t u = u := by
  obtain ⟨d, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  unfold trim; split_ifs with c
  · rfl
  · exact Prod.ext (funext fun i => ((LargeTables.Signer.Sampling.off_panels h).1 i (if_neg (by simpa using c))).symm) rfl
theorem all_fresh (y : Named R) (X x) (l : List (Fin p.most × Slot R)) (nd : l.Nodup) (W : Desk R) (U : Spots p)
    (h : ∀ z ∈ l, (x, nameOf x.attempts z.1 z.2) ∉ W.book.committed ∧ ∀ t a, U (x, nameOf x.attempts z.1 z.2, t, a) = none) :
    Coupled (fun r W' => (∃ K N, W' = alter K N W.named W) ∧ (∀ z ∈ l, nameOf x.attempts z.1 z.2 ∈ x.allAttempts → Done C y X x (nameOf x.attempts z.1 z.2) W' r.2) ∧
        ∀ x' n, (x' = x → ∀ z ∈ l, n ≠ nameOf x.attempts z.1 z.2) → Equal x' n W W' U r.2) 1 0
      (lawWith (ro (spotLaw (blurred p μ))) (l.foldlM (fun _ z => (fun _ => ()) <$> allStep C y X x z) ()) U)
      (l.foldlM (fun W z => commits x W z (allLaw C μ y X x (nameOf x.attempts z.1 z.2))) W) := by
  induction l generalizing W U with
  | nil => exact .pure ⟨⟨_, _, rfl⟩, nofun, fun _ _ _ => ⟨.rfl, rfl, fun _ _ => rfl⟩⟩
  | cons z l ih =>
    have nd' := List.nodup_cons.1 nd
    have apart {z'} (hz : z' ∈ l) : nameOf x.attempts z'.1 z'.2 ≠ nameOf x.attempts z.1 z.2 := fun e =>
      nd'.1 ((Prod.ext (Fin.ext (nameOf_inj e).1) (Fin.ext (nameOf_inj e).2) : z' = z) ▸ hz)
    rw [List.foldlM_cons, List.foldlM_cons, lawWith_seq, lawWith_map]
    have one : Coupled (fun r W' => (∃ K N, W' = alter K N W.named W) ∧ (nameOf x.attempts z.1 z.2 ∈ x.allAttempts → Done C y X x (nameOf x.attempts z.1 z.2) W' r.2) ∧
        ∀ x' n, (x' = x → n ≠ nameOf x.attempts z.1 z.2) → Equal x' n W W' U r.2) 1 0
        (lawWith (ro (spotLaw (blurred p μ))) (allStep C y X x z) U) (commits x W z (allLaw C μ y X x (nameOf x.attempts z.1 z.2))) := by
      obtain ⟨h₁, h₂⟩ := h z List.mem_cons_self
      simp only [allStep, commits, h₁, not_false_eq_true, and_true]
      generalize nameOf x.attempts z.1 z.2 = n at h₁ h₂
      split_ifs with c
      swap; · exact .pure ⟨⟨_, _, rfl⟩, fun e => (c e).elim, fun _ _ _ => ⟨.rfl, rfl, fun _ _ => rfl⟩⟩
      rw [← PMF.map_id (lawWith _ _ _)]
      intro F F' h1 hF
      rw [mean_map, mean_map, mean_congr (allLaw C μ y X x n) (g' := fun v => if v ∈ (allLaw C μ y X x n).support then F' (stored x n W v) else 1)
        fun v hv => (if_pos hv).symm]
      refine each_fresh (spotLaw (blurred p μ)) 0 (spot C y X x n) (fun t t' e => by simpa [spot] using (by simpa [spot] using e : _ ∧ _).1) (· ∈ corrupt C x n) U
        (fun t => h₂ ..) _ _ h1 ?_
      rintro ⟨_, U'⟩ v ⟨rfl, a, b⟩
      split_ifs with hv
      swap; · exact h1 _
      refine hF _ _ ⟨⟨_, _, rfl⟩, fun _ => ⟨.inl rfl, fun t ht => ?_⟩, fun x' n' ne => ⟨?_, ?_, fun t s => b _ fun i e => ?_⟩⟩
      · have := Ladder.each_support hv t
        rw [if_neg ht] at this
        simp only [stored, noised, update_self]
        exact ⟨a t ht, trim_support this⟩
      · simp only [stored, marked, Set.mem_insert_iff, Prod.mk.injEq, or_iff_right_iff_imp]
        exact fun e => (ne e.1 e.2).elim
      · simp only [stored, noised]
        by_cases e : x' = x
        · subst e; rw [update_self, update_of_ne (ne rfl)]
        · rw [update_of_ne e]
      · simp only [spot, Prod.mk.injEq] at e; exact ne e.1 e.2.1
    change Coupled _ 1 0 ((PMF.map _ _).bind _) ((commits ..).bind _)
    rw [PMF.bind_map]
    refine bind₀ one ?_
    rintro ⟨_, U'⟩ _ ⟨⟨K, N, rfl⟩, a, b⟩
    refine (ih nd'.2 _ U' fun z' hz => ?_).mono ?_ le_rfl le_rfl
    · have := b x _ fun _ => apart hz
      exact ⟨this.1.not.2 (h z' (List.mem_cons_of_mem _ hz)).1, fun t s => (this.2.2 t s).trans ((h z' (List.mem_cons_of_mem _ hz)).2 t s)⟩
    rintro ⟨_, U''⟩ _ ⟨⟨K', N', rfl⟩, a', b'⟩
    refine ⟨⟨K', N', rfl⟩, fun z' hz m => (List.mem_cons.1 hz).elim (fun e => ?_) fun e => a' z' e m, fun x' n ne => ?_⟩
    · subst e
      have e := b' x _ fun _ z'' hz'' => (apart hz'').symm
      have d := a m
      exact ⟨e.1.2 d.1, fun t ht => by rw [e.2.1]; exact ⟨(e.2.2 ..).trans (d.2 t ht).1, (d.2 t ht).2⟩⟩
    · have e := b x' n fun q => ne q z List.mem_cons_self
      have e' := b' x' n fun q z' hz => ne q z' (List.mem_cons_of_mem _ hz)
      exact ⟨e'.1.trans e.1, e'.2.1.trans e.2.1, fun t s => (e'.2.2 t s).trans (e.2.2 t s)⟩
theorem own_known {ν} (y : Named R) (X x a) (ha : a ∉ C) (W : Desk R) (U : Spots p) (h : ∀ n ∈ x.allAttempts, Done C y X x n W U) (l : List (Place R)) (V : Vault p) :
    ∃ V', lawWith (ro (spotLaw ν)) (l.foldlM (ownStep C y X x a) V) U = .pure (V', U) ∧ (∀ N, noised N V' = noised N V) ∧
      ∀ n t, (V.noise x n t = W.vault.noise x n t ∨ ∃ z ∈ l, Mine x a z ∧ nm x z = n ∧ z.2.2 = t) → V'.noise x n t = W.vault.noise x n t := by
  induction l generalizing V with
  | nil => exact ⟨V, rfl, fun _ => rfl, fun n t e => e.resolve_right (by simp)⟩
  | cons z l ih =>
    rw [List.foldlM_cons, lawWith_seq, ownStep]
    split_ifs with c
    · have d := (h _ c.1).2 z.2.2 (by simp only [corrupt, mem_filter, c.2, ha, and_false, not_false_eq_true])
      rw [lawWith_map, lawWith_call, ro_some _ d.1, PMF.pure_map, PMF.pure_bind]
      obtain ⟨V', e₁, e₂, e₃⟩ := ih (put x (nm x z) z.2.2 V (W.vault.noise x (nm x z) z.2.2))
      refine ⟨V', e₁, fun N => e₂ N, fun n t e => e₃ n t ?_⟩
      by_cases q : nm x z = n ∧ z.2.2 = t
      · obtain ⟨rfl, rfl⟩ := q; exact .inl (by simp only [put, update_self, d.2])
      rcases e with e | ⟨z', m, u⟩
      · refine .inl (Eq.trans ?_ e)
        simp only [put, update_self]
        by_cases q' : n = nm x z
        · subst q'; rw [update_self, update_of_ne fun e => q ⟨rfl, e.symm⟩]
        · rw [update_of_ne q']
      · exact (List.mem_cons.1 m).elim (fun e => (q (e ▸ u.2)).elim) fun m => .inr ⟨z', m, u⟩
    · rw [lawWith_pure, PMF.pure_bind]
      obtain ⟨V', e₁, e₂, e₃⟩ := ih V
      exact ⟨V', e₁, e₂, fun n t e => e₃ n t (e.imp id fun ⟨z', m, u⟩ => ⟨z', (List.mem_cons.1 m).resolve_left (by rintro rfl; exact c u.1), u⟩)⟩

variable (C) in
/-- What holds for a name, before and after its first hand-off. -/
def Pending (u : Stand R) (U : Spots p) (W : Desk R) (x : p.Req) : Prop :=
  (u.2 x = none ∧ u.1.named x = none ∧ W.named x = none ∧ ∀ n, (x, n) ∉ W.book.committed ∧ ∀ t a, U (x, n, t, a) = none) ∨
  ∃ X y y', u.2 x = some X ∧ u.1.named x = some y ∧ W.named x = some y' ∧ y'.points = y.points ∧ y'.above = y.above ∧ ∀ n ∈ x.allAttempts, Done C y X x n W U
variable (C Q) in
def Beside (m : (Stand R × Cells R) × Spots p) (e : Desk R × Cells R) : Prop := m.1.2 = e.2 ∧ (∃ K N M, e.1 = alter K N M m.1.1.1) ∧ m.1.1.1.book.Stocked C Q ∧
  ∀ x, Pending C m.1.1 m.2 e.1 x
def naming (x : p.Req) (y : Named R) (r : α × Desk R × Cells R) : α × Desk R × Cells R := (r.1, { r.2.1 with named := update r.2.1.named x (some y) }, r.2.2)
theorem tail (F : Fine R C Cs C') {u : Stand R} {T U} {W : Desk R} {a x y₀ ν} (c : Goes Q u.1.book a x) (st : u.1.book.Stocked C Q)
    (hW : ∃ K N M, W = alter K N M ⟨u.1.book.handing a x, u.1.named, u.1.vault⟩) (d : ∀ n ∈ x.allAttempts, Done C ((u.1.named x).getD y₀) ((u.2 x).getD u.1.vault.nonces) x n W U)
    (rest : ∀ x' ≠ x, Pending C u U W x') :
    Coupled (fun r r' => ∀ y' : Named R, y'.points = ((u.1.named x).getD y₀).points → y'.above = ((u.1.named x).getD y₀).above →
        r.1 = (naming x y' r').1 ∧ Beside C Q r.2 (naming x y' r').2) 1 0
      ((lawWith (ro (spotLaw ν)) ((univ : Finset (Place R)).toList.foldlM (ownStep C ((u.1.named x).getD y₀) ((u.2 x).getD u.1.vault.nonces) x a) u.1.vault >>= fun V =>
        sample ((lawWith (ro Table.law) (message C C' Cs key V ((u.1.named x).getD y₀) x a) T).map fun r => (some r.1, handed u a x y₀ V, r.2))) U).map
          fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (ro Table.law) (message C C' Cs key W.vault ((u.1.named x).getD y₀) x a) T).map fun r => (some r.1, W, r.2)) := by
  obtain ⟨z, hz⟩ := c.2.1.2.1
  obtain ⟨V, e₁, e₂, e₃⟩ := own_known (ν := ν) _ _ x a (st.stock a _ (c.2.2.2.2.1 (.inl ⟨z, hz, rfl⟩))).1 W U d (univ : Finset (Place R)).toList u.1.vault
  obtain ⟨K, N, M, rfl⟩ := hW
  rw [lawWith_seq, e₁, PMF.pure_bind, lawWith_sample, PMF.map_comp, PMF.map_comp,
    message_congr (V := V) (V' := (alter K N M ⟨u.1.book.handing a x, u.1.named, u.1.vault⟩).vault) (congrArg Vault.nonces (e₂ N)).symm (congrArg Vault.kits (e₂ N)).symm rfl rfl fun n hn t ht => ?_]
  · refine coupled_self _ fun r _ y' h₁ h₂ => ⟨rfl, rfl, ⟨K, N, update M x (some y'), ?_⟩, handing_stocked st c.2, fun x' => ?_⟩
    · simp only [comp_apply, alter, handed, e₂, naming]
    · by_cases q : x' = x
      · subst q; exact .inr ⟨_, (u.1.named x').getD y₀, y', by simp only [comp_apply, handed, update_self] <;> rfl, by simp only [comp_apply, handed, update_self],
          by simp only [naming, update_self], h₁, h₂, d⟩
      · have := rest x' q
        simp only [Pending, comp_apply, handed, naming, update_of_ne q] at this ⊢; exact this
  · obtain ⟨w, m, rfl⟩ := mem_image.1 hn
    have lt := (mem_range.1 (mem_product.1 m).2).trans_le (F.rings.slots _ _ c.2.1.1.2).2
    exact (e₃ _ t (.inr ⟨(w.1, ⟨w.2, lt⟩, t), mem_toList.2 (mem_univ _), ⟨hn, ht⟩, rfl, rfl⟩)).symm
theorem all_maps {γ : Type} {Rel : α → β → Prop} {l : PMF α} (π : PMF γ) {k : γ → PMF β} {f : γ → β → β} (c : Coupled (fun a b => ∀ δ, Rel a (f δ b)) 1 0 l (π.bind k)) :
    Coupled Rel 1 0 l (π.bind fun δ => (k δ).map (f δ)) := fun F F' h1 hF => by
  refine (c F (fun b => ⨅ δ, F' (f δ b)) h1 fun a b r => le_iInf fun δ => hF _ _ (r δ)).trans ?_
  simp only [one_mul, add_zero, mean_bind, mean_map]
  exact mean_mono _ fun δ _ => mean_mono _ fun b _ => iInf_le _ δ
theorem fold_named (x : p.Req) (M) (L : Fin p.most × Slot R → PMF (Fin p.T₂ → Pair)) (l : List (Fin p.most × Slot R)) (W : Desk R) :
    l.foldlM (fun W z => commits x W z (L z)) ⟨W.book, M, W.vault⟩ = (l.foldlM (fun W z => commits x W z (L z)) W).map fun W => ⟨W.book, M, W.vault⟩ := by
  induction l generalizing W with
  | nil => simp only [List.foldlM_nil, pure, PMF.pure_map]
  | cons z l ih =>
    simp only [List.foldlM_cons, bind, PMF.map_bind, ← ih]
    rw [commits, commits]
    dsimp only
    split_ifs
    · rw [PMF.bind_map, PMF.bind_map]; rfl
    · rw [PMF.pure_bind, PMF.pure_bind]
theorem early_le (F : Fine R C Cs C') (A : Player R α) {φ : α → Desk R → ℝ≥0∞} (one : ∀ a D, φ a D ≤ 1) (blind : ∀ a K N M D, φ a (alter K N M D) = φ a D) :
    mean (lawWith (under (ro (spotLaw (blurred p μ))) (mid g C C' Cs Q key (blurred p μ) true)) A ((({}, fun _ => none), fun _ => none), fun _ => none))
      (fun r => φ r.1 r.2.1.1.1) ≤ score (wired g C C' Cs Q key) {} (moving μ A) φ := by
  rw [score, moving_eq, lawWith_via]
  refine run_le (Beside C Q) ?_ A ⟨rfl, ⟨_, _, _, rfl⟩, .first, fun x => .inl ⟨rfl, rfl, rfl, fun n => ⟨id, fun _ _ => rfl⟩⟩⟩ (fun _ => one ..)
    fun a s t h => by obtain ⟨-, ⟨K, N, M, e⟩, -⟩ := h; rw [e, blind]
  rintro x ⟨⟨u, T⟩, U⟩ ⟨_, _⟩ ⟨rfl, ⟨K, N, M, rfl⟩, st, h⟩
  dsimp only at st h
  rcases cases_move x with ⟨a, x, y, rfl⟩ | hx
  · rw [relay, lawWith_sample_seq, under, mid]
    simp only [lawWith_call, wired_hand]
    change Coupled _ 1 0 _ (PMF.bind _ fun δ => if Goes Q u.1.book a x then _ else _)
    by_cases c : Goes Q u.1.book a x
    swap
    · simp only [if_neg c, PMF.bind_const, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, ⟨K, N, M, rfl⟩, st, h⟩
    simp only [if_pos c]
    rcases h x with ⟨e₁, e₂, e₃, e₄⟩ | ⟨X, y₁, y₂, e₁, e₂, e₃, e₄, e₅, e₆⟩
    · have e₃' : (alter K N M u.1).named x = none := e₃
      let W₀ : Desk R := alter K N M ⟨u.1.book.handing a x, u.1.named, u.1.vault⟩
      have shape (δ : Moves R) : (((univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => commits x W z (exact C (shift y δ) u.1.vault.nonces x z))
          ⟨W₀.book, update M x (some (shift y δ)), W₀.vault⟩).bind fun W => (lawWith (ro Table.law) (message C C' Cs key W.vault (shift y δ) x a) T).map
            fun r => (some r.1, W, r.2)) = (((univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => commits x W z (exact C (shift y δ) u.1.vault.nonces x z))
          ⟨W₀.book, M, W₀.vault⟩).bind fun W => (lawWith (ro Table.law) (message C C' Cs key W.vault y x a) T).map fun r => (some r.1, W, r.2)).map (naming x (shift y δ)) := by
        rw [fold_named x _ _ _ W₀, fold_named x M _ _ W₀, PMF.bind_map, PMF.bind_map, PMF.map_bind]
        refine congrArg _ (funext fun W => ?_)
        rw [comp_apply, comp_apply, PMF.map_comp, message_congr (y := y) (y' := shift y δ) rfl rfl rfl rfl fun _ _ _ _ => rfl]; rfl
      simp only [e₃', Option.getD_none]
      refine (congrArg (Coupled _ 1 0 _) (congrArg (PMF.bind _) (funext shape))).mpr (all_maps _ ?_)
      rw [← PMF.bind_bind, moved_fold, if_pos ⟨trivial, e₁⟩, lawWith_seq, PMF.map_bind]
      simp only [e₁, e₂, Option.getD_none]
      refine bind₀ (all_fresh y u.1.vault.nonces x _ (nodup_toList _) W₀ U fun z _ => e₄ _) ?_
      rintro ⟨_, U'⟩ _ ⟨⟨K', N', rfl⟩, d, b⟩
      have := tail (key := key) (ν := blurred p μ) (T := T) (U := U') (y₀ := y) F c st (W := alter K' N' M W₀) ⟨K', N', M, rfl⟩ (fun n hn => by
          obtain ⟨w, m, rfl⟩ := mem_image.1 hn
          have lt := (mem_range.1 (mem_product.1 m).2).trans_le (F.rings.slots _ _ c.2.1.1.2).2
          rw [e₁, e₂]; exact d (w.1, ⟨w.2, lt⟩) (mem_toList.2 (mem_univ _)) hn) fun x' q => by
        have b' (n) := b x' n fun e => (q e).elim
        refine (h x').imp (fun ⟨a₁, a₂, a₃, a₄⟩ => ⟨a₁, a₂, a₃, fun n => ⟨(b' n).1.not.2 (a₄ n).1, fun t s => ((b' n).2.2 t s).trans ((a₄ n).2 t s)⟩⟩)
          fun ⟨X, y₁, y₂, a₁, a₂, a₃, a₄, a₅, a₆⟩ => ⟨X, y₁, y₂, a₁, a₂, a₃, a₄, a₅, fun n hn => ⟨(b' n).1.2 (a₆ n hn).1, fun t ht => ?_⟩⟩
        erw [(b' n).2.1]; exact ⟨((b' n).2.2 ..).trans ((a₆ n hn).2 t ht).1, ((a₆ n hn).2 t ht).2⟩
      simp only [e₁, e₂, Option.getD_none] at this
      exact this.mono (fun _ _ z δ => z _ rfl rfl) le_rfl le_rfl
    · have none (L : Fin p.most × Slot R → PMF (Fin p.T₂ → Pair)) (l : List (Fin p.most × Slot R)) (W : Desk R) (hW : ∀ n ∈ x.allAttempts, (x, n) ∈ W.book.committed) :
          l.foldlM (fun W z => commits x W z (L z)) W = .pure W := by
        induction l with
        | nil => rfl
        | cons z l ih => rw [List.foldlM_cons, commits, if_neg fun q => q.2 (hW _ q.1)]; exact (PMF.pure_bind ..).trans ih
      simp only [e₁, e₃, Option.getD_some, reduceCtorEq, and_false, if_false, pure_bind]
      rw [none _ _ ⟨(alter K N M u.1).book.handing a x, _, _⟩ fun n hn => (e₆ n hn).1, PMF.pure_bind, PMF.bind_const, message_congr (y := y₁) (y' := y₂) rfl rfl e₄ e₅ fun _ _ _ _ => rfl]
      have := tail (key := key) (ν := blurred p μ) (T := T) (U := U) (y₀ := y) F c st (W := alter K N M ⟨u.1.book.handing a x, u.1.named, u.1.vault⟩) ⟨K, N, M, rfl⟩
        (by rw [e₁, e₂]; exact e₆) fun x' _ => h x'
      simp only [e₁, e₂, Option.getD_some] at this ⊢
      exact Coupled.map (this.of_map.mono (fun _ _ z => z y₂ e₄ e₅) le_rfl le_rfl)
  · have r : relay μ x = call (R := Ans R) x := by
      rcases x with z | x
      · rfl
      · cases x <;> first | exact (hx _ rfl trivial).elim | rfl
    have e : under (ro Table.law) (wired g C C' Cs Q key) x (alter K N M u.1, T) =
        (under (ro Table.law) (wired g C C' Cs Q key) x (u.1, T)).map fun r => (r.1, alter K N M r.2.1, r.2.2) := by
      rcases x with z | x
      · simp only [under, wired, lawWith_pure, PMF.pure_map]
      · simp only [under, wired, hashed]
        rw [(move_alter (hx x rfl)).via _ _ _ T, via_map, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
    rw [r, lawWith_call, e, under, mid_other hx, lawWith_sample, PMF.map_comp, late_other hx, PMF.map_comp]
    refine coupled_self _ fun r hr => ?_
    have := wired_later hx _ _ r hr
    exact ⟨rfl, rfl, ⟨K, N, M, rfl⟩, (this.1 st).1, fun x' => by have z := h x'; simp only [Pending, comp_apply, this.2] at z ⊢; exact z⟩

end LargeFew.Wire.Sampling
