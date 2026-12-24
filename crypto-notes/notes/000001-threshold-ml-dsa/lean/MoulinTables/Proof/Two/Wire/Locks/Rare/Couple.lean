import MoulinTables.Proof.Two.Wire.Locks.Rare.Split

/-! # Masks under a function, and the move of offsets into the cells -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_binds coupled_seq coupled_maps)
open MoulinCores.Wire.Locks (Reads lazy_congr lazy_pure)
open MoulinTables.Wire.Locks (reads_off keeps_drawn reads_mono reads_each couple_each)
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type}

/-! ## Under a function -/
instance (z : Hash R) : Finite z.Val := by cases z <;> infer_instance
instance (l : Label p) : Finite (l.Msg R) := by cases l <;> infer_instance
instance (z : Table R) : Finite z.Val := by cases z <;> infer_instance
instance (y : Spot p) : Finite (y.Val R) := by cases y <;> infer_instance
instance (c : Slot R) : Finite c.Val := by cases c <;> infer_instance
instance (c : Slope p) : Finite (c.Val R) := by cases c <;> infer_instance
instance (c : Fine R) : Finite c.Val := by cases c <;> infer_instance
section
variable (g : (c : Fine R) → c.Val)
theorem fixed_seq {q : Deep R α} {a : α} (h : fixed g q = .pure a) (f : α → Deep R β) : fixed g (q >>= f) = fixed g (f a) :=
  (fixed_bind' g q f).trans (by rw [h, PMF.pure_bind])
theorem fixed_get (c : Fine R) : fixed g (get c) = .pure (g c) := rfl
theorem fixed_each {n : ℕ} {f : Fin n → Deep R α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => rw [each_succ, fixed_seq g (h 0), fixed_seq g (ih fun i => h i.succ)]; exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_every {ι : Type} [Fintype ι] {f : ι → Deep R α} {v : ι → α} (h : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (every' f) = .pure v := by
  rw [every', map_eq_pure_bind, fixed_seq g (fixed_each g fun n => h _)]; exact congrArg PMF.pure (by simp)
/-- The tables from values of the cells. -/
def pack (base : (b : Base p) → b.Val R) (slope : (s : Slope p) → s.Val R) (lone : Lone p → R.K) (rest : Kept R) : Kept R
  | .coinKeys n => fun l => (base (.gate n l), slope (.blind n l))
  | .keys a => fun g => ((lone (.seed a g false), lone (.seed a g true) - lone (.seed a g false)), base (.lab a g), fun l b => lone (.pair a g l b),
      base (.beta a g), slope (.tilt a g), fun t => lone (.turn a g t))
  | .deltas n => fun g => slope (.delta n g)
  | z => rest z
theorem fixed_build {base : (b : Base p) → Deep R (b.Val R)} {slope : (s : Slope p) → Deep R (s.Val R)} {lone : Lone p → Deep R R.K}
    {vb vs vl} (hb : ∀ b, fixed g (base b) = .pure (vb b)) (hs : ∀ s, fixed g (slope s) = .pure (vs s)) (hl : ∀ c, fixed g (lone c) = .pure (vl c))
    (z : Table R) : fixed g (build every' base slope lone (fun z => get (.table z)) z) = .pure (pack vb vs vl (fun z => g (.table z)) z) := by
  cases z with
  | coinKeys n =>
    simp only [build]
    refine fixed_every (ι := p.Party) g fun l => ?_
    rw [fixed_seq g (hb _), fixed_seq g (hs _)]; rfl
  | deltas n => simp only [build]; exact fixed_every (ι := p.Party) g fun l => hs (.delta n l)
  | keys a =>
    simp only [build]
    refine fixed_every (ι := p.Party) g fun l => ?_
    rw [fixed_seq g (hl _), fixed_seq g (hl _), fixed_seq g (hb _), fixed_seq g (fixed_every g fun _ => fixed_every g fun _ => hl _), fixed_seq g (hb _),
      fixed_seq g (hs _), fixed_seq g (fixed_every g fun _ => hl _)]
    rfl
  | _ => rfl
/-- The true tables. -/
def whole : Kept R := pack (fun b => g (.base b)) (fun s => g (.slope s)) (fun c => g (.lone c)) fun z => g (.table z)
theorem fixed_split (z : Table R) : fixed g (split z) = .pure (whole g z) := fixed_build g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) z
theorem fixed_masked (O : Offs R) (z : Table R) : fixed g (masked C' .read O z) = .pure (mask C' O (whole g) z) := by
  rw [masked, fixed_build g (vb := fun b => if b.owner ∈ C' then g (.base b) else if O.move b = none then 0 else g (.base b) + O.add b (g (.slope (b.slope R))))
    (vs := fun s => if s.owner ∈ C' then g (.slope s) else s.zero) (vl := fun c => if c.Free C' O then g (.lone c) else 0)
    (fun b => by split_ifs <;> rfl) (fun s => by split_ifs <;> rfl) fun c => by split_ifs <;> rfl]
  refine congrArg PMF.pure ?_
  cases z with
  | coinKeys n =>
    funext l
    by_cases h : l ∈ C' <;> rcases e : O.es n l with _ | x <;> simp [pack, mask, whole, Base.owner, Slope.owner, Offs.move, h, e, Slope.zero, Base.slope]
  | deltas n => rfl
  | keys a =>
    funext l
    by_cases h : l ∈ C' <;> rcases e : O.xs a with _ | x <;> simp [pack, mask, whole, Base.owner, Slope.owner, Offs.move, h, e, Slope.zero, Base.slope]
  | _ => rfl
theorem fixed_deep {f : (z : Table R) → Deep R z.Val} {ω : Kept R} (h : ∀ z, fixed g (f z) = .pure (ω z)) (x : Wide R α) :
    fixed g (deep f x) = fixed (fun c => g (.slot c)) (fix ω x) := by
  let g' : (z : Slot R ⊕ Table R) → Two Slot.Val Table.Val z := fun | .inl c => g (.slot c) | .inr z => ω z
  exact (KeyOnly.fixed_via g _ g' (by rintro (c | z); exacts [rfl, h z]) x).trans (KeyOnly.fixed_via _ _ g' (by rintro (c | z) <;> rfl) x).symm
theorem fixed_truth (c : Key p) : fixed g (deep split (c.read C')) = fixed g (truth C' {} c) := by
  rw [fixed_deep g (fixed_split g)]
  cases c with
  | seed a l b => cases b <;> exact congrArg PMF.pure (by simp [whole, pack])
  | gate n j => exact congrArg PMF.pure (sub_zero _).symm
  | label a l i x => exact congrArg PMF.pure (funext fun e => by simp [whole, pack, Offs.add, Offs.move, Base.slope])
  | exit a l d => exact congrArg PMF.pure (funext fun e => by simp [whole, pack, Offs.add, Offs.move, Base.slope, Own.exit])
  | _ => rfl
theorem fixed_someTrue (l : List (Guess R)) : fixed g (deep split (anyTrue C' l)) = fixed g (someTrue C' {} l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : deep split (anyTrue C' (x :: l)) = (deep split (x.1.read C') >>= fun y => deep split (anyTrue C' l) >>= fun b => pure (y = x.2 ∨ b)) := by
      simp only [deep, anyTrue, via_bind, via_map, via_pure, bind_map_left]
    rw [e, someTrue, bind_map_left]
    refine (fixed_bind' g _ _).trans (Eq.trans ?_ (fixed_bind' g _ _).symm)
    rw [fixed_truth]
    refine congrArg _ (funext fun y => (fixed_bind' g _ _).trans (Eq.trans ?_ (fixed_bind' g _ _).symm))
    rw [ih]
end
theorem blur_masked {O : Offs R} {x : Wide R α} (h : ∀ ω, fix ω x = fix (mask C' O ω) x) : Blur Fine.law (deep split x) (deep (masked C' .read O) x) :=
  blur_of_fixed fun g => by rw [fixed_deep g (fixed_split g), fixed_deep g (fixed_masked g O), ← h]
theorem blur_free (O : Offs R) (x : Wide R α) : Blur Fine.law (deep (masked C' .touch O) x) (deep (masked C' .free O) x) := blur_of_fixed fun g => by
  have (m : Mode) (hm : ∀ b, fixed g (shown O b m) = .pure (g (.base b))) := fixed_deep g (f := masked C' m O) (fixed_build g
    (vb := fun b => if b.owner ∈ C' then g (.base b) else if O.move b = none then 0 else g (.base b))
    (vs := fun s => if s.owner ∈ C' then g (.slope s) else s.zero) (vl := fun c => if c.Free C' O then g (.lone c) else 0)
    (fun b => by split_ifs; exacts [rfl, rfl, hm b]) (fun s => by split_ifs <;> rfl) fun c => by split_ifs <;> rfl) x
  rw [this .touch fun _ => rfl, this .free fun _ => rfl]

/-! ## Two tables of cells with different offsets -/
variable (C') in
/-- The true values under `O₁` in `K` are those under `O₂` in `K'`. -/
def Moved (O₁ O₂ : Offs R) (K K' : Cells' R) : Prop := (∀ c, (∀ b : Base p, b.owner ∉ C' → c ≠ .base b) → K c = K' c) ∧ ∀ b : Base p, b.owner ∉ C' →
  (O₁.add b = O₂.add b ∧ K (.base b) = K' (.base b)) ∨ (K (.base b) = none ∧ K' (.base b) = none) ∨
    ∃ x y, K (.base b) = some x ∧ K (.slope (b.slope R)) = some y ∧ K' (.base b) = some (x - O₁.add b y + O₂.add b y)
variable {O O₁ O₂ : Offs R} {K K' : Cells' R}
theorem run_get (c : Fine R) (K : Cells' R) : lawWith (ro Fine.law) (get c) K = ro Fine.law c K := lawWith_call _ _ _
/-- A read of a cell that is equal on both sides. -/
theorem couple_get (h : Moved C' O₁ O₂ K K') (c : Fine R) (e : K c = K' c) (hc : ∀ b, b.owner ∉ C' → c = .base b → O₁.add b = O₂.add b) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved C' O₁ O₂ r.2 r'.2 ∧ r.2 c = some r.1 ∧ ∀ z, z ≠ c → r.2 z = K z ∧ r'.2 z = K' z) 1 0
      (lawWith (ro Fine.law) (get c) K) (lawWith (ro Fine.law) (get c) K') := by
  rw [run_get, run_get]
  rcases t : K c with _ | v
  · rw [ro_none _ t, ro_none _ (e.symm.trans t)]
    refine coupled_maps _ fun v _ => ⟨rfl, ⟨fun z hz => ?_, fun b hb => ?_⟩, update_self c (some v) K, fun z hz => ⟨update_of_ne hz .., update_of_ne hz ..⟩⟩
    · by_cases k : z = c
      · subst k; simp
      · simp only [update_of_ne k, h.1 z hz]
    · by_cases k : .base b = c
      · subst k; exact .inl ⟨hc b hb rfl, by simp⟩
      · simp only [update_of_ne k]
        refine (h.2 b hb).imp_right (Or.imp_right fun ⟨x, y, a, s, a'⟩ => ⟨x, y, a, ?_, a'⟩)
        rwa [update_of_ne fun q => by subst q; rw [t] at s; cases s]
  · rw [ro_some _ t, ro_some _ (e.symm.trans t)]; exact Coupled.pure ⟨rfl, h, t, fun _ _ => ⟨rfl, rfl⟩⟩
/-- A read of a slope and then of its base. -/
theorem couple_base (h : Moved C' O₁ O₂ K K') (b : Base p) (hb : b.owner ∉ C') {γ : Type} (f f' : (b.slope R).Val R → b.Val R → γ)
    (e : ∀ y x, f y x = f' y (x - O₁.add b y + O₂.add b y)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Moved C' O₁ O₂ r.2 r'.2 ∧ ∀ b', b' ≠ b → r.2 (.base b') = K (.base b') ∧ r'.2 (.base b') = K' (.base b')) 1 0
      (lawWith (ro Fine.law) (get (.slope (b.slope R)) >>= fun y => f y <$> get (.base b)) K)
      (lawWith (ro Fine.law) (get (.slope (b.slope R)) >>= fun y => f' y <$> get (.base b)) K') := by
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (couple_get h _ (h.1 _ fun _ _ => nofun) fun _ _ => nofun) ?_
  rintro ⟨y, T⟩ ⟨_, T'⟩ ⟨rfl, m, s, o⟩
  have off (b') := o (.base b') nofun
  dsimp only at m s off ⊢
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ?_
  rcases m.2 b hb with ⟨a, k⟩ | ⟨k, k'⟩ | ⟨x, y', k, s', k'⟩
  · refine (couple_get m (.base b) k fun _ _ q => by cases q; exact a).mono (fun r r' c => ⟨?_, c.2.1, fun b' n => ?_⟩) le_rfl le_rfl
    · rw [e, a, sub_add_cancel, c.1]
    · have := c.2.2.2 (.base b') fun q => n (by cases q; rfl)
      exact ⟨this.1.trans (off b').1, this.2.trans (off b').2⟩
  · rw [run_get, run_get, ro_none _ k, ro_none _ k']
    have u : Fine.law (.base b : Fine R) = (Fine.law (.base b : Fine R)).map fun x => x - O₁.add b y + O₂.add b y :=
      (unif_map_equiv ((Equiv.subRight (O₁.add b y)).trans (Equiv.addRight (O₂.add b y)))).symm
    conv => enter [5]; rw [u, PMF.map_comp]
    refine coupled_maps _ fun x _ => ⟨e y x, ⟨fun z hz => ?_, fun b' hb' => ?_⟩, fun b' n => ?_⟩
    · simp only [comp_apply, update_of_ne (hz b hb)]; exact m.1 z hz
    · by_cases q : b' = b
      · subst q
        exact .inr (.inr ⟨x, y, update_self (Fine.base b') _ T, (update_of_ne (show Fine.slope (b'.slope R) ≠ (.base b' : Fine R) from nofun) ..).trans s,
          update_self (Fine.base b') _ T'⟩)
      · have n : Fine.base b' ≠ (.base b : Fine R) := fun w => q (by cases w; rfl)
        simp only [comp_apply, update_of_ne n, update_of_ne (show Fine.slope (b'.slope R) ≠ (.base b : Fine R) from nofun)]
        exact m.2 b' hb'
    · have n' : Fine.base b' ≠ (.base b : Fine R) := fun w => n (by cases w; rfl)
      exact ⟨(update_of_ne n' ..).trans (off b').1, (update_of_ne n' ..).trans (off b').2⟩
  · obtain rfl : y' = y := Option.some.inj (s'.symm.trans s)
    rw [run_get, run_get, ro_some _ k, ro_some _ k']; exact Coupled.pure ⟨e _ _, m, fun b' _ => off b'⟩

/-- Two programs give equal values and keep a relation of tables. -/
def Alike (J : Cells' R → Cells' R → Prop) (q q' : Deep R α) : Prop := ∀ K K', J K K' →
  Coupled (fun r r' => r.1 = r'.1 ∧ J r.2 r'.2) 1 0 (lawWith (ro Fine.law) q K) (lawWith (ro Fine.law) q' K')
namespace Alike
variable {J : Cells' R → Cells' R → Prop} {q q' : Deep R α}
theorem pure (a : α) : Alike J (Pure.pure a) (Pure.pure a) := fun _ _ h => Coupled.pure ⟨rfl, h⟩
theorem bind {f f' : α → Deep R β} (h : Alike J q q') (hf : ∀ a, Alike J (f a) (f' a)) : Alike J (q >>= f) (q' >>= f') := fun K K' e => by
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (h K K' e) ?_
  rintro ⟨a, T⟩ ⟨_, T'⟩ ⟨rfl, e⟩
  exact hf a T T' e
theorem map (f : α → β) (h : Alike J q q') : Alike J (f <$> q) (f <$> q') := h.bind fun _ => pure _
theorem each {n : ℕ} {f f' : Fin n → Deep R α} (h : ∀ i, Alike J (f i) (f' i)) : Alike J (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => pure _
theorem every {ι : Type} [Fintype ι] {f f' : ι → Deep R α} (h : ∀ i, Alike J (f i) (f' i)) : Alike J (every' f) (every' f') := (each fun _ => h _).map _
theorem build {base base' : (b : Base p) → Deep R (b.Val R)} {slope : (s : Slope p) → Deep R (s.Val R)} {lone : Lone p → Deep R R.K}
    {rest : (z : Table R) → Deep R z.Val} (hb : ∀ b, Alike J (base b) (base' b)) (hs : ∀ s, Alike J (slope s) (slope s))
    (hl : ∀ c, Alike J (lone c) (lone c)) (hr : ∀ z, Alike J (rest z) (rest z)) (z : Table R) :
    Alike J (Rare.build every' base slope lone rest z) (Rare.build every' base' slope lone rest z) := by
  cases z with
  | coinKeys n => simp only [Rare.build]; exact every (ι := p.Party) fun l => (hb (.gate n l)).bind fun _ => (hs (.blind n l)).bind fun _ => pure _
  | deltas n => simp only [Rare.build]; exact every (ι := p.Party) fun l => hs (.delta n l)
  | keys a =>
    simp only [Rare.build]
    exact every (ι := p.Party) fun g => (hl _).bind fun _ => (hl _).bind fun _ => (hb (.lab a g)).bind fun _ =>
      (every fun _ => every fun _ => hl _).bind fun _ => (hb (.beta a g)).bind fun _ => (hs (.tilt a g)).bind fun _ => (every fun _ => hl _).bind fun _ => pure _
  | _ => exact hr _
theorem deep {f f' : (z : Table R) → Deep R z.Val} (hs : ∀ c, Alike J (get (.slot c)) (get (.slot c))) (h : ∀ z, Alike J (f z) (f' z)) (x : Wide R α) :
    Alike J (Rare.deep f x) (Rare.deep f' x) := by
  induction x with
  | ret a => exact pure a
  | draw l k ih => exact fun K K' e => coupled_binds l fun b _ => ih b K K' e
  | ask z k ih => cases z; exacts [(hs _).bind ih, (h _).bind ih]
end Alike

theorem alike_truth (c : Key p) (n : Named' (R := R) C' c) : Alike (Moved C' O₁ O₂) (truth C' O₁ c) (truth C' O₂ c) := by
  have base (b : Base p) (hb : b.owner ∉ C') : Alike (Moved C' O₁ O₂) (both O₁ b) (both O₂ b) := fun K K' h =>
    (couple_base h b hb _ _ fun y x => by rw [add_sub_cancel_right]).mono (fun _ _ c => ⟨c.1, c.2.1⟩) le_rfl le_rfl
  have lone (c : Lone p) : Alike (Moved C' O₁ O₂) (get (.lone c)) (get (.lone c)) := fun K K' h =>
    (couple_get h (.lone c) (h.1 _ fun _ _ => nofun) fun _ _ => nofun).mono (fun _ _ c => ⟨c.1, c.2.1⟩) le_rfl le_rfl
  cases c with
  | seed a g b => exact lone (.seed a g b)
  | tie a j b => exact lone (.pair a _ j b)
  | turn a g t => exact lone (.turn a g t)
  | gate m j => exact (base (.gate m j) n).map _
  | label a g i x => exact (base (.lab a g) n).map _
  | exit a g d => exact (base (.beta a g) n).map _
variable (C') in
/-- The chance that a guess in the log is true. -/
def risk (O : Offs R) (l : List (Guess R)) (K : Cells' R) : ℝ≥0∞ := lazy Fine.law (someTrue C' O l) K True
theorem risk_moved {l : List (Guess R)} (n : ∀ g ∈ l, Named' (R := R) C' g.1) (h : Moved C' O₁ O₂ K K') : risk C' O₁ l K ≤ risk C' O₂ l K' := by
  have : Alike (Moved C' O₁ O₂) (someTrue C' O₁ l) (someTrue C' O₂ l) := by
    induction l with
    | nil => exact .pure _
    | cons x l ih =>
      exact ((alike_truth x.1 (n x List.mem_cons_self)).map _).bind fun _ => (ih fun g m => n g (List.mem_cons_of_mem _ m)).bind fun _ => .pure _
  have := this K K' h (fun r => ind r.1) (fun r => ind r.1) (fun _ => ind_le_one _) fun r r' e => by rw [e.1]
  rw [risk, risk, Blur.lazy_ro, Blur.lazy_ro, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  simpa using this

/-- A base that has not shown is new on both sides. -/
def Fresh (C' : Finset p.Party) (O : Offs R) (K K' : Cells' R) : Prop :=
  Moved C' {} O K K' ∧ ∀ b : Base p, b.owner ∉ C' → O.move b = none → K (.base b) = none ∧ K' (.base b) = none
theorem add_empty (b : Base p) (y) : ({} : Offs R).add b y = 0 := by cases b <;> rfl
theorem alike_get (c : Fine R) (hc : ∀ b : Base p, b.owner ∉ C' → c ≠ .base b) : Alike (Fresh C' O) (get c) (get c) := fun K K' h =>
  (couple_get h.1 c (h.1.1 c hc) fun b hb e => absurd e (hc b hb)).mono (fun _ _ x => ⟨x.1, x.2.1, fun b hb n =>
    let y := x.2.2.2 (.base b) (hc b hb).symm; ⟨y.1.trans (h.2 b hb n).1, y.2.trans (h.2 b hb n).2⟩⟩) le_rfl le_rfl
theorem alike_masked (x : Wide R α) : Alike (Fresh C' O) (deep (masked C' .read O) x) (deep (masked C' .touch O) x) := by
  refine .deep (fun c => alike_get _ fun _ _ => nofun)
    (Alike.build (rest := fun z => get (.table z)) (fun b => ?_) (fun s => ?_) (fun c => ?_) fun z => alike_get (.table z) fun _ _ => nofun) x
  · split_ifs with a n
    · exact alike_get _ fun b' hb e => hb (by cases e; exact a)
    · exact .pure _
    · intro K K' h
      have := couple_base h.1 b a (fun y x => x + O.add b y) (fun _ x => x) fun y x => by rw [add_empty, sub_zero]
      simp only [id_map'] at this
      refine this.mono (fun _ _ x => ⟨x.1, x.2.1, fun b' hb n' => ?_⟩) le_rfl le_rfl
      have y := x.2.2 b' fun e => n (e ▸ n')
      exact ⟨y.1.trans (h.2 b' hb n').1, y.2.trans (h.2 b' hb n').2⟩
  · split_ifs; exacts [alike_get _ fun _ _ => nofun, .pure _]
  · split_ifs; exacts [alike_get _ fun _ _ => nofun, .pure _]
theorem Fresh.next {O' : Offs R} (h : Fresh C' O K K') (s : ∀ b : Base p, b.owner ∉ C' → O.move b ≠ none → O'.move b = O.move b) : Fresh C' O' K K' := by
  refine ⟨⟨h.1.1, fun b hb => ?_⟩, fun b hb n => h.2 b hb (by_contra fun c => c ((s b hb c).symm.trans n))⟩
  by_cases c : O.move b = none
  · exact .inr (.inl (h.2 b hb c))
  · have : O'.add b = O.add b := by funext y; rw [Offs.add, Offs.add, s b hb c]
    rw [this]; exact h.1.2 b hb

end MoulinTables.Two.Wire.Locks.Rare
