import Gyre.Engine.Proof.Steps
/-! # Programs commute with maps of algebras -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {S S' S'' α β : Type}

/-! ## Running a program -/
/-- A lock is passed at once. -/
def Plan.settle : Plan S → Plan S × Bool | .lock k => (k, true) | c => (c, false)
/-- The rest of a program after an event, before a lock is passed. -/
def Plan.pre : Plan S → Event p → Plan S
  | .sum _ k, .sums o => k o | .coin k, .coin r => k r | .echo k, .echoed => k | .show _ _ k, .shown o => k o
  | .tell _ k, .told => k | .ask k, .message m => k m | _, _ => .stop
theorem Plan.after_eq (c : Plan S) (e : Event p) : c.after e = (c.pre e).settle := by
  cases c <;> cases e <;> rfl
theorem Plan.run_nil (c : Plan S) : c.run ([] : View p) = (c, false) := rfl
theorem Plan.foldl_run (c : Plan S) (b : Bool) (V : View p) :
    V.foldl (fun x e => let y := x.1.after e; (y.1, x.2 || y.2)) (c, b) = ((c.run V).1, b || (c.run V).2) := by
  induction V generalizing c b with
  | nil => simp [Plan.run]
  | cons e V ih =>
    have h1 := ih (c.after e).1 (b || (c.after e).2)
    have h2 := ih (c.after e).1 (false || (c.after e).2)
    rw [List.foldl_cons, h1]
    conv_rhs => rw [Plan.run, List.foldl_cons, h2]
    simp [Bool.or_assoc]
theorem Plan.run_cons (c : Plan S) (e : Event p) (V : View p) :
    c.run (e :: V) = (((c.after e).1.run V).1, (c.after e).2 || ((c.after e).1.run V).2) := by
  rw [Plan.run, List.foldl_cons, Plan.foldl_run]; simp
theorem Plan.run_append (c : Plan S) (V W : View p) :
    c.run (V ++ W) = (((c.run V).1.run W).1, (c.run V).2 || ((c.run V).1.run W).2) := by
  rw [Plan.run, List.foldl_append]; exact Plan.foldl_run _ _ W
theorem Plan.run_snoc (c : Plan S) (V : View p) (e : Event p) :
    c.run (V ++ [e]) = (((c.run V).1.after e).1, (c.run V).2 || ((c.run V).1.after e).2) := by
  rw [Plan.run_append, Plan.run_cons]; simp [Plan.run_nil]
theorem Plan.stop_after (e : Event p) : (Plan.stop : Plan S).after e = (.stop, false) := by cases e <;> rfl
theorem Plan.stop_run (V : View p) : (Plan.stop : Plan S).run V = (.stop, false) := by
  induction V with
  | nil => rfl
  | cons e V ih => simp [Plan.run_cons, Plan.stop_after, ih]
/-- A lock stays. -/
theorem Plan.locked_mono (c : Plan S) {V W : View p} (h : V <+: W) (hV : (c.run V).2 = true) : (c.run W).2 = true := by
  obtain ⟨U, rfl⟩ := h; simp [Plan.run_append, hV]
theorem Plan.unlocked_prefix (c : Plan S) {V W : View p} (h : V <+: W) (hW : (c.run W).2 = false) : (c.run V).2 = false := by
  cases hV : (c.run V).2
  · rfl
  · rw [c.locked_mono h hV] at hW; exact hW

/-! ## Maps of programs -/
theorem Plan.settle_map (φ : S → S') (c : Plan S) : (c.map φ).settle = (c.settle.1.map φ, c.settle.2) := by
  cases c <;> rfl
theorem Plan.pre_map (φ : S → S') (c : Plan S) (e : Event p) : (c.map φ).pre e = (c.pre e).map φ := by
  cases c <;> cases e <;> rfl
theorem Plan.after_map (φ : S → S') (c : Plan S) (e : Event p) :
    (c.map φ).after e = ((c.after e).1.map φ, (c.after e).2) := by
  rw [Plan.after_eq, Plan.after_eq, Plan.pre_map, Plan.settle_map]
theorem Plan.run_map (φ : S → S') (c : Plan S) (V : View p) : (c.map φ).run V = ((c.run V).1.map φ, (c.run V).2) := by
  induction V generalizing c with
  | nil => rfl
  | cons e V ih => simp [Plan.run_cons, Plan.after_map, ih]
theorem Plan.map_map (ψ : S' → S'') (φ : S → S') (c : Plan S) : (c.map φ).map ψ = c.map (ψ ∘ φ) := by
  induction c <;> simp_all [Plan.map, Function.comp_assoc]
theorem Plan.front_map (φ : S → S') (c : Plan S) :
    (c.map φ).front = (c.front.1, c.front.2.1.map φ, c.front.2.2) := by cases c <;> rfl

section Algebra
variable [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] (φ : S →ₐ[Fq] S')
theorem map_held (g : Fq) (l : S) : φ (held g l) = held g (φ l) := by simp [held]
theorem ext_mul_map (a b : Ext S) : φ ∘ a.mul b = Ext.mul (φ ∘ a) (φ ∘ b) := by
  funext k; simp [Ext.mul, map_sum, apply_ite φ, map_ofNat]
theorem ext_of_map (x : S) : φ ∘ Ext.of x = Ext.of (φ x) := by funext k; simp [Ext.of, apply_ite φ]
theorem ext_act_map (r : Ext Fq) (x : Ext S) : φ ∘ r.act x = r.act (φ ∘ x) := by
  unfold Ext.act; rw [ext_mul_map]; congr 1; funext k; simp
theorem ext_read_map (v : ℕ → S) (i : ℕ) : φ ∘ Ext.read v i = Ext.read (φ ∘ v) i := rfl
theorem ext_sum_map {ι : Type} (s : Finset ι) (f : ι → Ext S) : φ ∘ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ f i := by
  funext k; simp [Finset.sum_apply, map_sum]
theorem ext_sub_map (a b : Ext S) : φ ∘ (a - b) = φ ∘ a - φ ∘ b := by funext k; simp
theorem interpolate_map (n : ℕ) (v : ℕ → Ext S) (r : Ext Fq) :
    φ ∘ interpolate n v r = interpolate n (fun j => φ ∘ v j) r := by
  simp [interpolate, ext_sum_map, ext_act_map]
theorem fold_map (n m : ℕ) (w : ℕ → Ext Fq) (l X Y : ℕ → Ext S) (Z : Ext S)
    (k : Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan S) (k' : Ext Fq → (ℕ → Ext S') → (ℕ → Ext S') → Ext S' → Plan S')
    (hk : ∀ r X Y Z, k' r (fun s => φ ∘ X s) (fun s => φ ∘ Y s) (φ ∘ Z) = (k r X Y Z).map φ) :
    fold n m w (fun s => φ ∘ l s) (fun s => φ ∘ X s) (fun s => φ ∘ Y s) (φ ∘ Z) k' = (fold n m w l X Y Z k).map φ := by
  unfold fold
  simp only [Plan.map]
  congr 1
  · simp only [List.map_flatMap, List.map_ofFn, ext_sub_map, ext_sum_map, ext_mul_map, interpolate_map]
  · funext o; congr 1; funext r
    rw [← hk]
    simp only [interpolate_map]
    congr 2
    funext u
    split_ifs
    · rw [ext_sub_map, ext_sum_map]; congr 2; funext j; rw [ext_act_map]; congr 1; funext c; simp [map_held]
    · funext c; simp [map_held]
/-- The test of the three ends. -/
def endsMeet (o : List Fq) : Prop := Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = Ext.read (o.getD · 0) 32
theorem endsMeet_iff (o : List Fq) :
    endsMeet o ↔ Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = Ext.read (o.getD · 0) 32 := Iff.rfl
/-- The lock, if the ends meet. -/
def lockIf (k : Plan S) (o : List Fq) : Plan S :=
  if Ext.mul (.read (o.getD · 0) 0) (.read (o.getD · 0) 16) = .read (o.getD · 0) 32 then .lock k else .stop
omit [CommRing S] [Algebra Fq S] in
theorem lockIf_pos (k : Plan S) {o : List Fq} (h : endsMeet o) : lockIf k o = .lock k := if_pos h
omit [CommRing S] [Algebra Fq S] in
theorem lockIf_neg (k : Plan S) {o : List Fq} (h : ¬ endsMeet o) : lockIf k o = .stop := if_neg h
/-- After the last challenge: the echo, the ends and the lock. -/
def ends (k : Plan S) (r : Ext Fq) (F G : ℕ → Ext S) (E : Ext S) : Plan S :=
  if r = 0 then .stop else .echo <| .show (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn E) [] (lockIf k)
def lastFold (τ : ℕ → S) (k : Plan S) (X Y : ℕ → Ext S) (Z : Ext S) : Plan S :=
  fold 2 1 0 (fun u => .read τ (2880 + 16 * u))
    (fun j => if j = 0 then X 0 else .read τ 2912) (fun j => if j = 0 then Y 0 else .read τ 2928) Z (ends k)
theorem folds_succ (τ : ℕ → S) (k : Plan S) (i m : ℕ) (w : ℕ → Ext Fq) (X Y : ℕ → Ext S) (Z : Ext S) :
    folds τ k (i + 1) (m + 2) w X Y Z = fold 16 ((m + 17) / 16) w (fun u => .read τ (16 * (30 * (5 - i) + u))) X Y Z
      fun _ => folds τ k i ((m + 17) / 16) fun _ => .of 1 := by rw [folds]
theorem folds_last (τ : ℕ → S) (k : Plan S) (i m : ℕ) (h : i = 0 ∨ m ≤ 1) (w : ℕ → Ext Fq) (X Y : ℕ → Ext S) (Z : Ext S) :
    folds τ k i m w X Y Z = lastFold τ k X Y Z := by
  rw [folds]
  · rfl
  · intro i' m' h1 h2; omega
attribute [irreducible] lockIf endsMeet
omit [CommRing S] [Algebra Fq S] [CommRing S'] [Algebra Fq S'] in
theorem lockIf_map (ψ : S → S') (k : Plan S) (o : List Fq) : lockIf (k.map ψ) o = (lockIf k o).map ψ := by
  by_cases h' : endsMeet o
  · rw [lockIf_pos _ h', lockIf_pos _ h', Plan.map]
  · rw [lockIf_neg _ h', lockIf_neg _ h', Plan.map]
theorem ends_map (k : Plan S) (r : Ext Fq) (F G : ℕ → Ext S) (E : Ext S) :
    ends (k.map φ) r (fun s => φ ∘ F s) (fun s => φ ∘ G s) (φ ∘ E) = (ends k r F G E).map φ := by
  unfold ends
  by_cases h : r = 0
  · rw [if_pos h, if_pos h, Plan.map]
  · have e : lockIf (k.map φ) = fun o => (lockIf k o).map φ := by funext o; exact lockIf_map _ k o
    rw [if_neg h, if_neg h, Plan.map, Plan.map, List.map_append, List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn, e]
theorem lastFold_map (τ : ℕ → S) (k : Plan S) (X Y : ℕ → Ext S) (Z : Ext S) :
    lastFold (φ ∘ τ) (k.map φ) (fun s => φ ∘ X s) (fun s => φ ∘ Y s) (φ ∘ Z) = (lastFold τ k X Y Z).map φ := by
  unfold lastFold
  rw [← fold_map φ _ _ _ _ _ _ _ _ (ends (k.map φ)) (ends_map φ k)]
  congr 1 <;> funext j <;> split_ifs <;> rfl
theorem folds_map (τ : ℕ → S) (k : Plan S) (i m : ℕ) (w : ℕ → Ext Fq) (X Y : ℕ → Ext S) (Z : Ext S) :
    folds (φ ∘ τ) (k.map φ) i m w (fun s => φ ∘ X s) (fun s => φ ∘ Y s) (φ ∘ Z) = (folds τ k i m w X Y Z).map φ := by
  induction i generalizing m w X Y Z with
  | zero => rw [folds_last _ _ _ _ (.inl rfl), folds_last _ _ _ _ (.inl rfl), lastFold_map]
  | succ i ih =>
    match m with
    | 0 => rw [folds_last _ _ _ _ (.inr (by omega)), folds_last _ _ _ _ (.inr (by omega)), lastFold_map]
    | 1 => rw [folds_last _ _ _ _ (.inr (by omega)), folds_last _ _ _ _ (.inr (by omega)), lastFold_map]
    | m + 2 =>
      rw [folds_succ, folds_succ]
      exact fold_map φ _ _ _ _ _ _ _ _ _ fun r X Y Z => ih _ _ X Y Z
/-- A claim under a map. -/
def Claim.map (φ : S → S') (c : Claim S) : Claim S' := (φ c.1, φ c.2.1, φ c.2.2)
theorem getD_claim_map (cs : List (Claim S)) (s : ℕ) : (cs.map (Claim.map φ)).getD s 0 = Claim.map φ (cs.getD s 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[s]? <;> simp [Claim.map, Prod.ext_iff]
theorem check_map (τ : ℕ → S) (cs : List (Claim S)) (k : Plan S) :
    check (φ ∘ τ) (cs.map (Claim.map φ)) (k.map φ) = (check τ cs k).map φ := by
  unfold check
  rw [List.length_map]
  split_ifs
  · rfl
  · simp only [Plan.map]; congr 1; funext γ
    rw [← folds_map]
    simp only [getD_claim_map, Claim.map, ext_act_map, ext_of_map, ext_sum_map]
end Algebra
end Gyre.Engine
