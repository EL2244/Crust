import SeedEngine.Setup.Proof.Stored
import SeedEngine.Setup.Statement.Engine
/-! The table of the ideal step with the keys and streams of the engine put in, and tables with a fixed part. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Feed
open Finset Classical Common _root_.SeedEngine.Setup.Setting Stored
open Function hiding eval
open SeedEngine.Setting (KCall Has hiddenKeys)
open scoped ENNReal

section Tools
variable {Q Z Y A A' σ τ α : Type} {R : Q → Type} {V : Z → Type} {W : Y → Type}

theorem mean_involution [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] (f : A' × A → A' × A) (inv : Involutive f) (φ : A → ℝ≥0∞) :
    mean (unif A) φ = mean (unif A') fun w => mean (unif A) fun u => φ (f (w, u)).2 := by
  have h := mean_unif_equiv inv.toPerm fun x => φ x.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

theorem tables_swap [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [Fintype Y] [∀ y, Fintype (W y)] [∀ y, Nonempty (W y)]
    (f : ((y : Y) → W y) × ((z : Z) → V z) → ((y : Y) → W y) × ((z : Z) → V z)) (inv : Involutive f) (φ : ((z : Z) → V z) → ℝ≥0∞) :
    mean (tables V) φ = mean (tables W) fun w => mean (tables V) fun u => φ (f (w, u)).2 := mean_involution f inv φ
theorem unif_any (i i' : Fintype A) (j j' : Nonempty A) : @unif A i j = @unif A i' j' := by cases Subsingleton.elim i i'; rfl

theorem unif_tables [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (i j) : @unif ((z : Z) → V z) i j = tables V :=
  unif_any _ _ _ inferInstance

/-- The table `u` at the points in `L`, and `u₀` elsewhere. -/
def merge (L : Z → Prop) (u₀ u : (z : Z) → V z) : (z : Z) → V z := fun z => if L z then u z else u₀ z

theorem mean_merge [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (L : Z → Prop) (φ : ((z : Z) → V z) → ℝ≥0∞) :
    mean (tables V) φ = mean (tables V) fun v => mean (tables V) fun u => φ (merge L v u) :=
  tables_swap (fun x : ((z : Z) → V z) × ((z : Z) → V z) => (merge L x.2 x.1, merge L x.1 x.2))
    (fun x => Prod.ext (funext fun z => by by_cases c : L z <;> simp [merge, c]) (funext fun z => by by_cases c : L z <;> simp [merge, c])) φ
theorem merge_merge {L L' : Z → Prop} (h : ∀ z, L' z → L z) (u₀ v u : (z : Z) → V z) :
    merge L u₀ (merge L' v u) = merge L' (merge L u₀ v) u := by
  funext z
  by_cases c : L' z
  · simp [merge, c, h z c]
  · simp [merge, c]

/-- An oracle beside fixed answers. -/
def beside (ν : (z : Z) → PMF (V z)) (a : (y : Y) → W y) : (c : Z ⊕ Y) → Tab V → PMF (Two V W c × Tab V)
  | .inl z, T => ro ν z T
  | .inr y, T => .pure (a y, T)

theorem via_beside {h : (x : Q) → σ → PMF (R x × σ)} {ν : (z : Z) → PMF (V z)} {a : (y : Y) → W y} (emb : Tab V → σ)
    {k : (c : Z ⊕ Y) → Prog Q R (Two V W c)} (e₁ : ∀ z T, lawWith h (k (.inl z)) (emb T) = (ro ν z T).map fun r => (r.1, emb r.2))
    (e₂ : ∀ y T, Still h (emb T) (k (.inr y)) (a y)) (p : Prog (Z ⊕ Y) (Two V W) α) (T : Tab V) :
    lawWith h (p.via k) (emb T) = (lawWith (beside ν a) p T).map fun r => (r.1, emb r.2) := by
  rw [lawWith_via]
  refine (lawWith_abs emb (fun c T => ?_) p T).symm
  rcases c with z | y
  · exact (e₁ z T).symm
  · exact (PMF.pure_map _ _).trans (e₂ y T).symm

theorem beside_congr {ν : (z : Z) → PMF (V z)} {a a' : (y : Y) → W y} {o : Y → Bool} (e : ∀ y, o y = false → a y = a' y)
    {p : Prog (Z ⊕ Y) (Two V W) α} (hp : p.Calls (Sum.elim (fun _ => false) o) 0) (T : Tab V) :
    lawWith (beside ν a) p T = lawWith (beside ν a') p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => simp only [lawWith]; exact congrArg _ (funext fun b => ih b (hp b) T)
  | ask c k ih =>
    have i (r T) := ih r (by simpa using hp.2 r) T
    rcases c with z | y
    · simp only [lawWith, beside, i]
    · simp only [lawWith, beside, i, e y (by simpa using hp.1)]

theorem mem_leaves {h : (x : Q) → σ → PMF (R x × σ)} {P : α → Prop} {p : Prog Q R α} (hp : Common.Leaves P p) {s : σ} :
    ∀ r ∈ (lawWith h p s).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact hp
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) r hb
  | ask x k ih => intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih y.1 (hp _) r hb

/-- A second host follows the first along a map of states that meet an invariant. -/
theorem run_along {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {I : σ → Prop} (emb : σ → τ)
    (e : ∀ x s, I s → h' x (emb s) = (h x s).map fun r => (r.1, emb r.2)) (keep : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (p : Prog Q R α) (φ : α → ℝ≥0∞) {s : σ} (hs : I s) :
    mean (lawWith h p s) (fun r => φ r.1) = mean (lawWith h' p (emb s)) fun r => φ r.1 := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr l fun b _ => ih b hs
  | ask x k ih => simp only [lawWith, mean_bind, e x s hs, mean_map]; exact mean_congr _ fun r hr => ih r.1 (keep x s hs r hr)
end Tools

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (C : Finset E.Sets) (n : P.Dg)

theorem setName_inj : Injective (setName (E := E)) := Sum.map_injective.2 ⟨injective_id, Sum.inr_injective.comp Subtype.val_injective⟩

/-- The keys of sets under the name `n`, with the hidden keys of the engine put in. -/
def putKeys (u : Draws P) (k : K.Keys) : Draws P := update u (.inl n) fun U : P.S =>
  if h : ∃ a, T.set a = U ∧ setName a ∈ hiddenKeys C then T.key.symm (k (setName h.choose)) else u (.inl n) U
theorem putKeys_on (u : Draws P) (k : K.Keys) {a} (h : setName a ∈ hiddenKeys C) :
    putKeys T C n u k (.inl n) (T.set a) = T.key.symm (k (setName a)) := by
  have e : ∃ b, T.set b = T.set a ∧ setName b ∈ hiddenKeys C := ⟨a, rfl, h⟩
  rw [putKeys, update_self, dif_pos e, T.set.injective e.choose_spec.1]
theorem putKeys_off (u : Draws P) (k : K.Keys) {U} (h : ¬ ∃ a, T.set a = U ∧ setName a ∈ hiddenKeys C) :
    putKeys T C n u k (.inl n) U = u (.inl n) U := by rw [putKeys, update_self, dif_neg h]
theorem putKeys_ne (u : Draws P) (k : K.Keys) {z} (h : z ≠ .inl n) : putKeys T C n u k z = u z := update_of_ne h ..
/-- The keys that the table held there. -/
def takeKeys (u : Draws P) (k : K.Keys) : K.Keys := fun a =>
  if h : ∃ U, setName U = a ∧ a ∈ hiddenKeys C then T.key (u (.inl n) (T.set h.choose)) else k a
theorem takeKeys_on (u : Draws P) (k : K.Keys) {a} (h : setName a ∈ hiddenKeys C) :
    takeKeys T C n u k (setName a) = T.key (u (.inl n) (T.set a)) := by
  have e : ∃ b, setName b = setName a ∧ setName a ∈ hiddenKeys C := ⟨a, rfl, h⟩
  rw [takeKeys, dif_pos e, setName_inj e.choose_spec.1]

instance : Fintype E.KeyName := inferInstance
instance : Fintype K.Label := inferInstance

theorem mean_putKeys (φ : Draws P → ℝ≥0∞) : mean (tables (Draw.Ans P)) φ =
    mean (tables fun _ : E.KeyName => K.Key) fun k => mean (tables (Draw.Ans P)) fun u => φ (putKeys T C n u k) := by
  refine tables_swap (W := fun _ : E.KeyName => K.Key) (fun x : K.Keys × Draws P => (takeKeys T C n x.2 x.1, putKeys T C n x.2 x.1)) (fun x => ?_) φ
  refine Prod.ext (funext fun a => ?_) (funext fun z => ?_) <;> dsimp only
  · by_cases c : ∃ U, setName U = a ∧ a ∈ hiddenKeys C
    · obtain ⟨U, rfl, c⟩ := c
      rw [takeKeys_on T C n _ _ c, putKeys_on T C n _ _ c, Equiv.apply_symm_apply]
    · rw [takeKeys, dif_neg c, takeKeys, dif_neg c]
  · by_cases d : z = .inl n
    · subst d
      funext U
      by_cases c : ∃ a, T.set a = U ∧ setName a ∈ hiddenKeys C
      · obtain ⟨a, rfl, c⟩ := c
        rw [putKeys_on T C n _ _ c, takeKeys_on T C n _ _ c, Equiv.symm_apply_apply]
      · rw [putKeys_off T C n _ _ c, putKeys_off T C n _ _ c]
    · rw [putKeys_ne T C n _ _ d, putKeys_ne T C n _ _ d]

variable (d : Sym2 P.H)
/-- The place of a label of the engine among the draws. -/
def spot (l : K.Label) : P.Draw := .inr (n, (match K.keyOf l with | .inr (.inl b) => b.map T.same | _ => d), T.label l)
theorem spot_inj : Injective (spot T n d) := fun _ _ h => by
  simp only [spot, Sum.inr.injEq, Prod.mk.injEq] at h
  exact T.label.injective h.2.2
/-- A stream as a value at its place. -/
def back (l : K.Label) : K.Ans l ≃ Draw.Ans P (spot T n d l) := (T.answer l).symm
/-- The table with keys and streams put in. -/
def put (u : Draws P) (k : K.Keys) (r : K.Streams) : Draws P := join (spot T n d) (back T n d) (putKeys T C n u k) r

theorem mean_put (φ : Draws P → ℝ≥0∞) : mean (tables (Draw.Ans P)) φ =
    mean (tables (Draw.Ans P)) fun u => mean (tables fun _ : E.KeyName => K.Key) fun k => mean (tables K.Ans) fun r =>
      φ (put T C n d u k r) :=
  (join_tables (ι := spot T n d) (back T n d) (spot_inj T n d) φ).trans ((mean_comm ..).trans ((mean_putKeys T C n _).trans (mean_comm ..)))

/-- The draws under names that are not shown, which the engine may come to read. -/
def Lock (shown : P.Dg → Prop) : P.Draw → Prop
  | .inl m => ¬ shown m
  | .inr z => ¬ shown z.1 ∧ z.2.2 ∈ Set.range T.label

theorem put_other (u : Draws P) (k r) {z} (h : ¬ Lock T (· ≠ n) z) : put T C n d u k r z = u z := by
  rw [put, join_off, putKeys_ne]
  · rintro rfl; exact h (not_not.2 rfl)
  · rintro ⟨l, rfl⟩; exact h ⟨not_not.2 rfl, l, rfl⟩
theorem put_keys (u : Draws P) (k r) : put T C n d u k r (.inl n) = putKeys T C n u k (.inl n) :=
  join_off _ _ _ _ fun ⟨_, e⟩ => nomatch e
theorem put_spot (u : Draws P) (k r l) : put T C n d u k r (spot T n d l) = (T.answer l).symm (r l) := join_on _ _ (spot_inj T n d) _ _ l
theorem merge_put {shown : P.Dg → Prop} (h : ¬ shown n) (u₀ u : Draws P) (k r) :
    merge (Lock T shown) u₀ (put T C n d u k r) = put T C n d (merge (Lock T shown) u₀ u) k r := by
  funext z
  by_cases c : Lock T (· ≠ n) z
  · have l : Lock T shown z := by
      rcases z with m | z
      · exact (not_not.1 c : m = n) ▸ h
      · exact ⟨(not_not.1 c.1 : z.1 = n) ▸ h, c.2⟩
    rw [merge, if_pos l]
    by_cases e : ∃ y, spot T n d y = z
    · obtain ⟨y, rfl⟩ := e; rw [put_spot, put_spot]
    · rw [put, put, join_off _ _ _ _ e, join_off _ _ _ _ e]
      by_cases e' : z = .inl n
      · subst e'; simp only [putKeys, update_self, merge, if_pos l]
      · rw [putKeys_ne T C n _ _ e', putKeys_ne T C n _ _ e', merge, if_pos l]
  · rw [put_other T C n d _ _ _ c, merge, merge, put_other T C n d _ _ _ c]

/-- The table with streams put in. -/
def putPairs (u : Draws P) (r : K.Streams) : Draws P := join (spot T n d) (back T n d) u r
theorem mean_putPairs (φ : Draws P → ℝ≥0∞) : mean (tables (Draw.Ans P)) φ =
    mean (tables (Draw.Ans P)) fun u => mean (tables K.Ans) fun r => φ (putPairs T n d u r) :=
  (join_tables (ι := spot T n d) (back T n d) (spot_inj T n d) φ).trans (mean_comm ..)
theorem pairs_other (u : Draws P) (r) {z} (h : ¬ Lock T (· ≠ n) z) : putPairs T n d u r z = u z :=
  join_off _ _ _ _ fun ⟨l, e⟩ => h (e ▸ ⟨not_not.2 rfl, l, rfl⟩)
theorem pairs_keys (u : Draws P) (r m) : putPairs T n d u r (.inl m) = u (.inl m) := join_off _ _ _ _ fun ⟨_, e⟩ => nomatch e
theorem pairs_spot (u : Draws P) (r l) : putPairs T n d u r (spot T n d l) = (T.answer l).symm (r l) :=
  join_on _ _ (spot_inj T n d) _ _ l
theorem merge_pairs {shown : P.Dg → Prop} (h : ¬ shown n) (u₀ u : Draws P) (r) :
    merge (Lock T shown) u₀ (putPairs T n d u r) = putPairs T n d (merge (Lock T shown) u₀ u) r := by
  funext z
  by_cases e : ∃ y, spot T n d y = z
  · obtain ⟨y, rfl⟩ := e
    rw [merge, if_pos (show Lock T shown (spot T n d y) from ⟨h, y, rfl⟩), pairs_spot, pairs_spot]
  · rw [merge, putPairs, putPairs, join_off _ _ _ _ e, join_off _ _ _ _ e, merge]

end SeedEngine.Setup.Proof.Feed
