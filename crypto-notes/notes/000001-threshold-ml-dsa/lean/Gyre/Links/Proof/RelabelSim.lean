import Gyre.Links.Proof.RelabelTr
import Gyre.Links.Proof.FollowMono
import Gyre.Links.Proof.RareLogic
/-! # Games 3 and 4 on tables that agree up to the translation -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

def _root_.Gyre.Links.In.Flat : In p π → Prop | .pad .. | .deal .. | .coin .. => False | _ => True
def Plain : Index p π → Prop | .inl a => (a.elim id id).Flat | .inr _ => False
abbrev Big (p : Setup) (π : Primitives) := Tab (Z := Index p π) Index.Out
variable (g : Whole p π)
abbrev hostG := mixed Index.law Plain g
def LL (c : Tabs p π α) (T : Big p π) : PMF (α × Big p π) := lawWith (hostG g) (c.via fun a => call (R := Index.Out) (.inl a)) T
def RR (c : Sim p π α) (u : Full p π × Big p π) : PMF (α × Full p π × Big p π) :=
  (lawWith (hostG g) (deep c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
variable {g}
theorem LL_pure (a : α) (T) : LL g (pure a) T = .pure (a, T) := rfl
theorem LL_bind (c : Tabs p π α) (f : α → Tabs p π β) (T) : LL g (c >>= f) T = (LL g c T).bind fun r => LL g (f r.1) r.2 := by
  simp only [LL, via_bind, lawWith_seq]
theorem LL_map (c : Tabs p π α) (f : α → β) (T) : LL g (f <$> c) T = (LL g c T).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, LL_bind]; rfl
theorem LL_call (a : In p π ⊕ In p π) (T) : LL g (call (R := Two In.Out In.Out) a) T = hostG g (.inl a) T := by
  simp only [LL, via_call, lawWith_call]
theorem LL_pub (x : In p π) (T) : LL g (pub x) T = hostG g (.inl (.inl x)) T := LL_call (.inl x) T
theorem LL_priv (x : In p π) (T) : LL g (priv x) T = hostG g (.inl (.inr x)) T := LL_call (.inr x) T
theorem host_flat {z : Index p π} (h : Plain z) (T) : hostG g z T = .pure (g z, T) := if_pos h
theorem host_deep {z : Index p π} (h : ¬ Plain z) (T) : hostG g z T = ro Index.law z T := if_neg h
theorem RR_pure (a : α) (u) : RR g (pure a) u = .pure (a, u) := PMF.pure_map ..
theorem RR_bind (c : Sim p π α) (f : α → Sim p π β) (u) : RR g (c >>= f) u = (RR g c u).bind fun r => RR g (f r.1) r.2 := by
  simp only [RR, Rare.deep_bind, lawWith_seq, PMF.map_bind, PMF.bind_map]; rfl
theorem RR_map (c : Sim p π α) (f : α → β) (u) : RR g (f <$> c) u = (RR g c u).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, RR_bind]; simp only [RR_pure]; rfl
theorem RR_get (f : Shadow p π → Sim p π β) (u) : RR g (get >>= f) u = RR g (f u.1.shadow) u := rfl
theorem RR_modify (f : Shadow p π → Shadow p π) (u) :
    RR g (modify f : Sim p π Unit) u = .pure ((), { u.1 with shadow := f u.1.shadow }, u.2) := PMF.pure_map ..
theorem RR_sample (l : PMF α) (f : α → Sim p π β) (u) : RR g (StateT.lift (sample l) >>= f) u = l.bind fun a => RR g (f a) u := by
  simp only [RR, ← PMF.map_bind]; rfl
theorem RR_hidden (x : In p π) (u) : RR g (hidden x) u = (hostG g (.inl (.inr x)) u.2).map fun r =>
    (r.1, { u.1 with loose := if x.isPad then x :: u.1.loose else u.1.loose }, r.2) := by
  simp only [RR, deep, hidden, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
    PMF.map_comp]; rfl
theorem RR_table (x : In p π) (u) : RR g (table x) u = (hostG g (.inl (.inl x)) u.2).map fun r =>
    (r.1, { u.1 with loose := x :: u.1.loose, shadow := Rare.logged u.1.shadow x r.1 }, r.2) := by
  have : RR g (StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inr (.inl x)))) u =
      (hostG g (.inl (.inl x)) u.2).map fun r => (r.1, { u.1 with loose := x :: u.1.loose }, r.2) := by
    simp only [RR, deep, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
      PMF.map_comp]; rfl
  rw [table, RR_bind, this, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  cases x <;> exact PMF.pure_map ..
theorem RR_idealG (b : HashIn p) (u) : RR g (idealG b) u = (ro Index.law (.inr (.inl b)) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [← host_deep (g := g) (z := .inr (.inl b)) id]
  show PMF.map _ (PMF.bind _ fun r => PMF.pure _) = PMF.bind _ _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun r => (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ?_ rfl)))
  funext k; simp only [Ext.read, zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
theorem RR_pad (b : PadIn p) (u) : RR g ((·.getD 0 0) <$> ideal (.pad b)) u = (ro Index.law (.inr (.inr b)) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [← host_deep (g := g) (z := .inr (.inr b)) id]
  show PMF.map _ (PMF.bind _ fun r => PMF.pure _) = PMF.bind _ _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map ..)
/-- What every run of the simulator's code keeps. -/
theorem RR_leaves {c : Sim p π α} {u P} (h : Leaves P (c u.1.shadow)) : ∀ r ∈ (RR g c u).support,
    P (r.1, r.2.1.shadow) ∧ r.2.1.clash = u.1.clash ∧ ∀ x ∈ u.1.loose, x ∈ r.2.1.loose := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  refine lawWith_leaves (P := fun w => P w.1 ∧ True ∧ ∀ x ∈ u.1.loose, x ∈ w.2) ?_ _ w hw |>.imp id (.imp (fun _ => rfl) id)
  generalize c u.1.shadow = d at h
  suffices ∀ l, (∀ x ∈ u.1.loose, x ∈ l) → Leaves (fun w => P w.1 ∧ True ∧ ∀ x ∈ u.1.loose, x ∈ w.2) (d.serve _ l) from this _ fun _ => id
  induction d with
  | ret a => exact fun l hl => ⟨h, trivial, hl⟩
  | draw l k ih => exact fun l hl b => ih b (h b) l hl
  | ask x k ih =>
    intro l hl
    rcases x with mv | x | x
    · cases mv <;> first | exact ih _ (h _) l hl | exact fun _ => ih _ (h _) l hl
    · exact fun _ => ih _ (h _) _ fun y hy => List.mem_cons_of_mem _ (hl y hy)
    · exact fun _ => ih _ (h _) _ fun y hy => by split_ifs <;> simp [hl y hy]
def flatO : Ocall p π → Prop | .inr a => (a.elim id id).Flat | .inl _ => False
/-- Code that reads whole tables alone. -/
theorem RR_flat {c : Sim p π α} {u D post} (h : Tri g D c u.1.shadow post) (hf : Path flatO (fun _ _ => True) (fun _ => True) (c u.1.shadow)) :
    ∀ r ∈ (RR g c u).support, post r.1 r.2.1.shadow ∧ r.2.2 = u.2 ∧ r.2.1.clash = u.1.clash ∧ ∀ x ∈ u.1.loose, x ∈ r.2.1.loose := by
  intro r hr
  have b := (RR_leaves (leaves_true _) r hr).2
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  have h := Path.and h hf
  suffices post w.1.1.1 w.1.1.2 ∧ w.2 = u.2 from ⟨this.1, this.2, b⟩
  clear hr hy b hf
  generalize c u.1.shadow = d at h hw
  generalize u.1.loose = l at hw
  induction d generalizing l with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hw; exact ⟨h, rfl⟩
  | draw l k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hw; exact ih b (h b) _ hb
  | ask x k ih =>
    rcases x with mv | x | x
    · exact h.1.elim
    all_goals
      obtain ⟨b, hb, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
      rw [host_flat (by exact h.1), PMF.mem_support_pure_iff] at hb
      subst hb; exact ih _ (h.2 _ rfl) _ hw
theorem Coupled.of_right {γ : Type} {Rel : α → β → Prop} {a : PMF α} {b : PMF γ} {f : γ → PMF β}
    (h : ∀ u ∈ b.support, Coupled Rel 1 0 a (f u)) : Coupled Rel 1 0 a (b.bind f) := fun F F' h1 h2 => by
  rw [mean_bind, one_mul, add_zero]; exact le_mean _ fun u hu => by simpa using h u hu F F' h1 h2

/-! ## The tables -/
variable (g) (keys : ℕ → Party p → Key)
def Tables' (s : Shadow p π) (l : List (In p π)) (T U : Big p π) : Prop := ∃ ρ : In p π ⊕ In p π → Option (Ask p),
  (∀ a b, ρ a = some b → Trans g keys s a b ∧ HEq (T (.inl a)) (U (.inr b))) ∧ (∀ b, U (.inr b) ≠ none → ∃ a, ρ a = some b) ∧
  (∀ a, ρ a = none → T (.inl a) = U (.inl a)) ∧ ∀ a, U (.inl a) ≠ none → a.elim id id ∈ l ∧ Stuck g s a
variable {g keys} {s s' : Shadow p π} {l l' : List (In p π)} {T U : Big p π}
theorem Tables'.widen (h : Tables' g keys s l T U) (w : Wider s s') (e : s'.dealer = s.dealer) (hl : ∀ x ∈ l, x ∈ l') :
    Tables' g keys s' l' T U :=
  let ⟨ρ, h1, h2, h3, h4⟩ := h
  ⟨ρ, fun a b e => (h1 a b e).imp_left (.wider w), h2, h3, fun a u => (h4 a u).imp (hl _) (.same w e)⟩
theorem big_ne {a x : Index p π} (e : a ≠ x) (U : Big p π) (v) :
    @update _ _ (fun a b => propDecidable (a = b)) U x v a = U a := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
theorem read_same (h : Tables' g keys s l T U) {a} (k : Stuck g s a) (hl : ∀ x ∈ l, x ∈ l') (ha : a.elim id id ∈ l') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tables' g keys s l' r.2 r'.2) 1 0 (ro Index.law (.inl a) T) (ro Index.law (.inl a) U) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  have n : ρ a = none := by cases e : ρ a; rfl; exact (k.not (h1 _ _ e).1).elim
  cases e : T (.inl a) with
  | some v =>
    rw [ro_some _ e, ro_some _ ((h3 a n).symm.trans e)]
    exact Coupled.pure ⟨rfl, ρ, h1, h2, h3, fun a u => (h4 a u).imp_left (hl _)⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((h3 a n).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    dsimp only
    refine ⟨rfl, ρ, fun a' b c => ⟨(h1 a' b c).1, ?_⟩, fun b c => h2 b (by rwa [big_ne (by simp)] at c), fun a' c => ?_, fun a' c => ?_⟩
    · rw [big_ne (by rintro ⟨⟩; simp [n] at c), big_ne (by simp)]; exact (h1 a' b c).2
    · by_cases e : a' = a
      · subst e; simp
      · rw [big_ne (by simpa using e), big_ne (by simpa using e)]; exact h3 a' c
    · by_cases e : a' = a
      · subst e; exact ⟨ha, k⟩
      · exact (h4 a' (by rwa [big_ne (by simpa using e)] at c)).imp_left (hl _)
theorem fresh_moved (h : Tables' g keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a b)
    (e : T (.inl a) = none) {v v'} (hv : HEq v v') (ty : Index.Out (.inl a : Index p π) = Index.Out (.inr b : Index p π)) :
    Tables' g keys s l (@update _ _ (fun a b => propDecidable (a = b)) T (.inl a) (some v))
      (@update _ _ (fun a b => propDecidable (a = b)) U (.inr b) (some v')) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨update ρ a (some b), fun a' b' c => ?_, fun b' c => ?_, fun a' c => ?_, fun a' c => h4 a' (by rwa [big_ne (by simp)] at c)⟩
  · by_cases e : a' = a
    · subst e; simp only [update_self, Option.some.injEq] at c ⊢; subst c
      refine ⟨t, ?_⟩
      simp only [update_self]
      revert v v'; generalize Index.Out (.inl a' : Index p π) = A at ty; subst ty; rintro _ _ ⟨⟩; rfl
    · rw [update_of_ne e] at c
      refine ⟨(h1 a' b' c).1, ?_⟩
      rw [big_ne (by simpa using e), big_ne (by rintro ⟨⟩; exact e ((h1 a' _ c).1.inj L short t))]; exact (h1 a' b' c).2
  · by_cases e : b' = b
    · exact ⟨a, by simp [e]⟩
    · obtain ⟨a', c⟩ := h2 b' (by rwa [big_ne (by simpa using e)] at c)
      exact ⟨a', by rw [update_of_ne fun k => e ((k ▸ (h1 _ _ c).1).one t)]; exact c⟩
  · have e : a' ≠ a := by rintro rfl; simp at c
    rw [update_of_ne e] at c
    rw [big_ne (by simpa using e), big_ne (by simp)]; exact h3 a' c
theorem read_moved (h : Tables' g keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a b)
    (ty : Index.Out (.inl a : Index p π) = Index.Out (.inr b : Index p π)) (law : HEq (Index.law (.inl a : Index p π)) (Index.law (.inr b : Index p π))) :
    Coupled (fun r r' => HEq r.1 r'.1 ∧ Tables' g keys s l r.2 r'.2) 1 0 (ro Index.law (.inl a) T) (ro Index.law (.inr b) U) := by
  have same : HEq (T (.inl a)) (U (.inr b)) := by
    obtain ⟨ρ, h1, h2, h3, h4⟩ := h
    cases e : ρ a with
    | some b' => exact ((h1 _ _ e).1.one t) ▸ (h1 _ _ e).2
    | none =>
      have e1 : T (.inl a) = none := by rw [h3 a e]; by_contra c; exact (h4 a c).2.not t
      have e2 : U (.inr b) = none := by
        by_contra c; obtain ⟨a', c⟩ := h2 b c
        rw [(h1 _ _ c).1.inj L short t, e] at c; cases c
      rw [e1, e2, ty]
  have opt {A B : Type} (e : A = B) {x : Option A} {y : Option B} (h : HEq x y) :
      (x = none ∧ y = none) ∨ ∃ v v', x = some v ∧ y = some v' ∧ HEq v v' := by
    subst e; cases h; cases x; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, .rfl⟩]
  have pm {A B : Type} (e : A = B) {x : PMF A} {y : PMF B} (h : HEq x y) : Coupled (fun a b => HEq a b) 1 0 x y := by
    subst e; cases h; exact (Coupled.refl _).mono (fun _ _ e => e ▸ .rfl) le_rfl le_rfl
  rcases opt ty same with ⟨e1, e2⟩ | ⟨v, v', e1, e2, e3⟩
  · rw [ro_none _ e1, ro_none _ e2]
    exact Coupled.map ((pm ty law).mono (fun v v' hv => ⟨hv, fresh_moved h L short t e1 hv ty⟩) le_rfl le_rfl)
  · rw [ro_some _ e1, ro_some _ e2]; exact Coupled.pure ⟨e3, h⟩
end Gyre.Links.Shape
