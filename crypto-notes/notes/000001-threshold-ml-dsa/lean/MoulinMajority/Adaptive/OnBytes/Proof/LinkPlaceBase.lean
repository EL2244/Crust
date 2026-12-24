-- Counterpart under static corruption: `MoulinMajority.Proof.LinkPlaceBase`.
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawVal
import MoulinMajority.Adaptive.OnBytes.Proof.LinkWatch
open Common Common.Hop Moulin
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {I Q α β γ σ τ Z : Type} {R : Q → Type} {V : Z → Type}

theorem val_le_mix {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞}
    {fin' : α → τ → ℝ≥0∞} (bad : σ → Prop) (Rel : σ → PMF τ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2)
    (lost : ∀ a s, bad s → fin a s = 0) (last : ∀ a s ν, Rel s ν → fin a s ≤ avg ν (fin' a))
    (step : ∀ x s ν (F : R x × σ → ℝ≥0∞) F', Rel s ν → (∀ r s', bad s' → F (r, s') = 0) →
      (∀ r s' ν', Rel s' ν' → F (r, s') ≤ avg ν' fun t => F' (r, t)) → avg (h x s) F ≤ avg ν fun t => avg (h' x t) F')
    (p : Prog Q R α) : ∀ s ν, Rel s ν → Hop.val h fin p s ≤ avg ν (Hop.val h' fin' p) := by
  have zero (p : Prog Q R α) : ∀ s, bad s → Hop.val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (Key.avg_const ..).le) zero_le
  induction p with
  | ret a => intro s ν e; simp only [val_ret, funext (val_ret h' fin' a)]; exact last a s ν e
  | draw q k ih =>
    intro s ν e; rw [val_draw, funext (val_draw h' fin' q k), avg_comm]; exact avg_mono _ fun b => ih b s ν e
  | ask x k ih =>
    intro s ν e; rw [val_ask, funext (val_ask h' fin' x k)]
    exact step x s ν _ _ e (fun r s' b => zero _ s' b) fun r s' ν' e' => ih r s' ν' e'
theorem on_le_mix [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (bad : σ → Prop) (Rel : σ → PMF τ → Prop)
    (first : ∀ g F F', (∀ i s t, Rel s (.pure t) → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (stay : ∀ g x s, bad s → ∀ r ∈ (fixed g (h x s)).support, bad r.2) (lost : ∀ g a s, bad s → fixed g (l a s) true = 0)
    (last : ∀ g a s μ, Rel s μ → fixed g (l a s) true ≤ avg μ fun t => fixed g (l' a t) true)
    (step : ∀ g x s μ (F : R x × σ → ℝ≥0∞) F', Rel s μ → (∀ r s', bad s' → F (r, s') = 0) →
      (∀ r s' μ', Rel s' μ' → F (r, s') ≤ avg μ' fun t => F' (r, t)) →
      avg (fixed g (h x s)) F ≤ avg μ fun t => avg (fixed g (h' x t)) F') (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    refine (first g _ _ fun i s t r => ?_).trans le_self_add
    exact (val_le_mix bad Rel (stay g) (lost g) (last g) (step g) (A i) s _ r).trans_eq (avg_pure ..)
  simpa [lazy_pure] using this

theorem unif_equiv {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (e : A ≃ B) : (unif A).map e = unif B := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by simp [h])]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single x.1 fun a ha => by
    rw [PMF.map_apply]; simp [show ∀ b, x ≠ (a, b) from fun b h => ha (by simp [h])]]
  rw [PMF.map_apply, tsum_eq_single x.2 fun b hb => by rw [if_neg fun h => hb (congrArg Prod.snd h).symm]]
  simp [PMF.uniformOfFintype_apply, ENNReal.mul_inv]
theorem unif_lens {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (get : A → B) (put : B → A → A)
    (pg : ∀ a, put (get a) a = a) (gp : ∀ b a, get (put b a) = b) (pp : ∀ b b' a, put b (put b' a) = put b a) :
    (unif A).bind (fun a => (unif B).map (put · a)) = unif A := by
  let e : A × B ≃ A × B := Function.Involutive.toPerm (fun x => (put x.2 x.1, get x.1)) fun x => by simp [pg, gp, pp]
  have one : (unif (A × B)).map Prod.fst = unif A := by
    rw [unif_pair, PMF.map_bind]; simp only [PMF.map_comp]
    exact (congrArg _ (funext fun a => PMF.map_const ..)).trans (PMF.bind_pure _)
  conv_rhs => rw [← one, ← unif_equiv e, PMF.map_comp, unif_pair, PMF.map_bind]
  exact congrArg _ (funext fun a => by rw [PMF.map_comp]; rfl)

abbrev Ent (G : Setup) := SessionId G × Party G × Party G × Use × Bool
def halfOf (h : Bool) (a : Fin (2 ^ 21) → Twin) : Drawn := fun n => if h then (a n).2.val else (a n).1.val
def setHalf (h : Bool) (v : Drawn) (a : Fin (2 ^ 21) → Twin) : Fin (2 ^ 21) → Twin :=
  fun n => if h then ((a n).1, (v n : Fq)) else ((v n : Fp), (a n).2)
def setT (x : Party G × Party G × Use × Bool) (v : Drawn) (T : Table G) : Table G :=
  fun i j u => if (i, j, u) = (x.1, x.2.1, x.2.2.1) then setHalf x.2.2.2 v (T i j u) else T i j u
def valT (x : Party G × Party G × Use × Bool) (T : Table G) : Drawn := halfOf x.2.2.2 (T x.1 x.2.1 x.2.2.1)
def tab (t : Tabs G) (J : SessionId G) : Table G := (t.lookup J).getD 0
def valE (t : Tabs G) (e : Ent G) : Drawn := valT e.2 (tab t e.1)
def putE (e : Ent G) (v : Drawn) (t : Tabs G) : Tabs G := t.map fun y => (y.1, if y.1 = e.1 then setT e.2 v y.2 else y.2)
def InRange (h : Bool) (v : Drawn) : Prop := ∀ n, v n < modulus h
theorem halfOf_range (h a) : InRange h (halfOf h a) := fun n => by
  cases h
  · exact ZMod.val_lt (a n).1
  · exact ZMod.val_lt (a n).2
theorem flat_range {h v} (m : v ∈ (MoulinMajority.HiddenStore.flat h).support) : InRange h v := by
  cases h <;> simp only [MoulinMajority.HiddenStore.flat, if_true, Bool.false_eq_true, if_false, PMF.mem_support_map_iff] at m <;>
    obtain ⟨w, -, rfl⟩ := m <;> exact fun n => ZMod.val_lt _
theorem valT_set {x : Party G × Party G × Use × Bool} {v T} (r : InRange x.2.2.2 v) : valT x (setT x v T) = v := by
  funext n
  obtain ⟨i, j, u, h⟩ := x
  cases h <;> simp only [valT, setT, halfOf, setHalf, if_true, Bool.false_eq_true, if_false] <;> exact ZMod.val_cast_of_lt (r n)
theorem valT_other {x y : Party G × Party G × Use × Bool} (ne : y ≠ x) (v T) : valT y (setT x v T) = valT y T := by
  funext n
  obtain ⟨i, j, u, h⟩ := x; obtain ⟨i', j', u', h'⟩ := y
  by_cases e : (i', j', u') = (i, j, u)
  · cases e; cases h <;> cases h' <;> simp_all [valT, setT, halfOf, setHalf]
  · simp only [valT, setT, if_neg e]
theorem setT_comm {x y : Party G × Party G × Use × Bool} (ne : y ≠ x) (v w T) : setT y w (setT x v T) = setT x v (setT y w T) := by
  funext i j u n
  obtain ⟨i₁, j₁, u₁, h⟩ := x; obtain ⟨i', j', u', h'⟩ := y
  by_cases e : (i, j, u) = (i₁, j₁, u₁) <;> by_cases e' : (i, j, u) = (i', j', u')
  · cases e; cases e'; cases h <;> cases h' <;> simp_all [setT, setHalf]
  · simp only [setT, if_pos e, if_neg e']
  · simp only [setT, if_pos e', if_neg e]
  · simp only [setT, if_neg e, if_neg e']
theorem table_redraw (x : Party G × Party G × Use × Bool) :
    (unif (Table G)).bind (fun T => (MoulinMajority.HiddenStore.flat x.2.2.2).map (setT x · T)) = unif (Table G) := by
  obtain ⟨i, j, u, h⟩ := x
  cases h
  · refine Eq.trans ?_ (unif_lens (B := Fin (2 ^ 21) → Fp) (fun T n => (T i j u n).1)
      (fun b T => setT (i, j, u, false) (fun n => (b n).val) T) (fun T => ?_) (fun b T => ?_) fun b b' T => ?_)
    · simp only [MoulinMajority.HiddenStore.flat, Bool.false_eq_true, if_false, PMF.map_comp]; rfl
    · funext i' j' u' n; simp only [setT]; split_ifs with e <;> simp_all [setHalf]
    · funext n; simp [setT, setHalf]
    · funext i' j' u' n; simp only [setT]; split_ifs with e <;> simp_all [setHalf]
  · refine Eq.trans ?_ (unif_lens (B := Fin (2 ^ 21) → Fq) (fun T n => (T i j u n).2)
      (fun b T => setT (i, j, u, true) (fun n => (b n).val) T) (fun T => ?_) (fun b T => ?_) fun b b' T => ?_)
    · simp only [MoulinMajority.HiddenStore.flat, if_true, PMF.map_comp]; rfl
    · funext i' j' u' n; simp only [setT]; split_ifs with e <;> simp_all [setHalf]
    · funext n; simp [setT, setHalf]
    · funext i' j' u' n; simp only [setT]; split_ifs with e <;> simp_all [setHalf]
theorem lookup_putE (e : Ent G) (v) (t : Tabs G) (J : SessionId G) :
    (putE e v t).lookup J = (t.lookup J).map fun T => if J = e.1 then setT e.2 v T else T := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    obtain ⟨a, T⟩ := y
    by_cases c : J = a
    · subst c; simp [putE]
    · have : (J == a) = false := by simpa using c
      simpa only [putE, List.map_cons, List.lookup_cons, this] using ih
theorem valE_put {e : Ent G} {v} {t : Tabs G} (k : (t.lookup e.1).isSome) (r : InRange e.2.2.2.2 v) : valE (putE e v t) e = v := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 k
  simp only [valE, tab, lookup_putE, hT, Option.map_some, Option.getD_some, if_true, valT_set r]
theorem valE_other {e e' : Ent G} (ne : e' ≠ e) (v) (t : Tabs G) : valE (putE e v t) e' = valE t e' := by
  simp only [valE, tab, lookup_putE]
  cases t.lookup e'.1 with
  | none => rfl
  | some T =>
    simp only [Option.map_some, Option.getD_some]
    split_ifs with c
    · exact valT_other (fun h => ne (Prod.ext c h)) v T
    · rfl
theorem putE_comm {e e' : Ent G} (ne : e' ≠ e) (v w) (t : Tabs G) : putE e' w (putE e v t) = putE e v (putE e' w t) := by
  simp only [putE, List.map_map]
  refine List.map_congr_left fun y _ => ?_
  by_cases c : y.1 = e.1 <;> by_cases c' : y.1 = e'.1
  · simp only [comp, if_pos c, if_pos c']; rw [setT_comm fun h => ne (Prod.ext (c'.symm.trans c) h)]
  · simp only [comp, if_pos c, if_neg c']
  · simp only [comp, if_neg c, if_pos c']
  · simp only [comp, if_neg c, if_neg c']
def Free (μ : PMF (Tabs G)) (e : Ent G) : Prop := μ.bind (fun t => (MoulinMajority.HiddenStore.flat e.2.2.2.2).map (putE e · t)) = μ
theorem Free.avg {μ : PMF (Tabs G)} {e} (h : Free μ e) (F : Tabs G → ℝ≥0∞) :
    Common.avg μ F = Common.avg (MoulinMajority.HiddenStore.flat e.2.2.2.2) fun v => Common.avg (μ.map (putE e v)) F := by
  conv_lhs => rw [← h]
  simp only [avg_bind', Key.avg_map]; exact avg_comm ..
theorem Free.put {μ : PMF (Tabs G)} {e e'} (h : Free μ e') (ne : e' ≠ e) (v) : Free (μ.map (putE e v)) e' := by
  unfold Free at *
  conv_rhs => rw [← h]
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun t => by rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext fun w => putE_comm ne ..))
def grown (μ : PMF (Tabs G)) (J : SessionId G) : PMF (Tabs G) := μ.bind fun t => (unif (Table G)).map fun T => (J, T) :: t
theorem putE_absent {e : Ent G} {t : Tabs G} (k : t.lookup e.1 = none) (v) : putE e v t = t := by
  refine (List.map_congr_left fun y m => ?_).trans (List.map_id t)
  have : y.1 ≠ e.1 := fun c => by simpa [c] using List.lookup_eq_none_iff.1 k y m
  simp [this]
theorem free_grown {μ : PMF (Tabs G)} {J} (new : ∀ t ∈ μ.support, t.lookup J = none) {e} (h : e.1 ≠ J → Free μ e) :
    Free (grown μ J) e := by
  unfold Free grown
  by_cases c : e.1 = J
  · rw [PMF.bind_bind]
    refine bind_congr_on fun t m => ?_
    conv_rhs => rw [← table_redraw e.2]
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun T => ?_)
    rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => ?_)
    have := putE_absent (e := e) (c ▸ new t m) v
    simp only [putE, c] at this
    simp [putE, c, this]
  · conv_rhs => rw [← h c]
    simp only [PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun t => ?_)
    simp only [comp_def, PMF.map]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun v => congrArg _ (funext fun T => ?_))
    simp [putE, Ne.symm c]
end MoulinMajority.Adaptive.OnBytes.Linking.Place
