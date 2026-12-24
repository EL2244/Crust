import Common.Hops.Proof.Table
import Common.Hops.Proof.LawVal
import Common.Hops.Proof.Basic
/-! # Private tables read by name, and cells read once -/
noncomputable section
namespace Common.Hop.Moment
open Classical Function
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type}

/-- The run of a box from the state s. -/
def rest (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (p : Prog Q R Bool) (s : σ) : Prog Z V Bool :=
  p.serve h s >>= fun r => pure (r.1 && decide (ok r.2))
theorem chance_box (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (B : Caller R) :
    (box ν s h ok).chance B = (lazy ν (rest h ok (B ()) s) (fun _ => none) true).toReal := chance_on ..
theorem rest_ask (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (x : Q) (k : R x → Prog Q R Bool) (s : σ) :
    rest h ok (.ask x k) s = h x s >>= fun r => rest h ok (k r.1) r.2 := Law.bind_assoc ..
/-- A box whose test has failed for good returns false. -/
theorem dead {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {ok : σ → Prop} {x : Q} {s : σ}
    (stays : ∀ x s, ¬ ok s → Leaves (¬ ok ·.2) (h x s)) (now : Leaves (¬ ok ·.2) (h x s)) (k : R x → Prog Q R Bool)
    (T : Tab V) : lazy ν (rest h ok (.ask x k) s) T true = 0 := by
  have all (p : Prog Q R Bool) : ∀ s, ¬ ok s → Leaves (· = false) (rest h ok p s) := by
    induction p with
    | ret b => intro s n; show (b && decide (ok s)) = false; simp [n]
    | draw d k ih => exact fun s n b => ih b s n
    | ask x k ih => intro s n; rw [rest_ask]; exact leaves_bind (stays x s n) fun r => ih r.1 r.2
  have l : Leaves (· = false) (rest h ok (.ask x k) s) := by rw [rest_ask]; exact leaves_bind now fun r => all _ r.2
  rw [lazy_eq_map, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  simpa [e] using leaves_of_path l r hr

theorem once_eq (ν : (z : Z) → PMF (V z)) (p : Prog Z V Bool) (l : List Z) (T T' : Tab V) (h : ∀ z ∉ l, T z = none) :
    lazy ν (rest (fun z l => (·, z :: l) <$> call z) List.Nodup p l) T true =
      lazy ν (rest (fun z l => (·, z :: l) <$> sample (ν z)) List.Nodup p l) T' true := by
  induction p generalizing l T with
  | ret b => rfl
  | draw d k ih =>
    show (d.bind _) true = (d.bind _) true
    simp only [PMF.bind_apply]; exact tsum_congr fun b => congrArg _ (ih b l T h)
  | ask z k ih =>
    by_cases c : z ∈ l
    · have n : ¬ (z :: l).Nodup := fun u => (List.nodup_cons.1 u).1 c
      refine (dead ?_ ?_ k T).trans (dead ?_ ?_ k T').symm
      exacts [fun _ _ u _ v => u (List.nodup_cons.1 v).2, fun _ => n, fun _ _ u _ v => u (List.nodup_cons.1 v).2, fun _ => n]
    · rw [rest_ask, rest_ask]
      refine (congrFun (congrArg DFunLike.coe (lazy_ask_none _ (h z c))) true).trans ?_
      show _ = ((ν z).bind _) true
      simp only [PMF.bind_apply]
      exact tsum_congr fun v => congrArg _ (ih v (z :: l) _ fun y hy =>
        (upd_ne fun e => hy (by simp [e])).trans (h y fun e => hy (by simp [e])))

variable {T L X : Type} {Y : T → Type}
open Rename
/-- Logged reads hold one value in both tables, and all other cells are undrawn. -/
structure Tied (l : List (T × L × X)) (A B : Tab fun z : T × (L ⊕ X) => Y z.1) : Prop where
  same : ∀ c ∈ l, ∃ y, A (c.1, .inr c.2.2) = some y ∧ B (c.1, .inl c.2.1) = some y
  place : ∀ t x, (∀ n, (t, n, x) ∉ l) → A (t, .inr x) = none
  name : ∀ t n, (∀ x, (t, n, x) ∉ l) → B (t, .inl n) = none
/-- The host of Rename.game. -/
abbrev reading (b : Bool) (c : T × L × X) (l : List (T × L × X)) :
    Prog (T × (L ⊕ X)) (fun z => Y z.1) (Y c.1 × List (T × L × X)) :=
  .ask (c.1, if b then .inl c.2.1 else .inr c.2.2) fun y => .ret (y, c :: l)
theorem rename_eq (ν : (t : T) → PMF (Y t)) (p : Prog (T × L × X) (fun c => Y c.1) Bool) (l : List (T × L × X)) (A B)
    (h : Tied l A B) : lazy (fun z : T × (L ⊕ X) => ν z.1) (rest (reading false) Matched p l) A true =
      lazy (fun z : T × (L ⊕ X) => ν z.1) (rest (reading true) Matched p l) B true := by
  induction p generalizing l A B with
  | ret b => rfl
  | draw d k ih =>
    show (d.bind _) true = (d.bind _) true
    simp only [PMF.bind_apply]; exact tsum_congr fun b => congrArg _ (ih b l A B h)
  | ask c k ih =>
    have less (c : T × L × X) (l) (u : Matched (c :: l)) : Matched l := fun a ha b hb => u a (by simp [ha]) b (by simp [hb])
    by_cases m : Matched (c :: l)
    swap
    · refine (dead (h := reading false) (x := c) ?_ ?_ k A).trans (dead (h := reading true) (x := c) ?_ ?_ k B).symm
      exacts [fun c l u _ v => u (less c l v), fun _ => m, fun c l u _ v => u (less c l v), fun _ => m]
    rw [rest_ask, rest_ask]
    obtain ⟨t, n, x⟩ := c
    by_cases c : (t, n, x) ∈ l
    · obtain ⟨y, a, b⟩ := h.same _ c
      refine (congrFun (congrArg DFunLike.coe (lazy_ask_some _ a)) true).trans
        (Eq.trans ?_ (congrFun (congrArg DFunLike.coe (lazy_ask_some _ b)) true).symm)
      exact ih y _ A B ⟨fun c' hc => h.same c' ((List.mem_cons.1 hc).elim (· ▸ c) id),
        fun t x u => h.place t x fun n v => u n (by simp [v]), fun t n u => h.name t n fun x v => u x (by simp [v])⟩
    have a (n') (u : (t, n', x) ∈ l) : False := c (by
      obtain rfl : n = n' := (m (t, n, x) (by simp) (t, n', x) (by simp [u]) rfl).2 rfl
      exact u)
    have b (x') (u : (t, n, x') ∈ l) : False := c (by
      obtain rfl : x = x' := (m (t, n, x) (by simp) (t, n, x') (by simp [u]) rfl).1 rfl
      exact u)
    refine (congrFun (congrArg DFunLike.coe (lazy_ask_none _ (h.place t x a))) true).trans
      (Eq.trans ?_ (congrFun (congrArg DFunLike.coe (lazy_ask_none _ (h.name t n b))) true).symm)
    simp only [PMF.bind_apply]
    refine tsum_congr fun y => congrArg _ (ih y _ _ _ ⟨fun c' hc => ?_, fun t' x' u => ?_, fun t' n' u => ?_⟩)
    · rcases List.mem_cons.1 hc with rfl | hl
      · exact ⟨y, upd_self, upd_self⟩
      · obtain ⟨t', n', x'⟩ := c'
        rw [upd_ne fun e => ?_, upd_ne fun e => ?_]
        · exact h.same _ hl
        · obtain ⟨rfl, rfl⟩ : t' = t ∧ n' = n := by simpa using e
          exact b _ hl
        · obtain ⟨rfl, rfl⟩ : t' = t ∧ x' = x := by simpa using e
          exact a _ hl
    · refine (upd_ne fun e => ?_).trans (h.place t' x' fun n' v => u n' (by simp [v]))
      obtain ⟨rfl, rfl⟩ : t' = t ∧ x' = x := by simpa using e
      exact u n (by simp)
    · refine (upd_ne fun e => ?_).trans (h.name t' n' fun x' v => u x' (by simp [v]))
      obtain ⟨rfl, rfl⟩ : t' = t ∧ n' = n := by simpa using e
      exact u x (by simp)
theorem renames : Renames :=
  ⟨fun _ _ _ _ ν B => (chance_box ..).trans ((congrArg ENNReal.toReal
      (rename_eq ν (B ()) [] _ _ ⟨by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)).trans (chance_box ..).symm),
    fun _ _ ν B => (chance_box ..).trans ((congrArg ENNReal.toReal
      (once_eq ν (B ()) [] _ _ fun _ _ => rfl)).trans (chance_box ..).symm)⟩
end Common.Hop.Moment
