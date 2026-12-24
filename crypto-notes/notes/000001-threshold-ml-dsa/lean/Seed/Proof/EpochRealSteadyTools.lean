import Seed.Proof.EpochGo
import Common.Oracle
import Common.Tools.Calls
/-! # Programs under hosts that draw nothing: values, joined hosts, and conditions along a run -/
noncomputable section
namespace Seed.Go.Drift
open Classical Common
open scoped ENNReal
variable {Q Q' α β St St' σ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- The result and the last state of a program that draws nothing. -/
def ev (h : (x : Q) → St → R x × St) : Prog Q R α → St → α × St
  | .ret a, s => (a, s)
  | .draw p k, s => ev h (k p.support_nonempty.some) s
  | .ask x k, s => ev h (k (h x s).1) (h x s).2
variable {h : (x : Q) → St → R x × St}
theorem go_ev {p : Prog Q R α} (n : NoDraw p) (g : α → St → ℝ≥0∞) (s : St) :
    go h g p s = g (ev h p s).1 (ev h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact n.elim
  | ask x k ih => exact ih _ (n _) _
theorem ev_pure (a : α) (s : St) : ev h (pure a) s = (a, s) := rfl
theorem ev_call (x : Q) (s : St) : ev h (call x) s = h x s := rfl
theorem ev_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : St) :
    ev h (p >>= f) s = ev h (f (ev h p s).1) (ev h p s).2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ _
  | ask x k ih => exact ih _ _
theorem ev_map (f : α → β) (p : Prog Q R α) (s : St) : ev h (f <$> p) s = (f (ev h p s).1, (ev h p s).2) :=
  ev_bind p _ s
theorem nd_bind {p : Prog Q R α} {f : α → Prog Q R β} (a : NoDraw p) (b : ∀ x, NoDraw (f x)) : NoDraw (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw q k ih => exact a.elim
  | ask x k ih => exact fun v => ih v (a v)
theorem nd_map {p : Prog Q R α} (f : α → β) (a : NoDraw p) : NoDraw (f <$> p) := nd_bind a fun _ => trivial
theorem nd_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial
theorem nd_via {p : Prog Q R α} {f : (x : Q) → Prog Q' R' (R x)} (a : NoDraw p) (b : ∀ x, NoDraw (f x)) :
    NoDraw (p.via f) := by
  induction p with
  | ret x => trivial
  | draw q k ih => exact a.elim
  | ask x k ih => exact nd_bind (b x) fun v => ih v (a v)
theorem nd_mapM {g : ι → Prog Q R β} (a : ∀ i, NoDraw (g i)) (l : List ι) : NoDraw (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact nd_bind (a i) fun _ => nd_bind ih fun _ => trivial
theorem ev_mapM {g : ι → Prog Q R β} {v : ι → β} {I : St → Prop} (a : ∀ i s, I s → (ev h (g i) s).1 = v i ∧
    I (ev h (g i) s).2) (l : List ι) {s} (b : I s) : (ev h (l.mapM g) s).1 = l.map v ∧ I (ev h (l.mapM g) s).2 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, b⟩
  | cons i l ih =>
    rw [List.mapM_cons, ev_bind, ev_bind, ev_pure, (a i s b).1, (ih (a i s b).2).1]
    exact ⟨rfl, (ih (a i s b).2).2⟩

/-- The host hd with its calls answered by H. -/
def join (H : (y : Q') → St' → R' y × St') (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ × St') :
    R x × σ × St' := ((ev H (hd x s.1) s.2).1.1, (ev H (hd x s.1) s.2).1.2, (ev H (hd x s.1) s.2).2)
theorem go_join {H : (y : Q') → St' → R' y × St'} {hd : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (n : ∀ x u, NoDraw (hd x u)) (G : α × σ → St' → ℝ≥0∞) (p : Prog Q R α) (u : σ) (t : St') :
    go H G (p.serve hd u) t = go (join H hd) (fun a s => G (a, s.1) s.2) p (u, t) := by
  induction p generalizing u t with
  | ret a => rfl
  | draw q k ih => simp only [Prog.serve, go, ih]
  | ask x k ih => rw [Prog.serve, go_bind, go_ev (n x u), ih]; rfl
theorem go_map (g : β → St → ℝ≥0∞) (f : α → β) (p : Prog Q R α) (s : St) :
    go h g (f <$> p) s = go h (fun a => g (f a)) p s := go_bind g p _ s
theorem go_unif {T : Type} [Fintype T] [Nonempty T] (g : α → St → ℝ≥0∞) (f : T → Prog Q R α) (s : St) :
    go h g (sample (unif T) >>= f) s = mean T fun t => go h g (f t) s := by
  change ∑' b, unif T b * go h g (f b) s = _
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, mean, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Each call on the run meets Pre, and each end meets Post. -/
def wp (h : (x : Q) → St → R x × St) (Pre : Q → St → Prop) (Post : α → St → Prop) : Prog Q R α → St → Prop
  | .ret a, s => Post a s
  | .draw _ k, s => ∀ b, wp h Pre Post (k b) s
  | .ask x k, s => Pre x s ∧ wp h Pre Post (k (h x s).1) (h x s).2
variable {Pre : Q → St → Prop}
theorem wp_mono {P P' : α → St → Prop} (e : ∀ a s, P a s → P' a s) {p : Prog Q R α} {s} (a : wp h Pre P p s) :
    wp h Pre P' p s := by
  induction p generalizing s with
  | ret x => exact e _ _ a
  | draw q k ih => exact fun b => ih b (a b)
  | ask x k ih => exact ⟨a.1, ih _ a.2⟩
theorem wp_bind {P : β → St → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {s}
    (a : wp h Pre (fun x t => wp h Pre P (f x) t) p s) : wp h Pre P (p >>= f) s := by
  induction p generalizing s with
  | ret x => exact a
  | draw q k ih => exact fun b => ih b (a b)
  | ask x k ih => exact ⟨a.1, ih _ a.2⟩
theorem wp_seq {P : β → St → Prop} {M : α → St → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {s}
    (a : wp h Pre M p s) (b : ∀ x t, M x t → wp h Pre P (f x) t) : wp h Pre P (p >>= f) s := wp_bind (wp_mono b a)
theorem wp_map {P : β → St → Prop} {p : Prog Q R α} {f : α → β} {s} (a : wp h Pre (fun x => P (f x)) p s) :
    wp h Pre P (f <$> p) s := wp_bind a
theorem wp_serve {hd : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → St → Prop}
    (a : ∀ x u s, I u s → wp h Pre (fun r => I r.2) (hd x u) s) (p : Prog Q' R' α) {u s} (b : I u s) :
    wp h Pre (fun _ _ => True) (p.serve hd u) s := by
  induction p generalizing u s with
  | ret x => trivial
  | draw q k ih => exact fun v => ih v b
  | ask x k ih => exact wp_seq (a x u s b) fun r t c => ih _ c
theorem wp_mapM {g : ι → Prog Q R β} {v : ι → β → Prop} {I : St → Prop}
    (a : ∀ i s, I s → wp h Pre (fun x t => v i x ∧ I t) (g i) s) (l : List ι) {s} (b : I s) :
    wp h Pre (fun x t => List.Forall₂ v l x ∧ I t) (l.mapM g) s := by
  induction l generalizing s with
  | nil => exact ⟨.nil, b⟩
  | cons i l ih =>
    rw [List.mapM_cons]
    exact wp_seq (a i s b) fun x t c => wp_seq (ih c.2) fun y u d => ⟨.cons c.1 d.1, d.2⟩
theorem forM_append' (g : ι → Prog Q R Unit) (l l' : List ι) {P : Unit → St → Prop} {s} :
    wp h Pre P ((l ++ l').forM g) s = wp h Pre (fun _ t => wp h Pre P (l'.forM g) t) (l.forM g) s := by
  have bind : ∀ {p : Prog Q R Unit} {f : Unit → Prog Q R Unit} {P s},
      wp h Pre P (p >>= f) s = wp h Pre (fun x t => wp h Pre P (f x) t) p s := fun {p f P s} => by
    induction p generalizing s with
    | ret x => rfl
    | draw q k ih => exact forall_congr fun b => ih b
    | ask x k ih => exact congrArg (_ ∧ ·) (ih _)
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => exact bind.trans ((congrArg (wp h Pre · _ s) (funext₂ fun _ _ => ih)).trans bind.symm)
theorem wp_forM {g : ι → Prog Q R Unit} {I : St → Prop} {J : ι → St → Prop} (l : List ι)
    (a : ∀ i ∈ l, ∀ s, I s → wp h Pre (fun _ t => I t ∧ J i t ∧ ∀ j, J j s → J j t) (g i) s) {s} (b : I s) :
    wp h Pre (fun _ t => I t ∧ (∀ i ∈ l, J i t) ∧ ∀ j, J j s → J j t) (l.forM g) s := by
  induction l generalizing s with
  | nil => exact ⟨b, nofun, fun _ => id⟩
  | cons i l ih =>
    refine wp_seq (a i (by simp) s b) fun _ t c => wp_mono (fun _ u d => ⟨d.1, fun j e => ?_, fun j e =>
      d.2.2 j (c.2.2 j e)⟩) (ih (fun j e => a j (by simp [e])) c.1)
    rcases List.mem_cons.1 e with rfl | e
    exacts [d.2.2 _ c.2.1, d.2.1 j e]

/-- The program makes calls that P allows, and no others. -/
def Only (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only P (k b) | .ask x k => P x ∧ ∀ v, Only P (k v)
theorem only_bind {P : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (a : Only P p) (b : ∀ x, Only P (f x)) :
    Only P (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw q k ih => exact fun v => ih v (a v)
  | ask x k ih => exact ⟨a.1, fun v => ih v (a.2 v)⟩
theorem only_map {P : Q → Prop} {p : Prog Q R α} (f : α → β) (a : Only P p) : Only P (f <$> p) :=
  only_bind a fun _ => trivial
theorem only_call {P : Q → Prop} {x : Q} (a : P x) : Only P (call x : Prog Q R (R x)) := ⟨a, fun _ => trivial⟩
theorem only_mapM {P : Q → Prop} {g : ι → Prog Q R β} (a : ∀ i, Only P (g i)) (l : List ι) : Only P (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact only_bind (a i) fun _ => only_bind ih fun _ => trivial
theorem wp_only {P : Q → Prop} {I : St → Prop} (a : ∀ x s, P x → I s → Pre x s ∧ I (h x s).2) {p : Prog Q R α}
    (o : Only P p) {s} (b : I s) : wp h Pre (fun _ => I) p s := by
  induction p generalizing s with
  | ret x => exact b
  | draw q k ih => exact fun v => ih v (o v) b
  | ask x k ih => exact ⟨(a x s o.1 b).1, ih _ (o.2 _) (a x s o.1 b).2⟩

variable {h' : (x : Q) → St' → R x × St'} {Bad : St → Prop} {Rel : St' → St → Prop}
/-- Two hosts that answer alike on calls that meet Pre, until the first one is in a bad state. -/
theorem go_alike (keep : ∀ x s, Bad s → Bad (h x s).2) (step : ∀ x t s, Rel t s → Pre x s → ¬ Bad (h x s).2 →
      (h' x t).1 = (h x s).1 ∧ Rel (h' x t).2 (h x s).2) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) {t s}
    (r : Rel t s) (w : wp h Pre (fun _ _ => True) p s) :
    go h' (fun a _ => g a) p t ≤ go h (fun a _ => g a) p s + go h (fun _ s => ind (Bad s)) p s ∧
      go h (fun a _ => g a) p s ≤ go h' (fun a _ => g a) p t + go h (fun _ s => ind (Bad s)) p s := by
  induction p generalizing t s with
  | ret a => exact ⟨le_self_add, le_self_add⟩
  | draw q k ih =>
    simp only [go, ← ENNReal.tsum_add, ← mul_add]
    exact ⟨ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b r (w b)).1 _,
      ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b r (w b)).2 _⟩
  | ask x k ih =>
    by_cases b : Bad (h x s).2
    · have : go h (fun _ s => ind (Bad s)) (.ask x k) s = 1 :=
        go_one keep (fun _ _ a => if_pos a) (k (h x s).1) _ b
      rw [this]
      exact ⟨(go_le_one (fun a _ => hg a) _ _).trans le_add_self, (go_le_one (fun a _ => hg a) _ _).trans le_add_self⟩
    · obtain ⟨e, r'⟩ := step x t s r w.1 b
      simp only [go, e]
      exact ih _ r' w.2
/-- An event E of the second host that is settled when the two hosts part. -/
theorem go_part {E Z : St' → Prop} (keep : ∀ x s, Bad s → Bad (h x s).2) (zero : ∀ x t, Z t → Z (h' x t).2)
    (no : ∀ t, Z t → ¬ E t) (no' : ∀ t s, Rel t s → ¬ E t)
    (step : ∀ x t s, Rel t s → Pre x s → ¬ Bad (h x s).2 →
      Z (h' x t).2 ∨ ((h' x t).1 = (h x s).1 ∧ Rel (h' x t).2 (h x s).2)) (p : Prog Q R α) {t s} (r : Rel t s)
    (w : wp h Pre (fun _ _ => True) p s) : go h' (fun _ t => ind (E t)) p t ≤ go h (fun _ s => ind (Bad s)) p s := by
  induction p generalizing t s with
  | ret a => exact (if_neg (no' t s r)).trans_le zero_le
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b r (w b)) _
  | ask x k ih =>
    by_cases b : Bad (h x s).2
    · exact (go_le_one (fun _ _ => by unfold ind; split_ifs <;> simp) _ _).trans_eq
        (go_one keep (fun _ _ a => if_pos a) (k (h x s).1) _ b).symm
    · rcases step x t s r w.1 b with z | ⟨e, r'⟩
      · exact (go_zero zero (fun _ t a => if_neg (no t a)) _ _ z).trans_le zero_le
      · simp only [go, e]
        exact ih _ r' w.2

variable {T T' : Type} [Fintype T] [Fintype T']
theorem mean_inst (i j : Fintype ι) (g : ι → ℝ≥0∞) : @mean ι i g = @mean ι j g := by rw [Subsingleton.elim i j]
theorem mean_comm [Nonempty T] [Nonempty T'] (g : T → T' → ℝ≥0∞) :
    (mean T fun a => mean T' (g a)) = mean T' fun b => mean T (g · b) := by
  rw [← mean_prod fun y : T × T' => g y.1 y.2, mean_equiv (Equiv.prodComm T' T), mean_prod]
  rfl
theorem le_mean [Nonempty T] {c : ℝ≥0∞} {g : T → ℝ≥0∞} (a : ∀ t, c ≤ g t) : c ≤ mean T g :=
  (mean_const c).ge.trans (mean_mono a)
theorem mean_share {A S B O : Type} [Finite A] [Finite S] [Finite B] [Finite O] [Nonempty A] [Nonempty S] [Nonempty B]
    [Nonempty O] (i : Fintype (A × S)) (j : Fintype (B × S × O)) {g : A × S → ℝ≥0∞} {g' : B × S × O → ℝ≥0∞}
    (a : ∀ a s b o, g (a, s) ≤ g' (b, s, o)) : @mean _ i g ≤ @mean _ j g' := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite S
  have := Fintype.ofFinite B
  have := Fintype.ofFinite O
  rw [mean_inst i (instFintypeProd _ _), mean_inst j (instFintypeProd _ _), mean_prod, mean_prod]
  refine mean_le fun x => le_mean fun b => ?_
  rw [mean_prod]
  exact mean_mono fun s => le_mean fun o => a x s b o
theorem toReal_mean {g : T → ℝ≥0∞} (a : ∀ t, g t ≤ 1) :
    (∑ t, (g t).toReal) / Fintype.card T = (mean T g).toReal := by
  rw [mean, ENNReal.toReal_div, ENNReal.toReal_sum fun t _ => ne_top_of_le_ne_top ENNReal.one_ne_top (a t),
    ENNReal.toReal_natCast]
end Seed.Go.Drift
