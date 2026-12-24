import Resets.Proof.Pads
/-! # The padded game as one program that asks for pads -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [AddCommGroup P.Out] [AddCommGroup T] [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Fintype P.Out]
  {lead : U.Head → Option P.Round} {tell : τ.Id → P.Node U → List τ.Mark} (C : Finset τ.Id) (key : Slot τ → K)

def Top.call (x : (O ⊕ Calls' P U K T C) ⊕ Cover P U T) : Top P U K T C (Two (Two RO Call.Ans) (fun _ => P.Out) x) :=
  Common.call x
def reads (t : Slot τ) (n : P.Node U) : Top P U K T C (P.Val T t) :=
  if h : Hid C t then Top.call C (.inl (.inr (.priv t h n))) else Top.call C (.inl (.inr (.pub t (key t) n)))
def need (i : τ.Id) : (x : O ⊕ P.Need U) → Top P U K T C (Two RO (Sessions.Need.Ans T) x)
  | .inl o => Top.call C (.inl (.inl o))
  | .inr (.coins n) => reads C key (i, none) n
  | .inr (.give j n) => reads C key (i, some j) n
  | .inr (.pad n) => Top.call C (.inr (.pad i n))
def middle : (x : Move (P.padded U K T lead tell)) → Log (P.padded U K T lead tell) × (τ.Id → P.Padder U) →
    Top P U K T C (x.Reply × Log (P.padded U K T lead tell) × (τ.Id → P.Padder U))
  | .oracle (.inl o), s => (·, s) <$> Top.call C (.inl (.inl o))
  | .oracle (.inr (.inl z, n)), s => (·, s) <$> Top.call C (.inl (.inr (.pub z.1 z.2 n)))
  | .oracle (.inr (.inr z, n)), s => (·, s) <$> Top.call C (.inr (.ask z.1 n z.2))
  | .corrupt _, s => pure (none, s)
  | .ideal _ x, _ => x.elim
  | .step i run x, s => if i ∉ C ∧ (x.isLeft → ∀ t, ¬ s.1.Started i run t) then
      (fun r => (some r.1, s.1.add (.step i run x r.1.1 r.1.2), update s.2 i r.2)) <$>
        ((s.2 i).act lead tell i run x).via (need C key i) else pure (none, s)
def raised (p : Prog O RO α) : Top P U K T C α := p.via fun o => Top.call C (.inl (.inl o))
variable (A : Adversary (P.padded U K T lead tell) α) (V : α → τ.Pub → Prog O RO Prop)
  (Φ : α → Log (P.padded U K T lead tell) → Prop) (r : τ.Pub × (τ.Id → P.Store))
def entire : Top P U K T C Prop := do
  let x ← (A (r.1, fun i => if i ∈ C then
    some (⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩, holds K key i) else none)).serve (middle C key)
    (⟨r.1, C.toList.map .corrupt⟩, fun i => ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, ∅⟩)
  (· ∧ Φ x.1 x.2.1) <$> raised C (V x.1 x.2.1.pub)

theorem entire_congr {key key' : Slot τ → K} (e : ∀ t, ¬ Hid C t → key t = key' t) :
    entire C key A V Φ r = entire C key' A V Φ r := by
  have e0 : ∀ t (n : P.Node U), reads (T := T) C key t n = reads C key' t n := fun t n => by
    unfold reads; split_ifs with c
    exacts [rfl, by rw [e t c]]
  have e1 : need (P := P) (U := U) (T := T) C key = need C key' := by
    funext i x
    rcases x with o | n | ⟨j, n⟩ | n
    exacts [rfl, e0 _ _, e0 _ _, rfl]
  have e2 : middle (lead := lead) (tell := tell) (T := T) C key = middle C key' := by
    funext x s
    rcases x with (o | ⟨z | z, n⟩) | _ | _ | ⟨_, x⟩
    exacts [rfl, rfl, rfl, by simp only [middle, e1], rfl, x.elim]
  have e3 : ∀ i ∈ C, holds K key i = holds K key' i := fun i c => funext fun t => by
    unfold holds; split_ifs with d
    · exact e t fun y => d.elim (fun d => y.1 (d ▸ c)) fun d => y.2 i d c
    · rfl
  simp only [entire, e2]
  congr 4; funext i; split_ifs with c
  exacts [by rw [e3 i c], rfl]
/-- A count of calls passes from the adversary to the whole game if honest steps make no marked call. -/
theorem entire_calls (o : Move (P.padded U K T lead tell) → Bool) (o' : (O ⊕ Calls' P U K T C) ⊕ Cover P U T → Bool) {q : ℕ}
    (h1 : ∀ x, o' (.inl (.inl x)) = false) (h2 : ∀ t h n, o' (.inl (.inr (.priv t h n))) = false)
    (h3 : ∀ t k n, o' (.inl (.inr (.pub t k n))) = true → Hid C t ∧ o (.oracle (.inr (.inl (t, k), n))) = true)
    (h4 : ∀ i n k, o' (.inr (.ask i n k)) = true → o (.oracle (.inr (.inr (i, k), n))) = true)
    (h5 : ∀ i ∉ C, ∀ n, o' (.inr (.pad i n)) = false) (hA : ∀ x, (A x).Calls o q) : (entire C key A V Φ r).Calls o' q := by
  have one : ∀ {γ : Type} x (f : _ → γ) m, (o' x).toNat ≤ m → (f <$> Top.call C x).Calls o' m := fun _ _ _ h => ⟨h, fun _ => trivial⟩
  have le : ∀ {a b : Bool}, (a = true → b = true) → a.toNat ≤ 1 * b.toNat := fun {a b} h => by cases a <;> cases b <;> simp_all
  have rd : ∀ t n, (reads C key t n).Calls o' (0 * 0) := fun t n => by
    unfold reads; split_ifs with c
    · exact ⟨by rw [h2]; rfl, fun _ => trivial⟩
    · exact ⟨by rw [Bool.eq_false_iff.2 fun y => c (h3 _ _ _ y).1]; rfl, fun _ => trivial⟩
  refine (Prog.Calls.bind (b := 0) (Prog.Calls.serve (k := 1) (fun x s => ?_) (hA _) _) fun _ => Prog.Calls.map
    (Prog.Calls.via (k := 0) (o := fun _ => false) (g := fun o => Top.call C (.inl (.inl o)))
      (fun x => ⟨by rw [h1]; rfl, fun _ => trivial⟩) (Prog.Calls.none _ 0))).mono (by simp)
  rcases x with (x | ⟨⟨t, k⟩ | ⟨i, k⟩, n⟩) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact one _ _ _ (by rw [h1]; exact Nat.zero_le _)
  · exact one _ _ _ (le fun y => (h3 _ _ _ y).2)
  · exact one _ _ _ (le (h4 _ _ _))
  · simp only [middle]; split_ifs with c
    · refine ((Prog.Calls.via (k := 0) (o := fun _ => false) (fun x => ?_) (Prog.Calls.none _ 0)).mono (by simp)).map
      rcases x with x | n | ⟨j, n⟩ | n
      exacts [⟨by rw [h1]; rfl, fun _ => trivial⟩, rd _ _, rd _ _, ⟨by rw [h5 i c.1]; rfl, fun _ => trivial⟩]
    · trivial
  · trivial
  · exact x.elim

/-! ## Rule 0 as a program over keyed calls -/
variable (h : (x : O) → σ → PMF (RO x × σ))
abbrev Low (P : Sessions τ O RO) (U : Headers τ) (T : Type) := Two RO fun _ : τ.Id × P.Node U × Option T => P.Out
def low : (x : O ⊕ τ.Id × P.Node U × Option T) → Cells P U T × σ → PMF (Low P U T x × Cells P U T × σ)
  | .inl o, u => (h o u.2).map fun r => (r.1, u.1, r.2)
  | .inr z, u => (cell z u.1).map fun r => (r.1, r.2, u.2)
abbrev Flat (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [Fintype T] [Nonempty T] (C : Finset τ.Id) :=
  D (O ⊕ τ.Id × P.Node U × Option T) (Low P U T) K (P.Node U) (P.val T) (Hid C) (Fintype.card T : ℝ≥0∞)⁻¹
def Flat.call (x : (O ⊕ τ.Id × P.Node U × Option T) ⊕ Calls' P U K T C) :
    Flat P U K T C (Two (Low P U T) Call.Ans x) := Common.call x
def Flat.tag (i : τ.Id) (n : P.Node U) (j : τ.Id) : Flat P U K T C T :=
  if h : Hid C (j, some i) then Flat.call C (.inr (.priv (j, some i) h n))
  else Flat.call C (.inr (.pub (j, some i) (key (j, some i)) n))
def flat : (x : (O ⊕ Calls' P U K T C) ⊕ Cover P U T) → Flat P U K T C (Two (Two RO Call.Ans) (fun _ => P.Out) x)
  | .inl (.inl o) => Flat.call C (.inl (.inl o))
  | .inl (.inr c) => Flat.call C (.inr c)
  | .inr (.pad i n) => (sumOver (Flat.tag C key i n) (others i n)).bind fun k => Flat.call C (.inl (.inr (i, n, some k)))
  | .inr (.ask i n k) => Flat.call C (.inl (.inr (i, n, some k)))
theorem law_sum (ky i n) (l) (t : Tb P U K T) (u) : lawWith (host (low h) ky false) (sumOver (Flat.tag C key i n) l) (t, u) =
    (total C key ky i n l t).map fun r => (r.1, r.2, u) := by
  induction l generalizing t with
  | nil => simp only [sumOver, total, lawWith_pure, PMF.pure_map]
  | cons j l ih =>
    simp only [sumOver, total, lawWith_seq, lawWith_pure, Flat.tag, PMF.map_bind, PMF.map_comp]
    by_cases c : Hid C (j, some i)
    · rw [dif_pos c, if_pos c]; simp only [Flat.call, lawWith_call, host, PMF.bind_map, comp_def, ih]; rfl
    · rw [dif_neg c, if_neg c]; simp only [Flat.call, lawWith_call, host, PMF.bind_map, comp_def, ih]; rfl
theorem val_flat (ky) (p : Top P U K T C α) (u) :
    lawWith (host (low h) ky false) (p.via (flat C key)) u = lawWith (top C key h ky 0) p u := by
  rw [lawWith_via]
  congr 1; funext x ⟨t, X, s⟩
  rcases x with (o | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨i, n⟩ | ⟨i, n, k⟩ <;>
    simp only [flat, top, Flat.call, lawWith_call, lawWith_bind, law_sum, host, low, PMF.map_comp, PMF.bind_map, cond_false,
      true_or, if_true, Fin.reduceEq, if_false, comp_def]
theorem flat_congr {key key' : Slot τ → K} (e : ∀ t, ¬ Hid C t → key t = key' t) :
    flat (P := P) (U := U) (T := T) C key = flat C key' := by
  have : ∀ i n, Flat.tag (P := P) (U := U) (T := T) C key i n = Flat.tag C key' i n := fun i n => funext fun j => by
    unfold Flat.tag; split_ifs with c
    exacts [rfl, by rw [e _ c]]
  funext x
  rcases x with (o | c) | ⟨i, n⟩ | ⟨i, n, k⟩
  exacts [rfl, rfl, by simp only [flat, this], rfl]
theorem keys_le {q q' : ℕ} (hA : Bounded A q q') (X s) :
    mean (unif (Slot τ → K)) (fun key => val C key h (fun t => some (key t)) 0 (entire C key A V Φ r) (fun _ => none, X, s)) ≤
    mean (unif (Slot τ → K)) (fun key => val C key h (fun _ => none) 0 (entire C key A V Φ r) (fun _ => none, X, s)) +
      q / Fintype.card K := by
  simp only [val, ← val_flat]
  refine (mean_mono _ fun key _ => (hidden_le _ key _ _).trans (mean_add ..).le).trans ?_
  rw [mean_add]
  refine add_le_add le_rfl ?_
  rw [mean_mix (hid := Hid C)]
  refine mean_le _ fun key _ => le_trans (le_of_eq (mean_congr _ fun key' _ => ?_))
    (met_le (low h) (p := (entire C key A V Φ r).via (flat C key)) ?_ (X, s))
  · rw [entire_congr C A V Φ r (key' := key) fun t y => if_neg y, flat_congr C (key' := key) fun t y => if_neg y]
    exact mean_congr _ fun x _ => ind_congr (exists₂_congr fun t n => and_congr_right fun y => by simp only []; rw [if_pos y])
  have tag : ∀ i n l, (sumOver (Flat.tag (P := P) (U := U) (T := T) C key i n) l).Calls tries 0 := fun i n l => by
    induction l with
    | nil => trivial
    | cons j l ih =>
      refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => Prog.Calls.bind (a := 0) (b := 0) ih fun _ => trivial
      unfold Flat.tag; split_ifs with c
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨by simp [tries, c], fun _ => trivial⟩]
  refine (Prog.Calls.via (k := 1) (o := fun | .inl (.inr (.pub t ..)) => decide (Hid C t) | _ => false) (fun x => ?_)
    (entire_calls C key A V Φ r _ _ (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ y => ⟨of_decide_eq_true y, rfl⟩)
      (fun _ _ _ y => by cases y) (fun _ _ _ => rfl) fun x => (hA x).1)).mono (by simp)
  rcases x with (o | ⟨t, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨i, n⟩ | ⟨i, n, k⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, ⟨by by_cases c : Hid C t <;> simp [tries, c], fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, Prog.Calls.bind (a := 0) (b := 0) (tag _ _ _) fun _ => ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩]

/-! ## The padded game is this program under the true keys -/
variable {h}
theorem law_raised (ky rule) (p : Prog O RO α) (t : Tb P U K T) (X s) :
    lawWith (top C key h ky rule) (raised C p) (t, X, s) = (lawWith h p s).map fun r => (r.1, t, X, r.2) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [raised, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    change (PMF.map _ (PMF.map _ (h x s))).bind _ = PMF.map _ ((h x s).bind _)
    rw [PMF.map_comp, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
def three (P : Sessions τ O RO) (U : Headers τ) (K T : Type) [AddCommGroup P.Out] [AddCommGroup T] [Fintype T]
    [Fintype P.Out] (h : (x : O) → σ → PMF (RO x × σ)) := under h (keeps (V := RO) (P.more U K T))
theorem three_inl (o t s) : three P U K T h (.inl o) (t, s) = (h o s).map fun r => (r.1, t, r.2) := by
  simp only [three, under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem three_inr (z t s) : three P U K T h (.inr z) (t, s) = (ro (P.more U K T) z t).map fun r => (r.1, r.2, s) := by
  rcases c : t z with _ | v
  · simp only [three, under, keeps, c, ro_none _ c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [three, under, keeps, c, ro_some _ c, lawWith_pure, PMF.pure_map]
theorem law_three (p : Prog O RO α) (t s) :
    lawWith (three P U K T h) (onOracles p) (t, s) = (lawWith h p s).map fun r => (r.1, t, r.2) := by
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]; rfl
  | draw l k ih => simp only [onOracles, Prog.via, lawWith, PMF.map_bind] at ih ⊢; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    change (three P U K T h (.inl x) (t, s)).bind _ = PMF.map _ ((h x s).bind _)
    rw [three_inl, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
def Alike' (u : Tab (P.MoreVal U K T) × σ) (u' : Tb P U K T × Cells P U T × σ) : Prop :=
  u.2 = u'.2.2 ∧ (∀ t k n, u.1 (.inl (t, k), n) = u'.1 (t, some k, n)) ∧ ∀ i n k, u.1 (.inr (i, k), n) = u'.2.1 (i, n, some k)
theorem upd_ne' {A : Type} {B : A → Type} {d : DecidableEq A} {f : (a : A) → B a} {a a' : A} {v : B a'} (h : a ≠ a') :
    @update A B d f a' v a = f a := update_of_ne h v f
theorem three_key (t k n) {u u'} (e : Alike' u u') : Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 (r'.2, u'.2)) 1 0
    (three P U K T h (.inr (.inl (t, k), n)) u) (rd (P.val T) (t, some k, n) u'.1) := by
  obtain ⟨a, s⟩ := u
  obtain ⟨e0, e1, e2⟩ := e
  rw [three_inr]
  rcases c : a (.inl (t, k), n) with _ | v
  · rw [rd, ro_none _ c, ro_none _ ((e1 ..).symm.trans c), PMF.map_comp]
    refine coupled_maps (P.val T t) _ _ fun v _ => ⟨rfl, e0, fun t₁ k₁ n₁ => ?_, fun _ _ _ => ?_⟩ <;> dsimp only [comp]
    · by_cases d : (t₁, k₁, n₁) = (t, k, n)
      · cases d; simp
      · rw [upd_ne' fun y => d (by cases y; rfl), upd_ne' fun y => d (by cases y; rfl)]; exact e1 ..
    · rw [upd_ne' fun y => by cases y]; exact e2 ..
  · rw [rd, ro_some _ c, ro_some _ ((e1 ..).symm.trans c), PMF.pure_map]; exact Coupled.pure ⟨rfl, e0, e1, e2⟩
theorem three_cell (i n k) {u u'} (e : Alike' u u') : Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 (u'.1, r'.2, u'.2.2)) 1 0
    (three P U K T h (.inr (.inr (i, k), n)) u) (cell (i, n, some k) u'.2.1) := by
  obtain ⟨a, s⟩ := u
  obtain ⟨e0, e1, e2⟩ := e
  rw [three_inr]
  rcases c : a (.inr (i, k), n) with _ | v
  · rw [cell, ro_none _ c, ro_none _ ((e2 ..).symm.trans c), PMF.map_comp]
    refine coupled_maps (unif P.Out) _ _ fun v _ => ⟨rfl, e0, fun _ _ _ => ?_, fun i₁ n₁ k₁ => ?_⟩ <;> dsimp only [comp]
    · rw [upd_ne' fun y => by cases y]; exact e1 ..
    · by_cases d : (i₁, n₁, k₁) = (i, n, k)
      · cases d; simp
      · rw [upd_ne' fun y => d (by cases y; rfl), upd_ne' fun y => d (by cases y; rfl)]; exact e2 ..
  · rw [cell, ro_some _ c, ro_some _ ((e2 ..).symm.trans c), PMF.pure_map]; exact Coupled.pure ⟨rfl, e0, e1, e2⟩
theorem coupled_right {γ δ δ' : Type} {Rel : γ → δ' → Prop} {p : PMF γ} {p' : PMF δ} {g : δ → δ'}
    (c : Coupled (fun a b => Rel a (g b)) 1 0 p p') : Coupled Rel 1 0 p (p'.map g) := by
  rw [← PMF.map_id p]; exact Coupled.map c

theorem three_sum (i n) (kk : Slot τ → K) (hk : ∀ j, kk (j, some i) = key (j, some i)) (v : Cells P U T × σ) (l) (u)
    (t : Tb P U K T) (z : Alike' u (t, v)) : Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 (r'.2, v)) 1 0
      (lawWith (three P U K T h) (sumOver (fun j => call (R := Two RO (P.MoreVal U K T))
        (.inr (.inl ((j, some i), kk (j, some i)), n))) l) u) (total C key (fun t => some (key t)) i n l t) := by
  induction l generalizing u t with
  | nil => exact Coupled.pure ⟨rfl, z⟩
  | cons j l ih =>
    rw [sumOver, total, ite_self, lawWith_seq, lawWith_call, hk]
    refine ((three_key _ _ n z).bind (k₂ := 1) (ε₂ := 0) fun r r' y => ?_).mono (fun _ _ y => y) (by simp) (by simp)
    rw [lawWith_seq]
    refine Coupled.map (f := fun b : T × _ => (r.1 + b.1, b.2)) ((ih r.2 r'.2 y.2).mono (fun _ _ y' => ?_) le_rfl le_rfl)
    exact ⟨by rw [y.1, y'.1], y'.2⟩
theorem three_pad (i n) (kk : Slot τ → K) (hk : ∀ j, kk (j, some i) = key (j, some i)) {u u'} (z : Alike' u u') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 r'.2) 1 0
      (lawWith (three P U K T h) (do
        call (R := Two RO (P.MoreVal U K T)) (.inr (.inr (i, ← sumOver (fun j => call (R := Two RO (P.MoreVal U K T))
          (.inr (.inl ((j, some i), kk (j, some i)), n))) (others i n)), n))) u)
      (lawWith (top C key h (fun t => some (key t)) 0) (need C key i (.inr (.pad n))) u') := by
  rw [need, Top.call, lawWith_call, lawWith_seq, top, if_neg (by decide)]
  refine ((three_sum C key i n kk hk u'.2 _ u u'.1 z).bind (k₂ := 1) (ε₂ := 0) fun r r' y => ?_).mono (fun _ _ y => y)
    (by simp) (by simp)
  rw [lawWith_call, if_pos (.inl rfl), y.1]; exact coupled_right (three_cell i n r'.1 y.2)

theorem padded_agree (f) (x : Move (P.padded U K T lead tell)) (u) (v)
    (e : u.1.log = v.1.1 ∧ (∀ i, u.1.log.Corrupt i ↔ i ∈ C) ∧ (∀ i, u.1.state i = (v.1.2 i, holds K key i)) ∧ Alike' u.2 v.2) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1.log = r'.2.1.1 ∧ (∀ i, r.2.1.log.Corrupt i ↔ i ∈ C) ∧
        (∀ i, r.2.1.state i = (r'.2.1.2 i, holds K key i)) ∧ Alike' r.2.2 r'.2.2) 1 0
      (under (three P U K T h) (Model.static f : Model (P.padded U K T lead tell)).answer x u)
      (under (top C key h (fun t => some (key t)) 0) (middle C key) x v) := by
  obtain ⟨g, a, s⟩ := u
  obtain ⟨⟨w, c⟩, t', X', s'⟩ := v
  obtain ⟨rfl, e0, e1, e2⟩ : g.log = w ∧ (∀ i, g.log.Corrupt i ↔ i ∈ C) ∧ (∀ i, g.state i = (c i, holds K key i)) ∧
    Alike' (a, s) (t', X', s') := e
  have hk : ∀ i t, t.1 = i ∨ t.2 = some i → (g.state i).2 t = key t := fun i t y => by rw [e1 i]; exact if_pos y
  have orc : ∀ o u u', Alike' u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 r'.2) 1 0 (three P U K T h (.inl o) u)
      (top C key h (fun t => some (key t)) 0 (.inl (.inl o)) u') := by
    rintro o ⟨_, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, z⟩
    simp only [three_inl, top, host, PMF.map_comp]
    exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, z⟩
  have rd' : ∀ t n u u', Alike' u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Alike' r.2 r'.2) 1 0
      (three P U K T h (.inr (.inl (t, key t), n)) u) (lawWith (top C key h (fun t => some (key t)) 0) (reads C key t n) u') := by
    intro t n u u' y
    unfold reads; split_ifs <;> simp only [Top.call, lawWith_call, top, host, PMF.map_comp] <;>
      exact coupled_right (three_key t _ n y)
  rcases x with (o | ⟨⟨t, k⟩ | ⟨i, k⟩, n⟩) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · simp only [under, Model.answer, middle, lawWith_map, Top.call, lawWith_call, PMF.map_comp]
    refine Coupled.map ((orc o _ _ e2).mono (fun _ _ y => ?_) le_rfl le_rfl)
    exact ⟨y.1, rfl, e0, e1, y.2⟩
  · simp only [under, Model.answer, middle, lawWith_map, Top.call, lawWith_call, top, host, PMF.map_comp]
    refine Coupled.map ((three_key t k n e2).mono (fun _ _ y => ?_) le_rfl le_rfl)
    exact ⟨y.1, rfl, e0, e1, y.2⟩
  · simp only [under, Model.answer, middle, lawWith_map, Top.call, lawWith_call, top, true_or, if_true, PMF.map_comp]
    refine Coupled.map ((three_cell i n k e2).mono (fun _ _ y => ?_) le_rfl le_rfl)
    exact ⟨y.1, rfl, e0, e1, y.2⟩
  · by_cases d : ¬ g.log.Corrupt i ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
    · have d' : i ∉ C ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) := by rwa [← e0]
      simp only [under, answer_step f d, middle, if_pos d', lawWith, lawWith_bind, lawWith_map, PMF.pure_bind, e1 i,
        PMF.map_comp, PMF.map_bind, PMF.pure_map]
      rw [serve_onOracles (S := P.padded U K T lead tell)]
      simp only [lawWith_bind, lawWith_map, lawWith, lawWith_via, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
      refine Coupled.map ((Coupled.exact (Inv := Alike') (fun y u u' z => ?_) _ e2).mono (fun r r' y => ?_) le_rfl le_rfl)
      · rcases y with o | n | ⟨j, n⟩ | n
        · simp only [need, Top.call, lawWith_call]; exact orc o u u' z
        · rw [lawWith_call, hk i _ (.inl rfl)]; exact rd' (i, none) n u u' z
        · rw [lawWith_call, hk i _ (.inl rfl)]; exact rd' (i, some j) n u u' z
        · exact three_pad C key i n (g.state i).2 (fun j => hk i _ (.inr rfl)) z
      · rw [y.1]
        refine ⟨rfl, rfl, fun j => (corrupt_add ..).trans (e0 j), fun j => ?_, y.2⟩
        by_cases c : j = i
        · subst c; simp
        · simpa [c] using e1 j
    · rw [under_ret (answer_refused f d), under_ret (a := (none, g.log, c))
        (by simp only [middle]; rw [if_neg (by rwa [← e0])]; rfl)]
      exact Coupled.pure ⟨rfl, rfl, e0, e1, e2⟩
  · rw [under_ret (a := (none, g)) (by simp [Model.answer, Model.static]; rfl), under_ret (a := (none, g.log, c)) rfl]
    exact Coupled.pure ⟨rfl, rfl, e0, e1, e2⟩
  · exact x.elim
end Resets
