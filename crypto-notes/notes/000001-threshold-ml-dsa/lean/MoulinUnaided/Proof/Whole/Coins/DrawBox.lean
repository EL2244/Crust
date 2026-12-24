import MoulinUnaided.Proof.Whole.Coins.DrawCell
open Common.Hop Common.Hop.Keyed
noncomputable section
namespace MoulinUnaided.Whole.Draws.Hash
open Classical Function Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab avg_map avg_bind' avg_mono val_ret val_draw val_ask val_pure val_bind val_bind' val_aside val_project)
variable {ι L B Q Q' Z α σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem serve_le {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → υ → PMF (R x × υ)} (Rel : σ → τ → υ → Prop) {fin : α × σ → τ → ℝ≥0∞} {fin' : α → υ → ℝ≥0∞}
    (last : ∀ a s t u, Rel s t u → fin (a, s) t ≤ fin' a u)
    (step : ∀ x s t u F (F' : R x × υ → ℝ≥0∞), Rel s t u → (∀ r s' t' u', Rel s' t' u' → F (r, s') t' ≤ F' (r, u')) →
      val g F (h x s) t ≤ avg (h' x u) F') (p : Prog Q R α) :
    ∀ s t u, Rel s t u → val g fin (p.serve h s) t ≤ val h' fin' p u := by
  induction p with
  | ret a => intro s t u e; simpa [Prog.serve] using last a s t u e
  | draw q k ih => intro s t u e; simp only [Prog.serve, Tool.Hyb.val_draw]; exact avg_mono _ fun b => ih b s t u e
  | ask x k ih =>
    intro s t u e
    simp only [Prog.serve, val_bind', Tool.Hyb.val_ask]
    exact step x s t u _ _ e fun r s' t' u' e' => ih r s' t' u' e'
def law (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ × Tab V) : PMF (R x × σ × Tab V) :=
  (lazyT ν (h x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem box_val (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R Bool) (s : σ) (T : Tab V) :
    lazy ν (Moment.rest h (fun _ => True) p s) T true = val (law ν h) (fun b _ => indB b) p (s, T) :=
  (lazy_run ν h (fun b _ => pure (b && @decide True (propDecidable _))) p s T).trans
    (congrArg (val _ · p _) (funext fun b => funext fun _ => by cases b <;> simp [lazy_pure, indB]))
theorem avg_ask (ν : (z : Z) → PMF (V z)) (z : Z) (k : V z → Prog Z V α) (T : Tab V) (φ : α × Tab V → ℝ≥0∞) :
    avg (lazyT ν (.ask z k) T) φ = avg (tab ν z T) fun r => avg (lazyT ν (k r.1) r.2) φ := by
  cases e : T z with
  | some v => simp [lazyT_ask_some k e, tab, e, avg_pure]
  | none => simp [lazyT_ask_none k e, tab, e, avg_bind', Tool.Hyb.avg_map]

variable (K : ℕ) (read : L → PMF ℕ → Option (B → ℕ))
variable (ι B) in
abbrev Hidden := Call.Reply (N := Key) (fun _ : Unit => Fin K → B) fun (_ : ι) (_ : Unit) => True
variable (ι) in
def toNames : Layer Unit (With B K fun _ : Indexed ι L => ℕ) Bool Unit (Hidden ι B K) Bool :=
  ⟨Unit, Empty, Nothing, fun e => e.elim, fun i => pure (i, ()), fun
    | .inl (c, n, l, p), u => if h : n < K then (read l p).elim (.draw p fun j => .ret (j, u)) fun r =>
        .ask (.inl (.eval c () trivial)) fun w : Fin K → B => .ret (r (w ⟨n, h⟩), u) else .draw p fun j => .ret (j, u)
    | .inr k, u => .ask (.inl (.ask k ())) fun w => .ret (w, u), fun b _ => pure b⟩
theorem val_names (g : (y : _) → τ → PMF (Hidden ι B K y × τ)) (D : Caller (With B K fun _ : Indexed ι L => ℕ)) (t : τ) :
    val g (fun b _ => indB b) ((toNames ι K read).run D ()) t = val (both g (toNames ι K read).ν) (fun r _ => indB r.1)
      ((D ()).serve (toNames ι K read).host ()) (t, fun _ => none) :=
  (val_aside ..).trans ((val_bind _ _ ((D ()).serve (toNames ι K read).host ()) _ _).trans
    (congrArg (val _ · _ _) (funext fun _ => funext fun _ => val_pure ..)))
variable (ι B) in
abbrev Kept := Tab (Cell.Ans (N := Key) (H := ι) fun _ : Unit => Fin K → B)
def known (T : Kept ι B K) : Tab fun _ : Key => Fin K → B := fun k => T (.base k ())
theorem known_put (T : Kept ι B K) (k : Key) (w : Fin K → B) :
    known K (update T (.base k ()) (some w)) = @update _ _ (fun _ _ => propDecidable _) (known K T) k (some w) :=
  funext fun k' => by
    by_cases e : k' = k
    · subst e; exact Moment.upd_self.trans (Moment.upd_self (A := fun _ : Key => Option (Fin K → B))).symm
    · exact (Moment.upd_ne (by simpa using e)).trans
        (Moment.upd_ne (A := fun _ : Key => Option (Fin K → B)) (T := known K T) e).symm
def named (T : Kept ι B K) : ι → Option Key := fun c => T (.name c)
theorem named_put (T : Kept ι B K) (c : ι) (k : Key) :
    named K (update T (.name c) (some k)) = update (named K T) c (some k) := funext fun c' => by
  by_cases e : c' = c
  · subst e; exact Moment.upd_self.trans (by rw [update_self])
  · exact (Moment.upd_ne (by simpa using e)).trans (by rw [update_of_ne e]; rfl)
theorem known_name (T : Kept ι B K) (c : ι) (k : Key) : known K (update T (.name c) (some k)) = known K T :=
  funext fun _ => update_of_ne (by simp) ..
theorem named_base (T : Kept ι B K) (k : Key) (w : Fin K → B) : named K (update T (.base k ()) (some w)) = named K T :=
  funext fun _ => update_of_ne (by simp) ..
variable [Fintype B] [Nonempty B]
theorem avg_base (T : Kept ι B K) (k : Key) (φ : (Fin K → B) → (ι → Option Key) → Tab (fun _ : Key => Fin K → B) → ℝ≥0∞) :
    avg (tab (Cell.law fun _ => unif (Fin K → B)) (.base k ()) T) (fun r => φ r.1 (named K r.2) (known K r.2)) =
      avg (tab (fun _ => unif (Fin K → B)) k (known K T)) fun r => φ r.1 (named K T) r.2 := by
  unfold tab
  rw [show known K T k = T (.base k ()) from rfl]
  cases T (.base k ()) with
  | none =>
    simp only [Option.elim_none, Tool.Hyb.avg_map]
    exact congrArg _ (funext fun w => congrArg₂ (φ w) (named_base K T k w) (known_put K T k w))
  | some w => simp only [Option.elim_some, avg_pure]
theorem early_eq (D : Caller (With B K fun _ : Indexed ι L => ℕ)) : (hashing K read).chance D =
    (early (fun (_ : ι) (_ : Unit) => True) fun _ => unif (Fin K → B)).chance ((toNames ι K read).run D) := by
  rw [hashing, early, Moment.chance_box, Moment.chance_box, box_val, box_val, val_names]
  refine congrArg ENNReal.toReal (Eq.symm (val_project
    (fun _ (t : (Unit × Kept ι B K) × Tab Nothing) => (named K t.1.2, known K t.1.2)) (fun y u t G => ?_) (fun b _ => indB b) _ _ _))
  obtain ⟨⟨u', T⟩, T₀⟩ := t
  rcases y with ⟨c, n, l, p⟩ | k
  · have plain (g : (y : _) → _ → PMF (Two (Hidden ι B K) Nothing y × (Unit × Kept ι B K) × Tab Nothing)) : val g
        (fun r t => G (r.1, named K t.1.2, known K t.1.2)) (.draw p fun j => .ret (j, u)) ((u', T), T₀) =
        avg ((lazyT (fun _ : Key => unif (Fin K → B)) ((·, named K T) <$> sample p) (known K T)).map
          fun r => (r.1.1, r.1.2, r.2)) G := by
      simp only [Tool.Hyb.val_draw, Tool.Hyb.val_ret, Tool.Hyb.avg_map, lazyT_map, sample, lazyT_draw, avg_bind', lazyT_ret, avg_pure]
    simp only [toNames, law]
    split_ifs with lt
    · cases read l p with
      | none => exact plain _
      | some r =>
        simp only [Option.elim_some, Tool.Hyb.val_ask, Tool.Hyb.val_ret, both, law, Tool.Hyb.avg_map, avg_ask, lazyT_ret, avg_pure, lazyT_bind, avg_bind',
          call, lazyT_pure]
        rw [tab, show T (.name c) = named K T c from rfl]
        cases e : named K T c with
        | none =>
          simp only [Option.elim_none, Tool.Hyb.avg_map, sample, lazyT_draw, avg_bind', lazyT_ret, avg_pure]
          refine congrArg _ (funext fun k => (avg_base K _ k fun w s T' => G (r (w ⟨n, lt⟩), s, T')).trans ?_)
          rw [known_name, named_put]
        | some k =>
          simp only [Option.elim_some, avg_pure, lazyT_pure]
          refine (avg_base K _ k fun w s T' => G (r (w ⟨n, lt⟩), s, T')).trans ?_
          rw [← e, update_eq_self]
    · exact plain _
  · simp only [toNames, law, Tool.Hyb.val_ask, Tool.Hyb.val_ret, both, Tool.Hyb.avg_map, lazyT_map, call, avg_ask, lazyT_ret, avg_pure]
    exact avg_base K T k fun w s T' => G (w, s, T')
def apart (f : ι → Fin K → B) : (y : Indexed ι L ⊕ Key) → Tab (fun _ : Key => Fin K → B) →
    PMF (With B K (fun _ : Indexed ι L => ℕ) y × Tab fun _ : Key => Fin K → B)
  | .inl y, T => (cell read f y).map (·, T)
  | .inr k, T => tab (fun _ => unif _) k T
theorem late_le [Fintype ι] (D : Caller (With B K fun _ : Indexed ι L => ℕ)) :
    ENNReal.ofReal ((late (fun (_ : ι) (_ : Unit) => True) fun _ => unif (Fin K → B)).chance ((toNames ι K read).run D)) ≤
      avg (unif (ι → Fin K → B)) fun f => val (apart K read f) (fun b _ => indB b) (D ()) fun _ => none := by
  rw [late, Moment.chance_box, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ← Moment.fill_all (V := Cell.Ans (N := Key) (H := ι) fun _ : Unit => Fin K → B) (e := fun c => .own c ())
      (fun a b e => by simpa using e) (fun _ => rfl) (fun _ => rfl)
      (fun f z => match z with | .own c _ => some (f c) | _ => none) (fun _ _ => rfl)
      (fun f z h => by rcases z with _ | ⟨c, x⟩ | _; exacts [rfl, (h c rfl).elim, rfl]), bind_true]
  refine avg_mono _ fun f => ?_
  rw [box_val, val_names]
  refine serve_le (fun _ (t : (List (ι × Key) × Kept ι B K) × Tab Nothing) T => t.1.1 = [] ∧ known K t.1.2 = T ∧
    ∀ c, t.1.2 (.own c ()) = some (f c)) (fun _ _ _ _ _ => le_rfl) ?_ _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩
  rintro y (u : Unit) ⟨⟨_, T⟩, T₀⟩ _ (F : _ × Unit → _) F' ⟨rfl, rfl, own⟩ le
  rcases y with ⟨c, n, l, p⟩ | k
  · have plain (g : (y : _) → _ → PMF (Two (Hidden ι B K) Nothing y × (List (ι × Key) × Kept ι B K) × Tab Nothing)) : val g F
        (.draw p fun j => .ret (j, u)) (([], T), T₀) ≤ avg (p.map (·, known K T)) F' := by
      simp only [Tool.Hyb.val_draw, Tool.Hyb.val_ret, Tool.Hyb.avg_map]
      exact avg_mono _ fun j => le _ _ _ _ ⟨rfl, rfl, own⟩
    simp only [toNames, apart, cell]
    split_ifs with lt
    · cases read l p with
      | none => exact plain _
      | some r =>
        simp only [Option.elim_some, Tool.Hyb.val_ask, Tool.Hyb.val_ret, both, law, Tool.Hyb.avg_map, lazyT_ask_some _ (own c), lazyT_ret, avg_pure]
        exact le _ _ _ _ ⟨rfl, rfl, own⟩
    · exact plain _
  · simp only [toNames, apart, law, Tool.Hyb.val_ask, Tool.Hyb.val_ret, both, Tool.Hyb.avg_map, List.find?_nil, avg_ask, lazyT_ret, avg_pure]
    unfold tab
    rw [show known K T k = T (.base k ()) from rfl]
    cases T (.base k ()) with
    | none =>
      simp only [Option.elim_none, Tool.Hyb.avg_map]
      exact avg_mono _ fun w => le _ _ _ _ ⟨rfl, known_put .., fun c => (update_of_ne (by simp) ..).trans (own c)⟩
    | some w => simp only [Option.elim_some, avg_pure]; exact le _ _ _ _ ⟨rfl, rfl, own⟩
end MoulinUnaided.Whole.Draws.Hash
