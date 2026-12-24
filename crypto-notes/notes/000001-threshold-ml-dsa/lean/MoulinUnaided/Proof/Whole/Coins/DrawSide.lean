import Common.Hops.Proof.On
import MoulinUnaided.Proof.Whole.Coins.DrawBox
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws.Hash
open Classical Function Common Shared.Gauss
open scoped ENNReal
open Shared.Gauss.Tool.Hyb (both tab nil avg_map avg_mono val_ret val_draw val_ask val_bind val_bind' val_map val_aside)
variable {ι L B I Q Q' Q'' Z Z₀ α β σ σ' τ τ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type}

theorem serve_le_serve {g : (y : Q') → τ → PMF (R' y × τ)} {g' : (y : Q'') → τ' → PMF (R'' y × τ')}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q'' R'' (R x × σ')} (Rel : σ → τ → σ' → τ' → Prop)
    (step : ∀ x s t s' t' F F', Rel s t s' t' → (∀ r s t s' t', Rel s t s' t' → F (r, s) t ≤ F' (r, s') t') →
      val g F (h x s) t ≤ val g' F' (h' x s') t') {F : α × σ → τ → ℝ≥0∞} {F' : α × σ' → τ' → ℝ≥0∞}
    (last : ∀ a s t s' t', Rel s t s' t' → F (a, s) t ≤ F' (a, s') t') (p : Prog Q R α) :
    ∀ s t s' t', Rel s t s' t' → val g F (p.serve h s) t ≤ val g' F' (p.serve h' s') t' := by
  induction p with
  | ret a => intro s t s' t' e; simpa [Prog.serve] using last a s t s' t' e
  | draw q k ih => intro s t s' t' e; simp only [Prog.serve, Tool.Hyb.val_draw]; exact avg_mono _ fun b => ih b s t s' t' e
  | ask x k ih =>
    intro s t s' t' e
    simp only [Prog.serve, val_bind']
    exact step x s t s' t' _ _ e fun r => ih r
theorem tab_none {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {φ : V z × Tab V → ℝ≥0∞} (h : T z = none) :
    avg (tab ν z T) φ = avg (ν z) fun v => φ (v, update T z (some v)) := by simp [tab, h, Tool.Hyb.avg_map]
theorem tab_some {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {φ : V z × Tab V → ℝ≥0∞} {v : V z} (h : T z = some v) :
    avg (tab ν z T) φ = φ (v, T) := by simp [tab, h, avg_pure]
theorem marks_right {p : Prog (Empty ⊕ Z) (Two Nothing V) β} {p' : Keyed ι L V β} (h : Marks p p') :
    Marks (V := Two V₀ V) (right p) (right p') := by
  induction h with
  | ret b => exact .ret b
  | ask z _ ih => exact .ask (Sum.inr z) ih
  | fresh p _ ih => exact .fresh p ih
  | keyed p c l _ ih => exact .keyed p c l ih
  | cut p q f _ ih => exact .cut p q f ih

variable (K : ℕ) [Fintype B] [Nonempty B] {Γ : Game I R α} (m : Marking ι L Γ)
variable (B) in
def wide : Marking ι L ((apartG I α B R K).comp Γ) where
  first := right m.first >>= fun y => .ret (y.1, (), y.2)
  host
    | .inl x, s => (right (m.host x s.2) >>= fun r => .ret ((r.1, s.1), r.2)) >>= fun r => .ret (r.1.1, r.1.2, r.2)
    | .inr k, s => .ask (.inr (.inl k)) fun w => .ret (w, s)
  last a s := right (m.last a s.2)
  marks := ⟨(marks_right m.marks.1).bind fun _ => .ret _, fun
    | .inl x, s => ((marks_right (m.marks.2.1 x s.2)).bind fun _ => .ret _).bind fun _ => .ret _
    | .inr k, _ => .ask (Sum.inl k) fun _ => .ret _, fun a s => marks_right (m.marks.2.2 a s.2)⟩
omit [Fintype B] [Nonempty B] in
variable (B) in
def up (p : Prog (Indexed ι L ⊕ Z) (Two (fun _ => ℕ) V) β) : Prog ((Indexed ι L ⊕ Key) ⊕ Z) (Two (With B K fun _ => ℕ) V) β :=
  p.via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr z => .ask (.inr z) .ret
omit [Fintype B] [Nonempty B] in
theorem beside_eq : (∀ i, (m.beside B K).first i = up B K (m.solver.first i)) ∧
    (∀ x s, (m.beside B K).host (.inl x) s = up B K (m.solver.host x s)) ∧
    ∀ a s, (m.beside B K).last a s = up B K (m.solver.last a s) := by
  refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    exact congrArg (Prog.via · _) (funext fun | .inl _ => rfl | .inr _ => rfl)
def Holds (t : Tab (fun _ : Key => Fin K → B) × Tab (Two V Nothing)) (S : Tab (Two (fun _ : Key => Fin K → B) V)) : Prop :=
  (∀ k, S (.inl k) = t.1 k) ∧ ∀ z, S (.inr z) = t.2 (.inl z)
abbrev put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z y : Z} (v : V z) (h : y ≠ z) : put T z v y = T y := update_of_ne h ..
omit [Fintype B] [Nonempty B] in
theorem Holds.game {t} {S : Tab (Two (fun _ : Key => Fin K → B) V)} (e : Holds K t S) (z : Z) (v : V z) :
    Holds K (t.1, put t.2 (.inl z) v) (put S (.inr z) v) := by
  refine ⟨fun k => (put_ne S (z := .inr z) v (by simp)).trans (e.1 k), fun z' => ?_⟩
  by_cases c : z' = z
  · subst c; exact (put_self S (.inr z') v).trans (put_self t.2 (.inl z') v).symm
  · exact (put_ne S (z := .inr z) v (by simpa using c)).trans ((e.2 z').trans (put_ne t.2 (z := .inl z) v (by simpa using c)).symm)
omit [Fintype B] [Nonempty B] in
theorem Holds.key {t} {S : Tab (Two (fun _ : Key => Fin K → B) V)} (e : Holds K t S) (k : Key) (w : Fin K → B) :
    Holds K (put t.1 k w, t.2) (put S (.inl k) w) := by
  refine ⟨fun k' => ?_, fun z => (put_ne S (z := .inl k) w (by simp)).trans (e.2 z)⟩
  by_cases c : k' = k
  · subst c; exact (put_self S (.inl k') w).trans (put_self t.1 k' w).symm
  · exact (put_ne S (z := .inl k) w (by simpa using c)).trans ((e.1 k').trans (put_ne t.1 w c).symm)
variable (read : L → PMF ℕ → Option (B → ℕ)) (f : ι → Fin K → B)
theorem up_le (ν : (z : Z) → PMF (V z)) (ν' : (e : Empty) → PMF (Nothing e)) (p : Keyed ι L V β)
    {F : β × (ι → ℕ) → _ → ℝ≥0∞} {F' : β → (ι → ℕ) × _ → ℝ≥0∞} (le : ∀ b n t S, Holds K t S → F (b, n) t ≤ F' b (n, S)) : ∀ n t S, Holds K t S →
    val (both (apart K read f) (laws ν ν')) F (up B K (p.serve ((number ι L).inner V) n)) t ≤
      val (both (counted read f) (laws (fun _ => unif _) ν)) F' (right p) (n, S) := by
  induction p with
  | ret b => intro n t S e; exact (Tool.Hyb.val_ret ..).trans_le ((le b n t S e).trans_eq (Tool.Hyb.val_ret ..).symm)
  | draw q k ih =>
    intro n t S e
    exact (Tool.Hyb.val_draw ..).trans_le ((avg_mono _ fun b => ih b n t S e).trans_eq (Tool.Hyb.val_draw ..).symm)
  | ask y k ih =>
    intro n t S e
    rcases y with y | z
    · refine (Tool.Hyb.val_ask ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ask ..).symm)
      simp only [both, apart, counted, Tool.Hyb.avg_map]
      exact avg_mono _ fun j => ih j _ t S e
    · refine (Tool.Hyb.val_ask ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ask ..).symm)
      refine (Tool.Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.avg_map ..).symm)
      cases h : t.2 (.inl z) with
      | none =>
        refine (tab_none h).trans_le (le_of_le_of_eq ?_ (tab_none ((e.2 z).trans h)).symm)
        exact avg_mono _ fun v => ih v n _ _ (e.game K z v)
      | some v =>
        refine (tab_some h).trans_le (le_of_le_of_eq ?_ (tab_some ((e.2 z).trans h)).symm)
        exact ih v n t S e
theorem beside_le (A : I → Prog _ (With B K R) α) :
    val (apart K read f) (fun b _ => indB b) ((m.beside B K).run A ()) (fun _ => none) ≤
      val (both (counted read f) ((apartG I α B R K).comp Γ).ν) (fun b _ => indB b) ((wide B K m).first >>= fun y =>
        (A y.1).serve (wide B K m).host y.2 >>= fun r => (wide B K m).last r.1 r.2) (0, fun _ => none) := by
  have mapped {β γ : Type} (φ : β × (ι → ℕ) → γ) (p : Keyed ι L Γ.V β) (F : γ → _ × Tab (Two Γ.V Nothing) → ℝ≥0∞)
      (F' : β → (ι → ℕ) × Tab (Two _ Γ.V) → ℝ≥0∞)
      (le : ∀ b n t S, Holds K t S → F (φ (b, n)) t ≤ F' b (n, S)) n t S (e : Holds K t S) :
      val (both (apart K read f) m.solver.ν) F (up B K (φ <$> p.serve ((number ι L).inner Γ.V) n)) t ≤
        val (both (counted read f) ((apartG I α B R K).comp Γ).ν) F' (right p) (n, S) :=
    ((congrArg (val _ _ · _) (Hop.via_map ..)).trans (val_map ..)).trans_le (up_le K read f Γ.ν _ p (F := fun r => F (φ r)) le n t S e)
  refine (val_aside ..).trans_le ((val_bind ..).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans (val_bind ..)).symm))
  refine (congrArg (val _ _ · _) ((beside_eq K m).1 ())).trans_le ?_
  refine mapped (fun r => (r.1.1, r.1.2, r.2)) m.first _ _ (fun y n t S e => ?_) 0 (fun _ => none, fun _ => none) (fun _ => none) ⟨fun _ => rfl, fun _ => rfl⟩
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ret ..).symm)
  refine le_of_le_of_eq ?_ (val_bind ..).symm
  refine serve_le_serve (fun (s : Γ.σ × (ι → ℕ)) t (s' : Unit × Γ.σ) (u : (ι → ℕ) × _) => s.1 = s'.2 ∧ s.2 = u.1 ∧ Holds K t u.2)
    ?_ ?_ _ _ _ _ _ ⟨rfl, rfl, e⟩
  · rintro (x | k) ⟨s, n⟩ t ⟨u, _⟩ ⟨_, S⟩ F F' ⟨rfl, rfl, e⟩ le
    · refine (congrArg (val _ _ · _) ((beside_eq K m).2.1 x _)).trans_le
        (le_of_le_of_eq ?_ ((val_bind ..).trans (val_bind ..)).symm)
      refine mapped (fun r => (r.1.1, r.1.2, r.2)) (m.host x s) _ _ (fun r n t S e => ?_) _ _ _ e
      refine le_of_le_of_eq ?_ (Tool.Hyb.val_ret ..).symm
      refine le_of_le_of_eq ?_ (Tool.Hyb.val_ret ..).symm
      exact le r.1 (r.2, n) t (u, r.2) (n, S) ⟨rfl, rfl, e⟩
    · refine (Tool.Hyb.val_ask ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ask ..).symm)
      refine (Tool.Hyb.avg_map ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.avg_map ..).symm)
      cases h : t.1 k with
      | none =>
        refine (tab_none h).trans_le (le_of_le_of_eq ?_ (tab_none ((e.1 k).trans h)).symm)
        refine avg_mono _ fun w => (Tool.Hyb.val_ret ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ret ..).symm)
        exact le w (s, n) (put t.1 k w, t.2) (u, s) (n, put S (.inl k) w) ⟨rfl, rfl, e.key K k w⟩
      | some w =>
        refine (tab_some h).trans_le (le_of_le_of_eq ?_ (tab_some ((e.1 k).trans h)).symm)
        refine (Tool.Hyb.val_ret ..).trans_le (le_of_le_of_eq ?_ (Tool.Hyb.val_ret ..).symm)
        exact le w (s, n) t (u, s) (n, S) ⟨rfl, rfl, e⟩
  · rintro a ⟨s, n⟩ t ⟨u, _⟩ ⟨_, S⟩ ⟨rfl, rfl, e⟩
    refine (congrArg (val _ _ · _) ((beside_eq K m).2.2 a _)).trans_le ?_
    exact mapped Prod.fst (m.last a s) _ _ (fun _ _ _ _ _ => le_rfl) _ _ _ e
theorem late_apart [Fintype ι] {δ : ℝ} (hδ : 0 ≤ δ) (hr : Reads read δ) (A : I → Prog _ (With B K R) α) :
    (Keyed.late (fun (_ : ι) (_ : Unit) => True) fun _ => unif (Fin K → B)).chance ((toNames ι K read).run ((m.beside B K).run A)) ≤
      Γ.chance ((apartG I α B R K).run A) + Fintype.card ι * K * δ := by
  have marks := (wide B K m).marks.1.bind fun y => (Marks.serve (wide B K m).marks.2.1 (A y.1) y.2).bind
    fun r => (wide B K m).marks.2.2 r.1 r.2
  have bound := (late_le K read _).trans ((avg_mono _ fun f => beside_le K m read f A).trans
    (read_le hr marks _ Tool.Hyb.ind_le 0 id (fun _ _ _ _ => rfl) _))
  have right : ENNReal.ofReal (Γ.chance ((apartG I α B R K).run A)) = val (both nil ((apartG I α B R K).comp Γ).ν)
      (fun b _ => indB b) (((apartG I α B R K).comp Γ).first () >>= fun y => (A y.1).serve ((apartG I α B R K).comp Γ).host y.2 >>=
        fun r => ((apartG I α B R K).comp Γ).last r.1 r.2) ((), fun _ => none) := by
    rw [← chance_comp, Game.chance, Tool.Hyb.odds_val, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
      (Tool.Hyb.val_le_one _ _ (fun _ _ => Tool.Hyb.ind_le _) _ _))]
    exact val_aside ..
  have price : unread K δ (0 : ι → ℕ) = .ofReal (Fintype.card ι * K * δ) := by
    simp [unread, ENNReal.ofReal_mul, mul_assoc]
  rw [← right, price, ← ENNReal.ofReal_add (chance_nonneg ..) (by positivity)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg ..) (by positivity))).1 bound
end MoulinUnaided.Whole.Draws.Hash
