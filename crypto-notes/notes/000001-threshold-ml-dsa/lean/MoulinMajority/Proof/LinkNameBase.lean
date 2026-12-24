import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVal
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Name
open Classical Function Shared.Games Common Shared.Gauss
open scoped ENNReal
variable {I Q α β γ δ σ τ Z Z' : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
variable (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))

def Extra (F : β × Tab V → ℝ≥0∞) : Prop :=
  (∀ y, F y ≤ 1) ∧ ∀ (γ : Type) (q : Prog Z V γ) b T, avg (lazyT ν q T) (fun u => F (b, u.2)) = F (b, T)
def rest (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (p : Prog Q R α) (s : σ) (T : Tab V) : ℝ≥0∞ :=
  lazy ν (p.serve h s >>= fun r => pure (l r.1 r.2)) T true
variable {ν ν'}
theorem rest_extra (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (k : β → Prog Q R α) :
    Extra ν fun y : (β × σ) × Tab V => rest ν h l (k y.1.1) y.1.2 y.2 :=
  ⟨fun _ => PMF.coe_le_one _ _, fun _ q b T => (bind_true _ _).symm.trans (congrArg (fun p : PMF Bool => p true) (extraT (ν := ν) q ((k b.1).serve h b.2 >>= fun r => pure (l r.1 r.2)) T))⟩
theorem rest_ask (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (x : Q) (k : R x → Prog Q R α) (s T) :
    rest ν h l (.ask x k) s T = avg (lazyT ν (h x s) T) fun y => rest ν h l (k y.1.1) y.1.2 y.2 :=
  (congrArg (fun t => lazy ν t T true) (Law.bind_assoc (h x s) _ _)).trans
    ((congrArg (· true) (lazy_bind (h x s) _ T)).trans (bind_true _ _))
theorem rest_draw (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (q : PMF β) (k : β → Prog Q R α) (s T) :
    rest ν h l (.draw q k) s T = avg q fun b => rest ν h l (k b) s T := bind_true _ _
theorem rest_ret (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (a : α) (s T) :
    rest ν h l (.ret a) s T = indB (l a s) := by
  show (PMF.pure (l a s)) true = _
  cases l a s <;> simp [indB]
theorem rest_sure (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Bool) (P : σ → Prop) (b : Bool)
    (keep : ∀ x s, P s → Leaves (fun r => P r.2) (h x s)) (last : ∀ a s, P s → l a s = b) (p : Prog Q R α) :
    ∀ s T, P s → rest ν h l p s T = indB b := by
  induction p with
  | ret a => intro s T u; rw [rest_ret, last a s u]
  | draw q k ih => intro s T u; rw [rest_draw]; simp only [ih _ s T u, avg_const]
  | ask x k ih =>
    intro s T u; rw [rest_ask, ← avg_const (lazyT ν (h x s) T) (indB b)]
    have e (r) (m : r ∈ (lazyT ν (h x s) T).support) := ih r.1.1 r.1.2 r.2 (leaves_of_path (keep x s u) r m)
    exact le_antisymm (avg_le_avg fun r m => (e r m).le) (avg_le_avg fun r m => (e r m).ge)
theorem on_le_extra {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Bool}
    {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Bool}
    (Rel : σ → Tab V → τ → Tab V' → Prop) (Lost : σ → Prop) (Won : τ → Prop)
    (lost : ∀ x s, Lost s → Leaves (fun r => Lost r.2) (h x s)) (lost' : ∀ a s, Lost s → l a s = false)
    (won : ∀ x t, Won t → Leaves (fun r => Won r.2) (h' x t)) (won' : ∀ a t, Won t → l' a t = true)
    (first : ∀ F F' : (I × _) × _ → ℝ≥0∞, (∀ i s T t T', Rel s T t T' → F ((i, s), T) ≤ F' ((i, t), T')) →
      avg (lazyT ν f fun _ => none) F ≤ avg (lazyT ν' f' fun _ => none) F')
    (step : ∀ x s T t T' F F', Rel s T t T' → Extra ν F → Extra ν' F' →
      (∀ r r' s T t T', r = r' ∧ Rel s T t T' ∨ Lost s ∨ Won t → F ((r, s), T) ≤ F' ((r', t), T')) →
      avg (lazyT ν (h x s) T) F ≤ avg (lazyT ν' (h' x t) T') F')
    (last : ∀ a s T t T', Rel s T t T' → l a s → l' a t) (A : I → Prog Q R α) :
    (Game.on ν f h fun a s => pure (l a s)).chance A ≤ (Game.on ν' f' h' fun a t => pure (l' a t)).chance A := by
  have main (p : Prog Q R α) : ∀ s T t T', Rel s T t T' → rest ν h l p s T ≤ rest ν' h' l' p t T' := by
    induction p with
    | ret a =>
      intro s T t T' u; rw [rest_ret, rest_ret]; have := last a s T t T' u
      revert this; cases l a s <;> cases l' a t <;> simp [indB]
    | draw q k ih => intro s T t T' u; rw [rest_draw, rest_draw]; exact avg_le_avg fun b _ => ih b s T t T' u
    | ask x k ih =>
      intro s T t T' u; rw [rest_ask, rest_ask]
      refine step x s T t T' _ _ u (rest_extra h l k) (rest_extra h' l' k) fun r r' s T t T' c => ?_
      rcases c with ⟨rfl, c⟩ | c | c
      · exact ih r s T t T' c
      · exact (rest_sure h l Lost false lost lost' _ s T c).trans_le zero_le
      · exact (PMF.coe_le_one _ _).trans_eq (rest_sure h' l' Won true won won' _ t T' c).symm
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [play, play, lazy_bind, lazy_bind, bind_true, bind_true]
  exact first (fun y => rest ν h l (A y.1.1) y.1.2 y.2) (fun y => rest ν' h' l' (A y.1.1) y.1.2 y.2) fun i s T t T' u => main _ s T t T' u

variable (ν ν') in
def Couples (Φ : Tab V → Tab V' → Prop) (Ψ : β → Tab V → γ → Tab V' → Prop) (p : Prog Z V β) (p' : Prog Z' V' γ) : Prop :=
  ∀ T T' F F', Φ T T' → (∀ b T b' T', Ψ b T b' T' → F (b, T) ≤ F' (b', T')) → avg (lazyT ν p T) F ≤ avg (lazyT ν' p' T') F'
variable {Φ : Tab V → Tab V' → Prop}
variable (ν ν') in
abbrev Twins (Φ : Tab V → Tab V' → Prop) (p : Prog Z V β) (p' : Prog Z' V' β) : Prop :=
  Couples ν ν' Φ (fun b T b' T' => b = b' ∧ Φ T T') p p'
theorem avg_lazy_bind (p : Prog Z V β) (f : β → Prog Z V γ) (T) (F : γ × Tab V → ℝ≥0∞) :
    avg (lazyT ν (p >>= f) T) F = avg (lazyT ν p T) fun y => avg (lazyT ν (f y.1) y.2) F := by rw [lazyT_bind]; exact avg_bind ..
theorem avg_lazy_map (p : Prog Z V β) (f : β → γ) (T) (F : γ × Tab V → ℝ≥0∞) :
    avg (lazyT ν (f <$> p) T) F = avg (lazyT ν p T) fun y => F (f y.1, y.2) := by rw [lazyT_map, avg_map]; rfl
theorem avg_lazy_pure (b : β) (T) (F : β × Tab V → ℝ≥0∞) : avg (lazyT ν (pure b) T) F = F (b, T) := avg_pure ..
theorem avg_lazy_draw (q : PMF δ) (k : δ → Prog Z V β) (T) (F : β × Tab V → ℝ≥0∞) :
    avg (lazyT ν (.draw q k) T) F = avg q fun d => avg (lazyT ν (k d) T) F := avg_bind ..
def put (T : Tab V) (z : Z) (v : V z) : Tab V := update T z (some v)
theorem put_self (T : Tab V) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne (T : Tab V) {z z' : Z} (v : V z) (h : z' ≠ z) : put T z v z' = T z' := update_of_ne h ..
theorem put_ext {T : Tab V} {z : Z} (h : T z = none) (v : V z) : Common.Ext T (put T z v) := ext_update h v
theorem avg_lazy_none {z : Z} (k : V z → Prog Z V β) {T : Tab V} (e : T z = none) (F : β × Tab V → ℝ≥0∞) :
    avg (lazyT ν (.ask z k) T) F = avg (ν z) fun v => avg (lazyT ν (k v) (put T z v)) F := by
  rw [lazyT_ask_none k e]; exact avg_bind ..
theorem Twins.pure (b : β) : Twins ν ν' Φ (Pure.pure b) (Pure.pure b) := fun T T' F F' u w => by
  rw [avg_lazy_pure, avg_lazy_pure]; exact w _ _ _ _ ⟨rfl, u⟩
theorem Twins.bind {Ψ : γ → Tab V → δ → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' β} {f : β → Prog Z V γ} {f' : β → Prog Z' V' δ}
    (a : Twins ν ν' Φ p p') (b : ∀ x, Couples ν ν' Φ Ψ (f x) (f' x)) : Couples ν ν' Φ Ψ (p >>= f) (p' >>= f') := fun T T' F F' u w => by
  rw [avg_lazy_bind, avg_lazy_bind]
  exact a T T' _ _ u fun x T x' T' ⟨e, u⟩ => e ▸ b x T T' F F' u w
theorem Twins.maps {Ψ : γ → Tab V → δ → Tab V' → Prop} {p : Prog Z V β} {p' : Prog Z' V' β} (a : Twins ν ν' Φ p p') {f : β → γ} {f' : β → δ}
    (b : ∀ x T T', Φ T T' → Ψ (f x) T (f' x) T') : Couples ν ν' Φ Ψ (f <$> p) (f' <$> p') := fun T T' F F' u w => by
  rw [avg_lazy_map, avg_lazy_map]
  exact a T T' _ _ u fun x T x' T' ⟨e, u⟩ => e ▸ w _ _ _ _ (b x T T' u)
theorem Twins.map {p : Prog Z V β} {p' : Prog Z' V' β} (a : Twins ν ν' Φ p p') (f : β → γ) : Twins ν ν' Φ (f <$> p) (f <$> p') :=
  a.maps fun _ _ _ u => ⟨rfl, u⟩
theorem Twins.sample (q : PMF β) : Twins ν ν' Φ (Common.sample q) (Common.sample q) := fun T T' F F' u w => by
  unfold Common.sample; rw [avg_lazy_draw, avg_lazy_draw]
  exact avg_le_avg fun b _ => Twins.pure b T T' F F' u w
theorem Twins.each {n : ℕ} {f : Fin n → Prog Z V β} {f' : Fin n → Prog Z' V' β} (a : ∀ i, Twins ν ν' Φ (f i) (f' i)) :
    Twins ν ν' Φ (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact Twins.pure _
  | succ n ih => exact (a 0).bind fun _ => (ih fun i => a i.succ).bind fun _ => Twins.pure _
theorem Twins.read {z : Z} {z' : Z'} (m : V z → β) (m' : V' z' → β) (c : V z → V' z') (law : (ν z).map c = ν' z') (same : ∀ v, m' (c v) = m v)
    (tab : ∀ T T', Φ T T' → T' z' = (T z).map c) (keep : ∀ T T' v, Φ T T' → T z = none → Φ (put T z v) (put T' z' (c v))) :
    Twins ν ν' Φ (.ask z fun v => .ret (m v)) (.ask z' fun v => .ret (m' v)) := fun T T' F F' u w => by
  have e := tab T T' u
  cases hz : T z with
  | some v => rw [hz] at e; rw [lazyT_ask_some _ hz, lazyT_ask_some _ e, lazyT_ret, lazyT_ret, avg_pure, avg_pure]; exact w _ _ _ _ ⟨(same v).symm, u⟩
  | none =>
    rw [hz] at e; rw [avg_lazy_none _ hz, avg_lazy_none _ e, ← law, avg_map]
    refine avg_le_avg fun v _ => ?_
    simp only [comp, lazyT_ret, avg_pure]; exact w _ _ _ _ ⟨(same v).symm, keep T T' v u hz⟩

variable (ν) in
def Known (p : Prog Z V β) (b : β) (T : Tab V) : Prop := ∀ T', Common.Ext T T' → lazyT ν p T' = .pure (b, T')
theorem Known.mono {p : Prog Z V β} {b T T'} (u : Known ν p b T) (e : Common.Ext T T') : Known ν p b T' := fun _ e' => u _ (e.trans e')
theorem Known.pure (b : β) (T : Tab V) : Known ν (Pure.pure b) b T := fun _ _ => rfl
theorem Known.bind {p : Prog Z V β} {f : β → Prog Z V γ} {b c T} (u : Known ν p b T) (w : Known ν (f b) c T) : Known ν (p >>= f) c T :=
  fun T' e => by rw [lazyT_bind, u T' e, PMF.pure_bind]; exact w T' e
theorem Known.map {p : Prog Z V β} {b T} (u : Known ν p b T) (f : β → γ) : Known ν (f <$> p) (f b) T := u.bind (Known.pure _ _)
theorem Known.ask {z : Z} {v : V z} {T : Tab V} (e : T z = some v) (m : V z → β) : Known ν (.ask z fun v => .ret (m v)) (m v) T :=
  fun _ x => lazyT_ask_some _ (x z v e)
theorem Twins.known {p : Prog Z V β} {p' : Prog Z' V' β} (a : Twins ν ν' Φ p p') (n : NoDraw p') :
    Couples ν ν' Φ (fun b T b' T' => b = b' ∧ Φ T T' ∧ Known ν' p' b' T') p p' := fun T T' F F' u w => by
  refine (a T T' F (fun y => if Known ν' p' y.1 y.2 then F' y else ⊤) u fun b T b' T' c => ?_).trans (avg_le_avg fun y m => ?_)
  · split_ifs with kn
    exacts [w _ _ _ _ ⟨c.1, c.2, kn⟩, le_top]
  · exact (if_pos fun _ e => again n m e).le
theorem Twins.keep {p : Prog Z V β} {p' : Prog Z' V' β} (a : Twins ν ν' Φ p p') (K : Tab V' → Prop) (mono : ∀ T T', K T → Common.Ext T T' → K T') :
    Twins ν ν' (fun T T' => Φ T T' ∧ K T') p p' := fun T T' F F' u w => by
  refine (a T T' F (fun y => if K y.2 then F' y else ⊤) u.1 fun b T b' T' c => ?_).trans (avg_le_avg fun y m => ?_)
  · split_ifs with kn
    exacts [w _ _ _ _ ⟨c.1, c.2, kn⟩, le_top]
  · exact (if_pos (mono _ _ u.2 (grows _ _ y m))).le
theorem Twins.two {p₁ p₂ : Prog Z V β} {q₁ q₂ : Prog Z' V' β} (a : Twins ν ν' Φ p₁ q₁) (b : Twins ν ν' Φ p₂ q₂) (n₁ : NoDraw q₁)
    (n₂ : NoDraw q₂) (f : β → β → γ) : Couples ν ν' Φ (fun c T (_ : β) T' => ∃ u v, c = f u v ∧ Φ T T' ∧ Known ν' q₁ u T' ∧ Known ν' q₂ v T')
      (p₁ >>= fun u => f u <$> p₂) (q₁ >>= fun _ => q₂) := fun T T' F F' u w => by
  rw [avg_lazy_bind, avg_lazy_bind]
  refine a.known n₁ T T' _ _ u fun x T x' T' ⟨e, u, kn⟩ => ?_
  rw [avg_lazy_map]
  exact (b.keep (Known ν' q₁ x') fun _ _ => Known.mono).known n₂ T T' _ _ ⟨u, kn⟩ fun y T y' T' ⟨e', ⟨u, kn⟩, kn'⟩ =>
    w _ _ _ _ ⟨x, y, rfl, u, e ▸ kn, e' ▸ kn'⟩
theorem touch {Ψ : β → Tab V → γ → Tab V' → Prop} {p : Prog Z V β} {q : Prog Z' V' γ} (c : Couples ν ν' Φ Ψ p q) {T T'} (u : Φ T T')
    {F : β × Tab V → ℝ≥0∞} {F' : δ × Tab V' → ℝ≥0∞} (x : Extra ν' F') (r : δ) (w : ∀ b T c T', Ψ b T c T' → F (b, T) ≤ F' (r, T')) :
    avg (lazyT ν p T) F ≤ avg (lazyT ν' (pure r) T') F' := by
  rw [avg_lazy_pure, ← x.2 _ q r T']; exact c T T' F (fun y => F' (r, y.2)) u w
theorem Couples.known_right {Ψ : γ → Tab V → δ → Tab V' → Prop} {p : Prog Z V γ} {p' : Prog Z' V' β} {f : β → Prog Z' V' δ} (b : β)
    (a : ∀ T T', Φ T T' → Known ν' p' b T') (c : Couples ν ν' Φ Ψ p (f b)) : Couples ν ν' Φ Ψ p (p' >>= f) := fun T T' F F' u w => by
  rw [lazyT_bind (p := p'), a T T' u T' (Ext.refl T'), PMF.pure_bind]; exact c T T' F F' u w
end MoulinMajority.Linking.Name
