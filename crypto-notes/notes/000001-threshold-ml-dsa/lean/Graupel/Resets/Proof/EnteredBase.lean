import Graupel.Adaptive.Whole.Proof.HopTools
/-! # A layer at fixed tables over a box whose state follows the calls -/
noncomputable section
namespace Graupel.Resets
open Classical Function Common Common.Hop Graupel.Proof Graupel.Falls
open scoped ENNReal
variable {I Q Q' Z τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (next : Q → τ → τ) (g : (z : Z) → V z)

/-- On each path the result and the state meet P. Private calls are answered by g, and each other call gets any reply and
moves the state by next. -/
def Traces : Prog (Q ⊕ Z) (Two R V) α → τ → (α → τ → Prop) → Prop
  | .ret a, t, P => P a t
  | .draw d f, t, P => ∀ b ∈ d.support, Traces (f b) t P
  | .ask (.inl x) f, t, P => ∀ r, Traces (f r) (next x t) P
  | .ask (.inr z) f, t, P => Traces (f (g z)) t P
variable {next g} {p : Prog (Q ⊕ Z) (Two R V) α} {t : τ} {P P' : α → τ → Prop}
namespace Traces
theorem bind {f : α → Prog (Q ⊕ Z) (Two R V) β} {P' : β → τ → Prop} (h : Traces next g p t P)
    (k : ∀ a t, P a t → Traces next g (f a) t P') : Traces next g (p >>= f) t P' := by
  induction p generalizing t with
  | ret a => exact k a t h
  | draw d c ih => exact fun b hb => ih b (h b hb)
  | ask y c ih => rcases y with x | z; exacts [fun r => ih r (h r), ih _ h]
theorem map {f : α → β} {P' : β → τ → Prop} (h : Traces next g p t P) (k : ∀ a t, P a t → P' (f a) t) : Traces next g (f <$> p) t P' :=
  h.bind (f := fun a => pure (f a)) k
theorem mono (h : Traces next g p t P) (k : ∀ a t, P a t → P' a t) : Traces next g p t P' := by
  simpa only [id_map] using h.map (f := id) k
theorem leaves {L : α → Prop} (h : Traces next g p t P) (l : Leaves L p) : Traces next g p t fun a t => L a ∧ P a t := by
  induction p generalizing t with
  | ret a => exact ⟨l, h⟩
  | draw d c ih => exact fun b hb => ih b (h b hb) (l b)
  | ask y c ih => rcases y with x | z; exacts [fun r => ih r (h r) (l r), ih _ h (l _)]
/-- Programs that give known values and keep the state. -/
theorem each {n : ℕ} {f : Fin n → Prog (Q ⊕ Z) (Two R V) α} {v : Fin n → α} (h : ∀ i, Traces next g (f i) t fun a t' => a = v i ∧ t' = t) :
    Traces next g (each n f) t fun a t' => a = v ∧ t' = t := by
  induction n with
  | zero => exact ⟨funext fun i => i.elim0, rfl⟩
  | succ n ih =>
    refine (h 0).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine (ih fun i => h i.succ).bind ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨Fin.cons_self_tail v, rfl⟩
theorem mem {H : (x : Q) → τ → PMF (R x × τ)} (hH : ∀ x t, ∀ r ∈ (H x t).support, r.2 = next x t) (h : Traces next g p t P) :
    ∀ r ∈ (lawWith (Up.beside g H) p t).support, P r.1 r.2 := by
  induction p generalizing t with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact h
  | draw d c ih => intro r m; obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b (h b u) r m
  | ask y c ih =>
    intro r m; obtain ⟨b, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rcases y with x | z
    · exact ih b.1 (hH x t b u ▸ h b.1) r m
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ih _ h r m
variable (R next g) in
/-- The same as a judgement, which reads the first program alone. -/
def judge : Judge (Two R V) (Two R V) where
  W := τ
  J t p _ post := Traces next g p t fun a t => ∃ b, post a b t
  ret h := ⟨_, h⟩
  bind h k := h.bind fun a t ⟨b, u⟩ => k a b t u
  draw _ _ _ _ k := k

/-- If the steps of a layer keep an invariant under which the box ends in ok', then ok' costs nothing. -/
theorem under_le (L : Layer I R' α Unit R Bool) (g : (z : L.Z) → L.V z) {H : (x : Q) → τ → PMF (R x × τ)}
    (hH : ∀ x t, ∀ r ∈ (H x t).support, r.2 = next x t) (t₀ : τ) (ok ok' : τ → Prop) (Inv : L.σ → τ → Prop)
    (first : Traces next g (L.first ()) t₀ fun y => Inv y.2) (host : ∀ x s t, Inv s t → Traces next g (L.host x s) t fun r => Inv r.2)
    (last : ∀ a s t, Inv s t → Traces next g (L.last a s) t fun _ => ok') (B) :
    (Up.Fix.under ⟨τ, .pure ((), t₀), H, fun b t => indB (b && decide (ok t))⟩ L g).worth B ≤
      (Up.Fix.under ⟨τ, .pure ((), t₀), H, fun b t => indB (b && decide (ok' t))⟩ L g).worth B := by
  refine (Up.first_under ..).trans_le (le_of_le_of_eq ?_ (Up.first_under ..).symm)
  rw [avg_pure, avg_pure]
  refine avg_le_avg fun y m => val_le_rel (fun a b : L.σ × τ => a = b ∧ Inv a.1 a.2) ?_ ?_ _ _ _ ⟨rfl, first.mem hH y m⟩
  · rintro a s _ ⟨rfl, r⟩
    exact avg_le_avg fun y m => indB_le (by simpa [(last a _ _ r).mem hH y m] using fun c _ => c)
  · rintro x s _ F F' ⟨rfl, r⟩ l
    refine (Up.avg_under ..).trans_le (le_of_le_of_eq ?_ (Up.avg_under ..).symm)
    exact avg_le_avg fun y m => l _ _ _ ⟨rfl, (host x _ _ r).mem hH y m⟩
/-- The same for drawn tables. -/
theorem box_le {Z' : Type} {V' : Z' → Type} (c' : ∀ z, Countable (V' z)) (L : Layer I R' α Unit R Bool) (c : ∀ z, Countable (L.V z))
    (ν : (z : Z') → PMF (V' z)) {h : (x : Q) → τ → Prog Z' V' (R x × τ)} (hh : ∀ x t, Leaves (·.2 = next x t) (h x t)) (t₀ : τ)
    (ok ok' : τ → Prop) (Inv : ((z : L.Z) → L.V z) → L.σ → τ → Prop) (first : ∀ g, Traces next g (L.first ()) t₀ fun y => Inv g y.2)
    (host : ∀ g x s t, Inv g s t → Traces next g (L.host x s) t fun r => Inv g r.2)
    (last : ∀ g a s t, Inv g s t → Traces next g (L.last a s) t fun _ => ok') (B) :
    (box ν t₀ h ok).chance (L.run B) ≤ (box ν t₀ h ok').chance (L.run B) := by
  have : ∀ z, Countable ((L.comp (box ν t₀ h ok)).V z) := fun | .inl z => c z | .inr z => c' z
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (.self (L.comp (box ν t₀ h ok))) (Γ' := L.comp (box ν t₀ h ok'))
    ⟨id, fun _ v => v, injective_id, fun _ => PMF.map_id _⟩ B B fun g => ?_
  have e (ok) := congrArg (·.worth B) ((Up.fix_comp L (box ν t₀ h ok) g).trans
    (congrArg (Up.Fix.under · L _) (box_fix ν t₀ h ok fun z => g (.inr z))))
  refine (e ok).trans_le (le_of_le_of_eq ?_ (e ok').symm)
  refine under_le L _ (fun x t r u => ?_) t₀ ok ok' _ (first _) (host _) (last _) B
  obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (fixed_eq_lawWith (V := V') _ (h x t))).mp u)
  exact lawWith_leaves (hh x t) _ y v
end Traces
end Graupel.Resets
