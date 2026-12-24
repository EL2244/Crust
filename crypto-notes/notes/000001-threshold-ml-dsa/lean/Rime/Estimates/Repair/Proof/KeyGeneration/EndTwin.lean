import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Estimates.Repair.Proof.KeyGeneration.Box
import Shared.Games.Base.MeanRime
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {Z Z' α β γ δ ι : Type} {V : Z → Type} {V' : Z' → Type} {c : Z → Bool}
inductive Twin (c : Z → Bool) (Rl : α → β → Prop) : Prog Z V α → Prog Z V β → Prop
  | ret {a b} : Rl a b → Twin c Rl (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x ∈ p.support, Twin c Rl (k x) (k' x)) → Twin c Rl (.draw p k) (.draw p k')
  | ask (z : Z) {k k'} : c z = false → (∀ v, Twin c Rl (k v) (k' v)) → Twin c Rl (.ask z k) (.ask z k')
variable {Rl : α → β → Prop} {Rl' : γ → δ → Prop} {p : Prog Z V α} {p' : Prog Z V β}
theorem Twin.bind (h : Twin c Rl p p') {f : α → Prog Z V γ} {f' : β → Prog Z V δ} (h' : ∀ a b, Rl a b → Twin c Rl' (f a) (f' b)) :
    Twin c Rl' (p >>= f) (p' >>= f') := by
  induction h with
  | ret r => exact h' _ _ r
  | draw q _ ih => exact .draw q ih
  | ask z e _ ih => exact .ask z e ih
theorem Twin.mono (h : Twin c Rl p p') {Rl₂ : α → β → Prop} (m : ∀ a b, Rl a b → Rl₂ a b) : Twin c Rl₂ p p' := by
  induction h with
  | ret r => exact .ret (m _ _ r)
  | draw q _ ih => exact .draw q ih
  | ask z e _ ih => exact .ask z e ih
theorem Twin.map (h : Twin c Rl p p') {f : α → γ} {f' : β → δ} (h' : ∀ a b, Rl a b → Rl' (f a) (f' b)) :
    Twin c Rl' (f <$> p) (f' <$> p') := h.bind fun a b r => .ret (h' a b r)
theorem Twin.of_calls {p : Prog Z V α} (h : Law.Calls c p 0) : Twin c Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b hb => ih b (h b hb)
  | ask z k ih => exact .ask z (by simpa using h.1) fun v => ih v (by simpa using h.2 v)
theorem Twin.fixed (h : Twin c Rl p p') {g g' : (z : Z) → V z} (e : ∀ z, c z = false → g z = g' z) {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞}
    (le : ∀ a b, Rl a b → F a ≤ F' b) : avg (Common.fixed g p) F ≤ avg (Common.fixed g' p') F' := by
  induction h with
  | ret r => simpa [Common.fixed, avg_pure] using le _ _ r
  | draw q _ ih => simp only [Common.fixed, avg_bind]; exact avg_le_avg ih
  | ask z m _ ih => simp only [Common.fixed, ← e z m]; exact ih _
theorem Twin.lazy (ν : (z : Z) → PMF (V z)) (h : Twin c Rl p p') (T : Tab V) {F : α × Tab V → ℝ≥0∞} {F' : β × Tab V → ℝ≥0∞}
    (le : ∀ a b T', Rl a b → (∀ z, c z → T' z = T z) → F (a, T') ≤ F' (b, T')) : avg (lazyT ν p T) F ≤ avg (lazyT ν p' T) F' := by
  induction h generalizing T with
  | ret r => simpa [lazyT_ret, avg_pure] using le _ _ T r fun _ _ => rfl
  | draw q _ ih => simp only [lazyT_draw, avg_bind]; exact avg_le_avg fun b hb => ih b hb T le
  | ask z m _ ih =>
    rcases h : T z with _ | v
    · simp only [lazyT_ask_none _ h, avg_bind]
      refine avg_le_avg fun v _ => ih v _ fun a b T' r e => le a b T' r fun y hy => (e y hy).trans (update_of_ne ?_ ..)
      rintro rfl; simp [m] at hy
    · simp only [lazyT_ask_some _ h]; exact ih v T le
theorem twin_pure {a : α} {b : β} (r : Rl a b) : Twin c Rl (pure a : Prog Z V α) (pure b) := .ret r
theorem twin_sample (q : PMF α) : Twin c Eq (sample q : Prog Z V α) (sample q) := .draw q fun _ _ => .ret rfl
theorem twin_call {z : Z} (e : c z = false) : Twin c Eq (call z : Prog Z V _) (call z) := .ask z e fun _ => .ret rfl
theorem Twin.then {p : Prog Z V α} (h : Twin c Eq p p) {f : α → Prog Z V γ} {f' : α → Prog Z V δ}
    (h' : ∀ a, Twin c Rl' (f a) (f' a)) : Twin c Rl' (p >>= f) (p >>= f') := h.bind fun a _ e => e ▸ h' a
theorem Twin.over {p : Prog Z V α} (h : Twin c Eq p p) {f : α → γ} {f' : α → δ} (h' : ∀ a, Rl' (f a) (f' a)) :
    Twin c Rl' (f <$> p) (f' <$> p) := h.map fun a _ e => e ▸ h' a
theorem twin_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Twin c Eq (f i) (f i)) : Twin c Eq (each n f) (each n f) := by
  induction n with
  | zero => exact .ret rfl
  | succ n ih => exact (h 0).then fun _ => (ih fun i => h i.succ).then fun _ => .ret rfl
theorem twin_ite {b : Prop} [Decidable b] {q : Prog Z V α} {q' : Prog Z V β} (h : b → Twin c Rl p p') (h' : ¬ b → Twin c Rl q q') :
    Twin c Rl (if b then p else q) (if b then p' else q') := by split_ifs with e; exacts [h e, h' e]
theorem twin_via {d : Z' → Bool} {q : Prog Z' V' α} (h : Law.Calls d q 0) {r : (z : Z') → Prog Z V (V' z)}
    (hr : ∀ z, d z = false → Twin c Eq (r z) (r z)) : Twin c Eq (q.via r) (q.via r) := by
  induction q with
  | ret a => exact .ret rfl
  | draw q k ih => exact .draw q fun b hb => ih b (h b hb)
  | ask z k ih => exact (hr z (by simpa using h.1)).then fun v => ih v (by simpa using h.2 v)

def TwinO (c : Z → Bool) (Rl : α → β → Prop) (p : OptionT (Prog Z V) α) (p' : OptionT (Prog Z V) β) : Prop :=
  Twin c (Option.Rel Rl) p.run p'.run
variable {o : OptionT (Prog Z V) α}
theorem TwinO.then (h : TwinO c Eq o o) {f : α → OptionT (Prog Z V) γ} {f' : α → OptionT (Prog Z V) δ}
    (h' : ∀ a, TwinO c Rl' (f a) (f' a)) : TwinO c Rl' (o >>= f) (o >>= f') :=
  Twin.bind h fun _ _ r => by
    cases r with
    | some e => exact e ▸ h' _
    | none => exact .ret .none
theorem TwinO.over (h : TwinO c Eq o o) {f : α → γ} {f' : α → δ} (h' : ∀ a, Rl' (f a) (f' a)) : TwinO c Rl' (f <$> o) (f' <$> o) :=
  Twin.bind h fun _ _ r => by
    cases r with
    | some e => exact .ret (.some (e ▸ h' _))
    | none => exact .ret .none
theorem twinO_pure {a : α} {b : β} (r : Rl a b) : TwinO c Rl (pure a : OptionT (Prog Z V) α) (pure b) := .ret (.some r)
theorem twinO_fail : TwinO c Rl (failure : OptionT (Prog Z V) α) (failure : OptionT (Prog Z V) β) := .ret .none
theorem twinO_lift {p : Prog Z V α} (h : Twin c Eq p p) : TwinO c Eq (OptionT.lift p) (OptionT.lift p) :=
  h.then fun _ => .ret (.some rfl)
theorem twinO_mk {p : Prog Z V (Option α)} (h : Twin c Eq p p) : TwinO c Eq (OptionT.mk p) (OptionT.mk p) :=
  Twin.mono h fun a _ e => e ▸ by cases a <;> constructor; rfl
theorem TwinO.run (h : TwinO c Eq o o) : Twin c Eq o.run o.run := Twin.mono h fun _ _ r => by cases r <;> simp_all
theorem twinO_ite {b : Prop} [Decidable b] {q q₁ : OptionT (Prog Z V) α} {q' q₁' : OptionT (Prog Z V) β}
    (h : b → TwinO c Rl q q') (h' : ¬ b → TwinO c Rl q₁ q₁') : TwinO c Rl (if b then q else q₁) (if b then q' else q₁') := by
  split_ifs with e; exacts [h e, h' e]
theorem twinO_mapM {l : List ι} {f : ι → OptionT (Prog Z V) α} (h : ∀ i, TwinO c Eq (f i) (f i)) : TwinO c Eq (l.mapM f) (l.mapM f) := by
  induction l with
  | nil => exact twinO_pure rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h a).then fun _ => ih.then fun _ => twinO_pure rfl
theorem twinO_discard (h : TwinO c Eq o o) : TwinO c Eq (discard o) (discard o) := h.over fun _ => rfl
variable {G : Setting} {T : Signer G} {k : Ora T ⊕ Cell G → Bool}
theorem twinO_must {b : Prop} {f : Unit → Act T γ} {f' : Unit → Act T δ} (h' : b → TwinO k Rl' (f ()) (f' ())) :
    TwinO k Rl' (must b >>= f) (must b >>= f') := by
  unfold must; split_ifs with e
  · simpa using h' e
  · exact .ret .none
theorem twinO_got' (x : Option α) : TwinO k Eq (got x : Act T α) (got x) := twinO_mk (.ret rfl)
theorem twinO_up {p : Low T α} (h : Twin k Eq p p) : TwinO k Eq (up p) (up p) := twinO_lift h
theorem fixed_via (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
end Rime.Estimates.Repair.Still.Keygen
