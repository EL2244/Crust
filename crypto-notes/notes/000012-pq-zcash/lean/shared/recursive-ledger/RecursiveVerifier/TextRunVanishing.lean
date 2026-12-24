import RecursiveVerifier.CappedNodeText
import RecursiveVerifier.BuiltFieldsCoins
import LedgerRules.LimbHomomorphism
/-! What a run of the text gives when its terms vanish and its calls are in B. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf List
open TowerProofs.HiddenFolds (ek)
variable (ρ : Env) (B : ℕ → Cu → Prop) {α β : Type}
def Sat (s : S) : Prop := (∀ z ∈ s.z, z.v ρ = 0) ∧ ∀ c ∈ s.c, B c.1 (c.2 ρ)
def Wp (p : M α) (Φ : α → Prop) : Prop := ∀ s, Sat ρ B (p.run s).2 → Φ (p.run s).1
noncomputable def ev (x : E) : FF := iF ⟨x.a.v ρ, x.b.v ρ, x.c.v ρ⟩
/-- words, elements, and both as functions (0 past the end) -/
def vk (l : List Tm) : List K := l.map (·.v ρ)
noncomputable def vs (l : List E) : List FF := l.map (ev ρ)
noncomputable def fn (l : List E) (i : ℕ) : FF := ev ρ (g l i)
noncomputable def fk (l : List Tm) (i : ℕ) : FF := ek ((gk l i).v ρ)
noncomputable def dv (p : List (E × E)) : FF := (p.map fun x => ev ρ x.1 * ev ρ x.2).sum
variable {ρ B} {Φ Ψ : α → Prop} {p : M α}
theorem Wp.pure {a} (h : Φ a) : Wp ρ B (pure a) Φ := fun _ _ => h
theorem Wp.bind {f : α → M β} {Φ : β → Prop} (h : Wp ρ B p Ψ) (k : ∀ a, Ψ a → Wp ρ B (f a) Φ) : Wp ρ B (p >>= f) Φ := fun s z =>
  k _ (h s ⟨fun t m => z.1 t (((f _).mono _).1 m), fun t m => z.2 t (((f _).mono _).2 m)⟩) _ z
theorem Wp.mono (h : Wp ρ B p Ψ) (k : ∀ a, Ψ a → Φ a) : Wp ρ B p Φ := fun s z => k _ (h s z)
theorem Wp.and (h : Wp ρ B p Φ) (k : Wp ρ B p Ψ) : Wp ρ B p fun a => Φ a ∧ Ψ a := fun s z => ⟨h s z, k s z⟩
theorem wp_any (p : M α) : Wp ρ B p fun _ => True := fun _ _ => trivial
theorem Wp.ite {c : Prop} [Decidable c] {q : M α} (h : c → Wp ρ B p Φ) (k : ¬ c → Wp ρ B q Φ) : Wp ρ B (if c then p else q) Φ := by split; exacts [h ‹_›, k ‹_›]
theorem wp_zeros (l) : Wp ρ B (zeros l) fun _ => ∀ z ∈ l, z.v ρ = 0 := fun _ z t m => z.1 t (mem_append_left _ m)
theorem wp_log (o c) : Wp ρ B (log o c) fun _ => B o (c ρ) := fun _ z => z.2 _ (.head _)
theorem wp_need (b) : Wp ρ B (need b) fun _ => b = true := (wp_zeros _).mono fun _ h => by cases b; exact absurd (h _ (.head _)) (by decide : (1 : K) ≠ 0); rfl
theorem wp_mp {f : α → M β} {Q : α → β → Prop} : ∀ l : List α, (∀ a ∈ l, Wp ρ B (f a) (Q a)) → Wp ρ B (mp f l) (Forall₂ Q l)
  | [], _ => .pure .nil
  | a :: l, h => (h a (.head _)).bind fun _ x => (wp_mp l fun b m => h b (.tail _ m)).bind fun _ y => .pure (.cons x y)
/-- over a range: length and entries -/
theorem wp_mr {f : ℕ → M β} {Q : ℕ → β → Prop} (n) (h : ∀ i < n, Wp ρ B (f i) (Q i)) : Wp ρ B (mp f (range n)) fun l => l.length = n ∧ ∀ d, ∀ i < n, Q i (l.getD i d) :=
  (wp_mp _ fun i m => h i (mem_range.1 m)).mono fun l x => by
    have e := x.length_eq.symm.trans length_range
    exact ⟨e, fun d i u => by have := x.get (i := i) (by simpa) (by omega); simpa [getD, e, u] using this⟩
/-- I l b: the invariant when l is left -/
theorem wp_fl {f : β → α → M β} (I : List α → β → Prop) (h : ∀ a l b, I (a :: l) b → Wp ρ B (f b a) (I l)) : ∀ l b, I l b → Wp ρ B (fl f b l) (I [])
  | [], _, i => .pure i
  | a :: l, b, i => (h a l b i).bind fun c j => wp_fl I h l c j
@[simp] theorem len_R (n) (f : ℕ → α) : (R n f).length = n := by simp [R]
theorem get_R {n i} (f : ℕ → α) (d) : (R n f).getD i d = if i < n then f i else d := by by_cases h : i < n <;> simp [R, h]
theorem wp_vars (w h) : Wp ρ B (vars w h) fun v => v.length = h.length := (wp_any _).bind fun _ _ => .pure (len_R ..)
theorem wp_news (n) : Wp ρ B (news n) fun v => v.length = n := (wp_any _).bind fun _ _ => .pure (len_R ..)
@[simp] theorem v_xr (a b) : (FrameRows.xr a b).v ρ = a.v ρ ^^^ b.v ρ := by simp [FrameRows.xr, v_ap, sem]
@[simp] theorem v_sc (c a) : (sc c a).v ρ = kmul (a.v ρ) c := rfl
@[simp] theorem v_c64 (n) : (c64 n).v ρ = .ofNat 64 n := rfl
theorem v_gk (l i) : (gk l i).v ρ = (vk ρ l).getD i 0 := by simp only [gk, vk, getD, getElem?_map]; cases l[i]? <;> rfl
theorem wp_eqs {a b : List Tm} (e : a.length = b.length) : Wp ρ B (eqs a b) fun _ => vk ρ a = vk ρ b := (wp_zeros _).mono fun _ h => by
  induction a generalizing b with
  | nil => cases b; rfl; cases e
  | cons x a ih => cases b with
    | nil => cases e
    | cons y b => exact congrArg₂ cons (by simpa using h _ (.head _)) (ih (Nat.succ.inj e) fun z m => h z (.tail _ m))
/-- one step of a do block -/
macro "wp " t:term " with " x:rcasesPat ", " h:rcasesPat : tactic => `(tactic| (refine Wp.bind $t ?_; rintro $x:rcasesPat $h:rcasesPat))
end RecursiveVerifier.NodeText
