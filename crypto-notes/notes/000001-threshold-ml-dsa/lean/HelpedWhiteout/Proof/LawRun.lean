import HelpedWhiteout.Proof.Base
import Flurry.Gated.Proof.Lazy
/-! # Two runs of one caller whose tables agree outside a marked set of points -/
noncomputable section
namespace HelpedWhiteout.Law
open Common Common.Hop Classical Function Flurry.Gated
open scoped ENNReal
variable {Z Q α β σ I : Type} {V : Z → Type} {R : Q → Type} {ν : (z : Z) → PMF (V z)} {c : Z → Bool} {T T' : Tab V} {k : ℝ≥0∞}

/-- The tables agree at the points that are not marked. -/
def Agree (c : Z → Bool) (T T' : Tab V) : Prop := ∀ z, ¬ c z → T z = T' z
/-- The tables agree at the marked points. -/
def Still (c : Z → Bool) (T T' : Tab V) : Prop := ∀ z, c z → T z = T' z
theorem le_draw {l : PMF β} {f f' : β → Prog Z V α} {Rel : α → Tab V → α → Tab V → Prop}
    (h : ∀ b ∈ l.support, Le ν ν k (f b) T (f' b) T' Rel) : Le ν ν k (.draw l f) T (.draw l f') T' Rel := fun F F' e e' d => by
  rw [W_draw, W_draw, ← mean_mul]; exact mean_mono _ fun b hb => h b hb F F' e e' d
/-- Code that calls no marked point runs alike on both tables, and leaves the marked points as they are. -/
theorem le_same {p : Prog Z V α} (h : Law.Calls c p 0) (a : Agree c T T') :
    Le ν ν 1 p T p T' fun x T₁ y T₁' => x = y ∧ Agree c T₁ T₁' ∧ Still c T₁ T := by
  induction p generalizing T T' with
  | ret x => exact .pure ⟨rfl, a, fun _ _ => rfl⟩
  | draw l f ih => exact le_draw fun b hb => ih b (h b hb) a
  | ask z f ih =>
    have m : ¬ c z := fun m => by simpa [m] using h.1
    refine (Le.call (z := z) (z' := z) id ((a z m).trans Option.map_id_apply.symm) (PMF.map_id _)).bind (f := f) (f' := f) ?_
    rintro x _ y _ ⟨rfl, rfl, rfl⟩
    refine (ih x (by simpa using h.2 x) fun y n => ?_).mono fun _ _ _ _ r => ⟨r.1, r.2.1, fun y n => (r.2.2 y n).trans ?_⟩
    · by_cases e : y = z
      · subst e; simp
      · rw [upd_ne e, upd_ne e, a y n]
    · exact upd_ne fun e => m (e ▸ n)
/-- Two hosts on one type of states, with a factor at each marked call. -/
theorem le_serve {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {Inv : σ → Tab V → Tab V → Prop} {o : Q → Bool} (hk : 1 ≤ k)
    (step : ∀ x s T T', Inv s T T' → Le ν ν (k ^ (o x).toNat) (h x s) T (h' x s) T' fun a T b T' => a = b ∧ Inv a.2 T T')
    (p : Prog Q R α) : ∀ n s T T', Law.Calls o p n → Inv s T T' →
      Le ν ν (k ^ n) (p.serve h s) T (p.serve h' s) T' fun a T b T' => a = b ∧ Inv a.2 T T' := by
  induction p with
  | ret a => exact fun n s T T' _ i => (Le.pure ⟨rfl, i⟩).raise (one_le_pow₀ hk)
  | draw l f ih => exact fun n s T T' m i => le_draw fun b hb => ih b n s T T' (m b hb) i
  | ask x f ih =>
    intro n s T T' m i
    rw [← Nat.add_sub_cancel' m.1, pow_add]
    refine (step x s T T' i).bind' ?_
    rintro a _ _ _ ⟨rfl, j⟩
    exact ih a.1 _ _ _ _ (m.2 a.1) j
theorem lazy_W (p : Prog Z V Bool) : lazy ν p T true = W ν p T fun a _ => ind (a = true) := by
  rw [lazy_eq_lawWith, ← mean_ind_eq, mean_map]; rfl
/-- A factor between two games on one family of oracles. -/
theorem chance_le_mul {f f' : Prog Z V (I × σ)} {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l l' : α → σ → Prog Z V Bool}
    {A : I → Prog Q R α} {r : ℝ} (hr : 0 ≤ r)
    (e : Le ν ν (.ofReal r) (play f h l A) (fun _ => none) (play f' h' l' A) (fun _ => none) fun a _ b _ => a = b) :
    (Game.on ν f h l).chance A ≤ r * (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on, ← ENNReal.toReal_ofReal hr, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) ?_
  rw [lazy_W, lazy_W]
  exact e _ _ (fun _ => .const _) (fun _ => .const _) fun a _ b _ r => by rw [r]
end HelpedWhiteout.Law
