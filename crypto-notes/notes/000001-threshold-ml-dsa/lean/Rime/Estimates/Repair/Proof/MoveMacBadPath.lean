import Rime.Estimates.Repair.Proof.MoveMacGhost
import Rime.Estimates.Repair.Proof.MoveMacTwin
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Estimates.Repair.Still.Keygen (Cell Below)
variable {G : Setting} {T : Signer G} {α β : Type}

def unit512 : ℝ≥0∞ := (Fintype.card Dig : ℝ≥0∞)⁻¹
theorem unit512_real : unit512.toReal = 1 / 2 ^ 512 := by
  rw [unit512, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num,
    ← pow_mul]
theorem unit512_ne_top : unit512 ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

def macPt (i : Input) : Spot G := .fresh i.1 (.mac i.2.1 i.2.2.1 i.2.2.2)
def isMac : Spot G → Bool | .fresh _ (.mac ..) => true | _ => false
def cM : Still.Call T ⊕ Spot G → Bool | .inl _ => false | .inr z => isMac z
def MacPath (P : Option (Input × Dig) → α → Prop) : Mid T α → Prop
  | .ret a => P none a
  | .draw q k => ∀ b ∈ q.support, MacPath P (k b)
  | .ask (.inl _) k => ∀ v, MacPath P (k v)
  | .ask (.inr (.fresh k' (.mac gid j sec))) k => ∀ v : Dig,
      Law.Calls cM (k v) 0 ∧ Leaves (P (some ((k', gid, j, sec), v))) (k v)
  | .ask (.inr _) k => ∀ v, MacPath P (k v)
def SameMacs (U U' : Tab (V3 T)) : Prop := ∀ i, U' (.inl (macPt i)) = U (.inl (macPt i))
theorem SameMacs.trans {U U' U'' : Tab (V3 T)} (h : SameMacs U U') (h' : SameMacs U' U'') : SameMacs U U'' :=
  fun i => (h' i).trans (h i)
theorem upd_ne {γ : Type} {β : γ → Type} {inst : DecidableEq γ} (f : (a : γ) → β a) {a a' : γ} (v : β a') (h : a ≠ a') :
    @update γ β inst f a' v a = f a := by unfold Function.update; exact dif_neg h
theorem upd_self {γ : Type} {β : γ → Type} {inst : DecidableEq γ} (f : (a : γ) → β a) (a : γ) (v : β a) :
    @update γ β inst f a v a = v := by unfold Function.update; simp
theorem sameMacs_update {inst : DecidableEq (Z3 T)} {U : Tab (V3 T)} {z : Z3 T} (hz : ∀ i, z ≠ .inl (macPt i))
    (v : V3 T z) : SameMacs U (@update _ _ inst U z (some v)) := fun i => upd_ne U _ (hz i).symm

theorem second_spot (q : Prog (Ora T ⊕ Cell G) (Below T) β) (U : Tab (V3 T)) :
    ∀ r ∈ (lazyT law3 (second q : Prog (Z3 T) (V3 T) β) U).support, ∀ z : Spot G, r.2 (.inl z) = U (.inl z) := by
  induction q generalizing U with
  | ret a => intro r hr z; simp only [second, Prog.via, lazyT_ret, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]
  | draw q k ih =>
    intro r hr z
    simp only [second, Prog.via, lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, _, hr⟩ := hr; exact ih b U r hr z
  | ask y k ih =>
    intro r hr z
    change r ∈ (lazyT law3 (.ask (.inr y) fun v => second (k v)) U).support at hr
    cases h : U (.inr y) with
    | some v => rw [lazyT_ask_some _ h] at hr; exact ih v U r hr z
    | none =>
      rw [lazyT_ask_none _ h] at hr
      obtain ⟨v, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih v _ r hr z).trans (upd_ne U _ (by simp))
theorem isMac_macPt (i : Input) : isMac (macPt (G := G) i) = true := rfl
theorem ne_macPt {z : Spot G} (hz : isMac z = false) (i : Input) : (Sum.inl z : Z3 T) ≠ .inl (macPt i) := by
  intro e; cases e; simp [isMac_macPt] at hz
theorem isMac_eq {z : Spot G} (hz : isMac z = true) : ∃ i, z = macPt i := by
  rcases z with _ | ⟨k, _ | _ | ⟨gid, j, sec⟩ | _⟩ | _ | _ | _ | _ <;> simp [isMac] at hz
  exact ⟨(k, gid, j, sec), rfl⟩
theorem nomac_serve {p : Mid T α} (h : Law.Calls cM p 0) (t : Still.State T) (U : Tab (V3 T)) :
    ∀ r ∈ (lazyT law3 (p.serve down t) U).support, SameMacs U r.2 := by
  induction p generalizing t U with
  | ret a => intro r hr; simp only [Prog.serve, lazyT_ret, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact fun _ => rfl
  | draw q k ih =>
    intro r hr
    simp only [Prog.serve, lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr; exact ih b (h b hb) t U r hr
  | ask y k ih =>
    intro r hr
    rcases y with x | z
    · rw [serve_below, lazyT_bind] at hr
      obtain ⟨r₁, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact SameMacs.trans (fun i => second_spot _ U r₁ h₁ _) (ih r₁.1.1 (h.2 _) r₁.1.2 r₁.2 r hr)
    · have hz : isMac z = false := by simpa [cM] using h.1
      change r ∈ (lazyT law3 (.ask (.inl z) fun v => (k v).serve down t) U).support at hr
      cases e : U (.inl z) with
      | some v => rw [lazyT_ask_some _ e] at hr; exact ih v (by simpa [cM, hz] using h.2 v) t U r hr
      | none =>
        rw [lazyT_ask_none _ e] at hr
        obtain ⟨v, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        exact (sameMacs_update (ne_macPt hz) v).trans (ih v (by simpa [cM, hz] using h.2 v) t _ r hr)
theorem leaves_serve {P : α → Prop} {p : Mid T α} (h : Leaves P p) (t : Still.State T) (U : Tab (V3 T)) :
    ∀ r ∈ (lazyT law3 (p.serve down t) U).support, P r.1.1 := by
  induction p generalizing t U with
  | ret a => intro r hr; simp only [Prog.serve, lazyT_ret, PMF.support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact h
  | draw q k ih =>
    intro r hr
    simp only [Prog.serve, lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, _, hr⟩ := hr; exact ih b (h b) t U r hr
  | ask y k ih =>
    intro r hr
    rcases y with x | z
    · rw [serve_below, lazyT_bind] at hr
      obtain ⟨r₁, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact ih r₁.1.1 (h _) r₁.1.2 r₁.2 r hr
    · change r ∈ (lazyT law3 (.ask (.inl z) fun v => (k v).serve down t) U).support at hr
      cases e : U (.inl z) with
      | some v => rw [lazyT_ask_some _ e] at hr; exact ih v (h v) t U r hr
      | none =>
        rw [lazyT_ask_none _ e] at hr
        obtain ⟨v, _, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        exact ih v (h v) t _ r hr
end Rime.Estimates.Repair.Moves.MacHop
