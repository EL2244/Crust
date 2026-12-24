import Common.Hops.Proof.Eval
import Common.Hops.Proof.SolverShape
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Proof.Whole.Channels.KeyPadBase
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab)
open _root_.Common (Game onBelow)
open Common.Hop (Weigh)
open Common.Hop (spends_mono)
open Common.Hop.Made (spends_up)
variable {G : Setup} {α β γ σ ι Q Q' D : Type} {R : Q → Type} {R' : Q' → Type} {w v : Q → ℕ} {n m : ℕ}

def Wt (w : Q → ℕ) : Coin.Prog Q R β → ℕ → Prop
  | .ret _, _ => True
  | .coin _ k, n => ∀ i, Wt w (k i) n
  | .ask x k, n => w x ≤ n ∧ ∀ r, Wt w (k r) (n - w x)
theorem Wt.mono {p : Coin.Prog Q R β} (h : Wt w p n) (l : n ≤ m) : Wt w p m := by
  induction p generalizing n m with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem Wt.bind {p : Coin.Prog Q R β} {k : β → Coin.Prog Q R γ} (h : Wt w p n) (hk : ∀ b, Wt w (k b) m) : Wt w (p >>= k) (n + m) := by
  induction p generalizing n with
  | ret b => exact (hk b).mono (Nat.le_add_left ..)
  | coin j c ih => exact fun i => ih i (h i)
  | ask x c ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2 r)).mono (by have := h.1; omega)⟩
theorem Wt.then {p : Coin.Prog Q R β} {k : β → Coin.Prog Q R γ} {j : ℕ} (h : Wt w p n) (hk : ∀ b, Wt w (k b) m) (l : n + m ≤ j) :
    Wt w (p >>= k) j := (h.bind hk).mono l
theorem Wt.map {p : Coin.Prog Q R β} (k : β → γ) (h : Wt w p n) : Wt w (k <$> p) n := h.bind (m := 0) fun _ => trivial
theorem Wt.pure (b : β) : Wt w (Pure.pure b : Coin.Prog Q R β) n := trivial
theorem Wt.last {p : Coin.Prog Q R β} {k : β → γ} (h : Wt w p n) : Wt w (p >>= fun b => Pure.pure (k b)) n := h.map k
theorem Wt.call {x : Q} (h : w x ≤ n) : Wt w (Coin.call x : Coin.Prog Q R _) n := ⟨h, fun _ => trivial⟩
theorem Wt.ite {c : Prop} {_ : Decidable c} {p p' : Coin.Prog Q R β} (h : Wt w p n) (h' : Wt w p' n) : Wt w (if c then p else p') n := by
  split_ifs <;> assumption
theorem Wt.each {j : ℕ} {p : Fin j → Coin.Prog Q R β} (h : ∀ i, Wt w (p i) n) : Wt w (Common.each j p) (j * n) := by
  induction j with
  | zero => trivial
  | succ j ih => exact (h 0).then (fun _ => (ih fun i => h i.succ).bind (m := 0) fun _ => trivial) (by rw [Nat.succ_mul]; omega)
theorem Wt.seats {p : Party G → Coin.Prog Q R β} (h : ∀ i, Wt w (p i) n) : Wt w (family p) (G.n * n) :=
  ((Wt.each fun _ => h _).map _).mono (by rw [Fintype.card_fin])
theorem Wt.allM {p : ι → Coin.Prog Q R Bool} (h : ∀ i, Wt w (p i) n) (l : List ι) : Wt w (l.allM p) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    exact (h i).then (m := l.length * n) (fun b => by cases b; exacts [trivial, ih]) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem wt_calls {o : Q → Bool} {p : Coin.Prog Q R β} {a b : ℕ} (h : p.Calls o n) (h' : p.Calls (!o ·) m) :
    Wt (fun x => if o x then a else b) p (n * a + m * b) := by
  induction p generalizing n m with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i) (h' i)
  | ask x k ih =>
    have h1 := h.1; have h2 := h.2; have h3 := h'.1; have h4 := h'.2
    cases hx : o x <;> simp only [hx, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false, Nat.sub_zero] at h1 h2 h3 h4
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
      refine ⟨by simp [hx, Nat.add_mul]; omega, fun r => (ih r (h2 r) (h4 r)).mono ?_⟩
      simp [hx, Nat.add_mul]; omega
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
      refine ⟨by simp [hx, Nat.add_mul]; omega, fun r => (ih r (h2 r) (h4 r)).mono ?_⟩
      simp [hx, Nat.add_mul]; omega
theorem wt_zero (p : Coin.Prog Q R β) : Wt (fun _ => 0) p 0 := by
  induction p with
  | ret => trivial
  | coin j k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem wt_scale {p : Coin.Prog Q R β} {s : ℕ} (h : Wt (fun _ => 1) p n) : Wt (fun _ => s) p (s * n) := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i)
  | ask x k ih => exact ⟨Nat.le_mul_of_pos_right s h.1, fun r => (ih r (h.2 r)).mono (by rw [Nat.mul_sub_one])⟩
theorem wt_quiet {p : Coin.Prog Q R β} (h : Wt w p n) (hp : Pads.Makes (v · = 0) p) : Wt (fun x => w x + v x) p n := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i) (hp i)
  | ask x k ih => exact ⟨by simpa [hp.1] using h.1, fun r => by simpa [hp.1] using ih r (h.2 r) (hp.2 r)⟩
theorem serve_wt {c : Q' → Bool} {h : (x : Q) → σ → Common.Prog Q' R' (R x × σ)} {I : σ → Prop} {φ : σ → ℕ}
    (hh : ∀ x s, I s → Law.Spends c (h x s) (w x) fun r _ => I r.2 ∧ φ r.2 ≤ φ s + v x) {p : Coin.Prog Q R β} (hw : Wt w p n)
    (hv : Wt v p m) {s} (hs : I s) : Law.Spends c ((ofCoins p).serve h s) n fun r _ => I r.2 ∧ φ r.2 ≤ φ s + m := by
  induction p generalizing n m s with
  | ret => exact ⟨hs, Nat.le_add_right ..⟩
  | coin j k ih => exact fun i _ => ih i (hw i) (hv i) hs
  | ask x k ih =>
    exact Law.spends_bind.2 (spends_up (hh x s hs) hw.1 fun r j hr l => spends_mono ((ih r.1 (hw.2 r.1) (hv.2 r.1) hr.1).imp
      fun _ _ e => ⟨e.1, by have := e.2; have := hr.2; have := hv.1; omega⟩) l)
theorem via_wt {c : Q' → Bool} {h : (x : Q) → Common.Prog Q' R' (R x)} (hh : ∀ x, Law.Calls c (h x) (w x)) {p : Coin.Prog Q R β}
    (hw : Wt w p n) : Law.Spends c ((ofCoins p).via h) n fun _ _ => True := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i _ => ih i (hw i)
  | ask x k ih =>
    exact Law.spends_bind.2 (spends_up (Law.calls_iff.1 (hh x)) hw.1 fun r j _ l => spends_mono (ih r (hw.2 r)) l)

end MoulinUnaided.Whole.Pairwise
