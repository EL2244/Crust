import MoulinUnaided.Proof.Whole.Committees.ToldBaseSide
import MoulinUnaided.Proof.Whole.Committees.ToldCount
import MoulinUnaided.Proof.Whole.Committees.WideLines
open Common MoulinUnaided.Whole.DigestLayer.Seeded
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Handed.Rows
open Classical Finset MoulinUnaided.Whole.Pairwise
open Common (ofCoins Two)
open Common.Law (Calls Spends)
open Common (Game Layer Nothing)
open Shared.Gauss.Top (Credit)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on)
open MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows (serve_sends calls_any)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q α β κ T : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {A : P → Codes G It Pad Share Long}
  {Y : Says G It} {nb : ℕ}
  {route : ℕ → ℕ → Option (Fin (n + 1))} {Λ : Many n R α} {m w e : ℕ}

variable {Inv : ∀ x, Λ.σ x → Prop} {φ : ∀ x, Λ.σ x → ℕ}
def Steady (Inv : ∀ x, Λ.σ x → Prop) (s : Side.St G It Λ) : Prop := ∀ x, Inv x (s x).2
def sum (φ : ∀ x, Λ.σ x → ℕ) (s : Side.St G It Λ) : ℕ := ∑ x, φ x (s x).2
theorem update_keeps {s : Side.St G It Λ} (hs : Steady Inv s) {x} {t : Seeded.Book G It × Λ.σ x} {d : ℕ} (h : Inv x t.2 ∧ φ x t.2 ≤ φ x (s x).2 + d) :
    Steady Inv (Function.update s x t) ∧ sum φ (Function.update s x t) ≤ sum φ s + d := by
  refine ⟨fun y => ?_, (sum_le_sum (g := fun y => φ y (s y).2 + if y = x then d else 0) fun y _ => ?_).trans_eq ?_⟩
  · by_cases e : y = x
    · subst e; rw [Function.update_self]; exact h.1
    · rw [Function.update_of_ne e]; exact hs y
  · by_cases e : y = x
    · subst e; rw [Function.update_self, if_pos rfl]; exact h.2
    · rw [Function.update_of_ne e, if_neg e]; exact le_rfl
  · rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]; rfl
variable {last : P → α → All G It Λ → Prog (Empty ⊕ Λ.Z) (Two Nothing Λ.V) Bool}
theorem reads_atop {data : Λ.σ 0 → T} {ans c} (r : (Λ.at 0).Reads B.free (fun _ => false) data ans c) :
    (atop B A Y nb route Λ last).Reads (Call.isOra B Λ) (fun _ => false) (fun s => data (s.2.lines 0).2) (fun t => asked (ans t)) c := by
  refine ⟨fun s x hx => ?_, fun t x k hx => ?_⟩ <;> cases x <;> try cases hx
  · next y =>
    have hy : B.free y := hx
    simp only [host, Seeded.layer, if_pos hy]
    show _ <$> _ <$> ((Λ.at 0).host y (s.2.lines 0).2 >>= _) = _
    rw [r.host _ y hy, bind_map_left, _root_.map_bind, _root_.map_bind, asked, Functor.map_map, ← bind_pure_comp]
    exact bind_congr fun v => congrArg (fun t => Prog.ret (some v, s.1, (⟨s.2.born, s.2.ended, t⟩ : All G It Λ)))
      (Function.update_eq_self ..)
  · exact Hop.weigh_map _ (r.weigh t _ k hx)
theorem credit_atop (ha : ∀ y, (B.act y).Calls B.free 0 ∧ (B.act y).Calls (!B.free ·) m) (h1 : B.look.Calls B.free 0)
    (h2 : B.look.Calls (!B.free ·) m) {d} (st : ∀ x, Credit (Λ.at x) B.free d (Inv x) (φ x) w e) (zero : ∀ x, φ x (Λ.init x) = 0)
    {W : ℕ} (hw : 3 * m * w ≤ W) (hl : ∀ p a s, Calls d (last p a s) (W + sum φ s.lines)) :
    Credit (atop B A Y nb route Λ last) (Call.isOra B Λ) d (fun s => Steady Inv s.2.lines) (fun s => sum φ s.2.lines) W
      ((3 * m + 1) * e) := by
  have line (p x) (y : Seeded.Call B) (hy : ¬ y.isOra) (s : All G It Λ) (hs : Steady Inv s.lines) : Law.Spends d
      ((fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$>
        (ofCoins (Seeded.layer (A p) B Y nb y (s.lines x).1)).serve (Λ.host x) (s.lines x).2) W
        fun r _ => Steady Inv r.2.lines ∧ sum φ r.2.lines ≤ sum φ s.lines + (3 * m + 1) * e :=
    Law.spends_map.2 ((serve_sends (st x) (line_calls (k := 0) (fun y => (ha y).1) h1 hy _) (line_calls (fun y => (ha y).2) h2 hy _)
      (hs x) hw).imp fun r _ h => update_keeps hs ⟨h.1, h.2.trans (by rw [Nat.add_mul]; omega)⟩)
  refine ⟨fun p => ⟨fun x => (st x).first () |>.1, (sum_eq_zero fun x _ => zero x).trans_le (Nat.zero_le _)⟩, fun y s hy hs => ?_,
    fun a s _ => hl _ _ _⟩
  refine Law.spends_map.2 ?_
  cases y with
  | pass x y off =>
    simp only [host]
    split_ifs
    exacts [Law.spends_map.2 (line _ x (.pass y off) nofun _ hs), ⟨hs, Nat.le_add_right ..⟩]
  | book x =>
    simp only [host]
    split_ifs
    exacts [⟨hs, Nat.le_add_right ..⟩, line _ x .book nofun _ hs]
  | free y => exact line _ 0 (.free y) hy _ hs
  | drop x => exact ⟨hs, Nat.le_add_right ..⟩
theorem last_calls {d} {l : ℕ} (h : ∀ x a t, Calls d (Λ.last x a t) (l + φ x t)) (keep a s) :
    Calls d ((game B A Y nb route Λ keep).last a s) (l * (n + 1) + sum φ s.2.lines) := by
  refine Law.calls_map.2 (Law.calls_mono (calls_any (fun x => h x a _) _) ?_)
  refine ((List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq ?_
  rw [← Fin.sum_univ_def, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]; rfl
theorem yields_host (h : ∀ x y z, Inv x z → Quantum.Yields (Λ.host x y z) (Inv x ·.2)) (p y) {s : All G It Λ} (hs : Steady Inv s.lines) :
    Quantum.Yields (host B A Y nb route Λ Λ.host p y s) (Steady Inv ·.2.lines) := by
  have one (x) {β : Type} (q : Prog Q R (β × Seeded.Book G It)) : Quantum.Yields
      ((fun r => (r.1.1, { s with lines := Function.update s.lines x (r.1.2, r.2) })) <$> q.serve (Λ.host x) (s.lines x).2)
      (Steady Inv ·.2.lines) :=
    Quantum.yields_map.2 ((Quantum.yields_serve (h x) q (hs x)).imp fun _ e => (update_keeps (φ := fun _ _ => 0) (d := 0) hs ⟨e, le_rfl⟩).1)
  cases y with
  | pass x y off =>
    simp only [host]
    split_ifs
    exacts [Quantum.yields_map.2 (one x _), hs]
  | book x =>
    simp only [host]
    split_ifs
    exacts [hs, one x _]
  | free y => exact one 0 _
  | drop x => exact hs
theorem sight_keeps (S : ∀ x, Lines.Reach B (Λ.σ x))
    (hr : ∀ p x y t j π r z, Inv x z.2 → let o := (Seeded.sight (I := Unit) (A p) Y (on B (S x))).refit y t j π (r, z)
      Inv x o.2.2 ∧ φ x o.2.2 ≤ φ x z.2) (y t j π r z) (h : Steady Inv z.2.lines) :
    Steady Inv ((sight B A Y Λ S).refit y t j π (r, z)).2.2.lines ∧
      sum φ ((sight B A Y Λ S).refit y t j π (r, z)).2.2.lines ≤ sum φ z.2.lines := by
  rcases y with ⟨x, _ | y⟩
  exacts [⟨h, le_rfl⟩, update_keeps (d := 0) h (hr z.1 x y t j π r (z.2.lines x) (h x))]
end MoulinUnaided.Whole.DigestLayer.Handed.Rows
