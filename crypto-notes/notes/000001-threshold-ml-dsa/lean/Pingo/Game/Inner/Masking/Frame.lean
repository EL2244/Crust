import Pingo.Game.Inner.Base

/-! # Pingo: what the other calls leave alone

In stages 11 and 12 only the calls `kappa` and `prove` read the hidden pieces of integer masks. The other calls commute with a
change of these pieces, of the stored claims and of the flag for a failed proof. -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Coin Relation
open scoped ENNReal
variable {Γ : Family}

/-- The places of a row of hidden values. -/
abbrev Spot (Γ : Family) := Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ
/-- The hidden values of all integer masks. -/
abbrev Rows (Γ : Family) := Masked Γ → Spot Γ → Fin 256 → Bool
abbrev Vals (Γ : Family) := Dig → Place Γ → Option (Relation.Public × Shared ℤ)
/-- The hidden values with new rows for the masks. -/
def lay (H : Hid Γ) (Z : Rows Γ) : Hid Γ
  | .piece x => Z x
  | .bit a b c d e => H (.bit a b c d e)
  | .elem x => H (.elem x)
  | .gate a b c => H (.gate a b c)
  | .mask a => H (.mask a)
def rowsOf (H : Hid Γ) : Rows Γ := fun x => H (.piece x)
theorem lay_rowsOf (H : Hid Γ) : lay H (rowsOf H) = H := funext fun c => by cases c <;> rfl
theorem lay_lay (H : Hid Γ) (Z Z' : Rows Γ) : lay (lay H Z) Z' = lay H Z' := funext fun c => by cases c <;> rfl
/-- The state with new rows, new claims and a new flag. -/
def _root_.Pingo.Game.St.lay (s : St Γ) (Z : Rows Γ) (v : Vals Γ) (P : Prop) : St Γ := { s with hid := Masking.lay s.hid Z, vals := v, lost := P }
/-- The calls that mask values. -/
def Hides : Inner Γ → Prop
  | .kappa .. | .prove .. => True
  | _ => False

section
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ) (s : St Γ) (Z : Rows Γ) (v : Vals Γ) (P : Prop)

theorem elim_map {α β γ : Type} (o : Option α) (g : β → γ) {p : Common.P β} {p' : Common.P γ} {f : α → Common.P β} {f' : α → Common.P γ}
    (h0 : p' = g <$> p) (h : ∀ a, f' a = g <$> f a) : o.elim p' f' = g <$> o.elim p f := by cases o <;> simp [h0, h]

theorem commit_lay {n : ℕ} (hn : 7 ≤ n) (L pid b k j w) : (s.lay Z v P).commit key part n L pid b k j w =
    (·.lay Z v P) <$> s.commit key part 11 L pid b k j w := by
  simp only [St.commit, if_neg (not_lt.2 hn), show ¬ (11 < 7) by omega, if_false]
  show (s.late pid b k j).elim _ _ = _
  cases s.late pid b k j
  · exact (PMF.pure_map (·.lay Z v P) s).symm
  · simp only [Option.elim, Functor.map_map]; rfl

theorem opens_lay {n : ℕ} (hn : 7 ≤ n) (hn' : n < 14) (ct j last) : opens key part n l ct j last (s.lay Z v P) =
    (fun r => (r.1, r.2.lay Z v P)) <$> opens key part 11 l ct j last s := by
  unfold opens
  refine elim_map _ _ rfl fun (pid, b, L) => ?_
  simp only [if_pos hn', show 11 < 14 by omega, if_true, pure_bind, St.nonce, if_neg (not_lt.2 hn), show ¬ (11 < 7) by omega,
    if_false, map_bind, map_pure]
  cases last <;> rfl

theorem scores_lay {n : ℕ} (hn' : n < 13) (pid b k j c) : scores C part n l pid b k j c (s.lay Z v P) =
    (fun r => (r.1, r.2.lay Z v P)) <$> scores C part 11 l pid b k j c s := by
  unfold scores
  refine elim_map _ _ rfl fun (L, a) => ?_
  simp only [if_pos hn', show 11 < 13 by omega, if_true, map_bind, map_pure]
  rfl

theorem parts_lay {n : ℕ} (hn : 10 ≤ n) (vw j p) : parts C n l vw j p (s.lay Z v P) =
    (fun r => (r.1, r.2.lay Z v P)) <$> parts C 11 l vw j p s := by
  unfold parts
  refine elim_map _ _ rfl fun (x, _, b, L) => ?_
  simp only [if_neg (not_lt.2 hn), show ¬ (11 < 10) by omega, if_false]
  show (if l.Closes C L vw j p ∧ x.Clears s.tapes L C then _ else _) = _
  split_ifs <;> simp only [map_bind, map_pure, Functor.map_map] <;> rfl

theorem responds_lay {n : ℕ} (hn : 7 ≤ n) (vw j) : responds part n l vw j (s.lay Z v P) =
    (fun r => (r.1, r.2.lay Z v P)) <$> responds part 11 l vw j s := by
  unfold responds
  refine elim_map _ _ rfl fun (x, _, b, L) => ?_
  simp only [St.nonce, if_neg (not_lt.2 hn), show ¬ (11 < 7) by omega, if_false, Functor.map_map]
  rfl
end

theorem stage_lay {n : ℕ} (hn : n = 11 ∨ n = 12) (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ)
    (x : Inner Γ) (hx : ¬ Hides x) (s : St Γ) (Z : Rows Γ) (v : Vals Γ) (P : Prop) {σ : Type} (h : Bytes → σ → PMF (Out × σ)) (t : σ) :
    lawWith h (stage C key part n l x (s.lay Z v P)) t =
      lawWith h ((fun r => (r.1, r.2.lay Z v P)) <$> stage C key part 11 l x s) t := by
  have h2 : ¬ n < 2 := by omega
  have h3 : ¬ n < 3 := by omega
  have h4 : ¬ n < 4 := by omega
  have h5 : ¬ n < 5 := by omega
  have h7 : ¬ n < 7 := by omega
  have h9 : ¬ n < 9 := by omega
  have h10 : ¬ n < 10 := by omega
  have h11 : ¬ n < 11 := by omega
  have h13 : n < 13 := by omega
  have h14 : n < 14 := by omega
  cases x
  case kappa => exact absurd trivial hx
  case prove => exact absurd trivial hx
  case cells pid b k j w =>
    simp only [stage, h4, h14, if_false, if_true, show ¬ (11 < 4) by omega, show 11 < 14 by omega, map_bind, Functor.map_map]
    cases l.layout pid
    · rfl
    · simp only [Option.elim, commit_lay key part s Z v P (not_lt.1 h7), lawWith_sample_seq, PMF.monad_map_eq_map, PMF.bind_map]
      rfl
  all_goals refine congrArg (lawWith h · t) ?_
  case opens => simpa only [stage, h4, if_false, show ¬ (11 < 4) by omega] using opens_lay key part l s Z v P (by omega) h14 ..
  case score => simpa only [stage, h7, if_false, show ¬ (11 < 7) by omega] using scores_lay C part l s Z v P h13 ..
  case part => simpa only [stage, h9, if_false, show ¬ (11 < 9) by omega] using parts_lay C l s Z v P (by omega) ..
  case respond =>
    simpa only [stage, h7, h10, if_false, show ¬ (11 < 7) by omega, show ¬ (11 < 10) by omega] using
      responds_lay part l s Z v P (by omega) ..
  case coins pid =>
    simp only [stage, h13, if_true, show 11 < 13 by omega, base, truth, layoutFor, map_pure]
    cases l.layout pid <;> rfl
  case point lst j =>
    simp only [stage, base, truth, layoutFor, map_pure]
    cases (l.listed lst).bind l.layout <;> rfl
  all_goals
    simp only [stage, h2, h3, h4, h5, h7, h9, h11, h14, if_true, if_false, Nat.reduceLT, Nat.lt_irrefl, Functor.map_map, map_pure, base, truth]
  all_goals rfl
end Pingo.Game.Masking
