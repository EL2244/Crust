import Graupel.Moves.Proof.RareFresh
import Graupel.Moves.Proof.RareKey
import Graupel.Moves.Proof.RareTag
import Graupel.Moves.Proof.RareWrapEnd
import Graupel.Moves.Quantum.Proof.UpperPlan
/-! # With all names hidden, the first rare event has small chance for any number of looks -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
variable {E : Evaluator} {L : Line} {kem : Kem} {CT α : Type} (F : Prims E L kem.CT)

theorem level_five (fin) : Steady.level F 5 fin = viewed F fin := by
  have e : Steady.upTo (Steady.Shut 5) call = tabled (L := L) (kem := kem) call := by
    have (h : Label L kem.CT) : Steady.Shut 5 h := by unfold Steady.Shut; split <;> omega
    simp only [Steady.upTo, this, if_true]
  unfold Steady.level viewed
  congr 1
  funext x s
  cases x <;> simp only [e, looking, booked, stores, Vault.ask, Vault.peek, Functor.map_map]
/-- Each classical call counts both as a call of the PRF and as another call. -/
theorem meek_of {p : Prog (Visit L kem) Visit.Reply α} {ρ : Room L} {c} (o : Steady.Ordered ρ.C ρ.b p) (a : Law.Calls (!Steady.looks ·) p c)
    (q : c ≤ ρ.q) (m : c ≤ ρ.m) (b : Law.Calls (onBelow Door.sends) p ρ.n) (d : ∀ s, Law.Calls (onBelow (Door.toward s)) p (ρ.cap s)) :
    Meek ρ p := by
  induction p generalizing ρ c with
  | ret => trivial
  | draw _ k ih => exact fun y i => ih y (o y) (a y i) q m (b y i) fun s => d s y i
  | ask x k ih =>
    rcases x with x | z
    swap; · exact fun y => ih y (o y) (a.2 y) q m (b.2 y) fun s => (d s).2 y
    have n : 1 ≤ c := a.1
    have u := Bool.toNat_le x.asks; have v := Bool.toNat_le (!x.asks)
    refine ⟨⟨?_, by omega, by omega, b.1, fun s => (d s).1⟩, fun y => ih y ?_ (a.2 y) (show c - 1 ≤ ρ.q - _ by omega)
      (show c - 1 ≤ ρ.m - _ by omega) (b.2 y) fun s => (d s).2 y⟩ <;> cases x <;>
      first | trivial | exact o.1 | exact o.2.2 y | exact o.2 y | exact o y
variable {B : Steady.Opener' L kem} {P P₁ P₂ : List (Mark L kem.CT) → Prop}
theorem viewed_or : (viewed F fun _ l => P₁ l ∨ P₂ l).chance B ≤ (viewed F fun _ l => P₁ l).chance B + (viewed F fun _ l => P₂ l).chance B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (chance_nonneg ..) (chance_nonneg ..)),
    ENNReal.ofReal_add (chance_nonneg ..) (chance_nonneg ..)]
  simp only [viewed_eq, ← mean_add, ← run_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => run_mono (fun s => ind_or_le ..) _
theorem viewed_le {q m n} (o : ∀ i, Meek (.first L q m n) (B i)) (h : ∀ κ Q ρ s, Sane κ Q ρ s → P s.2 → P₁ s.2) :
    (viewed F fun _ l => P l).chance B ≤ (viewed F fun _ l => P₁ l).chance B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg ..), viewed_eq, viewed_eq]
  have d := noDraw_looking (noDraw_booked F)
  refine mean_mono _ fun κ _ => mean_mono _ fun f _ => run_le d d fun g => ?_
  rw [ev_looking, ev_booked]
  exact look_inv (Sane κ (q + 128 * m)) (fun ρ s a => ind_mono (h κ _ ρ s a)) (fun _ _ _ i a => a.step F g i) (o _) (.start κ f q m n)

/-! ## The classes -/
theorem guessed_iff {l : List (Mark L CT)} {e} : (Guessed l e fun _ x => ¬ Paired x) ↔ Guess l e ∧ ¬ Steady.Mark.Paired e := by
  have a {k : Key} {x x' : PrfIn CT} (t : tagOf x' = tagOf x) : Steady.Mark.Paired (.event (.asked k x) : Mark L CT) ↔ Paired x' :=
    Iff.trans (by cases x <;> rfl) ⟨paired_tag t.symm, paired_tag t⟩
  have c {h k x} (u : e.Claims h k x) : Steady.Mark.Paired e ↔ Paired x := by
    unfold Mark.Claims at u
    split at u
    · obtain ⟨-, -, rfl⟩ := u; rename_i y; cases y <;> rfl
    · rw [u.2.2]; rfl
    · exact u.elim
  constructor
  · rintro (⟨k, x, h, x', p, rfl, u⟩ | ⟨h, k, x, x', p, u⟩)
    exacts [⟨.inl ⟨k, x, h, x', rfl, u⟩, mt (a u.1).1 p⟩, ⟨.inr ⟨h, k, x, x', u⟩, mt (c u.1).1 p⟩]
  · rintro ⟨⟨k, x, h, x', rfl, u⟩ | ⟨h, k, x, x', u⟩, p⟩
    exacts [.inl ⟨k, x, h, x', mt (a u.1).2 p, rfl, u⟩, .inr ⟨h, k, x, x', mt (c u.1).2 p, u⟩]
theorem leads_cases {κ : Pairs L kem} {Q ρ s} (a : Sane κ Q ρ s) (o : Ever s.2 fun t e =>
    (Steady.Rare t e ∨ Steady.Bad t e false ∧ ¬ Clash t e) ∧ ¬ Ever t (Steady.Bad · · false)) :
    Leads s.2 CoinGuess ∨ Leads s.2 KeyGuess ∨ Leads s.2 Failure ∨ Leads s.2 Twin ∨ Leads s.2 Forged ∨ Leads s.2 Repeated ∨
      Leads s.2 fun _ => Zero := by
  obtain ⟨e, t, i, p, c⟩ := o
  have mk {P} (p : P t e) : Leads s.2 P := ⟨e, t, i, p, fun ⟨e', t', j, z⟩ => c ⟨e', t', j, by simp,
    z.elim (fun z => .inr (z.symm.imp_right fun z => guessed_iff.1 z.2)) .inl⟩⟩
  have shape {e' h k x} (m : e' ∈ e :: t) (u : e'.Claims h k x) (n : ¬ Paired x) : ¬ Sealed h :=
    let ⟨_, _, z⟩ := a.of_mem (i.subset m); mt (z.shape _ _ _ (.inl u)).1.1 n
  have rare (r : Steady.Rare t e) : Leads s.2 KeyGuess ∨ Leads s.2 Failure ∨ Leads s.2 Twin ∨ Leads s.2 Forged ∨ Leads s.2 Repeated ∨
      Leads s.2 fun _ => Zero := by
    rcases r with r | r | r | r | r | r
    exacts [.inr (.inl (mk r)), .inr (.inr (.inl (mk r))), .inr (.inr (.inr (.inl (mk r)))), .inr (.inr (.inr (.inr (.inl (mk r))))),
      .inl (mk ⟨r.1, .inr r.2⟩), .inr (.inr (.inr (.inr (.inr (mk r)))))]
  rcases p with r | ⟨⟨-, z | r | z⟩, n⟩
  exacts [.inr (rare r), absurd z n, .inr (rare r), by
    rcases guessed_iff.2 z with ⟨k, x, h, x', p, u, v, w, e', m, y⟩ | ⟨h, k, x', x, p, u, v⟩ <;> by_cases o : Coined x'
    exacts [.inl (mk ⟨n, .inl ⟨k, x, h, x', o, u, v, w, e', m, y⟩⟩),
      .inr (.inl (mk ⟨n, .inl (.inl ⟨k, x, h, x', ⟨shape (List.mem_cons_of_mem _ m) y p, o⟩, u, v, w, e', m, y⟩)⟩)),
      .inl (mk ⟨n, .inr ⟨h, k, x', x, o, u, v⟩⟩), .inr (.inl (mk ⟨n, .inl (.inr ⟨h, k, x', x, ⟨shape List.mem_cons_self u p, o⟩, u, v⟩)⟩))]]
/-- The classes add up. -/
theorem _root_.Graupel.Reshare.Moves.Steady.seldom : Steady.Seldom := by
  intro E L kem F B δ γ m n u t v w N
  have o (i) : Meek (.first L m m n) (B i) := meek_of (t i).1 (t i).2.1 le_rfl le_rfl (t i).2.2.1 (t i).2.2.2.1
  rw [level_five]
  refine (viewed_le F o fun _ _ _ _ => leads_cases).trans ((viewed_or F).trans ((add_le_add (coins_share E L kem F B δ γ m m n o v w)
    ((viewed_or F).trans (add_le_add (keys_share E L kem F B δ γ m m n o v w)
    ((viewed_or F).trans (add_le_add (failures_share E L kem F B δ γ m m n o v w)
    ((viewed_or F).trans (add_le_add (twins_share E L kem F B δ γ m m n o v w)
    ((viewed_or F).trans (add_le_add (tags_share E L kem F B δ γ m m n o v w)
    ((viewed_or F).trans (add_le_add (nonces_share E L kem F B δ γ m m n o v w) (zeros_share E L kem F B δ γ m m n o v w)))))))))))).trans ?_))
  have s (c : ℝ) : slots L n (fun _ _ => c) = Steady.slots n * c := by simp [slots, Steady.slots, sum_mul]
  have : (0 : ℝ) ≤ m / 2 ^ 256 := by positivity
  have : (0 : ℝ) ≤ m ^ 2 / 2 ^ 512 := by positivity
  simp only [s, N, Nat.cast_sum, add_div, mul_div_assoc, mul_add]
  generalize (m ^ 2 / 2 ^ 512 : ℝ) = c at this ⊢
  linarith
end Graupel.Reshare.Moves.Rare
