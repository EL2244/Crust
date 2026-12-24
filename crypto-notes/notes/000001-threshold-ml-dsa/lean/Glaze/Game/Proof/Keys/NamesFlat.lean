import Glaze.Game.Proof.Keys.NamesCount
/-! # Names: from the claim on paths to the bound -/
noncomputable section
namespace MoulinUnaided.EngineWire.PoolNames
open Common Common.Channels Moulin.Engine Classical Finset Function
open Glaze.Game (B32)
open Glaze.Game.OnWire (limits desk)
open Glaze.Game.OnKeys (Last last Ora₆ Ora₆.Ans Peers VeilInput Veil Widest Caller layered Tight Valid Clash Upper layer tracked write twiceOnly nameLoss)
open scoped ENNReal
variable {G : Setup} {α β τ : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] (s : Crs G) (ρ : Rules G) (Ψ : Wider Φ)

variable {Ψ} (Ξ : Widest Ψ) (A : Caller F Φ α) (pk : F.I → PK) (T : F.I → Glaze.Game.OnKeys.Table F Φ) (known : F.I → Fin G.n → Fin G.n → B32)
/-- A table of the five oracles, with no pad of openings yet. -/
def start (T : Glaze.Game.OnKeys.Table F Φ) : Tabs F Φ | .inl z => T z | .inr _ => none
theorem wired_eq (i : F.I) : Glaze.Game.OnWire.wired (unparted (tracked Ξ A pk T known)) (i, s) = sample (write pk T i s) >>= fun T =>
    Prod.fst <$> (layered Ξ (known i) A (i, s)).serve (inTable s Ψ) (start T, .init, fun _ => none, desk s) := by
  have e1 (B : Asker F Φ (α × Prop)) (x) : unparted B x = (B x).via unpart :=
    congrArg (B x).via (funext fun | .inl _ => rfl | .inr ⟨.inl _, _⟩ => rfl | .inr ⟨.inr _, _⟩ => rfl)
  rw [Glaze.Game.OnWire.wired, e1, tracked]
  refine congrArg (Prog.draw _) (funext fun T => ?_)
  have := congrArg (Functor.map fun r : ((((α × Prop) × Tabs F Φ) × Book Φ) × (Peers G × PadInput G → Option Pad)) × Desk G => r.1.1.1.1)
    (tower s Ψ (layered Ξ (known i) A (i, s)) (start T) .init (fun _ => none) (desk s))
  rw [Functor.map_map] at this
  refine .trans ?_ this
  have l : (fun | .inl z => z.law | .inr _ => Common.unif _ : (z : Ora₆ G ⊕ Peers G × VeilInput G) → PMF (Two (Ora₆.Ans F Φ) (fun _ => Veil) z)) = laws :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have m : (fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret) = merge (F := F) (Φ := Φ) :=
    funext fun | .inl _ => rfl | .inr _ => rfl
  have st : (fun | .inl z => T z | .inr _ => none) = start T := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [← l, ← m, ← st]
  show Prod.fst <$> Prog.serve _ (Prog.via _ (aside _ _)) _ = _
  simp only [aside, Common.serve_map, via_map, Functor.map_map]
  rfl
theorem put_start (T : Glaze.Game.OnKeys.Table F Φ) : put (start T) (fun y => T (.name y)) = start T :=
  funext fun | .inl (.group _) | .inl (.seed _) | .inl (.matrix ..) | .inl (.pair _) | .inl (.name _) | .inr _ => rfl
theorem flat {γ : Type} (K : After F γ) (p i) (T : Glaze.Game.OnKeys.Table F Φ) (k : K.σ) (e : Tab K.V) :
    mean (lawWith (under (ro K.ν) (mid ρ s K)) (Prod.fst <$> (layered Ξ p A (i, s)).serve (inTable s Ψ) (start T, .init, fun _ => none, desk s))
      (((⟨[], [], 0⟩, k), Gadgets.init Φ), e)) (fun r => ind r.1.2) =
    mean (lawWith (under (Glaze.Game.OnKeys.beside Φ.plan) (bottom s ρ K)) (opened s Ξ p A i (start T))
      ((((⟨[], [], 0⟩, k), e), Gadgets.init Φ), .init _, fun y => T (.name y))) fun r => ind r.1.1.2 := by
  have a := lawWith_abs (fun u : (Tabs F Φ × Between Φ) × (((Parties G × K.σ) × Gadgets Φ) × Tab K.V) × (Last G → Option F.W) =>
    ((put u.1.1 u.2.2, u.1.2), u.2.1)) (open_names s Ψ (under (ro K.ν) (mid ρ s K))) (layered Ξ p A (i, s))
    ((start T, .init, fun _ => none, desk s), (((⟨[], [], 0⟩, k), Gadgets.init Φ), e), fun y => T (.name y))
  have b := lawWith_abs (fun u : (((Parties G × K.σ) × Tab K.V) × Gadgets Φ) × Tosses.State Φ.plan × (Last G → Option F.W) =>
    (((u.1.1.1, ({ u.1.2 with toss := u.2.1 } : Gadgets Φ)), u.1.1.2), u.2.2)) (open_tosses s ρ K) (opened s Ξ p A i (start T))
    ((((⟨[], [], 0⟩, k), e), Gadgets.init Φ), .init _, fun y => T (.name y))
  have a' := congrArg (mean · fun r => ind r.1.2) a
  have b' := congrArg (mean · fun r => ind r.1.1.2) b
  simp only [mean_map, put_start] at a' b'
  rw [mean_lawWith_map, mean_lawWith_serve, b', opened, mean_lawWith_serve]
  exact a'.symm
omit [Fintype F.W] [Nonempty F.W] in
theorem one_point {Good : Crs G → Prop} (h : ∀ s, Good s → ∀ (t : Moulin.Engine.Task G) l γ rk ck rk' ck', #t.old ≤ 128 → Tight s t l γ rk ck → Tight s t l γ rk' ck' →
      (∀ j ∈ t.old, rk j = rk' j) ∧ ck = ck') (hs : Good s) (y y' : Last G) (v) (_ : step Φ y = step Φ y') (e : y.1 = y'.1)
    (o : ∀ j ∈ Φ.plan.who (step Φ y), y.2.1 j = y'.2.1 j) (a : fits Φ s y v) (b : fits Φ s y' v) : y = y' := by
  obtain ⟨d, x, rk, ck⟩ := y
  obtain ⟨_, x', rk', ck'⟩ := y'
  cases e
  have w : Φ.plan.who (step Φ (d, x, rk, ck)) = d.1.old := if_pos a.2.2
  obtain ⟨c, rfl⟩ := h s hs _ _ _ _ _ _ _ a.2.2 a.1 b.1
  obtain rfl : x = x' := funext fun j => if m : j ∈ d.1.old then o j (w ▸ m) else (a.2.1 j m).1.trans (b.2.1 j m).1.symm
  obtain rfl : rk = rk' := funext fun j => if m : j ∈ d.1.old then c j m else (a.2.1 j m).2.trans (b.2.1 j m).2.symm
  rfl
omit [Fintype F.W] [Nonempty F.W] in
theorem numbers (r m q h : ℕ) : ((r : ℝ≥0∞) ^ 2 / (2 * (2 ^ 256 : ℕ)) + (4 * m : ℕ) * ((1 * (h + m) : ℕ) + h) / (2 ^ 512 : ℕ) +
    2 * ((1 * q : ℕ) + (4 * m : ℕ) * ((128 : ℕ) + 2)) ^ 2 / (2 ^ 512 : ℕ) + 1 / 2 ^ 93000).toReal = nameLoss r m q h := by
  have n (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
  have f1 : (r : ℝ≥0∞) ^ 2 / (2 * (2 ^ 256 : ℕ)) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (mul_ne_zero two_ne_zero (n _))
  have f2 : ((4 * m : ℕ) : ℝ≥0∞) * ((1 * (h + m) : ℕ) + h) / (2 ^ 512 : ℕ) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (n _)
  have f3 : (2 : ℝ≥0∞) * ((1 * q : ℕ) + (4 * m : ℕ) * ((128 : ℕ) + 2)) ^ 2 / (2 ^ 512 : ℕ) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (n _)
  have f4 : (1 : ℝ≥0∞) / 2 ^ 93000 ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ two_ne_zero)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2⟩, f3⟩) f4, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨f1, f2⟩) f3,
    ENNReal.toReal_add f1 f2, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ← Nat.cast_add, nameLoss]
  rw [show ((1 * q : ℕ) + (4 * m : ℕ) * ((128 : ℕ) + 2) : ℝ≥0∞) = (q + 520 * m : ℕ) by push_cast; ring]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ' (2 : ℝ) 256]
  generalize (2 : ℝ) ^ 512 = a
  generalize (2 : ℝ) ^ 93000 = b
  generalize (2 : ℝ) ^ 256 = c
  push_cast; ring

open Glaze.Game in
theorem names_from (hP : OnKeys.Points) (hU : OnKeys.Unique) (hH : Holds) : OnKeys.Names := by
  intro G α F Φ _ _ Ψ Ξ A ρ K pk T known m q h hG hρ card hm hq hh hT
  obtain ⟨Good, rare, uniq⟩ := hU G
  rw [← numbers]
  refine (Env.pr_eq_mean (Env.random (twiceOnly K).ν) _).trans_le ?_
  refine ENNReal.toReal_mono ?_ ((mean_pure ..).trans_le ?_)
  · have n (k : ℕ) : ((2 ^ k : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (by finiteness) (mul_ne_zero two_ne_zero (n _)),
      ENNReal.div_ne_top (by finiteness) (n _)⟩, ENNReal.div_ne_top (by finiteness) (n _)⟩,
      ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ two_ne_zero)⟩
  show mean (lawWith (ro (twiceOnly K).ν) (From.midGame ρ (twiceOnly K) _) fun _ => none) (fun r : Prop × Tab (twiceOnly K).V => ind r.1) ≤ _
  rw [From.midGame, mean_lawWith_seq, lawWith_constants, mean_map]
  refine (mean_le_add_bad _ (B := fun s => ¬ Good s) (fun _ => mean_ind_le_one _ _) fun s _ hs => ?_).trans (add_le_add (mean_const ..).le rare)
  rw [mean_lawWith_seq]
  refine mean_le _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve, wired_eq, mean_lawWith_sample_seq]
  refine mean_le _ fun T' hT' => ?_
  have e := flat s ρ Ξ A (twiceOnly K) (known y.1.1) y.1.1 T' y.1.2 y.2
  refine le_of_eq_of_le (.trans (mean_congr _ fun r _ => ?_) e) ?_
  · exact (mean_pure ..).trans (congrArg ind (by simp))
  have same (z) : T' (.name z) = T y.1.1 (.name z) := by
    obtain ⟨_, -, hT'⟩ := (PMF.mem_support_bind_iff ..).1 hT'
    obtain ⟨_, -, hT'⟩ := (PMF.mem_support_bind_iff ..).1 hT'
    cases (PMF.mem_support_pure_iff ..).1 hT'
    rfl
  have pts := hP Φ.plan (Last G) F.W _ (step Φ) (·.1) (·.2.1) (fits Φ s)
    ((opened s Ξ (known y.1.1) A y.1.1 (start T')).serve (bottom s ρ (twiceOnly K)) (((⟨[], [], 0⟩, y.1.2), y.2), Gadgets.init Φ))
    (fun z => T' (.name z)) ρ.nb (1 * q) (4 * m) (1 * (h + m)) h (one_point s uniq (not_not.1 hs))
    (calls_all s ρ Ξ _ (twiceOnly K) (o := isHash) (a := 0) (b := 1) (c := 0) (o₁ := isG) (t := true) (n := false) (fun x => by simp)
      (fun x => by simp) (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) nofun (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) nofun
      (by rintro (_ | _ | _ | _) <;> rfl) (fun _ => rfl) ((hq _).of_le (by rintro ((x | _) | _) <;> first | (cases x <;> simp [isG]) | simp)) _ _)
    (calls_all s ρ Ξ _ (twiceOnly K) (o := isStep) (a := 0) (b := 0) (c := 1) (o₁ := isMessage) (t := false) (n := false) (fun x => by simp)
      (fun x => by simp) (fun _ _ _ _ _ _ => rfl) (fun _ => id) nofun (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) nofun
      (by rintro (_ | _ | _ | _) <;> rfl) (fun _ => rfl) ((hm _).of_le (by rintro ((x | _) | _) <;> first | (cases x <;> simp [isMessage]) | simp)) _ _)
    (calls_all s ρ Ξ _ (twiceOnly K) (o := fun _ => false) (a := 0) (b := 0) (c := 0) (o₁ := fun _ => false) (t := false) (n := true) (fun x => by simp)
      (fun x => by simp) (fun _ _ _ _ _ _ => rfl) (fun _ => id) (fun _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (by rintro - (_ | _) <;> rfl) (fun _ => rfl) (fun _ => rfl)
      (((hh _).or (hm _)).of_le (by rintro ((x | _) | _) <;> first | (cases x <;> simp) | simp)) _ _)
    ((Set.encard_le_encard_of_injOn (f := Ora₆.name) (s := {z | T' (.name z) ≠ none}) (t := {z | T y.1.1 z ≠ none})
      (fun z (a : _ ≠ _) b => a ((same z).trans b))
      fun _ _ _ _ e => Ora₆.name.inj e).trans (hT _))
  rw [mean_lawWith_serve] at pts
  refine (mean_mono _ fun r hr => ind_mono ?_).trans (pts.trans_eq ?_)
  · exact Wp.sound (fun u => ((u.1.1.1.1, u.2.1), u.2.2)) (bottom_named s ρ (twiceOnly K))
      (hH G α F Φ Ψ Ξ _ A ρ s _ _ _ hG hρ) r hr
  · rw [card, show Fintype.card Φ.plan.Rnd = 2 ^ 512 from card_piece]

end MoulinUnaided.EngineWire.PoolNames
