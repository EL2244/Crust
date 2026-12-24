import AllLive.Proof.Sessions.HideFit
import Common.OracleGames.Proof.Chains
/-! # Seeds are drawn when they are shown: the step -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple Merge
open scoped ENNReal
variable {G : Setting} {α : Type}
namespace Hide
theorem calls_route (c : BoxCall G ⊕ Low G → Bool) (z : Low G) : Law.Calls c (route z) 1 := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  all_goals exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem calls_routed (c : BoxCall G ⊕ Low G → Bool) {p : L G α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c (p.via route) n := by
  simpa using calls_via (k := 1) h (calls_route c)
theorem sealing_few (c : BoxCall G ⊕ Low G → Bool) : (sealing (G := G)).Few c where
  h b w x := calls_routed c (by
    cases x with
    | expandA rho => exact calls_ite trivial ⟨one_le_two, fun _ => trivial⟩
    | _ => exact ⟨one_le_two, fun _ => trivial⟩)
  f y := calls_routed c (calls_one _)
  close b g i n := calls_le (m := 1) (calls_routed c (quiet_nonces b g i n 0))
    (fun _ => calls_elim trivial fun _ => calls_map _ (calls_one _)) (by omega)
  shown a := calls_map _ (Law.calls_mono (calls_one _) (by omega))
  test b g i a lb := Law.calls_mono (calls_routed c (quiet_test b g i a lb)) (Nat.zero_le _)
  mask b i s lb k v K := calls_routed c (calls_map _ (by
    simpa using calls_each (n := 1) fun j : G.Party => calls_ite (b := j ≠ i ∧ j ∉ G.C) (p := pairMask false b i j lb k)
      (calls_one (Low.mk _ _ lb k)) (calls_pure 0)))
theorem profile (ρ : PMF (Start G.r)) : (toSeal ρ).Profile isOra (· matches .ask _) (max · 1) := by
  rintro ((y | x) | x) s o
  · exact ⟨sealing.f y, rfl, fun k => weigh_side _ (le_max_right ..)⟩
  · refine ⟨sealing.h s.1 s.2.2.written x, rfl, fun k => ?_⟩
    cases x with
    | expandA rho =>
      show Weigh _ _ ((if rho = s.1.k.a.1 then pure s.1.k.a.2 else call (Low.s (.expandA rho)) : L G _).via route) _
      split
      · trivial
      · exact weigh_side _ (le_max_right ..)
    | commit gid j sd => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    | commitPad gid j sd i => exact ⟨rfl, le_max_left .., fun _ => trivial⟩
    | _ => exact weigh_side _ (le_max_right ..)
  · cases o
theorem no_look {Q₀ Z : Type} {R₀ : Q₀ → Type} {c : Q₀ → Bool} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    {p : Prog (Q₀ ⊕ Z) (Two R₀ V) α} (h : Law.Calls (onBelow c) p 0) (T) : Law.Calls c (p.serve (keeps ν) T) 0 := by
  induction p generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => Law.calls_mono (ih r (Law.calls_mono (h.2 r) (Nat.sub_le ..)) T) (Nat.zero_le _)⟩
    · show Law.Calls c ((keeps ν (.inr z) T).bind _) 0
      simp only [keeps]
      split
      · exact ih _ (h.2 _) T
      · exact fun v _ => ih v (h.2 v) _
/-- Messages to the box, and cells. -/
abbrev Sent (G : Setting) : PadGame.Msg (Stem G) ⊕ Low G → Type := Two (PadGame.Msg.Reply Seed (Cell G)) Low.Ans
def sends : (x : PadGame.Msg (Stem G) ⊕ Low G) → Prog _ (Over G) (Sent G x) | .inl c => toBox (.send c) | .inr z => route z
theorem never_looks (ρ) (A : Adversary G) : Law.Calls (onBelow (· matches .look _)) (wholeRun sealing ρ false A) 0 := by
  have e : sealing (G := G) = (sealed (R := Sent G) (fun z => call (Sum.inr z)) fun c => call (Sum.inl c)).via sends := by
    rw [sealed_via]; simp only [Common.via_call]; rfl
  rw [e, ← wholeRun_via]
  generalize wholeRun _ ρ false A = p
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    refine calls_add (p := sends x) (m := 0) ?_ ih
    rcases x with c | x | _ | _ | _ | _ | _ | _ | _
    · exact ⟨le_rfl, fun _ => trivial⟩
    · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
theorem card_seed : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow]; rfl
end Hide
open Hide in
theorem seals : Seals := by
  intro G A _ _ v M hv hM ρ μ
  have few := sealing_few (G := G) (onBelow (· matches .ask _))
  have own : (toSeal ρ).Own isOra (onBelow (· matches .ask _)) A (mine G M) :=
    (owns _ _ _ _ _ _ _ _ (toSeal ρ) isOra _ A M hM).1 (fun _ => True) _ ⟨fun _ => Law.calls_iff.1 (calls_begin ρ), by
      rintro (z | x) s o -
      · cases o rfl
      · exact Law.calls_iff.1 (calls_reply few x s), fun a s _ => calls_final few false a s⟩
  have pass := (passes _ _ _ _ _ _ _ _ (toSeal ρ) isOra _ _ (profile ρ)).1
    ⟨(⟨⟨(0, 0), 0, false⟩, eks 0, 0⟩, ⟨false, none, fun _ => none, [], []⟩, .empty)⟩ A v _ own hv
  have look : Law.Calls (· matches .look _) ((toSeal ρ).run A ()) 0 := Law.calls_map.2 (no_look _ (never_looks ρ A) _)
  have res := hides _ _ _ _ ((toSeal ρ).run A) (v.under (max · 1) (mine G M)) 0 μ (by positivity)
    (by refine cast (congrArg (Gains.Bounds _ · _) ?_) pass; funext x; cases x <;> rfl)
    (calls_sub (fun x h => by cases x <;> first | rfl | cases h) look)
  obtain ⟨Z, V, C, out, ok, hid, e1, e2⟩ := PadGame.carry (Stem G) Seed (Cell G) (fun _ => unif _) G.qc ((toSeal ρ).run A ())
  rw [card_seed] at hid e1
  have near := res Z V C out ok hid
  simp only [Gains.under, max_self, one_mul, zero_add] at near
  refine ⟨_, ENNReal.toReal_nonneg, le_trans ?_ (e1.trans (le_of_eq ?_)), chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (e2.trans ?_) _) le_rfl near⟩
  · rw [chance_merged, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => by split <;> simp) ?_
    have := wholeRun_le fits_first (t := fun _ => none) (t' := (.empty, fun _ => none, fun _ => none))
      (fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, le_rfl, fun _ h => h.elim⟩) ρ false A
    refine this (fun r => indB r.1) _ (fun _ _ d => d.elim) fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]
  · rw [show (2 : ℝ) * 2 ^ 384 = 2 ^ 385 from (pow_succ' 2 384).symm]; rfl
  · rw [chance_merged, seal_chance]
    refine ENNReal.toReal_mono (avg_ne_top _ fun _ => indB_le_one _) ?_
    have := wholeRun_le fits_second (t' := fun _ => none) (t := (.empty, fun _ => none, fun _ => none))
      (fun _ => ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ => rfl, le_rfl, fun _ h => h.elim⟩) ρ false A
    refine this _ (fun r => indB r.1) (fun _ _ d => d.elim) fun a _ a' _ e => ?_
    subst e; cases a' <;> simp [indB]
end AllLive.Proof
