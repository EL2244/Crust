import MoulinUnaided.Proof.Box.WitScript
open Common Moulin
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games
variable {G : Setup} {α ι κ : Type} [Fintype ι] [Fintype κ]

theorem ends_trits (ι : Type) [Fintype ι] : Ends (trits ι) := ⟨1, by
  show (∀ i, _ ≠ 0) ∧ True
  exact ⟨fun _ => by simp, trivial⟩⟩
theorem ends_bits (ι : Type) [Fintype ι] : Ends (bits ι) := (can_bits ι).ends
theorem ends_rows (tie mask : κ → ι → Fp) : Ends (rows tie mask) := ⟨0, trivial⟩
theorem ends_ties (v : κ → ι → Fp) : Ends (ties v) := ⟨0, trivial⟩
theorem ends_tied (v : κ → ι → Fp) : Ends (tied v) := (ends_ties v).bind fun _ => ends_rows _ _
theorem ends_untied (κ ι : Type) [Fintype κ] [Fintype ι] : Ends (untied κ ι) := (ends_fresh _).bind fun _ => ends_rows _ _
theorem ends_tiedBeside (v : κ → ι → Fp) (a : κ → Fin 3 → Fp) : Ends (tiedBeside v a) :=
  (ends_ties v).bind fun _ => ends_rows _ _
theorem ends_tags (tk : Fin 3 → Fp) (v : KeyVec Fp) : Ends (tags tk v) := trivial
theorem ends_pairing (a b : Fp) (x y : Proof.Both Fp) : Ends (pairing a b x y) := trivial
theorem ends_moving (base : Vec 5 Fp) : Ends (conversion base) := (ends_fresh _).bind fun _ =>
  (ends_tiedBeside _ _).bind fun _ => (ends_untied _ _).bind fun _ => trivial
theorem ends_tellOne (x : Fp) : Ends (tellOne x) := trivial
attribute [local irreducible] Num.less tellOne in
theorem ends_atMost (x : Num 22 Fp) (v : Fp) (cap : ℕ) : Ends (x.atMost v cap) :=
  (ends_tellOne _).bind fun _ => (ends_less _ _).bind fun _ => (ends_less _ _).bind fun _ => trivial
theorem said_zero (g : Toss) : said g (0 : Place → Fp) = 0 := funext fun l => by simp [said]
theorem can_dealing (t : ℕ) (g : Toss) : Can (fun d => d.Y = 0 ∧ d.point = 0) (dealing G t g (0 : Auth Fp)) := by
  refine (can_fresh 0).bind fun _ e => (can_fresh 0).bind fun _ e' => ?_
  subst e e'
  have z (o : Option (Party G)) : (fun p : Place => p.elim (0 : Auth Fp) (0 : Fin 6 → Fp) +
      ∑ e : Fin (t - 1), node Fp o ^ (e.val + 1) • (0 : Fin (t - 1) × Place → Fp) (e, p)) = 0 :=
    funext fun p => by cases p <;> simp
  exact ⟨(congrArg (said g) (z none)).trans (said_zero g), funext z⟩

attribute [local irreducible] trits signs bits Num.less num candidate pairing tied Num.hot untied covering conversion dealing tags
  Num.atMost each mul fresh open' loading
theorem can_making (ρ : ℕ) (g : Toss) : Can (fun o => o.deal.Y = 0 ∧ o.deal.point = 0) (keygen G ρ g) := by
  unfold keygen
  refine (can_fresh 0).bind fun _ e => (e ▸ can_dealing _ g).bind fun _ h => (ends_trits _).bind fun _ =>
    (ends_moving _).bind fun _ => (ends_pairing ..).bind fun _ => (ends_fresh _).bind fun _ => (ends_tags _ _).bind fun _ =>
    (can_each (Q := fun _ x => Option.isSome x) fun _ => can_candidate).bind fun cs hc => ⟨?_, (ends_mul _ _).bind fun _ =>
    (ends_atMost ..).bind fun _ => (ends_atMost ..).bind fun _ => (ends_tied _).bind fun _ => (ends_bits _).bind fun _ =>
    (ends_tied _).bind fun _ => (ends_tell _).bind fun _ => h⟩
  obtain ⟨a, h0⟩ := Option.isSome_iff_exists.1 (hc 0)
  obtain ⟨b, h1⟩ := Option.isSome_iff_exists.1 (hc 1)
  rw [List.ofFn_succ, List.ofFn_succ, h0, Fin.succ_zero_eq_one, h1, List.reduceOption_cons_of_some,
    List.reduceOption_cons_of_some]
  exact Nat.le_add_left 2 _
end MoulinUnaided.Box.Wit
