import LowerBounds.Trapdoor.Middle.Main
/-! # The premises can be met, and one of them is needed

In `Whole` the middle statement is the child's whole proof. All premises of the bound hold with loss 4 and no error, and
the statement has twice as many values as the salt, so the bound is tight up to five bits. In `Apart` the verifier takes
no invented child, every other premise holds, and the bound fails. `Blind` meets the premises of part (a). The signature scheme is a toy: the premises ask only
that the forgers of the statement fail, and these never forge. -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle.Witness
open Classical Function Common
open scoped ENNReal

/-- The signature is the bit `true`. -/
abbrev toy : Scheme := ⟨Unit, Unit, Bool, .ret ((), ()), fun _ _ => .ret (some true), fun _ _ s => .ret (s = true)⟩
theorem toy_verify (m : Bytes) (s : Bool) : distr (toy.verify () m s) True = ind (s = true) := by
  rw [true_eq_ex, distr_ret', ex_pure]
theorem toy_valid (m : Bytes) (s : Bool) : Valid toy () m s ↔ s = true := by
  rw [Valid, toy_verify]; cases s <;> simp [ind]
theorem toy_signs : Signs toy 0 := fun _ _ m => by
  rw [distr_ret']
  exact ⟨by simp [PMF.pure_apply], fun s hs => (toy_valid m s).2 (by simpa using hs)⟩
abbrev Salt (n : ℕ) := Fin n → Fin 256
/-- An inner argument that accepts nothing, for a statement that is false. -/
abbrev never (n : ℕ) : Arg Unit := ⟨Unit, PMF.pure (), Salt n × Bool, fun _ _ _ => False⟩
def room (n : ℕ) : Room toy Unit (never n).Pf (Salt n) where
  split := id
  join r s := (r, s)
  fits _ _ _ _ _ := rfl
  enc t := List.ofFn t.2
  enc_injective := fun _ _ h => Prod.ext rfl (List.ofFn_injective h)
theorem distr_serve {α β σ : Type} (h : (x : Empty) → σ → Prog Empty (fun _ => Unit) (Unit × σ))
    (p : Prog Empty (fun _ => Unit) α) (s : σ) (f : α → β) :
    distr ((p.serve h s).bind fun r => .ret (f r.1)) = (distr p).map f := by
  induction p with
  | ret a => exact (distr_ret' _).trans (by rw [distr_ret', PMF.pure_map])
  | draw q k ih =>
    refine (distr_draw' q fun b => ((k b).serve h s).bind fun r => .ret (f r.1)).trans ?_
    rw [distr_draw', PMF.map_bind]; exact congrArg (PMF.bind q) (funext ih)
  | ask x => exact x.elim

namespace Whole
variable (n : ℕ)
abbrev M := Salt n × Bool
/-- A middle argument whose verifier checks the child itself. -/
abbrev checks : Arg (Mid ((never n).changed (room n)) Unit (M n)) :=
  ⟨Unit, PMF.pure (), Bool, fun _ z _ => ((never n).changed (room n)).accepts z.1 () z.2.2⟩
def room₂ : Room toy (Mid ((never n).changed (room n)) Unit (M n)) (checks n).Pf Unit where
  split s := ((), s)
  join _ s := s
  fits _ _ _ _ _ := rfl
  enc t := (if t.1.2.2.2 then 1 else 0) :: List.ofFn t.1.2.2.1
  enc_injective := by
    rintro ⟨⟨⟨_, _⟩, _, r, b⟩, _⟩ ⟨⟨⟨_, _⟩, _, r', b'⟩, _⟩ h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    obtain rfl : r = r' := List.ofFn_injective h2
    obtain rfl : b = b' := by cases b <;> cases b' <;> simp_all
    rfl
abbrev S : Layers ((never n).changed (room n)) ((checks n).changed (room₂ n)) where
  Q := Empty
  A _ := Unit
  oracle := Env.closed
  setup _ _ := .ret ()
  invent _ := ()
  mid _ _ _ π := PMF.pure π
  Rel _ _ _ π s := s = π
  mid_rel _ _ _ _ _ h := by simpa using h
  Out := M n × Bool
  outer _ z π := .ret (z.2.2, π)
  verify p₁ p₂ pp o := .ret (∃ c, o = some c ∧ ((checks n).changed (room₂ n)).accepts p₂ (p₁, pp, c.1) c.2)
/-- What the reductions read from the attacker's output. -/
def read (o : Option (M n × Bool)) : M n × Bool := o.getD ((fun _ => 0, false), false)
abbrev D₁ : Reduction (S n) Empty (fun _ => Unit) (Unit × (never n).Pf) :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ o => .ret ((), (read n o).1)⟩
abbrev D₂ : Reduction (S n) Empty (fun _ => Unit) (Mid ((never n).changed (room n)) Unit (M n) × (checks n).Pf) :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ o => .ret ((((), ()), (), (read n o).1), (read n o).2)⟩
theorem play₁ (B : (S n).Attacker) (p₁ p₂) :
    distr ((D₁ n).play B p₁ p₂) = (distr (B p₁ p₂ ())).map fun o => ((), (read n o).1) :=
  distr_serve (D₁ n).answer (B p₁ p₂ ()) () fun o => ((), (read n o).1)
theorem play₂ (B : (S n).Attacker) (p₁ p₂) : distr ((D₂ n).play B p₁ p₂) =
    (distr (B p₁ p₂ ())).map fun o => ((((), ()), (), (read n o).1), (read n o).2) :=
  distr_serve (D₂ n).answer (B p₁ p₂ ()) () fun o => ((((), ()), (), (read n o).1), (read n o).2)

theorem takes : (S n).Takes 0 := by
  intro p₁ p₂ o _ r _ π s π₂ _ _ h
  have : ((lawWith (S n).oracle.answer ((S n).send p₁ p₂ r.1 (some (s, π₂)) >>= (S n).verify p₁ p₂ r.1) r.2).map
      Prod.fst) = PMF.pure (∃ c, some (s, π₂) = some c ∧ ((checks n).changed (room₂ n)).accepts p₂ (p₁, r.1, c.1) c.2) :=
    PMF.pure_map _ _
  rw [this, true_eq_ex, ex_pure, ind_true ⟨_, rfl, h⟩]; simp

theorem proves : Proves (ι := Empty) (fun _ => False) (D₁ n) (D₂ n) (fun i => i.elim) (fun i => i.elim) 0 4 := by
  intro B _ hB
  have key : (S n).forges B ≤ innerWin (D₁ n) (fun _ => False) B + middleWin (D₂ n) B := by
    rw [forges_eq, innerWin, middleWin, snd_eq, snd_eq]
    refine toReal_le_add ?_ (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
      (ex_le_one _ fun _ => ex_le_one _ fun _ => ind_le_one _)
    have e : ∀ p₁ p₂ (o : Unit), acc (S n) p₁ p₂ () (B p₁ p₂ ()) o = ex (distr (B p₁ p₂ ())) fun o =>
        ind (∃ c, o = some c ∧ ((checks n).changed (room₂ n)).accepts p₂ (p₁, (), c.1) c.2) := fun p₁ p₂ o => by
      refine (congrArg (· True) ((distr_fst _).symm.trans (distr_bind' (B p₁ p₂ ()) _))).trans ?_
      rw [true_eq_ex, ex_bind]; exact congrArg (ex _) (funext fun o => by rw [distr_ret', ex_pure])
    refine le_of_eq_of_le (ex_pure () _) ?_
    simp only [ex_bind, ex_map, ex_pure, distr_ret']
    rw [play₁ n B ((), ()) ((), ()), play₂ n B ((), ()) ((), ()), ex_map, ex_map]
    refine le_of_eq_of_le ((ex_pure ((), ()) _).trans (e _ _ _)) (le_of_le_of_eq (ex_mono _ fun o => ?_) (ex_add _ _ _))
    by_cases h : ∃ c, o = some c ∧ ((checks n).changed (room₂ n)).accepts ((), ()) (((), ()), (), c.1) c.2
    · obtain ⟨c, rfl, h⟩ := h
      refine (ind_le_one _).trans ?_
      by_cases h1 : ((never n).changed (room n)).accepts ((), ()) () c.1
      · exact le_add_right (ind_true ⟨h1, not_false⟩).ge
      · exact le_add_left (ind_true ⟨h, fun ⟨_, _, h2, e⟩ => h1 ((show c.1 = _ from e) ▸ h2)⟩).ge
    · exact (ind_false h).le.trans zero_le
  by_contra hn
  simp only [not_or, not_le] at hn
  linarith [hn.1, hn.2.1]

theorem hard : Hard (ι := Empty) (fun _ => False) (D₁ n) (D₂ n) (fun i => i.elim) (fun i => i.elim) 4 := by
  have rest₁ : ∀ st p₁ p₂ pp c, distr ((D₁ n).rest st ((S n).send p₁ p₂ pp (some c))) = PMF.pure ((), c.1) :=
    fun _ _ _ _ _ => distr_ret' _
  have rest₂ : ∀ st p₁ p₂ pp c, distr ((D₂ n).rest st ((S n).send p₁ p₂ pp (some c))) =
      PMF.pure ((((), ()), (), c.1), c.2) := fun _ _ _ _ _ => distr_ret' _
  have a1 : (never n).snd (fun _ => False) (B₁ (D₁ n)) = 0 := by rw [snd_eq]; simp [ind, ex_const]
  have a3 : (checks n).snd (S n).True₂ (B₃ (D₂ n)) = 0 := by
    rw [snd_eq]
    have : ∀ t : Mid ((never n).changed (room n)) Unit (M n) × Bool,
        ind ((checks n).accepts () t.1 t.2 ∧ ¬ (S n).True₂ t.1) = 0 := fun t => ind_false fun h => h.2 ⟨(), _, h.1, rfl⟩
    simp only [this, ex_const, ENNReal.toReal_zero]
  have a2 : toy.euf Env.closed (B₂ (D₁ n)) = 0 := by
    rw [B₂, euf_oneRequest]
    simp only [ex_bind, ex_map, ex_pure, distr_ret', above, signed, paired, Option.bind_some, Option.map_some, rest₁]
    simp [ind, Room.spell, room, ex_const]
  have a4 : toy.euf Env.closed (B₄ (D₂ n)) = 0 := by
    rw [B₄, euf_oneRequest]
    simp only [ex_bind, ex_map, ex_pure, distr_ret', below, above, paired, Option.bind_some, Option.map_some, rest₂]
    simp [ind, Room.spell, room₂, ex_const]
  exact ⟨by rw [a1, a2]; norm_num, by rw [a3, a4]; norm_num, fun i => i.elim⟩

/-- All premises hold, and the bound asks for `256^n / 8 - 1` values where the statement has `2 · 256^n`. -/
theorem meets : (Fintype.card (Salt n) : ℝ) ≤ 2 * 4 * (Fintype.card (M n) + 1) ∧
    Fintype.card (M n) = 2 * Fintype.card (Salt n) :=
  ⟨bound _ _ _ _ (S n) _ _ _ _ _ 0 0 0 4 toy_signs (takes n) le_rfl (by norm_num) (by norm_num) (fun _ _ _ => trivial)
    (proves n) (hard n),
    by simp [mul_comm]⟩
end Whole

namespace Apart
abbrev none₂ : Arg (Mid ((never 1).changed (room 1)) Unit Unit) := ⟨Unit, PMF.pure (), Bool, fun _ _ _ => False⟩
def room₂ : Room toy (Mid ((never 1).changed (room 1)) Unit Unit) none₂.Pf Unit :=
  ⟨fun s => ((), s), fun _ s => s, fun _ _ _ _ _ => rfl, fun _ => [], fun ⟨⟨⟨_, _⟩, _, _⟩, _⟩ ⟨⟨⟨_, _⟩, _, _⟩, _⟩ _ => rfl⟩
/-- The verifier asks for more than the layers below give, so it takes no invented child. -/
abbrev S : Layers ((never 1).changed (room 1)) (none₂.changed room₂) :=
  ⟨Empty, fun _ => Unit, Env.closed, fun _ _ => .ret (), fun _ => (), fun _ _ _ _ => PMF.pure (), fun _ _ _ _ _ => True,
    fun _ _ _ _ _ _ => trivial, Unit, fun _ _ _ => .ret (), fun _ _ _ _ => .ret False⟩
abbrev D₁ : Reduction S Empty (fun _ => Unit) (Unit × (never 1).Pf) :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ _ => .ret ((), (fun _ => 0, false))⟩
abbrev D₂ : Reduction S Empty (fun _ => Unit) (Mid ((never 1).changed (room 1)) Unit Unit × none₂.Pf) :=
  ⟨Unit, fun _ _ => .ret ((), ()), fun x => x.elim, fun _ _ => .ret ((((), ()), (), ()), false)⟩

/-- Without `Layers.Takes` every other premise holds and the bound fails. -/
theorem fails : Signs toy 0 ∧ Proves (ι := Empty) (fun _ => False) D₁ D₂ (fun i => i.elim) (fun i => i.elim) 0 4 ∧
    Hard (ι := Empty) (fun _ => False) D₁ D₂ (fun i => i.elim) (fun i => i.elim) 4 ∧
    ¬ (Fintype.card (Salt 1) : ℝ) ≤ 2 * 4 * (Fintype.card Unit + 1) := by
  refine ⟨toy_signs, fun B _ hB => ?_, ⟨?_, ?_, fun i => i.elim⟩, by simp; norm_num⟩
  · have e : ∀ p₁ p₂ pp a (o : Unit), acc S p₁ p₂ pp a o = 0 := fun p₁ p₂ pp a o => by
      refine (congrArg (· True) ((distr_fst _).symm.trans (distr_bind' a _))).trans ?_
      rw [true_eq_ex, ex_bind]; simp [distr_ret', ex_pure, ind, ex_const]
    have e' : acc S = fun _ _ _ _ _ => 0 := by funext p₁ p₂ pp a o; exact e p₁ p₂ pp a o
    rw [forges_eq, e'] at hB
    simp only [ex_const, ENNReal.toReal_zero] at hB
    norm_num at hB
  · have r : ∀ st a, distr (D₁.rest st a) = (distr a).map fun _ => ((), (fun _ => 0, false)) :=
      fun st a => distr_serve D₁.answer a st fun _ => ((), (fun _ => 0, false))
    rw [snd_eq, B₂, euf_oneRequest]
    simp only [ex_bind, ex_map, r]
    simp [ind, Room.spell, room, distr_ret', ex_const]
  · have r : ∀ st a, distr (D₂.rest st a) = (distr a).map fun _ => ((((), ()), (), ()), false) :=
      fun st a => distr_serve D₂.answer a st fun _ => ((((), ()), (), ()), false)
    rw [snd_eq, B₄, euf_oneRequest]
    simp only [ex_bind, ex_map, r]
    simp [ind, Room.spell, room₂, distr_ret', ex_const]
end Apart

namespace Blind
/-- A middle relation that reads no proof, under a verifier that checks the middle proof. -/
abbrev S : Layers ((never 1).changed (room 1)) (arithmetic ((never 1).changed (room 1)) fun (_ : Unit) _ (s : Bool) => s = true) :=
  ⟨Empty, fun _ => Unit, Env.closed, fun _ _ => .ret (), fun _ => (), fun _ _ _ _ => PMF.pure true, fun _ _ _ _ s => s = true,
    fun _ _ _ _ _ h => by simpa using h, Bool, fun _ z _ => .ret z.2.2, fun _ _ _ o => .ret (o = some true)⟩
theorem takes : S.Takes 0 := by
  intro p₁ p₂ o _ r _ π s π₂ _ _ h
  have : ((lawWith S.oracle.answer (S.send p₁ p₂ r.1 (some (s, π₂)) >>= S.verify p₁ p₂ r.1) r.2).map Prod.fst) =
      PMF.pure (some s = some true) := PMF.pure_map _ _
  rw [this, true_eq_ex, ex_pure, ind_true (congrArg some h)]; simp
/-- The premises of part (a) hold with no error, so the attacker with no secret forges with certainty. -/
theorem forged : 1 - 0 ≤ S.forges (fun p₁ p₂ pp => do
    let s ← sample (PMF.pure true)
    S.send p₁ p₂ pp (some (s, S.invent pp))) :=
  (free _ _ _ S (fun _ _ => PMF.pure true) 0 0 toy_signs (by norm_num) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => Iff.rfl)
    takes le_rfl).2.2.2
end Blind

end LowerBounds.Trapdoor.Middle.Witness
