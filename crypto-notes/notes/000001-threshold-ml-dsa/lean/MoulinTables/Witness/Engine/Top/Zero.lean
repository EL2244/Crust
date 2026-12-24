import MoulinTables.Witness.Engine.Top.Join
import MoulinTables.Witness.Engine.Honest.MailSigns

/-! # Points of a zero nonce -/
noncomputable section
namespace MoulinTables.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
open _root_.MoulinTables.Run.Frame Over Honest
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {X : F.Rules ∅ C'} {write : ℕ → (F.setting ∅ C').Msg → F.Str} {lead : p.Party}
  {back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V} {key : Key}

theorem map_points {R R' : Type} [CommRing R] [CommRing R'] {π : Points p.Party R} {π' : Points p.Party R'} (φ : R →+* R')
    (h : ∀ j, φ (π.x j) = π'.x j) {s s'} (z : π.Slot s) (hs : φ s = s') {y v} (sh : π.Shares s Set.univ p.f y v) (nil : φ v = 0) (j) :
    φ (y j) = π'.fill s' C'.1 0 (fun l => φ (y l)) j := by
  have e := (Proof.fills _ _ π _ z C'.1 v y).2.2 Set.univ (Set.subset_univ _) (by rw [C'.2]; exact sh) j trivial
  rw [e, fill_add, map_add, map_fill φ h z hs, map_fill' φ h z hs, nil, ← fill_add]

/-- After a batch on streams with a zero nonce, the points of the nonce lie on polynomials with the value 0, in the first slot. -/
theorem zeroed (ok : F.Ok) {υ d hid rid} {a : F.Index} (ha : a.val = 0) (hr : F.name rid a = 0) (sl : F.nonceSlot 0 = default) {s : F.Home}
    (m : Mailed (truePlan X write lead back key υ d) key hid rid a s) (zero : nonceX ((hid.mix (table F C' υ)).src rid) a = 0) :
    Zeroed C'.1 s.mine ∧ ∀ j ∈ p.preparers, (s.mine j).nonceSlot 0 = default := by
  obtain ⟨-, e₀, out, -, -, ⟨-, -, g', y, sh, ou⟩, mine, -⟩ := m
  let q := truePlan X write lead back key υ d
  let h := q.hand ((hid.mix q.known).src rid)
  have card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by rw [ok.seeds, Fintype.card_finset_len, Fintype.card_fin]
  have one : a.val < 1 := by omega
  have sa : F.nonceSlot a = default := ha ▸ sl
  have fair : Fair key.2 h := fun _ => rfl
  obtain ⟨x₁, x₂, -⟩ := (valuesOut p F ∅ C' (X.layout (order fun _ => d)) (order fun _ => d) key.2 h (fun _ => ()) (q.prog.inView e₀) q.prog.depth ok card
    (fun _ => fair) le_rfl a).1 one
  have ex : ∃ b, (0 : Name) = F.name rid b := ⟨a, hr.symm⟩
  have ch : ex.choose = a := Fin.ext ((Nat.eq_zero_of_add_eq_zero_left ex.choose_spec.symm).trans ha.symm)
  have pt (j) (hj : j ∈ p.preparers) (k w u) (hu : q.prog.out k w = some u) : (((out j).held k w).map (·.point)).getD 0 = y k w j := by
    rw [Option.some.inj (ou j ⟨hj, notMem_empty _⟩)]
    dsimp only
    erw [hu]; rfl
  have o₁ (i) : q.prog.out (.ring 16) (a, .inl i) = some ⟨nonceWire a 16 1 (.inl i), none, ∅⟩ := if_pos ⟨one, rfl⟩
  have o₂ (i) : q.prog.out (.ring 15) (a, .inr i) = some ⟨nonceWire a 15 1 (.inr i), none, ∅⟩ := if_pos ⟨one, rfl⟩
  refine ⟨⟨fun i l => F.down₁ (y (.ring 16) (a, .inl i) l), fun i l => F.down₂ (y (.ring 15) (a, .inr i) l), fun j hj => ?_⟩, fun j hj => ?_⟩ <;>
    simp only [mine j hj, learn, dif_pos ex, ch]
  · refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · rw [pt j hj _ _ _ (o₁ i)]
      exact map_points F.down₁ ok.down₁.1 (F.words.isSlot _) ((ok.down₁.2.1 _).trans (congrArg _ sa)) (sh _ _ _ (o₁ i))
        ((x₁ i).trans ((congrArg (fun x : Pair => (x.1 i : F.R.R₁)) zero).trans Int.cast_zero)) j
    · rw [pt j hj _ _ _ (o₂ i)]
      exact map_points F.down₂ ok.down₂.1 (F.words.isSlot _) ((ok.down₂.2.1 _).trans (congrArg _ sa)) (sh _ _ _ (o₂ i))
        ((x₂ i).trans ((congrArg (fun x : Pair => (x.2 i : F.R.R₂)) zero).trans Int.cast_zero)) j
  · exact sa

theorem sum_zero {A B : Type} [CommRing A] [AddCommGroup B] (π : Points p.Party A) {s : A} (z : π.Slot s) (pr : A →+ B) (k : A) {D O : Finset p.Party}
    (n : #D < #O) (y : p.Party → A) : ∑ j ∈ O, pr (π.weight s O j * k * π.fill s D 0 y j) = 0 := by
  have e := (Points.shares_fill z Set.univ D 0 y).interpolate (P := O) (Set.subset_univ _) n
  rw [← map_sum, show ∑ j ∈ O, π.weight s O j * k * π.fill s D 0 y j = k * ∑ j ∈ O, π.weight s O j * π.fill s D 0 y j by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, e, mul_zero, map_zero]
/-- Then the shares of each place sum to zero over its panel. -/
theorem shares_zero {ε : ℝ} (hp : p.Ok) (hR : F.R.Ok ε) (ok : F.Ok) {m : p.Party → Mine F.R} (z : Zeroed C'.1 m)
    (sl : ∀ j ∈ p.preparers, (m j).nonceSlot 0 = default) :
    ∃ (a₁ : p.Party → Fin (5 * 256) → ZMod (2 ^ 17)) (a₂ : p.Party → Fin (6 * 256) → ZMod (2 ^ (17 - 1))),
      (∀ j, (m j).shares j 0 = (fun i => some (a₁ j i).val, fun i => some (a₂ j i).val)) ∧
      (∀ i, (p.wide 0 i).Nonempty ∧ ∑ j ∈ p.wide 0 i, a₁ j i = 0) ∧ ∀ i, (p.narrow 0 i).Nonempty ∧ ∑ j ∈ p.narrow 0 i, a₂ j i = 0 := by
  obtain ⟨y₁, y₂, z⟩ := z
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  have c₁ (i) : #C'.1 < #(p.wide 0 i) := by rw [C'.2, (hp.panels 0).1]; omega
  have c₂ (i) : #C'.1 < #(p.narrow 0 i) := by rw [C'.2, (hp.panels 0).2]; omega
  refine ⟨fun j i => F.R.pr₁ (F.R.pts₁.weight (F.R.slot₁ ((m j).nonceSlot 0)) (p.wide 0 i) j * Row.three.k₁ * (m j).x₁ 0 i),
    fun j i => F.R.pr₂ (F.R.pts₂.weight (F.R.slot₂ ((m j).nonceSlot 0)) (p.narrow 0 i) j * Row.three.k₂ * (m j).x₂ 0 i), fun _ => rfl,
    fun i => ⟨card_pos.1 ((Nat.zero_le _).trans_lt (c₁ i)), ?_⟩, fun i => ⟨card_pos.1 ((Nat.zero_le _).trans_lt (c₂ i)), ?_⟩⟩
  · refine (sum_congr rfl fun j hj => ?_).trans (sum_zero _ (hR.slots default).2.1 F.R.pr₁ Row.three.k₁ (c₁ i) (y₁ i))
    have hj := (ok.panels 0).1 i hj
    beta_reduce
    rw [sl j hj, (z j hj).1]
  · refine (sum_congr rfl fun j hj => ?_).trans (sum_zero _ (hR.slots default).2.2 F.R.pr₂ Row.three.k₂ (c₂ i) (y₂ i))
    have hj := (ok.panels 0).2 i hj
    beta_reduce
    rw [sl j hj, (z j hj).2]
theorem zeroSums : ZeroSums := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hR ok ha hr sl m zero =>
  let ⟨z, s⟩ := zeroed ok ha hr sl m zero
  let ⟨a₁, a₂, e, x, y⟩ := shares_zero hp hR ok z s
  ⟨a₁, a₂, e, fun i => (x i).2, fun i => (y i).2⟩

end MoulinTables.Run.Top
