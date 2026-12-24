import Pingo.Game.Inner.Masking.Kappa

/-! # Pingo: the price of the masked entries of a proof -/
noncomputable section
namespace Pingo.Game.Masking
open Classical Finset Function Real
open Common Common.Threshold Relation
open Coin (Row rows Score)
open scoped ENNReal
variable {Γ : Family}
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {a : ℝ}

/-- The centre of a half, which stage 12 adds back. -/
def centreOf (kn : Fin 13 → ℤ) : Later → ℤ
  | .half m => kn m / 2
  | _ => 0
/-- The masked values, from the values `y` without the centres of the halves. -/
def sentOf (κ : Fin 128 → ℤ) (kn : Fin 13 → ℤ) (y : Entry → ℤ) : Sent :=
  ⟨κ, fun e => y (.inl e), fun e => y (.inr e) + centreOf kn e⟩
/-- The answer to the call prove. -/
def told (ρ : Row) (salt : Salt) (v : Sent) : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) :=
  if v.Lengths ρ then some (salt, v.leaf, v.later) else none
theorem distance_later (kn : Fin 13 → ℤ) (val : Shared ℤ) (e : Later) :
    Squares.distance kn val (.inr e) + centreOf kn e = val.later e - e.centre := by
  cases e <;> simp [Squares.distance, centreOf, Shared.entry, Entry.centre, Later.centre]

section
variable (C part) (s : St Γ) (ct : Dig) (k : Serial) (j : Place Γ) (pid : Dig) (b : Serial) (L : Layout Γ) (z : Late Γ) (y : Relation.Public)
  (salt : Salt) (q : (Fin 257 → ℤ) × ℤ)
/-- The answer and the next state in stage 11, after the draws. -/
def proofOf : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × St Γ :=
  let r := Relation.masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)
  let e := (⟨(part (L.S j) (L.team b)).kappa, q.1, z.u, q.2, z.score, r.sums⟩ : Squares.Secrets).entries Γ.row y
  if 8 ≤ 11 ∧ ¬ ∃ val ∈ e, Holds Γ.row y val ∧ Squares.Table (known C (s.at C L) L pid b k j) val then (none, { s with lost := True })
  else e.elim (none, s) fun val => let v := val.masked r
    if v.Lengths Γ.row then (some (salt, v.leaf, v.later),
      { s with vals := fun c j' => if (c, j') = (ct, j) then some (y, val) else s.vals c j' }) else (none, s)
theorem bits_lay (W v P) : bitsAt ((s.lay W v P).at C L) L = bitsAt (s.at C L) L := rfl
theorem sums_lay (W v P n) : (Relation.masks j (masksAt ((s.lay W v P).at C L) L n j)).sums =
    (Relation.masks j (masksAt (s.at C L) L n j)).sums := by simp only [Relation.masks, Shared.map, masksAt, bits_lay]
theorem known_lay (W v P) : known C ((s.lay W v P).at C L) L pid b k j = known C (s.at C L) L pid b k j :=
  funext fun _ => by simp only [known, bits_lay]
theorem proofOf_cases (v : Vals Γ) (P : Prop) : (∀ W, (proofOf C part (s.lay W v P) ct k j pid b L z y salt q).2.lost) ∨
    ∃ (val : Shared ℤ) (v' : Sent → Vals Γ), Squares.Table (known C (s.at C L) L pid b k j) val ∧
      val.kappa = (part (L.S j) (L.team b)).kappa ∧ ∀ W, proofOf C part (s.lay W v P) ct k j pid b L z y salt q =
        (fun u => (told Γ.row salt u, s.lay W (v' u) P))
          (val.masked (Relation.masks j (masksAt ((s.lay W v P).at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j))) := by
  let e := (⟨(part (L.S j) (L.team b)).kappa, q.1, z.u, q.2, z.score,
    (Relation.masks j (masksAt (s.at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)).sums⟩ : Squares.Secrets).entries Γ.row y
  by_cases hc : ∃ val ∈ e, Holds Γ.row y val ∧ Squares.Table (known C (s.at C L) L pid b k j) val
  · obtain ⟨val, he, -, table⟩ := id hc
    refine .inr ⟨val, fun u => if u.Lengths Γ.row then fun c j' => if (c, j') = (ct, j) then some (y, val) else v c j' else v,
      table, ?_, fun W => ?_⟩
    · simp only [e, Squares.Secrets.entries, Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at he
      rw [← he.2]; rfl
    · simp only [proofOf, sums_lay, known_lay]
      rw [if_neg fun u => u.2 hc, show Squares.Secrets.entries _ _ _ = some val from he]
      simp only [Option.elim, told]
      split_ifs <;> rfl
  · refine .inl fun W => ?_
    simp only [proofOf, sums_lay, known_lay]
    rw [if_pos ⟨by omega, hc⟩]; trivial
end

theorem costs_prove (f : Facts Γ C part) (a2 : 2 ≤ a) (a12 : a ≤ 2 ^ 12) {ct : Dig} {k : Serial} {j : Place Γ} (i : Sides C part)
    (h : i.l.Allows C i.s.tapes i.s.pick (.prove ct k j)) : Costs key a (.inr (.prove ct k j)) i
      (.ofReal (exp (a * (0.51 * Masks.J * (305 / 4 ^ 43)) + 311 * 2 ^ (-86.9 : ℝ)))) := fun F G c dead ih => by
  obtain ⟨new, bound, ⟨pid, b, L⟩, eP, scored, κ, mκ⟩ := id h
  have hj : L.S j ∉ C := i.legal.bind_honest eP bound
  have eL : i.l.layout pid = some L := Ledger.place_layout eP
  obtain ⟨⟨ch, o⟩, eS⟩ := Option.ne_none_iff_exists'.1 scored
  obtain ⟨-, -, -, w, eW, -⟩ := i.legal.backed ⟨o, Ledger.scored_mem eS⟩
  obtain ⟨-, com, L₁, e₁, -, -, -, hk⟩ := i.legal.backed (Ledger.twist_mem eW)
  obtain ⟨L₂, e₂, -, -, -, all⟩ := i.legal.backed com
  cases eL.symm.trans e₁; cases eL.symm.trans e₂
  obtain ⟨z, eZ⟩ := Option.ne_none_iff_exists'.1 (i.late _ _ _ _ (all k hk))
  have eκ := (i.legal.got_iff (by trivial)).2 mκ
  obtain ⟨L₃, e₃, uκ⟩ := i.kappa _ _ _ _ mκ
  cases eL.symm.trans e₃
  let name : Entry → Masked Γ := Sum.elim (.leaf pid b (L.S j)) (.later ct k (L.S j))
  let kn := known C (i.s.at C L) L pid b k j
  have size (e : Entry) : (name e).size = e.size := by cases e <;> rfl
  have fresh e : name e ∉ i.U := fun m => by
    rcases e with e | e
    · obtain ⟨ct', k', j', L', m, e, e'⟩ := i.was _ m
      cases Ledger.place_ext eP e; cases L.S.injective e'
      cases i.legal.bind_unique eP e bound (i.legal.backed m).1; exact new _ m
    · obtain ⟨j', m, y, e, e'⟩ := i.was _ m
      cases eP.symm.trans e; cases L.S.injective e'; exact new _ m
  have e1 W : mean (hostAt 11 C key part (.inr (.prove ct k j)) ((i.l, i.f, i.s.lay W i.v₁ i.P), i.t)) F =
      mean (unif Salt) fun salt => mean (finish z.held) fun q => (fun r => F (r.1, (⟨.prove ct k j, r.1⟩ :: i.l, i.f, r.2), i.t))
        (proofOf C part (i.s.lay W i.v₁ i.P) ct k j pid b L z (publicOf ch w o) salt q) := by
    rw [mean_hostAt_allowed (s := i.s.lay W i.v₁ i.P) h]
    have eZ' : (i.s.lay W i.v₁ i.P).late pid b k j = some z := eZ
    simp only [stage, proves, Nat.reduceLT, if_true, if_false, Option.mem_def.1 eP, Option.bind_some, eZ', Option.mem_def.1 eW, eS,
      Option.bind_eq_bind, Option.pure_def, Option.elim, mean_lawWith_sample_seq, mean_lawWith_pure]
    rfl
  have e2 W : mean (hostAt 12 C key part (.inr (.prove ct k j)) ((i.l, i.f, i.s.lay W i.v₂ i.P), i.t)) G =
      mean (unif Salt) fun salt => mean (Subgaussian.pi fun e => (others C L j (rowPieces C L i.s.tapes (name e) (W (name e))) + ·) <$>
        Masks.bar ((name e).size + 43)) fun y => (fun u => G (u, (⟨.prove ct k j, u⟩ :: i.l, i.f, i.s.lay W i.v₂ i.P), i.t))
          (told Γ.row salt (sentOf κ kn y)) := by
    rw [mean_hostAt_allowed (s := i.s.lay W i.v₂ i.P) h]
    simp only [stage, proves, Nat.reduceLT, Nat.lt_irrefl, if_false, Option.mem_def.1 eP, Option.elim, mean_lawWith_map,
      mean_lawWith_sample, mean_lawWith_seq, mean_every, mean_every_map, mean_lawWith_pure, blank, pieces_lay, eκ,
      Subgaussian.pi_sum, mean_bind, mean_map]
    rfl
  simp only [Sides.one, Sides.two, mean_map, e1, e2, mix_notMem (fresh _)] at ih ⊢
  rw [mean_comm, mean_comm (unif (Rows Γ))]
  refine mean_pow _ (power_pos a2) (power_le a2) fun salt _ => ?_
  rw [mean_comm]
  refine mean_le _ fun q _ => ?_
  obtain lost | ⟨val, v', table, hκ, eq⟩ := proofOf_cases C part i.s ct k j pid b L z (publicOf ch w o) salt q i.v₁ i.P
  · exact (mean_le _ fun Z _ => (dead _ (lost _)).le).trans zero_le
  have sent Z : val.masked (Relation.masks j (masksAt ((i.s.lay (mix i.U i.Z₁ Z) i.v₁ i.P).at C L) L ⟨pid, b, L.S j, ct, k, 0⟩ j)) =
      sentOf κ kn fun e => Squares.distance kn val e + (others C L j (rowPieces C L i.s.tapes (name e) (Z (name e))) +
        pieceOf (name e) (Z (name e) (.inl (keptSet f.row C L j)))) := by
    simp only [Shared.masked, Relation.masks, Shared.map, masksAt, pieces_lay, sentOf, ← value_row _ f.row f.few hj]
    refine Sent.ext (funext fun e => ?_) (funext fun e => ?_) (funext fun e => ?_) <;> dsimp only
    · rw [mix_mem (uκ e).1, (uκ e).2, hκ, team_turnOf]
    · rw [mix_notMem (x := .leaf pid b (L.S j) e) (fresh (.inl e))]; rfl
    · rw [mix_notMem (x := .later ct k (L.S j) e) (fresh (.inr e)), ← distance_later kn, add_right_comm]; rfl
  simp only [eq, sent]
  refine masked_step (fun e e' u => ?_) fresh (.inl (keptSet f.row C L j)) (Squares.distance kn val)
    (fun e ρ => others C L j (rowPieces C L i.s.tapes (name e) ρ)) (fun e ρ b => others_row _ f.row f.few hj ..) a2 a12
    (fun e => size e ▸ table.each e) ((price_le a2 (B := 305) ?_).trans (by rw [Relation.order.2.2.1]; simp)) i.Z₁ i.Z₂
    (fun y W => (fun u => F (told Γ.row salt u, (⟨.prove ct k j, told Γ.row salt u⟩ :: i.l, i.f, i.s.lay W (v' u) i.P), i.t)) (sentOf κ kn y))
    (fun y W => (fun u => G (u, (⟨.prove ct k j, u⟩ :: i.l, i.f, i.s.lay W i.v₂ i.P), i.t)) (told Γ.row salt (sentOf κ kn y))) c
    fun W₁ W₂ y old _ => ?_
  · rcases e with e | e <;> rcases e' with e' | e' <;> cases u <;> rfl
  · simpa only [size, Squares.share] using table.total.le
  refine ih _ { i with
    l := ⟨.prove ct k j, told Γ.row salt (sentOf κ kn y)⟩ :: i.l, U := i.U ∪ Set.range name, Z₁ := W₁, Z₂ := W₂
    v₁ := v' (sentOf κ kn y), legal := .cons _ i.legal h
    late := fun _ _ _ _ m => i.late _ _ _ _ ((Ledger.has_cons.1 m).resolve_left nofun)
    was := fun x m => ?_
    kappa := fun pid' n' j' b m => ?_ }
  · obtain m | ⟨e | e, rfl⟩ := m
    · exact (i.was x m).cons h
    · exact ⟨ct, k, j, L, Ledger.has_cons.2 (.inl rfl), h.place eP, rfl⟩
    · exact ⟨j, Ledger.has_cons.2 (.inl rfl), _, h.place eP, rfl⟩
  obtain ⟨L', e, u⟩ := i.kappa _ _ _ b ((List.mem_cons.1 m).resolve_left nofun)
  exact ⟨L', h.layout e, fun t => ⟨.inl (u t).1, by rw [old _ (u t).1]; exact (u t).2⟩⟩
end Pingo.Game.Masking
