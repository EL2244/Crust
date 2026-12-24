import SeedEngine.Witness.ProgramShort
import SeedEngine.Main

/-! # Dealers that run one modulus each

Each holder picks one of the moduli `q` and 1021 and runs its sums alone. Under `q` its number has weights from `2²⁰` on, and under
1021 it is short. For each modulus a sum place adds the numbers under it, and a tie says that the reply is their sum. The profile
leaves out the ring of a modulus that nobody picks. The last claims say where the parts of a tested residue `Δ_t` and of a row stand. -/
noncomputable section
namespace SeedEngine.Witness.Split
open Finset Function Classical Setting Proof.Plain Short

variable (Z : Sizes) (pick : Fin Z.N → Bool)

/-- The weights of the number of `j`. -/
def weight (j : Fin Z.N) (i : Fin 3) : ℕ := if pick j then 2 ^ (i.val + 20) else 2 ^ i.val

/-- The factor of the number of `j` in the tie of a modulus. -/
def factor (m : Bool) (j : Fin Z.N) : ZMod (pair.modulus m).p := if m = pick j then 1 else 0

/-- The number of `j`, from the streams `t` that it holds, if it lies under the modulus. -/
def count (m : Bool) (j : Fin Z.N) (t : (G Z).Sets → Option (G Z).Stream) : ZMod (pair.modulus m).p :=
  factor Z pick m j * (number (weight Z pick j) fun i => ∑ U, ((t U).map fun a => a j i).getD 0 ≠ 0 : ℕ)

/-- One if a holder picks the modulus, and else zero. -/
def picked (m : Bool) : ZMod (pair.modulus m).p := if ∃ j, m = pick j then 1 else 0

/-- The side of a tie is the reply of the sum of its modulus, or zero if nobody picks the modulus. -/
def side (m : Bool) : (G Z).Wire (kind Z m) := .public' 0 fun e => ⟨picked Z pick m * e m, trivial⟩

/-- The leaves of a dealer. -/
def uses (j : Fin Z.N) : (G Z).Leaf → Prop
  | .num .. => True
  | .nu t _ | .quot t _ => t.1 = pick j

/-- The program. Only `K` folds. -/
def program : (G Z).Program :=
  { Short.program Z with
    role := fun m => .sum univ (fun j o _ _ => count Z pick m j o.t) [] id true
    weight := fun j _ => weight Z pick j
    factor := fun j _ ι _ => factor Z pick ι.1 j
    side := fun ι => side Z pick ι.1
    leafAt := fun j x => if h : ∃ l, uses Z pick j l ∧ ((leaves_fit Z).some l).toList = x then some h.choose else none
    blocks := fun c => if c = .two then List.replicate 6 8 else []
    under := fun j m => m = pick j }

/-- Verdict tests `K` and the rings of the moduli that a holder picks. -/
def profile : (G Z).Profile :=
  { Short.profile Z with
    parse := fun x => some ⟨program Z pick, x, fun _ c => c.elim⟩
    used := {c | ∀ m, c = .odd m → ∃ j, m = pick j}
    rowed := {.two} }

/-- The gap: the numbers of the corrupt holders, plus the shown sum, less the side. -/
def gap (t : (G Z).Sets → Option (G Z).Stream) (_ : (G Z).Vals) (e shown : (G Z).Replies) : (G Z).PerTie := fun ι =>
  ∑ j ∈ Z.corrupt, count Z pick ι.1 j (fun U => if j ∈ U.1 then none else t U) + shown ι.1 - picked Z pick ι.1 * e ι.1

theorem uses_iff {j l} : (program Z pick).Uses j l ↔ uses Z pick j l := by
  cases l with
  | num l i =>
    refine iff_true_intro ⟨mem_univ _, ?_⟩
    show weight Z pick j i ≠ 0
    unfold weight
    split_ifs <;> positivity
  | _ => rfl

theorem total (j) : ∑ i, weight Z pick j i < 2 ^ (pair.modulus (pick j)).bits := by
  unfold weight
  cases pick j <;> decide

theorem shape : (program Z pick).Shape (profile Z pick) where
  preparers := (Short.shape Z).preparers
  places := (Short.shape Z).places
  depth := (Short.shape Z).depth
  claims c := c.elim
  outputs _ o := o.elim
  link _ := ⟨le_rfl, le_rfl, mem_singleton_self _, fun ⟨m, j, hj⟩ => mem_filter.2 ⟨mem_univ _, fun _ e =>
    ⟨j, Ring3.odd.inj e ▸ (Program.mem_dealing.1 hj).2⟩⟩⟩
  dealers j _ := by
    have spec {x l} (h : (program Z pick).leafAt j x = some l) : uses Z pick j l ∧ ((leaves_fit Z).some l).toList = x := by
      simp only [program] at h
      split_ifs at h with e
      exact Option.some.inj h ▸ e.choose_spec
    refine ⟨mem_univ _, (card_le_univ _).trans (by simp), le_rfl, fun l _ => ⟨(total Z pick j).trans_le (by cases pick j <;> decide),
      fun i => ⟨placed_known _ _ _ _, known_known _ _ _⟩⟩, fun x l h => (uses_iff Z pick).2 (spec h).1,
      fun l h => ⟨((leaves_fit Z).some l).toList, ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    have e : ∃ l', uses Z pick j l' ∧ ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, (uses_iff Z pick).1 h, rfl⟩
    exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec.2)))
  sides _ := placed_public _ _ _
  short m _ j _ _ _ _ _ h := (show m = pick j from by_contra fun a => h (if_neg a)) ▸ total Z pick j
  factors _ _ _ _ _ _ h := if_neg h
  unused _ ι b o h e := (wire_public (program Z pick) _ _ _ _ _).trans (mul_eq_zero_of_left (if_neg fun ⟨j, a⟩ =>
    ne_empty_of_mem (Program.mem_dealing.2 ⟨mem_univ j, a⟩) b) _)
  wide := (Short.shape Z).wide
  narrow := (Short.shape Z).narrow
  rowed _ _ h := nomatch h
  lines := (Short.shape Z).lines
  blocks c := by
    by_cases e : c = .two
    · rw [show (program Z pick).blocks c = List.replicate 6 8 from if_pos e]
      exact ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_singleton.2 e⟩
    · have z : (program Z pick).blocks c = [] := if_neg e
      exact ⟨z ▸ Nat.zero_le _, fun b hb => absurd (z ▸ hb) List.not_mem_nil, fun f => absurd z f⟩
  folds c o W v s := by
    by_cases e : c = .two
    · have le := entries_le (program Z pick) c o W v s 1 (row_prods_le _ c o W v 1 (fun _ _ _ h => nomatch h) (fun n => n.elim)
        fun _ _ => le_rfl)
      have lines : Fintype.card (G Z).Line ≤ Fintype.card Bool + (Fintype.card Empty + (2 + Fintype.card (Fin Z.N) * (parts 11 + 1))) :=
        card_line (G Z)
      have := Z.few
      have z : (program Z pick).blocks c = List.replicate 6 8 := if_pos e
      rw [Fintype.card_fin, Fintype.card_bool, Fintype.card_empty, show parts 11 + 1 = 67 from rfl] at lines
      rw [show (program Z pick).lines = univ.toList from rfl, length_toList, card_univ] at le
      rw [if_pos (show (program Z pick).Folds c by rw [Program.Folds, z]; simp), z]
      intro i hi
      rw [Program.products_alone rfl] at hi
      refine ⟨i, ⟨show i < 8 * (8 * (8 * (8 * (8 * (8 * 1))))) by omega, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    · have le := entries_le (program Z pick) c o W v s 0 (row_prods_le _ c o W v 0 (fun _ _ _ h => nomatch h) (fun n => n.elim)
        fun a _ => absurd a e)
      rw [if_neg (show ¬ (program Z pick).Folds c from fun f => f (if_neg e))]
      exact .inl (List.eq_nil_of_length_eq_zero (by omega))

theorem plain : (program Z pick).Plain (layout Z) := by
  refine ⟨⟨⟨fun a b h _ => h, fun a m => ⟨a, rfl, fun p hp => hp.elim⟩⟩, fun p => ⟨fun j x y t t' h => ?_, fun _ h => nomatch h⟩,
    fun c => c.elim, fun j _ l _ i => ?_, fun ι => ?_, fun _ o => o.elim, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    fun p ⟨_, _, h⟩ => nomatch h⟩
  · rw [show t = t' from funext fun U => by simpa [layout] using h U]
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a => ⟨Z.bit.up (a j i), Z.bit.up_mem _⟩
  · exact .public' (G := G Z) (k := kind Z ι.1) 0 fun e => ⟨picked Z pick ι.1 * e ι.1, trivial⟩

theorem num_eq (h : (G Z).Hand) (e : (G Z).Replies) (j : Fin Z.N) : (program Z pick).num h e j () =
    number (weight Z pick j) fun i => ∑ U, ((Program.held j h.t U).map fun a => a j i).getD 0 ≠ 0 := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z pick).wire (digit Z j i) none h ((program Z pick).before 2 e) =
      Z.bit.up (∑ U, ((Program.held j h.t U).map fun a => a j i).getD 0) := by
    refine (wire_known_none (program Z pick) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

theorem gaps : (program Z pick).Gaps ((program Z pick).natural (layout Z) (gap Z pick)) := fun _ h x y e _ _ _ => funext fun ⟨m, _⟩ => by
  have known' (j) (hj : j ∈ Z.corrupt) :
      (fun U : (G Z).Sets => if j ∈ U.1 then none else known h.t U) = Program.held j h.t := funext fun U => by
    by_cases hU : j ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within hj)
      simp [Program.held, known, hU, this]
  have shown : (program Z pick).showsOn h x y e m = ∑ j ∈ univ \ Z.corrupt, count Z pick m j (Program.held j h.t) := by
    refine (if_pos rfl).trans ?_
    exact (congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)
  have left : (program Z pick).gap h e ⟨m, ()⟩ =
      ∑ j, count Z pick m j (Program.held j h.t) - picked Z pick m * e m := by
    refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (program Z pick) _ _ _ _ _)
    exact (Fintype.sum_unique _).trans (congrArg (fun n : ℕ => factor Z pick m j * n) (num_eq Z pick h e j))
  refine left.trans ?_
  change _ = gap Z pick _ ((program Z pick).open' h.vals) e _ ⟨m, ()⟩
  simp only [gap]
  rw [shown, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (count Z pick m j) (known' j hj), ← sum_sdiff (subset_univ Z.corrupt)]
  ring

/-- **A program whose dealers run one modulus each meets all premises** at the sizes with two moduli, for each choice of the
holders. A number under `q` is too long for 1021, and the ring of a modulus is tested only if some holder picks it. -/
theorem split_ok : (G Z).Ok ∧ (G Z).Paired 256 ∧ (G Z).modulus false = .short 20 ∧ (G Z).Rings 256 (profile Z pick).used ∧ 
    (∃ M, (profile Z pick).Ok M) ∧ (∀ m, .odd m ∈ (profile Z pick).used ↔ ∃ j, m = pick j) ∧
    ∀ x, ∃ y, (profile Z pick).parse x = some y ∧ y.prog.dealers = univ ∧ (∀ j m, y.prog.under j m ↔ m = pick j) ∧
      (∀ j, y.prog.numbers j = univ) ∧ (∀ j e, y.prog.factor j () ⟨pick j, ()⟩ e = 1) ∧
      ∀ j, pick j = true → 2 ^ 10 ≤ ∑ i, y.prog.weight j () i := by
  refine ⟨ok Z, paired Z, rfl, ⟨.inl rfl, fun r => r.elim⟩, ⟨fun P => P.natural (layout Z) (gap Z pick), fun x y hy => ?_,
    by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, by simp [profile]⟩, by simp [profile]⟩, 
    fun m => ⟨fun h => (mem_filter.1 h).2 m rfl, fun h => mem_filter.2 ⟨mem_univ _, fun _ e => Ring3.odd.inj e ▸ h⟩⟩,
    fun x => ⟨_, rfl, rfl, fun _ _ => .rfl, fun _ => rfl, fun _ _ => if_pos rfl, fun j hj => ?_⟩⟩
  · cases hy
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z pick) (shape Z pick) (plain Z pick)
    refine ⟨⟨shape Z pick, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
      gaps Z pick⟩, (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
    have h : pairs Z a = pairs Z b := h
    cases a <;> cases b <;> first | exact Empty.elim ‹Empty› | simp_all [pairs]
  · show _ ≤ ∑ i, weight Z pick j i
    simp only [weight, hj]
    decide

/-- An honest plan. -/
def plan (known : (G Z).Table) (j₀ : Fin Z.N) : (G Z).Plan where
  prog := program Z pick
  known := known
  lasting _ l := l.elim
  priv _ := ()
  salt _ := 0
  name ν := ν
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := Fintype.equivFin _ m
  lead := j₀

theorem plan_fits (known j₀) : (plan Z pick known j₀).Fits (profile Z pick) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := (dif_pos (Fintype.equivFin _ m).2).trans (congrArg some ((Fintype.equivFin _).symm_apply_apply m))

theorem never (known j₀ t a) : ¬ (plan Z pick known j₀).Refused t a := by
  rintro (⟨r, -, -, -, no⟩ | ⟨⟨d, -, hd⟩, -, no⟩)
  · exact no trivial
  · refine no (funext fun ⟨m, _⟩ => ?_)
    obtain ⟨h₁, h₂⟩ := hd m (by show 1 ≤ 5; decide)
    have left : (program Z pick).gap ((plan Z pick known j₀).hand t) ((program Z pick).inView a) ⟨m, ()⟩ =
        ∑ j, count Z pick m j (Program.held j t) - picked Z pick m * a m := by
      refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (wire_public (program Z pick) _ _ _ _ _)
      exact (Fintype.sum_unique _).trans (congrArg (fun n : ℕ => factor Z pick m j * n) (num_eq Z pick _ _ j))
    refine left.trans (sub_eq_zero.2 ?_)
    by_cases e : ∃ j, m = pick j
    · rw [show picked Z pick m = 1 from if_pos e, one_mul]
      refine Eq.trans ?_ h₂.symm
      refine Eq.trans (b := ∑ j, d j m) ?_ (show ∑ j, d j m = ∑ j, if j ∈ univ then id (d j m) else 0 from
        sum_congr rfl fun j _ => (if_pos (mem_univ j)).symm)
      refine Eq.trans ?_ h₁.symm
      exact ((congrArg _ (map_zero (kind Z m).pr)).trans (add_zero _)).symm
    · rw [show picked Z pick m = 0 from if_neg e, zero_mul]
      exact sum_eq_zero fun j _ => mul_eq_zero_of_left (if_neg fun c => e ⟨j, c⟩) _

/-- **A first honest batch passes,** but for the chance that the coin of a level meets a node. -/
theorem split_passes (known j₀) :
    Common.mean ((real (profile Z pick)).law ((plan Z pick known j₀).run (profile Z pick)))
      (fun r => Common.ind (¬ ∀ j, (plan Z pick known j₀).Honest j → (r.2.2 j).isSome)) ≤ (program Z pick).nodeChance := by
  obtain ⟨-, -, -, -, ⟨M, hM⟩, -⟩ := split_ok Z pick
  exact passesAlways _ (ok Z) _ (M (program Z pick)) (plan Z pick known j₀) (hM.good 0 _ rfl).1 (plan_fits Z pick known j₀)
    (never Z pick known j₀)

/-- **Control.** All holders pick 1021. They can have no factor in the tie modulo `q`. -/
theorem drop_fails (X) : ¬ Program.Shape { program Z fun _ => false with factor := 1 } X := fun h =>
  have j : Fin Z.N := ⟨0, by have := Z.many; omega⟩
  absurd (h.factors j (mem_univ _) () (mem_univ _) ⟨true, ()⟩ 0 nofun) (by decide : (1 : ZMod q) ≠ 0)

/-- **Control.** Nor can this tie keep a side, since nobody would test it. -/
theorem side_fails (X) : ¬ Program.Shape { program Z fun _ => false with side := fun ι => Short.side Z ι.1 } X := fun h =>
  have j : Fin Z.N := ⟨0, by have := Z.many; omega⟩
  absurd ((wire_public _ _ _ _ _ _).symm.trans (h.unused ⟨j, mem_univ _⟩ ⟨true, ()⟩
    (eq_empty_of_forall_notMem fun _ a => nomatch (Program.mem_dealing.1 a).2) none ⟨0, fun _ c => c.elim, fun _ c => c.elim,
      fun _ c => c.elim⟩ fun _ => (1 : ZMod _))) (by decide : (1 : ZMod q) ≠ 0)

variable {G : Setting} (P : G.Program) (o : Option G.H) (W : G.World) (v : G.Seen)

/-- **The tested residue `Δ_t` has one part for each slot.** Above the first slot the part holds the sides that lie in this slot, and nothing else. -/
theorem gap_part (t : G.Sums) {s : G.σ} (h : s ≠ G.base) : P.delta o W v t s =
    -∑ ι with (P.side ⟨t.1, ι⟩).slot = s,
      P.lam v t ι * P.wire (P.side ⟨t.1, ι⟩) o W.toHand (P.before (P.tied + 1) (P.replies v)) := by
  simp only [Program.delta, only, if_neg h.symm, zero_sub, sum_filter, mul_ite, mul_zero, eq_comm (a := s)]

/-- **A row stays in its slot.** If all wires of a kept or open place lie in the slot `maskSlot`, its row has no part in another
slot. -/
theorem row_part {p} (h : ∀ S φ, (P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how) → φ.All (·.slot = P.maskSlot p))
    (c : G.Rg) {s : G.σ} (hs : s ≠ P.maskSlot p) :
    (P.row c o W v (.place p)).lin s = 0 ∧ ∀ t ∈ (P.row c o W v (.place p)).prods, t.1 ≠ s := by
  have key {φ : G.Form (G.kind (G.sort p))} (a : φ.All (·.slot = P.maskSlot p)) (ι : (G.kind (G.sort p)).Into (G.ring c)) (x y e) :
      (P.formRow ι φ (only (P.maskSlot p) x + only (P.maskSlot p) y) o W.toHand e).lin s = 0 ∧
        ∀ t ∈ (P.formRow ι φ (only (P.maskSlot p) x + only (P.maskSlot p) y) o W.toHand e).prods, t.1 ≠ s := by
    refine ⟨?_, fun t ht => ?_⟩
    · have : P.linear φ.lin (only s 1) o W.toHand e = 0 := List.sum_eq_zero fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        rw [only, if_neg (by rw [a.2 w hw]; exact hs.symm), zero_mul]
      simp [Program.formRow, this, only, hs]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact fun e => hs (e.symm.trans (a.1 u hu).1)
  simp only [Program.row]
  split
  · rename_i e _
    exact key (h _ _ (.inl e)) _ _ _ _
  · rename_i e _
    exact key (h _ _ (.inr ⟨_, e⟩)) _ _ _ _
  · exact ⟨rfl, nofun⟩

end SeedEngine.Witness.Split
