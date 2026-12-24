import SeedEngine.Specified.Witness.RichSetting
import SeedEngine.Witness.ProgramPlainClaims

/-! # A second instance at the sizes of the specification: the rules on programs -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Setting SeedEngine.Witness SeedEngine.Proof.Plain
open SeedEngine.Witness.Short (pair)

variable (Z : Terms) (cs : ℕ → (G Z).Coins × (G Z).Tail → (G Z).Coins) (ex : Bool → (G Z).Expansion × (G Z).Tail → (G Z).Expansion)

theorem two : 2 * Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := by simpa using Z.many
theorem one : Z.f + 1 ≤ #(univ : Finset (Fin Z.N)) := le_trans (by omega) (two Z)

theorem res_exact (m : Bool) : (res Z m).Exact := fun _ _ h => h
theorem whole_exact (m : Bool) : (whole Z m).Exact := fun _ _ h => h

theorem checks : (core Z cs ex).Checks .res := ⟨.odd true, rfl⟩

theorem unchecked {c} (e : c = .odd false) (k : Row) : ¬ ((core Z cs ex).into k c).isSome := by
  subst e
  cases k <;> exact nofun

theorem mem_numbers {j l} : l ∈ (core Z cs ex).numbers j ↔ under Z j l := mem_filter.trans (and_iff_right (mem_univ _))

theorem uses_iff {j l} : (core Z cs ex).Uses j l ↔ uses Z j l := by
  cases l with
  | num l i => exact (and_iff_left (Nat.two_pow_pos _).ne').trans (mem_numbers Z cs ex)
  | _ => rfl

theorem shape (hf : (core Z cs ex).Fair) : (core Z cs ex).Shape (rules Z cs ex) where
  fair := hf
  preparers := ⟨Subset.rfl, two Z⟩
  places p := by
    refine ⟨?_, by cases p <;> exact Nat.le_of_ble_eq_true rfl⟩
    cases p
    case sum | entered => exact ⟨le_rfl, Subset.rfl, fun _ h => (nomatch h), fun h => absurd rfl h⟩
    case input | digit | flag => exact ⟨le_rfl, mem_univ _⟩
    case kept =>
      refine ⟨one_le_two, ⟨Subset.rfl, one Z, fun _ => two Z⟩, ⟨fun t ht => ?_, nofun⟩, checks Z cs ex⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_held _ _ _ _ _, placed_held _ _ _ _ _, rfl⟩
    case opened =>
      refine ⟨(by decide : 1 ≤ 3), ⟨Subset.rfl, one Z, fun _ => two Z⟩, ⟨fun t ht => ?_, fun w hw => ?_⟩, checks Z cs ex⟩
      · cases List.mem_singleton.1 ht
        exact ⟨placed_held _ _ _ _ _, placed_drawn _ _ _, rfl⟩
      · cases List.mem_singleton.1 hw
        exact placed_drawn _ _ _
    case tag =>
      refine ⟨(by decide : 1 ≤ 6), ⟨Subset.rfl, one Z, fun _ => two Z⟩, ⟨fun t ht => ?_, nofun⟩, fun _ _ => mem_univ _⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_known _ _ _ _, placed_map _ (placed_add (w := product Z 0) (w' := Wire.last (G := G Z) .res ()) _
        (placed_held _ _ _ _ _) (placed_last (core Z cs ex) trivial rfl) rfl) _, rfl⟩
  depth := (by decide : 1 ≤ 5)
  claims := by
    rintro s _ _ ⟨⟩
    refine ⟨mem_univ _, ⟨fun t ht => ?_, nofun⟩, .two, rfl⟩
    cases List.mem_singleton.1 ht
    exact ⟨⟨placed_held _ _ _ _ _, known_held _ _ _ _⟩, ⟨placed_held _ _ _ _ _, known_held _ _ _ _⟩, rfl⟩
  outputs := by
    rintro (_ | _ | _) (s | _ | _) u ⟨⟩
    · exact ⟨placed_held _ _ _ _ _, nofun⟩
    · exact ⟨placed_mask _ _ _ _, nofun⟩
    · exact ⟨placed_known _ _ _ _, fun j hj => by cases mem_singleton.1 hj; exact known_known _ _ _⟩
  link _ := ⟨le_rfl, le_rfl, mem_filter.2 ⟨mem_univ _, nofun⟩, fun _ => mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (core Z cs ex).leafAt j x = some l) : uses Z j l ∧ ((leaves_fit Z).some l).toList = x := by
      simp only [core] at h
      split_ifs at h with e
      exact Option.some.inj h ▸ e.choose_spec
    refine ⟨mem_univ _, (card_le_univ _).trans (by simp), le_rfl, fun l hl => ⟨(by decide : ∑ i : Fin 10, 2 ^ i.val < 2 ^ 23), fun i => ?_⟩,
      fun x l h => (uses_iff Z cs ex).2 (spec h).1,
      fun l h => ⟨((leaves_fit Z).some l).toList, ⟨((leaves_fit Z).some l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · cases l
      · obtain rfl : j = owner Z false := ((mem_numbers Z cs ex).1 hl).resolve_left nofun
        exact ⟨placed_held _ _ _ _ _, known_held _ _ _ _⟩
      · exact ⟨placed_known _ _ _ _, known_known _ _ _⟩
    have e : ∃ l', uses Z j l' ∧ ((leaves_fit Z).some l').toList = ((leaves_fit Z).some l).toList := ⟨l, (uses_iff Z cs ex).1 h, rfl⟩
    exact (dif_pos e).trans (congrArg some ((leaves_fit Z).some.injective (List.Vector.toList_injective e.choose_spec.2)))
  sides := by
    rintro ⟨_ | _, _⟩
    exacts [placed_known _ _ _ _, placed_public _ _ _]
  short m _ _ _ _ _ _ _ _ := by
    cases m
    exacts [(by decide : ∑ i : Fin 10, 2 ^ i.val < 2 ^ 10), (by decide : ∑ i : Fin 10, 2 ^ i.val < 2 ^ 23)]
  factors _ _ l hl ι _ h := if_neg fun e : l = ι.1 => h (e ▸ (mem_numbers Z cs ex).1 hl)
  unused _ ι b := absurd b (ne_empty_of_mem (a := owner Z false) (Program.mem_dealing.2 ⟨mem_univ _, .inr rfl⟩))
  wide := ⟨Subset.rfl, two Z⟩
  narrow := ⟨Subset.rfl, one Z⟩
  rowed s c h := mem_filter.2 ⟨mem_univ _, fun e => unchecked Z cs ex e s h⟩
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  late p a _ := by
    cases p
    case tag => exact ⟨_, _, _, rfl⟩
    all_goals exact absurd a (Nat.not_lt.2 (Nat.le_of_ble_eq_true rfl))
  blocks c := by
    by_cases e : Z.fold = true ∧ c ≠ .odd false
    · rw [show (core Z cs ex).blocks c = List.replicate 6 8 from if_pos e]
      exact ⟨le_rfl, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => mem_filter.2 ⟨mem_univ _, e.2⟩⟩
    · have z : (core Z cs ex).blocks c = [] := if_neg e
      exact ⟨z ▸ Nat.zero_le _, fun b hb => absurd (z ▸ hb) List.not_mem_nil, fun f => absurd z f⟩
  folds c o W v s := by
    by_cases e : Z.fold = true ∧ c ≠ .odd false
    · have le := entries_le (core Z cs ex) c o W v s 1 (row_prods_le _ c o W v 1 (fun p S φ _ h => by
        cases p <;> rcases h with h | ⟨_, h⟩ <;> cases h <;> exact le_rfl) (by rintro _ _ _ _ ⟨⟩; exact le_rfl) fun _ _ => le_rfl)
      have lines : Fintype.card (G Z).Line ≤ Fintype.card (Place Z.κ) + (Fintype.card Unit + (2 + Fintype.card (Fin Z.N) * (parts 11 + 1))) :=
        card_line (G Z)
      have := Z.few
      have := Z.slots_le
      have z : (core Z cs ex).blocks c = List.replicate 6 8 := if_pos e
      rw [Fintype.card_fin, Fintype.card_unit, card_place, show parts 11 + 1 = 67 from rfl] at lines
      rw [show (core Z cs ex).lines = univ.toList from rfl, length_toList, card_univ] at le
      rw [if_pos (show (core Z cs ex).Folds c by rw [Program.Folds, z]; simp), z]
      intro i (hi : i ≤ ((core Z cs ex).entries c o W v s).length)
      refine ⟨i, ⟨show i < 8 * (8 * (8 * (8 * (8 * (8 * 1))))) by omega, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    · rw [if_neg (show ¬ (core Z cs ex).Folds c from fun f => f (if_neg e))]
      by_cases k : c = .odd false
      · have le := entries_le (core Z cs ex) c o W v s 0 (row_prods_le _ c o W v 0 (fun p _ _ h _ => (unchecked Z cs ex k _ h).elim)
          (fun _ _ _ h _ => (unchecked Z cs ex k _ h).elim) fun a => nomatch a.symm.trans k)
        exact .inl (List.eq_nil_of_length_eq_zero (by omega))
      · exact .inr ((Z.flat (Bool.eq_false_iff.2 fun a => e ⟨a, k⟩)).2.1.trans_eq (card_fin _).symm)

theorem pieces_sources {V : Type} [AddCommMonoid V] (g : Src Z → V) (j) : (layout Z).Streams (pieces Z (fun a => g a.1) j) :=
  fun t t' h => sum_congr rfl fun U _ => if_congr Iff.rfl rfl
    (congrArg (·.getD 0) ((Option.map_map ..).symm.trans ((congrArg (Option.map g) (h U)).trans (Option.map_map ..))))

theorem bitsOf_sources (j) : (layout Z).Streams (bitsOf Z j) := fun t t' h => funext fun i => pieces_sources Z (·.1 j i) j t t' h

theorem plain : (core Z cs ex).Plain (layout Z) := by
  have source {view A B} {k : Kind (Fin Z.N) (Fin Z.κ)} (s F) (g : Src Z → k.W) :
      (core Z cs ex).Built (layout Z) view A B (.family (G := G Z) s F fun t => g t.1) :=
    Program.Built.family (P := core Z cs ex) (L := layout Z) s F g
  have input {A B : Place Z.κ → Prop} (b s) (h : A (.input b s)) : (core Z cs ex).Built (layout Z) (core Z cs ex).pub A B (given Z b s) :=
    Program.Built.input (P := core Z cs ex) (p := Place.input b s) h rfl
  have kept {A B : Place Z.κ → Prop} (s) (h : A (.kept s)) : (core Z cs ex).Built (layout Z) (core Z cs ex).pub A B (product Z s) :=
    Program.Built.kept (P := core Z cs ex) (p := Place.kept s) h rfl
  refine ⟨⟨⟨fun a b h h' => Prod.ext h (Prod.ext (funext ?_) (Prod.ext (funext ?_) (h' .tag trivial))), fun a m => ⟨(a.1, (fun
      | (none, s) => m (.kept s)
      | (some b, s) => m (.input b s)), Sum.elim (fun i => m (.digit i)) fun b => m (.flag b), m .tag), rfl, fun p hp => ?_⟩⟩,
    fun p => ?_, ?_, fun j _ l _ i => ?_, ?_, ?_, bitsOf_sources Z, bitsOf_sources Z⟩, ?_⟩
  · rintro ⟨_ | b, s⟩
    exacts [h' (.kept s) trivial, h' (.input b s) trivial]
  · rintro (i | b)
    exacts [h' (.digit i) trivial, h' (.flag b) trivial]
  · cases p <;> first | rfl | exact hp.elim
  · cases p
    case sum => exact ⟨fun j x y t t' h => by simp only [bitsOf_sources Z j t t' h], nofun⟩
    case entered => exact ⟨fun _ _ _ _ _ _ => rfl, nofun⟩
    case digit => exact fun x y t t' h => by simp only [pieces_sources Z (·.2.2.1) _ t t' h]
    case input | flag => exact fun x y t t' h => rfl
    case kept s =>
      refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨input _ _ one_lt_two, input _ _ one_lt_two, rfl⟩
    case opened s =>
      refine ⟨fun t ht => ?_, fun w hw => ?_⟩
      · cases List.mem_singleton.1 ht
        exact ⟨kept _ (by decide : 2 < 3), source (k := res Z true) _ _ fun a => ⟨a.2.1 (s, false), trivial⟩, rfl⟩
      · cases List.mem_singleton.1 hw
        exact source (k := res Z true) _ _ fun a => ⟨a.2.1 (s, true), trivial⟩
    case tag =>
      refine ⟨⟨fun t ht => ?_, nofun⟩, fun _ => respects_of_exact (whole_exact Z true)⟩
      cases List.mem_singleton.1 ht
      exact ⟨source (k := whole Z true) _ _ fun a => ⟨a.2.2.2, trivial⟩, Program.Built.map (P := core Z cs ex) (fun _ => lift Z true)
        (fun _ => map_respects_of_exact (res_exact Z true) _)
        (.add (kept _ (by decide : 2 < 6)) (Program.Built.last (P := core Z cs ex) Row.res ()) rfl), rfl⟩
  · rintro s _ _ ⟨⟩
    refine ⟨fun t ht => ?_, nofun⟩
    cases List.mem_singleton.1 ht
    exact ⟨Program.Built.input (P := core Z cs ex) (p := Place.flag false) (by decide : 1 < 6) rfl,
      Program.Built.input (P := core Z cs ex) (p := Place.flag true) (by decide : 1 < 6) rfl, rfl⟩
  · cases l
    exacts [Program.Built.input (P := core Z cs ex) (p := Place.digit i) one_lt_two rfl,
      source (k := bit Z) _ _ fun a => ⟨(bit Z).up (a.1 j i), (bit Z).up_mem _⟩]
  · rintro ⟨_ | _, _⟩
    exacts [source (k := res Z false) _ _ fun a => ⟨a.2.2.1, trivial⟩, .public' (G := G Z) (k := res Z true) 0 fun e => ⟨e .sum, trivial⟩]
  · rintro (_ | _ | _) (s | _ | _) u ⟨⟩
    exacts [⟨kept _ trivial, res_exact Z true⟩, ⟨Program.Built.loose (P := core Z cs ex) (p := Place.tag) trivial rfl, whole_exact Z true⟩,
      ⟨source (k := whole Z true) _ _ fun a => ⟨a.2.2.2, trivial⟩, whole_exact Z true⟩]
  · rintro p ⟨S, φ, h⟩
    cases p <;> cases h

/-- The sum of the pieces of all sets without `j`. -/
def full {V : Type} [AddCommMonoid V] (g : (G Z).Stream → V) (j : Fin Z.N) (t : (G Z).Sets → (G Z).Stream) : V :=
  ∑ U, if j ∈ U.1 then 0 else g (t U)

theorem pieces_held {V : Type} [AddCommMonoid V] (g : (G Z).Stream → V) (j t) : pieces Z g j (Program.held j t) = full Z g j t :=
  sum_congr rfl fun U _ => by by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]

theorem pieces_known {V : Type} [AddCommMonoid V] (g : (G Z).Stream → V) {j} (hj : j ∈ Z.plus.1) (t) :
    pieces Z g j (known t) = full Z g j t := sum_congr rfl fun U _ => by
  by_cases hU : j ∈ U.1
  · simp [hU]
  · have : U ≠ (G Z).plus := fun e => hU (e ▸ hj)
    simp [known, hU, this]

theorem up_full (g : (G Z).Stream → ZMod 2) (j t) : (bit Z).up (full Z g j t) = ∑ U : (G Z).Sets, if j ∈ U.1 then 0 else (bit Z).up (g (t U)) :=
  (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).trans (sum_congr rfl fun U _ => by by_cases hU : j ∈ U.1 <;> simp [hU])

theorem worth_bits (z : Res false) : (worth fun i => ((z.val.testBit i).toNat : ZMod 2) : Res false) = z := by
  have one (b : Bool) : decide ((b.toNat : ZMod 2) ≠ 0) = b := by cases b <;> rfl
  simp only [worth, one]
  exact (congrArg _ ((pair.ok false).onto z)).trans (ZMod.natCast_zmod_val z)

theorem form_mul {E : Setting} (P : E.Program) {k} (w w' : E.Wire k) (o h e) :
    P.form ⟨[(w, w')], []⟩ 1 o h e = P.wire w o h e * P.wire w' o h e := by simp [form_one]

section Values
variable (bd : Place Z.κ → Option Bool) (pk : (p : Place Z.κ) → (b : Bool) → (kind Z p.sort).Pack ((G Z).carrier b))
  (h : (G Z).Hand) (e : (G Z).Replies)

/-- Where the reply of an input is true, its wire holds the private value. -/
theorem given_value (x) {e' : (G Z).Replies} (b s) (k : e (.input b s) = (bundled (core Z cs ex) bd pk).truth h x e' (.input b s)) :
    (bundled (core Z cs ex) bd pk).wire (given Z b s) none h e = (x (owner Z b)).1 s := by
  refine (value_input (bundled (core Z cs ex) bd pk) h e (p := .input b s) rfl).trans ?_
  rw [k]
  exact add_sub_cancel _ _

theorem num_of {j l} {b : Fin 10 → ZMod 2} (k : ∀ i, (bundled (core Z cs ex) bd pk).wire (bits Z j l i) none h
    ((bundled (core Z cs ex) bd pk).before 2 e) = (bit Z).up (b i)) : (bundled (core Z cs ex) bd pk).num h e j l = worth b :=
  congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr
    ((congrArg (· = 0) (k i)).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective))))

theorem gap_of (m : Bool) : (bundled (core Z cs ex) bd pk).gap h e ⟨m, ()⟩ =
    ∑ j, (if under Z j m then ((bundled (core Z cs ex) bd pk).num h e j m : Res m) else 0) -
      (bundled (core Z cs ex) bd pk).wire (side Z m) none h ((bundled (core Z cs ex) bd pk).before 2 e) := by
  refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
  have one (s : Finset Bool) (f : Bool → Res m) : ∑ l ∈ s, (if l = m then 1 else 0) * f l = if m ∈ s then f m else 0 := by simp
  refine Eq.trans (sum_congr rfl fun l _ => ?_) ((one ((core Z cs ex).numbers j) fun l => (bundled (core Z cs ex) bd pk).num h e j l).trans
    (if_congr (mem_numbers Z cs ex) rfl rfl))
  by_cases c : l = m
  exacts [congrArg (· * _) ((if_pos c).trans (if_pos c).symm), congrArg (· * _) ((if_neg c).trans (if_neg c).symm)]

theorem gap_large : (bundled (core Z cs ex) bd pk).gap h e ⟨true, ()⟩ = ∑ j, (worth fun i => full Z (·.1.1 j i) j h.t : Res true) - e .sum :=
  (gap_of Z cs ex bd pk h e true).trans (congrArg₂ (· - ·) (sum_congr rfl fun j _ => (if_pos (.inl rfl)).trans (congrArg _
    (num_of Z cs ex bd pk h e fun i => (wire_known_none ..).trans (up_full Z (·.1.1 j i) j h.t).symm))) (wire_public ..))

theorem gap_short : (bundled (core Z cs ex) bd pk).gap h e ⟨false, ()⟩ =
    (worth fun i => full Z (mask Z (.digit i)) (owner Z false) h.t + e (.digit i) : Res false) - full Z (·.1.2.2.1) (owner Z false) h.t := by
  refine (gap_of Z cs ex bd pk h e false).trans (congrArg₂ (· - ·) ((sum_eq_single (owner Z false) (fun j _ ne => if_neg ?_)
    fun c => absurd (mem_univ _) c).trans ((if_pos (.inr rfl)).trans (congrArg _ (num_of Z cs ex bd pk h e fun i => ?_)))) (wire_known_none ..))
  · exact fun c => c.elim nofun ne
  · refine (wire_held _ none h _ (.digit i) ..).trans (Eq.trans ?_ (map_add (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm)
    exact congrArg (· + _) ((wire_mask_some_none ..).trans (up_full Z (mask Z (.digit i)) _ h.t).symm)

/-- Where the bits of holder 0 are true replies, the tie modulo 1021 holds. -/
theorem short_zero (x) {e' : (G Z).Replies} (k : ∀ i, e (.digit i) = (bundled (core Z cs ex) bd pk).truth h x e' (.digit i)) :
    (bundled (core Z cs ex) bd pk).gap h e ⟨false, ()⟩ = 0 := by
  refine (gap_short Z cs ex bd pk h e).trans (sub_eq_zero.2 (Eq.trans (congrArg (fun b => (worth b : Res false)) (funext fun i => ?_))
    ((worth_bits _).trans (pieces_held Z (·.1.2.2.1) _ h.t))))
  rw [k i]
  exact (congrArg (· + _) (pr_masked_input (bundled (core Z cs ex) bd pk) h (p := .digit i) rfl).symm).trans (add_sub_cancel _ _)
end Values

theorem shows_sum {E : Setting} [E.Chosen] {P : E.Program} {p S a b} (hp : P.role p = .sum S a [] id b) (h x y e) :
    P.showsOn h x y e p = ∑ j ∈ S \ E.corrupt, a j (P.own j h (x j)) (P.pub (P.before (P.round p) e)) (y j (P.round p)) := by
  simp [Program.showsOn, Program.privately, Program.summed, Program.linear, hp]

theorem meets : (core Z cs ex).Meets := by
  rintro h x e s _ _ - ⟨⟩ a st _ _ ⟨⟩
  have v (b) : (core Z cs ex).wire (flag Z b) none h ((core Z cs ex).before 6 e) = (bit Z).up ((x (owner Z false)).2 b) :=
    Pair.wire_stands (P := core Z cs ex) (p := .flag b) (r := 6) (bit_exact Z) st rfl (by decide : 1 < 6)
  refine (congrArg (bit Z).pr ((form_mul ..).trans ((congrArg₂ (· * ·) (v false) (v true)).trans
    (map_mul (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm))).trans (((bit Z).pr_up _).trans (a rfl))

theorem gaps : (core Z cs ex).Gaps (matching Z (core Z cs ex)) := fun _ h x y e _ st _ => funext fun ⟨m, _⟩ => by
  cases m
  · change _ = if owner Z false ∈ Z.plus.1 then _ else 0
    split_ifs with c
    · simp only [pieces_known Z _ c]
      exact gap_short Z cs ex (core Z cs ex).bundle (core Z cs ex).pack h e
    · have k (i) : e (.digit i) = (core Z cs ex).truth h x e (.digit i) := (st _ (mem_univ _) fun k => c (Z.within k)).2 (.digit i) _ rfl
      exact short_zero Z cs ex (core Z cs ex).bundle (core Z cs ex).pack h e x (e' := e) k
  · have shown : (core Z cs ex).showsOn h x y e .sum = ∑ j ∈ univ \ Z.corrupt, (worth fun i => full Z (·.1.1 j i) j h.t : Res true) :=
      (shows_sum (P := core Z cs ex) (p := .sum) rfl h x y e).trans (sum_congr rfl fun j _ =>
        congrArg (fun b => (worth b : Res true)) (funext fun i => pieces_held Z (·.1.1 j i) j h.t))
    have left := gap_large Z cs ex (core Z cs ex).bundle (core Z cs ex).pack h e
    rw [show ∀ P : (G Z).Program, bundled P P.bundle P.pack = P from fun _ => rfl] at left
    have bad : ∑ j ∈ Z.corrupt, (worth (bitsOf Z j (known h.t)) : Res true) = ∑ j ∈ Z.corrupt, (worth fun i => full Z (·.1.1 j i) j h.t : Res true) :=
      sum_congr rfl fun j hj => congrArg (fun b => (worth b : Res true)) (funext fun i => pieces_known Z (·.1.1 j i) (Z.within hj) h.t)
    exact left.trans (congrArg (· - e .sum) ((sum_sdiff (subset_univ Z.corrupt)).symm.trans ((add_comm _ _).trans
      (congrArg₂ (· + ·) bad shown).symm)))

theorem bundle_iff {p b} : bundle Z p = some b ↔ Z.fold = false ∧ lanes Z p = some b := by
  unfold bundle
  cases Z.fold <;> simp

theorem when_bundle (p b) (h : bundle Z p = some b) : (packed Z cs ex).round p = (packed Z cs ex).when (.bundle b) :=
  round_bundle h fun p' e => by
    replace h := ((bundle_iff Z).1 h).2
    replace e := ((bundle_iff Z).1 e).2
    cases p <;> cases h <;> cases p' <;> first | rfl | cases e

theorem rules_ok (hf : (core Z cs ex).Fair) (spare : Z.fold = false → (core Z cs ex).Spare) : (rules Z cs ex).Ok (matching Z) := by
  refine ⟨fun x y hy => ?_, by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, mem_univ _⟩, subset_univ _⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z) (shape Z cs ex hf) (plain Z cs ex)
  refine ⟨good_bundled (M := matching Z (core Z cs ex)) ⟨shape Z cs ex hf, pairsSeparate _ _ (fun _ a b _ _ h => ?_) fun _ _ _ => isUnit_one,
    meets Z cs ex, h₁, h₂, h₃, h₄, h₅, gaps Z cs ex⟩ fun p b e => ⟨spare ((bundle_iff Z).1 e).1, ?_⟩,
    (Exact.fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)⟩
  · have h : pairs Z a = pairs Z b := h
    cases a <;> cases b <;> simp_all [pairs]
  · have w := when_bundle Z cs ex p b e
    replace e := ((bundle_iff Z).1 e).2
    cases p <;> cases e
    · refine ⟨w, fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      exact ⟨rfl, rfl, rfl⟩
    · refine ⟨w, fun t ht => ?_, fun w hw => ?_⟩
      · cases List.mem_singleton.1 ht
        exact ⟨rfl, rfl, rfl⟩
      · cases List.mem_singleton.1 hw
        rfl

end SeedEngine.Specified.Witness.Rich
