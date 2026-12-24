import MoulinCores.Statement.Engine.Translator
import SeedEngine.Witness.ProgramFrame

/-! # Layouts that meet the engine's rules exist

All preparers form each panel. The leaves of a dealer stand in a full tree, each row has a pair of weights of its own, and the three rings with
rows fold by eight. This needs enough layers, pairs and levels. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)

/-- The largest number of products in a form. -/
def products : ℕ := 1280 + (univ.sup fun x => (F.core.make.form x).prods.length) + (univ.sup fun x => (F.core.carry.form x).prods.length) +
  (univ.sup fun i => (F.core.upper i).prods.length) + (univ.sup fun x => (F.nonce.gates.form x).prods.length) +
  (univ.sup fun i => (F.nonce.out i).prods.length) + (univ.sup fun x => (F.kit.toss.form x).prods.length) +
  univ.sup fun x => (F.kit.add.form x).prods.length
/-- A bound on the number of rows. -/
def rows : ℕ := Fintype.card F.Spot + (F.most * F.e.groups * F.e.dealers * 3 + (2 + p.N * (parts F.deep + 1)))
/-- Enough layers for the bits of a dealer, enough pairs for the rows, and enough levels for the products. -/
structure Roomy : Prop where
  layers : F.most * F.e.groups * 23 + F.sums * 66 ≤ 2 ^ F.deep
  pairs : rows F ≤ Fintype.card F.A * Fintype.card F.B
  levels : rows F * products F < 8 ^ F.top

theorem card_lines : Fintype.card (F.setting C C').Line ≤ rows F := (card_line _).trans_eq (by
  simp only [rows, Fintype.card_prod, Fintype.card_fin, mul_assoc])

/-- A leaf without the column of its dealer. -/
abbrev Bare := (F.Index × Fin F.e.groups × Fin 23) ⊕ (Fin F.sums × Fin 23) ⊕ Fin F.sums × Fin 43
variable {F C C'}
def bare : (F.setting C C').Leaf → Bare F
  | .num c i => .inl (c.1, c.2.1, i) | .nu t i => .inr (.inl (t.2, i)) | .quot t i => .inr (.inr (t.2, i))
def position (F : Frame p) : Bare F → List.Vector Bool F.deep := epsilon Injective
theorem position_injective (h : Roomy F) : Injective (position F) := by
  obtain ⟨e⟩ : Nonempty (Bare F ↪ List.Vector Bool F.deep) := Embedding.nonempty_of_card_le (by
    have := h.layers
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_vector, Fintype.card_bool, ← mul_assoc]; omega)
  exact epsilon_spec (p := fun g : Bare F → List.Vector Bool F.deep => Injective g) ⟨e, e.injective⟩
/-- The leaves of a dealer. -/
def Own (o : F.Order) (j : p.Party) : (F.setting C C').Leaf → Prop
  | .num c i => (o.New c.1 (F.home c.2.1) ∧ o.dealer c = j) ∧ gammaWeight i ≠ 0
  | _ => True
theorem Own.eq {o : F.Order} {j} {l l' : (F.setting C C').Leaf} (h : Own o j l) (h' : Own o j l') (e : bare l = bare l') : l = l' := by
  rcases l with ⟨⟨a, g, d⟩, i⟩ | ⟨⟨u, t⟩, i⟩ | ⟨⟨u, t⟩, i⟩ <;> rcases l' with ⟨⟨a', g', d'⟩, i'⟩ | ⟨⟨u', t'⟩, i'⟩ | ⟨⟨u', t'⟩, i'⟩ <;>
    simp only [bare, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl, rfl⟩ := e
    obtain rfl : d = d' := (F.dealer o.crew o.turn a g).injective (h.1.2.trans h'.1.2.symm)
    rfl
  all_goals obtain ⟨rfl, rfl⟩ := e; rfl
/-- A bundle for some places, with their ways into its messages. -/
abbrev Bundles (F : Frame p) := (F.Spot → Option F.Bundle) × ((x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
/-- The layout, for distinct pairs `e` and the bundles `u`. -/
def packed (e : (F.setting C C').Line ↪ F.A × F.B) (u : Bundles F) (o : F.Order) : F.Layout C C' where
  panel _ := F.preparers o.crew
  wide := F.preparers o.crew
  narrow := F.preparers o.crew
  layers _ := F.deep
  leafAt j x := if h : ∃ l, Own o j l ∧ (position F (bare l)).toList = x then some h.choose else none
  lines := univ.toList
  pair l := ((e l).1, some (e l).2)
  scale _ _ := 1
  blocks | .odd _ => [] | _ => List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
/-- The layout with no bundle. -/
def layout (e : (F.setting C C').Line ↪ F.A × F.B) (o : F.Order) : F.Layout C C' := packed e (fun _ => none, fun _ _ => default) o

variable (e : (F.setting C C').Line ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
theorem uses_iff (j l) : (o.program' (packed e u o)).Uses j l ↔ Own o j l := by
  cases l <;> simp [Program.Uses, Own, Order.program']
theorem role_spec {x S φ} (h : o.role (packed e u o) x = .kept S φ ∨ ∃ how, o.role (packed e u o) x = .opened S φ how) :
    S = F.preparers o.crew ∧ φ.prods.length ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with ⟨c, i⟩ | ⟨a, g, x⟩ | a | ⟨a, j⟩ | ⟨a, i, x⟩ | ⟨a, i, x⟩ | ⟨a, i, b⟩ | ⟨a, i⟩ | ⟨a, i, b⟩ | ⟨a, c⟩ | ⟨a, x⟩ | ⟨a, b⟩ | a | ⟨a, x⟩ | ⟨a, v⟩ | ⟨a, v⟩ <;>
    simp only [Order.role] at h <;> split_ifs at h <;>
    rcases h with h | ⟨_, h⟩ <;> cases h <;> refine ⟨rfl, ?_⟩ <;>
    simp only [quad, squared, Order.coverForm, Order.differenceForm, List.length_map, List.length_finRange, List.length_cons, List.length_nil, products]
  · have := up (fun x => (F.core.make.form x).prods.length) x; omega
  · have := up (fun x => (F.core.carry.form x).prods.length) x; omega
  · have := up (fun x => (F.nonce.gates.form x).prods.length) x; omega
  · omega
  · omega
  · have := up (fun x => (F.nonce.out x).prods.length) b; omega
  · omega
  · have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · omega
  · omega
  · have := up (fun x => (F.kit.add.form x).prods.length) x; omega
theorem role_loose {x S φ v} (h : o.role (packed e u o) x = .loose S φ v) : S = F.preparers o.crew := by
  cases x <;> simp only [Order.role] at h <;> split_ifs at h <;> cases h <;> rfl

omit u o in
/-- The layouts meet the rules if their bundles do. -/
theorem packed_ok (ok : F.Ok) (room : Roomy F) (u : F.Order → Bundles F) (read)
    (hu : ∀ o : F.Order, let P := o.program' (packed e (u o) o); ∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) :
    Rules.Ok (F := F) (C := C) (C' := C') ⟨fun o => packed e (u o) o, read⟩ := by
  intro o _ P
  obtain ⟨-, many, -⟩ := ok.roles o.crew
  have few : p.f + 1 ≤ #(F.preparers o.crew) := by omega
  have one : 1 ≤ products F := by unfold products; omega
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    rw [z] at *; nlinarith
  have claims (n j φ) (h : P.claim n = some (j, φ)) : φ.prods.length ≤ products F := by
    simp only [P, Order.program'] at h
    split_ifs at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have : (F.core.upper n.2).prods.length ≤ univ.sup fun i => (F.core.upper i).prods.length := le_sup (f := fun i => (F.core.upper i).prods.length) (mem_univ _)
    simp only [quad, List.length_map, products]; omega
  have panel (x S φ) (h : P.role x = .kept S φ ∨ (∃ how, P.role x = .opened S φ how) ∨ ∃ v, P.role x = .loose S φ v) : S = F.preparers o.crew :=
    (or_assoc.2 h).elim (fun h => (role_spec e (u o) o h).1) fun ⟨_, h⟩ => role_loose e (u o) o h
  refine ⟨fun x S φ h => panel x S φ h ▸ ⟨Subset.rfl, few, fun _ => many⟩, ⟨Subset.rfl, many⟩, ⟨Subset.rfl, few⟩,
    fun j _ => ⟨le_rfl, fun x l h => ?_, fun l h => ?_⟩, ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩, fun c => ?_, fun c o' W v s => ?_,
    Proof.Plain.pairsSeparate _ P (fun _ l l' _ _ h => e.injective ?_) (fun _ _ _ => isUnit_one), hu o, nofun,
    Program.fair_first rfl rfl⟩
  · change dite _ _ _ = _ at h
    split_ifs at h with z
    exact (uses_iff e (u o) o j l).2 (Option.some.inj h ▸ z.choose_spec.1)
  · rw [uses_iff] at h
    have z : ∃ l', Own o j l' ∧ (position F (bare l')).toList = (position F (bare l)).toList := ⟨l, h, rfl⟩
    refine ⟨(position F (bare l)).toList, ⟨List.Vector.toList_length _, (dif_pos z).trans (congrArg some (z.choose_spec.1.eq h
      (position_injective room (List.Vector.toList_injective z.choose_spec.2))))⟩, fun x hx => ?_⟩
    have y := hx.2
    change dite _ _ _ = _ at y
    split_ifs at y with w
    exact (Option.some.inj y ▸ w.choose_spec.2).symm
  · have rep : (List.replicate F.top 8).length ≤ F.top ∧ ∀ b ∈ List.replicate F.top 8, 1 ≤ b ∧ b ≤ 8 :=
      ⟨by simp, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩
    rcases c with _ | _ | _ | _
    · exact ⟨rep.1, rep.2, fun _ => by simp [Rules.profile]⟩
    · exact ⟨Nat.zero_le _, fun b hb => absurd hb List.not_mem_nil, fun h => absurd rfl h⟩
    all_goals exact ⟨rep.1, rep.2, fun _ => by simp [Rules.profile]⟩
  · by_cases hc : c = .odd ()
    · subst hc
      have none' (s) : ¬ (P.into s (.odd ())).isSome := by cases s <;> simp [P, Order.program']
      have le := entries_le P (.odd ()) o' W v s 0 (row_prods_le P _ o' W v 0 (fun _ _ _ h => absurd h (none' _)) (fun _ _ _ h => absurd h (none' _))
        fun h => by cases h)
      rw [if_neg (show ¬ P.Folds (.odd ()) from fun h => h rfl)]
      exact .inl (List.eq_nil_of_length_eq_zero (by omega))
    · have b : P.blocks c = List.replicate F.top 8 := by rcases c with _ | _ | _ <;> first | rfl | exact absurd rfl hc
      have le := entries_le P c o' W v s _ (row_prods_le P c o' W v _ (fun _ _ _ _ h => (role_spec e (u o) o h).2) (fun n j φ _ => claims n j φ)
        fun _ _ => one)
      have n : P.lines.length ≤ rows F := (length_toList _).trans_le (card_lines F C C')
      rw [if_pos (show P.Folds c by rw [Program.Folds, b]; simpa using tall), b, List.prod_replicate]
      intro i hi
      have := room.levels
      exact ⟨i, ⟨by nlinarith [Nat.mul_le_mul_right (products F) n], rfl⟩, fun m hm => Option.some.inj hm.2⟩
  · have := Prod.mk.inj h
    exact Prod.ext this.1 (Option.some.inj this.2)

omit e u o in
theorem exists_pairs (room : Roomy F) (C : Finset p.Party) (C' : Sets p.Party p.f) : Nonempty ((F.setting C C').Line ↪ F.A × F.B) :=
  Embedding.nonempty_of_card_le ((card_lines F C C').trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
omit e u o in
/-- **Layouts exist** for each frame in bounds with enough room, and for each way to read replies. -/
theorem layouts_exist (ok : F.Ok) (room : Roomy F) (C : Finset p.Party) (C' : Sets p.Party p.f) (read) :
    ∃ layout, Rules.Ok (F := F) (C := C) (C' := C') ⟨layout, read⟩ :=
  ⟨_, packed_ok (exists_pairs room C C').some ok room (fun _ => (fun _ => none, fun _ _ => default)) read fun _ _ _ h => nomatch h⟩

/-- The frame with `t` levels and two vectors of `a` weights. -/
@[reducible] def resize (F : Frame p) (t a : ℕ) : Frame p := { F with top := t, A := Fin a, B := Fin a, left := inferInstance, right := inferInstance }
theorem rows_resize (F : Frame p) (t a : ℕ) : rows (resize F t a) = rows F := by
  have : Nat.card (resize F t a).Spot = Nat.card F.Spot :=
    (Nat.card_congr (proxy_equiv% (resize F t a).Spot).symm).trans (Nat.card_congr (proxy_equiv% F.Spot))
  simp only [rows, ← Nat.card_eq_fintype_card, this]
/-- Levels and pairs can be chosen large enough, with about the square root of the number of rows in each vector of weights. -/
theorem roomy_resize (F : Frame p) (h : F.most * F.e.groups * 23 + F.sums * 66 ≤ 2 ^ F.deep) :
    Roomy (resize F (Nat.log 8 (rows F * products F) + 1) (Nat.sqrt (rows F) + 1)) :=
  ⟨h, by rw [rows_resize, Fintype.card_fin]; exact (Nat.lt_succ_sqrt _).le,
    by rw [rows_resize]; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩

end MoulinCores.Run.Witness
