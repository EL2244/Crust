import MoulinTables.Statement.Engine.Translator
import MoulinCores.Witness.Engine.Packing

/-! # Layouts that meet the engine's rules exist

All preparers form each panel, each row has a pair of weights of its own, and the two rings of a batch fold by eight. Places of one kind, round and slot are
counted through, and each run of `w` of them may share a slot of one bundle. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness Frame
open MoulinCores.Run (quad squared)
open MoulinCores.Run.Witness (Packer rank rank_le rank_inj when_bundle joined_back)
variable {p : Profile} (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f)

/-- The largest number of products in a form. -/
def products : ℕ := 2816 + (univ.sup fun x => (F.wide.gates.form x).prods.length) + (univ.sup fun x => (F.narrow.gates.form x).prods.length) +
  (univ.sup fun x => (F.kit.toss.form x).prods.length) + (univ.sup fun x => (F.kit.cells.form x).prods.length) +
  (univ.sup fun i => (F.wide.out i).prods.length) + (univ.sup fun i => (F.narrow.out i).prods.length) + univ.sup fun i => (F.kit.low i).prods.length
/-- A plain name for each place. -/
abbrev Tag := Fin F.most × ((Fin (5 * 256) × (F.wide.gates.Gate ⊕ Bool × Fin 4 ⊕ Unit)) ⊕ (Fin (6 * 256) × (F.narrow.gates.Gate ⊕ Bool × Fin 5 ⊕ Unit)) ⊕
  F.kit.toss.Gate ⊕ F.kit.cells.Gate ⊕ Bool × Fin 15 ⊕ Fin 22 ⊕ Fin 256 ⊕ Unit)
def tag : F.Spot → Tag F
  | .wide a i x => (a, .inl (i, .inl x)) | .square (.mask (.wide a i b)) => (a, .inl (i, .inr (.inl (false, b))))
  | .lifted (.wide a i b) => (a, .inl (i, .inr (.inl (true, b)))) | .square (.sign a (.inl i)) => (a, .inl (i, .inr (.inr ())))
  | .narrow a i x => (a, .inr (.inl (i, .inl x))) | .square (.mask (.narrow a i b)) => (a, .inr (.inl (i, .inr (.inl (false, b)))))
  | .lifted (.narrow a i b) => (a, .inr (.inl (i, .inr (.inl (true, b))))) | .square (.sign a (.inr i)) => (a, .inr (.inl (i, .inr (.inr ()))))
  | .toss a x => (a, .inr (.inr (.inl x))) | .cells a x => (a, .inr (.inr (.inr (.inl x))))
  | .square (.mask (.low a b)) => (a, .inr (.inr (.inr (.inr (.inl (false, b)))))) | .lifted (.low a b) => (a, .inr (.inr (.inr (.inr (.inl (true, b))))))
  | .square (.cell a b) => (a, .inr (.inr (.inr (.inr (.inr (.inl b)))))) | .cover a c => (a, .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
  | .difference a => (a, .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
theorem card_spots : Fintype.card F.Spot ≤ Fintype.card (Tag F) := Fintype.card_le_of_injective (tag F) fun x y h => by
  rcases x with ((_ | _ | _) | ⟨_, _ | _⟩ | _) | _ | _ | _ | _ | (_ | _ | _) | _ | _ <;>
    rcases y with ((_ | _ | _) | ⟨_, _ | _⟩ | _) | _ | _ | _ | _ | (_ | _ | _) | _ | _ <;> cases h <;> rfl
/-- A bound on the number of rows. -/
def rows : ℕ := Fintype.card (Tag F) + (2 + p.N)
/-- Enough pairs for the rows, and enough levels for the products. -/
structure Roomy : Prop where
  pairs : rows F ≤ Fintype.card F.A * Fintype.card F.B
  levels : rows F * products F < 8 ^ F.top
theorem card_lines : Fintype.card (F.setting C C').Line ≤ rows F := (card_line _).trans (by
  have := card_spots F
  simp only [rows, parts, Fintype.card_eq_zero, Fintype.card_fin]; omega)

variable {F C C'}
/-- A bundle for some places, with their ways into its messages. -/
abbrev Bundles (F : Frame p) := (F.Spot → Option F.Bundle) × ((x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
/-- The layout, for distinct pairs `e` and the bundles `u`. -/
def packed (e : (F.setting C C').Line ↪ F.A × F.B) (u : Bundles F) : F.Layout C C' where
  panel _ := p.preparers
  wide := p.preparers
  narrow := p.preparers
  lines := univ.toList
  pair l := ((e l).1, some (e l).2)
  scale _ _ := 1
  blocks | .more true => [] | _ => List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
/-- No bundle. -/
def bare (F : Frame p) : Bundles F := (fun _ => none, fun _ _ => default)

variable (e : (F.setting C C').Line ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
theorem role_spec {x S φ} (h : o.role (packed e u) x = .kept S φ ∨ ∃ how, o.role (packed e u) x = .opened S φ how) :
    S = p.preparers ∧ φ.prods.length ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with r | ⟨a, i, x⟩ | ⟨a, i, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | (⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩) | ⟨a, c⟩ | a <;>
    simp only [Order.role] at h <;> split_ifs at h <;>
    rcases h with h | ⟨_, h⟩ <;> cases h <;> refine ⟨rfl, ?_⟩ <;>
    simp only [quad, squared, coverForm, differenceForm, liftedForm, List.length_map, List.length_append, List.length_finRange, List.length_cons,
      List.length_nil, products]
  · omega
  · have := up (fun x => (F.wide.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.narrow.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.cells.form x).prods.length) x; omega
  · have := up (fun x => (F.wide.out x).prods.length) b; omega
  · have := up (fun x => (F.narrow.out x).prods.length) b; omega
  · have := up (fun x => (F.kit.low x).prods.length) b; omega
  · omega
  · omega

omit u o in
/-- The layouts meet the rules if their bundles do. -/
theorem packed_ok (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (u : F.Order → Bundles F) (read)
    (hu : ∀ o : F.Order, let P := o.program (packed e (u o)); ∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) :
    Rules.Ok (F := F) (C := C) (C' := C') ⟨fun o => packed e (u o), read⟩ := by
  intro o _ P
  have few : p.f + 1 ≤ #p.preparers := by omega
  have one : 1 ≤ products F := by unfold products; omega
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    rw [z] at *; nlinarith
  refine ⟨fun x S φ h => (role_spec e (u o) o h).1 ▸ ⟨Subset.rfl, few, fun _ => many⟩, ⟨Subset.rfl, many⟩, ⟨Subset.rfl, few⟩,
    ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ?_, fun c o' W v s => ?_,
    Proof.Plain.pairsSeparate _ P (fun _ l l' _ _ h => e.injective ?_) (fun _ _ _ => isUnit_one), hu o, Program.fair_first rfl rfl,
    fun x _ => by cases x <;> first | exact ⟨.two, rfl⟩ | exact ⟨.more false, rfl⟩, fun z => z rfl⟩
  · rcases c with _ | m | _ | _
    exacts [⟨(List.length_replicate ..).le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩, m.elim,
      ⟨(List.length_replicate ..).le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩, ⟨Nat.zero_le _, nofun⟩]
  · by_cases z : c = .more true
    · subst z
      refine (if_neg fun z => z rfl).mpr (.inl (List.flatMap_eq_nil_iff.2 fun l _ => ?_))
      rw [Proof.Plain.row_of_not_lies fun h => ?_]; · rfl
      cases l with
      | place x => have := h.2; cases x <;> exact absurd this Bool.false_ne_true
      | claim n => exact n.elim
      | _ => cases h.1
    have b : P.blocks c = List.replicate F.top 8 := by rcases c with _ | m | _ | _; exacts [rfl, rfl, rfl, absurd rfl z]
    have le := entries_le P c o' W v s _ (row_prods_le P c o' W v _ (fun _ _ _ _ h => (role_spec e (u o) o h).2) (fun n => n.elim) fun _ _ => one)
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
/-- **Layouts exist** for each frame with `2f + 1` preparers and enough room, and for each way to read replies. -/
theorem layouts_exist (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (C : Finset p.Party) (C' : Sets p.Party p.f) (read) :
    ∃ layout, Rules.Ok (F := F) (C := C) (C' := C') ⟨layout, read⟩ :=
  ⟨_, packed_ok (exists_pairs room C C').some many room (fun _ => bare F) read fun _ _ _ h => nomatch h⟩

/-- The frame with `t` levels and two vectors of `a` weights. -/
@[reducible] def resize (F : Frame p) (t a : ℕ) : Frame p := { F with top := t, A := Fin a, B := Fin a, left := inferInstance, right := inferInstance }
theorem rows_resize (F : Frame p) (t a : ℕ) : rows (resize F t a) = rows F := rfl
/-- Levels and pairs can be chosen large enough. -/
theorem roomy_resize (F : Frame p) : Roomy (resize F (Nat.log 8 (rows F * products F) + 1) (Nat.sqrt (rows F) + 1)) :=
  ⟨by rw [rows_resize, Fintype.card_fin]; exact (Nat.lt_succ_sqrt _).le, by rw [rows_resize]; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-! ## Bundles -/
section Packing
omit e u o
variable {w : ℕ} [NeZero w]
/-- The frame whose bundles are named by a kind, a round and a number. -/
@[reducible] def repack (F : Frame p) (K : ∀ s, Packer (F.kind s) w) (n : ℕ) : Frame p :=
  { F with Bundle := Sort' p × Fin n × Fin n, bundles := inferInstance, carrier := fun b => (K b.1).carrier }
variable {K : ∀ s, Packer (F.kind s) w} {n : ℕ} (e : ((repack F K n).setting C C').Line ↪ F.A × F.B) (o : (repack F K n).Order)
/-- The number of a place among those of its kind, round and slot. -/
def count : (repack F K n).Spot → ℕ := rank fun x => (x.sort, x.round, slotOf x.item)
/-- The bundles of a request. -/
def bundles : Bundles (repack F K n) :=
  (fun x => if h : o.Has x.item ∧ x.round < n ∧ count x / w < n then some (x.sort, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) else none,
    fun x b => if h : x.sort = b.1 then (h ▸ (K x.sort).pack (.ofNat w (count x)) : (F.kind x.sort).Pack (K b.1).carrier) else default)
/-- The program with these bundles. -/
abbrev full := o.program (packed e (bundles o))
variable {e o}
theorem checked_iff (x) : (full e o).Checked x ↔ o.Has x.item := by
  refine ⟨fun h => by_contra fun z => ?_, fun h => ?_⟩
  · have : (full e o).role x = .idle := if_neg z
    rcases h with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> cases this.symm.trans h
  · cases x <;> first | exact .inl ⟨_, _, if_pos h⟩ | exact .inr ⟨_, _, _, if_pos h⟩
theorem bundle_spec {x b} (h : (full e o).bundle x = some b) : o.Has x.item ∧ x.sort = b.1 ∧ x.round = b.2.1 ∧ count x / w = b.2.2 := by
  change dite _ _ _ = _ at h
  split_ifs at h with z
  cases h
  exact ⟨z.1, rfl, rfl, rfl⟩
theorem round_bundle {x b} (h : (full e o).bundle x = some b) : (full e o).round x = (full e o).when (.bundle b) := by
  have r {y} (hy : (full e o).bundle y = some b) : (full e o).round y = b.2.1 := (if_pos (bundle_spec hy).1).trans (bundle_spec hy).2.2.1
  exact when_bundle _ h fun y hy => (r hy).trans (r h).symm
/-- With enough names, each kept or open place is packed. -/
theorem all_packed (l₁ : F.wide.gates.Layered) (l₂ : F.narrow.gates.Layered) (l₃ : F.kit.toss.Layered) (l₄ : F.kit.cells.Layered)
    (many : Fintype.card (Tag F) < n) (long : F.depth < n) {x} (h : (full e o).Checked x) : ((full e o).bundle x).isSome := by
  have a : count x / w < n := (Nat.div_le_self _ _).trans_lt (((rank_le _ x).trans (card_spots _)).trans_lt many)
  have b : x.round < n := by
    unfold Frame.depth at long
    rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (_ | _ | _) | _ | _ <;> simp only [Spot.round] <;>
      first | omega | (have := (l₁ x).2.1; omega) | (have := (l₂ x).2.1; omega) | (have := (l₃ x).2.1; omega) | (have := (l₄ x).2.1; omega)
  exact (congrArg Option.isSome (dif_pos ⟨(checked_iff x).1 h, b, a⟩)).trans rfl
/-- The values of packed places read back from the element of their slot. -/
theorem reads_back (bit : (K .bit).Reads) (ring : ∀ m, (K (.ring m)).Reads) :
    ∃ back : (x : (repack F K n).Spot) → (b : (repack F K n).Bundle) → (K b.1).carrier.T → (F.kind x.sort).V,
      ∀ x b, (full e o).bundle x = some b → ∀ τ : (repack F K n).Values,
        back x b ((full e o).joined b (fun y => (F.kind _).up (τ y)) ((full e o).maskSlot x)) = τ x := by
  refine ⟨fun x b y => if h : b.1 = x.sort then h ▸ (K b.1).back (.ofNat w (count x)) y else 0, fun x ⟨s, r⟩ hx τ => ?_⟩
  obtain ⟨cx, rfl, rx, nx⟩ := bundle_spec hx
  have rd : (K x.sort).Reads := by cases x <;> first | exact bit | exact ring _
  have off (s s' : Sort' p) (h : s' = s) (rd : (K s).Reads) (c c' v) (ne : c ≠ c') :
      (K s).back c ((h ▸ (K s').pack c' : (F.kind s').Pack (K s).carrier).map ((F.kind s').up v)) = 0 := by subst h; exact (rd c c' v).trans (if_neg ne)
  refine (dif_pos rfl).trans ((joined_back (full e o) ((K x.sort).back (.ofNat w (count x))) _ hx fun y ne hy sy => ?_).trans ?_)
  swap
  · exact (congrArg (fun a : (F.kind x.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos rfl)).trans ((rd _ _ _).trans (if_pos rfl))
  · obtain ⟨-, ky, ry, ny⟩ := bundle_spec hy
    refine (congrArg (fun a : (F.kind y.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos ky)).trans
      (off _ _ ky rd _ _ _ fun z => ne (rank_inj (fun x : (repack F K n).Spot => (x.sort, x.round, slotOf x.item)) (Prod.ext ky (Prod.ext (ry.trans rx.symm) sy)) ?_))
    have m : count x % w = count y % w := congrArg Fin.val z
    change count y = count x
    rw [← Nat.div_add_mod (count y) w, ← Nat.div_add_mod (count x) w, ny, nx, m]
end Packing

end MoulinTables.Run.Witness
