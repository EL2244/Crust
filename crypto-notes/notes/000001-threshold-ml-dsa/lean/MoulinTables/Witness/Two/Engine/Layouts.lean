import MoulinTables.Proof.Two.Engine.Deployed
import MoulinCores.Witness.Engine.Packing

/-! # Plans that meet the engine's rules exist in two rounds

All preparers form each panel, and each row has a pair of weights of its own. The rings for bits and for values modulo powers of 2 fold by eight, and the
field for residues modulo `P` does not fold. Places of one kind, round and slot are counted through, and each run of `w` of them may share a slot of one
bundle. Residues modulo `P` are not packed. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness _root_.MoulinTables.Two.Run.Frame
open MoulinCores.Run.Witness (Packer rank rank_le rank_inj joined_back)
variable {p : Profile} (F : Frame p)

/-- The largest number of products in a form. -/
def products : ℕ := 2816 + (univ.sup fun x => (F.wide.gates.form x).prods.length) + (univ.sup fun x => (F.narrow.gates.form x).prods.length) +
  (univ.sup fun x => (F.kit.toss.form x).prods.length) + (univ.sup fun x => (F.kit.cells.form x).prods.length) +
  (univ.sup fun i => (F.wide.out i).prods.length) + (univ.sup fun i => (F.narrow.out i).prods.length) + univ.sup fun i => (F.kit.low i).prods.length
/-- A plain name for each place. -/
abbrev Tag := Fin F.most × ((Fin (5 * 256) × (F.wide.gates.Gate ⊕ Bool × Fin 4 ⊕ Unit)) ⊕ (Fin (6 * 256) × (F.narrow.gates.Gate ⊕ Bool × Fin 5 ⊕ Unit)) ⊕
  F.kit.toss.Gate ⊕ F.kit.cells.Gate ⊕ Bool × Fin p.row.lowBits ⊕ Fin 22 ⊕ Fin 256 ⊕ Unit ⊕ Fin 128)
def tag : F.Spot → Tag F
  | .wide a i x => (a, .inl (i, .inl x)) | .square (.mask (.wide a i b)) => (a, .inl (i, .inr (.inl (false, b))))
  | .lifted (.wide a i b) => (a, .inl (i, .inr (.inl (true, b)))) | .square (.sign a (.inl i)) => (a, .inl (i, .inr (.inr ())))
  | .narrow a i x => (a, .inr (.inl (i, .inl x))) | .square (.mask (.narrow a i b)) => (a, .inr (.inl (i, .inr (.inl (false, b)))))
  | .lifted (.narrow a i b) => (a, .inr (.inl (i, .inr (.inl (true, b))))) | .square (.sign a (.inr i)) => (a, .inr (.inl (i, .inr (.inr ()))))
  | .toss a x => (a, .inr (.inr (.inl x))) | .cells a x => (a, .inr (.inr (.inr (.inl x))))
  | .square (.mask (.low a b)) => (a, .inr (.inr (.inr (.inr (.inl (false, b)))))) | .lifted (.low a b) => (a, .inr (.inr (.inr (.inr (.inl (true, b))))))
  | .square (.cell a b) => (a, .inr (.inr (.inr (.inr (.inr (.inl b)))))) | .cover a c => (a, .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))))
  | .difference a => (a, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
  | .gram a i => (a, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))))
theorem card_spots : Fintype.card F.Spot ≤ Fintype.card (Tag F) := Fintype.card_le_of_injective (tag F) fun x y h => by
  rcases x with ((_ | _ | _) | ⟨_, _ | _⟩ | _) | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    rcases y with ((_ | _ | _) | ⟨_, _ | _⟩ | _) | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;> cases h <;> rfl
/-- A bound on the number of rows. -/
def rows : ℕ := Fintype.card (Tag F) + 1
/-- Enough pairs for the rows, and enough levels for the products. -/
structure Roomy : Prop where
  pairs : rows F ≤ Fintype.card F.A * Fintype.card F.B
  levels : rows F * products F < 8 ^ F.top

variable {F}
/-- A bundle for some places, with their ways into its messages. -/
abbrev Bundles (F : Frame p) := (F.Spot → Option F.Bundle) × ((x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
/-- No bundle. -/
def bare (F : Frame p) : Bundles F := (fun _ => none, fun _ _ => default)
/-- The plan, for distinct pairs `e` and the bundles `u`. -/
def plan (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) : F.Plan where
  panel _ := p.preparers
  rows := univ.toList
  pair x := ((e x).1, some (e x).2)
  scale _ _ := 1
  blocks c := if c = some true then [] else List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
  spare := ((e none).1, none)
theorem products_le (x : F.Spot) : x.products ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩) | _ | _ | _ <;> simp only [Spot.products, products]
  · omega
  · have := up (fun x => (F.wide.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.narrow.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.cells.form x).prods.length) x; omega
  · have := up (fun x => (F.wide.out x).prods.length) x; omega
  · have := up (fun x => (F.narrow.out x).prods.length) x; omega
  · have := up (fun x => (F.kit.low x).prods.length) x; omega
  all_goals omega
theorem exists_pairs (room : Roomy F) : Nonempty (Option F.Spot ↪ F.A × F.B) := Embedding.nonempty_of_card_le (by
  have := card_spots F; have := room.pairs
  rw [Fintype.card_option, Fintype.card_prod]; unfold rows at this; omega)
/-- The plan meets the rules if its bundles do. -/
theorem plan_ok (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
    (hu : ∀ x b, u.1 x = some b → F.Spare ∧ o.Has x.index ∧ ∀ y, u.1 y = some b → y.round = x.round) : (plan e u).Ok o := by
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    have : 1 ≤ products F := by unfold products; omega
    rw [z] at *; nlinarith
  refine ⟨fun _ _ => ⟨Subset.rfl, le_trans (by omega) many, fun _ => many⟩, ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ?_, fun c s => ?_, fun c a => ⟨⊤, ?_⟩, hu, fun _ => ext_mean fun _ => by simp [plan, mean_unif_prod]⟩
  · simp only [plan]; split_ifs
    · exact ⟨Nat.zero_le _, nofun⟩
    · exact ⟨(List.length_replicate ..).le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩
  · intro n
    by_cases z : c = some true
    · rw [if_neg fun h => h (if_pos z)]
      refine .inl (List.sum_eq_zero fun m hm => ?_)
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
      split_ifs with y
      · have := y.1.2.trans z
        cases x <;> first | rfl | cases this
      · rfl
    have b : (plan e u).blocks c = List.replicate F.top 8 := if_neg z
    have le : n ≤ rows F * products F := (List.sum_le_card_nsmul _ (products F) fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; split_ifs; exacts [products_le _, Nat.zero_le _]).trans (by
        rw [List.length_map, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((length_toList _).trans_le ((card_spots F).trans (Nat.le_add_right _ _))))
    rw [if_pos (by rw [b]; simpa using tall), b, List.prod_replicate]
    exact fun i hi => ⟨i, ⟨(hi.trans le).trans_lt room.levels, rfl⟩, fun m hm => Option.some.inj hm.2⟩
  · have : Subsingleton {x // o.Checks c x ∧ (plan e u).pair x = a} := ⟨fun l l' => Subtype.ext (Option.some.inj (e.injective (by
      have := Prod.mk.inj (l.2.2.trans l'.2.2.symm)
      exact Prod.ext this.1 (Option.some.inj this.2))))⟩
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fintype.sum_subsingleton _ i] at hg
    exact Subtype.ext ((mul_one _).symm.trans hg)
/-- **Layouts exist** for each frame with `2f + 1` preparers and enough room, and for each way to read replies. -/
theorem layouts_exist (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (C : Finset p.Party) (C' : Sets p.Party p.f) (read) :
    ∃ layout, Rules.Ok (F := F) (C := C) (C' := C') ⟨layout, read⟩ :=
  let ⟨e⟩ := exists_pairs room
  ⟨_, Deploy.rules_ok (D := ⟨fun _ => plan e (bare F), fun _ _ _ _ _ => none⟩) many fun o _ => plan_ok many room e _ o nofun⟩

/-- The frame with `t` levels and two vectors of `a` weights. -/
@[reducible] def resize (F : Frame p) (t a : ℕ) : Frame p := { F with top := t, A := Fin a, B := Fin a, left := inferInstance, right := inferInstance }
theorem rows_resize (F : Frame p) (t a : ℕ) : rows (resize F t a) = rows F := rfl
/-- Levels and pairs can be chosen large enough. -/
theorem roomy_resize (F : Frame p) : Roomy (resize F (Nat.log 8 (rows F * products F) + 1) (Nat.sqrt (rows F) + 1)) :=
  ⟨by rw [rows_resize, Fintype.card_fin]; exact (Nat.lt_succ_sqrt _).le, by rw [rows_resize]; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩

/-! ## Bundles -/
section Packing
variable {w : ℕ} [NeZero w]
/-- The frame whose bundles are named by a kind, a round and a number. -/
@[reducible] def repack (F : Frame p) (K : ∀ s, Packer (F.kind s) w) (n : ℕ) : Frame p :=
  { F with Bundle := Sort' p × Fin n × Fin n, bundles := inferInstance, carrier := fun b => (K b.1).carrier }
variable {K : ∀ s, Packer (F.kind s) w} {n : ℕ} (o : (repack F K n).Order)
/-- The number of a place among those of its kind, round and slot. -/
def count : (repack F K n).Spot → ℕ := rank fun x => (x.sort, x.round, x.slot)
/-- The bundles of a request. -/
def bundles : Bundles (repack F K n) :=
  (fun x => if h : (o.Has x.index ∧ x.ring ≠ some true) ∧ x.round < n ∧ count x / w < n then some (x.sort, ⟨_, h.2.1⟩, ⟨_, h.2.2⟩) else none,
    fun x b => if h : x.sort = b.1 then (h ▸ (K x.sort).pack (.ofNat w (count x)) : (F.kind x.sort).Pack (K b.1).carrier) else default)
variable {o}
theorem bundle_spec {x b} (h : (bundles o).1 x = some b) :
    (o.Has x.index ∧ x.ring ≠ some true) ∧ x.sort = b.1 ∧ x.round = b.2.1 ∧ count x / w = b.2.2 := by
  change dite _ _ _ = _ at h
  split_ifs at h with z
  cases h
  exact ⟨z.1, rfl, rfl, rfl⟩
/-- The bundles meet the rules if the preparers are enough for the slots. -/
theorem bundles_ok (spare : (repack F K n).Spare) (x b) (h : (bundles o).1 x = some b) :
    (repack F K n).Spare ∧ o.Has x.index ∧ ∀ y, (bundles o).1 y = some b → y.round = x.round :=
  ⟨spare, (bundle_spec h).1.1, fun _ hy => (bundle_spec hy).2.2.1.trans (bundle_spec h).2.2.1.symm⟩
/-- With enough names, each place in use is packed, but for the residues modulo `P`. -/
theorem all_packed (l₁ : F.wide.gates.Layered) (l₂ : F.narrow.gates.Layered) (l₃ : F.kit.toss.Layered) (l₄ : F.kit.cells.Layered)
    (many : Fintype.card (Tag F) < n) (long : F.depth < n) (x) : ((bundles o).1 x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true := by
  refine ⟨fun h => let ⟨_, h⟩ := Option.isSome_iff_exists.1 h; (bundle_spec h).1, fun h => ?_⟩
  have a : count x / w < n := (Nat.div_le_self _ _).trans_lt (((rank_le _ x).trans (card_spots _)).trans_lt many)
  have b : x.round < n := by
    unfold Frame.depth at long
    rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (_ | _ | _) | _ | _ | _ <;> simp only [Spot.round] <;>
      first | omega | (have := (l₁ x).2.1; omega) | (have := (l₂ x).2.1; omega) | (have := (l₃ x).2.1; omega) | (have := (l₄ x).2.1; omega)
  exact (congrArg Option.isSome (dif_pos ⟨h, b, a⟩)).trans rfl
/-- The values of packed places read back from the element of their slot. -/
theorem reads_back (bit : (K .bit).Reads) (ring : ∀ m, (K (.ring m)).Reads) (e : Option (repack F K n).Spot ↪ F.A × F.B) (C C') :
    let P := o.program ((plan e (bundles o)).at C C')
    ∃ back : (x : (repack F K n).Spot) → (b : (repack F K n).Bundle) → (K b.1).carrier.T → (F.kind x.sort).V,
      ∀ x b, P.bundle x = some b → ∀ τ : (repack F K n).Values, back x b (P.joined b (fun y => (F.kind _).up (τ y)) (P.maskSlot x)) = τ x := by
  intro P
  refine ⟨fun x b y => if h : b.1 = x.sort then h ▸ (K b.1).back (.ofNat w (count x)) y else 0, fun x ⟨s, r⟩ hx τ => ?_⟩
  obtain ⟨cx, rfl, rx, nx⟩ := bundle_spec hx
  have rd : (K x.sort).Reads := by cases x <;> first | exact bit | exact ring _ | exact absurd rfl cx.2
  have off (s s' : Sort' p) (h : s' = s) (rd : (K s).Reads) (c c' v) (ne : c ≠ c') :
      (K s).back c ((h ▸ (K s').pack c' : (F.kind s').Pack (K s).carrier).map ((F.kind s').up v)) = 0 := by subst h; exact (rd c c' v).trans (if_neg ne)
  refine (dif_pos rfl).trans ((joined_back P ((K x.sort).back (.ofNat w (count x))) _ hx fun y ne hy sy => ?_).trans ?_)
  swap
  · exact (congrArg (fun a : (F.kind x.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos rfl)).trans ((rd _ _ _).trans (if_pos rfl))
  · obtain ⟨-, ky, ry, ny⟩ := bundle_spec hy
    refine (congrArg (fun a : (F.kind y.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos ky)).trans
      (off _ _ ky rd _ _ _ fun z => ne (rank_inj (fun x : (repack F K n).Spot => (x.sort, x.round, x.slot)) (Prod.ext ky (Prod.ext (ry.trans rx.symm) sy)) ?_))
    have m : count x % w = count y % w := congrArg Fin.val z
    change count y = count x
    rw [← Nat.div_add_mod (count y) w, ← Nat.div_add_mod (count x) w, ny, nx, m]
end Packing

end MoulinTables.Two.Run.Witness
