import RobustTables.Statement.Batches.Translator
import MoulinTables.Witness.Engine.Layouts

/-! # Layouts for each set of preparers

The preparers of a request form each panel, each row has a pair of weights of its own, and the two rings of a batch fold by eight. Places are packed if `3f + 1` or more prepare. -/
noncomputable section
namespace RobustTables.Batch.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Witness MoulinTables MoulinTables.Run
open MoulinTables.Run.Frame hiding upWire bitWire nonceWire differenceForm matching Rules
open MoulinTables.Run.Witness (Bundles packed Roomy rows products card_lines repack count bundles bundle_spec all_packed checked_iff)
open MoulinCores.Run.Witness (Packer rank_inj when_bundle joined_back)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- The layout for the preparers `S`, distinct pairs `e` and the bundles `u`. -/
def laid (e : (F.setting C C').Line ↪ F.A × F.B) (u : Bundles F) (S : Finset p.Party) : F.Layout C C' :=
  { packed e u with panel := fun _ => S, wide := S, narrow := S }
variable (e : (F.setting C C').Line ↪ F.A × F.B)
theorem role_spec (u : Bundles F) (o : Request F) {x S φ} (h : o.role (laid e u o.crew) x = .kept S φ ∨ ∃ how, o.role (laid e u o.crew) x = .opened S φ how) :
    S = o.crew ∧ φ.prods.length ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with r | ⟨a, i, x⟩ | ⟨a, i, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | (⟨a, i, b⟩ | ⟨a, i, b⟩ | ⟨a, b⟩) | ⟨a, c⟩ | a <;>
    simp only [Request.role, Order.role] at h <;> (try split_ifs at h) <;>
    rcases h with h | ⟨_, h⟩ <;> cases h <;> refine ⟨rfl, ?_⟩ <;>
    simp only [MoulinCores.Run.quad, MoulinCores.Run.squared, differenceForm, liftedForm, List.length_map, List.length_cons, List.length_nil, products]
  · omega
  · have := up (fun x => (F.wide.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.narrow.gates.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · have := up (fun x => (F.kit.cells.form x).prods.length) x; omega
  · have := up (fun x => (F.wide.out x).prods.length) b; omega
  · have := up (fun x => (F.narrow.out x).prods.length) b; omega
  · have := up (fun x => (F.kit.low x).prods.length) b; omega
  · omega

/-- The layouts meet the rules if their bundles do. -/
theorem laid_ok (hT : 2 * p.f + 1 ≤ p.T) (room : Roomy F) (u : Request F → Bundles F) (decode read)
    (hu : ∀ o : Request F, let P := o.program (laid e (u o) o.crew); ∀ x b, P.bundle x = some b → P.Spare ∧ P.Checked x ∧ P.round x = P.when (.bundle b)) :
    Rules.Ok (F := F) (C := C) (C' := C') ⟨decode, fun o => laid e (u o) o.crew, read⟩ := by
  intro o fits P
  have many : 2 * p.f + 1 ≤ #o.crew := hT.trans fits.2.1
  have few : p.f + 1 ≤ #o.crew := by omega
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

omit e in
/-- The place is in use. A batch has no place for `e_u`. -/
def InUse (o : Request F) (x : F.Spot) : Prop := o.Has x.item ∧ ∀ a c, x ≠ .cover a c
omit e in
theorem checked_use (o : Request F) (L : F.Layout C C') (x) : (o.program L).Checked x ↔ InUse o x := by
  refine ⟨fun h => by_contra fun z => ?_, fun h => ?_⟩
  · have : (o.program L).role x = .idle := by
      cases x
      all_goals first | exact if_neg fun h => z ⟨h, nofun⟩ | rfl
    rcases h with ⟨S, φ, h⟩ | ⟨_, S, φ, h⟩ <;> cases this.symm.trans h
  · cases x
    all_goals first | exact .inl ⟨_, _, if_pos h.1⟩ | exact .inr ⟨_, _, _, if_pos h.1⟩ | exact absurd rfl (h.2 _ _)
omit e in
theorem round_use {o : Request F} (L : F.Layout C C') {x} (h : InUse o x) : (o.program L).round x = x.round := by
  cases x
  all_goals first | exact if_pos h.1 | exact absurd rfl (h.2 _ _)

/-! ## Bundles -/
section Packing
omit e
variable {w : ℕ} [NeZero w] {K : ∀ s, Packer (F.kind s) w} {n : ℕ} (e : ((repack F K n).setting C C').Line ↪ F.A × F.B) (o : Request (repack F K n))
/-- The bundles of a request. -/
def bundled : Bundles (repack F K n) :=
  (fun x => if 3 * p.f + 1 ≤ #o.crew ∧ ∀ a c, x ≠ .cover a c then (bundles o.toOrder).1 x else none, (bundles o.toOrder).2)
/-- The program with these bundles. -/
abbrev full := o.program (laid e (bundled o) o.crew)
variable {e o}
theorem bundled_spec {x b} (h : (full e o).bundle x = some b) :
    3 * p.f + 1 ≤ #o.crew ∧ InUse o x ∧ x.sort = b.1 ∧ x.round = b.2.1 ∧ count x / w = b.2.2 := by
  change ite _ _ _ = _ at h
  split_ifs at h with z
  have := bundle_spec (e := e) h
  exact ⟨z.1, ⟨this.1, z.2⟩, this.2⟩
theorem round_bundled {x b} (h : (full e o).bundle x = some b) : (full e o).round x = (full e o).when (.bundle b) := by
  have r {y} (hy : (full e o).bundle y = some b) : (full e o).round y = b.2.1 := (round_use _ (bundled_spec hy).2.1).trans (bundled_spec hy).2.2.2.1
  exact when_bundle _ h fun y hy => (r hy).trans (r h).symm
/-- With enough names, a place in use is packed exactly if `3f + 1` or more prepare. -/
theorem packed_iff (ok : F.Ok) (many : Fintype.card (Run.Witness.Tag F) < n) (long : F.depth < n) {x} (h : InUse o x) :
    ((full e o).bundle x).isSome ↔ 3 * p.f + 1 ≤ #o.crew := by
  refine ⟨fun z => ?_, fun z => ?_⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 z
    exact (bundled_spec hb).1
  · exact (congrArg Option.isSome (if_pos ⟨z, h.2⟩)).trans (all_packed (e := e) ok.circuits.1.1 ok.circuits.2.1.1 ok.circuits.2.2.layered.1
      ok.circuits.2.2.layered.2 many long ((checked_iff x).2 h.1))
/-- The values of packed places read back from the element of their slot. -/
theorem reads_back (bit : (K .bit).Reads) (ring : ∀ m, (K (.ring m)).Reads) :
    ∃ back : (x : (repack F K n).Spot) → (b : (repack F K n).Bundle) → (K b.1).carrier.T → (F.kind x.sort).V,
      ∀ x b, (full e o).bundle x = some b → ∀ τ : (repack F K n).Values,
        back x b ((full e o).joined b (fun y => (F.kind _).up (τ y)) ((full e o).maskSlot x)) = τ x := by
  refine ⟨fun x b y => if h : b.1 = x.sort then h ▸ (K b.1).back (.ofNat w (count x)) y else 0, fun x ⟨s, r⟩ hx τ => ?_⟩
  obtain ⟨-, cx, rfl, rx, nx⟩ := bundled_spec hx
  have rd : (K x.sort).Reads := by cases x <;> first | exact bit | exact ring _
  have off (s s' : Sort' p) (h : s' = s) (rd : (K s).Reads) (c c' v) (ne : c ≠ c') :
      (K s).back c ((h ▸ (K s').pack c' : (F.kind s').Pack (K s).carrier).map ((F.kind s').up v)) = 0 := by subst h; exact (rd c c' v).trans (if_neg ne)
  refine (dif_pos rfl).trans ((joined_back (full e o) ((K x.sort).back (.ofNat w (count x))) _ hx fun y ne hy sy => ?_).trans ?_)
  swap
  · exact (congrArg (fun a : (F.kind x.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos rfl)).trans ((rd _ _ _).trans (if_pos rfl))
  · obtain ⟨-, -, ky, ry, ny⟩ := bundled_spec hy
    refine (congrArg (fun a : (F.kind y.sort).Pack (K x.sort).carrier => (K x.sort).back _ (a.map _)) (dif_pos ky)).trans
      (off _ _ ky rd _ _ _ fun z => ne (rank_inj (fun x : (repack F K n).Spot => (x.sort, x.round, slotOf x.item)) (Prod.ext ky (Prod.ext (ry.trans rx.symm) sy)) ?_))
    have m : count x % w = count y % w := congrArg Fin.val z
    change count y = count x
    rw [← Nat.div_add_mod (count y) w, ← Nat.div_add_mod (count x) w, ny, nx, m]
end Packing

end RobustTables.Batch.Witness
