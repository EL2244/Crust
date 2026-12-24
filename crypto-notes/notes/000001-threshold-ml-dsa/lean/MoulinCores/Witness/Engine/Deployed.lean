import MoulinCores.Proof.Engine.Deployed
import MoulinCores.Witness.Engine.Nine

/-! # A deployment in bounds exists on the row 17 of 25

The plan is that of `Layouts`, in plain types. -/
noncomputable section
namespace MoulinCores.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
namespace Plain
variable {p : Profile} {F : Frame p}

def bareLeaf : F.Leaf → Bare F | .num c i => .inl (c.1, c.2.1, i) | .nu t i => .inr (.inl (t, i)) | .quot t i => .inr (.inr (t, i))
theorem owns_eq {o : F.Order} {j} {l l' : F.Leaf} (h : o.Owns j l) (h' : o.Owns j l') (e : bareLeaf l = bareLeaf l') : l = l' := by
  rcases l with ⟨⟨a, g, d⟩, i⟩ | ⟨t, i⟩ | ⟨t, i⟩ <;> rcases l' with ⟨⟨a', g', d'⟩, i'⟩ | ⟨t', i'⟩ | ⟨t', i'⟩ <;>
    simp only [bareLeaf, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl, rfl⟩ := e
    obtain rfl : d = d' := (F.dealer o.crew o.turn a g).injective (h.2.trans h'.2.symm)
    rfl
  all_goals obtain ⟨rfl, rfl⟩ := e; rfl
instance : Fintype F.Row := Fintype.ofEquiv _ (proxy_equiv% F.Row)
theorem card_rows : Fintype.card F.Row ≤ rows F := by
  let code : F.Row → F.Spot ⊕ (F.Column × Fin 3) ⊕ Bool ⊕ p.Party × Option (Fin (parts F.deep))
    | .place x => .inl x | .claim c => .inr (.inl c) | .coin b => .inr (.inr (.inl b)) | .layer j i => .inr (.inr (.inr (j, some i)))
    | .leaves j => .inr (.inr (.inr (j, none)))
  refine (Fintype.card_le_of_injective code fun a b h => ?_).trans_eq (by simp [rows, mul_assoc])
  cases a <;> cases b <;> simp_all [code]
/-- The plan, for distinct pairs `e` and the bundles `u`. -/
def plan (e : F.Row ↪ F.A × F.B) (u : Bundles F) (o : F.Order) : F.Plan where
  panel _ := F.preparers o.crew
  wide := F.preparers o.crew
  narrow := F.preparers o.crew
  layers _ := F.deep
  leafAt j x := if h : ∃ l, o.Owns j l ∧ (position F (bareLeaf l)).toList = x then some h.choose else none
  rows := univ.toList
  pair l := ((e l).1, some (e l).2)
  scale _ _ := 1
  blocks | .odd _ => [] | _ => List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
theorem products_le (o : F.Order) (x) : (o.products x).getD 0 ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  cases x <;> simp only [Order.products, apply_ite (Option.getD · 0), Option.getD_some, Option.getD_none, products] <;> (try split_ifs) <;> try omega
  · rename_i x _; have := up (fun x => (F.core.make.form x).prods.length) x; omega
  · rename_i x _; have := up (fun x => (F.core.carry.form x).prods.length) x; omega
  · rename_i x _; have := up (fun x => (F.nonce.gates.form x).prods.length) x; omega
  · rename_i x _; have := up (fun x => (F.nonce.out x).prods.length) x; omega
  · rename_i x _; have := up (fun x => (F.kit.toss.form x).prods.length) x; omega
  · rename_i x _; have := up (fun x => (F.kit.add.form x).prods.length) x; omega
theorem row_le (o : F.Order) (L : F.Plan) (c l) : (o.row L c l).getD 0 ≤ products F := by
  cases l <;> simp only [Order.row] <;> split_ifs <;> try exact Nat.zero_le _
  · exact products_le o _
  · rename_i n _
    have : (F.core.upper n.2).prods.length ≤ univ.sup fun i => (F.core.upper i).prods.length :=
      le_sup (f := fun i => (F.core.upper i).prods.length) (mem_univ _)
    simp only [products, Option.getD_some]; omega
  · simp only [products, Option.getD_some]; omega
theorem fair_first {α τ : Type} [Fintype α] [Nonempty α] [Fintype τ] [Nonempty τ] : (unif (α × τ)).map Prod.fst = unif α :=
  ext_mean fun _ => by simp [mean_unif_prod]
theorem plan_ok (ok : F.Ok) (room : Roomy F) (e : F.Row ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
    (hu : ∀ x b, u.1 x = some b → o.Spare ∧ (o.products x).isSome ∧ ∀ y, u.1 y = some b → o.round y = o.round x) : (plan e u o).Ok o := by
  obtain ⟨-, many, -⟩ := ok.roles o.crew
  have few : p.f + 1 ≤ #(F.preparers o.crew) := by omega
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    have : 1 ≤ products F := by unfold products; omega
    rw [z] at *; nlinarith
  refine ⟨fun _ _ _ => ⟨Subset.rfl, few, fun _ => many⟩, ⟨Subset.rfl, many⟩, ⟨Subset.rfl, few⟩, fun j _ => ⟨le_rfl, fun x l h => ?_, fun l h => ?_⟩,
    ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩, ⟨fun c => ?_, rfl⟩, fun c s => ?_, fun c a => ⟨⊤, fun _ _ _ _ => rfl, ?_⟩, hu, fun _ _ _ _ _ => ⟨Subset.rfl, many⟩,
    nofun, fun _ => fair_first, fun _ => fair_first⟩
  · change dite _ _ _ = _ at h
    split_ifs at h with z
    exact Option.some.inj h ▸ z.choose_spec.1
  · have z : ∃ l', o.Owns j l' ∧ (position F (bareLeaf l')).toList = (position F (bareLeaf l)).toList := ⟨l, h, rfl⟩
    refine ⟨(position F (bareLeaf l)).toList, ⟨List.Vector.toList_length _, (dif_pos z).trans (congrArg some (owns_eq z.choose_spec.1 h
      (position_injective room (List.Vector.toList_injective z.choose_spec.2))))⟩, fun x hx => ?_⟩
    have y := hx.2
    change dite _ _ _ = _ at y
    split_ifs at y with w
    exact (Option.some.inj y ▸ w.choose_spec.2).symm
  · have rep : (List.replicate F.top 8).length ≤ F.top ∧ ∀ b ∈ List.replicate F.top 8, 1 ≤ b ∧ b ≤ 8 :=
      ⟨by simp, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩
    rcases c with _ | _ | _
    exacts [rep, ⟨Nat.zero_le _, fun b hb => absurd hb List.not_mem_nil⟩, rep]
  · intro n
    by_cases hc : c = .odd ()
    · subst hc
      refine (if_neg fun h => h rfl).mpr (.inl (List.sum_eq_zero fun x hx => ?_))
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right_iff.2 fun _ => ?_
      cases l with
      | place x => rw [Order.row, if_neg (by cases x.sort <;> simp [Sort'.ring])]; rfl
      | _ => rw [Order.row, if_neg (by simp)]; rfl
    · have b : (plan e u o).blocks c = List.replicate F.top 8 := by rcases c with _ | _ | _ <;> first | rfl | exact absurd rfl hc
      have le : n ≤ rows F * products F := (List.sum_le_card_nsmul _ (products F) fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; split_ifs; exacts [row_le .., Nat.zero_le _]).trans (by
          rw [List.length_map, smul_eq_mul]; exact Nat.mul_le_mul_right _ ((length_toList _).trans_le card_rows))
      rw [if_pos (by rw [b]; simpa using tall), b, List.prod_replicate]
      exact fun i hi => ⟨i, ⟨(hi.trans le).trans_lt room.levels, rfl⟩, fun m hm => Option.some.inj hm.2⟩
  · have : Subsingleton {l // (o.row (plan e u o) c l).isSome ∧ (plan e u o).pair l = a} := ⟨fun l l' => Subtype.ext (e.injective (by
      have := Prod.mk.inj (l.2.2.trans l'.2.2.symm)
      exact Prod.ext this.1 (Option.some.inj this.2)))⟩
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fintype.sum_subsingleton _ i] at hg
    exact Subtype.ext ((mul_one _).symm.trans hg)
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Finite F.Reply := Finite.of_equiv _ (proxy_equiv% F.Reply)
end Plain

/-- **One deployment serves all corrupt sets** on the row 17 of 25 beside 8, with batches of up to 128, for each way to read replies. -/
theorem deployed_row : ∃ F : Frame seventeen, F.most = 128 ∧ F.rings.Ok (bits 252) ∧ Nonempty (F.Str ≃ ℕ) ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize frame t a) := ⟨_, _, roomy_resize frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  obtain ⟨e⟩ : Nonempty ((resize frame t a).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans (room.pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 260 := le_trans (by norm_num) (pow_le (m := 253) (by norm_num))
  obtain ⟨C', hC⟩ : ∃ C' : Finset seventeen.Party, #C' = seventeen.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := setting_ok t a (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  have z := sized t a ∅ ⟨C', hC⟩
  refine ⟨resize frame t a, rfl, rings_ok _ _, ⟨.refl _⟩, fun read => ⟨Plain.plan e (fun _ => none, fun _ _ => default), seventeen_ok, frame_ok _ _, ⟨s.one, by decide⟩,
    ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => Plain.plan_ok (frame_ok _ _) room e _ o nofun,
    by norm_num, fun c => ?_⟩⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (SeedEngine.Witness.residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

/-- **The same on nine slots,** at degree 256, where the plan packs each kept or open place. -/
theorem deployed_nine : ∃ F : Frame seventeen, F.most = 128 ∧ Fintype.card F.Position = 9 ∧ F.rings.Ok (bits 252) ∧ Nonempty (F.Str ≃ ℕ) ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (Common.q ^ 11) ∧ ∀ o x, (o.products x).isSome → ((plan o).bundle x).isSome := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize Nine.frame t a) := ⟨_, _, roomy_resize Nine.frame (by norm_num : 128 * 272 * 23 + 9 * 66 ≤ 2 ^ 20)⟩
  let F := resize Nine.frame t a
  let n := Fintype.card F.Spot + (F.core.make.depth + F.core.carry.depth + F.nonce.gates.depth + F.kit.toss.depth + F.kit.add.depth + 3) + 1
  obtain ⟨e⟩ : Nonempty ((Nine.sized t a n).Row ↪ _ × _) :=
    Embedding.nonempty_of_card_le (Plain.card_rows.trans ((Nine.roomy n room).pairs.trans_eq (Fintype.card_prod _ _).symm))
  have small : Common.q ^ 11 ≤ 2 ^ 256 := by norm_num
  obtain ⟨C', hC⟩ : ∃ C' : Finset seventeen.Party, #C' = seventeen.f := ⟨_, (Deploy.widen_spec (C := ∅) (by decide) (Nat.zero_le _)).2⟩
  have s := Nine.setting_ok t a n (C := ∅) (C' := ⟨C', hC⟩) (empty_subset _)
  have z := Nine.sizes t a n ∅ ⟨C', hC⟩
  obtain ⟨e'⟩ := exists_pairs (Nine.roomy n room) ∅ ⟨C', hC⟩
  have same (o : (Nine.sized t a n).Order) (x) : (full e' o).Checked x ↔ (o.products x).isSome := by
    rw [← Deploy.checked_iff (C := ∅) (C' := ⟨C', hC⟩) (L := { Plain.plan e (bundles e' o) o with panel := fun _ => univ })]
    have : (full e' o).role x = (o.program' (Plan.at ∅ ⟨C', hC⟩ { Plain.plan e (bundles e' o) o with panel := fun _ => univ })).role x := by cases x <;> rfl
    simp only [Program.Checked, Program.Opens, this]
  have ok := Nine.frame_ok t a n
  refine ⟨Nine.sized t a n, rfl, Fintype.card_fin 9, Nine.rings_ok _ _ _, ⟨.refl _⟩, fun read => ⟨fun o => Plain.plan e (bundles e' o) o,
    ⟨seventeen_ok, ok, ⟨s.one, by decide⟩, ⟨s.field, s.char, s.order, s.free ()⟩, fun o _ => Plain.plan_ok ok (Nine.roomy n room) e _ o fun x b h =>
      ⟨Deploy.spare_iff.1 (Nine.spare t a n (full e' o) rfl), (same o x).1 (bundle_spec h).1, fun y hy => (bundle_spec hy).2.2.1.trans (bundle_spec h).2.2.1.symm⟩,
      by norm_num, fun c => ?_⟩, fun o x h => all_packed (F := F) ⟨ok.engine, ok.circuits, ok.coins, ok.lift, ok.roles, ok.holders, ok.points, ok.slots,
        ok.sizes, nofun⟩ (by omega) (by omega) Bool.toNat_le ((same o x).2 h)⟩⟩
  rcases c with _ | _ | b
  · exact le_of_le_of_eq small z.1.two.symm
  · exact (SeedEngine.Witness.residues_galoisField Common.q 11).ge
  · exact le_of_le_of_eq small (z.2 b).symm

/-- Numbers can name all replies, so each message of the engine has a string that a deployment reads as it. -/
theorem deployed_reads {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) : ∃ read : F.Outline → ℕ → F.Str → Option F.Reply, ∀ plan C C',
    ∃ write : (F.setting C C').Msg → F.Str, ∀ P r m, (Deployment.rules C C' ⟨plan, read⟩).read P r (write m) = some m := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option F.Reply, Surjective g := exists_surjective_nat _
  refine ⟨fun _ _ s => g (e s), fun plan C C' => ?_⟩
  have onto (m : (F.setting C C').Msg) : ∃ y : F.Reply, y.at C C' = m := by
    let back : (c : Ring) → ((F.setting C C').ring c).Λ → (F.check c).Λ | .two, y | .odd _, y | .more _, y => y
    refine ⟨⟨fun x => m (.prog x), fun j t i => m (.nbit j ⟨(), t⟩ i), fun b => m (.coin b), fun j t => m (.note j ⟨(), t⟩),
      fun j t i => m (.kbit j ⟨(), t⟩ i), fun j i => m (.part j i), fun c i n => back c (m (.level c i n)), fun c s => back c (m (.opened c s)), fun b => m (.bundle b)⟩,
      funext fun x => ?_⟩
    rcases x with _ | _ | _ | _ | _ | _ | ⟨_ | _ | _, _, _⟩ | ⟨_ | _ | _, _⟩ | b <;> rfl
  choose y hy using onto
  refine ⟨fun m => e.symm (surjInv hg (some (y m))), fun P r m => ?_⟩
  change Option.map _ (g (e (e.symm _))) = _
  rw [e.apply_symm_apply, surjInv_eq hg, Option.map_some, hy]

end MoulinCores.Run.Witness
