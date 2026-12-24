import MoulinTables.Proof.Engine.Deployed
import MoulinTables.Witness.Engine.Row

/-! # A deployment in bounds exists on the row 17 of 25 -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
open MoulinCores (bits)
open MoulinTables.Witness (large rows_ok)
namespace Plain
variable {p : Profile} {F : Frame p}
/-- The plan, for distinct pairs `e` and the bundles `u`. -/
def plan (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) : F.Plan where
  panel _ := p.preparers
  rows := univ.toList
  pair x := ((e x).1, some (e x).2)
  scale _ _ := 1
  blocks _ := List.replicate F.top 8
  layout _ _ i := some i
  bundle := u.1
  pack := u.2
  spare := ((e none).1, none)
theorem products_le (x : F.Spot) : x.products ≤ products F := by
  have up {ι : Type} [Fintype ι] (g : ι → ℕ) (i : ι) : g i ≤ univ.sup g := le_sup (mem_univ i)
  rcases x with _ | ⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩ | ⟨_, x⟩ | (⟨_, _, x⟩ | ⟨_, _, x⟩ | ⟨_, x⟩) | _ | _ <;> simp only [Spot.products, products]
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
theorem plan_with (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
    (hu : ∀ x b, u.1 x = some b → F.Spare ∧ o.Has x.item ∧ ∀ y, u.1 y = some b → y.round = x.round) (small : Bool) (coins)
    (fair : ∀ r : ℕ, (unif (F.Coins × F.Tail)).map (coins r) = unif F.Coins) (sizes : small → ∀ (x : F.Spot) n, o.Has x.item → x.sort = .ring n → n ≤ F.small.size) :
    Plan.Ok { plan e u with small := small, coins := coins } o := by
  have tall : F.top ≠ 0 := fun z => by
    have := room.levels; have : 1 ≤ rows F := by unfold rows; omega
    have : 1 ≤ products F := by unfold products; omega
    rw [z] at *; nlinarith
  refine ⟨fun _ _ => ⟨Subset.rfl, le_trans (by omega) many, fun _ => many⟩, ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩,
    fun c => ⟨(List.length_replicate ..).le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num⟩, fun c s => ?_, fun c a => ⟨⊤, ?_⟩, hu, fair, sizes⟩
  · intro n
    have b : (plan e u).blocks c = List.replicate F.top 8 := rfl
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
theorem plan_ok (many : 2 * p.f + 1 ≤ #p.preparers) (room : Roomy F) (e : Option F.Spot ↪ F.A × F.B) (u : Bundles F) (o : F.Order)
    (hu : ∀ x b, u.1 x = some b → F.Spare ∧ o.Has x.item ∧ ∀ y, u.1 y = some b → y.round = x.round) : (plan e u).Ok o :=
  plan_with many room e u o hu false _ (fun _ => ext_mean fun _ => by simp [mean_unif_prod]) nofun
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Finite F.Reply := Finite.of_equiv _ (proxy_equiv% F.Reply)
end Plain

/-- **One deployment serves all corrupt sets** on the row 17 of 25 beside 8, on one slot, for each way to read replies. -/
theorem deployed_one (g : Gates) : ∃ F : Frame large, (F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit) ∧ Sized F ∧ Fintype.card F.R.Slot = 1 ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame 0 g) t a) := ⟨_, _, roomy_resize _⟩
  obtain ⟨e⟩ := Plain.exists_pairs room
  have z := sized 0 g t a
  exact ⟨resize (frame 0 g) t a, ⟨rfl, rfl, rfl⟩, z, Fintype.card_fin 1, fun read => ⟨fun _ => Plain.plan e (bare _), rows_ok.1, rings_ok 0, frame_ok 0 g t a,
    (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (frame_ok 0 g t a).preparers room e _ o nofun, Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩⟩
/-- **The same on nine slots,** where the plan packs each place that is in use. -/
theorem deployed_nine (g : Gates) : ∃ F : Frame large, (F.wide = g.wide ∧ F.narrow = g.narrow ∧ F.kit = g.kit) ∧ Sized F ∧ Fintype.card F.R.Slot = 9 ∧
    ∀ read, ∃ plan, Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) ∧ ∀ o x, o.Has x.item → ((plan o).bundle x).isSome := by
  obtain ⟨t, a, room⟩ : ∃ t a, Roomy (resize (frame 8 g) t a) := ⟨_, _, roomy_resize _⟩
  let F := resize (frame 8 g) t a
  let n := Fintype.card (Tag F) + F.depth + 1
  have room' : Roomy (nine g t a n) := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := Plain.exists_pairs room'
  have z := sized 8 g t a
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset large.Party)) (n := large.f) (by decide)
  obtain ⟨e'⟩ := exists_pairs room' ∅ ⟨s, hs⟩
  refine ⟨nine g t a n, ⟨rfl, rfl, rfl⟩, ⟨z.most, z.hash, z.fields, z.strings⟩, Fintype.card_fin 9, fun read => ⟨fun o => Plain.plan e (bundles o),
    ⟨rows_ok.1, rings_ok 8, nine_ok g t a n, (by decide : 1 ≤ 8), fun o _ => Plain.plan_ok (nine_ok g t a n).preparers room' e _ o fun x b h =>
      ⟨spare g t a n (full e' o) rfl, (bundle_spec (e := e') h).1, fun y hy => (bundle_spec (e := e') hy).2.2.1.trans (bundle_spec (e := e') h).2.2.1.symm⟩,
      Nat.one_le_two_pow, z.fields.1.ge, z.fields.2.1.ge, z.fields.2.2.2.ge⟩,
    fun o x h => all_packed (F := F) (e := e') g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) ((checked_iff x).2 h)⟩⟩

/-- Numbers can name all replies, so each message that is zero at the places of the link has a string that a deployment reads as it. -/
theorem deployed_reads {p : Profile} (F : Frame p) (e : F.Str ≃ ℕ) : ∃ read, ∀ plan C C', ∃ write : (F.setting C C').Msg → F.Str,
    ∀ P r m, (∀ b, m (.coin b) = 0) → (Deployment.rules (F := F) C C' ⟨plan, read⟩).read P r (write m) = some m := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option F.Reply, Surjective g := exists_surjective_nat _
  refine ⟨fun _ _ _ _ s => g (e s), fun plan C C' => ?_⟩
  let y (m : (F.setting C C').Msg) : F.Reply := ⟨fun x => m (.prog x), fun | none, i, n => m (.level .two i n) | some b, i, n => m (.level (.more b) i n),
    fun | none, s => m (.opened .two s) | some b, s => m (.opened (.more b) s), fun b => m (.bundle b)⟩
  refine ⟨fun m => e.symm (surjInv hg (some (y m))), fun P r m z => ?_⟩
  change Option.map _ (g (e (e.symm _))) = _
  rw [e.apply_symm_apply, surjInv_eq hg, Option.map_some]
  refine congrArg some (funext fun x => ?_)
  rcases x with _ | ⟨_, t, _⟩ | b | ⟨_, t⟩ | ⟨_, t, _⟩ | ⟨_, i⟩ | ⟨_ | c | _, _, _⟩ | ⟨_ | c | _, _⟩ | b
  exacts [rfl, t.1.elim, (z b).symm, t.1.elim, t.1.elim, absurd (i.2.trans_eq (by decide : parts 0 = 0)) (Nat.not_lt_zero _), rfl, c.elim, rfl, rfl, c.elim, rfl, rfl]

end MoulinTables.Run.Witness
