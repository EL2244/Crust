import MoulinCores.Proof.Engine.Deployed

/-! # A deployment in bounds may read its coins from any stream, in any fair way

The types of places, rows and requests name their frame. So a deployment is first carried to the frame with another type of streams, name by
name, and then takes the new readings. -/
noncomputable section
namespace MoulinCores.Run.Reading
open Common Finset Function Classical SeedEngine SeedEngine.Setting Frame
variable {p : Profile} {F : Frame p}

/-- Readings of coins and expansions for each request. -/
structure Readings (F : Frame p) where
  coins : F.Order → ℕ → F.Coins × F.Tail → F.Coins
  expand : F.Order → Bool → F.Expansion × F.Tail → F.Expansion
/-- Uniform answers give uniform coins and expansions. -/
def Readings.Fair (ρ : Readings F) : Prop := ∀ o : F.Order, o.size ≤ F.most →
  (∀ r, (unif (F.Coins × F.Tail)).map (ρ.coins o r) = unif F.Coins) ∧ ∀ b, (unif (F.Expansion × F.Tail)).map (ρ.expand o b) = unif F.Expansion
/-- The deployment with other readings. -/
def reread (D : F.Deployment) (ρ : Readings F) : F.Deployment := ⟨fun o => { D.plan o with coins := ρ.coins o, expand := ρ.expand o }, D.read⟩
theorem reread_ok {D : F.Deployment} {k} (ok : D.Ok k) {ρ : Readings F} (fair : ρ.Fair) : (reread D ρ).Ok k :=
  ⟨ok.profile, ok.frame, ok.sizes, ok.link, fun o h => let x := ok.plans o h
    ⟨x.panels, x.wide, x.narrow, x.trees, x.rows, x.blocks, x.folds, x.groups, x.bundles, x.tags, x.rings, fair o h⟩, ok.fields⟩

/-- The frame with the type `T` of streams. -/
@[reducible] def retail (F : Frame p) (T : Type) [Fintype T] [Nonempty T] : Frame p :=
  { F with Tail := T, tail := inferInstance, tail' := inferInstance }
variable {T : Type} [Fintype T] [Nonempty T]
/-- The names in the two frames. -/
def spots : (retail F T).Spot ≃ F.Spot := (proxy_equiv% (retail F T).Spot).symm.trans (proxy_equiv% F.Spot)
@[inherit_doc spots] def leaves : (retail F T).Leaf ≃ F.Leaf where
  toFun | .num c i => .num c i | .nu t i => .nu t i | .quot t i => .quot t i
  invFun | .num c i => .num c i | .nu t i => .nu t i | .quot t i => .quot t i
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l <;> rfl
@[inherit_doc spots] def lines : (retail F T).Row ≃ F.Row where
  toFun | .place x => .place (spots x) | .claim c => .claim c | .coin b => .coin b | .layer j i => .layer j i | .leaves j => .leaves j
  invFun | .place x => .place (spots.symm x) | .claim c => .claim c | .coin b => .coin b | .layer j i => .layer j i | .leaves j => .leaves j
  left_inv l := by cases l <;> simp
  right_inv l := by cases l <;> simp
@[inherit_doc spots] def order (o : (retail F T).Order) : F.Order := ⟨o.program, o.crew, o.size, o.turn, o.nonce, o.carried, o.salt, o.pool, o.head⟩
@[inherit_doc spots] def outline (O : (retail F T).Outline) : F.Outline :=
  ⟨O.round ∘ spots.symm, O.depth, O.dealers, O.layers, O.blocks, O.bundle ∘ spots.symm⟩
theorem sort_spots (x : (retail F T).Spot) : (spots x).sort = x.sort := by cases x <;> rfl
@[inherit_doc spots] def reply (y : F.Reply) : (retail F T).Reply :=
  ⟨fun x => (sort_spots x ▸ y.prog (spots x) : (F.kind x.sort).V), y.nbit, y.coin, y.note, y.kbit, y.part, y.level, y.opened, y.bundle⟩
/-- The same plan, which takes the tuples as its coins. -/
def plan (L : F.Plan) : (retail F T).Plan where
  panel := L.panel ∘ spots
  wide := L.wide
  narrow := L.narrow
  layers := L.layers
  leafAt j x := (L.leafAt j x).map leaves.symm
  rows := L.rows.map lines.symm
  pair := L.pair ∘ lines
  scale c l := L.scale c (lines l)
  blocks := L.blocks
  layout := L.layout
  bundle := L.bundle ∘ spots
  pack x b := (sort_spots x ▸ L.pack (spots x) b : (F.kind x.sort).Pack (F.carrier b))
  order := L.order
  rings := L.rings
  beside := L.beside
/-- The same deployment, with the readings `ρ`. -/
def carried (D : F.Deployment) (ρ : Readings (retail F T)) : (retail F T).Deployment :=
  reread ⟨fun o => plan (D.plan (order o)), fun O r s => (D.read (outline O) r s).map reply⟩ ρ

variable {o : (retail F T).Order} {L : F.Plan}
theorem products_spots (x) : (order o).products (spots x) = o.products x := by cases x <;> rfl
theorem round_spots (x) : (order o).round (spots x) = o.round x := by cases x <;> rfl
theorem slot_spots (x) : (order o).slot (spots x) = o.slot x := by cases x <;> rfl
theorem owns_leaves (j l) : (order o).Owns j (leaves l) ↔ o.Owns j l := by cases l <;> rfl
theorem row_lines (c l) : (order o).row L c (lines l) = o.row (plan L) c l := by
  cases l with
  | place x => change ite ((spots x).sort.ring = _) _ _ = ite _ _ _; rw [sort_spots, products_spots]
  | _ => rfl
theorem rowSlot_lines (l) : (order o).rowSlot (lines l) = o.rowSlot l := by
  cases l with
  | place x => exact slot_spots x
  | _ => rfl
theorem whole_lines (l : (retail F T).Row) : (lines l).Whole ↔ l.Whole := by cases l <;> rfl
theorem first_fair {α τ : Type} [Fintype α] [Nonempty α] [Fintype τ] [Nonempty τ] : (unif (α × τ)).map Prod.fst = unif α :=
  ext_mean fun _ => by simp [mean_unif_prod]
theorem plan_ok (ok : L.Ok (order o)) : (plan L).Ok o := by
  refine ⟨fun x n h => ok.panels _ n ((products_spots x).trans h), ok.wide, ok.narrow, fun j hj => ⟨(ok.trees j hj).1, fun x l h => ?_, fun l h => ?_⟩,
    ⟨ok.rows.1.map lines.symm.injective, fun l => List.mem_map.2 ⟨_, ok.rows.2 _, lines.symm_apply_apply l⟩⟩, ok.blocks, fun c s => ?_, fun c a => ?_,
    fun x b h => ?_, fun a v t x h => ok.tags a v t (spots x) (by rcases h with rfl | rfl; exacts [.inl rfl, .inr rfl]), ok.rings,
    fun _ => first_fair, fun _ => first_fair⟩
  · obtain ⟨l', e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (owns_leaves j _).1 (by simpa using (ok.trees j hj).2.1 x l' e)
  · obtain ⟨x, hx, one⟩ := (ok.trees j hj).2.2 _ ((owns_leaves j l).2 h)
    refine ⟨x, ⟨hx.1, (congrArg (Option.map _) hx.2).trans (by simp)⟩, fun y hy => one y ⟨hy.1, ?_⟩⟩
    obtain ⟨l', e, rfl⟩ := Option.map_eq_some_iff.1 hy.2
    simpa using e
  · have e : ((plan L).rows.map fun l => if o.rowSlot l = s then (o.row (plan L) c l).getD 0 else 0) =
        L.rows.map fun l => if (order o).rowSlot l = s then ((order o).row L c l).getD 0 else 0 := by
      refine List.map_map.trans (List.map_congr_left fun l _ => ?_)
      rw [comp_apply, ← rowSlot_lines, ← row_lines, lines.apply_symm_apply]
    have := ok.folds c s
    rw [← e] at this
    exact this
  · obtain ⟨A, w, free⟩ := ok.groups c a
    let g : {l // (o.row (plan L) c l).isSome ∧ (plan L).pair l = a} → {l // ((order o).row L c l).isSome ∧ L.pair l = a} :=
      fun l => ⟨lines l.1, row_lines c l.1 ▸ l.2.1, l.2.2⟩
    exact ⟨A, fun l h e z => w (lines l) (row_lines c l ▸ h) e ((whole_lines l).2 z),
      free.comp g fun l l' e => Subtype.ext (lines.injective (congrArg Subtype.val e))⟩
  · obtain ⟨u, v, w⟩ := ok.bundles (spots x) b h
    exact ⟨u, products_spots x ▸ v, fun y hy => (round_spots y).symm.trans ((w _ hy).trans (round_spots x))⟩
theorem frame_ok (ok : F.Ok) : (retail F T).Ok :=
  ⟨ok.engine, ok.circuits, ok.coins, ok.lift, ok.roles, ok.holders, ok.points, ok.slots, ok.sizes, ok.tags⟩

/-- **Other streams and readings.** Carry a deployment in bounds to the frame with any finite type of streams, and let each request read its coins and
expansions in any way that gives uniform values from uniform answers. The new deployment is in bounds, it has these readings and the rings of the
old plans, and the rings after the message stay. -/
theorem carried_ok {p : Profile} (F : Frame p) (D : F.Deployment) (k : ℕ) (ok : D.Ok k) (T : Type) [Fintype T] [Nonempty T]
    (ρ : Readings (retail F T)) (fair : ρ.Fair) : (carried D ρ).Ok k ∧ (retail F T).rings = F.rings ∧ ∀ o,
      ((carried D ρ).plan o).coins = ρ.coins o ∧ ((carried D ρ).plan o).expand = ρ.expand o ∧ ((carried D ρ).plan o).rings = (D.plan (order o)).rings :=
  ⟨reread_ok (F := retail F T) ⟨ok.profile, frame_ok ok.frame, ok.sizes, ok.link, fun o h => plan_ok (ok.plans (order o) h), ok.fields⟩ fair, rfl,
    fun _ => ⟨rfl, rfl, rfl⟩⟩
theorem sized_retail {C : Finset p.Party} {C' : Sets p.Party p.f} {l} (h : (F.setting C C').Sized l) : ((retail F T).setting C C').Sized l :=
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩

end MoulinCores.Run.Reading
