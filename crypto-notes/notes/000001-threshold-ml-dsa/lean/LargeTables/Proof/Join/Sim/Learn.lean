import LargeTables.Proof.Join.Sim.LearnTools

/-! # What a party learns at a pass, in both games -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open LargeTables.Wire (Mine Named)
open MoulinTables (Name Item)
variable {p : Profile} {F : Frame p} {C' : Finset p.Party} {X : F.Rules} {key : KeyOnly.Key} {f : F.setting.Func} {g : F.Dg} {o : F.Order} {m : ℕ}

theorem name_inj {g g' : F.Dg} {a a' : F.Index} (h : F.name g a = F.name g' a') : g = g' ∧ a = a' := by
  have pos : 0 < F.most := a.pos
  have h₁ := congrArg (· % F.most) h
  have h₂ := congrArg (· / F.most) h
  simp only [Frame.name, Nat.mul_add_mod_of_lt a.2, Nat.mul_add_mod_of_lt a'.2] at h₁
  simp only [Frame.name, Nat.mul_comm _ F.most, Nat.mul_add_div pos, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt a'.2, Nat.add_zero] at h₂
  exact ⟨(Fintype.equivFin F.Dg).injective (Fin.ext h₂), Fin.ext h₁⟩
theorem mem_attempts {kid n} {z : Item} : z ∈ (Order.attempts kid n : F.Order).items g ↔
    ∃ a : F.Index, a.val < n ∧ (z = .attempt (F.name g a) ∨ z = .coin (F.name g a)) := by simp [Order.items]
theorem mem_kits {kid n} {z : Item} : z ∈ (Order.kits kid n : F.Order).items g ↔ ∃ a : F.Index, a.val < n ∧ z = .kit (F.name g a) := by
  simp [Order.items, eq_comm]
theorem under_items {z : Item} (h : z ∈ o.items g) : Under F g z := by
  rcases o with ⟨kid, n⟩ | ⟨kid, n⟩ | _ | _
  · obtain ⟨a, -, rfl | rfl⟩ := mem_attempts.1 h <;> exact ⟨a, by simp⟩
  · obtain ⟨a, -, rfl⟩ := mem_kits.1 h; exact ⟨a, by simp⟩
  all_goals cases h
theorem under_unique {g' : F.Dg} {z : Item} (h : Under F g z) (h' : Under F g' z) : g = g' := by
  obtain ⟨a, h⟩ := h; obtain ⟨a', h'⟩ := h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl <;> simp only [reduceCtorEq, Item.attempt.injEq, Item.coin.injEq, Item.kit.injEq, or_false, false_or] at h' <;>
    exact (name_inj h').1
theorem items_nodup : (o.items g).Nodup := by
  rcases o with ⟨kid, n⟩ | ⟨kid, n⟩ | _ | _
  · refine List.nodup_flatMap.2 ⟨fun _ _ => by simp, ((List.nodup_finRange _).filter _).imp fun {a a'} ne => ?_⟩
    simp only [onFun, List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Item.attempt.injEq, Item.coin.injEq, false_or,
      List.disjoint_nil_left, and_true]
    exact ⟨fun e => ne (name_inj e).2, fun e => ne (name_inj e).2⟩
  · exact ((List.nodup_finRange _).filter _).map fun a a' e => (name_inj (Item.kit.inj e)).2
  all_goals exact List.nodup_nil
theorem learn_key (mm : Mine F.rings) (out) : (learn mm g out o).key = mm.key := by cases o <;> rfl
/-- The entry of a table under the name of an index. -/
theorem put_name {β : Type} (old : Name → β) (new : F.Index → β) (a : F.Index) :
    (if h : ∃ a', F.name g a = F.name g a' then new h.choose else old (F.name g a)) = new a := by
  have h : ∃ a', F.name g a = F.name g a' := ⟨a, rfl⟩
  rw [dif_pos h, ← (name_inj h.choose_spec).2]
section Entries
variable (mm : Mine F.rings) (out : F.setting.Outs) (kid : Option F.Dg) (n : ℕ) (a : F.Index)
/-- The entries that a pass writes at an index. -/
def attemptOf : Wire.AttemptPoints F.rings :=
  { x₁ i := point out .short (.x (F.spot a).1 (.inl i)), x₂ i := point out .short (.x (F.spot a).1 (.inr i)), u k := point out .short (.u (F.uAt (a, k)).1)
    μ i := F.toQ (point out .res (.mu a i)), blind l := F.toK (F.bits.glue fun t => point out .bit (.blind a l t)) }
def placesOf : Wire.Places F.rings := ⟨fun _ => pos .short (F.spot a).2, fun _ => pos .short (F.spot a).2, fun k => F.lane (F.uAt (a, k)).2 .short⟩
def kitOf : Wire.KitPoints F.rings :=
  ⟨point out .long (.rho (F.rhoAt a).1), point out .long (.cover a), fun b => F.toK (algebraMap _ _ (point out .bit (.verdict a b)))⟩
theorem learn_attempt : (learn mm g out (.attempts kid n)).attempt (F.name g a) = attemptOf out a := put_name mm.attempt (attemptOf out) a
theorem learn_places : (learn mm g out (.attempts kid n)).places (F.name g a) = some (placesOf a) := put_name mm.places (fun a => some (placesOf a)) a
theorem learn_coin : (learn mm g out (.attempts kid n)).coin (F.name g a) = F.toK (F.bits.glue fun t => point out .bit (.toss a t)) :=
  put_name mm.coin (fun a => F.toK (F.bits.glue fun t => point out .bit (.toss a t))) a
theorem learn_kit : (learn mm g out (.kits kid n)).kit (F.name g a) = kitOf out a := put_name mm.kit (kitOf out) a
theorem learn_lane : (learn mm g out (.kits kid n)).lane (F.name g a) = F.lane (F.rhoAt a).2 .long := put_name mm.lane (fun a => F.lane (F.rhoAt a).2 .long) a
end Entries
theorem learn_at (mm : Mine F.rings) (out) {z : Item} (h : z ∈ o.items g) : SameAt (learn mm g out o) (learn {} g out o) z := by
  rcases o with ⟨kid, n⟩ | ⟨kid, n⟩ | _ | _
  · obtain ⟨a, -, rfl | rfl⟩ := mem_attempts.1 h
    · exact ⟨by rw [learn_attempt, learn_attempt], by rw [learn_places, learn_places]⟩
    · exact (learn_coin ..).trans (learn_coin ..).symm
  · obtain ⟨a, -, rfl⟩ := mem_kits.1 h
    exact ⟨by rw [learn_kit, learn_kit], by rw [learn_lane, learn_lane]⟩
  all_goals cases h
theorem learn_off (mm : Mine F.rings) (out) {z : Item} (h : ¬ Under F g z) : SameAt (learn mm g out o) mm z := by
  have no {n : Name} (e : z = .attempt n ∨ z = .coin n ∨ z = .kit n) : ¬ ∃ a, n = F.name g a := fun ⟨a, e'⟩ => h ⟨a, by simpa [← e'] using e⟩
  rcases o with ⟨kid, n⟩ | ⟨kid, n⟩ | _ | _ <;> rcases z with k | k | k <;>
    first | exact ⟨rfl, rfl⟩ | rfl | exact ⟨dif_neg (no (by simp)), dif_neg (no (by simp))⟩ | exact dif_neg (no (by simp))
theorem namedFor_item (a : F.Index) (z : Item) : (namedFor f g o m a z).item = z := by cases z <;> rfl
/-- The cases of an item at the index a. -/
theorem item_cases (hm : size? o = some m) {a : F.Index} {z : Item} (hz : z ∈ o.items g)
    (ha : z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]) : a.val < m ∧
    ((∃ kid, o = .attempts kid m) ∧ (z = .attempt (F.name g a) ∨ z = .coin (F.name g a)) ∨ (∃ kid, o = .kits kid m) ∧ z = .kit (F.name g a)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases o with ⟨kid, n⟩ | ⟨kid, n⟩ | _ | _
  · obtain rfl : n = m := Option.some.inj hm
    obtain ⟨a', lt, rfl | rfl⟩ := mem_attempts.1 hz <;>
      simp only [reduceCtorEq, Item.attempt.injEq, Item.coin.injEq, or_false, false_or] at ha <;> obtain rfl := (name_inj ha).2
    exacts [⟨lt, .inl ⟨⟨_, rfl⟩, .inl rfl⟩⟩, ⟨lt, .inl ⟨⟨_, rfl⟩, .inr rfl⟩⟩]
  · obtain rfl : n = m := Option.some.inj hm
    obtain ⟨a', lt, rfl⟩ := mem_kits.1 hz
    simp only [reduceCtorEq, Item.kit.injEq, false_or] at ha
    obtain rfl := (name_inj ha).2
    exact ⟨lt, .inr ⟨⟨_, rfl⟩, rfl⟩⟩
  all_goals cases hz
theorem spot_inj {i : F.Set'} (a a' : F.Index) (h : a.val < m ∧ (F.spot a).1 = i) (h' : a'.val < m ∧ (F.spot a').1 = i)
    (e : pos (F := F) .short (F.spot a).2 = pos .short (F.spot a').2) : a = a' := F.spot.injective (Prod.ext (h.2.trans h'.2.symm) (pos_short e))
theorem uAt_inj {k : Fin F.us} (z z' : F.Index × Fin 256) (h : z.1.val < m ∧ (F.uAt z).1 = k) (h' : z'.1.val < m ∧ (F.uAt z').1 = k)
    (e : pos (F := F) .short (F.base, (F.uAt z).2) = pos .short (F.base, (F.uAt z').2)) : z = z' :=
  F.uAt.injective (Prod.ext (h.2.trans h'.2.symm) (Prod.ext_iff.1 (pos_short e)).2)
theorem rhoAt_inj {k : Fin F.rhos} (a a' : F.Index) (h : a.val < m ∧ (F.rhoAt a).1 = k) (h' : a'.val < m ∧ (F.rhoAt a').1 = k)
    (e : pos (F := F) .long (F.base, (F.rhoAt a).2) = pos .long (F.base, (F.rhoAt a').2)) : a = a' :=
  F.rhoAt.injective (Prod.ext (h.2.trans h'.2.symm) (Prod.ext_iff.1 (pos_long e)).2)
theorem namedFor_right (ok : F.Ok) (hm : size? o = some m) {a : F.Index} {z : Item} (hz : z ∈ o.items g)
    (ha : z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]) : (namedFor f g o m a z).Right := by
  have _ := ok
  obtain ⟨lt, ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩⟩ := item_cases hm hz ha
  · refine fun s V => ⟨fun i => ?_, fun i => ?_, fun c => ?_⟩
    · exact out_mixed (ρ := .short) (fun a' : F.Index => (((V (F.name g a')).1 i : ℤ) : F.setting.V .short)) spot_inj _ ⟨lt, rfl⟩
    · exact (out_mixed (ρ := .short) (fun a' : F.Index => ((2 * (V (F.name g a')).2 i : ℤ) : F.setting.V .short)) spot_inj _ ⟨lt, rfl⟩).trans (by push_cast; rfl)
    · exact out_mixed (ρ := .short) (fun z : F.Index × Fin 256 => ((MoulinTables.product (V (F.name g z.1)) s z.2 : ℤ) : F.setting.V .short)) uAt_inj _
        (i := (a, c)) ⟨lt, rfl⟩
  · trivial
  · exact fun K => out_mixed (ρ := .long) (fun a' : F.Index => (((K (F.name g a')).mask.val : ℕ) : F.setting.V .long)) rhoAt_inj _ ⟨lt, rfl⟩
/-- The vault V and the values e hold the values d of the batch, as far as the item z at the index a reads them. -/
def Fills (g : F.Dg) (m : ℕ) (d : Items F) (V : Vault p) (e : Named.Drawn F.rings) (a : F.Index) : Item → Prop
  | .attempt _ => (∀ a' : F.Index, a'.val < m → V.nonces (F.name g a') = (d a').1.1) ∧ V.masks (F.name g a) = (d a).1.2.1 ∧ e.1 = (d a).1.2.2.2
  | .kit _ => (∀ a' : F.Index, a'.val < m → V.kits (F.name g a') = (d a').2.1) ∧ e.2 = (d a).2.2
  | .coin _ => V.coins (F.name g a) = (d a).1.2.2.1
/-- The program of a batch of items. -/
theorem Outputs.attempts {kid} (out : Outputs C' X f g (.attempts kid m)) : ∃ w y, f.made g = some (((F.attempts kid m).program (X (.attempts kid m))).outs C' w y) := by
  obtain ⟨P, w, y, hP, h⟩ := out
  simp only [Rules.program, sketch] at hP
  split_ifs at hP
  · obtain rfl := Option.some.inj hP; exact ⟨w, y, h⟩
  · cases hP
theorem Outputs.kits {kid} (out : Outputs C' X f g (.kits kid m)) : ∃ w y, f.made g = some (((F.kits m).program (X (.kits kid m))).outs C' w y) := by
  obtain ⟨P, w, y, hP, h⟩ := out
  simp only [Rules.program, sketch] at hP
  split_ifs at hP
  · obtain rfl := Option.some.inj hP; exact ⟨w, y, h⟩
  · cases hP
/-- The point on a refilled output of a sketch. -/
theorem point_made {s : F.Sketch} {L : F.Layout} {w y} (h : f.made g = some ((s.program L).outs C' w y)) (new) (ρ : Rg) (x : F.Wires ρ) (sh : Shaped)
    (e : ∃ md, s.made ρ x = some (sh, md, true)) {U : Finset F.σ} (hU : (F.shape ρ sh).used = U) (v) (hn : new ρ x = some v) (j : p.Party) :
    point (refill C' f g new j) ρ x = (F.kind ρ).fill U C' v (fun l => point (f.outs l g) ρ x) j := by
  obtain ⟨md, e⟩ := e
  rw [point_refill h ⟨_, e, rfl⟩ hn, ← hU]
  simp only [Sketch.program, e, Option.map_some, Option.getD_some]
section Made
variable {kid : Option F.Dg} {a : F.Index}
theorem made_x {i} (has : Has m i) (e : Entry) : ∃ md, (F.attempts kid m).made .short (.x i e) = some (.laned, md, true) := by
  rcases e with e | e <;> exact ⟨_, by simp only [Frame.attempts]; exact if_pos has⟩
theorem made_u (k) : ∃ md, (F.attempts kid m).made .short (.u k) = some (.lanes, md, true) := ⟨_, by simp only [Frame.attempts]; rfl⟩
theorem made_mu (i) : (F.attempts kid m).made .res (.mu a i) = if a.val < m ∧ F.κz ∣ i.val then some (.low, .source .drawn, true) else none := by
  simp only [Frame.attempts]
theorem made_blind (lt : a.val < m) (l t) : ∃ md, (F.attempts kid m).made .bit (.blind a l t) = some (.whole, md, true) :=
  ⟨_, by simp only [Frame.attempts]; exact if_pos lt⟩
theorem made_toss (lt : a.val < m) (t) : ∃ md, (F.attempts kid m).made .bit (.toss a t) = some (.whole, md, true) :=
  ⟨_, by simp only [Frame.attempts]; exact if_pos lt⟩
theorem made_rho (k) : ∃ md, (F.kits m).made .long (.rho k) = some (.lanes, md, true) := ⟨_, by simp only [Frame.kits]; rfl⟩
theorem made_cover (lt : a.val < m) : ∃ md, (F.kits m).made .long (.cover a) = some (.traceless, md, true) := ⟨_, by simp only [Frame.kits]; exact if_pos lt⟩
theorem made_verdict (lt : a.val < m) (b) : ∃ md, (F.kits m).made .bit (.verdict a b) = some (.one, md, true) := ⟨_, by simp only [Frame.kits]; exact if_pos lt⟩
end Made
theorem attempt_eq (ok : F.Ok) {kid} (out : Outputs C' X f g (.attempts kid m)) {a : F.Index} (lt : a.val < m) {d : Items F} (j : p.Party) :
    attemptOf (refill C' f g (itemSlots key.2 f g m d) j) a =
      { x₁ i := F.short.fill univ C' (mixed (ρ := .short) (fun a' : F.Index => a'.val < m ∧ (F.spot a').1 = (F.spot a).1) (fun a' => pos .short (F.spot a').2)
          (fun a' => ((d a').1.1.1 i : ℤ)) (slotsAt f g .short (.x (F.spot a).1 (.inl i)))) (fun l => (attemptOf (f.outs l g) a).x₁ i) j
        x₂ i := F.short.fill univ C' (mixed (ρ := .short) (fun a' : F.Index => a'.val < m ∧ (F.spot a').1 = (F.spot a).1) (fun a' => pos .short (F.spot a').2)
          (fun a' => (2 * (d a').1.1.2 i : ℤ)) (slotsAt f g .short (.x (F.spot a).1 (.inr i)))) (fun l => (attemptOf (f.outs l g) a).x₂ i) j
        u k := F.short.fill {F.base} C' (fun _ => mixed (ρ := .short) (fun z : F.Index × Fin 256 => z.1.val < m ∧ (F.uAt z).1 = (F.uAt (a, k)).1)
          (fun z => pos .short (F.base, (F.uAt z).2)) (fun z => MoulinTables.product (d z.1).1.1 key.2 z.2) (slotsAt f g .short (.u (F.uAt (a, k)).1)) F.base)
          (fun l => (attemptOf (f.outs l g) a).u k) j
        μ := Wire.bundled (R := F.rings) C' (d a).1.2.1 (fun l => (attemptOf (f.outs l g) a).μ) j
        blind i := F.ptsK.fill F.rings.slotK C' ((d a).1.2.2.2 i) (fun l => (attemptOf (f.outs l g) a).blind i) j } := by
  obtain ⟨w, y, h⟩ := out.attempts
  have has : Has m (F.spot a).1 := ⟨a, lt, rfl⟩
  unfold attemptOf
  congr 1
  · funext i; exact point_made h _ .short _ .laned (made_x has _) (ok.shapes _ _).1 _ rfl j
  · funext i; exact point_made h _ .short _ .laned (made_x has _) (ok.shapes _ _).1 _ rfl j
  · funext k
    exact (point_made h _ .short _ .lanes (made_u _) (ok.shapes _ _).1 _ rfl j).trans (congrFun (Ring.fill_congr (fun s hs => by rw [mem_singleton.1 hs]) fun _ _ => rfl) j)
  · funext i
    unfold Wire.bundled
    split_ifs with hi
    · rw [point_made h _ .res _ .low ⟨_, (made_mu i).trans (if_pos ⟨lt, hi⟩)⟩ (ok.shapes _ _).1 _ rfl j]; exact fill_toQ ok C' _ _ j
    · rw [point_refill_off h, map_zero]
      rintro ⟨z, hz, -⟩
      exact absurd ((((made_mu i).trans (if_neg fun e => hi e.2))).symm.trans hz) (by simp)
  · funext i
    refine Eq.trans (congrArg (fun v => F.toK (F.bits.glue v)) (funext fun t => ?_)) (fill_whole ok C' _ (fun l t => point (f.outs l g) .bit (.blind a i t)) j)
    exact point_made h _ .bit _ .whole (made_blind lt i t) (ok.shapes _ _).1 _ rfl j
theorem coin_eq (ok : F.Ok) {kid} (out : Outputs C' X f g (.attempts kid m)) {a : F.Index} (lt : a.val < m) {d : Items F} (j : p.Party) :
    F.toK (F.bits.glue fun t => point (refill C' f g (itemSlots key.2 f g m d) j) .bit (.toss a t)) =
      F.ptsK.fill F.rings.slotK C' (F.enc (d a).1.2.2.1) (fun l => F.toK (F.bits.glue fun t => point (f.outs l g) .bit (.toss a t))) j := by
  obtain ⟨w, y, h⟩ := out.attempts
  refine Eq.trans (congrArg (fun v => F.toK (F.bits.glue v)) (funext fun t => ?_)) (fill_whole ok C' _ (fun l t => point (f.outs l g) .bit (.toss a t)) j)
  exact point_made h _ .bit _ .whole (made_toss lt t) (ok.shapes _ _).1 _ rfl j
theorem kit_eq (ok : F.Ok) {kid} (out : Outputs C' X f g (.kits kid m)) {a : F.Index} (lt : a.val < m) {d : Items F} (j : p.Party) :
    kitOf (refill C' f g (itemSlots key.2 f g m d) j) a =
      { rho := F.long.fill {F.base} C' (fun _ => mixed (ρ := .long) (fun a' : F.Index => a'.val < m ∧ (F.rhoAt a').1 = (F.rhoAt a).1)
          (fun a' => pos .long (F.base, (F.rhoAt a').2)) (fun a' => (d a').2.1.mask.val) (slotsAt f g .long (.rho (F.rhoAt a).1)) F.base)
          (fun l => (kitOf (f.outs l g) a).rho) j
        cover := F.long.fill {F.base} C' (fun _ => (d a).2.2) (fun l => (kitOf (f.outs l g) a).cover) j
        bit b := F.ptsK.fill F.rings.slotK C' (if (d a).2.1.Passes b.val then 1 else 0) (fun l => (kitOf (f.outs l g) a).bit b) j } := by
  obtain ⟨w, y, h⟩ := out.kits
  unfold kitOf
  congr 1
  · exact (point_made h _ .long _ .lanes (made_rho _) (ok.shapes _ _).1 _ rfl j).trans (congrFun (Ring.fill_congr (fun s hs => by rw [mem_singleton.1 hs]) fun _ _ => rfl) j)
  · exact point_made h _ .long _ .traceless (made_cover lt) (ok.shapes _ _).1 _ rfl j
  · funext b
    rw [point_made h _ .bit _ .one (made_verdict lt b) (ok.shapes _ _).1 _ rfl j]
    refine (fill_one ok C' _ _ j).trans ?_
    congr 1
    split_ifs; exacts [map_one _, map_zero _]
theorem learn_named (ok : F.Ok) (hC : #C' = p.f) (out : Outputs C' X f g o) (hm : size? o = some m) {a : F.Index} {z : Item} (hz : z ∈ o.items g)
    (ha : z ∈ [Item.attempt (F.name g a), .coin (F.name g a), .kit (F.name g a)]) {d : Items F} {V : Vault p} {e : Named.Drawn F.rings}
    (h : Fills g m d V e a z) : (namedFor f g o m a z).learn C' key.2 V e = fun j mm => graft (target C' key f g o m d j) mm z := by
  have _ := hC
  funext j mm
  obtain ⟨lt, ⟨⟨kid, rfl⟩, rfl | rfl⟩ | ⟨⟨kid, rfl⟩, rfl⟩⟩ := item_cases hm hz ha
  · obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [graft, target, learn_attempt, learn_places, attempt_eq ok out lt, namedFor, Named.learn, h₂, h₃]
    congr 3
    · funext i; congr 1; exact mixed_same (ρ := .short) (fun a' u => by rw [h₁ a' u.1]) _
    · funext i; congr 1; exact mixed_same (ρ := .short) (fun a' u => by rw [h₁ a' u.1]) _
    · funext k; congr 1; funext _; exact congrFun (mixed_same (ρ := .short) (fun z u => by rw [h₁ z.1 u.1]) _) _
  · simp only [graft, target, learn_coin, coin_eq ok out lt, namedFor, Named.learn]
    rw [show V.coins (F.name g a) = _ from h]
  · obtain ⟨h₁, h₂⟩ := h
    simp only [graft, target, learn_kit, learn_lane, kit_eq ok out lt, namedFor, Named.learn, h₂, h₁ a lt]
    congr 3
    congr 1; funext _; exact congrFun (mixed_same (ρ := .long) (fun a' u => by rw [h₁ a' u.1]) _) _

end LargeTables.Run.Sim
