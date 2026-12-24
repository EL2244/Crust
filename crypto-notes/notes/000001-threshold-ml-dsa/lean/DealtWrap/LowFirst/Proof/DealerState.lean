import DealtWrap.LowFirst.Proof.DealerSet
/-! # The state after the dealer has written an entry -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {a : Slot S} {x : Stored S} {G : Group S}
attribute [local irreducible] check lock onVec onDig setValues

/-- The table after the digest of `V` is read, or drawn. -/
def Table.noted (T : Table S) (a : Slot S) (ct : Text 1536 19) (d : Dig) : Bool → Table S
  | true => T | false => update T (.digV a ct) (some d)
theorem noted_off {T : Table S} {ct d lf z} (h : z ≠ .digV a ct) : T.noted a ct d lf z = T z := by
  cases lf
  exacts [update_of_ne h .., rfl]
/-- The simulator's state after the entry `x`. -/
abbrev Ideal.withStore (j : Ideal S) (a : Slot S) (x : Stored S) (lf : Bool) : Ideal S :=
  ({ j.1 with table := j.1.table.noted a x.ctV x.dgV lf, stores := update j.1.stores a (some x) }, j.2)
variable {lf : Bool}
theorem store_off {b : Slot S} (e : b ≠ a) (h : Hid S) (ht) : (j.withStore a x lf).spot (h.putTry a ht) b = j.spot h b := by
  simp only [Ideal.spot, Hid.putTry, update_of_ne e]; rfl
theorem Inv.store_spot (i : Inv g N k j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (h : Hid S) (ht : TryHid S) :
    (j.withStore a x lf).spot (h.putTry a ht) a = some ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, fun _ => none, ht.1.2, ht⟩ := by
  simp only [Ideal.spot, Ideal.ring, set, Hid.putTry, update_self, Option.map_some, Option.bind_some, i.unrecorded new,
    i.unstored a new, Option.getD_none]
theorem unspotted (new : j.1.stores a = none) (h : Hid S) : j.spot h a = none := by
  simp only [Ideal.spot, new, Option.map_none, Option.bind_fun_none]
/-- The five values that the dealer reads. -/
def Table.five (T : Table S) (a : Slot S) (kw : Bits) (κ κ' : K) (m : Vec 5 ℤ) (pW ctW : Text 1536 4) (pV ctV : Text 1536 19)
    (dgV dg : Dig) : Bool → Table S
  | false => update (update (update (update (update T (.stream a κ) (some m)) (.padW a kw) (some pW)) (.padV a kw) (some pV))
    (.digV a ctV) (some dgV)) (.dig a kw ctW dgV) (some dg)
  | true => update (update (update (update (update T (.mask a κ κ') (some m)) (.padW a kw) (some pW)) (.padL a κ) (some pV))
    (.digL a κ ctV) (some dgV)) (.dig a kw ctW dgV) (some dg)
theorem five_at (U : Table S) (a : Slot S) (kw κ κ' m pW ctW pV ctV dgV dg) (lf : Bool) :
    let T := U.five a kw κ κ' m pW ctW pV ctV dgV dg lf
    (∀ k, (if k = kw then some pW else none).or (U (.padW a k)) = T (.padW a k)) ∧
    (∀ k, (if k = kw ∧ ¬ lf then some pV else none).or (U (.padV a k)) = T (.padV a k)) ∧
    (∀ k c d, (if k = kw ∧ c = ctW ∧ d = dgV then some dg else none).or (U (.dig a k c d)) = T (.dig a k c d)) ∧
    (∀ k, (if k = κ ∧ ¬ lf then some m else none).or (U (.stream a k)) = T (.stream a k)) ∧
    (∀ k, (if k = κ ∧ lf then some pV else none).or (U (.padL a k)) = T (.padL a k)) ∧
    (∀ k c, (if (k = κ ∧ lf) ∧ c = ctV then some dgV else none).or (U (.digL a k c)) = T (.digL a k c)) ∧
    ∀ k k', (if (k = κ ∧ lf) ∧ k' = κ' then some m else none).or (U (.mask a k k')) = T (.mask a k k') := by
  cases lf <;> refine ⟨fun _ => ?_, fun _ => ?_, fun _ _ _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    split_ifs with c <;> (try casesm* _ ∧ _) <;> (try subst_vars) <;> simp_all [Table.five]
theorem Inv.store_real (i : Inv g N k j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (h : Hid S) (ht : TryHid S) :
    let p : Spot S := ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, fun _ => none, ht.1.2, ht⟩
    (j.withStore a x G.lowFirst).real g (h.putTry a ht) =
      ({ (j.real g h).1 with entries := update (j.real g h).1.entries a (some (p.real g)) },
        (j.real g h).2.five a p.kw ht.1.1 p.kappa ht.1.2.masks.1 (x.ctW - ht.1.2.textW g.A) x.ctW (x.ctV - ht.1.2.textV g.A) x.ctV x.dgV x.dg
          G.lowFirst) := by
  intro p
  have sp := i.store_spot (x := x) (lf := G.lowFirst) set new h ht
  have un := unspotted new h
  refine Prod.ext ?_ (funext fun z => ?_)
  · simp only [Ideal.real]
    congr 1
    funext b
    by_cases e : b = a
    · subst e; rw [sp, update_self, Option.map_some]
    · rw [store_off e, update_of_ne e]
  show ((j.withStore a x G.lowFirst).dealt g (h.putTry a ht) z).or (j.1.table.noted a x.ctV x.dgV G.lowFirst z) =
    Table.five (fun z => (j.dealt g h z).or (j.1.table z)) a p.kw ht.1.1 p.kappa _ _ _ _ _ _ _ G.lowFirst z
  have off (hz : ¬ z.At a) : (j.withStore a x G.lowFirst).dealt g (h.putTry a ht) z = j.dealt g h z := by
    rcases z with ⟨b, _⟩ | ⟨b, _⟩ | _ | ⟨b, _⟩ | ⟨b, _⟩ | _ | _ | ⟨b, _⟩ | ⟨b, _⟩ | ⟨b, _⟩ <;> first | rfl | simp only [Ideal.dealt, store_off hz]
  have old (hz : z.At a) : j.dealt g h z = none := by
    cases z <;> first | exact hz.elim | (cases (hz : _ = a); simp only [Ideal.dealt, un, Option.bind_none])
  change (j.withStore a x G.lowFirst).spot (h.putTry a ht) a = some p at sp
  by_cases hz : z.At a
  swap
  · rw [off hz]
    have n1 : ∀ k c d, z ≠ .dig a k c d := by rintro _ _ _ rfl; exact hz rfl
    have n2 : ∀ k, z ≠ .padW a k := by rintro _ rfl; exact hz rfl
    cases G.lowFirst
    · rw [Table.five, update_of_ne (n1 _ _ _), Table.noted]
      by_cases e : z = .digV a x.ctV
      · subst e; rw [update_self, update_self]; rfl
      · rw [update_of_ne e, update_of_ne e, update_of_ne (by rintro rfl; exact hz rfl), update_of_ne (n2 _),
          update_of_ne (by rintro rfl; exact hz rfl)]
    · rw [Table.five, update_of_ne (n1 _ _ _), Table.noted, update_of_ne (by rintro rfl; exact hz rfl),
        update_of_ne (by rintro rfl; exact hz rfl), update_of_ne (n2 _), update_of_ne (by rintro rfl; exact hz rfl)]
  rw [noted_off (by rintro rfl; exact hz)]
  have back : (fun z => (j.dealt g h z).or (j.1.table z)) z = j.1.table z := by simp only [old hz, Option.none_or]
  generalize (fun z => (j.dealt g h z).or (j.1.table z) : Table S) = U at back ⊢
  rw [← back]
  have five := five_at U a p.kw ht.1.1 p.kappa ht.1.2.masks.1 (x.ctW - ht.1.2.textW g.A) x.ctW (x.ctV - ht.1.2.textV g.A) x.ctV x.dgV
    x.dg G.lowFirst
  rcases z with ⟨b, k'⟩ | ⟨b, k'⟩ | _ | ⟨b, k', ct, d⟩ | ⟨b, κ⟩ | _ | _ | ⟨b, κ⟩ | ⟨b, κ, ct⟩ | ⟨b, κ, κ''⟩ <;> try exact hz.elim
  all_goals
    cases (hz : b = a)
    rw [Ideal.dealt, sp, Option.bind_some]
  exacts [five.1 _, five.2.1 _, five.2.2.1 _ _ _, five.2.2.2.1 _, five.2.2.2.2.1 _, five.2.2.2.2.2.1 _ _, five.2.2.2.2.2.2 _ _]

theorem Inv.withStore (i : Inv g N (k + 2) j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (open' : x.settled = none)
    (shut : x.opened = false) (fresh : x.dg ∉ j.1.Taken) (form : lf = G.lowFirst)
    (read : (¬ lf ∧ j.1.table (.digV a x.ctV) = some x.dgV) ∨ (lf ∨ j.1.table (.digV a x.ctV) = none) ∧ x.dgV ∉ j.1.Taken) :
    Inv g N k (j.withStore a x lf) := by
  have star := (i.sets _ G set).star
  have off {z : Oracle S} (hz : z ≠ .digV a x.ctV) : (j.withStore a x lf).1.table z = j.1.table z := noted_off hz
  have at' (u : ¬ lf) : (j.withStore a x lf).1.table (.digV a x.ctV) = some x.dgV := by
    rw [Bool.not_eq_true] at u
    subst u
    exact update_self (Oracle.digV a x.ctV) (some x.dgV) j.1.table
  have same (u : lf) : (j.withStore a x lf).1.table = j.1.table := by subst u; rfl
  have here : (j.withStore a x lf).1.stores a = some x := update_self a (some x) j.1.stores
  have val (z : Oracle S) (d) (h : (j.withStore a x lf).1.table.value z = some d) :
      (¬ lf ∧ z = .digV a x.ctV ∧ d = x.dgV) ∨ ((lf ∨ z ≠ .digV a x.ctV) ∧ j.1.table.value z = some d) := by
    by_cases u : lf
    · exact .inr ⟨.inl u, same u ▸ h⟩
    by_cases c : z = .digV a x.ctV
    · subst c; exact .inl ⟨u, rfl, (Option.some.inj ((at' u).symm.trans h)).symm⟩
    · refine .inr ⟨.inr c, ?_⟩
      cases z <;> first | exact (off c).symm.trans h | exact h
  have keep {b ct d} (h : j.1.table (.digV b ct) = some d) : (j.withStore a x lf).1.table (.digV b ct) = some d := by
    by_cases u : lf
    · rw [same u]; exact h
    by_cases c : Oracle.digV b ct = .digV a x.ctV
    · cases c
      rcases read with r | r
      · rw [← r.2.symm.trans h]; exact at' u
      · cases (r.1.resolve_left u).symm.trans h
    · exact (off c).trans h
  have stores {b y} (h : y ∈ (j.withStore a x lf).1.stores b) : (b = a ∧ y = x) ∨ (b ≠ a ∧ y ∈ j.1.stores b) := by
    by_cases c : b = a
    · subst c; exact .inl ⟨rfl, (Option.some.inj (here.symm.trans h)).symm⟩
    · exact .inr ⟨c, (update_of_ne c ..).symm.trans h⟩
  have kept {b y} (h : y ∈ j.1.stores b) : y ∈ (j.withStore a x lf).1.stores b :=
    (update_of_ne (fun e : b = a => by cases (show j.1.stores b = some y from h).symm.trans (e ▸ new)) ..).trans h
  have sub : (j.withStore a x lf).1.Taken ⊆ insert x.dgV (insert x.dg j.1.Taken) := by
    rintro d (⟨z, h⟩ | ⟨b, y, hy, e⟩)
    · rcases val z d h with ⟨-, -, rfl⟩ | ⟨-, h⟩
      exacts [.inl rfl, .inr (.inr (.inl ⟨z, h⟩))]
    · rcases stores hy with ⟨-, rfl⟩ | ⟨-, hy⟩
      exacts [e.elim (fun e => .inr (.inl e.symm)) fun e => .inl e.symm, .inr (.inr (.inr ⟨b, y, hy, e⟩))]
  have unall (p) : ¬ j.1.log.All (honest G.members) a p := fun all => by
    obtain ⟨y, hy, -⟩ := all _ star
    rw [i.unrecorded new] at hy
    cases hy
  refine ⟨?_, fun z z' d b b' h h' => ?_, fun n G' h => ?_, i.vectors, i.ready, fun b h => ?_, fun b h => ?_, fun b l y h => ?_,
    fun b G' hG y hy => ?_, i.spoils, fun b b' n e e' y hy y' hy' s s' => ?_, fun e he => ?_⟩
  · refine le_trans ?_ i.room
    have := (Set.encard_le_encard sub).trans ((Set.encard_insert_le ..).trans (add_le_add (Set.encard_insert_le ..) le_rfl))
    refine (add_le_add this le_rfl).trans_eq ?_
    push_cast; ring
  · have one {z : Oracle S} (u : ¬ lf) (b : z.Binds) (c : lf ∨ z ≠ .digV a x.ctV) (h : j.1.table.value z = some x.dgV) : False := by
      rcases read with r | r
      · exact c.resolve_left u (i.apart z (.digV a x.ctV) _ b trivial h r.2)
      · exact r.2 (.inl ⟨z, h⟩)
    rcases val z d h with ⟨u, rfl, rfl⟩ | ⟨c, h⟩ <;> rcases val z' _ h' with ⟨u', rfl, e⟩ | ⟨c', h'⟩
    exacts [rfl, (one u b' c' h').elim, (one u' b c (e ▸ h)).elim, i.apart z z' d b b' h h']
  · have w := i.sets n G' h
    exact ⟨w.star, w.size, w.loads, w.form, w.sum, fun p l => (off (by nofun)).trans (w.set p l), fun p l κ => (off (by nofun)).trans_ne (w.shut p l κ)⟩
  · by_cases c : b = a
    · subst c; rw [show (j.withStore b x lf).1.sets b.1 = some G from set]; nofun
    · exact i.stores b (by simpa only [update_of_ne c] using h)
  · refine i.unstored b (Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_)
    cases h.symm.trans (kept hy)
  · obtain ⟨a1, a2, a3, a4⟩ := i.records b l y h
    obtain ⟨y', hy⟩ := Option.ne_none_iff_exists'.1 a1
    exact ⟨Option.ne_none_iff_exists'.2 ⟨y', kept hy⟩, a2, (off (by nofun)).trans a3, a4⟩
  · rcases stores hy with ⟨rfl, rfl⟩ | ⟨-, hy⟩
    · cases (show j.1.sets b.1 = some G' from hG).symm.trans set
      refine ⟨fun u => at' (form ▸ u), fun _ k' ct d e => fresh (.inl ⟨.dig b k' ct d, (off (by nofun)).symm.trans e⟩),
        fun all => (unall _ all).elim, fun _ => ⟨i.unstored b new, fun z hz => ?_⟩, fun z s => ?_, fun n e s => ?_,
        fun _ r rq c v m _ s => ?_, fun _ s => ?_, fun u _ κ ct e => (read.resolve_left fun r => r.1 (form ▸ u)).2
          (.inl ⟨.digL b κ ct, (off (by nofun)).symm.trans e⟩), fun _ _ _ _ _ _ s => ?_, fun u => (by cases shut.symm.trans u),
        fun u => by cases shut.symm.trans u⟩
      · rw [show (j.withStore b y lf).1.log.records b = _ from i.unrecorded new] at hz
        cases hz
      all_goals cases open'.symm.trans s
    · have t := i.tries b G' hG y hy
      exact t.carry (fun z hz => off (by rintro rfl; exact hz)) (fun u => keep (t.digV u)) rfl rfl rfl le_rfl (fun _ _ _ => rfl)
        rfl rfl rfl rfl rfl
  · rcases stores hy with ⟨-, rfl⟩ | ⟨-, hy⟩
    · cases open'.symm.trans s
    rcases stores hy' with ⟨-, rfl⟩ | ⟨-, hy'⟩
    · cases open'.symm.trans s'
    exact i.places b b' n e e' y hy y' hy' s s'
  · obtain ⟨b, G', hG, y, hy, r⟩ := i.log e he
    exact ⟨b, G', hG, y, kept hy, r⟩

/-! ## Points that were read before -/
/-- The table holds a value at a point that the dealer is about to read. -/
def Table.Met (T : Table S) (a : Slot S) (kw : Bits) (κ : K) : Prop :=
  (T (.padW a kw) ≠ none ∨ T (.padV a kw) ≠ none ∨ ∃ ct d, T (.dig a kw ct d) ≠ none) ∨
    T (.stream a κ) ≠ none ∨ T (.padL a κ) ≠ none ∨ (∃ ct, T (.digL a κ ct) ≠ none) ∨ ∃ κ', T (.mask a κ κ') ≠ none
/-- The potential once `a` is stored. -/
def after (j : Ideal S) (a : Slot S) : ℝ≥0∞ := {z | (j.1.table z ≠ none ∧ j.1.Early z) ∧ ¬ z.At a}.encard * guess S
theorem potential_store : Ψ (j.withStore a x lf) ≤ after j a := by
  refine mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard fun z ⟨h, e⟩ => ?_)) le_rfl
  have back (b : Slot S) (c : update j.1.stores a (some x) b = none) : j.1.stores b = none ∧ b ≠ a := by
    by_cases d : b = a
    · subst d; rw [update_self] at c; cases c
    · exact ⟨(update_of_ne d ..).symm.trans c, d⟩
  cases z <;> first | exact e.elim | exact ⟨⟨fun c => h ((noted_off (by nofun)).trans c), (back _ e).1⟩, (back _ e).2⟩ |
    exact ⟨⟨fun c => h ((noted_off (by nofun)).trans c), e⟩, id⟩
theorem met_le (new : j.1.stores a = none) :
    after j a + mean (unif Bits) (fun kw => mean (unif K) fun κ => ind (j.1.table.Met a kw κ)) ≤ Ψ j := by
  let T := j.1.table
  let bit : Oracle S → Prop := fun | .padW .. | .padV .. | .dig .. => True | _ => False
  let E₁ : Set (Oracle S) := {z | T z ≠ none ∧ z.At a ∧ bit z}
  let E₂ : Set (Oracle S) := {z | T z ≠ none ∧ z.At a ∧ ¬ bit z}
  let E' : Set (Oracle S) := {z | (T z ≠ none ∧ j.1.Early z) ∧ ¬ z.At a}
  let f₁ : Oracle S → Bits := fun | .padW _ k => k | .padV _ k => k | .dig _ k .. => k | _ => 0
  let f₂ : Oracle S → K := fun | .stream _ κ => κ | .padL _ κ => κ | .digL _ κ _ => κ | .mask _ κ _ => κ | _ => 0
  have early (z : Oracle S) (h : z.At a) : j.1.Early z := by cases z <;> first | exact h.elim | (cases (h : _ = a); exact new)
  have count : E'.encard + (E₁.encard + E₂.encard) ≤ {z | T z ≠ none ∧ j.1.Early z}.encard := by
    rw [← Set.encard_union_eq, ← Set.encard_union_eq]
    · refine Set.encard_le_encard ?_
      rintro z (⟨h, -⟩ | ⟨h, e, -⟩ | ⟨h, e, -⟩)
      exacts [h, ⟨h, early z e⟩, ⟨h, early z e⟩]
    · rw [Set.disjoint_left]
      rintro z ⟨-, e⟩ (⟨-, e', -⟩ | ⟨-, e', -⟩) <;> exact e e'
    · exact Set.disjoint_left.2 fun z h h' => h'.2.2 h.2.2
  have one : mean (unif Bits) (fun kw => ind (kw ∈ f₁ '' E₁)) ≤ E₁.encard * guess S := by
    refine (mean_in_set _).trans (mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_image_le ..)) (le_trans (le_of_eq ?_) guess_ge.1))
    rw [card_Bits, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  have two : mean (unif K) (fun κ => ind (κ ∈ f₂ '' E₂)) ≤ E₂.encard * guess S := by
    refine (mean_in_set _).trans (mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_image_le ..)) (le_trans (le_of_eq ?_) guess_ge.2))
    rw [card_K, Nat.cast_pow]
  have met : mean (unif Bits) (fun kw => mean (unif K) fun κ => ind (T.Met a kw κ)) ≤ E₁.encard * guess S + E₂.encard * guess S := by
    refine le_trans ?_ (add_le_add one two)
    rw [← mean_add_const]
    refine mean_mono _ fun kw _ => ?_
    rw [add_comm, ← mean_add_const]
    refine mean_mono _ fun κ _ => (ind_mono ?_).trans (ind_or_le ..)
    rintro ((h | h | ⟨ct, d, h⟩) | h | h | ⟨ct, h⟩ | ⟨κ', h⟩)
    iterate 3 exact .inr ⟨_, ⟨h, rfl, trivial⟩, rfl⟩
    all_goals exact .inl ⟨_, ⟨h, rfl, id⟩, rfl⟩
  refine (add_le_add le_rfl met).trans ?_
  rw [after, Ψ, ← add_mul, ← add_mul, ← ENat.toENNReal_add, ← ENat.toENNReal_add]
  exact mul_le_mul' (ENat.toENNReal_le.2 count) le_rfl
end DealtWrap.LowFirst
