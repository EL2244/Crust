import DealtWrap.Protocol.Proof.DealerBase
/-! # The state after the dealer has written an entry -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open scoped ENNReal
set_option synthInstance.maxSize 4096
variable {S : Setting} {g : Ctx S} {N k : ℕ} {j : Ideal S} {a : Slot S} {x : Stored S} {G : Group S}
attribute [local irreducible] check lock onVec onDig setValues

/-- The simulator's state after the entry `x`, whose digest `dg_V` it has read. -/
abbrev Ideal.withStore (j : Ideal S) (a : Slot S) (x : Stored S) : Ideal S :=
  ({ j.1 with table := update j.1.table (.digV a x.ctV) (some x.dgV), stores := update j.1.stores a (some x) }, j.2)
theorem store_off {b : Slot S} (e : b ≠ a) (h : Hid S) (ht) : (j.withStore a x).spot (h.putTry a ht) b = j.spot h b := by
  simp only [Ideal.spot, Hid.putTry, update_of_ne e]; rfl
theorem Inv.store_spot (i : Inv g N k j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (h : Hid S) (ht : TryHid S) :
    (j.withStore a x).spot (h.putTry a ht) a = some ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, fun _ => none, ht.1.2, ht⟩ := by
  simp only [Ideal.spot, Ideal.ring, set, Hid.putTry, update_self, Option.map_some, Option.bind_some, i.unrecorded new,
    i.unstored a new, Option.getD_none]
theorem unspotted (new : j.1.stores a = none) (h : Hid S) : j.spot h a = none := by
  simp only [Ideal.spot, new, Option.map_none, Option.bind_fun_none]
/-- The five values that the dealer reads. -/
def Table.five (T : Table S) (a : Slot S) (kw : Bits) (κ : K) (m : Vec 5 ℤ) (pW ctW : Text 1536 4) (pV ctV : Text 1536 19)
    (dgV dg : Dig) : Table S :=
  update (update (update (update (update T (.stream a κ) (some m)) (.padW a kw) (some pW)) (.padV a kw) (some pV))
    (.digV a ctV) (some dgV)) (.dig a kw ctW dgV) (some dg)
theorem Inv.store_real (i : Inv g N k j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (h : Hid S) (ht : TryHid S) :
    let p : Spot S := ⟨⟨G, j.1.log.vector a.1, h.1 a.1⟩, x, fun _ => none, ht.1.2, ht⟩
    (j.withStore a x).real g (h.putTry a ht) =
      ({ (j.real g h).1 with entries := update (j.real g h).1.entries a (some (p.real g)) },
        (j.real g h).2.five a p.kw ht.1.1 ht.1.2.masks.1 (x.ctW - ht.1.2.textW g.A) x.ctW (x.ctV - ht.1.2.textV g.A) x.ctV x.dgV x.dg) := by
  intro p
  have sp := i.store_spot (x := x) set new h ht
  have un := unspotted new h
  refine Prod.ext ?_ (funext fun z => ?_)
  · simp only [Ideal.real]
    congr 1
    funext b
    by_cases e : b = a
    · subst e; rw [sp, update_self, Option.map_some]
    · rw [store_off e, update_of_ne e]
  show ((j.withStore a x).dealt g (h.putTry a ht) z).or (update j.1.table (.digV a x.ctV) (some x.dgV) z) =
    Table.five (fun z => (j.dealt g h z).or (j.1.table z)) a p.kw ht.1.1 _ _ _ _ _ _ _ z
  unfold Table.five
  by_cases e1 : z = .dig a p.kw x.ctW x.dgV
  · subst e1
    simp only [update_self, Ideal.dealt, sp, Option.bind_some]
    rw [if_pos ⟨rfl, trivial, trivial⟩, Option.some_or]
  rw [update_of_ne e1]
  by_cases e2 : z = .digV a x.ctV
  · subst e2; rw [update_self, update_self]; rfl
  rw [update_of_ne e2, update_of_ne e2]
  by_cases e3 : z = .padV a p.kw
  · subst e3
    simp only [update_self, Ideal.dealt, sp, Option.bind_some]
    rw [if_pos rfl, Option.some_or]
  rw [update_of_ne e3]
  by_cases e4 : z = .padW a p.kw
  · subst e4
    simp only [update_self, Ideal.dealt, sp, Option.bind_some]
    rw [if_pos rfl, Option.some_or]
  rw [update_of_ne e4]
  by_cases e5 : z = .stream a ht.1.1
  · subst e5
    simp only [update_self, Ideal.dealt, sp, Option.bind_some]
    rw [if_pos (by rfl), Option.some_or]
  rw [update_of_ne e5]
  refine congrArg (Option.or · _) ?_
  rcases z with ⟨b, k'⟩ | ⟨b, k'⟩ | _ | ⟨b, k', ct, d⟩ | ⟨b, κ⟩ | _ | _ <;> try rfl
  all_goals
    by_cases e : b = a
    swap; · simp only [Ideal.dealt, store_off e]
    subst e
    simp only [Ideal.dealt, sp, un, Option.bind_some, Option.bind_none]
    refine if_neg fun c => ?_
  · exact e4 (by rw [c])
  · exact e3 (by rw [c])
  · exact e1 (by rw [c.1, c.2.1, c.2.2])
  · exact e5 (by rw [c]; rfl)

theorem Inv.withStore (i : Inv g N (k + 2) j) (set : j.1.sets a.1 = some G) (new : j.1.stores a = none) (open' : x.settled = none)
    (fresh : x.dg ∉ j.1.Taken) (read : j.1.table (.digV a x.ctV) = some x.dgV ∨ j.1.table (.digV a x.ctV) = none ∧ x.dgV ∉ j.1.Taken) :
    Inv g N k (j.withStore a x) := by
  have star := (i.sets _ G set).star
  have off {z : Oracle S} (hz : z ≠ .digV a x.ctV) : (j.withStore a x).1.table z = j.1.table z := update_of_ne hz ..
  have at' : (j.withStore a x).1.table (.digV a x.ctV) = some x.dgV := update_self (Oracle.digV a x.ctV) (some x.dgV) j.1.table
  have here : (j.withStore a x).1.stores a = some x := update_self a (some x) j.1.stores
  have val (z : Oracle S) (d) (h : (j.withStore a x).1.table.value z = some d) :
      (z = .digV a x.ctV ∧ d = x.dgV) ∨ (z ≠ .digV a x.ctV ∧ j.1.table.value z = some d) := by
    by_cases c : z = .digV a x.ctV
    · subst c; exact .inl ⟨rfl, (Option.some.inj (at'.symm.trans h)).symm⟩
    · refine .inr ⟨c, ?_⟩
      cases z <;> first | exact (off c).symm.trans h | exact h
  have keep {b ct d} (h : j.1.table (.digV b ct) = some d) : (j.withStore a x).1.table (.digV b ct) = some d := by
    by_cases c : Oracle.digV b ct = .digV a x.ctV
    · cases c
      rcases read with r | r
      · rw [← r.symm.trans h]; exact at'
      · cases r.1.symm.trans h
    · exact (off c).trans h
  have stores {b y} (h : y ∈ (j.withStore a x).1.stores b) : (b = a ∧ y = x) ∨ (b ≠ a ∧ y ∈ j.1.stores b) := by
    by_cases c : b = a
    · subst c; exact .inl ⟨rfl, (Option.some.inj (here.symm.trans h)).symm⟩
    · exact .inr ⟨c, (update_of_ne c ..).symm.trans h⟩
  have kept {b y} (h : y ∈ j.1.stores b) : y ∈ (j.withStore a x).1.stores b :=
    (update_of_ne (fun e : b = a => by cases (show j.1.stores b = some y from h).symm.trans (e ▸ new)) ..).trans h
  have sub : (j.withStore a x).1.Taken ⊆ insert x.dgV (insert x.dg j.1.Taken) := by
    rintro d (⟨z, h⟩ | ⟨b, y, hy, e⟩)
    · rcases val z d h with ⟨-, rfl⟩ | ⟨-, h⟩
      exacts [.inl rfl, .inr (.inr (.inl ⟨z, h⟩))]
    · rcases stores hy with ⟨-, rfl⟩ | ⟨-, hy⟩
      exacts [.inr (.inl e.symm), .inr (.inr (.inr ⟨b, y, hy, e⟩))]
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
  · have one {z : Oracle S} (b : z.Binds) (c : z ≠ .digV a x.ctV) (h : j.1.table.value z = some x.dgV) : False := by
      rcases read with r | r
      · exact c (i.apart z (.digV a x.ctV) _ b trivial h r)
      · exact r.2 (.inl ⟨z, h⟩)
    rcases val z d h with ⟨rfl, rfl⟩ | ⟨c, h⟩ <;> rcases val z' _ h' with ⟨rfl, e⟩ | ⟨c', h'⟩
    exacts [rfl, (one b' c' h').elim, (one b c (e ▸ h)).elim, i.apart z z' d b b' h h']
  · have w := i.sets n G' h
    exact ⟨w.star, w.size, w.loads, w.sum, fun p l => (off (by nofun)).trans (w.set p l), fun p l κ => (off (by nofun)).trans_ne (w.shut p l κ)⟩
  · by_cases c : b = a
    · subst c; rw [show (j.withStore b x).1.sets b.1 = some G from set]; nofun
    · exact i.stores b (by simpa only [update_of_ne c] using h)
  · refine i.unstored b (Option.eq_none_iff_forall_ne_some.2 fun y hy => ?_)
    cases h.symm.trans (kept hy)
  · obtain ⟨a1, a2, a3, a4⟩ := i.records b l y h
    obtain ⟨y', hy⟩ := Option.ne_none_iff_exists'.1 a1
    exact ⟨Option.ne_none_iff_exists'.2 ⟨y', kept hy⟩, a2, (off (by nofun)).trans a3, a4⟩
  · rcases stores hy with ⟨rfl, rfl⟩ | ⟨-, hy⟩
    · cases (show j.1.sets b.1 = some G' from hG).symm.trans set
      refine ⟨at', fun _ k' ct d e => fresh (.inl ⟨.dig b k' ct d, (off (by nofun)).symm.trans e⟩), fun all => (unall _ all).elim,
        fun _ => ⟨i.unstored b new, fun z hz => ?_⟩, fun z s => ?_, fun n e s => ?_, fun r rq c v m _ s => ?_⟩
      · rw [show (j.withStore b y).1.log.records b = _ from i.unrecorded new] at hz
        cases hz
      all_goals cases open'.symm.trans s
    · have t := i.tries b G' hG y hy
      exact t.carry (fun z hz => off (by rintro rfl; exact hz)) (keep t.digV) rfl rfl rfl rfl rfl rfl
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
  (T (.padW a kw) ≠ none ∨ T (.padV a kw) ≠ none ∨ ∃ ct d, T (.dig a kw ct d) ≠ none) ∨ T (.stream a κ) ≠ none
/-- The potential once `a` is stored. -/
def after (j : Ideal S) (a : Slot S) : ℝ≥0∞ :=
  {z | (j.1.table z ≠ none ∧ j.1.Early z) ∧ ∀ k κ ct d, z ≠ .padW a k ∧ z ≠ .padV a k ∧ z ≠ .dig a k ct d ∧ z ≠ .stream a κ}.encard * guess S
theorem potential_store : Ψ (j.withStore a x) ≤ after j a := by
  refine mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard fun z ⟨h, e⟩ => ?_)) le_rfl
  have back (b : Slot S) (c : update j.1.stores a (some x) b = none) : j.1.stores b = none ∧ b ≠ a := by
    by_cases d : b = a
    · subst d; rw [update_self] at c; cases c
    · exact ⟨(update_of_ne d ..).symm.trans c, d⟩
  rcases z with ⟨b, _⟩ | ⟨b, _⟩ | _ | ⟨b, _⟩ | ⟨b, _⟩ | _ | _ <;> try exact e.elim
  iterate 4 exact ⟨⟨fun c => h ((update_of_ne (by nofun) ..).trans c), (back b e).1⟩, fun _ _ _ _ => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro c <;> cases c
    exact (back _ e).2 rfl⟩
  exact ⟨⟨fun c => h ((update_of_ne (by nofun) ..).trans c), e⟩, fun _ _ _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩
theorem met_le (new : j.1.stores a = none) :
    after j a + mean (unif Bits) (fun kw => mean (unif K) fun κ => ind (j.1.table.Met a kw κ)) ≤ Ψ j := by
  let T := j.1.table
  let E₁ : Set (Oracle S) := {z | T z ≠ none ∧ ∃ k, z = .padW a k ∨ z = .padV a k ∨ ∃ ct d, z = .dig a k ct d}
  let E₂ : Set (Oracle S) := {z | T z ≠ none ∧ ∃ κ, z = .stream a κ}
  let E' : Set (Oracle S) :=
    {z | (T z ≠ none ∧ j.1.Early z) ∧ ∀ k κ ct d, z ≠ .padW a k ∧ z ≠ .padV a k ∧ z ≠ .dig a k ct d ∧ z ≠ .stream a κ}
  let f₁ : Oracle S → Bits := fun | .padW _ k => k | .padV _ k => k | .dig _ k .. => k | _ => 0
  let f₂ : Oracle S → K := fun | .stream _ κ => κ | _ => 0
  have count : E'.encard + (E₁.encard + E₂.encard) ≤ {z | T z ≠ none ∧ j.1.Early z}.encard := by
    rw [← Set.encard_union_eq, ← Set.encard_union_eq]
    · refine Set.encard_le_encard ?_
      rintro z (⟨h, -⟩ | ⟨h, k, rfl | rfl | ⟨ct, d, rfl⟩⟩ | ⟨h, κ, rfl⟩)
      exacts [h, ⟨h, new⟩, ⟨h, new⟩, ⟨h, new⟩, ⟨h, new⟩]
    · rw [Set.disjoint_left]
      rintro z ⟨-, e⟩ (⟨-, k, rfl | rfl | ⟨ct, d, rfl⟩⟩ | ⟨-, κ, rfl⟩)
      exacts [(e k 0 0 0).1 rfl, (e k 0 0 0).2.1 rfl, (e k 0 ct d).2.2.1 rfl, (e 0 κ 0 0).2.2.2 rfl]
    · rw [Set.disjoint_left]
      rintro z ⟨-, k, rfl | rfl | ⟨ct, d, rfl⟩⟩ ⟨-, κ, e⟩ <;> cases e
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
    rintro ((h | h | ⟨ct, d, h⟩) | h)
    · exact .inr ⟨_, ⟨h, kw, .inl rfl⟩, rfl⟩
    · exact .inr ⟨_, ⟨h, kw, .inr (.inl rfl)⟩, rfl⟩
    · exact .inr ⟨_, ⟨h, kw, .inr (.inr ⟨ct, d, rfl⟩)⟩, rfl⟩
    · exact .inl ⟨_, ⟨h, κ, rfl⟩, rfl⟩
  refine (add_le_add le_rfl met).trans ?_
  rw [after, Ψ, ← add_mul, ← add_mul, ← ENat.toENNReal_add, ← ENat.toENNReal_add]
  exact mul_le_mul' (ENat.toENNReal_le.2 count) le_rfl
end DealtWrap.Protocol
