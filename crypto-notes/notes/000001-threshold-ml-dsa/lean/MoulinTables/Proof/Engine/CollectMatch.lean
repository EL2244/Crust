import MoulinTables.Proof.Engine.Relation

/-! # What a party learns at a pass is what the named points, the values and the tables give -/
noncomputable section
namespace MoulinTables.Run.Over.Collect
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame

theorem map_inverse {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {u : R} (h : IsUnit u) :
    φ (Ring.inverse u) = Ring.inverse (φ u) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit, show φ u = (Units.map (φ : R →* R') u : R') from rfl, Ring.inverse_unit]; rfl
/-- A map of rings that keeps the points keeps the filled points. -/
theorem map_fill {H R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (π : Points H R) (π' : Points H R')
    (hx : ∀ j, φ (π.x j) = π'.x j) {a : R} (h0 : π.Slot a) {a' : R'} (ha : φ a = a') (B : Finset H) (v : R) (y : H → R) (j : H) :
    φ (π.fill a B v y j) = π'.fill a' B (φ v) (fun l => φ (y l)) j := by
  subst ha
  simp only [Points.fill, Points.phi, map_add, map_mul, map_sum, map_prod, map_sub, hx]
  congr 1
  · refine congrArg _ (prod_congr rfl fun u _ => ?_)
    rw [map_inverse φ (h0 u), map_sub, hx]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_inverse φ (by simpa using (h0 l).neg), map_sub, hx]
    refine congrArg _ (congrArg _ (prod_congr rfl fun u hu => ?_))
    rw [map_inverse φ (π.apart l u (ne_of_mem_erase hu).symm), map_sub, hx, hx]

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- A name fixes the batch and the index. -/
theorem name_inj {rid rid' : F.Dg} {a a' : F.Index} (h : F.name rid a = F.name rid' a') : rid = rid' ∧ a = a' := by
  have pos : 0 < F.most := a.pos
  have e : a.val = a'.val := by
    have := congrArg (· % F.most) h
    simpa only [Frame.name, Nat.mul_add_mod_self_right, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2] using this
  refine ⟨(Fintype.equivFin F.Dg).injective (Fin.ext ?_), Fin.ext e⟩
  simp only [Frame.name, e, Nat.add_right_cancel_iff] at h
  exact Nat.eq_of_mul_eq_mul_right pos h
theorem named_self (rid : F.Dg) (a : F.Index) : ∃ b, F.name rid a = F.name rid b := ⟨a, rfl⟩
theorem choose_self {rid : F.Dg} {a : F.Index} (h : ∃ b, F.name rid a = F.name rid b) : h.choose = a := (name_inj h.choose_spec).2.symm
theorem named_other {rid rid' : F.Dg} (ne : rid' ≠ rid) (a : F.Index) : ¬ ∃ b, F.name rid' a = F.name rid b := fun ⟨_, h⟩ => ne (name_inj h).1
theorem mem_items {o : F.Order} {rid : F.Dg} {z : Item} : z ∈ o.items rid ↔ ∃ a : F.Index, (a.val < o.nonces ∧ z = .attempt (F.name rid a)) ∨
    (a.val < o.kits ∧ z = .kit (F.name rid a)) ∨ (a.val < o.coins ∧ z = .coin (F.name rid a)) := by
  simp only [Order.items, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, or_assoc]
theorem under_unique {z : Item} {rid rid' : F.Dg} {a a' : F.Index} (h : Under' z rid a) (h' : Under' z rid' a') : rid = rid' ∧ a = a' := by
  rcases h with rfl | rfl | rfl <;> rcases h' with h | h | h <;> first | exact name_inj (by injection h) | cases h

/-! ## Values of drawn wires -/
section Wires
variable (P : (F.setting C C').Program) (h : (F.setting C C').Hand) (e : (F.setting C C').Replies)
theorem wire_draw (s : F.R.Slot) (k : Sort' p) (g : F.Sources → (F.kind k).V) :
    P.wire (draw s k g) none h e = ∑ U, (F.kind k).up (g (h.t U).1) := by
  simp [Program.wire, draw, MoulinCores.Run.drawn, Wire.drawn, Wire.family, Wire.seeds, Points.at, MoulinCores.Run.val]
theorem wire_owned (s : F.R.Slot) (k : Sort' p) (l : p.Party) (g : F.Sources → (F.kind k).V) :
    P.wire (owned s k l g) none h e = ∑ U with l ∉ U.1, (F.kind k).up (g (h.t U).1) := by
  simp [Program.wire, owned, Wire.known, Wire.family, Wire.seeds, Points.at, MoulinCores.Run.val, sum_filter, apply_ite Subtype.val]
end Wires

variable {X : F.Rules C C'} {g : (z : Z F C C') → ZV F C C' z} {ε : ℝ} {s : Pair} {o : F.Order} {B : (F.setting C C').Record}
  {t t' : F.Streams} {rid d : F.Dg} {j : p.Party} {got} {y : (F.setting C C').Outs}
/-- The point and the value that a pass gives for an output. -/
theorem held_of (req : B.req.prog = o.program (X.layout o)) {k : Sort' p} {n : F.Made k} {u} (hu : o.out k n = some u) :
    let v := (o.program (X.layout o)).wire u.wire none (B.hand t) ((o.program (X.layout o)).run (B.hand t) (B.privs ()) B.named B.stage)
    (((B.result t () rid j d got y).held k n).map (·.point)).getD 0 = (F.kind k).pts.fill ((F.kind k).slot u.wire.slot) C'.1 v (y k n) j ∧
    (((B.result t () rid j d got y).held k n).bind (·.value)).getD 0 = if j ∈ u.knows then v else 0 := by
  have e : (o.program (X.layout o)).out k n = some u := hu
  simp only [Record.result, Record.run, req, e, Option.map_some, Option.getD_some, Option.bind_some]
  exact ⟨rfl, by split_ifs <;> rfl⟩
theorem held_none (req : B.req.prog = o.program (X.layout o)) {k : Sort' p} {n : F.Made k} (hu : o.out (C := C) (C' := C') k n = none) :
    (((B.result t () rid j d got y).held k n).map (·.point)).getD 0 = 0 := by
  have e : (o.program (X.layout o)).out k n = none := hu
  simp only [Record.result, req, e, Option.map_none, Option.getD_none]
/-- An owner in `C⁺` reads known streams alone. -/
theorem own_known {β : Type} [AddCommMonoid β] (k : ∀ U, U ≠ C' → t U = t' U) {l : p.Party} (hl : l ∈ C'.1) (f : F.Sources → β) :
    ∑ U with l ∉ U.1, f (t U).1 = ∑ U with l ∉ U.1, f (t' U).1 :=
  sum_congr rfl fun U hU => by rw [k U fun e => (mem_filter.1 hU).2 (e ▸ hl)]

variable (vo : ValuesOut) (G : Given X ε) (req : B.req.prog = o.program (X.layout o)) (fair : Fair s (B.hand t)) (deep : F.depth ≤ B.stage)
include G in
theorem seeds_card : p.seeds + 1 = Fintype.card (Sets p.Party p.f) := by
  rw [G.frame.seeds, Fintype.card_finset_len, Fintype.card_fin]
include vo G req fair deep in
theorem matches_attempt {V : Vault p} (m : Mine F.R) {a : F.Index} (ha : a.val < o.nonces) (hV : V.nonces (F.name rid a) = nonceOf C' t s a) :
    Matches (C' := C') g (learn m rid (B.result t () rid j d got y)) j (naming t' y a (.attempt (F.name rid a))) V (.attempt (F.name rid a)) := by
  obtain ⟨v₁, v₂, v₃⟩ := (vo p F C C' (X.layout o) o s (B.hand t) (B.privs ()) B.named B.stage G.frame (seeds_card G) (fun _ => fair) deep a).1 ha
  simp only [Matches, learn, dif_pos (named_self rid a), choose_self, naming, hV]
  refine ⟨trivial, fun i => ?_, fun i => ?_, funext fun i => ?_, fun i r hr => ?_, fun c => ?_, trivial, trivial⟩
  · rw [(held_of req (k := .ring 16) (n := (a, .inl i)) (if_pos ⟨ha, rfl⟩)).1]
    exact (map_fill F.down₁ _ _ G.frame.down₁.1 (F.words.isSlot _) (G.frame.down₁.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₁.fill _ _ · _ j) (v₁ i))
  · rw [(held_of req (k := .ring 15) (n := (a, .inr i)) (if_pos ⟨ha, rfl⟩)).1]
    exact (map_fill F.down₂ _ _ G.frame.down₂.1 (F.words.isSlot _) (G.frame.down₂.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₂.fill _ _ · _ j) (v₂ i))
  · rw [(held_of req (k := .zero) (n := (a, i)) (if_pos ha)).1, wire_draw]
    simp only [Named.atZero, nonceOf, Finset.sum_apply]; rfl
  · refine (sum_eq_single r (fun r' _ ne => held_none req (k := .lane r') (n := (a, i)) (if_neg fun c => ne (Fin.ext (c.2.symm.trans hr))))
      (by simp)).trans ?_
    rw [(held_of req (k := .lane r) (n := (a, i)) (if_pos ⟨ha, hr⟩)).1, wire_draw]
    simp only [nonceOf, Finset.sum_apply]
    exact congrArg (F.R.ptsQ.fill _ _ _ · j) (funext fun l => (sum_eq_single (f := fun r' => (y (.lane r') (a, i) l : Fq)) r
      (fun r' h ne => (ne (Fin.ext ((mem_filter.1 h).2.symm.trans hr))).elim) (by simp [hr])).symm)
  · rw [(held_of req (k := .wide) (n := (a, some c)) (if_pos ha)).1]
    exact congrArg (F.R.ptsL.fill _ _ · _ j) (v₃ c _ (if_pos ha))
include vo G req fair deep in
theorem matches_kit {V : Vault p} (m : Mine F.R) {a : F.Index} (ha : a.val < o.kits) (hV : V.kits (F.name rid a) = kitOf C' t a)
    (k : ∀ U, U ≠ C' → t U = t' U) {ck} (hk : Keys C' t a ck (g (.inr (.kitKeys (F.name rid a))))) :
    Matches (C' := C') g (learn m rid (B.result t () rid j d got y)) j (naming t' y a (.kit (F.name rid a))) V (.kit (F.name rid a)) := by
  obtain ⟨v₁, v₂⟩ := (vo p F C C' (X.layout o) o s (B.hand t) (B.privs ()) B.named B.stage G.frame (seeds_card G) (fun _ => fair) deep a).2 ha
  have seed (l) (b) : ∑ U with l ∉ U.1, (t U).1.seed a l b = let n := (naming t' y a (.kit (F.name rid a))).seeds C'.1 (g (.inr (.kitKeys (F.name rid a)))) l
      if b then n.2 else n.1 := by
    simp only [Named.seeds, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.seed a l b)]; cases b <;> rfl
    · rw [if_neg hl]; cases b
      exacts [((hk l).1 hl).1, ((hk l).1 hl).2.1]
  have guard (l) : ∑ U with l ∉ U.1, (t U).1.guard a l false =
      (naming t' y a (.kit (F.name rid a))).guardKey C'.1 (g (.inr (.kitKeys (F.name rid a)))) l := by
    simp only [Named.guardKey, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.guard a l false)]
    · rw [if_neg hl]; exact ((hk l).1 hl).2.2.1
  have seed (l b e) := (wire_owned (o.program (X.layout o)) (B.hand t) e (F.kitSlot a) .key l (·.seed a l b)).trans (seed l b)
  have guard (l e) := (wire_owned (o.program (X.layout o)) (B.hand t) e default .guard l (·.guard a l false)).trans (guard l)
  have blind (l e) := (wire_draw (o.program (X.layout o)) (B.hand t) e default .guard (·.guard a l true)).trans (hk l).2.1
  have hs (l b) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .key) (n := (a, l, b)) (if_pos ha)
  have hg (l) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .guard) (n := (a, l, false)) (if_pos ha)
  have hg' (l) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .guard) (n := (a, l, true)) (if_pos ha)
  simp only [Bool.false_eq_true, if_false, if_true, mem_singleton] at hs hg hg'
  simp only [Matches, learn, dif_pos (named_self rid a), choose_self, hV]
  refine ⟨rfl, ?_, fun b => ?_, fun l => ?_, fun l => ?_, ?_, ?_⟩
  · rw [(held_of req (k := .wide) (n := (a, none)) (if_pos ha)).1]
    exact congrArg (F.R.ptsL.fill _ _ · _ j) (v₁ _ (if_pos ha))
  · rw [(held_of req (k := .bit) (n := (a, b)) (if_pos ha)).1]
    exact (map_fill F.embE _ _ F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) _ _ _ _).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (v₂ b _ (if_pos ha)))
  · exact Prod.ext ((hs l false).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (seed l false _)))
      ((hs l true).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (seed l true _)))
  · exact Prod.ext ((hg l).1.trans (congrArg (F.R.ptsL.fill _ _ · _ j) (guard l _)))
      ((hg' l).1.trans (congrArg (F.R.ptsL.fill _ _ · _ j) (blind l _)))
  · refine Prod.ext ?_ ?_
    · exact (sum_congr rfl fun l _ => (hs l false).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (seed j false _)))
    · exact (sum_congr rfl fun l _ => (hs l true).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (seed j true _)))
  · exact (sum_congr rfl fun l _ => (hg l).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (guard j _)))
include req in
theorem matches_coin {V : Vault p} (m : Mine F.R) {a : F.Index} (ha : a.val < o.coins) (hV : F.R.enc (V.coins (F.name rid a)) = tossOf t a)
    (k : ∀ U, U ≠ C' → t U = t' U) {kk} (hk : Keys C' t a (g (.inr (.coinKeys (F.name rid a)))) kk) :
    Matches (C' := C') g (learn m rid (B.result t () rid j d got y)) j (naming t' y a (.coin (F.name rid a))) V (.coin (F.name rid a)) := by
  have gate (l) : ∑ U with l ∉ U.1, (t U).1.toss a (.inr (l, 0)) =
      (naming t' y a (.coin (F.name rid a))).gateKey C'.1 (g (.inr (.coinKeys (F.name rid a)))) l := by
    simp only [Named.gateKey, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.toss a (.inr (l, 0)))]
    · rw [if_neg hl]; exact ((hk l).1 hl).2.2.2
  have gate (l e) := (wire_owned (o.program (X.layout o)) (B.hand t) e default .toss l (·.toss a (.inr (l, 0)))).trans (gate l)
  have h (x) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .toss) (n := (a, x)) (if_pos ha)
  have h₀ (l) := h (.inr (l, 0))
  have h₁ (l) := (h (.inr (l, 1))).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (wire_draw ..))
  have h₂ (l) := (h (.inr (l, 2))).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (wire_draw ..))
  have h₃ (b) := (h (.inl b)).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (wire_draw ..))
  simp only [mem_singleton] at h₀
  simp only [Matches, learn, dif_pos (named_self rid a), choose_self, hV]
  refine ⟨Prod.ext (h₃ false) (h₃ true), fun l => ?_, ?_⟩
  · exact Prod.ext ((h₀ l).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (gate l _)))
      (Prod.ext ((h₁ l).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (hk l).2.2.1)) ((h₂ l).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (hk l).2.2.2)))
  · exact (sum_congr rfl fun l _ => (h₀ l).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (gate j _)))
/-- Items under other names are kept as they were. -/
theorem matches_other {V : Vault p} {m : Mine F.R} {n z rid'} {a : F.Index} (out : (F.setting C C').Result) (u : Under' z rid' a) (ne : rid' ≠ rid)
    (h : Matches (C' := C') g m j n V z) : Matches (C' := C') g (learn m rid out) j n V z := by
  rcases u with rfl | rfl | rfl <;> simpa only [Matches, learn, dif_neg (named_other ne a)] using h

end MoulinTables.Run.Over.Collect
