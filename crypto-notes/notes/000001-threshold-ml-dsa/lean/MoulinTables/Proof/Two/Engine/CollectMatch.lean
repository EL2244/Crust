import MoulinTables.Proof.Two.Engine.Relation

/-! # What a party learns at a pass is what the named points, the values and the tables give -/
noncomputable section
namespace MoulinTables.Two.Run.Over.Collect
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame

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
theorem batch_name (ok : F.Ok) (rid : F.Dg) (a : F.Index) : F.R.batch (F.name rid a) = batchOf rid := by
  rw [ok.batch, Frame.name, batchOf, Nat.add_comm, Nat.add_mul_div_right _ _ a.pos, Nat.div_eq_of_lt a.2, Nat.zero_add]
theorem mem_items {o : F.Order} {rid : F.Dg} {z : Item} : z ∈ o.items rid ↔ ∃ a : F.Index, (a.val < o.attempts ∧ z = .attempt (F.name rid a)) ∨
    (a.val < o.coins ∧ z = .coin (F.name rid a)) := by
  simp only [Order.items, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
theorem under_unique {z : Item} {rid rid' : F.Dg} {a a' : F.Index} (h : Under' z rid a) (h' : Under' z rid' a') : rid = rid' ∧ a = a' := by
  rcases h with rfl | rfl <;> rcases h' with h | h <;> first | exact name_inj (by injection h) | cases h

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
  {t t' : F.Streams} {rid d : F.Dg} {j : p.Party} {got} {y : (F.setting C C').Outs} {ρ : F.Index → Pairs F.R}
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
theorem matches_attempt {V : Vault p} (m : Mine F.R) {a : F.Index} (ha : o.Has a) (hV : V.attempts (F.name rid a) = attemptOf C' t s a)
    (k : ∀ U, U ≠ C' → t U = t' U) {ck} (hk : Keyed C' t a ck (g (.inr (.keys (F.name rid a)))) (g (.inr (.deltas (batchOf rid))))) :
    Matches (C' := C') g (learn m rid (B.result t () rid j d got y) ρ) j (naming t' y (ρ a) a (.attempt (F.name rid a))) V
      (.attempt (F.name rid a)) := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆⟩ :=
    vo p F C C' (X.layout o) o s (B.hand t) (B.privs ()) B.named B.stage G.frame (seeds_card G) (fun _ => fair) deep a ha
  have pos : 0 < o.attempts := (Nat.zero_le _).trans_lt ha
  have hid : hiddenAt g (F.name rid a) = (g (.inr (.keys (F.name rid a))), g (.inr (.deltas (batchOf rid)))) := by
    rw [hiddenAt, batch_name G.frame]
  have seed (l) (b) : ∑ U with l ∉ U.1, (t U).1.seed a l b =
      let n := (naming t' y (ρ a) a (.attempt (F.name rid a))).seeds C'.1 (hiddenAt g (F.name rid a)) l; if b then n.2 else n.1 := by
    simp only [Named.seeds, naming, hid]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.seed a l b)]; cases b <;> rfl
    · rw [if_neg hl]; cases b
      exacts [((hk l).1 hl).1, ((hk l).1 hl).2.1]
  have label (l) : (∑ U with l ∉ U.1, (t U).1.label a l, ∑ U with l ∉ U.1, (t U).1.delta l) =
      (naming t' y (ρ a) a (.attempt (F.name rid a))).labels C'.1 (hiddenAt g (F.name rid a)) l := by
    simp only [Named.labels, naming, hid]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.label a l), own_known k hl (·.delta l)]
    · rw [if_neg hl]; exact Prod.ext ((hk l).1 hl).2.2.1 ((hk l).1 hl).2.2.2.1
  have seed (l b e) := (wire_owned (o.program (X.layout o)) (B.hand t) e (F.slot a) .key l (·.seed a l b)).trans (seed l b)
  have first (l i c e) : (o.program (X.layout o)).wire (owned default (.small i) l (·.label a l i c)) none (B.hand t) e =
      ((naming t' y (ρ a) a (.attempt (F.name rid a))).labels C'.1 (hiddenAt g (F.name rid a)) l).1 i c := by
    rw [wire_owned, ← label l]; simp only [Finset.sum_apply]; rfl
  have second (l i c e) : (o.program (X.layout o)).wire (owned default (.small i) l (·.delta l i c)) none (B.hand t) e =
      ((naming t' y (ρ a) a (.attempt (F.name rid a))).labels C'.1 (hiddenAt g (F.name rid a)) l).2 i c := by
    rw [wire_owned, ← label l]; simp only [Finset.sum_apply]; rfl
  have hs (l b) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .key) (n := (a, l, b)) (if_pos ha)
  have hl (l i c) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .small i) (n := .label a l c) (if_pos ha)
  have hd (l i c) := held_of (t := t) (rid := rid) (j := j) (d := d) (got := got) (y := y) req (k := .small i) (n := .delta l c) (if_pos pos)
  simp only [mem_singleton] at hs hl hd
  simp only [Matches, learn, dif_pos (named_self rid a), choose_self, hV]
  refine ⟨⟨rfl, fun i => ?_, fun i => ?_, funext fun i => ?_, fun i r hr => ?_, rfl, rfl⟩, ⟨fun c i => ?_, fun c i => ?_, fun i => ?_, fun b => ?_⟩,
    fun l => ?_, fun l i c => ⟨?_, ?_⟩, ?_, ?_, rfl⟩
  · rw [(held_of req (k := .ring p.row.wideTop) (n := (a, .inl i)) (if_pos ⟨ha, rfl⟩)).1]
    exact (map_fill F.down₁ _ _ G.frame.down₁.1 (F.words.isSlot _) (G.frame.down₁.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₁.fill _ _ · _ j) (v₁ i))
  · rw [(held_of req (k := .ring p.row.narrowTop) (n := (a, .inr i)) (if_pos ⟨ha, rfl⟩)).1]
    exact (map_fill F.down₂ _ _ G.frame.down₂.1 (F.words.isSlot _) (G.frame.down₂.2.1 _) _ _ _ _).trans (congrArg (F.R.pts₂.fill _ _ · _ j) (v₂ i))
  · rw [(held_of req (k := .zero) (n := (a, i)) (if_pos ha)).1, wire_draw]
    simp only [Named.atZero, attemptOf, Finset.sum_apply]; rfl
  · refine (sum_eq_single r (fun r' _ ne => held_none req (k := .lane r') (n := (a, i)) (if_neg fun c => ne (Fin.ext (c.2.symm.trans hr))))
      (by simp)).trans ?_
    rw [(held_of req (k := .lane r) (n := (a, i)) (if_pos ⟨ha, hr⟩)).1, wire_draw]
    simp only [attemptOf, naming, Finset.sum_apply]
    exact congrArg (F.R.ptsQ.fill _ _ _ · j) (funext fun l => (sum_eq_single (f := fun r' => (y (.lane r') (a, i) l : Fq)) r
      (fun r' h ne => (ne (Fin.ext ((mem_filter.1 h).2.symm.trans hr))).elim) (by simp [hr])).symm)
  · rw [(held_of req (k := .small i) (n := .second a c) (if_pos ha)).1]
    exact congrArg ((F.R.pts i).fill _ _ · _ j) (v₃ i c _ (if_pos ha))
  · rw [(held_of req (k := .small i) (n := .gram a c) (if_pos ha)).1]
    exact congrArg ((F.R.pts i).fill _ _ · _ j) (v₄ i c _ (if_pos ha))
  · rw [(held_of req (k := .small i) (n := .mask a) (if_pos ha)).1]
    exact congrArg ((F.R.pts i).fill _ _ · _ j) (v₅ i _ (if_pos ha))
  · rw [(held_of req (k := .bit) (n := (a, b)) (if_pos ha)).1]
    exact (map_fill F.embE _ _ F.pointsE.1 (F.isSlotE _) (F.pointsE.2 _) _ _ _ _).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (v₆ b _ (if_pos ha)))
  · exact Prod.ext ((hs l false).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (seed l false _)))
      ((hs l true).1.trans (congrArg (F.R.ptsK.fill _ _ · _ j) (seed l true _)))
  · exact (hl l i c).1.trans (congrArg ((F.R.pts i).fill _ _ · _ j) (first l i c _))
  · exact (hd l i c).1.trans (congrArg ((F.R.pts i).fill _ _ · _ j) (second l i c _))
  · refine Prod.ext ?_ ?_
    · exact (sum_congr rfl fun l _ => (hs l false).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (seed j false _)))
    · exact (sum_congr rfl fun l _ => (hs l true).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (seed j true _)))
  · refine Prod.ext (funext₂ fun i c => ?_) (funext₂ fun i c => ?_)
    · exact (sum_congr rfl fun l _ => (hl l i c).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (first j i c _)))
    · exact (sum_congr rfl fun l _ => (hd l i c).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (second j i c _)))
include req in
theorem matches_coin {V : Vault p} (m : Mine F.R) {a : F.Index} (ha : a.val < o.coins) (hV : F.R.enc (V.coins (F.name rid a)) = tossOf t a)
    (k : ∀ U, U ≠ C' → t U = t' U) {kk dd} (hk : Keyed C' t a (g (.inr (.coinKeys (F.name rid a)))) kk dd) :
    Matches (C' := C') g (learn m rid (B.result t () rid j d got y) ρ) j (naming t' y (ρ a) a (.coin (F.name rid a))) V (.coin (F.name rid a)) := by
  have gate (l) : ∑ U with l ∉ U.1, (t U).1.toss a (.inr (l, 0)) =
      (naming t' y (ρ a) a (.coin (F.name rid a))).gateKey C'.1 (g (.inr (.coinKeys (F.name rid a)))) l := by
    simp only [Named.gateKey, naming]
    by_cases hl : l ∈ C'.1
    · rw [if_pos hl, own_known k hl (·.toss a (.inr (l, 0)))]
    · rw [if_neg hl]; exact ((hk l).1 hl).2.2.2.2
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
      (Prod.ext ((h₁ l).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (hk l).2.1)) ((h₂ l).trans (congrArg (F.R.ptsK.fill _ _ · _ j) (hk l).2.2)))
  · exact (sum_congr rfl fun l _ => (h₀ l).2).trans ((sum_ite_eq ..).trans ((if_pos (mem_univ _)).trans (gate j _)))
/-- Items under other names are kept as they were. -/
theorem matches_other {V : Vault p} {m : Mine F.R} {n z rid'} {a : F.Index} (out : (F.setting C C').Result) (u : Under' z rid' a) (ne : rid' ≠ rid)
    (h : Matches (C' := C') g m j n V z) : Matches (C' := C') g (learn m rid out ρ) j n V z := by
  rcases u with rfl | rfl <;> simpa only [Matches, learn, dif_neg (named_other ne a)] using h

end MoulinTables.Two.Run.Over.Collect
