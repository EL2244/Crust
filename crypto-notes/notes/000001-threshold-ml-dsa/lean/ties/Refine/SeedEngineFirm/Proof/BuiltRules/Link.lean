import Refine.SeedEngineFirm.Proof.BuiltRules.Keep
import Refine.SeedEngine.Proof.Full.Closed.Link
/-! # The link of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Build (ownersOf one)
variable {c d e : Program} {m k n : ℕ}

/-- A given wire or a low bit. No wire that is new in d is one. -/
def Marked (o : Op) : Prop := o = .Given ∨ ∃ a, o = .Low a
theorem unmarked {o : Op} (h : o ≠ .Given) (h' : ∀ a, o ≠ .Low a) : ¬ Marked o := fun k => k.elim h fun ⟨a, e⟩ => h' a e
def Ungiven (c d : Program) : Prop := ∀ w < d.plan.nodes.val.length, c.plan.nodes.val.length ≤ w → ¬ Marked (node d.plan w).op
theorem Ungiven.trans (a : Ungiven c d) (u : Up d e) (b : Ungiven d e) : Ungiven c e := fun w h1 h2 =>
  if o : w < d.plan.nodes.val.length then (u.nodes.2 w o).1 ▸ a w o h2 else b w h1 (by omega)
theorem ungiven_of {N} (e : d.plan.nodes.val = c.plan.nodes.val ++ N) (h : ∀ x ∈ N, ¬ Marked x.op) : Ungiven c d := fun w h1 h2 => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
  unfold node
  rw [e, get_right]
  exact h _ (mem_get (by simpa [e] using h1))
theorem source_slot (y r j) : (Full.source y r j d).2.slot = d.slot := rfl
theorem entered_slot (j r i t) : (Full.entered j r i t d).2.slot = d.slot := rfl
theorem neat_source (u : Few d m) (h : d.slot = 0#usize) (hm : m + 80 < 2 ^ 32) (y r j) : let x := Full.source y r j d
    Neat d x.2 (m + 80) [] ∧ Ungiven d x.2 ∧ At x.2.plan 0#usize x.1.val := by
  have e := drawn_nodes u (by omega) .Source y r j 0#u32 false
  have := u.1
  refine ⟨(Neat.refl u).drawnIn (.inl rfl) _ _ _ _ _ (copies_zero _) hm,
    ungiven_of e fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hx; exact unmarked nofun nofun, ?_⟩
  change At (drawnIn ..).2.plan _ (word _).val
  unfold At node
  rw [word_val (by omega), e]
  exact ⟨by simp [Full.drawnNodes_length], (congrArg Node.slot (get_right _ _ 0)).trans (slot_zero h _)⟩
theorem neat_entered (u : Few d m) (h : d.slot = 0#usize) (hm : m + 200 < 2 ^ 32) (j r i t) : let x := Full.entered j r i t d
    Neat d x.2 (m + 200) [] ∧ Ungiven d x.2 ∧ (At x.2.plan 0#usize x.1.val ∧ d.plan.nodes.val.length ≤ x.1.val) ∧
      ∃ s, x.2.plan.steps.val = d.plan.steps.val ++ [s] ∧ s.out = some x.1 ∧ s.form = none := by
  obtain ⟨a1, a2, -, a3⟩ := (Neat.refl u).maskedIn (bare t (.Input j) r i (one j)) (.Known j 0#u32) (one j) 0#u32 (copies_zero _)
    (fun _ => ⟨formAt_none rfl, nofun⟩) hm
  have := u.1
  have v : (Full.entered j r i t d).1.val = d.plan.nodes.val.length + 1 := word_val (by omega)
  refine ⟨a1, ungiven_of (a3.trans (List.append_assoc ..)) fun x hx => ?_, ⟨?_, by omega⟩, _, a2, by simp only [maskedStep, Full.listed_zero]; rfl, rfl⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hx; exact unmarked nofun nofun
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact unmarked nofun nofun
  · rw [v]
    change At (maskedIn ..).2.plan _ _
    unfold At node
    simp only [a3, Full.drawnNodes, Full.shownNodes, Full.slotsOf_zero, List.mapIdx_cons, List.mapIdx_nil, List.map_cons, List.map_nil,
      List.append_assoc, get_right]
    exact ⟨by simp, slot_zero h _⟩
theorem neat_given (u : Few d m) (h : d.slot = 0#usize) (hm : m + 40 < 2 ^ 32) (i t) : let x := Full.given .K i t 0#u32 d
    Neat d x.2 (m + 40) [] ∧ x.1.val = d.plan.nodes.val.length ∧ x.2.plan.nodes.val.length = d.plan.nodes.val.length + 1 ∧
      At x.2.plan 0#usize x.1.val ∧ x.2.slot = 0#usize ∧ x.2.plan.steps = d.plan.steps := by
  have := u.1
  have v : (Full.given .K i t 0#u32 d).1.val = d.plan.nodes.val.length := word_val (n := d.plan.nodes.val.length) (by omega)
  have e : (Full.given .K i t 0#u32 d).2.plan.nodes.val = d.plan.nodes.val ++ [_] := snoc_val (v := d.plan.nodes) _ (by omega)
  refine ⟨((Neat.refl u).need _).addNode _ (fun _ => nodeAt_of id) hm, v, by simp [e], ?_, h, rfl⟩
  unfold At node
  rw [v, e, Build.getElem!_snoc]
  exact ⟨by simp, slot_zero h _⟩
theorem neat_coin (u : Few d m) (h : d.slot = 0#usize) (hm : m + 200 < 2 ^ 32) (t) : let x := (Full.coin t d).2
    (∃ L, Neat d x (m + 200) L) ∧ Ungiven d x ∧ x.slot = 0#usize ∧ (Rows d → Rows x) := by
  obtain ⟨a1, a2, a3⟩ := neat_source u h (by omega) .All .K 1#usize
  have s : (Full.source .All .K 1#usize d).2.slot = 0#usize := h
  unfold Full.coin
  dsimp only
  generalize Full.source .All .K 1#usize d = a at *
  obtain ⟨l, r, l1, l2, l3, l4, l5⟩ := a1.opened (present_lone a3.1) d.plan.parties.narrow (word t) 8
    (by omega)
  have := a1.few.2.2.1
  refine ⟨⟨_, r.neat⟩, a2, s, r.neat.rows r.fresh fun _ => List.forall_mem_singleton.2 ⟨?_, ?_⟩⟩
  · simp only [rowWires, l1, l2, l3, l4, Full.reads_lone, nats]
    simpa using a3.1.trans_le (show _ ≤ (Full.opened _ _ _ _ a.2).2.plan.nodes.val.length from le_rfl)
  · rw [l5]
    rintro _ ⟨⟩
    show _ < (snoc a.2.plan.publics _).val.length
    rw [word_val (by omega), snoc_val _ (by omega)]; simp

/-! ## Dealers -/
def lateOf (D : Dealer) : List ℕ := nats [D.left, D.right, D.claims, D.last]
/-- From d to e, the lists and rows of the dealers l have been added. -/
structure Deals (d e : Program) (m : ℕ) (l : List Dealer) : Prop where
  neat : Neat d e m (l.flatMap dealerRows)
  slot : e.slot = 0#usize
  late : (l.flatMap lateOf).Nodup ∧ ∀ w ∈ l.flatMap lateOf, d.plan.nodes.val.length ≤ w ∧ w < e.plan.nodes.val.length
  given : ∀ w < e.plan.nodes.val.length, d.plan.nodes.val.length ≤ w → Marked (node e.plan w).op → w ∈ l.flatMap lateOf
  steps : ∀ s ∈ e.plan.steps.val, s ∈ d.plan.steps.val ∨ s.form = none
  zero : ∀ D ∈ l, D.list.val < e.plan.steps.val.length ∧ ∀ w ∈ [listWire e.plan D, D.left.val, D.right.val, D.claims.val], At e.plan 0#usize w
theorem zero_up {D : Dealer} (u : Up d e)
    (x : D.list.val < d.plan.steps.val.length ∧ ∀ w ∈ [listWire d.plan D, D.left.val, D.right.val, D.claims.val], At d.plan 0#usize w) :
    D.list.val < e.plan.steps.val.length ∧ ∀ w ∈ [listWire e.plan D, D.left.val, D.right.val, D.claims.val], At e.plan 0#usize w :=
  ⟨x.1.trans_le u.steps.length_le, by rw [listWire, u.step x.1]; exact fun w hw => (x.2 w hw).up u⟩
theorem Deals.trans {l l'} (a : Deals c d m l) (b : Deals d e k l') : Deals c e k (l ++ l') := by
  have u := b.neat.up
  have := a.neat.up.nodes.1; have := u.nodes.1
  refine ⟨List.flatMap_append ▸ a.neat.trans b.neat, b.slot, ?_, fun w h1 h2 x => ?_, fun s hs => (b.steps s hs).elim (a.steps s) .inr,
    fun D hD => (List.mem_append.1 hD).elim (fun y => zero_up u (a.zero D y)) (b.zero D)⟩ <;> rw [List.flatMap_append]
  · refine ⟨List.nodup_append.2 ⟨a.late.1, b.late.1, fun x hx y hy o => ?_⟩, fun w hw => ?_⟩
    · have := a.late.2 x hx; have := b.late.2 y hy; omega
    · rcases List.mem_append.1 hw with o | o
      exacts [by have := a.late.2 w o; omega, by have := b.late.2 w o; omega]
  · by_cases o : w < d.plan.nodes.val.length
    exacts [List.mem_append_left _ (a.given w o h2 ((u.nodes.2 w o).1 ▸ x)), List.mem_append_right _ (b.given w h1 (by omega) x)]
theorem deals_one (u : Few d m) (h : d.slot = 0#usize) (hm : m + 440 < 2 ^ 32) (after all j) : let x := Full.dealer after all j d
    Deals d x.2 (m + 440) [x.1] := by
  rw [Full.Closed.dealer_eq]
  dsimp only
  generalize word (Full.Closed.depthOf d.plan all j * _) = i
  generalize word (Full.Closed.depthOf d.plan all j) = z
  generalize word (after + 4) = t
  generalize (_ ≤ 2 ^ 20) = p
  obtain ⟨a1, a2, ⟨a3, -⟩, s, a4, a5, a6⟩ := neat_entered ((Neat.refl u).need p).few h (by omega) (word j) .K i t
  have a7 : (Full.entered (word j) .K i t (need d p)).2.slot = 0#usize := (entered_slot ..).trans h
  replace a1 := ((Neat.refl u).need p).then a1
  unfold Full.entered at *
  generalize Full.masked _ _ _ (need d p) = x at *
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := neat_given a1.few a7 (by omega) z t
  generalize Full.given .K z t 0#u32 x.2 = y1 at *
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := neat_given b1.few b5 (by omega) z t
  generalize Full.given .K z t 0#u32 y1.2 = y2 at *
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := neat_given c1.few c5 (by omega) z t
  generalize Full.given .K z t 0#u32 y2.2 = y3 at *
  obtain ⟨e1, e2, e3, -, e5, e6⟩ := neat_given d1.few d5 (by omega) d.plan.terms.slots t
  generalize Full.given .K d.plan.terms.slots t 0#u32 y3.2 = y4 at *
  have up := ((b1.then c1).then d1).then e1
  have st : y4.2.plan.steps.val = d.plan.steps.val ++ [s] := by rw [e6, d6, c6, b6]; exact a4
  have := a1.up.nodes.1; have := u.2.1
  have wv : (word d.plan.steps.val.length).val = _ := word_val (by omega)
  refine ⟨((a1.then up).addRow _ (by omega)).addRow _ (by omega), e5, ?_, fun w h1 h2 o => ?_, fun v hv => ?_, List.forall_mem_singleton.2 ⟨?_, ?_⟩⟩
  · simp only [List.flatMap_singleton, lateOf, nats, List.map_cons, List.map_nil, Full.addRow]
    exact ⟨by simp; omega, by simp; omega⟩
  · change w < y4.2.plan.nodes.val.length at h1
    by_cases q : w < x.2.plan.nodes.val.length
    · exact absurd ((up.up.nodes.2 w q).1 ▸ o :) (a2 w q h2)
    · simp [lateOf, nats]; omega
  · exact (List.mem_append.1 (st ▸ hv)).imp id fun y => by rw [List.mem_singleton.1 y]; exact a6
  · exact wv.trans_lt (lt_of_lt_of_eq (by simp) (congrArg List.length st).symm)
  · have : listWire y4.2.plan ⟨word j, vec [], vec [], z, word d.plan.steps.val.length, z, z, z, z⟩ = x.1.val := by
      simp only [listWire, step, wv, st, Build.getElem!_snoc, a5]; rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(this ▸ a3.up up.up :), (b4.up ((c1.then d1).then e1).up :), (c4.up (d1.then e1).up :), (d4.up e1.up :)⟩
theorem deals_all (after all) : ∀ (l : List ℕ) (d : Program) (m : ℕ), Few d m → d.slot = 0#usize → m + 440 * l.length < 2 ^ 32 →
    let x := l.mapM (m := Makes) (Full.dealer after all) d; Deals d x.2 (m + 440 * l.length) x.1
  | [], _, _, u, h, _ => ⟨.refl u, h, by simp [Full.mapM_nil'], fun _ a b => absurd a (not_lt.2 b), fun _ => .inl, fun _ h => nomatch h⟩
  | j :: l, d, m, u, h, hm => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm _ 440, ← Nat.add_assoc] at hm ⊢
    have a := deals_one u h ((Nat.le_add_right ..).trans_lt hm) after all j
    rw [Full.mapM_cons']
    exact a.trans (deals_all after all l _ _ a.neat.few a.slot hm)
/-- z is c after the link, and e is the program before the lists of the dealers. -/
structure Joined (c e z : Program) : Prop where
  first : (∃ m L, Neat c e m L) ∧ Ungiven c e ∧ (Rows c → Rows e)
  deals : ∃ m, Deals e z m (dealers z.plan)
  sums : z.refused = false → ∀ D ∈ dealers z.plan, ∀ u ∈ D.sums.val, At z.plan 0#usize u.nu.val ∧ c.plan.nodes.val.length ≤ u.quotients.val
theorem joined_link (u : Few c m) (h : c.slot = 0#usize) (hm : m < 2 ^ 31) : ∃ e, Joined c e (Full.link c) := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [Full.Closed.link_eq]
  dsimp only
  generalize Build.afterOf c.plan = after
  generalize hp : ((ownersOf c.plan).flatMap fun j => ([0, 1].filter (Full.Deals c.plan j)).map fun m => (j, m)) = pairs
  have p1 : pairs.length ≤ 64 := by
    rw [← hp, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 2 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simpa using List.length_filter_le _ [0, 1]
  obtain ⟨a1, a2, a3⟩ := neat_mapM (c := c) (fun x : ℕ × ℕ => Full.firstSums x.1 x.2) 280 (fun d => d.slot = 0#usize ∧ Ungiven c d)
    (fun y d => At d.plan 0#usize y.2.2.1.val) (fun _ _ _ a _ x => x.up a) pairs c m (.refl c) u ⟨h, fun _ a b => absurd a (not_lt.2 b)⟩ (by omega)
    fun x _ d k _ v j hk => by
      obtain ⟨x1, x2, x3⟩ := neat_source v j.1 (by omega) (.Known (word x.1) 0#u32) (if x.2 = 0 then .Residue else .Short) (word (if x.2 = 0 then 9 else 20))
      have s := (source_slot (.Known (word x.1) 0#u32) (if x.2 = 0 then .Residue else .Short) (word (if x.2 = 0 then 9 else 20))).trans j.1
      unfold Full.firstSums Full.input
      dsimp only
      generalize Full.source _ _ _ d = z at *
      obtain ⟨y1, y2, -⟩ := neat_entered (x1.need (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)).few s (by omega) (word x.1) .Bit
        (word (if x.2 = 0 then 207 else 200)) 1#usize
      have y := ((Neat.refl x1.few).need _).then y1
      exact ⟨x1.then y, ⟨(entered_slot ..).trans s, (j.2.trans x1.up x2).trans y.up y2⟩, fun _ => x3.up y.up⟩
  have la := Full.mapM_length (fun x : ℕ × ℕ => Full.firstSums x.1 x.2) pairs c
  generalize pairs.mapM (m := Makes) (fun x => Full.firstSums x.1 x.2) c = a at *
  obtain ⟨⟨_, b1⟩, b2, b3, b4⟩ := neat_coin a1.few a2.1 (by omega) after
  generalize Full.coin after a.2 = b at *
  obtain ⟨s1, s2, s3⟩ := neat_mapM (c := b.2) (Full.secondSums after) 280 (fun d => d.slot = 0#usize ∧ Ungiven c d)
    (fun y d => At d.plan 0#usize y.2.nu.val ∧ c.plan.nodes.val.length ≤ y.2.quotients.val) (fun _ _ _ a _ x => ⟨x.1.up a, x.2⟩) a.1 b.2 _ (.refl _)
    b1.few ⟨b3, a2.2.trans b1.up b2⟩ (by omega) fun x hx d k q v j hk => by
      have x1 := ((Neat.refl v).told (bare (word (after + 2)) (.Note (word x.1)) (if x.2.1 = 0 then .Residue else .Short)
        (word (if x.2.1 = 0 then 9 else 20)) (one (word x.1))) ⟨rfl, rfl, vec_nil⟩ (fun _ => formAt_none rfl) (by omega)).1.need
        (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)
      obtain ⟨y1, y2, y3, -⟩ := neat_entered x1.few j.1 (by omega) (word x.1) .Bit (word (if x.2.1 = 0 then 387 else 620)) (word (after + 2))
      have y := x1.then y1
      have z := (b1.up.trans q).trans y.up
      exact ⟨y, ⟨(entered_slot ..).trans j.1, j.2.trans y.up y2⟩, fun ok => ⟨(a3 (z.refused ok) x hx).up z, ((a1.up.trans b1.up).trans q).nodes.1.trans y3.2⟩⟩
  generalize a.1.mapM (m := Makes) (Full.secondSums after) b.2 = s at *
  obtain ⟨⟨_, e1⟩, e2, e3, e4⟩ := neat_coin s1.few s2.1 (by omega) (after + 2)
  generalize Full.coin (after + 2) s.2 = e at *
  have D := deals_all after s.1 (ownersOf c.plan) e.2 _ e1.few e3 (by omega)
  have mem := mapM_mem (Full.dealer after s.1) (ownersOf c.plan) e.2
  have ld := Full.mapM_length (Full.dealer after s.1) (ownersOf c.plan) e.2
  generalize (ownersOf c.plan).mapM (m := Makes) (Full.dealer after s.1) e.2 = d at *
  have ed (x y l f b) : dealers (Full.Closed.retag d.2 x y l (some ⟨word after, .make 2#usize [b, e.1], vec d.1⟩) f d.2.refused).plan = d.1 :=
    vec_val (by omega)
  refine ⟨e.2, ⟨⟨_, _, ((a1.trans b1).then s1).trans e1⟩, s2.2.trans e1.up e2, fun r => e4 (s1.rows fresh_nil (by simp)
    (b4 (a1.rows fresh_nil (by simp) r)))⟩, ⟨_, by rw [ed]; exact { D with neat := D.neat.same }⟩, fun ok y hy v hv => ?_⟩
  obtain ⟨j, g, rfl⟩ := mem y (ed .. ▸ hy)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (mem_vec hv)
  have z := e1.up.trans D.neat.up
  exact (s3 (z.refused ok) q (List.mem_of_mem_filter hq)).imp_left fun y => (At.up y z :)

end Refine.SeedEngineFirm.Builder.Tidy
