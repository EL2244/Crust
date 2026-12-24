import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Proof.Dispute.Marks
import Refine.SeedEngineFirm.Proof.Dispute.Start
import Refine.SeedEngine.Proof.Honest.WidePadsMath
/-! # A true preparer: readings, ranks and names -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-- The premises on a true preparer. -/
structure Honestly (C : Dead R T) (I : field.Whole T) (v : View R) (len : ℕ) (o : Own R) (log : ℕ → ℕ → Bytes) : Prop where
  words : Words64
  laws : Laws C v.P I
  facts : Facts v.toSeen len
  test : TestFacts C v len
  faithful : Faithful C v o log
/-- y has coordinates. -/
def Small (C : Dead R T) (y : R) : Prop := ∃ l, C.Coords l y
/-- A step that keeps the claims true, names the preparer only where E holds, and lists its own value. -/
def Spares (C : Dead R T) (v : View R) (o : Own R) (log : ℕ → ℕ → Bytes) (E : ℕ → Prop) (y : Out R) : Prop :=
  Truthful C v o log y.2 ∧ (∀ V, y.1 = .late V → ¬ V.testBit o.me) ∧ (∀ V, y.1 = .named V → V.testBit o.me → E V) ∧
    ∀ row ring l, y.1 = .accounts row ring l → l.getD (place v o) 0 = ownRow C v o row
/-- The answers y of those who were asked, among them the true one if the preparer was asked. -/
def Among (C : Dead R T) (v : View R) (o : Own R) (W : Walk R) (y : List Bytes) : Prop := y.length = (members W.asked).card ∧
  (o.me ∈ members W.asked → answer C v o W.ask = some y[(listed W.asked).idxOf o.me]!)

theorem Honestly.valid (h : Honestly C I v len o log) : Valid v.P.terms := h.facts.plan.1.toFramed.terms
theorem small_zero (h : Honestly C I v len o log) : Small C 0 := ⟨_, h.laws.zero.1⟩
theorem Small.pt (h : Honestly C I v len o log) {y} (hy : Small C y) : ∃ a, C.IsPt a y := by
  obtain ⟨l, hl⟩ := hy
  obtain ⟨-, p8, -, w3, tw, -⟩ := h.laws.shape
  have lt : ∀ c ∈ l ++ List.replicate (8 - C.parts) 0, c < 2 ^ 64 := fun c m => by
    have := Nat.pow_le_pow_right (show 0 < 256 by omega) w3
    rcases List.mem_append.1 m with m | m
    · have := hl.2.1 c m; omega
    · rw [List.eq_of_mem_replicate m]; omega
  refine ⟨Array.make 8#usize ((l ++ List.replicate (8 - C.parts) 0).map fun c => (⟨BitVec.ofNat 64 c⟩ : U64)) (by simp [hl.1]; omega), l, hl, ?_⟩
  rw [show nats (Array.make 8#usize _ _).val = ((l ++ List.replicate (8 - C.parts) 0).map fun c => (⟨BitVec.ofNat 64 c⟩ : U64)).map UScalar.val by
    simp [nats, -List.map_append, -List.map_map], List.map_map]
  exact (List.map_congr_left fun c m => Nat.mod_eq_of_lt (lt c m)).trans (List.map_id' _)
theorem small_op (h : Honestly C I v len o log) {f : field.Base → Array U64 8#usize → Array U64 8#usize → Result (Array U64 8#usize)} {g : R → R → R}
    (hf : ∀ b, Smalls C v.P b → ∀ a a' x y, Near C a x → Near C a' y → f b a a' ⦃ r => C.IsPt r (g x y) ⦄) {x y} (hx : Small C x) (hy : Small C y) :
    Small C (g x y) := by
  obtain ⟨b, -, hb⟩ := spec_imp_exists (h.laws.base h.valid C.whole rfl)
  have S := h.laws.smalls h.valid b hb
  obtain ⟨a, ha⟩ := hx.pt h
  obtain ⟨a', ha'⟩ := hy.pt h
  obtain ⟨r, -, l, hl, -⟩ := spec_imp_exists (hf b S a a' x y (S.near _ _ ha) (S.near _ _ ha'))
  exact ⟨l, hl⟩
theorem Small.add (h : Honestly C I v len o log) {x y} (hx : Small C x) (hy : Small C y) : Small C (x + y) := small_op h (fun _ S => S.add) hx hy
theorem Small.sub (h : Honestly C I v len o log) {x y} (hx : Small C x) (hy : Small C y) : Small C (x - y) := small_op h (fun _ S => S.sub) hx hy
theorem Small.mul (h : Honestly C I v len o log) {x y} (hx : Small C x) (hy : Small C y) : Small C (x * y) := small_op h (fun _ S => S.mul) hx hy
theorem small_small (h : Honestly C I v len o log) {a : ℕ} (ha : a < C.top) : Small C (small C a) := by
  obtain ⟨p1, -⟩ := h.laws.shape
  refine ⟨a :: List.replicate (C.parts - 1) 0, by simp; omega, fun c m => ?_, h.laws.sizes.2.2.2 _ _ fun i => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    exacts [ha, List.eq_of_mem_replicate m ▸ (Nat.zero_le a).trans_lt ha]
  · cases i with
    | zero => rfl
    | succ i => by_cases c : i < C.parts - 1 <;> simp [c]
theorem coords_length (y : R) : (C.coords y).length = C.parts := by
  unfold Dead.coords
  split
  · next k => exact (Classical.epsilon_spec k).1
  · simp
theorem take_whole (h : Honestly C I v len o log) (y : R) : C.take True (C.put True y) = some y := by
  have two : Degree 2 := .inl rfl
  have e : (⟨.ofNat _ 22⟩ : Usize).val = 22 := by
    show 22 % 2 ^ System.Platform.numBits = 22
    rcases System.Platform.numBits_eq with h | h <;> rw [h]
  have k : Wide.Told 2 C.whole 1 (C.wrap [y]) ∧ C.values (C.wrap [y]) = [y] := by
    have kn := h.laws.known
    clear h
    cases kn
    · exact ⟨.inl ⟨.inr (.inr (.inl rfl)), rfl, .inl rfl⟩, rfl⟩
    · exact ⟨.inl ⟨.inr (.inr (.inr rfl)), rfl, rfl⟩, rfl⟩
    · obtain ⟨l, -, p⟩ := pCoeffs_spec y
      exact ⟨.inr (.inr ⟨.inr rfl, pCoeffs y, l, congrArg Vec.p26 (by simp [pList, List.take_of_length_le l.le, p])⟩), rfl⟩
    · obtain ⟨l, -, p⟩ := coordsL_spec y
      refine ⟨.inr (.inl ⟨.inl ⟨_, .inr rfl, by omega, by omega⟩, coordsL 22 y, l, ?_⟩), by simp [deadL, fieldL, Vec.ls]⟩
      show Vec.two 22 [y] = Vec.two (⟨.ofNat _ 22⟩ : Usize).val (wholeL _ 1 _)
      rw [e]
      simpa [wholeL, readAt] using p.symm
  simp only [Dead.take, Dead.put, if_true, k.1.reads two, Option.map_some, k.2, List.getD_cons_zero]
theorem put_length (h : Honestly C I v len o log) (w : Prop) (y : R) : (C.put w y).length = C.size w := by
  by_cases c : w
  · obtain rfl := eq_true c
    by_contra ne
    exact absurd ((take_whole h y).symm.trans (take_short h.laws True ne)) (by simp)
  · simp [Dead.put, Dead.size, c, List.length_flatMap, le, coords_length]
theorem take_put (h : Honestly C I v len o log) (w : Prop) {y : R} (hy : w ∨ Small C y) : C.take w (C.put w y) = some y := by
  by_cases c : w
  · obtain rfl := eq_true c; exact take_whole h y
  obtain ⟨l, hl⟩ := hy.resolve_left c
  obtain rfl := eq_false c
  have tw := h.laws.shape.2.2.2.2.1
  have e : (List.range C.parts).map (fun c => number (((l.flatMap (le C.width)).drop (C.width * c)).take C.width)) = l := by
    rw [← hl.1]
    have all : ∀ a ∈ l, a < 256 ^ C.width := fun a m => (hl.2.1 a m).trans_le tw
    clear hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have la : (le C.width a).length = C.width := by simp [le]
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons]
      congr 1
      · rw [mul_zero, List.drop_zero, List.take_left' la, number_le, Nat.mod_eq_of_lt (all a (.head _))]
      · refine Eq.trans (List.map_congr_left fun c _ => ?_) (ih fun a m => all a (.tail _ m))
        simp only [Function.comp, Nat.succ_eq_add_one, mul_add, mul_one, add_comm (C.width * c), ← List.drop_drop, List.drop_left' la]
  have pl := put_length h False y
  simp only [Dead.take, Dead.put, if_false, h.laws.coords l y hl] at pl ⊢
  rw [e, if_pos ⟨pl, hl.2.1⟩, hl.2.2]
theorem takeAll_put (h : Honestly C I v len o log) {l : List (Prop × R)} (hl : ∀ a ∈ l, a.1 ∨ Small C a.2) :
    C.takeAll (l.map (·.1)) (l.flatMap fun a => C.put a.1 a.2) = some (l.map (·.2)) := by
  induction l with
  | nil => simp [Dead.takeAll]
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, Dead.takeAll, List.take_left' (put_length h ..), List.drop_left' (put_length h ..),
      take_put h _ (hl a (.head _)), ih fun b m => hl b (.tail _ m), Option.bind_some, Option.map_some]
theorem takeAll_same (h : Honestly C I v len o log) (w : Prop) {l : List R} (hl : ∀ y ∈ l, w ∨ Small C y) :
    C.takeAll (.replicate l.length w) (l.flatMap (C.put w)) = some l := by
  simpa [List.flatMap_map, Function.comp_def, List.map_const'] using takeAll_put h (l := l.map (w, ·)) (by simpa using hl)
theorem takeAll_whole (h : Honestly C I v len o log) (l : List R) : C.takeAll (.replicate l.length True) (l.flatMap (C.put True)) = some l :=
  takeAll_same h True fun _ _ => .inl trivial
theorem agree_self (h : Honestly C I v len o log) (n : ℕ) (y : R) : C.Agree n y y := fun c m => by
  rw [sub_self, h.laws.coords _ _ h.laws.zero.1] at m
  simp [List.eq_of_mem_replicate m]
theorem me_listed (h : Honestly C I v len o log) : o.me ∈ listed (preparers v.P) := mem_listed.2 (mem_members.1 h.faithful.keys.1)
theorem place_idx (h : Honestly C I v len o log) : (listed (preparers v.P)).idxOf o.me = place v o := by
  have lt := List.idxOf_lt_length_of_mem (me_listed h)
  rw [place, ← rank_of_listed v.P lt, List.getElem_idxOf]
theorem place_lt (h : Honestly C I v len o log) : place v o < (listed (preparers v.P)).length :=
  place_idx h ▸ List.idxOf_lt_length_of_mem (me_listed h)
theorem place_at (h : Honestly C I v len o log) : (listed (preparers v.P))[place v o]! = o.me := by
  rw [getElem!_pos (listed (preparers v.P)) _ (place_lt h)]
  simp only [← place_idx h, List.getElem_idxOf]
/-- A set of named ranks holds j only if the rank of j is bad. -/
theorem names_bit {U j : ℕ} {bad : ℕ → Prop} (h : (names U bad).testBit j) : j ∈ listed U ∧ bad ((listed U).idxOf j) := by
  have : ∀ k ≤ (listed U).length, (namesTo U bad k).testBit j → j ∈ listed U ∧ bad ((listed U).idxOf j) := fun k hk => by
    induction k with
    | zero => simp [namesTo]
    | succ k ih =>
      rw [namesTo_succ bad hk]
      split
      · next b =>
        have e := Nat.two_pow_add_eq_or_of_lt (namesTo_lt bad k hk) 1
        rw [mul_one] at e
        rw [add_comm, e, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
        rintro (rfl | c)
        exacts [⟨List.getElem_mem _, by rwa [(listed_nodup U).idxOf_getElem]⟩, ih (by omega) c]
      · exact ih (by omega)
  exact this _ le_rfl (by rwa [namesTo_all bad le_rfl])

variable {E : ℕ → Prop}
theorem spares_stop {x} (h1 : ∀ V, x = .late V → ¬ V.testBit o.me) (h2 : ∀ V, x = .named V → V.testBit o.me → E V)
    (h3 : ∀ row ring l, x = .accounts row ring l → l.getD (place v o) 0 = ownRow C v o row) : Spares C v o log E (stop W x) := ⟨trivial, h1, h2, h3⟩
theorem spares_order : Spares C v o log E (stop W .order) := spares_stop nofun nofun nofun
theorem spares_put {U kind n w} (h : Truthful C v o log (put W U kind n w).2) : Spares C v o log E (put W U kind n w) := ⟨h, nofun, nofun, nofun⟩
theorem spares_named {U} (h : U.testBit o.me → E U) : Spares C v o log E (stop W (.named U)) :=
  spares_stop nofun (fun _ e => Next.named.inj e ▸ h) nofun
theorem spares_accounts {row ring l} (h : l.getD (place v o) 0 = ownRow C v o row) : Spares C v o log E (stop W (.accounts row ring l)) :=
  spares_stop nofun nofun fun _ _ _ e => by cases e; exact h
theorem spares_naming {U k} (h : U.testBit o.me → E U) (hk : U = 0 → Spares C v o log E k) : Spares C v o log E (naming W U k) := by
  unfold naming; split; exacts [hk ‹_›, spares_named h]
/-- Reading names no preparer whose answer reads as c, and goes on with this row. -/
theorem spares_reading {y forms k c} (hy : y.length = (members W.asked).card)
    (hc : o.me ∈ members W.asked → C.takeAll forms y[(listed W.asked).idxOf o.me]! = some c)
    (hk : ∀ z : List (List R), z.length = y.length → (o.me ∈ members W.asked → z.getD ((listed W.asked).idxOf o.me) [] = c) → Spares C v o log E (k z)) :
    Spares C v o log E (reading C W y forms k) := by
  refine spares_naming (fun b => ?_) fun _ => hk _ (List.length_map _) fun m => ?_
  · obtain ⟨m, e⟩ := names_bit b
    rw [hc (mem_members.2 (mem_listed.1 m))] at e; cases e
  · have lt : (listed W.asked).idxOf o.me < y.length := by
      rw [hy, ← listed_length]; exact List.idxOf_lt_length_of_mem (mem_listed.2 (mem_members.1 m))
    have := hc m
    rw [getElem!_pos y _ lt] at this
    simp [List.getElem?_eq_getElem lt, this]
theorem getD_map_lt {y : List R} {j : ℕ} (h : j < y.length) (f : R → R) : (y.map f).getD j 0 = f (y.getD j 0) := by
  simp [List.getElem?_eq_getElem h]
theorem ByRank.place (h : Honestly C I v len o log) {α : Type} {y : List α} (hy : ByRank v.P y) : place v o < y.length :=
  (place_lt h).trans_eq ((listed_length _).trans hy.symm)
theorem mapM_of_each {α β : Type} {f : α → Option β} {g : α → β} {l : List α} (h : ∀ a ∈ l, f a = some (g a)) : l.mapM f = some (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (.head _), ih fun b m => h b (.tail _ m)]
/-- The part of a sum on a range, where each value is there. -/
theorem part_eq (h : Honestly C I v len o log) {k a b S} (e : sumOf C v k a b = some S) (r : ℕ × ℕ) : part C v o S r =
    some ((range' S.terms r.1 r.2).map fun t => t.2 * (value C v o t.1).getD 0).sum := by
  rw [part, mapM_of_each (g := fun t => t.2 * (value C v o t.1).getD 0) fun t m => ?_, Option.map_some]
  obtain ⟨y, ey, -⟩ := h.faithful.values.1 k a b S e t (List.mem_of_mem_drop (List.mem_of_mem_take m))
  simp [Option.mem_def.1 ey]
theorem spares_cut (h : Honestly C I v len o log) {k a b y} (hy : ByRank v.P y)
    (ht : ∀ S ∈ sumOf C v k a b, y.getD (place v o) 0 = whole C v o S + S.constant) : Spares C v o log E (cut C v W k a b y) := by
  unfold cut
  cases e : sumOf C v k a b with
  | none => exact spares_order
  | some S =>
    have r : (y.map (· - S.constant)).getD (place v o) 0 = whole C v o S := by rw [getD_map_lt (hy.place h), ht S e, add_sub_cancel_right]
    simp only [Option.elim_some]
    split
    · next z =>
      refine spares_named fun b => absurd ?_ (names_bit b).2
      rw [place_idx h, r, whole, part_eq h e]; simp [z, range']
    · refine spares_put ?_
      simp only [Truthful, put, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, if_true, e, Option.mem_def, Option.some.injEq]
      rintro _ rfl
      rw [r, whole, part_eq h e]; rfl
theorem spares_descend (h : Honestly C I v len o log) {a y} (hy : ByRank v.P y) (ht : value C v o a = some (y.getD (place v o) 0)) :
    Spares C v o log E (descend C v W a y) := by
  unfold descend
  cases a with
  | carried n => exact spares_accounts (by simp only [ownRow, show o.carried n = _ from ht, Option.getD_some])
  | lane w i =>
    have ht : point C v.toSeen w i = y.getD (place v o) 0 := Option.some.inj ht
    dsimp only
    split
    · next m e =>
      obtain ⟨ring, count, w1, w2, -⟩ := given_facts h.facts.plan.1.toFramed (shownOf_mem e)
      refine spares_accounts ?_
      rw [getD_map_lt (hy.place h), ← ht, h.faithful.points.2.2.2 _ (shownOf_mem e) i, w1.2.1, w2.2.1, add_sub_cancel_right]; rfl
    · next e =>
      split
      · exact spares_accounts ht.symm
      · exact spares_cut h hy fun S eS => ht ▸ h.faithful.lanes w i S eS e
/-- The lanes that the term reads are the points of the preparer. -/
theorem lanes_eq (h : Honestly C I v len o log) {k i} (hk : k ∈ Slots.order v.t) (hi : i < (line v.P k).count.val) :
    ((reads v.P (line v.P k) i).map fun b => C.lane (line v.P k).ring (v.x.points b.1) b.2) = lanesOn C v (line v.P k) i :=
  List.map_congr_left fun a m => by
    have t := h.faithful.points.1.1 k hk i hi a m
    rw [point, (reads_mem h.facts.plan.1.toFramed (h.test.test.2.1.lines k hk) hi a m).2.1]
    split
    exacts [(if_pos t).symm, rfl]
theorem spares_rows (h : Honestly C I v len o log) {a b y} (hf : W.factors.getD (place v o) [] = factors C v o) (hb : a < b) (hl : b ≤ (rows v).length)
    (ht : y.getD (place v o) 0 = term C v o (a, b)) : Spares C v o log E (onRows v W a b y) := by
  unfold onRows
  split
  · exact spares_order
  split
  · exact spares_put (by simpa [Truthful, put] using And.intro hf ht)
  obtain rfl : b = a + 1 := by omega
  obtain ⟨m1, m2⟩ := rows_mem (v := v) (k := a) hl
  refine spares_put ⟨rfl, ?_⟩
  have mem : (Slots.order v.t)[(rows v)[a]!.1]! ∈ Slots.order v.t := by rw [getElem!_pos (Slots.order v.t) _ m1]; exact List.getElem_mem _
  simp only [put, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, hf, ht, term, range', Nat.add_sub_cancel_left,
    List.take_one_drop_eq_of_lt_length (show a < _ from hl), List.map_singleton, List.sum_singleton, List.get_eq_getElem, ← getElem!_pos (rows v) a hl,
    lines, List.getElem?_map, List.getElem?_range m1, Option.map_some, Option.elim_some, ← lanes_eq h mem m2]
  rfl
theorem spares_pads {p i y} (ht : Sent C v o log p i (y.getD (place v o) 0)) : Spares C v o log E (toPads v W p i y) := spares_put ⟨rfl, ht⟩
theorem spares_key {p i B two : ℕ} {a b} (ht : o.me ∈ members two → ∀ c ∈ carrier v.P p, ∃ key, (B, key) ∈ o.covers ++
      ((listed (preparers v.P)).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)) ∧
      (if (listed two).idxOf o.me = 0 then a else b) = spotValue o.setup key (siteOf v.P v.rid v.views p c i B)) :
    Spares C v o log E (toKey v W p i B two a b) := by
  unfold toKey
  cases e : quarrel v.P v.rid v.views [B] p i B with
  | none => exact spares_order
  | some s =>
    refine spares_put fun m => ?_
    obtain ⟨c, ec, e⟩ := Option.bind_eq_some_iff.1 (Option.ite_none_right_eq_some.1 e).2
    obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 e).2
    exact ht m c ec

end Refine.SeedEngineFirm.Dispute
