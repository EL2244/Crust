import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Dispute.PadsUnder
import Refine.SeedEngineFirm.Proof.Dispute.Spots
/-! # A true preparer keeps the identities of pads -/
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

theorem pieces_flatten : ∀ l : List Bytes, pieces (l.map List.length) l.flatten = some l
  | [] => rfl
  | a :: l => by simp [pieces, pieces_flatten l]
theorem mapM_all {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [h a (.head _), mapM_all fun b m => h b (.tail _ m)]
theorem tags_sub {α β γ : Type} {f : α × β → Option γ} : ∀ {l : List α} {m : List β} {r},
    (l.zip m).mapM (fun a => (f a).map fun y => (a.1, a.2, y)) = some r → (r.map (·.1)).Sublist l
  | [], _, _, e | _ :: _, [], _, e => by obtain rfl := Option.some.inj e; simp
  | a :: l, b :: m, r, e => by
    simp only [List.zip_cons_cons, List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨_, ⟨y, -, rfl⟩, s, es, e⟩ := e
    obtain rfl := Option.some.inj e
    exact (tags_sub es).cons_cons _
theorem spot_length (setup key : Bytes) (s : Site) : (spotValue setup key s).length = valueBytes s := by simp [spotValue, pack, valueBytes, le]
/-- The values of a key read back. -/
theorem key_some {P} (L : Laws C P I) {ring} (fr : FirmRing (firmBits P) ring) (hc : classOf ring = C.cls) (setup key : Bytes) {s : Site}
    (hk : s.kind = classAt ring) (hK : ring = .K → s.count = 256) : (keyValue C ring s (spotValue setup key s)).isSome := by
  let x := padValue key (padInput setup s.round s.view s.kind s.set) s.kind
  let l := (List.range s.count).map fun i => let a := s.first + i * s.step; if s.kind = .Bits then ((x (a / 8)).testBit (a % 8)).toNat else x a
  have e : spotValue setup key s = pack (valueBits s) l := rfl
  have n : l.length = s.count := by simp [l]
  have all : ∀ b, s.kind ≠ .Bits → (∀ i, x i < b) → ∀ y ∈ l, y < b := fun b k hb y m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    simpa [k] using hb _
  have wide : s.kind = .Wide → (unpack 16 s.count (spotValue setup key s)).isSome := fun k => by
    have w : valueBits s = 16 := by simp [valueBits, k, classNo]
    rw [e, w, ← n, Codes.unpack_pack (all _ (by simp [k]) fun i => w ▸ padValue_lt key _ (by simp [k]) (by simp [k]) i)]; rfl
  have long : s.kind = .Long → (unpackQ s.count (spotValue setup key s)).isSome := fun k => by
    rw [e, show valueBits s = 23 by simp [valueBits, k, classNo], ← n, Codes.unpackQ_pack (all _ (by simp [k]) fun i => by
      simpa only [x, k] using padValue_long ..)]; rfl
  have short : s.kind = .Short → (unpackS s.count (spotValue setup key s)).isSome := fun k => by
    rw [e, show valueBits s = 10 by simp [valueBits, k, classNo], ← n, Codes.unpackS_pack (all _ (by simp [k]) fun i => by
      simp only [x, k, padValue]; split; exacts [‹_›, padSpare_lt _ _ true i])]; rfl
  rcases fr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨k, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> simp only [keyValue, Option.isSome_map, classOf] <;>
    first | exact wide hk | exact long hk | exact short hk | skip
  · have b : valueBits s = 1 := by simp [valueBits, hk, classAt, classOf, classNo]
    have u := Codes.unpack_pack (w := 1) (l := l) fun y m => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
      simp only [hk, classAt, classOf, List.getD_cons_zero, if_true]
      exact Bool.toNat_lt _
    unfold unpack at u ⊢
    rw [e, b, ← n, if_pos (by by_contra c; rw [if_neg (by simpa [Nat.mul_comm] using c)] at u; cases u)]; rfl
  · have w : program.Ring.K = C.whole := (L.classes _ (.inl (.inr (.inr (.inl rfl)))) hc).1 trivial
    simp [Dead.take, ← w, decode, spot_length, valueBytes, hK rfl, valueBits, hk, classAt, classOf, classNo]
theorem or_two_pow_pair {j k : ℕ} (h : j ≠ k) : 2 ^ j ||| 2 ^ k = 2 ^ j + 2 ^ k := by
  rcases h.lt_or_gt with c | c
  exacts [pair_add c, by rw [Nat.or_comm, pair_add c, Nat.add_comm]]
/-- The pairs among U that hold j. -/
theorem own_pairs {U n j : ℕ} (hU : U < 2 ^ n) (hn : n ≤ 32) (hj : j ∈ listed U) :
    ((List.range (2 ^ n)).filter fun B => (members B).card = 2 ∧ B &&& U = B).filter (·.testBit j) = ((listed U).erase j).map fun l => 2 ^ j + 2 ^ l := by
  obtain ⟨j32, ju⟩ := mem_listed.1 hj
  have le := Nat.pow_le_pow_right (show 0 < 2 by omega) hn
  have s1 : (((List.range (2 ^ n)).filter fun B => (members B).card = 2 ∧ B &&& U = B).filter (·.testBit j)).Pairwise (· < ·) :=
    (List.pairwise_lt_range.filter _).filter _
  have s2 : (((listed U).erase j).map fun l => 2 ^ j + 2 ^ l).Pairwise (· < ·) := List.pairwise_map.2
    (((listed_sorted U).sublist List.erase_sublist).imp fun h => Nat.add_lt_add_left (Nat.pow_lt_pow_right (by omega) h) _)
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (s1.imp le_of_lt) (s2.imp le_of_lt)
    ((List.perm_ext_iff_of_nodup (s1.imp ne_of_lt) (s2.imp ne_of_lt)).2 fun B => ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, (listed_nodup U).mem_erase_iff]
  constructor
  · rintro ⟨⟨b, c, s⟩, t⟩
    obtain ⟨l, ne, e⟩ : ∃ l, l ≠ j ∧ members B = {j, l} := by
      obtain ⟨x, y, ne, e⟩ := card_eq_two.1 c
      have : j ∈ ({x, y} : Finset ℕ) := e ▸ mem_members.2 ⟨j32, t⟩
      rcases mem_insert.1 this with rfl | k
      exacts [⟨y, ne.symm, e⟩, ⟨x, mem_singleton.1 k ▸ ne, by rw [e, mem_singleton.1 k, pair_comm]⟩]
    obtain ⟨l32, lb⟩ := mem_members.1 (e ▸ (by simp : l ∈ ({j, l} : Finset ℕ)))
    have lu : U.testBit l := by rw [← s, Nat.testBit_and] at lb; simp_all
    refine ⟨l, ⟨ne, mem_listed.2 ⟨l32, lu⟩⟩, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [← or_two_pow_pair ne.symm]
    by_cases i32 : i < 32
    · have := congrArg (i ∈ ·) (e.trans (pair_members j32 l32).symm)
      simp only [mem_members, i32, true_and, eq_iff_iff] at this
      exact Bool.eq_iff_iff.2 this.symm
    · rw [Nat.testBit_lt_two_pow (b.trans_le (le.trans (Nat.pow_le_pow_right (by omega) (by omega)))), Nat.testBit_or, Nat.testBit_two_pow,
        Nat.testBit_two_pow]
      simp; omega
  · rintro ⟨l, ⟨ne, m⟩, rfl⟩
    obtain ⟨l32, lu⟩ := mem_listed.1 m
    rw [← or_two_pow_pair ne.symm]
    exact ⟨⟨(pair_in ju lu ▸ Nat.and_le_right).trans_lt hU, by rw [pair_members j32 l32, card_pair ne.symm], pair_in ju lu⟩, by simp⟩
theorem entries_plain {P : Plan} {l : Load} (h : ¬ l.Packed) (e : ℕ) : entries P l e = [] := by
  unfold entries; split
  · exact absurd ⟨_, ‹_›⟩ h
  · rfl

/-- The form of the preparer on an entry of a bundle, and its keys with their values. -/
def entryForm (C : Dead R T) (v : View R) (a : ℕ × ℕ × ℕ × ℕ) : R := (lineOf v.P a.2.2.1).elim 0 (formOn C v · a.2.2.2 a.1)
def keysAt (C : Dead R T) (v : View R) (o : Own R) (p : ℕ) (c : Carrier) (i : ℕ) : List (ℕ × Bytes × R) := (padKeys o c).map fun a =>
  let s := siteOf v.P v.rid v.views p c i a.1
  (a.1, spotValue o.setup a.2 s, (keyValue C (step v.P p).ring s (spotValue o.setup a.2 s)).getD 0)
/-- The true answer on pads reads as the forms and the values of the keys. -/
theorem said_true (h : Honestly C I v len o log) {p i c} (hp : p < v.P.steps.val.length) (ec : carrier v.P p = some c)
    (cls : classOf (step v.P p).ring = C.cls) {all} (ea : all = entries v.P c.load (elementOf c i)) (hs : ∀ a ∈ all, (lineOf v.P a.2.2.1).isSome ∧ Small C (entryForm C v a))
    {own} (eo : own = (padKeys o c).map (·.1)) {x} (hx : onPads C v o p i = some x) :
    ((pieces (all.map (fun _ => C.size False) ++ own.map fun B => valueBytes (siteOf v.P v.rid v.views p c i B)) x).bind fun b =>
      ((b.take all.length).mapM (C.take False)).bind fun parts => ((own.zip (b.drop all.length)).mapM fun a =>
        (keyValue C (step v.P p).ring (siteOf v.P v.rid v.views p c i a.1) a.2).map fun y => (a.1, a.2, y)).map (parts, ·)) =
      some (all.map (entryForm C v), keysAt C v o p c i) := by
  obtain ⟨-, -, rg, -, -, pk, -⟩ := carrier_facts h.facts hp ec
  have e' : entries v.P c.load ((c.first + i) % c.load.count) = all := by
    rw [ea, elementOf]; split; rfl
    rw [entries_plain ‹_›, entries_plain ‹_›]
  simp only [onPads, ec, Option.bind_some, e'] at hx
  split at hx
  swap; · cases hx
  rw [mapM_all (g := fun a => C.put False (entryForm C v a)) fun a m => by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (hs a m).1
    simp [entryForm, e, formOn, lanesOn]] at hx
  obtain rfl := Option.some.inj hx
  let vals := (padKeys o c).map fun a => spotValue o.setup a.2 (siteOf v.P v.rid v.views p c i a.1)
  have := pieces_flatten (all.map (fun a => C.put False (entryForm C v a)) ++ vals)
  simp only [List.map_append, List.map_map, List.flatten_append, vals, Function.comp_def, put_length h, spot_length] at this
  rw [eo, List.map_map, List.flatMap_def]
  erw [this]
  simp only [Option.bind_some, List.take_left' (List.length_map _), List.drop_left' (List.length_map _), List.mapM_map, Function.comp_def]
  rw [mapM_all (g := entryForm C v) fun a m => take_put h False (.inr (hs a m).2), Option.bind_some, List.zip_map', List.mapM_map,
    Function.comp_def, mapM_all (g := fun a => let s := siteOf v.P v.rid v.views p c i a.1
      (a.1, spotValue o.setup a.2 s, (keyValue C (step v.P p).ring s (spotValue o.setup a.2 s)).getD 0)) fun a _ => ?_]
  · rfl
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (key_some h.laws (h.facts.rings p hp) cls o.setup a.2 (s := siteOf v.P v.rid v.views p c i a.1)
    (by simp [siteOf, rg]) fun k => by
      have np : ¬ c.load.Packed := by
        rintro ⟨s, e⟩
        obtain ⟨_, _, _, B, -⟩ := (carrier_kinds h.facts hp ec).2.2.resolve_right fun k => by rw [k.2.1] at e; cases e
        have := B.ring
        rw [rg, k] at this
        rcases this with (r | r | r | r | r) | ⟨_, r, -⟩ <;> cases r
      simp [siteOf, offsets, rg, k, np])
  simp [e]

theorem pads_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) {terms} (hw : W.wait = .pads terms)
    {y} (hy : Among C v o W y) {E} : Spares C v o log E (onPadsOf C v W log terms y) := by
  have k := ok.wait
  simp only [Truthful, hw] at tr k
  obtain ⟨-, hp, o3, -, cls⟩ := k
  obtain ⟨kind, pd, c, ec, hs⟩ := tr
  replace ec := Option.mem_def.1 ec
  obtain ⟨-, -, rg, sd, -⟩ := carrier_facts h.facts hp ec
  have st := h.facts.plan.2.2.1
  have hU : W.asked < 2 ^ v.P.terms.n.val := ok.ask.2.2 ▸ Nat.and_le_right.trans_lt st.2.2.2.1
  have n32 : v.P.terms.n.val ≤ 32 := st.1.2.2.1.trans (by omega)
  have sub : ∀ l ∈ listed W.asked, l ∈ listed (preparers v.P) := fun l m => by
    obtain ⟨a, b⟩ := mem_listed.1 m
    rw [← ok.ask.2.2, Nat.testBit_and, Bool.and_eq_true] at b
    exact mem_listed.2 ⟨a, b.2⟩
  have full : c.load.Packed → W.asked = preparers v.P := fun ⟨s, e⟩ => by
    obtain ⟨_, _, _, B, -⟩ := (carrier_kinds h.facts hp ec).2.2.resolve_right fun k => by rw [k.2.1] at e; cases e
    rw [o3, ← sd, B.senders]
  unfold onPadsOf
  simp only [ec, Option.elim_some]
  set all := entries v.P c.load (if c.load.Packed then (c.first + W.ask.n[1]!) % c.load.count else W.ask.n[1]!) with ea
  generalize es : (listed W.asked).mapIdx _ = said
  have once : ∀ s ∈ said, ∀ q ∈ s, (q.2.map (·.1)).Nodup := fun s ms q eq => by
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 (es ▸ ms)
    obtain ⟨b, -, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨_, -, eq⟩ := Option.bind_eq_some_iff.1 eq
    obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 eq
    refine (tags_sub er).nodup (List.Nodup.filter _ ?_)
    split
    exacts [(crewSets_sorted ..).imp ne_of_lt, List.nodup_range.filter _]
  have ls : said.length = (listed W.asked).length := by rw [← es, List.length_mapIdx]
  -- what the preparer has said, if it was asked
  have mine : o.me ∈ listed W.asked → said[(listed W.asked).idxOf o.me]! = some (all.map (entryForm C v), keysAt C v o W.ask.n[0]! c W.ask.n[1]!) ∧
      c.load.senders.testBit o.me := fun m => by
    have t : c.load.senders.testBit o.me := by rw [sd, ← o3]; exact (mem_listed.1 m).2
    obtain ⟨_, -, k1, -⟩ := hs t
    have lt := List.idxOf_lt_length_of_mem m
    have an := hy.2 (mem_members.2 (mem_listed.1 m))
    simp only [answer, kind, if_pos (And.intro pd cls)] at an
    refine ⟨?_, t⟩
    rw [getElem!_pos said _ (ls ▸ lt)]
    simp only [← es, List.getElem_mapIdx, List.getElem_idxOf]
    refine said_true h hp ec cls rfl (fun a ma => ?_) ?_ an
    · obtain ⟨⟨k, e, -⟩, s, -⟩ := k1 a ma
      exact ⟨by simp [Option.mem_def.1 e], s⟩
    · unfold padKeys
      split
      · exact h.faithful.keys.2.symm
      · rw [own_pairs hU n32 m, sd, ← o3, List.map_map]; rfl
  refine spares_naming (fun b => ?_) fun _ => ?_
  · obtain ⟨m, bad⟩ := names_bit b
    obtain ⟨e, t⟩ := mine m
    obtain ⟨z, hz, k1, k2⟩ := hs t
    rw [getElem!_pos (listed W.asked) _ (List.idxOf_lt_length_of_mem m), List.getElem_idxOf, e] at bad
    refine absurd ⟨_, rfl, z, hz, fun a ma e => ?_, ?_⟩ bad
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ma
      simp only [List.getElem_zip, List.getElem_map] at e ⊢
      exact (k1 _ (List.getElem_mem _)).2.2 e
    · simp only [keysAt, List.map_map, Function.comp_def, List.zipWith_map_right, List.zipWith_self, add_comm (ite ..)]
      exact k2
  split
  · next a ea' =>
    have ma := List.mem_of_find?_eq_some ea'
    obtain ⟨lt, e1⟩ := List.mem_zipIdx' ma
    have pk : c.load.Packed := by by_contra np; simp [ea, entries_plain np] at lt
    have m : o.me ∈ listed W.asked := by rw [full pk]; exact mem_listed.2 (mem_members.1 h.faithful.keys.1)
    obtain ⟨e, t⟩ := mine m
    obtain ⟨_, -, k1, -⟩ := hs t
    obtain ⟨⟨k, ek, ko, ks⟩, -⟩ := k1 a.1 (e1 ▸ List.getElem_mem lt)
    rw [Option.mem_def.1 ek, Option.elim_some]
    refine spares_put ⟨rfl, ko, ?_⟩
    have j : (listed W.asked).idxOf o.me = place v o := by rw [full pk, place_idx h]
    have jl : place v o < said.length := by rw [ls, full pk]; exact place_lt h
    rw [j, getElem!_pos said _ jl] at e
    simp [put, column, List.getElem?_eq_getElem jl, e, lt, ← e1, entryForm, Option.mem_def.1 ek, ks]
  next =>
  generalize ecl : ((listed W.asked).zip said).flatMap _ = claims
  have true' : ∀ a ∈ claims, a.2.1 ∈ listed W.asked ∧ (a.2.1 = o.me → ∃ key, (a.1, key) ∈ o.covers ++ ((listed (preparers v.P)).map fun l =>
      (2 ^ o.me + 2 ^ l, o.pairs l)) ∧ a.2.2 = spotValue o.setup key (siteOf v.P v.rid v.views W.ask.n[0]! c W.ask.n[1]! a.1)) := fun a ma => by
    obtain ⟨⟨u, s⟩, mu, ma⟩ := List.mem_flatMap.1 (ecl ▸ ma)
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem mu
    have j1 : j < (listed W.asked).length := by simp at hj; omega
    obtain ⟨rfl, rfl⟩ : (listed W.asked)[j] = u ∧ said[j]'(ls ▸ j1) = s := by simpa using ej
    cases es' : said[j]'(ls ▸ j1) with
    | none => simp [es'] at ma
    | some q =>
      simp only [es', Option.elim_some, List.mem_map] at ma
      obtain ⟨b, mb, rfl⟩ := ma
      refine ⟨List.getElem_mem _, fun e => ?_⟩
      dsimp only at e
      have := (mine (e ▸ List.getElem_mem j1)).1
      rw [← e, (listed_nodup _).idxOf_getElem, getElem!_pos said _ (ls ▸ j1), es'] at this
      obtain rfl := Option.some.inj this
      obtain ⟨key, mk, rfl⟩ := List.mem_map.1 mb
      refine ⟨key.2, ?_, rfl⟩
      unfold padKeys at mk
      split at mk
      · exact List.mem_append_left _ mk
      · obtain ⟨l, ml, rfl⟩ := List.mem_map.1 mk
        exact List.mem_append_right _ (List.mem_map.2 ⟨l, sub l (by rw [o3, ← sd]; exact List.mem_of_mem_erase ml), rfl⟩)
  have order : claims.Pairwise fun a b => a.2.1 < b.2.1 ∨ a.1 ≠ b.1 := by
    rw [← ecl, List.pairwise_flatMap]
    refine ⟨fun a ma => ?_, List.pairwise_iff_getElem.2 fun i j hi hj ij x mx z mz => ?_⟩
    · cases e : a.2 with
      | none => exact .nil
      | some q => exact List.pairwise_map.2 ((List.pairwise_map.1 (once _ (List.of_mem_zip ma).2 q e)).imp .inr)
    · have := List.pairwise_iff_getElem.1 (listed_sorted W.asked) i j (by simp at hi; omega) (by simp at hj; omega) ij
      have tag : ∀ (a : ℕ × Option (List R × List (ℕ × Bytes × R))) x, x ∈ a.2.elim [] (·.2.map fun b => (b.1, a.1, b.2.1)) → x.2.1 = a.1 := by
        rintro ⟨a, _ | q⟩ x m
        · cases m
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl
      rw [tag _ _ mx, tag _ _ mz, List.getElem_zip, List.getElem_zip]
      exact .inl this
  cases el : (claims.filter _).getLast? with
  | none => exact spares_order
  | some a =>
  obtain ⟨ma, ne⟩ := List.mem_filter.1 (List.mem_of_getLast? el)
  obtain ⟨f, ef⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ma, by simp⟩ : (claims.find? (·.1 = a.1)).isSome)
  have mf := List.mem_of_find?_eq_some ef
  have fB : f.1 = a.1 := by simpa using List.find?_some ef
  simp only [ef, Option.map_some, Option.getD_some, decide_eq_true_eq] at ne
  have lt : f.2.1 < a.2.1 := by
    obtain ⟨-, l1, l2, e, no⟩ := List.find?_eq_some_iff_append.1 ef
    rw [e] at ma order
    rcases List.mem_append.1 ma with m | m
    · simpa using no a m
    · rcases List.mem_cons.1 m with rfl | m
      exacts [absurd rfl ne, ((List.pairwise_cons.1 (List.pairwise_append.1 order).2.1).1 a m).resolve_right (not_not.2 fB)]
  simp only [Option.elim_some, ef, Option.map_some, Option.getD_some]
  refine spares_key fun m c' ec' => ?_
  obtain rfl : c' = c := Option.some.inj ((Option.mem_def.1 ec').symm.trans ec)
  obtain ⟨f1, f2⟩ := true' f mf
  obtain ⟨a1, a2⟩ := true' a ma
  have f32 := (mem_listed.1 f1).1
  have a32 := (mem_listed.1 a1).1
  have two : listed (2 ^ f.2.1 + 2 ^ a.2.1) = [f.2.1, a.2.1] := List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
    ((listed_sorted _).imp le_of_lt) (by simp [lt.le]) ((List.perm_ext_iff_of_nodup (listed_nodup _) (by simp [lt.ne])).2 fun l => by
      rw [mem_listed, ← mem_members, ← pair_add lt, pair_members f32 a32]; simp)
  rw [← pair_add lt, pair_members f32 a32] at m
  rw [two]
  rcases mem_insert.1 m with e | e
  · simpa [e, fB] using f2 e.symm
  · rw [if_neg (by simp [mem_singleton.1 e, List.idxOf_cons_ne _ lt.ne])]
    exact a2 (mem_singleton.1 e).symm

end Refine.SeedEngineFirm.Dispute
