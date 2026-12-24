import Refine.SeedEngineFirm.Proof.HonestSearch.Pads
/-! # A true preparer keeps the identities of ties -/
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

theorem mapM_each {α β : Type} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r → ∀ a ∈ l, (f a).isSome
  | a :: l, r, e, b, m => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e1, _, e2, -⟩ := e
    rcases List.mem_cons.1 m with rfl | m
    exacts [by simp [e1], mapM_each e2 b m]
theorem filter_zip {α β : Type} (l : List α) (p : α → Bool) {F : α × ℕ → β} {G : α → β} (h : ∀ a ∈ l.zipIdx, F a = G a.1) :
    (l.zipIdx.filter (p ·.1)).map F = (l.filter p).map G := by
  rw [List.map_congr_left fun a m => h a (List.mem_of_mem_filter m)]
  conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.filter_map, List.map_map]
  rfl
theorem pair_cases {a b j l : ℕ} (h : a ≠ b) (ne : l ≠ j) (e : 2 ^ a + 2 ^ b = 2 ^ j + 2 ^ l) : j = a ∧ l = b ∨ j = b ∧ l = a := by
  rw [← or_two_pow_pair h, ← or_two_pow_pair ne.symm] at e
  have p := congrArg (·.testBit j) e
  have q := congrArg (·.testBit l) e
  simp only [Nat.testBit_or, Nat.testBit_two_pow, decide_true, Bool.true_or, Bool.or_true, Bool.or_eq_true, decide_eq_true_eq] at p q
  omega

theorem ties_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) {gap} (hw : W.wait = .ties gap)
    {y} (hy : Among C v o W y) : Spares C v o log (Excused C v o W y) (onTiesOf C v W log gap y) := by
  have k := ok.wait
  simp only [Truthful, hw] at tr k
  obtain ⟨all', g0, lg, -⟩ := k
  obtain ⟨kind, tr⟩ := tr
  obtain ⟨ly, an⟩ := hy
  rw [all'] at ly an
  replace an := an h.faithful.keys.1
  rw [place_idx h] at an
  simp only [answer, kind, if_neg g0, onTies, Option.map_eq_some_iff] at an
  obtain ⟨sums, es, ex⟩ := an
  have each := mapM_each es
  let own (a : ℕ × ℕ × ℕ) : R := (sumOf C v a.1 a.2.1 a.2.2).elim 0 (whole C v o)
  rw [mapM_all (g := own) fun a m => by
    have := each a m
    cases e : sumOf C v a.1 a.2.1 a.2.2 with
    | none => simp [e] at this
    | some S =>
      obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 this
      rw [e, Option.bind_some] at ez
      simp only [own, e, whole, Option.bind_some, Option.elim_some, ez, Option.getD_some]] at es
  obtain rfl := Option.some.inj es
  have pl := place_lt h
  have pa : (listed (preparers v.P))[place v o] = o.me := (getElem!_pos (listed (preparers v.P)) _ pl).symm.trans (place_at h)
  unfold onTiesOf
  extract_lets all names' parts k sums weigh constants others said c pads
  have ll : said.length = all.length := List.length_mapIdx
  let mine := (tieSums C v).map own ++ (others o.me).map fun l => weighedPads C v o l (0, (shared v.P (2 ^ o.me + 2 ^ l)).length)
  have e : said[place v o]! = some mine := by
    rw [getElem!_pos said _ (ll ▸ pl)]
    simp only [said, all, List.getElem_mapIdx, pa, ← ex]
    have := takeAll_whole h mine
    simp only [mine, List.length_append, List.length_map] at this
    convert this using 4
    simp only [others]
    split
    · rw [← List.filterMap_eq_map, List.filterMap_filter]
      exact List.filterMap_congr fun l _ => by simp [List.length_eq_zero_iff]
    · rfl
  have lc : c.length = (members (preparers v.P)).card := by rw [List.length_map, ll, listed_length]
  have ec : ∀ i, cell c (place v o) i = mine.getD i 0 := fun i => by
    rw [getElem!_pos said _ (ll ▸ pl)] at e
    simp [cell, c, List.getElem?_eq_getElem (ll ▸ pl : place v o < said.length), e]
  have lk : parts.length ≤ k := by simp [k, names', tieSums, parts]
  have sum : ∀ a ∈ names'.zipIdx, mine.getD a.2 0 = own a.1 := fun a m => by
    obtain ⟨lt, e⟩ := List.mem_zipIdx' m
    simp [mine, List.getElem?_append_left (show a.2 < ((tieSums C v).map own).length by simpa using lt), e, names', lt]
  have first : ∀ a ∈ parts.zipIdx, ((4, a.1), a.2) ∈ names'.zipIdx ∧ sumOf C v 4 a.1.1 a.1.2 = some (Dispute.gap C v a.1.1 a.1.2) ∧
      constants.getD a.2 0 = (Dispute.gap C v a.1.1 a.1.2).constant := fun a m => by
    obtain ⟨lt, e⟩ := List.mem_zipIdx' m
    have m' : ((4, a.1), a.2) ∈ names'.zipIdx := List.mem_zipIdx_iff_getElem?.2 (by
      simp [names', tieSums, List.getElem?_append_left (show a.2 < ((gaps v.P C.whole).map (4, ·)).length by simpa using lt), e, parts, lt])
    have := each _ (List.fst_mem_of_mem_zipIdx m')
    refine ⟨m', ?_, by simp [constants, List.getElem?_append_left (show a.2 < (parts.map fun a => (Dispute.gap C v a.1 a.2).constant).length by
      simpa using lt), e, lt]⟩
    simp only [sumOf, show ¬ 4 ≤ 1 by omega, show ¬ 4 = 2 by omega, show ¬ 4 = 3 by omega, if_false, if_true] at this ⊢
    exact if_pos (by by_contra k; rw [if_neg k] at this; cases this)
  refine spares_naming (fun b => ?_) fun z => ?_
  · obtain ⟨-, bad⟩ := names_bit b
    rw [place_idx h, e] at bad
    refine absurd ⟨_, rfl, fun s hs => ?_⟩ bad
    rw [tr s (lg ▸ hs), h.faithful.gap s (lg ▸ hs), filter_zip parts (·.2 = s)
      (G := fun a => whole C v o (Dispute.gap C v a.1 a.2) + (Dispute.gap C v a.1 a.2).constant) fun a m => by
      obtain ⟨m', e1, e2⟩ := first a m
      rw [sum _ m', e2]; simp only [own, e1, Option.elim_some]]
    congr 1
    by_cases s0 : s = 0
    swap; · simp [s0]
    by_cases F : C.whole = .F
    swap; · simp [sums, F]
    simp only [s0, F, and_self, if_true, sums]
    refine congrArg _ (List.map_congr_left fun a m => ?_)
    obtain ⟨lt, ea⟩ := List.mem_zipIdx' m
    rw [sum ((5, a.2, 0), parts.length + a.2) (List.mem_zipIdx_iff_getElem?.2 (by simp [names', tieSums, F, parts, lt]))]
    simp [constants, sums, F, lt, ← ea, weigh, own]
  split
  · next a ea =>
    have m := List.mem_of_find?_eq_some ea
    refine spares_cut h (by simp [ByRank, column_length, lc]) fun S eS => ?_
    have pc : place v o < c.length := by rw [List.length_map, ll]; exact pl
    have : ((column c a.2).map (· + if a.2 < parts.length then constants.getD a.2 0 else 0)).getD (place v o) 0 =
        cell c (place v o) a.2 + if a.2 < parts.length then constants.getD a.2 0 else 0 := by
      simp [column, cell, List.getElem?_eq_getElem pc]
    rw [this, ec, sum a m]
    simp only [own, Option.mem_def.1 eS, Option.elim_some]
    congr 1
    obtain ⟨lt, e1⟩ := List.mem_zipIdx' m
    split
    · next g =>
      obtain ⟨m', e2, e3⟩ := first (parts[a.2], a.2) (List.mem_zipIdx_iff_getElem?.2 (by simp))
      have : a.1 = (4, parts[a.2]) := Option.some.inj ((List.mem_zipIdx_iff_getElem?.1 m).symm.trans (List.mem_zipIdx_iff_getElem?.1 m'))
      rw [this] at eS
      rw [e3, Option.some.inj (e2.symm.trans eS)]
    · next g =>
      have : a.1.1 = 5 := by
        have m5 : a.1 ∈ (if C.whole = .F then (List.range (summed v.P).length).map (5, ·, 0) else []) := by
          rw [e1]; simp only [names', tieSums]
          rw [List.getElem_append_right (by simpa [parts] using g)]; exact List.getElem_mem _
        split at m5
        · obtain ⟨_, -, e⟩ := List.mem_map.1 m5; rw [← e]
        · cases m5
      simp only [sumOf, this, Option.mem_def] at eS
      norm_num at eS
      rw [← eS.2.2.2]
  split
  · next a ea =>
    obtain ⟨m1, m2⟩ := List.mem_product.1 (show (a.1, a.2) ∈ _ from List.mem_of_find?_eq_some ea)
    obtain ⟨lt, ne⟩ : a.1 < a.2 ∧ pads a.1 a.2 ≠ pads a.2 a.1 := by simpa using List.find?_some ea
    have sym : a.2 ∈ others a.1 ↔ a.1 ∈ others a.2 := by
      simp only [others]; split <;> simp [(listed_nodup _).mem_erase_iff, all, lt.ne, lt.ne', Nat.add_comm, show a.1 ∈ listed _ from m1,
        show a.2 ∈ listed _ from m2]
    have in1 : a.2 ∈ others a.1 := by by_contra n; exact ne (by simp [pads, n, mt sym.2 n])
    have pad : ∀ l ∈ others o.me, cell c (rank v.P o.me) (k + (others o.me).idxOf l) =
        weighedPads C v o l (0, (shared v.P (2 ^ o.me + 2 ^ l)).length) := fun l m => by
      rw [show rank v.P o.me = place v o from rfl, ec]
      simp [mine, k, names', List.idxOf_lt_length_of_mem m]
    have two : listed (2 ^ a.1 + 2 ^ a.2) = [a.1, a.2] := List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm)
      ((listed_sorted _).imp le_of_lt) (by simp [lt.le]) ((List.perm_ext_iff_of_nodup (listed_nodup _) (by simp [lt.ne])).2 fun l => by
        rw [mem_listed, ← mem_members, ← pair_add lt, pair_members (mem_listed.1 m1).1 (mem_listed.1 m2).1]; simp)
    refine spares_put ?_
    simp only [Truthful, put, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, if_false,
      pads, m1, m2, in1, sym.1 in1, and_self, if_true, Option.toList_some, two]
    intro l nl e
    rcases pair_cases lt.ne nl e with ⟨e1, rfl⟩ | ⟨e1, rfl⟩
    · simpa [← e1] using pad _ (e1 ▸ in1)
    · rw [e]
      simpa [← e1, List.idxOf_cons_ne _ (e1 ▸ lt.ne)] using pad _ (e1 ▸ sym.1 in1)
  · refine spares_naming (fun _ => ?_) fun _ => spares_order
    simp only [Excused, hw]
    intro j hj
    have jl : j < all.length := by rw [listed_length, ← ly]; exact hj
    have := not_not.1 fun k => names_pos jl k z
    rw [getElem!_pos said _ (ll ▸ jl)] at this
    simp only [said, List.getElem_mapIdx, ← getElem!_pos all j jl] at this
    exact this

end Refine.SeedEngineFirm.Dispute
