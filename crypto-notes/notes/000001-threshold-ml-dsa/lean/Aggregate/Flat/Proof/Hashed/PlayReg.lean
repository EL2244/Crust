import Aggregate.Flat.Proof.Hashed.Live3RegAll
import Aggregate.Flat.Proof.Hashed.PlayAll
open Aggregate.Iop.MessageClaim Aggregate.Registered.Proof

/-! # Completeness on the hash: the registered form -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Outer Aggregate.Hashed Aggregate.Flat3
open Common (NoDraw)
open Aggregate.Iop.Fields (K)
open Aggregate.Reader (Nw cut posOf)

section
variable [Frame] {D : Log} {rows : ℕ → List Word} {dg : ℕ → ℕ → Flat3.Dig} {depth : ℕ}
theorem ends_of_register (hd : Hashes dg D 0 rows depth) : ∀ h i, h ≤ depth → i < 2 ^ (depth - h) →
    Outer.Ends D (register rows h i) (dg h i)
  | 0, i, _, hi => let ⟨u, a, b⟩ := hd.1 i hi; ⟨u, a, b⟩
  | h + 1, i, hh, hi => by
    have : 2 ^ (depth - h) = 2 * 2 ^ (depth - (h + 1)) := by rw [← pow_succ', show depth - (h + 1) + 1 = depth - h by omega]
    obtain ⟨u, a, b⟩ := hd.2 h hh i hi
    exact ends_bind'.2 ⟨_, ends_of_register hd h _ (by omega) (by omega), ends_bind'.2
      ⟨_, ends_of_register hd h _ (by omega) (by omega), u, a, b⟩⟩
theorem dry_of_register : ∀ h i, NoDraw (register rows h i)
  | 0, _ => fun _ => trivial
  | h + 1, _ => by
    rw [register]
    refine noDraw_bind (fun a => noDraw_bind (fun b => ?_) (dry_of_register h _)) (dry_of_register h _)
    exact fun _ => trivial
end

variable {E : Type} [Field E] [Algebra K E] [Fintype E] [CharP E 2] (c : Coins E) [Fact (c.hw ≤ 8)]
/-- The parts of the registered form, under the root `rg` of the keys. -/
def parts (y : Sys) (P : Pub) (w : ℕ → BitVec 64) (rg : Flat3.Dig (F := frame c)) : Parts (F := frame c) (Carried E) :=
  letI := frame c
  ⟨trees c y P, front c y P, back c y P w, frontSteps c P, backSteps c y P, frontGrinds c y P, backGrinds c y P,
    fun a => c.absorbed P.n a.link.1, 1, fun m i j => if i = 0 then rg j else m.getD (4 + j) 0⟩

omit [CharP E 2] in
theorem run_eq (y P w rg) : run c y P w rg = (parts c y P w rg).check (F := frame c) := rfl
omit [CharP E 2] [Field E] [Algebra K E] [Fintype E] [Fact (c.hw ≤ 8)] in
theorem absorbed_length (n l) : (c.absorbed n l).length = 2 + (n + 1) * c.d := by
  simp [Coins.absorbed, List.length_flatMap, List.map_map, Function.comp_def]
  ring

omit [CharP E 2] in
attribute [local irreducible] run register in
theorem verify_dry (x π) : NoDraw (verify c x π) := by
  letI := frame c
  have key {α : Type} (k n) {a : Calls α} (h : NoDraw a) : NoDraw (keyed c k n a) :=
    noDraw_via (h := fun _ => Common.call _) (fun _ _ => (trivial : True)) h
  unfold verify
  split
  swap
  · trivial
  refine fun name => noDraw_bind (fun rg id => ?_) (key _ _ (dry_of_register _ _))
  unfold checked
  cases c.systems.lookup (byte c (x.2.seen π.1)).val with
  | none => trivial
  | some y =>
    intro id'
    beta_reduce
    split
    · refine fun st => key _ _ (noDraw_map _ ?_)
      rw [run_eq]
      exact Parts.dry _
    · trivial

variable {c}
attribute [local irreducible] treePlan Parts.prover Parts.check register run front back in
theorem completes (hc : Good c) (hd : c.d ≤ 4) {n : ℕ} {ε : ℚ} (ht : ∀ y ∈ c.classes, let P := pubOf (y, true) 0 0 []
      Tally (trees c y P) (frontSteps c P) (backSteps c y P) (frontGrinds c y P) (backGrinds c y P) n ε)
    {T : Pairs} {x : Claim} (hx : x.Sized) {y} (hy : c.systems.lookup (byte c x).val = some y) {rw : ℕ → ℕ → List Word}
    (h0 : rw 0 = (x.listed T).leaf x.n) (h1 : ∀ r, (rw 1 r).length = (trees c y.1 (pubOf y #x.signers x.index x.ct)).width 1)
    (live : let P := pubOf y #x.signers x.index x.ct; SurvQ (F := frame c) (trees c y.1 P) (fun _ => True)
      (listing c y.1 P (sw x.message)) rw ((frontGrinds c y.1 P ++ backGrinds c y.1 P).map oddsQ)) :
    Completes (system c) (T, x) n ε := by
  letI := frame c
  have hy' := class_of (mem_of_lookup hy)
  obtain ⟨-, -, fit⟩ := fits hc hx hy
  set P := pubOf y #x.signers x.index x.ct
  obtain ⟨-, q1, -, -, q3, q4, -⟩ := hc.shapes.1 _ hy'
  have t := ht _ hy'
  have n14 : y.1.n ≤ 14 := (hc.ok.2 _ hy').2.2.2.2.1
  have sm : (trees c y.1 P).Small := ⟨q3, fun i hi => ⟨(q4 i hi).1, by
    by_cases e : i = 1
    · have : 2 ^ y.1.n ≤ 2 ^ 14 := Nat.pow_le_pow_right two_pos n14
      have : y.1.cols P.slots ≤ 2 ^ y.1.t₁.kappa := Sys.cols_le _ (hc.ok.2 _ hy').2.2.1 fit.1.2.2.1
      have : 2 ^ y.1.t₁.kappa ≤ 2 ^ y.1.n := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
      subst e
      show y.1.cols P.slots ≤ _
      unfold Nw; omega
    · exact le_trans (le_of_eq (by simp [trees, Sys.width, e])) ((q4 i hi).2.2.2.2.trans (by unfold Nw; omega))⟩⟩
  let X (rg) := parts c y.1 P (sw x.message) rg
  have ok (rg) : (X rg).Ok := ⟨sm, ⟨show 1 < 3 + _ by omega, rfl⟩, ⟨follows_front fit, follows_back hc.ok hy' _⟩,
    keeps_whole hc.ok hy' fit _, fit_of _ q1, t.single, t.2.1, t.2.2.1, fun a => by
      have : (y.1.n + 1) * c.d ≤ 15 * 4 := Nat.mul_le_mul (by omega) hd
      exact (absorbed_length c _ _).trans_le (show 2 + (y.1.n + 1) * c.d ≤ 8192 by omega), fun _ => rfl⟩
  let named (name : Val) (dg : ℕ → ℕ → Flat3.Dig) := List.ofFn (cv name) ++ List.ofFn (dg 23 0)
  let st (name dg) : Hst := ⟨⟨byte c x, none, 0, x.known (named name dg)⟩, rw, fun _ => dg 23 0, fun _ => dg⟩
  let keys (l : Words Nw) : ℕ := if l.1.headD 0 = 0 then 0 else 2 + 2 ^ 38
  let rank : In c → ℕ := fun
    | (none, .keys l) => keys l
    | (none, _) => 3 + 2 ^ 38
    | (some _, i) => crank (trees c y.1 P) keys i
  have rk (k n) : rank ∘ twoKeys k n = crank (trees c y.1 P) keys := funext fun i => by cases i <;> rfl
  let Q : HPlan (In c) Val (List Word × List Word) := .ask (none, .keys x.hashes) fun name =>
    treePlan (twoKeys 0 (cv name)) 0 23 (rw 0) fun dg => .ask (none, .keys (cut (1 :: x.header (named name dg)))) fun _ =>
      .ask (none, .round (byte c x) 0 0 (cut (x.known (named name dg)))) fun s =>
        (((X (dg 23 0)).prover (st name dg)).mapCell (twoKeys (cv s) (cv name))).mapOut (x.header (named name dg), ·)
  have ln (name dg) : (named name dg).length = 8 + c.hw := by simp only [named, List.length_append, List.length_ofFn]; rfl
  have rise : Rises rank Q 0 (treesFrom (trees c y.1 P) 0 + ((frontGrinds c y.1 P ++ backGrinds c y.1 P).map triesOf).sum + 3) := by
    generalize hn : ((frontGrinds c y.1 P ++ backGrinds c y.1 P).map triesOf).sum = n
    have one (name) : keys (cut (1 :: name)) = 2 + 2 ^ 38 := if_neg (by simp [cut, Nw])
    have zero : keys x.hashes = 0 := if_pos (by simp [Claim.hashes, cut, Nw])
    have b0 : 2 + Flat3.base ((trees c y.1 P).round 0) 0 + 2 ^ 38 = 2 + 2 ^ 38 := by simp [trees, Flat3.base]
    refine rises_ask (Nat.zero_le _) fun name => (tree_rises (i := 0) (n := n + 2) sm (rk _ _) (show 0 < 3 + _ by omega) _
      fun dg => ?_).mono ((congrArg (· + 1) zero).le.trans (by omega)) (by omega)
    refine rises_ask (b0.trans (one _).symm).le fun _ => rises_ask ((congrArg (· + 1) (one _)).le.trans (by norm_num [rank]))
      fun s => (Rises.mapCell _ ?_).mapOut _
    rw [rk]
    refine (Parts.rises (ok _) (st := st name dg) keys rfl ?_).mono (show 3 + 2 ^ 38 + 1 ≤ 2 + Flat3.base 0 1 by norm_num [Flat3.base])
      (hn ▸ le_rfl)
    have := hx.1
    have := hx.2.2.2.2.1.trans_le (digest_le _ _)
    have : c.hw ≤ 8 := Fact.out
    show (x.known _).length ≤ _
    rw [known_length, ln]
    omega
  have risk : Q.Risk (((frontGrinds c y.1 P ++ backGrinds c y.1 P).map Flat3.miss).sum : ℚ) :=
    risk_ask fun name => treePlan_risk fun dg => risk_ask fun _ => risk_ask fun s => risk_mapOut _ (risk_mapCell _ (Parts.risk (ok _) (st := st name dg) live))
  haveI : Nonempty (system c).Pf := ⟨([], [])⟩
  refine (completes_of_plan (system c) (T, x) Q _ _ (rise.fresh fun _ h => h.elim) risk rise.cost (verify_dry c _)
    fun D π h => ?_).mono t.2.2.2.1 (Rat.cast_le.2 t.2.2.2.2)
  obtain ⟨name, a1, a2⟩ := reaches_ask h
  obtain ⟨dg, full, b3⟩ := treePlan_reaches a2
  obtain ⟨id, a3, b4⟩ := reaches_ask b3
  obtain ⟨s, a4, a5⟩ := reaches_ask b4
  obtain ⟨π, a6, rfl⟩ := reaches_mapOut a5
  clear a2 a5 b3 b4 h
  have g0 := ln name dg ▸ (header_facts hx (named name dg)).2
  have at' (j) (hj : j < 8 + c.hw) : (x.header (named name dg)).getD (1 + j) 0 = (named name dg).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, ← List.getElem?_take_of_lt hj, g0, ← List.getD_eq_getElem?_getD]
  have e1 : (fun j : Fin 8 => (x.header (named name dg)).getD (1 + j) 0) = cv name := funext fun j => by
    rw [at' j (by omega), List.getD_append _ _ _ _ (by simp)]
    exact congrFun (ofFn_getD _) j
  have e2 : (fun j : Fin (frame c).hw => (x.header (named name dg)).getD (9 + j) 0) = dg 23 0 := funext fun j => by
    rw [show 9 + j.val = 1 + (8 + j) by omega, at' _ (Nat.add_lt_add_left j.2 8), List.getD_append_right _ _ _ _ (by simp)]
    rw [List.length_ofFn, Nat.add_sub_cancel_left]
    exact congrFun (ofFn_getD (dg 23 0)) j
  obtain ⟨-, -, -, eb, ek⟩ := seen_eq (c := c) hx.1 (named name dg)
  show Outer.Ends D (verify c _ _) True
  unfold verify
  rw [if_pos ⟨hx.1, hx.2.2.2.2.2.2⟩]
  refine ⟨name, a1, ends_then ?_ (via_ends _ (ends_of_register (by rw [← h0]; exact full) 23 0 le_rfl one_pos))⟩
  refine ⟨id, a3, ?_⟩
  unfold checked
  simp only [eb, ek, hy, Option.elim_some]
  refine ⟨id, a3, ?_⟩
  beta_reduce
  rw [if_pos ⟨tests_of hx (ln name dg), rfl⟩, g0, e1, e2]
  rw [run_eq]
  suffices h : Parses (D ∘ twoKeys (cv s) (cv name)) (X (dg 23 0)).check (st name dg).link π from ⟨s, a4, via_ends _ h.ends⟩
  refine Parts.parses (ok _) (st := st name dg) (fun i hi => ?_) h1 (fun _ j hj => ?_) (reaches_mapCell a6)
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    refine ⟨?_, rfl, fun r => by show (rw 0 r).length = 136; rw [h0]; simp [Keys.leaf]⟩
    show Hashes dg _ 0 (rw 0) 23
    simpa only [Hashes, Function.comp, twoKeys, posOf, if_true] using full
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    rfl

theorem tallies3 : ∀ y ∈ three.classes, let P := pubOf (y, true) 0 0 []
    Tally (trees three y P) (frontSteps three P) (backSteps three y P) (frontGrinds three y P) (backGrinds three y P) (2 ^ 33)
      (1 / 2 ^ 43) := by
  unfold Tally treesFrom
  decide +kernel
theorem tallies1 : ∀ y ∈ one.classes, let P := pubOf (y, true) 0 0 []
    Tally (trees one y P) (frontSteps one P) (backSteps one y P) (frontGrinds one y P) (backGrinds one y P) (2 ^ 34)
      (1 / 2 ^ 43) := by
  unfold Tally treesFrom
  decide +kernel

theorem onHash : OnHash := by
  refine ⟨fun T x sig z a b e => ?_, fun T x sig z a b e => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y, three.systems.lookup (byte three x).val = some y := Option.isSome_iff_exists.1
      ((by decide +kernel : ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool,
        (three.systems.lookup ((three.byte + n + if r then 0 else 32) % 256)).isSome) _ (indices a.1).2.1 x.rounded)
    obtain ⟨_, h0, h1, live⟩ := runs.1 T x sig z a b e y hy
    exact (completes three_good le_rfl tallies3 a.1 hy h0 h1 live).mono le_rfl (by norm_num)
  · obtain ⟨y, hy⟩ : ∃ y, one.systems.lookup (byte one x).val = some y := Option.isSome_iff_exists.1
      ((by decide +kernel : ∀ n ∈ [6, 8, 10, 12, 14], ∀ r : Bool,
        (one.systems.lookup ((one.byte + n + if r then 0 else 32) % 256)).isSome) _ (indices a.1).2.1 x.rounded)
    obtain ⟨_, h0, h1, live⟩ := runs.2 T x sig z a b e y hy
    exact (completes one_good (by decide) tallies1 a.1 hy h0 h1 live).mono le_rfl (by norm_num)

theorem served : Served := by
  have sg {T} {x : Claim} {sig z ct} (h : x.Signed sig) (hc : Claim.Sums { x with ct := ct } T z) :
      Claim.Signed { x with ct := ct } sig :=
    ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, hc.1, h.1.2.2.2.2.2.1, h.1.2.2.2.2.2.2⟩, h.2⟩
  refine ⟨fun T x sig hs hp => ?_, fun T x sig hs hp => ?_⟩
  · obtain ⟨z, hz⟩ := complete.1.1 T x sig hs hp
    obtain ⟨ct, hc⟩ := (complete.1.2 T x sig z hs hz).1
    exact ⟨ct, onHash.1 T _ sig z (sg hs hc) hz hc⟩
  · obtain ⟨z, hz⟩ := complete.2.1.1 T x sig hs hp
    obtain ⟨ct, hc⟩ := (complete.2.1.2 T x sig z hs hz).1
    exact ⟨ct, onHash.2 T _ sig z (sg hs hc) hz hc⟩

end Aggregate.Registered
