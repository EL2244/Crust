import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Quantum.Proof.Hashed.FollowPlan
open Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Coupling.Idx L} {Z : Pairing I}

theorem link_congr {h g : In (V L) → Ans L} (e : ∀ d k v, g (.next d k v) = h (.next d k v)) :
    ∀ (v : List (V L)) y k, link g y k v = link h y k v
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: v, y, k => by rw [link, link, e, link_congr e v]
theorem calls_congr {p : Game.Setup L} {h g : In (V L) → Ans L} (e : ∀ x, ¬ Veiled p x → g x = h x) (τ τ' : Place (V L) → V L) {x}
    (hx : Luck.IsChain x) : calls g τ' x = calls h τ x := by
  have n := link_congr fun d k v => e (.next d k v) id
  cases x with
  | deal s i n' H => simp only [calls, n, e (.deal ..) id, e (.totals ..) id]
  | kings d => exact congrArg Prod.snd (e _ id)
  | check s st j b z =>
    refine congrArg (z.dg.elim 0) (funext fun d => congrArg Prod.snd ((n ..).trans ?_))
    rw [e (.kings d) id, e _ id]
  | _ => exact hx.elim
theorem muls_congr {p : Game.Setup L} {h g : In (V L) → Ans L} (e : ∀ x, ¬ Veiled p x → g x = h x) (y) : muls g y = muls h y := by
  have n := link_congr fun d k v => e (.next d k v) id
  unfold muls
  dsimp only
  rw [n, e (.prove ..) id, e (.next ..) id]
theorem tabled (S : Scene L) : Opening.Tabled S.h S.D := fun y hy => by
  simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map] at hy
  obtain ⟨x, -, rfl⟩ := hy
  rfl
theorem field_eq {X : Type} {sid : X → Sd L} {f f' : X → V L} {x x' : X} (h1 : sid x = sid x') (h2 : f x = f' x') :
    inField sid f x = inField sid f' x' := by
  unfold inField
  rw [h1, h2]
theorem back_leaf (Z : Pairing I) (lf) : Digests.digest Z.S.p ((Digests.back Z.S.q Z.S.t.τ ∘ Z.sh.m.leaf) lf) = Digests.digest Z.S.p lf :=
  congrArg _ (congrFun (back_mv (p := Z.S.q) (t := Z.S.t)) lf)
theorem raw (S : Scene L) : ∃ f g, S.t.τ = inField sidOf f ∧ S.t.υ = inField (·.s) g ∧
    (∀ s i n H, f (.deal s i n H) = calls S.h S.τ (.deal s i n ((cls S.p S.D).hd H))) ∧
    (∀ d, f (.kings d) = calls S.h S.τ (.kings ((cls S.p S.D).dg d))) ∧
    (∀ s st j b z, f (.check s st j b z) = calls S.h S.τ (.check s st j b ((cls S.p S.D).pf s st 1 j z))) ∧
    ∀ s ds st j n hs ts v, g ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩ = muls S.h ⟨s, ds.map (cls S.p S.D).sts, st, j, n, ⟨none,
      hs.mapIdx fun k z => if S.p.pair s j (k + 1) then ([], S.e (s, st, j, k + 1)) else (cls S.p S.D).V s st j (k + 1) z, ts, v⟩⟩ :=
  ⟨_, _, rfl, rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
section
variable {S : Scene L} {g : In (V L) → Ans L} (e : ∀ x, ¬ Veiled S.p x → g x = S.h x) {τ : Place (V L) → V L}
  {bk : Leaf ℕ (V L) → Leaf ℕ (V L)}
include e
theorem lift_deal {s i n prev N v} {ro ro' : List (List (Leaf ℕ (V L)))} (k : (ro'.map (·.map bk)).map (cls S.p S.D).G = ro) :
    S.t.τ (onPlace bk (.deal s i n ⟨prev, N, ro', v, []⟩)) = inField sidOf (calls g τ) (.deal s i n ⟨prev, N, ro, v, []⟩) := by
  obtain ⟨f, -, e', -, h, -⟩ := raw S
  subst k
  exact (congrFun e' _).trans (field_eq rfl ((h ..).trans (calls_congr e _ _ (by trivial)).symm))
theorem lift_kings {d d' : Digest ℕ (V L)} (k' : d'.sid = d.sid) (k : (cls S.p S.D).dg (onDigest bk d') = d) :
    S.t.τ (onPlace bk (.kings d')) = inField sidOf (calls g τ) (.kings d) := by
  obtain ⟨f, -, e', -, -, h, -⟩ := raw S
  exact (congrFun e' _).trans (field_eq k' ((h ..).trans (k ▸ (calls_congr e _ _ (by trivial)).symm)))
theorem lift_check {s st j b ts v} {d d' : Option (Digest ℕ (V L))} (k : (d'.map (onDigest bk)).map (cls S.p S.D).dg = d) :
    S.t.τ (onPlace bk (.check s st j b ⟨d', [], ts, v⟩)) = inField sidOf (calls g τ) (.check s st j b ⟨d, [], ts, v⟩) := by
  obtain ⟨f, -, e', -, -, -, h, -⟩ := raw S
  subst k
  exact (congrFun e' _).trans (field_eq rfl ((h ..).trans (calls_congr e _ _ (by trivial)).symm))
theorem lift_mul {s st j n ts v} {ds ds' : List (Stmts ℕ (V L))} {hs hs' : List (List (V L) × ℕ)}
    (k : (ds'.map (onSts bk)).map (cls S.p S.D).sts = ds) (k' : (hs'.mapIdx fun k z => if S.p.pair s j (k + 1) then
      ([], S.e (s, st, j, k + 1)) else (cls S.p S.D).V s st j (k + 1) z) = hs) :
    S.t.υ (onMul bk ⟨s, ds', st, j, n, ⟨none, hs', ts, v⟩⟩) = inField (·.s) (muls g) ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩ := by
  obtain ⟨-, f, -, e', -, -, -, h⟩ := raw S
  subst k k'
  exact (congrFun e' _).trans (field_eq rfl ((h ..).trans (muls_congr e _).symm))
end
theorem tt_chain (Z : Pairing I) {x} (h : Luck.IsChain x) : Z.τt x = Z.S.t.τ (onPlace (Digests.back Z.S.q Z.S.t.τ) x) := by
  rw [Pairing.τt, if_pos h, Scene.τN]
  generalize Z.S.t.τ = τ
  cases x <;> first | rfl | exact h.elim
theorem uN_eq (S : Scene L) (y) : S.υN y = S.t.υ (onMul (Digests.back S.q S.t.τ) y) := rfl
theorem entry_off (μ : Both.Move₂ Fq (V L) ℕ) {s j k} (h : (μ.hon s j && μ.hon s k) = false) (st e) : μ.entry s st j k e = e := by
  simp only [Both.Move₂.entry, Both.Move₂.vec, h, Bool.false_and, Bool.false_eq_true, if_false]
theorem hon_off (Z : Pairing I) {s : Sd L} {j k} (h : ¬ Z.S.p.pair s j k) : (Z.sh.μ.hon s j && Z.sh.μ.hon s k) = false := by
  show (decide (Z.S.p.pair s j j) && decide (Z.S.p.pair s k k)) = false
  rw [← Bool.decide_and, decide_eq_false_iff_not]
  exact fun hn => h fun z hz => by rcases List.mem_pair.1 hz with rfl | rfl; exacts [hn.1 _ (by simp), hn.2 _ (by simp)]
def back (Z : Pairing I) : Opn ℕ (V L) := ⟨(cls Z.S.p Z.S.D).G, fun s st j k => Function.invFun (Z.O.V s st j k), id⟩
variable (B : Z.Base)
include B
theorem inj : Keep.Inj Z.S.O := Keep.inj_of B.lifted.rel
theorem back_G (r) : (back Z).G (Z.O.G r) = r :=
  Opening.cls_moved (tabled _) B.single (g := (mv Z.S.q Z.S.t).leaf) (digest_leaf (p := Z.S.q)) r
theorem back_V (s st j k e) : (back Z).V s st j k (Z.O.V s st j k e) = e :=
  have := inj B; Function.leftInverse_invFun ((inferInstance : Keep.Inj Z.O).2 s st j k) e
theorem back_roots (ro : List (List (Leaf ℕ (V L)))) : (ro.map Z.O.G).map (back Z).G = ro := by
  simp [Function.comp_def, back_G B]
theorem back_sts (D : Stmts ℕ (V L)) : (back Z).sts (Z.O.sts D) = D := by
  have h (H : Header ℕ (V L)) : (back Z).hd (Z.O.hd H) = H := by simp only [Opn.hd, back_roots B]
  have e (y : Stmt ℕ (V L)) : (back Z).stmt (Z.O.stmt y) = y := by
    simp only [Opn.stmt, List.map_map]
    rw [List.map_congr_left (g := id) fun o _ => by cases o <;> simp [h], List.map_id]
  simp [Opn.sts, Function.comp_def, e]
theorem back_deals (ds : List (Stmts ℕ (V L))) : (ds.map Z.O.sts).map (back Z).sts = ds := by
  simp [Function.comp_def, back_sts B]
theorem back_hashes (s st j hs) : (back Z).hashes s st j (Z.O.hashes s st j hs) = hs := by
  simp only [Opn.hashes, List.mapIdx_mapIdx, Function.comp_def, back_V B]
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
theorem back_pub (y : Pub ℕ (V L)) : (back Z).pub (Z.O.pub y) = y := by simp only [Opn.pub, back_deals B]
theorem back_pf (s st j) (y : Proof ℕ (V L)) : (back Z).pf s st 2 j (Z.O.pf s st 2 j y) = y := by
  obtain ⟨_ | dg, hs, ts, v⟩ := y <;> simp [Opn.pf, Opn.dg, back_hashes B, back_sts B]
theorem cls_sts (D : Stmts ℕ (V L)) : (cls Z.S.p Z.S.D).sts (onSts (Digests.back Z.S.q Z.S.t.τ) (Z.O.sts D)) = D := by
  have e : (cls Z.S.p Z.S.D).sts (onSts (Digests.back Z.S.q Z.S.t.τ) (Z.O.sts D)) = (back Z).sts (Z.O.sts D) := by
    have g (r) : (cls Z.S.p Z.S.D).G (List.map (Digests.back Z.S.q Z.S.t.τ) (Z.O.G r)) = (back Z).G (Z.O.G r) := by
      rw [back_G B]
      exact (congrArg _ (List.map_map ..)).trans (Opening.cls_moved (tabled _) B.single (back_leaf Z) r)
    simp only [Opn.sts, onSts, Opn.stmt, onStmt, List.map_map, Function.comp_def, Option.map_map, onSay, Opn.hd, onHd, g]
  rw [e, back_sts B]
theorem cls_roots (ro : List (List (Leaf ℕ (V L)))) :
    ((ro.map Z.O.G).map (·.map (Digests.back Z.S.q Z.S.t.τ))).map (cls Z.S.p Z.S.D).G = ro := by
  simp only [List.map_map, Function.comp_def]
  refine (List.map_congr_left fun r _ => ?_).trans (List.map_id _)
  exact (congrArg _ (List.map_map ..)).trans (Opening.cls_moved (tabled _) B.single (back_leaf Z) r)
theorem tt_deal (s i n prev N ro v) : Z.τt (.deal s i n ⟨prev, N, ro.map Z.O.G, v, []⟩) =
    inField sidOf (calls Z.g Z.τ) (.deal s i n ⟨prev, N, ro, v, []⟩) :=
  (tt_chain Z (x := .deal ..) trivial).trans (lift_deal B.ok.open' (cls_roots B ro))
theorem cls_dg (d : Digest ℕ (V L)) : (cls Z.S.p Z.S.D).dg (onDigest (Digests.back Z.S.q Z.S.t.τ) (Z.O.dg d)) = d := by
  simp only [Opn.dg, onDigest, cls_sts B]
theorem tt_kings (d) : Z.τt (.kings (Z.O.dg d)) = inField sidOf (calls Z.g Z.τ) (.kings d) :=
  (tt_chain Z (x := .kings _) trivial).trans (lift_kings B.ok.open' rfl (cls_dg B d))
theorem tt_check (s st j b) (d : Option (Digest ℕ (V L))) (ts v) : Z.τt (.check s st j b ⟨d.map Z.O.dg, [], ts, v⟩) =
    inField sidOf (calls Z.g Z.τ) (.check s st j b ⟨d, [], ts, v⟩) :=
  (tt_chain Z (x := .check ..) trivial).trans (lift_check B.ok.open' (by cases d; exacts [rfl, congrArg some (cls_dg B _)]))
omit B in
theorem open_V {s : Sd L} {j k} (h : ¬ Z.S.p.pair s j k) (st e) : Z.O.V s st j k e = Z.S.O.V s st j k e :=
  entry_off _ (hon_off Z h) ..
theorem un_prove {s st j hs} (h : fill Z.S.p Z.S.e s st j hs = hs) (ds n ts v) :
    Z.S.υN ⟨s, ds.map Z.O.sts, st, j, n, ⟨none, Z.S.q.veiled s j (Z.O.hashes s st j hs), ts, v⟩⟩ =
      inField (·.s) (muls Z.g) ⟨s, ds, st, j, n, ⟨none, hs, ts, v⟩⟩ := by
  have e : ((Z.S.q.veiled s j (Z.O.hashes s st j hs)).mapIdx fun k z => if Z.S.p.pair s j (k + 1) then
      ([], Z.S.e (s, st, j, k + 1)) else (cls Z.S.p Z.S.D).V s st j (k + 1) z) = hs := by
    refine .trans ?_ h
    simp only [Setup.veiled, Opn.hashes, fill, List.mapIdx_mapIdx, Function.comp_def]
    congr 1
    funext k z
    by_cases hp : Z.S.p.pair s j (k + 1)
    · simp only [if_pos hp]
    · rw [if_neg hp, if_neg hp, if_neg (show ¬ Z.S.q.pair s j (k + 1) from hp), open_V hp]
      exact Opening.cls_vec (tabled _) ..
  have e2 : ((ds.map Z.O.sts).map (onSts (Digests.back Z.S.q Z.S.t.τ))).map (cls Z.S.p Z.S.D).sts = ds := by
    simp [Function.comp_def, cls_sts B]
  exact (uN_eq ..).trans (lift_mul B.ok.open' e2 e)
end Gyre.Async.Hashed.Follow
