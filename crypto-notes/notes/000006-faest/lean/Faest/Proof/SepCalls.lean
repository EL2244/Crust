import Faest.Proof.SepDefs
/-! The attack as a program with cipher calls. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal Ideal.Calls Ideal.Forge Ideal.Sane

namespace Calls
variable (C : Ctx) (a : Nat)

abbrev WB := C.WSig.plus (C.BrkSig a)
abbrev Found := Signature C.P × Block × BitVec (3 * C.P.lam) × Nat × C.Key

def ro {α : Type} (p : Prog C.O α) : Prog (WB C a) α := p.lift fun q => ask (S := WB C a) (.inl (.ro q))

def probe (pk : PK C.P) (s : BitVec (C.P.lam - a)) (bj : Option Bits × Nat) : Prog (WB C a) (List (Found C)) :=
  let σ := Signature.read C.P (bj.1.getD [])
  (ro C a (C.hash .H20 (C.z0 pk (message bj.2)) _)).bind fun mu =>
  (ro C a (C.hash .H4 (C.zH4 σ.ivpre mu) 128)).bind fun iv => (ro C a (C.uhash iv)).bind fun uh =>
  (mapList (fun i => C.askBrk a ⟨s, uh, iv, i, σ.coms.getD i 0⟩) (List.range C.P.tau)).bind fun rs =>
  .pure (rs.zipIdx.filterMap fun (r, i) => r.join.map fun r => (σ, iv, uh, i, r))

def front (qs : Nat) (pk : PK C.P) : Prog (WB C a) (List (List (Found C))) :=
  (C.trapdoor a).bind fun s =>
  (mapList (fun j => ask (S := WB C a) (.inl (.sign (message j)))) (List.range qs)).bind fun σs =>
  mapList (probe C a pk s) σs.zipIdx

def keyB (σ : Signature C.P) (uh : BitVec (3 * C.P.lam)) (i : Nat) (r : C.Key) : Prog (Blk C.P.lam) C.Key :=
  (openedB C (σ.ch3.setWidth _) σ.nodes.toList).bind fun k =>
  (leavesB C uh (k.setIfInBounds (C.P.pos i (C.idx (σ.ch3.setWidth _) i)) r)).bind fun lv => (streamsB C lv).bind fun R =>
  .pure ((σ.d ^^^ (if i = 0 then 0 else σ.c.getD (i - 1) 0) ^^^ (convert (C.P.d i) (R.getD i [])).1.setWidth _).setWidth _)

def keyO : Option (Found C) → C.Adv (WB C a) C.Key
  | none => .pure 0
  | some (σ, iv, uh, i, r) => enc iv (keyB C σ uh i r)

def toWB : (q : (C.O.cipher C.P.lam 128).Q) → C.Adv (WB C a) ((C.O.cipher C.P.lam 128).R q) :=
  both (fun q => ask (S := (WB C a).cipher C.P.lam 128) (.inl (.inl (.ro q)))) cipAsk

def attackO (qs : Nat) : C.RForger (C.BrkSig a) := fun pk =>
  (up (front C a qs pk)).bind fun hits => (keyO C a hits.flatten.head?).bind fun k =>
  ((signO C k pk (message qs) 0).lift (toWB C a)).bind fun σ => .pure (message qs, (σ.map Signature.toBits).getD [])

variable {C a}

theorem given_keyO (E : C.Ciph) (o) : (keyO C a o).given E =
    .pure ((o.map fun (σ, iv, uh, i, r) => (C.withE E).keyOfLeaf σ iv uh i r).getD 0) := by
  match o with
  | none => rfl
  | some (σ, iv, uh, i, r) =>
    rw [keyO, given_enc, keyB, ev_bind, ev_openedB, pure_bind', ev_bind, ev_leavesB, pure_bind', ev_bind, ev_streamsB]
    rfl

theorem given_sign (E : C.Ciph) (k pk msg rho) : ((signO C k pk msg rho).lift (toWB C a)).given E =
    ro (C.withE E) a ((C.withE E).sign k pk msg rho) := by
  rw [← given_signO E, ro, given_lift]
  unfold given; rw [lift_lift]; congr 1; funext q; cases q
  · exact lift_ask (S := (WB C a).cipher C.P.lam 128) _ _
  · exact lift_ask (S := (WB C a).cipher C.P.lam 128) _ _

theorem isAttack (qs) : C.IsAttack a qs (attackO C a qs) := fun E pk => by
  simp only [attackO, given_bind, given_up, given_keyO, given_sign, pure_bind', front, bind_assoc', attack, recover, bind_eq, pure_eq]
  rfl

theorem keyB_count (hP : ParamsOK C.P) (σ uh i r) : (keyB C σ uh i r).AtMost (fun _ => true) C.W := by
  refine Tr.atMost ((tr_expandB ..).bind fun k u0 h0 => (tr_leavesB C uh _).bind fun lv u1 ⟨h1, h2, h3⟩ =>
    (tr_streamsB C lv).bind fun R u2 h4 => ?_)
  generalize k.setIfInBounds _ r = k at h2 h3
  have a0 : u0.length ≤ (C.P.L - 1) * nblk (2 * C.P.lam) := by
    rw [← List.length_map (·.2), h0, length_flatMap_const fun _ => prgSet_length ..]
    exact Nat.mul_le_mul_right _ (by simpa using List.length_filter_le _ (List.range (C.P.L - 1)))
  have a1 : u1.length = C.P.L * nblk (leafBits C) := by
    rw [← rowOffs_length hP (· + C.P.L - 1), ← rows_snd C (ks := rowKeys C k) fun i _ => by simp [rowKeys],
      List.length_map, h3]; rfl
  have a2 : u2.length = C.P.L * nblk C.P.lhat := by
    rw [← rowOffs_length hP (· + 2 ^ 31), ← rows_snd C (ks := fun i => (lv.getD i []).map (·.1)) fun i hi => ?_,
      List.length_map, h4]
    · refine congrArg (fun l => (List.flatten l).length) (List.ext_getElem (by simp [h1]) fun i hi _ => ?_)
      have hi : i < lv.length := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · have := h2 (lv[i], i) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h1 ▸ hi)] using this.1
  show (u0 ++ (u1 ++ (u2 ++ []))).length ≤ _
  simp only [List.length_append, List.length_nil, a1, a2, W, leafBits, Nat.mul_add]; omega

theorem keyO_calls (hP : ParamsOK C.P) (o) : (keyO C a o).Calls C.W := by
  match o with
  | none => trivial
  | some (σ, iv, uh, i, r) => exact calls_enc (keyB_count hP ..)

theorem keyO_asks (o P) : (keyO C a o).Asks P 0 := by
  match o with
  | none => trivial
  | some (σ, iv, uh, i, r) => exact asks_enc ..

/-- Queries of the part without cipher calls: `x` for each call to `Brk`, `y` for each signature, `z` for the hashes of one. -/
theorem front_count {P : (WB C a).Q → Bool} {P' : Query → Bool} {x y z : Nat} (hx : ∀ q, (if P (.inr q) then 1 else 0) ≤ x)
    (hy : ∀ m, (if P (.inl (.sign m)) then 1 else 0) ≤ y) (hz : ∀ q, P (.inl (.ro q)) = P' q) {z1 z2 z3 : Nat}
    (h1 : ∀ i n, (C.hash .H20 i n).AtMost (S := C.O) P' z1) (h2 : ∀ i n, (C.hash .H4 i n).AtMost (S := C.O) P' z2)
    (h3 : ∀ iv, (C.uhash iv).AtMost (S := C.O) P' z3) (h : z1 + z2 + z3 ≤ z) (qs pk) :
    (front C a qs pk).AtMost P (2 ^ (C.P.lam - a) * x + (qs * y + qs * (z + C.P.tau * x))) := by
  have r {α : Type} {p : Prog C.O α} {n} (h : p.AtMost (S := C.O) P' n) : (ro C a p).AtMost P n :=
    AtMost.lift (S := C.O) (fun q => hz q ▸ atMost_ask (S := WB C a) (p := P) (.inl (.ro q))) h
  have b (q) : (C.askBrk a (S := C.WSig) q).AtMost P x := (atMost_ask (S := WB C a) (p := P) (.inr q)).mono (hx q)
  refine AtMost.bind ?_ fun s => AtMost.bind_on ?_ (all_mapList_length _ _) fun σs hσ => ?_
  · exact ((atMost_mapList fun _ _ => b _).map _).mono (by simp [allBits])
  · exact (atMost_mapList (n := y) (l := List.range qs) fun j _ =>
      (atMost_ask (S := WB C a) (p := P) (.inl (.sign (message j)))).mono (hy _)).mono
      (by rw [List.length_range]; exact Nat.le_refl _)
  · refine (atMost_mapList (n := z + C.P.tau * x) fun bj _ => ?_).mono (by rw [List.length_zipIdx, show σs.length = _ from hσ, List.length_range]; exact Nat.le_refl _)
    refine AtMost.mono ((r (h1 ..)).bind fun _ => (r (h2 ..)).bind fun _ => (r (h3 _)).bind fun _ =>
      (atMost_mapList fun _ _ => b _).map _) ?_
    rw [List.length_range]; omega

theorem asks {P : (WB C a).Q → Bool} {P' : Query → Bool} (hz : ∀ q, P (.inl (.ro q)) = P' q) {qs pk n m}
    (h : (front C a qs pk).AtMost P n) (hs : ∀ k, (signO C k pk (message qs) 0).Asks P' m) :
    (attackO C a qs pk).Asks P (n + m) := by
  refine (asks_up h).bind fun _ => AtMost.bind0 (keyO_asks _ _) fun k => AtMost.map (AtMost.lift (fun q => ?_) (hs k)) _
  cases q with
  | inl q =>
    show AtMost _ _ (if P' q then 1 else 0)
    rw [← hz]
    exact atMost_ask (S := (WB C a).cipher C.P.lam 128) (p := Sum.elim P fun _ => false) (.inl (.inl (.ro q)))
  | inr c => exact atMost_ask (S := (WB C a).cipher C.P.lam 128) _

theorem calls (hP : ParamsOK C.P) (qs pk) : (attackO C a qs pk).Calls (2 * C.W) := by
  rw [Nat.two_mul]
  refine AtMost.bind0 (calls_up _) fun _ => (keyO_calls hP _).bind fun k =>
    AtMost.map (AtMost.lift (fun q => ?_) (calls_signO hP _ _ _ _)) _
  cases q <;> exact atMost_ask (S := (WB C a).cipher C.P.lam 128) _

end Calls

theorem uses_of {S X : Sig} {κ n : Nat} {α : Type} {B : Prog ((S.plus X).cipher κ n) α} {t u : Nat}
    (h1 : B.Asks Sum.isRight t) (h2 : B.Calls u) : B.Uses (t + u) := by
  unfold Asks at h1; unfold Prog.Calls at h2; unfold Uses
  induction B generalizing t u with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i (h1 i) (h2 i)
  | query q k ih =>
    rw [atMost_query] at h1 h2 ⊢
    rcases q with (q | q) | q
    · exact ⟨fun h => (nomatch h), fun r => ih r (h1.2 r) (h2.2 r)⟩
    · have := h1.1 rfl
      exact ⟨fun _ => by omega, fun r => (ih r (h1.2 r) (h2.2 r)).mono (by simp; omega)⟩
    · have := h2.1 rfl
      exact ⟨fun _ => by omega, fun r => (ih r (h1.2 r) (h2.2 r)).mono (by simp; omega)⟩

open Calls in
theorem attackCalls {C : Ctx} (h : Good C) (a) : AttackCalls C a := fun qs => by
  have z {α : Type} (p : Prog C.O α) := atMost_false p 0
  have brk (pk) : (attackO C a qs pk).Asks Sum.isRight (2 ^ (C.P.lam - a) + C.P.tau * qs) :=
    (asks (P' := fun _ => false) (fun _ => rfl) (front_count (x := 1) (y := 0) (z := 0) (fun _ => Nat.le_refl _)
      (fun _ => Nat.le_refl _) (fun _ => rfl) (fun _ _ => z _) (fun _ _ => z _) (fun _ => z _) (Nat.le_refl _) qs pk)
      fun _ => asks_false _).mono (by simp [Nat.mul_comm])
  refine ⟨attackO C a qs, isAttack qs, fun pk => ⟨fun g => ?_, ?_, uses_of (brk pk) (calls h.params ..)⟩,
    fun pk => ⟨calls h.params .., brk pk⟩⟩
  · refine (asks (P' := hasTag g) (fun _ => rfl) (front_count (x := 0) (y := 0) (z := 1) (fun _ => Nat.le_refl _)
      (fun _ => Nat.le_refl _) (fun _ => rfl) (fun _ _ => atMost_hash ..) (fun _ _ => atMost_hash ..)
      (fun _ => atMost_uhash _) (by cases g <;> decide) qs pk) fun _ => asks_signO h.params g ..).mono ?_
    have := h.sizes
    cases g <;> simp [signCost] <;> omega
  · exact (asks (P' := fun _ => false) (fun _ => rfl) (front_count (x := 0) (y := 1) (z := 0) (fun _ => Nat.le_refl _)
      (fun _ => Nat.le_refl _) (fun _ => rfl) (fun _ _ => z _) (fun _ _ => z _) (fun _ => z _) (Nat.le_refl _) qs pk)
      fun _ => asks_false _).mono (by simp)

end Faest.Sep
