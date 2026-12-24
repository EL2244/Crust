import Aggregate.Circuit.Proof.Fidelity.ModJoint
import Aggregate.Circuit.Proof.Fidelity.VerifierCount
import Aggregate.Circuit.Proof.Fidelity.VerifierForces
import Aggregate.Circuit.Proof.Fidelity.VerifierFront
import Aggregate.Circuit.Proof.Fidelity.VerifierJoin
import Aggregate.Circuit.Proof.Fidelity.VerifierQuery
import Aggregate.Circuit.Proof.Fidelity.VerifierStack
import Aggregate.Circuit.Proof.Fidelity.WalkPlays
import Aggregate.Inner.Proof.Tables.Pinned
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Mod Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Fidelity.Joint Aggregate.Iop.Mod.InnerGame

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top.Mod

section Aux
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (σ : ℕ → K)

variable (p : Top.Pins) (c : Ran.Class) (Z : Mod.Statement)

def ItemsAre (p : Top.Pins) (b : Both R) (lo : ℕ) (t : Items K) : Prop :=
  ∀ i < b.length, Words σ (b.getD i ([], [])).1 (Mod.itemLen Mod.pinned p.n p.queries (lo + i)) (t 0 (lo + i)) ∧
    Words σ (b.getD i ([], [])).2 (Mod.itemLen Mod.pinned p.n p.queries (lo + i)) (t 1 (lo + i))

def FrontAOk : Prop :=
  SpecT X σ (Top.frontA X.O p) fun m r m' => ∃ t₀, Runs X Z.parts.frontA (stepsA X p) m t₀ m' ∧
    r.length = itemsA p.n ∧ ItemsAre σ p r 0 t₀

def RegistryOk : Prop :=
  SpecT X σ (registry X.O p) fun m r m' => ∃ (s : Inner.Rounds K) (fu : Read K 2 2),
    (∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
      fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) m (F s fu) m') ∧
    r.length = 3 * p.n + 20 ∧ ∀ l t₀ mu qs, ItemsAre σ p r (5 * p.n + 278 + p.queries)
      (Mod.packB Mod.pinned β l p.n p.queries t₀ mu qs s fu)

def OpeningsOk : Prop :=
  ∀ salt (com : List (Lc R)) ws, Spec X σ
    (openings X.O salt p (digestsOf (2 ^ p.capLog) (com.drop 1)) ws) fun r =>
    com.length = 1 + 7 * 2 ^ p.capLog →
    (∀ o ∈ r, o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ (∀ a ∈ o.row, IsWord σ a)) ∧
    ∀ wd, Drawn X σ p ws wd → r.length = p.queries ∧
      (∀ o ∈ r, ∃ tr ∈ (sizes Z)[0]?, Ran.Opens X c (fun l => vk σ (salt l)) tr
        ((com.map (vk σ)).drop 1) (opened σ o)) ∧
      ∀ q < p.queries, ∀ o ∈ r[q]?,
        (opened σ o).x = index p.capLog ((queryList p.queries p.capLog wd).getD q 0)

def RegionOk : Prop :=
  ∀ (sBits : List (Lc R)) (b : Both R) (t : Items K), σ (stmt 0) = 1 →
    Spells σ sBits (p.n + 1) Z.M.s → b.length = nItems p.n p.queries → ItemsAre σ p b 0 t →
    regionFits p ((sItems sBits ++ b).map (·.1)) = true →
    regionFits p ((sItems sBits ++ b).map (·.2)) = true →
    IsRegion σ Z.old t 0 (region p ((sItems sBits ++ b).map (·.1))) ∧
      IsRegion σ Z.old t 1 (region p ((sItems sBits ++ b).map (·.2)))

end Aux

section Sizes
open Aggregate.Iop.Fields (K E4)

theorem sizes_succ (Z : Mod.Statement) {i : ℕ} (h : 1 ≤ i) :
    (sizes Z)[i]? = (Ran.sizes Z.old)[i]? := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp only [sizes, Ran.sizes, trees, List.getElem?_map]
  rcases InnerGame.trees _ Z.old with _ | ⟨a, l⟩ <;> simp

end Sizes

section Spec
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K)

def Forced {G : Type} (p : Top.Pins) (c : Ran.Class) (Z : Mod.Statement) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (each : Bool) (ss : List (Step K)) (Cz : ℕ)
    (key : List (Entry E4)) (lanes digest com bitmap : List (Lc R))
    (r : Left R (Leaves R G × Lc R × List (Lc R) × Tr R)) : Prop :=
  let v := List.map (vk σ)
  let sg := fun l => vk σ (salt l)
  let t := runOf X φ σ p rd r.rest
  let claim := MessageClaim.claim p.stack.mu p.stack.m Cz p.n 0 t.left
  let m₀ := ((Mach.init X sg (Fields.word p.tag)).absorbAll X (opening0 p (v lanes) (v com)
    (v bitmap) (Fields.word t.s) (v digest) t.clear t.spare)).digests X p.cap1 (t.cap 1)
  (∀ a ∈ lanes ++ com ++ bitmap ++ digest ++ r.rest.1.clear, IsWord σ a) ∧
  (lanes.length = 27 ∧ digest = [] ∨ lanes = [] ∧ digest.length = 7) ∧
  t.cap 0 = (v com).drop 1 ∧
  com.length = 1 + 7 * 2 ^ p.capLog ∧ bitmap.length = 2 ^ p.n / 64 ∧ t.clear.length = 10272 ∧
  t.spare.length = p.saltWords ∧ (t.cap 1).length = 7 * p.cap1 ∧ t.s < 2 ^ (p.n + 1) ∧
  (∀ o ∈ t.opened, ∃ tr ∈ (sizes Z)[o.tree]?, Ran.Opens X c sg tr (t.cap o.tree) o) ∧
  (r.claims.map fun a => (a.1.map (val φ σ), val φ σ a.2)) =
    (List.range 5).map (fun i => (List.ofFn (claim i).1, (claim i).2)) ∧
  (each = true → r.rest.1.message = some ⟨r.slot, r.row, r.value⟩ ∧ r.slot.length = p.n ∧
    r.row.length = 20 ∧ r.row = r.rest.1.table.row) ∧ (each = false → r.rest.1.message = none) ∧
  (IsBitmap σ Z.old bitmap → Z.M.s = t.s → Joint.IsDigest σ Z r.rest.1.clear →
    IsMessages φ σ Z.old lanes r.rest.1.message →
    ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row), e.cap = t.cap →
      Holding wd e t.opened → ∃ out, RunsQ X e (Mod.InnerGame.innerQ wd Ran.e4 Z) ss m₀ out t.last ∧
        ((∀ i < 5, ClaimFold.Holds (entrySum p.stack.mu p.stack.m key) (claim i)) →
          ∀ x ∈ out, x.Holds Z.old.data))

def InnerStmt : Prop :=
  ∀ (R : Type) [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4) (lb : R → ℕ → R) (σ : ℕ → K)
    (P G : Type) (p : Top.Pins) (Y : Parts R P G) (c : Ran.Class) (Z : Mod.Statement) (salt : ℕ → Lc R)
    (rd : G → List (Opening K) × (ℕ → List K)) (each : Bool) (sm sl sb so : List (Step K))
    (Cz : ℕ) (key : List (Entry E4)) (lanes digest com bitmap : List (Lc R)),
    Tied X φ lb → each = true → Z.Fits → Joint.Agree p c Z → Stacked Z.old p.stack.mu p.stack.m Cz key →
    Joint.PartsOk X φ σ p Y Z c (fun l => vk σ (salt l)) rd sm sl sb so →
    Spec X σ (verify X.O salt p Y lanes digest com bitmap)
      (Forced X φ σ p c Z salt rd each (innerSteps X φ p sm sl sb so) Cz key lanes digest com bitmap)

end Spec

section Top
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {σ : ℕ → K}
  {p : Top.Pins}

theorem ItemsAre.join {a b : Both R} {lo t} (h : ItemsAre σ p a lo t)
    (h' : ItemsAre σ p b (lo + a.length) t) : ItemsAre σ p (a ++ b) lo t := by
  intro i hi
  by_cases hl : i < a.length
  · rw [List.getD_append _ _ _ _ hl]; exact h i hl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hl)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc]
    exact h' j (by simpa using hi)

theorem ItemsAre.congr {a : Both R} {lo t t'} (h : ItemsAre σ p a lo t)
    (e : ∀ i < a.length, ∀ π, t' π (lo + i) = t π (lo + i)) : ItemsAre σ p a lo t' := fun i hi => by
  rw [e i hi, e i hi]; exact h i hi

theorem words_half {Row : Type} {wd : Row → ℕ → K} {r : Row} {w : List (Lc R)}
    (h0 : p.lw0 = (292 + np p.n) / 2) (h1 : p.lw1 = (144 + np p.n) / 2)
    (hl : w.length = p.lw0 + p.lw1) (hw : ∀ a ∈ w, IsWord σ a)
    (hr : ∀ i, wd r i = (w.map (vk σ)).getD i 0) :
    Words σ (halvesOf p w).1 ((292 + np p.n) / 2) (Mod.InnerGame.half wd p.n 0 r) ∧
      Words σ (halvesOf p w).2 ((292 + np p.n) / 2) (Mod.InnerGame.half wd p.n 1 r) := by
  have ev_at : ∀ i < w.length, ev σ (w.getD i []) = algebraMap K R (wd r i) := fun i hi => by
    rw [hr, getD_vk, List.getD_eq_getElem _ _ hi]; exact hw _ (List.getElem_mem hi)
  have he : np p.n % 2 = 0 := by unfold np; omega
  refine ⟨⟨by simp [halvesOf]; omega, fun i hi => ?_⟩, by simp [halvesOf, resize]; omega, fun i hi => ?_⟩
  · rw [Mod.InnerGame.half, if_pos (by simp; omega)]
    simp only [halvesOf, if_true, Nat.zero_add]
    rw [← ev_at i (by omega)]
    simp [List.getD_eq_getElem?_getD, show i < p.lw0 by omega]
  · by_cases hi' : i < p.lw1
    · rw [Mod.InnerGame.half, if_pos (by simp; omega)]
      simp only [halvesOf, one_ne_zero, if_false]
      rw [← h0, ← ev_at (p.lw0 + i) (by omega)]
      simp [resize, List.getD_eq_getElem?_getD, show i < p.lw0 by omega,
        List.getElem?_append_left (show i < (w.drop p.lw0).length by simp; omega)]
    · rw [Mod.InnerGame.half, if_neg (by simp; omega), map_zero]
      simp only [halvesOf, resize, List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_pos (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split_ifs <;> simp

theorem cap_sizes {c : Ran.Class} {Z : Mod.Statement} (A : Joint.Agree p c Z) :
    (∃ tr ∈ (sizes Z)[1]?, p.cap1 = 2 ^ tr.1) ∧ (∃ tr ∈ (sizes Z)[2]?, p.cap2 = 2 ^ tr.1) ∧
      ∃ tr ∈ (sizes Z)[3]?, p.cap3 = 2 ^ tr.1 := by
  have tr := A.trees.2.2.2.2
  obtain ⟨a0, a1, a2, a3, rest, e⟩ : ∃ a0 a1 a2 a3 rest, sizes Z = a0 :: a1 :: a2 :: a3 :: rest :=
    ⟨_, _, _, _, _, rfl⟩
  rw [e] at tr ⊢
  simp only [List.take, List.map, List.cons.injEq] at tr
  exact ⟨⟨a1, rfl, tr.2.1.symm⟩, ⟨a2, rfl, tr.2.2.1.symm⟩, a3, rfl, tr.2.2.2.1.symm⟩

end Top

section Items
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {σ : ℕ → K}

theorem ItemsAre.append {p : Top.Pins} {a b : Both R} {lo n t} (ha : ItemsAre σ p a lo t)
    (hn : a.length = n) (hb : ItemsAre σ p b (lo + n) t) : ItemsAre σ p (a ++ b) lo t := by
  subst hn
  intro i hi
  by_cases h : i < a.length
  · rw [List.getD_append _ _ _ _ h]; exact ha i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← add_assoc]
    exact hb j (by simpa using hi)

end Items

section Front
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement}

theorem _root_.Aggregate.Iop.Mod.Fidelity.Joint.Agree.front_eq (A : Joint.Agree p c Z) : Mod.pinsOf Z.pins 18 =
    ⟨p.n, p.queries, p.capLog, p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound⟩ := by
  obtain ⟨a, b, c, -⟩ := A.front
  obtain ⟨d, e, f, g, h, i⟩ := A.nonces
  rw [Mod.pinsOf, a, b, c, d, e, f, g, h, i]

theorem frontAOk (T : Tied X φ lb) (A : Joint.Agree p c Z) : FrontAOk X σ p Z := by
  have N := T.named
  refine SpecT.mono (SpecT.bind (spec_grind p.gW) fun _ => SpecT.bind t_drawn fun _ =>
    SpecT.bind (spec_eachT _ _ _ fun _ _ => t_drawn) fun _ =>
    SpecT.bind (t_readDraw N p.gR le_rfl) fun _ =>
    SpecT.bind (spec_eachT _ _ _ fun _ _ => t_readDraw N p.gSlot (by norm_num)) fun _ =>
    SpecT.bind (t_readDraw N p.gPhi (by norm_num)) fun _ => SpecT.pure _) ?_
  rintro m _ _ - ⟨_, m₁, hg, _, m₂, ⟨x, w, rfl, w1, w2, w3⟩, tf, m₃, htf, mq, m₄, ⟨v₁, x₁, a1, a2, a3⟩,
    rs, m₅, hrs, vv, m₆, ⟨v₂, x₂, b1, b2, b3⟩, rfl, rfl⟩
  obtain ⟨ws, t1, t2, t3, t4⟩ := drawn_thread htf
  obtain ⟨s, s1, -, s3, s4⟩ := rounds_thread hrs 0
  rw [List.length_range] at t1 t2 t3 t4 s1 s3 s4
  refine ⟨packA p.n (nine (w ++ ws) 0) (fun i : Fin p.n => nine (w ++ ws) (i + 1)) v₁ x₁ s v₂ x₂, ?_,
    by simp [t3, a2, s3, b2, itemsA, -List.length_flatten]; omega, ?_⟩
  · show Runs X (Inner.frontA (Mod.pinsOf Z.pins 18)) _ _ _ _
    rw [A.front_eq, stepsA, List.append_assoc, List.append_assoc]
    refine Runs.ground N hg (ws := w ++ ws) (squeezes_append w2 t2) ?_ (a1 _ _ _ _ _ (s1.bind ?_))
    · simp [w1, t1, List.sum_flatten]; omega
    · simpa using b1 _ (fun v phi => ret (packA p.n (nine (w ++ ws) 0)
        (fun i : Fin p.n => nine (w ++ ws) (i + 1)) v₁ x₁ s v phi)) [] _ _ (.ret _ _)
  · refine ((((ItemsAre.append (n := 1) ?_ rfl ?_).append (n := 1 + p.n) (by simp [t3, -List.length_flatten]; omega) ?_).append
      (n := 1 + p.n + 257) (by simp [t3, a2, -List.length_flatten]; omega) ?_).append (n := 1 + p.n + 257 + 4 * p.n)
      (by simp [t3, a2, s3, -List.length_flatten]; omega) ?_)
    · intro i hi
      obtain rfl : i = 0 := by simpa using hi
      refine Item.fits (y := (x, x)) (f := fun _ i => w.getD i 0) ⟨w3, w3⟩ (by simp [Mod.itemLen, Inner.itemLen]) fun π i hi => ?_
      show point (nine (w ++ ws) 0) i = _
      rw [point_nine _ _ hi, mul_zero, zero_add, List.getD_append _ _ _ _ (by omega)]
    · intro i hi
      rw [t3] at hi
      refine (t4 i hi).fits (by rw [Mod.itemLen, if_neg (by omega), Inner.itemLen, if_pos (by omega)]) fun π j hj => ?_
      rw [packA, if_neg (by omega), if_pos (by omega), show 0 + 1 + i - 1 = i by omega]
      rw [show point (fun i : Fin p.n => nine (w ++ ws) (i + 1)) i = nine (w ++ ws) (i + 1) from dif_pos hi,
        point_nine _ _ hj, show 9 * (i + 1) + j = 9 + (9 * i + j) by ring, getD_shift w1]
    · intro i hi
      rw [a2] at hi
      refine (a3 i hi).fits ?_ fun π j _ => ?_
      · unfold Mod.itemLen Inner.itemLen; split_ifs <;> omega
      · rw [packA, if_neg (by omega), if_neg (by omega)]
        by_cases h : i = 256
        · rw [if_neg (by omega), if_pos (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg h, show 0 + (1 + p.n) + i - (p.n + 1) = i by omega]
    · intro i hi
      rw [s3] at hi
      have e : 0 + (1 + p.n + 257) + i - (p.n + 258) = i := by omega
      refine (s4 i hi).fits ?_ fun π j _ => ?_
      · rw [Mod.itemLen, if_neg (by omega), Inner.itemLen, if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
      · rw [packA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), e]
    · intro i hi
      rw [b2] at hi
      refine (b3 i hi).fits ?_ fun π j _ => ?_
      · unfold Mod.itemLen Inner.itemLen; split_ifs <;> omega
      · rw [packA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        by_cases h : i = 18
        · rw [if_neg (by omega), if_pos (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg h,
            show 0 + (1 + p.n + 257 + 4 * p.n) + i - (5 * p.n + 258) = i by omega]

theorem registryOk (T : Tied X φ lb) : RegistryOk X σ p := by
  refine SpecT.mono (SpecT.bind (spec_eachT _ _ _ fun _ _ => t_readDraw T.named p.gRound le_rfl)
    fun _ => SpecT.bind (t_readAB le_rfl) fun _ => SpecT.pure _) ?_
  rintro m _ _ - ⟨rs, m₁, hrs, y, m₂, ⟨fu, f1, f2, f3⟩, rfl, rfl⟩
  obtain ⟨s, s1, -, s3, s4⟩ := rounds_thread hrs 0
  rw [add_comm 6] at s1
  rw [List.length_range] at s1 s3 s4
  refine ⟨s, fu, fun F => s1.bind (f1 _ _ _ _ _ (.ret _ _)),
    by simp [s3, f2, -List.length_flatten]; omega, fun l t₀ mu qs => ItemsAre.append ?_ s3 ?_⟩
  · intro i hi
    rw [s3] at hi
    have e : 5 * p.n + 278 + p.queries + i - (5 * p.n + 278 + p.queries) = i := by omega
    refine (s4 i hi).fits ?_ fun π j _ => ?_
    · unfold Mod.itemLen Inner.itemLen; rw [e]; split_ifs <;> omega
    · rw [Mod.packB, if_neg (by omega), Inner.packB, if_neg (by unfold itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), e, show 6 + p.n - 1 = p.n + 5 by omega]
  · intro i hi
    rw [f2] at hi
    refine (f3 i hi).fits ?_ fun π j _ => ?_
    · unfold Mod.itemLen Inner.itemLen; split_ifs <;> omega
    · rw [Mod.packB, if_neg (by omega), Inner.packB, if_neg (by unfold itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      congr 1; omega

theorem pinned_queries (F : Z.Fits) (A : Joint.Agree p c Z) :
    (p.queries, p.capLog) ∈ [(25, 4), (34, 5), (50, 5)] := by
  rw [A.front.2.1, A.front.2.2.1]
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  rcases this with h | h | h <;> rw [h] <;> simp [pins8, pins10, pins12]

theorem family_places (F : Z.Fits) (A : Joint.Agree p c Z) :
    ((families p).map (2 ^ ·)).sum = p.queries ∧ ∀ i < (families p).length,
      (((families p).map (2 ^ ·)).take i).sum =
        p.queries / 2 ^ ((families p).getD i 0 + 1) * 2 ^ ((families p).getD i 0 + 1) := by
  have := pinned_queries F A
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  unfold families
  rcases this with h | h | h <;> rw [h.1, h.2] <;> decide

theorem queryDrawsOk (T : Tied X φ lb) (F : Z.Fits) (A : Joint.Agree p c Z) : QueryDrawsOk X σ p := by
  have N := T.named
  refine SpecT.mono (SpecT.bind (spec_grind p.gReg) fun _ =>
    SpecT.bind (spec_seqT _ _ _ fun f _ => SpecT.mono (spec_seqT _ _ _ fun _ _ => spec_chalK)
      fun _ _ _ _ h => by simpa only [List.length_range] using word_thread h) fun _ =>
    SpecT.bind t_drawn fun _ => SpecT.pure _) ?_
  rintro m _ _ - ⟨_, m₁, hg, r, m₂, hr, _, m₃, ⟨x, w, rfl, w1, w2, w3⟩, rfl, rfl⟩
  obtain ⟨r1, r2, r3⟩ := family_thread hr
  obtain ⟨f1, f2⟩ := family_places F A
  have hl : r.flatten.length = p.queries := by rw [List.length_flatten, r1, f1]
  have hl' : (r.flatten.map (vk σ)).length = p.queries := by rw [List.length_map, hl]
  rw [hl] at r3
  refine ⟨_, by
    have := Runs.ground N (k := ret) (ss := []) hg (squeezes_append r3 w2)
      (by rw [List.length_append, hl', w1]; simp) (dec := fun ws =>
        ((fun q : Query p.queries p.capLog => num X (ws.getD (p.queries / 2 ^ (q.1.val + 1) *
          2 ^ (q.1.val + 1) + q.2) 0)), nine (ws.drop p.queries) 0)) (.ret _ _)
    rwa [List.append_nil] at this, ⟨r1, fun y hy j hj q hq hj' => ?_⟩, x, rfl, w3.congr fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hlen : r.length = (families p).length := by simpa using congrArg List.length r1
    have hi1 : i < (families p).length := by simp at hi; omega
    have hi2 : i < r.length := by omega
    simp only [List.getElem_zip] at hj hq ⊢
    have e1 : (families p).getD i 0 = (families p)[i] := List.getD_eq_getElem _ _ hi1
    have e2 : r.getD i [] = r[i] := List.getD_eq_getElem _ _ hi2
    have e3 : r[i].length = 2 ^ (families p)[i] := by
      simpa [hi1, hi2] using congrArg (·[i]?) r1
    have e4 := flatten_getD [] r i j (by rw [e2, e3]; exact hj)
    rw [r1, f2 i hi1, e1, e2] at e4
    have hm : r[i].getD j [] ∈ r.flatten := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_flatten.2 ⟨_, List.getElem_mem _, List.getElem_mem _⟩
    have e5 := flatten_getD 0 (r.map (List.map (vk σ))) i j (by simp [hi2, e3, hj])
    rw [← List.map_flatten, List.map_map, show List.length ∘ List.map (vk σ) = List.length from
      funext fun _ => List.length_map _, r1, f2 i hi1, e1] at e5
    have hlt : p.queries / 2 ^ ((families p)[i] + 1) * 2 ^ ((families p)[i] + 1) + j < p.queries := by
      rw [← e1, ← f2 i hi1, ← r1, ← hl, List.length_flatten]
      have := List.sum_take_succ (r.map List.length) i (by simpa using hi2)
      have h2 : ((r.map List.length).take (i + 1)).sum ≤ (r.map List.length).sum :=
        (List.take_sublist _ _).sum_le_sum (fun _ _ => Nat.zero_le _)
      rw [List.getElem_map, e3] at this
      omega
    refine ⟨(num X _).2, ?_⟩
    rw [N.wd_num, hj', hq, List.getD_append _ _ _ _ (by omega), e5, r2 _ hm]
    simp [hi2, e3, hj, List.getD_eq_getElem?_getD]
  · dsimp only
    rw [point_nine _ _ hi, ← hl', List.drop_left, mul_zero, zero_add]

theorem follows_frontA (N : Named X φ) (A : Joint.Agree p c Z) : Follows Z.parts.frontA (stepsA X p) := by
  show Follows (Inner.frontA (Mod.pinsOf Z.pins 18)) _
  rw [A.front_eq, stepsA, List.append_assoc, List.append_assoc]
  refine Follows.ground N ?_ fun d => follows_round N fun _ _ => Follows.bind ?_ fun s => ?_
  · refine (((lawU_wordVec 9).pair ((lawU_wordVec 9).pi p.n)).cast (by simp [List.sum_flatten]; omega)).congr
      fun ws _ => Prod.ext (funext fun w => ?_) (funext fun i => funext fun w => ?_)
    · simp [nine, wordVec, List.getD_eq_getElem?_getD]
    · simp [nine, wordVec, List.getD_eq_getElem?_getD, mul_add, add_comm]
  · simpa using follows_rounds N p.gSlot 3 2 (List.range p.n) 0
  · exact (follows_round N (ss := []) fun _ _ => .ret _).congr rfl (List.append_nil _)

theorem inner_follows : Joint.FollowsStmt := by
  intro R _ _ X φ lb p c Z sm sl sb so Row _ wd T _ A hm hl hb ho
  have N := T.named
  have hs (o : E4) : Follows (sampled Z.pins.g₁ o) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1))) := by
    rw [A.oracles.2.1, A.oracles.2.2.1]
    exact .drawE (N.lawU_vec _) fun _ => .msgE fun _ => .ret _
  have hq := follows_queries (p := p) N
  have hr := follows_registry (p := p) N
  rw [A.front.2.1, A.front.2.2.1, A.nonces.2.2.2.2.1] at hq
  rw [A.front.1, A.nonces.2.2.2.2.2] at hr
  have e : innerSteps X φ p sm sl sb so = (stepsS X φ (Z.pins.n + 13) ++ stepsA X p) ++ (.cap 2 p.cap2 ::
      (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++ (stepsQ X p ++ (stepsR X p ++ (.cap 3 p.cap3 ::
      (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++ ((sm ++ (sl ++ sb)) ++
        (so ++ [.skip [.boundary]])))))))) := by
    simp [innerSteps, A.front.1]
  rw [e]
  exact Follows.after (.drawE (N.lawU_vec _) fun _ => .msgE fun _ => (follows_frontA N A).map _) fun _ =>
    .cap _ ((hs 0).after fun _ => hq.after fun _ => .read fun _ => (hr _).after fun _ =>
      .cap _ ((hs 1).after fun _ => Follows.after ((hm _).bind fun _ => hl.bind fun _ =>
        (hb _ _ _ _).map _) fun _ => followsQ_last (ho _ _ _) _))

end Front

section Query
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}
  {σ : ℕ → K} {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement}

theorem fits_queries (F : Z.Fits) (A : Joint.Agree p c Z) : p.capLog ≤ 13 ∧
    ((families p).map (2 ^ ·)).sum = p.queries ∧ p.lw0 + p.lw1 = 218 + np Z.pins.n := by
  obtain ⟨h1, h2, h3, -, h4, h5, -⟩ := A.front
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rw [families, h4, h5, h1, h2, h3]
  rcases this with h | h | h <;> rw [h] <;> decide

theorem sizes_zero (Z : Mod.Statement) : (sizes Z)[0]? = some (Z.pins.capLog,
    List.replicate ((22 - Z.pins.capLog) % 2) 1 ++ List.replicate ((22 - Z.pins.capLog) / 2) 2,
    218 + np Z.pins.n) := by
  simp only [sizes, Mod.InnerGame.trees, InnerGame.trees, List.cons_append, List.modifyHead_cons,
    List.map_cons, List.getElem?_cons_zero]
  rfl

theorem openingsOk (T : Tied X φ lb) (F : Z.Fits) (A : Joint.Agree p c Z) : OpeningsOk X σ p c Z := by
  intro salt com ws
  obtain ⟨h13, hsum, hlw⟩ := fits_queries F A
  obtain ⟨-, -, hc, h9, -, -, hst⟩ := A.front
  obtain ⟨t1, t2, t3, t4, -⟩ := A.trees
  refine (spec_openings T.laws salt _ ws).mono ?_
  rintro _ - ⟨rs, rfl, h⟩ hcom
  have first : ∀ o ∈ rs.flatten, o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ ∀ a ∈ o.row, IsWord σ a :=
    fun o ho => by
      obtain ⟨r, hr, ho⟩ := List.mem_flatten.1 ho
      exact forall_right (P := fun r : List (Opn R) => ∀ o ∈ r,
        o.tree = 0 ∧ o.row.length = p.lw0 + p.lw1 ∧ ∀ a ∈ o.row, IsWord σ a)
        (h.imp fun _ _ h => forall_right (h.imp fun _ _ h => h.1)) r hr o ho
  refine ⟨first, fun wd d => ?_⟩
  have all := all_queries h13 h9 (hst ▸ steps_sum h13) (by simp [digestsOf]) d h
  have len : rs.flatten.length = p.queries := by
    rw [← all.length_eq, queryList_eq]
    simpa [List.length_flatten, Function.comp_def] using hsum
  refine ⟨len, fun o ho => ?_, fun q hq o ho => ?_⟩
  · have op := forall_right (all.imp fun _ _ h => h.2) o ho
    obtain ⟨o1, o2, -⟩ := first o ho
    refine ⟨_, Option.mem_def.2 (sizes_zero Z), ?_⟩
    have tr : (opened σ o).tree = 0 := o1
    have l1 : ((com.map (vk σ)).drop 1).length = 7 * 2 ^ Z.pins.capLog := by
      rw [List.length_drop, List.length_map, hcom, hc, Nat.add_sub_cancel_left]
    have l2 : (opened σ o).row.length = 218 + np Z.pins.n := (List.length_map _).trans (o2.trans hlw)
    unfold Ran.Opens
    refine ⟨l1, l2, ?_⟩
    dsimp only
    rw [tr, entries_com hcom, ← t1, ← T.word _ t4, Ran.Class.doms, if_pos rfl, ← t2, ← t3,
      List.reverse_append, List.reverse_replicate, List.reverse_replicate, ← hc, ← hst]
    exact op
  · have := forall₂_getD all (i := q) (by rw [all.length_eq]; omega) 0 o
    rw [List.getD_eq_getElem?_getD (l := rs.flatten), Option.mem_def.1 ho, Option.getD_some] at this
    exact this.1

end Query

section Count
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {lb : R → ℕ → R}
  {σ : ℕ → K} {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement}

theorem fits_n (F : Z.Fits) : Z.pins.n = 8 ∨ Z.pins.n = 10 ∨ Z.pins.n = 12 := by
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h <;> rw [h] <;> simp [pins8, pins10, pins12]

theorem countedOk (T : Tied X φ lb) (F : Z.Fits) (A : Joint.Agree p c Z) : CountedOk X σ p Z.old := by
  intro bitmap
  have L := T.laws
  have hn : p.n = Z.pins.n := A.front.1
  have h12 := fits_n F
  refine Spec.bind (Φ := fun b => b.length = p.n + 1 ∧ ∀ a ∈ b, ev σ a = 0 ∨ ev σ a = 1)
    (spec_scope ?_) fun sb => ?_
  · refine (spec_seq _ (fun _ _ => True) _ fun _ _ => spec_hintK.mono fun _ _ _ => trivial).bind fun b => ?_
    exact (spec_allBits b).bind fun _ => Spec.pure fun _ h hl => ⟨by simpa using hl.length_eq.symm, h⟩
  refine (spec_combK _ _).bind fun cnt => ?_
  refine (spec_each _ _ _ fun a _ => spec_bits L a).bind fun bs => Spec.pure ?_
  rintro - hb ⟨-, hc⟩ ⟨hl, h01⟩
  obtain ⟨s, hs, hsp, hw⟩ := exists_spells L sb h01
  rw [hl] at hs hsp hw
  have hs' : s < 2 ^ 64 := hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hh : Holds X σ cnt s := ⟨hs', by
    rw [hc, comb_eq L, hw (by omega), hl]
    exact sum_congr rfl fun i hi => by simp [List.getD_eq_getElem?_getD, mem_range.1 hi]⟩
  obtain ⟨w, t⟩ := flat_bits T hb
  simp only [T.num_vk hh]
  refine ⟨w, hs, hh, fun hlen hbm hZ => ⟨?_, by rw [hZ]; exact hn ▸ hsp, by rw [hZ]; exact hn ▸ hs⟩⟩
  have e : 64 * bitmap.length = 2 ^ Z.pins.n := by
    rw [hlen, hn]; rcases h12 with h | h | h <;> rw [h] <;> norm_num
  rw [e] at t
  exact ⟨t.1, fun i hi => by rw [t.2 i hi]; simp only [hbm i hi]⟩

theorem region_one (F : Z.Fits) (A : Joint.Agree p c Z) (t : Items K) (π : Fin 2) (its : List (List (Lc R)))
    (hw : ∀ i < Z.M.n + 1 + Z.M.nItems, Words σ (its.getD i []) (Z.M.itemLen i) (Z.M.itemWord t π i))
    (hf : regionFits p its = true) : IsRegion σ Z.old t π (region p its) := by
  obtain ⟨hc, hn, hk⟩ := A.clear
  simp only [regionFits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hf
  set N := Z.M.n + 1 + Z.M.nItems
  have hz : its.zip p.clearAt = (List.range N).map fun i => (its.getD i [], Z.M.clearAt i) := by
    have hl : its.length = N := by simpa [hc] using hf.1
    refine List.ext_getElem (by simp [hc, hl]) fun i h1 h2 => ?_
    have : i < its.length := by simpa [hl] using h2
    simp [hc, this]
  have fit : ∀ i < N, Z.M.clearAt i + Z.M.itemLen i ≤ p.clearEnd := fun i hi => by
    have := hf.2 (its.getD i [], Z.M.clearAt i) (by rw [hz]; exact List.mem_map.2 ⟨i, by simpa using hi, rfl⟩)
    rwa [(hw i hi).1] at this
  have z : ∀ j, evs σ (List.replicate p.clearEnd ([] : Lc R)) j = 0 := fun j => by
    simp only [evs, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have e12 := evs_fold (σ := σ) (its.zip p.clearAt) (List.replicate p.clearEnd [])
    (by simpa using hf.2) ?_ fun _ _ j _ => z j
  · obtain ⟨e1, e2⟩ := e12
    have hl : (region p its).length = p.clearEnd := by simpa [region] using e1
    refine ⟨⟨rfl, fun j _ => ?_⟩, hl ▸ hn, fun j hj => ?_, hl ▸ hk⟩
    · refine (e2 j).trans ?_
      rw [z, zero_add, hz, List.map_map, Rm.clearWord, List.map_nil, List.sum_nil, add_zero, map_sum]
      refine Eq.trans (show _ = ∑ i ∈ range N, _ from rfl) (sum_congr rfl fun i hi => ?_)
      have := hw i (mem_range.1 hi)
      simp only [Function.comp, Covers, this.1]
      show _ = algebraMap K R (if Z.M.clearAt i ≤ j ∧ j < Z.M.clearAt i + Z.M.itemLen i then
        Z.M.itemWord t π i (j - Z.M.clearAt i) else 0)
      split_ifs with h
      · exact this.2 _ (by omega)
      · simp
    · rw [Rm.clearWord, List.map_nil, List.sum_nil, add_zero]
      refine sum_eq_zero fun i hi => if_neg fun h => ?_
      have : Z.M.clearAt i + Z.M.itemLen i ≤ p.clearEnd := fit i (mem_range.1 hi)
      have h2 : j < Z.M.clearAt i + Z.M.itemLen i := h.2
      omega
  · rw [hz, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab j h1 h2 => ?_
    have := ((F.2.1.places.1 b (by simpa using hb)).2.1 a hab)
    simp only [Covers, (hw a (by simpa using ha)).1, (hw b (by simpa using hb)).1] at h1 h2
    omega

theorem regionOk (F : Z.Fits) (A : Joint.Agree p c Z) : RegionOk (R := R) σ p Z := by
  intro sb b t _ hs hb hi f0 f1
  have hn : Z.M.n = p.n := F.2.2.2.1.trans A.front.1.symm
  have hI : Z.M.nItems = nItems p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.2.2.2.2.2.2.2.2.2.1
  have hL : Z.M.len = Mod.itemLen Mod.pinned p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.2.2.2.2.2.2.2.2.2.2.1
  have hl : (sItems sb).length = p.n + 1 := by simp [sItems, hs.1]
  have key : ∀ i < Z.M.n + 1 + Z.M.nItems, let x := (sItems sb ++ b).getD i ([], [])
      Words σ x.1 (Z.M.itemLen i) (Z.M.itemWord t 0 i) ∧ Words σ x.2 (Z.M.itemLen i) (Z.M.itemWord t 1 i) := by
    intro i h
    by_cases h1 : i ≤ p.n
    · have e : (sItems sb ++ b).getD i ([], []) =
          ([sb.getD (p.n - i) [], [], [], [], []], [sb.getD (p.n - i) [], [], [], [], []]) := by
        rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by rw [hs.1]; omega)]
        simp [sItems, resize, hs.1]
      have w : ∀ π, Words σ [sb.getD (p.n - i) [], [], [], [], []] (Z.M.itemLen i) (Z.M.itemWord t π i) := by
        intro π
        rw [Rm.itemLen, if_pos (by omega)]
        refine ⟨rfl, fun w hw => ?_⟩
        rw [Rm.itemWord, if_pos (by omega), hn]
        have := hs.2 (p.n - i) (by omega)
        interval_cases w
        · simpa [evs, apply_ite] using this
        all_goals simp
      rw [e]; exact ⟨w 0, w 1⟩
    · have e : ∀ π, Z.M.itemWord t π i = t π (0 + (i - (p.n + 1))) := fun π => by
        funext w; rw [Rm.itemWord, if_neg (by omega), hn, zero_add]
      rw [List.getD_append_right _ _ _ _ (by omega), hl, e, e, Rm.itemLen, if_neg (by omega), hL, hn,
        ← zero_add (i - (p.n + 1))]
      simpa using hi (i - (p.n + 1)) (by omega)
  refine ⟨region_one F A t 0 _ (fun i h => ?_) f0, region_one F A t 1 _ (fun i h => ?_) f1⟩
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.fst) ▸ (key i h).1
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.snd) ▸ (key i h).2

end Count

section Oracle
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement}

theorem oracleOk (T : Tied X φ lb) (F : Z.Fits) (A : Joint.Agree p c Z) : OracleOk X φ σ p Z.old := by
  intro o ho n
  have H := (rows_force K R X σ).1
  have hk : 1 ≤ Z.old.pins.g₁.kappa := by
    show 1 ≤ Z.pins.g₁.kappa
    have := F.2.1.sizes; have := F.2.2.2.2.2.2.1; omega
  obtain ⟨-, hm, hκ, -⟩ : p.logWords = 13 ∧ p.logMsg = Z.old.pins.g₁.logMsg ∧ p.kappa = Z.old.pins.g₁.kappa ∧ _ :=
    A.oracles
  refine monoT (bindT (H.readDigests n) fun cap => bindT (t_chals H _) fun pt =>
    bindT (t_readE H) fun v => pureT _) ?_
  rintro h1 m _ _ ⟨cap, _, ⟨hl, hw, rfl⟩, pt, m₂, ⟨hp, hd⟩, v, m₃, hr, rfl, rfl⟩
  rw [hm, hκ] at hp ⊢
  set g := Z.old.pins.g₁
  have hp' : pt.length = g.logMsg + 6 + (g.kappa - 1) := by omega
  have ho' : val φ σ (const X.O o) = (o : E4) := by
    rw [val, ev_const h1, φ.commutes]
    interval_cases o
    · rw [T.word 0 (by norm_num)]; simp [Fields.word]
    · rw [X.one]; simp
  refine ⟨hl, hw, _, runs_sampled g o hd hp' hr, ⟨_, ⟨by simp; omega, fun i hi => ?_⟩, fun _ _ => rfl⟩,
    ⟨_, ⟨by simp; omega, fun i hi => ?_⟩, fun _ _ => rfl⟩, ⟨by simp; omega, fun i hi => ?_⟩, rfl⟩
  · split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simp; omega)]
      simp [pv, ofList, List.getD_eq_getElem?_getD]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← ho']
      simp [show i - (pt.length - (g.logMsg + 6)) = 0 by omega]
  · simp [pv, ofList, List.getD_eq_getElem?_getD, hi]
  · simp [sample, pv, ofList, List.getD_eq_getElem?_getD, hi]

end Oracle

section Stack
open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Move Aggregate.Iop.Inner Aggregate.Iop.MessageClaim
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement} {Cz : ℕ} {key : List (Entry E4)}

theorem sizes_of (A : Joint.Agree p c Z) (S : Stacked Z.old p.stack.mu p.stack.m Cz key) :
    19 ≤ Cz ∧ p.lmc + 5 ≤ Cz ∧ 6 ≤ p.lc ∧ p.lc + 4 ≤ 19 ∧ p.lm + 3 ≤ p.lv1 ∧ p.lv1 ≤ Cz ∧
      p.l3 + 1 ≤ Cz := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨⟨h1, -, -, h4, h5, -, h7, h8⟩, -⟩ := S
  rw [e1, e2, e3, e4, e5]
  exact ⟨h1, h4, h5, (h8 2 (by decide)).2, h7, (h8 2 (by decide)).1, (h8 3 (by decide)).1⟩

theorem wire_point (A : Joint.Agree p c Z) (S : Stacked Z.old p.stack.mu p.stack.m Cz key) (h1 : σ (stmt 0) = 1)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : ℕ) (hk : k < 4) :
    (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩)).map (val φ σ) =
      List.ofFn (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) (k + 1)).1 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  have len : 6 ≤ (order p k).2.1.length ∧ (order p k).2.1.length ≤ 19 ∧ (order p k).2.2.length ≤ Cz ∧
      (order p k).1 = decide (k + 1 = 1) := by
    interval_cases k <;> simp [order] <;> omega
  simp only [claim, if_neg (Nat.succ_ne_zero k), if_pos (show k + 1 < 5 by omega), wirePoint, len.2.2.2,
    decide_eq_true_eq, List.append_assoc (resize _ p.stack.mu), leftOf, Nat.add_sub_cancel]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by simpa using len.2.2.1) (by simp; omega) (by simp; omega)
    (by simp [bitForms, A.stack.2.2.2.2.2.2]) (fun _ => rfl) (fun _ _ => rfl)
    (fun j hj => by rw [V.vals_take, if_pos hj]) fun j hj => ?_
  rw [vals_bitForms h1 _ _ _ (by rw [A.stack.2.2.2.2.2.2]; exact hj), A.stack.2.2.2.2.2.1]

theorem table_point (A : Joint.Agree p c Z) (S : Stacked Z.old p.stack.mu p.stack.m Cz key) (h1 : σ (stmt 0) = 1)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (hc : t.col.length = 19)
    (hr : t.row.length = 20) : (tablePoint X.O p t).map (val φ σ) =
      List.ofFn (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) 0).1 := by
  simp only [claim, if_true, tablePoint, A.oracles.1, List.append_assoc (resize _ p.stack.mu),
    List.append_assoc _ [t.lambda], leftOf]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by have := S.1.1; simp; omega) (by simp; omega) (by simp; omega)
    (by simp [bitForms, A.stack.2.2.2.2.2.2]) (fun _ => rfl) (fun j _ => ?_)
    (fun j hj => by rw [V.vals_take, if_pos hj, V.vals_drop, selOf]) fun j hj => ?_
  · rw [V.vals_append, V.vals_take, V.vals_drop, rowOf, show (t.row.take 4).length = 4 by simp; omega]
    split_ifs
    · rfl
    · exact congrArg _ (by omega)
  · cases j with
    | zero => rfl
    | succ j =>
      rw [if_neg (by omega), List.singleton_append, V.vals_cons_succ, V.vals_drop, add_comm 1,
        vals_bitForms h1 _ _ _ (by rw [A.stack.2.2.2.2.2.2]; exact hj), A.stack.2.2.2.2.2.1]

theorem wire_holds (A : Joint.Agree p c Z) (S : Stacked Z.old p.stack.mu p.stack.m Cz key)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : Fin 4) (w : Leaving E4)
    (hw : IsWire φ σ Z.old.data k.succ (ws.getD k ⟨[], [], []⟩) w)
    (h : ClaimFold.Holds (entrySum p.stack.mu p.stack.m key)
      (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) (k + 1))) : w.Holds Z.old.data := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨h0, ⟨-, hr⟩, ⟨-, hc⟩, hv⟩ := hw
  have main (G : ℕ → ℕ → E4) (nr nc : ℕ) (l1 : (order p k).2.1.length = nr)
      (l2 : (order p k).2.2.length = nc) (b1 : 6 ≤ nr) (b2 : nr ≤ 19) (b3 : nc ≤ Cz)
      (hm : ∀ s x y, moved Z.old (9 + (k + 1)) s x y =
        if x.testBit 4 then 0 else G (x % 16 + 16 * s + 64 * (x / 32)) y) :=
    wire_sum (L := leftOf φ σ p t ws a) S (i := k + 1) (by omega) b2 b3
      (vals φ σ ((order p k).2.1.map ((if k.val + 1 = 1 then (ws.getD k ⟨[], [], []⟩).col
        else (ws.getD k ⟨[], [], []⟩).row).getD · []))) G
      (fun j hj => V.vals_past φ (by simpa [l1] using hj)) (fun j _ => V.vals_drop φ _ _ _)
      (fun j => vals_row _ (by simpa [l1] using b1) j)
      (fun j hj => V.vals_past φ (by simpa [l2] using hj)) hm h
  refine holds_cut h0 (Eq.trans ?_ hv.symm)
  fin_cases k
  · refine Eq.trans ?_ (main (fun r y => cutTab Z.old 1 y r) Z.M.lc (Z.M.lmc + 5) (by simp [order, e1])
      (by simp [order, e2]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab]; try rfl)
    exact (ex_comm _ _ _ _ _).trans (ex_congr
      (fun j hj => (hc j hj).trans (vals_range _ p.lc j (e1 ▸ hj)).symm) fun _ _ => ex_congr
      (fun j hj => (hr j hj).trans (vals_range _ (p.lmc + 5) j (e2 ▸ hj)).symm) fun _ _ => rfl)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le s5
    refine Eq.trans ?_ (main (fun r y => if 2 ^ (Z.M.lc + 4) ≤ r then 0 else
      cutTab Z.old 2 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) (y / 8 % 2 ^ Z.M.lm + 2 ^ Z.M.lm * (y % 8) +
        2 ^ (Z.M.lm + 3) * (y / 2 ^ (Z.M.lm + 3)))) (4 + Z.M.lc) (Z.M.lm + 3 + d) (by simp [order, e1])
      (by simp [order]; omega) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab]; try rfl)
    refine (ex_swap Z.M.lc 4 _ _ _ fun j hj => ?_).symm.trans (ex_right fun r hr' => ?_)
    · rw [← e1] at hj ⊢
      exact vals_slot _ w.pr p.lc j hj fun i hi => hr i (by show _ < Z.M.lc + 4; omega)
    · have hcb : Z.old.data.cb 2 = Z.M.lm + 3 + d := by show Z.M.lv1 = _; omega
      simp only [if_neg (show ¬ 2 ^ (Z.M.lc + 4) ≤ r by rw [add_comm]; omega)]
      refine Eq.trans ?_ (ex_beta Z.M.lm d w.pc _ _ fun j hj => ?_).symm
      · rw [← hcb]; rfl
      · obtain rfl : d = p.lv1 - (p.lm + 3) := by omega
        rw [← e3] at hj ⊢
        exact vals_beta _ w.pc p.lm _ j hj fun i hi => hc i (by show _ < Z.M.lv1; omega)
  · refine Eq.trans ?_ (main (fun r y => if 2 ^ (Z.M.lc + 4) ≤ r then 0 else
      cutTab Z.old 3 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) y) (4 + Z.M.lc) (Z.M.l3 + 1) (by simp [order, e1])
      (by simp [order, e5]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab]; try rfl)
    refine (ex_swap Z.M.lc 4 _ _ _ fun j hj => ?_).symm.trans (ex_right fun r hr' => ?_)
    · rw [← e1] at hj ⊢
      exact vals_slot _ w.pr p.lc j hj fun i hi => hr i (by show _ < Z.M.lc + 4; omega)
    · simp only [if_neg (show ¬ 2 ^ (Z.M.lc + 4) ≤ r by rw [add_comm]; omega)]
      exact ex_congr (fun j hj => (hc j hj).trans (vals_range _ (p.l3 + 1) j (e5 ▸ hj)).symm)
        fun _ _ => rfl
  · refine Eq.trans ?_ (main (cutTab Z.old 4) 11 9 (by simp [order]) (by simp [order]) (by omega) (by omega)
      (by omega) fun _ _ _ => by simp [moved, cutTab]; try rfl)
    exact ex_congr (fun j hj => (hr j hj).trans (vals_range _ 11 j hj).symm) fun _ _ =>
      ex_congr (fun j hj => (hc j hj).trans (vals_range _ 9 j hj).symm) fun _ _ => rfl

theorem stackOk (A : Joint.Agree p c Z) : StackOk X φ σ p Z.old := by
  intro Cz key t ws a h1 S hf cl
  simp only [pointsFit, Bool.and_eq_true, beq_iff_eq, A.oracles.1] at hf
  obtain ⟨⟨⟨hc, hr⟩, h4⟩, -⟩ := hf
  refine ⟨?_, fun t' w' ht hw h x hx => ?_⟩
  · refine List.ext_getElem (by simp [claimsOf, h4]) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    cases i with
    | zero => exact Prod.ext (table_point A S h1 t ws a hc hr) rfl
    | succ k =>
      have hk : k < 4 := by simp at i2; omega
      have e : (claimsOf X.O p t ws)[k + 1]'(by simpa using i1) =
          (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩), (ws.getD k ⟨[], [], []⟩).value) := by
        simp [claimsOf, List.getElem?_eq_getElem (show k < ws.length by omega)]
      rw [e]
      refine Prod.ext (wire_point A S h1 t ws a k hk) ?_
      simp only [cl, claim, if_neg (Nat.succ_ne_zero k), if_pos (show k + 1 < 5 by omega), leftOf,
        Nat.add_sub_cancel]
  · rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨h0, ⟨-, hrow⟩, -, ⟨-, hcol⟩, hv⟩ := ht
      have l19 : (t.col.drop 13 ++ t.col.take 13).length = 19 := by simp; omega
      refine table_holds S h0 hrow (fun k hk => (hcol k (by omega)).trans ?_)
        (fun k hk => V.vals_past φ (by omega)) ((hcol 19 (by omega)).trans ?_) hv (h 0 (by omega))
      · rw [V.val_getD, V.vals_append, if_pos (by omega)]; rfl
      · rw [V.val_getD, V.vals_append, if_neg (by omega), l19]; rfl
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact wire_holds A S t ws a k _ (hw k) (h _ (by omega))

end Stack

section Join
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Mod.Statement}

structure Pieces (X : Model K R) (φ : R →ₐ[K] E4) (σ : ℕ → K) (p : Top.Pins) (c : Ran.Class)
    (Z : Mod.Statement) : Prop where
  a : FrontAOk X σ p Z
  q : QueryDrawsOk X σ p
  r : RegistryOk X σ p
  o : OracleOk X φ σ p Z.old
  op : OpeningsOk X σ p c Z
  cnt : CountedOk X σ p Z.old
  reg : RegionOk (R := R) σ p Z
  st : StackOk X φ σ p Z.old

theorem t_front (H : Pieces X φ σ p c Z) (A : Joint.Agree p c Z) (salt : ℕ → Lc R) (com : List (Lc R)) :
    SpecT X σ (front X.O salt p (digestsOf (2 ^ p.capLog) (com.drop 1))) fun m r m' =>
    com.length = 1 + 7 * 2 ^ p.capLog →
    r.2.1.1.length = 7 * p.cap2 ∧ (∀ a ∈ r.2.1.1, IsWord σ a) ∧ r.1.length = nItems p.n p.queries ∧
    (∀ o ∈ r.2.2, o.tree = 0 ∧ ∃ tr ∈ (sizes Z)[0]?, Ran.Opens X c (fun l => vk σ (salt l)) tr
      ((com.map (vk σ)).drop 1) (opened σ o)) ∧
    ∃ t₀ m₁ s₂ m₂ d m₃ s fu, Runs X Z.parts.frontA (stepsA X p) m t₀ m₁ ∧
      Runs X (sampled Z.pins.g₁ 0) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
        (m₁.digests X p.cap2 (r.2.1.1.map (vk σ))) s₂ m₂ ∧ IsClaim φ σ Z.pins.g₁ r.2.1.2 s₂ ∧
      Runs X (ground p.gReg ((Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret)
        (stepsQ X p) m₂ d m₃ ∧
      (∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
        fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) m₃ (F s fu) m') ∧
      ∀ (Row : Type) (wd : Row → ℕ → K) (e : Trees K Row), Holding wd e (r.2.2.map (opened σ)) →
        let qs := queryList p.queries p.capLog d.1
        (∀ h : Fin p.queries, e.seen 0 (index p.capLog (qs.getD h 0))) ∧
        ItemsAre σ p r.1 0 fun π i =>
          if _h : 5 * p.n + 278 ≤ i ∧ i - (5 * p.n + 278) < p.queries then
            Mod.InnerGame.half wd p.n π (e.row 0 (index p.capLog (qs.getD (i - (5 * p.n + 278)) 0)))
          else Mod.packB Mod.pinned β Z.l p.n p.queries t₀ d.2 qs s fu π i := by
  refine monoT (bindT H.a fun a => bindT (H.o 0 (by omega) _) fun o => bindT H.q fun q =>
    bindT (liftT (H.op salt com q.1)) fun rows => bindT H.r fun r => pureT _) ?_
  rintro - m _ _ ⟨a, m₁, ⟨t₀, ha, la, ia⟩, o, m₂, ⟨lo, wo, s₂, hs, cs⟩, q, m₃, ⟨d, hd, dq, x, hx, wx⟩,
    rows, _, ⟨hrows, rfl⟩, r, _, ⟨s, fu, hr, lr, ir⟩, rfl, rfl⟩ hc
  obtain ⟨w0, w1⟩ := hrows hc
  obtain ⟨lq, hop, hx'⟩ := w1 _ dq
  have lx : q.2.length = 1 := by rw [hx]; rfl
  refine ⟨lo, wo, by simp [la, lx, lq, lr, itemsA, nItems]; omega,
    fun o ho => ⟨(w0 o ho).1, hop o ho⟩, t₀, m₁, s₂, m₂, d, _, s, fu, ha, by simpa [Statement.old] using hs, cs, hd,
    hr, fun Row wd e he => ?_⟩
  have at' : ∀ i (hi : i < rows.length),
      e.seen 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD i 0)) ∧
      ∀ w, wd (e.row 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD i 0))) w =
        (rows[i].row.map (vk σ)).getD w 0 := fun i hi => by
    have h := he _ (List.mem_map_of_mem (List.getElem_mem hi))
    rw [hx' i (lq ▸ hi) rows[i] (by simp), show (opened σ rows[i]).tree = 0 from
      (w0 _ (List.getElem_mem hi)).1] at h
    exact h
  refine ⟨fun h => (at' h (by rw [lq]; exact h.2)).1, ((ItemsAre.join ?_ ?_).join ?_).join ?_⟩
  · refine ia.congr fun i hi π => ?_
    rw [la, itemsA] at hi
    rw [dif_neg (by omega), Mod.packB, if_neg (by omega), Inner.packB, if_pos (by rw [itemsA]; omega)]
  · rw [hx, la]
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    have e9 : Mod.itemLen Mod.pinned p.n p.queries (0 + itemsA p.n + 0) = 9 := by simp [Mod.itemLen, Inner.itemLen, itemsA]
    have : ∀ π, Mod.packB Mod.pinned β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π
        (0 + itemsA p.n + 0) = point d.2 := fun π => by simp [Mod.packB, Inner.packB, itemsA]
    dsimp only
    rw [e9, dif_neg (by rw [itemsA]; omega), dif_neg (by rw [itemsA]; omega), this, this]
    exact ⟨wx, wx⟩
  · intro i hi
    rw [List.length_map] at hi
    have hp : 0 + (a ++ q.2).length + i = 5 * p.n + 278 + i := by simp [la, lx, itemsA]
    have el : Mod.itemLen Mod.pinned p.n p.queries (5 * p.n + 278 + i) = (292 + np p.n) / 2 := by
      rw [Mod.itemLen, if_pos ⟨by omega, by omega⟩]; rfl
    dsimp only
    rw [hp, el, dif_pos ⟨by omega, by omega⟩, dif_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    have w := w0 _ (List.getElem_mem hi)
    exact words_half A.front.2.2.2.2.1 A.front.2.2.2.2.2.1 w.2.1 w.2.2 (at' i hi).2
  · have hp : 0 + (a ++ q.2 ++ rows.map fun x => halvesOf p x.row).length =
        5 * p.n + 278 + p.queries := by simp [la, lx, lq, itemsA]; omega
    rw [hp]
    exact (ir Z.l t₀ d.2 _).congr fun i _ π => dif_neg (by omega)

variable {P G : Type} {Y : Parts R P G} {salt : ℕ → Lc R}
  {rd : G → List (Opening K) × (ℕ → List K)} {each : Bool} {sm sl sb so : List (Step K)}

theorem inner_runs {Row : Type} [Inhabited Row] {wd : Row → ℕ → K} {e : Trees K Row}
    {sm sl sb so : List (Step K)} {l v t₀ s₂ s₃ s fu om l₁ ob}
    {d : (Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)} {m m0 m1 ma mb mc m2 m3 m4 m5 m6 m'}
    (A : Joint.Agree p c Z) (hd : Draws X σ m l m0) (hl : l.length = p.n + 13) (hr : Reads X σ m0 [v] m1)
    (ra : Runs X Z.parts.frontA (stepsA X p) m1 t₀ ma) (l2 : (e.cap 2).length = 7 * p.cap2)
    (r2 : Runs X (sampled Z.pins.g₁ 0) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
      (ma.digests X p.cap2 (e.cap 2)) s₂ mb)
    (rq : Runs X (ground p.gReg _ ret) (stepsQ X p) mb d mc)
    (seen : ∀ h : Fin p.queries, e.seen 0 (index p.capLog ((queryList p.queries p.capLog d.1).getD h 0)))
    (rr : ∀ F : Inner.Rounds K → Read K 2 2 → Items K, Runs X ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind
      fun s => send (Read K 2 2) fun fu => ret (F s fu)) (stepsR X p) mc (F s fu) m2)
    (l3 : (e.cap 3).length = 7 * p.cap3)
    (r3 : Runs X (sampled Z.pins.g₁ 1) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)))
      (m2.digests X p.cap3 (e.cap 3)) s₃ m3)
    (rm : Runs X (Z.parts.machine fun π i =>
      if _h : 5 * p.n + 278 ≤ i ∧ i - (5 * p.n + 278) < p.queries then Mod.InnerGame.half wd p.n π (e.row 0 (index
        p.capLog ((queryList p.queries p.capLog d.1).getD (i - (5 * p.n + 278)) 0)))
      else Mod.packB Mod.pinned β Z.l p.n p.queries t₀ d.2 (queryList p.queries p.capLog d.1) s fu π i)
      sm m3 om m4)
    (rl : Runs X Z.parts.link1 sl m4 l₁ m5)
    (rb : Runs X (Z.parts.boolean om.link0 l₁ (point (vec (p.n + 13) (pv φ σ (Tree.ofList l))))
      (val φ σ v)) sb m5 ob m6)
    (ro : RunsQ X e (openingQ wd Ran.e4 (Z.pins.toOpen Z.ids₁ (Z.M.ids₂ ∪ Z.M.ids₃)) Z.M.ids₂ Z.M.ids₃
      ob.1 (Parts.nine s₂ s₃ om) (ob.2 :: List.ofFn om.wires)) (so ++ [.skip [.boundary]]) m6
      (ob.2 :: List.ofFn om.wires) m') : RunsQ X e (Mod.InnerGame.innerQ wd Ran.e4 Z)
      (innerSteps X φ p sm sl sb so) m (ob.2 :: List.ofFn om.wires) m' := by
  obtain ⟨hn, ht, hc, -⟩ := A.front
  obtain ⟨-, -, -, -, hg, hg'⟩ := A.nonces
  have h1 := hd.runs (φ := φ) (μ := PMF.uniformOfFintype _) (parse := vec (p.n + 13))
    (k := fun p₁ => send E4 fun v₁ => Z.parts.frontA.map fun t₀ => (point p₁, v₁, t₀)) hl
    (hr.runs (φ := φ) (n := 1) (parse := Walk.first) rfl (ra.map _))
  have h2 := rm.bind (f := fun m => Z.parts.link1.bind fun l₁ => (Z.parts.boolean m.link0 l₁
    (point (vec (p.n + 13) (pv φ σ (Tree.ofList l)))) (val φ σ v)).map fun o => (m, o))
    (rl.bind (rb.map _))
  cases p
  dsimp only at hn ht hc hg hg'
  subst hn ht hc hg hg'
  refine (h1.after (.cap l2 (r2.after (rq.after (.read seen ((rr _).after (.cap l3 (r3.after
    (h2.after ro))))))))).congr rfl ?_ rfl rfl rfl
  simp [innerSteps, stepsS]

theorem t_steps (lanes com bitmap digest sBits : List (Lc R)) (cnt : Lc R) (bs : List (Lc R))
    (hE : each = true) (A : Joint.Agree p c Z) (W : Joint.PartsOk X φ σ p Y Z c (fun l => vk σ (salt l)) rd sm sl sb so)
    (H : Pieces X φ σ p c Z) :
    SpecT X σ (steps X.O salt p Y lanes com bitmap digest sBits cnt bs) fun m r m' =>
    ∀ st, st = statement X.O p com bitmap cnt digest → com.length = 1 + 7 * 2 ^ p.capLog →
    (∀ a ∈ p.vk.map (const X.O) ++ lanes ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear,
      IsWord σ a) ∧ r.com = com ∧ r.clear.length = 10272 ∧ r.spare.length = p.saltWords ∧
    r.cap1.length = 7 * p.cap1 ∧
    (∀ o ∈ r.opened, o.tree = 0 ∧ ∃ tr ∈ (sizes Z)[0]?, Ran.Opens X c (fun l => vk σ (salt l)) tr
      ((com.map (vk σ)).drop 1) (opened σ o)) ∧
    (∀ o ∈ (rd r.rest).1, 1 ≤ o.tree ∧ ∃ tr ∈ (sizes Z)[o.tree]?,
      Ran.Opens X c (fun l => vk σ (salt l)) tr (capsOf σ rd r o.tree) o) ∧
    (each = true → ∃ a ∈ r.message, a.slot.length = Z.pins.n ∧ a.row.length = 20 ∧ a.row = r.table.row) ∧
    (each = false → r.message = none) ∧
    (IsCount σ Z.old bs sBits → Holds X σ cnt Z.M.s → Joint.IsDigest σ Z r.clear → IsMessages φ σ Z.old lanes r.message →
      ∀ (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) (e : Trees K Row),
      (∀ i, 2 ≤ i → e.cap i = capsOf σ rd r i) → Holding wd e (r.opened.map (opened σ) ++ (rd r.rest).1) →
      ∃ t w, RunsQ X e (Mod.InnerGame.innerQ wd Ran.e4 Z) (innerSteps X φ p sm sl sb so) ((m.absorbAll X
        ((p.vk.map (const X.O) ++ lanes ++ [const X.O (st.length + p.clearWords)] ++ st ++ r.clear ++
          r.spare).map (vk σ))).digests X p.cap1 (r.cap1.map (vk σ))) (t :: List.ofFn w) m' ∧
        IsTable φ σ r.table t ∧ ∀ k : Fin 4, IsWire φ σ Z.old.data k.succ (r.wires.getD k ⟨[], [], []⟩) (w k)) := by
  refine monoT (bindT (t_start lanes _) fun s => bindT (t_scope (t_front H A salt com)) fun f =>
    bindT (H.o 1 (by omega) _) fun o3 => bindT (liftT (spec_need _)) fun _ =>
    bindT (W.machine _ _ bs sBits) fun m => bindT (W.links m.1.l s.2.1) fun l =>
    have w := fun (_ : ℕ) ps pj => W.weights l.1 (m.1.l.bit ++ m.1.l.word) ps pj
    have b := W.boolean s.1 l.2 cnt _ w
    bindT (andT b (andT (ifT (b := each = true) (fun _ => W.message s.1 l.2 cnt _ w) b)
      (ifT (b := each = false) (Φ := fun _ r _ => r.message = none)
        (fun he => absurd (hE.symm.trans he) (by decide)) b))) fun cl =>
    bindT (t_scope (W.opening _ _ _ _ _)) fun g => bindT spec_boundary fun _ => pureT _) ?_
  rintro h1 m _ _ ⟨s, m1, ⟨ws, hpub, lcw, lsw, lc1, ltau, lpj, m0, hdr, hrd⟩, f, m2, hf, o3, m3,
    ⟨lc3, wc3, s₃, r3, c3⟩, _, _, ⟨nreg, rfl⟩, mm, m4, hm, l, m5, hl, cl, m6, ⟨hb, hmsg, hnone⟩, g, m7, hg,
    _, _, rfl, rfl, rfl⟩ _ rfl n1
  rw [Bool.and_eq_true] at nreg
  obtain ⟨lc2, wc2, lit, hop, t₀, ma, s₂, mb, d, mc, sr, fu, ra, r2, c2, rq, rr, hit⟩ := hf n1
  obtain ⟨gop, grun⟩ := hg (fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact (List.mem_append.1 ha).elim (fun h => ws a (List.mem_append_right _ h)) (wc2 a)
    · exact wc3 a ha) (by
    obtain ⟨⟨a1, e1, h1⟩, ⟨a2, e2, h2⟩, a3, e3, h3⟩ := cap_sizes A
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨a1, e1, (List.length_map _).trans (h1 ▸ lc1)⟩, ⟨a2, e2, (List.length_map _).trans (h2 ▸ lc2)⟩,
      a3, e3, (List.length_map _).trans (h3 ▸ lc3)⟩)
  refine ⟨fun a ha => ws a (List.mem_append_left _ ha), rfl, by rw [lcw, A.oracles.2.2.2.1], lsw, lc1, hop,
    fun o ho => by obtain ⟨h1, h2⟩ := gop o ho; exact ⟨h1, by rw [sizes_succ Z h1]; exact h2⟩, hmsg, hnone, fun cn hc hdigest hms Row _ wd e hcap hold => ?_⟩
  obtain ⟨seen, it⟩ := hit Row wd e fun o ho => hold o (List.mem_append_left _ ho)
  obtain ⟨g0, g1⟩ := H.reg sBits f.1 _ h1 (A.front.1 ▸ cn.2.1) lit it nreg.1 nreg.2
  obtain ⟨om, rm, b0, k2, k3, lw, hwires⟩ := hm _ g0 g1 cn
  obtain ⟨l₁, la, lb', rl, el, i0, i1⟩ := hl _ b0 hdigest
  have ltp : (s.1.bind.tau ++ s.1.bind.pJ).length = p.n + 13 := by
    rw [List.length_append, ltau, lpj, A.oracles.1]
  have vp := vals_point (φ := φ) (σ := σ) ltp
  have nine : List.Forall₂ (IsClaim φ σ Z.pins.g₁) ([f.2.1.2, o3.2, onC2 p mm.1] ++ mm.2.c3.map (onC3 p))
      (List.ofFn (Parts.nine s₂ s₃ om)) := by
    simp only [Parts.nine, List.ofFn_succ (n := 8), List.ofFn_succ (n := 7), List.ofFn_succ (n := 6),
      Fin.cons_zero, Fin.cons_succ]
    exact .cons c2 (.cons c3 (.cons k2 k3))
  have e2 : e.cap 2 = f.2.1.1.map (vk σ) := hcap 2 le_rfl
  have e3 : e.cap 3 = o3.1.map (vk σ) := hcap 3 (by omega)
  obtain ⟨ob, rb, pt, tb, -⟩ := hb la lb' _ _ _ el i0 i1 (A.front.1 ▸ ltau) (A.front.1 ▸ vp) hc
    (hpub ▸ hms)
  have ro := runs_closed (grun ob.1 _ Row wd e (ob.2 :: List.ofFn om.wires) pt nine
    (fun i hi => hcap i (by omega)) fun o ho => hold o (List.mem_append_right _ ho))
  exact ⟨_, _, inner_runs A hdr ltp hrd ra (by rw [e2, List.length_map, lc2]) (e2 ▸ r2) rq seen rr
    (by rw [e3, List.length_map, lc3]) (by rw [e3]; simpa [Statement.old] using r3) rm rl (A.front.1 ▸ rb) ro, tb, hwires⟩

theorem message0 {lanes digest com bitmap clear spare : List (Lc R)} {cnt : Lc R} (T : Tied X φ lb)
    (A : Joint.Agree p c Z) (h1 : σ (stmt 0) = 1) (size : 2 ^ p.capLog ≤ 2 ^ 13 ∧ 2 ^ p.n ≤ 2 ^ 12)
    (lc : com.length = 1 + 7 * 2 ^ p.capLog) (lb' : bitmap.length = 2 ^ p.n / 64)
    (ld : digest.length ≤ 7) (lcl : clear.length = 10272) :
    (p.vk.map (const X.O) ++ lanes ++ [const X.O ((statement X.O p com bitmap cnt digest).length +
      p.clearWords)] ++ statement X.O p com bitmap cnt digest ++ clear ++ spare).map (vk σ) =
      opening0 p (lanes.map (vk σ)) (com.map (vk σ)) (bitmap.map (vk σ)) (vk σ cnt)
        (digest.map (vk σ)) (clear.map (vk σ)) (spare.map (vk σ)) := by
  have big := A.oracles.2.2.2.2
  have lt : (statement X.O p com bitmap cnt digest).length + p.clearWords < 2 ^ 64 := by
    simp only [statement, List.length_append, List.length_map, List.length_replicate,
      List.length_singleton, lc, lb', A.oracles.2.2.2.1]
    omega
  simp only [opening0, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_left _ hk),
    List.map_cons, List.map_nil, vk_const T h1 lt]
  simp only [statement, List.map_append, map_const T h1 fun k hk => big.1 k (List.mem_append_right _ hk),
    List.map_cons, List.map_nil, List.map_replicate, vk_nil, List.length_append, List.length_map,
    List.length_replicate, List.length_cons, List.length_nil, lcl, A.oracles.2.2.2.1]

theorem inner_of {Cz : ℕ} {key : List (Entry E4)} (lanes digest com bitmap : List (Lc R))
    (T : Tied X φ lb) (size : 2 ^ p.capLog ≤ 2 ^ 13 ∧ 2 ^ p.n ≤ 2 ^ 12) (hE : each = true)
    (A : Joint.Agree p c Z)
    (S : Stacked Z.old p.stack.mu p.stack.m Cz key)
    (W : Joint.PartsOk X φ σ p Y Z c (fun l => vk σ (salt l)) rd sm sl sb so) (H : Pieces X φ σ p c Z) :
    Spec X σ (verify X.O salt p Y lanes digest com bitmap)
      (Forced X φ σ p c Z salt rd each (innerSteps X φ p sm sl sb so) Cz key lanes digest com bitmap) := by
  refine (bindM (bindM (spec_need _) fun _ => bindM (spec_need _) fun _ => bindM (H.cnt bitmap) fun cn =>
    bindM (Transcript.steps.startConst salt p.tag) fun t =>
    bindM (t_steps lanes com bitmap digest cn.1 cn.2.1 cn.2.2 hE A W H t) fun r =>
    bindM (spec_need _) fun _ => pureM _) fun r => pureM _).mono ?_
  rintro _ h1 ⟨_, ⟨_, n1, _, n2, cn, ⟨wb, hs, hc, hcnt⟩, t, ⟨htag, ht⟩, r, hr, _, nfit, rfl⟩, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at n1 n2
  obtain ⟨ws, hcom, lcl, lsp, lc1, hop, gop, hmsg, hnone, run⟩ := hr _ rfl n1.1
  have hw : vk σ cn.2.1 = Fields.word (Ran.num (vk σ cn.2.1)) := by
    rw [← T.word _ hc.1]; exact vk_eq hc.2
  obtain ⟨st1, st2⟩ := H.st Cz key r.1.table _ (r.1.message.getD ⟨[], [], []⟩) h1 S nfit
  rw [message0 T A h1 size n1.1 n1.2 (by rcases n2 with h | h <;> simp [h]) lcl, ht,
    T.word _ (by omega), hw] at run
  unfold Forced
  dsimp only [runOf]
  refine ⟨fun a ha => ws a ?_, n2, by rw [hcom]; rfl, n1.1, n1.2, (List.length_map _).trans lcl,
    (List.length_map _).trans lsp, (List.length_map _).trans lc1, hs, fun o ho => ?_, st1,
    fun he => ?_, hnone, fun hbm hsz hdigest hms Row _ wd e hcap hold => ?_⟩
  · simp only [List.mem_append, statement] at ha ⊢
    rcases ha with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true]
  · rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨o, ho', rfl⟩ := List.mem_map.1 ho
      obtain ⟨h0, h⟩ := hop o ho'
      rw [show (opened σ o).tree = 0 from h0, if_pos rfl, hcom]
      exact h
    · obtain ⟨h0, h⟩ := gop o ho
      rw [if_neg (show o.tree ≠ 0 by omega)]
      exact h
  · obtain ⟨a, ha, h2, h3, h4⟩ := hmsg he
    rw [Option.mem_def] at ha
    simp only [ha, Option.getD_some]
    exact ⟨trivial, A.front.1 ▸ h2, h3, h4⟩
  · obtain ⟨t', w, h, tb, hw'⟩ := run (hcnt n1.2 hbm hsz) (hsz ▸ hc) hdigest hms Row wd e (fun i hi => by
      rw [hcap]; exact if_neg (by omega)) hold
    exact ⟨_, h, st2 _ _ tb hw'⟩

end Join

section Forces
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)
variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}

theorem digest_head (c : Ran.Class) (bm s ρ) {cw : List (Lc R)} (hl : cw.length = 10272)
    (hw : ∀ a ∈ cw, IsWord σ a) :
    Joint.IsDigest σ ((head c bm s (cw.map (vk σ))).on ρ 0) cw := by
  refine ⟨fun i => (cw.map (vk σ)).getD i 0, ⟨hl, fun i hi => ?_⟩, fun y _ => ?_⟩
  · dsimp only
    rw [getD_vk, List.getD_eq_getElem _ _ (hl ▸ hi)]; exact hw _ (List.getElem_mem _)
  · show Fields.word (BitVec.ofNat 64 (Ran.num ((cw.map (vk σ)).getD y 0))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_num _).2, (word_num _).1]

theorem head_s (c : Ran.Class) (bm s cl ρ) : ((head c bm s cl).on ρ 0).M.s = s := rfl

theorem forces_of (L : InnerStmt) : Joint.ForcesStmt := by
  intro R _ _ X φ lb σ P G p Y c salt rd sm sl sb so Cz key digest com bitmap sg T hc hids htag hpad
    hclear hspare hbefore H s g
  have fits : ∀ bm s cl ρ, s < 2 ^ (c.pins.n + 1) → ((head c bm s cl).on ρ 0).Fits :=
    fun bm s cl ρ hs => (Mod.pinned_tables _ hc c.ids₁ _ s _ hs (filter_subset _ _) hids).1
  have one := fun bm s' cl ρ hs => L R X φ lb σ P G p Y c _ salt rd true sm sl sb so Cz key [] digest com
    bitmap T rfl (fits bm s' cl ρ hs) (H bm s' cl ρ).1 (H bm s' cl ρ).2.1
    ((H bm s' cl ρ).2.2 (fits bm s' cl ρ hs)) s g
  have hn : p.n = c.pins.n := (H [] 0 [] []).1.front.1
  have hcap : p.capLog = c.pins.capLog := (H [] 0 [] []).1.front.2.2.1
  obtain ⟨g0, -, -, -, -, -, -, -, -, hs, -⟩ := one [] 0 [] [] (by positivity)
  refine ⟨g0, ?_⟩
  generalize (verify X.O salt p Y [] digest com bitmap s).1 = r at one hs ⊢
  revert r
  as_aux_lemma =>
  intro r one hs v t claim
  have at' := fun ρ => (one (v bitmap) t.s t.clear ρ (hn ▸ hs)).2
  obtain ⟨ws, ld, c0, lc, lb', lcl, lsp, lc1, -, hop, hcl, hmsg, -⟩ := at' []
  obtain ⟨m1, m2, m3, m4⟩ := hmsg rfl
  have ld : digest.length = 7 := by simpa using ld
  have wc : ∀ a ∈ r.rest.1.clear, IsWord σ a := fun a ha => ws a (List.mem_append_right _ ha)
  have zo : vals φ σ r.slot = t.left.zo := by simp only [t, runOf, m1, leftOf, Option.getD_some]
  have zc : vals φ σ r.row = t.left.zc := by simp only [t, runOf, leftOf, m4]
  have mv : val φ σ r.value = t.left.Mv := by simp only [t, runOf, m1, leftOf, Option.getD_some]
  have m0 : Ran.started X sg (Fields.word c.tag) (c.first (v com) (v bitmap) (v digest) t) (t.cap 1) =
      ((Mach.init X sg (Fields.word p.tag)).absorbAll X (opening0 p (v []) (v com) (v bitmap)
        (Fields.word t.s) (v digest) t.clear t.spare)).digests X p.cap1 (t.cap 1) := by
    rw [Ran.started, htag, lc1, Nat.mul_div_cancel_left _ (by omega)]
    congr 2
    simp only [opening0, Ran.Class.first, hbefore, hpad, v, List.map_append,
      List.length_append, List.length_map, List.length_replicate, List.length_cons, List.length_nil,
      lc, lb', ld, show t.clear.length = 10272 from lcl]
    simp [Nat.add_assoc]
  refine ⟨fun a ha => ws a (List.mem_append_left _ (by simpa using ha)), hcl, ⟨m2, zo⟩, ⟨m3, zc⟩, mv,
    hn ▸ hs, (List.length_map _).trans (hn ▸ lb'), (List.length_map _).trans ld,
    (List.length_map _).trans (hcap ▸ lc), c0, hclear ▸ lcl, hspare ▸ lsp, ?_, hop,
    fun ρ Row _ wd e hmm he hold => ?_⟩
  · obtain ⟨a, e, h⟩ := (cap_sizes (H (v bitmap) t.s t.clear []).1).1
    exact ⟨a, e, h ▸ lc1⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, run⟩ := at' ρ
    rw [m0, ← hn]
    refine run (fun i hi => ?_) (head_s c _ _ _ ρ) (digest_head c _ _ ρ ((List.length_map _).symm.trans lcl) wc) ?_
      Row wd e he hold
    · show i ∈ c.indices (v bitmap) ↔ _
      rw [Ran.Class.indices, mem_filter, mem_range, getD_vk]
      exact and_iff_right hi
    · rw [m1]
      refine ⟨_, _, ⟨hn ▸ m2, fun _ _ => rfl⟩, ⟨m3, fun _ _ => rfl⟩, ?_⟩
      rw [mm_eq, ← zo, ← zc, ← mv] at hmm
      exact hmm.symm

end Forces

theorem inner_sound : InnerStmt := by
  intro R _ _ X φ lb σ P G p Y c Z salt rd each sm sl sb so Cz key lanes digest com bitmap T hE F A S W
  refine inner_of lanes digest com bitmap T ?_ hE A S W ⟨frontAOk T A, queryDrawsOk T F A, registryOk T,
    oracleOk T F A, openingsOk T F A, countedOk T F A, regionOk F A, stackOk A⟩
  rw [A.front.1, A.front.2.2.1]
  have h := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h <;> rw [h] <;> decide

theorem inner_forces : Joint.ForcesStmt := forces_of inner_sound

end Aggregate.Iop.Fidelity.Top.Mod

namespace Aggregate.Iop.Mod.Fidelity.Joint

theorem forces_all : ForcesStmt := Fidelity.Top.Mod.inner_forces

theorem follows_all : FollowsStmt := Fidelity.Top.Mod.inner_follows

end Aggregate.Iop.Mod.Fidelity.Joint
