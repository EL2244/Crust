import Aggregate.Circuit.Proof.Fidelity.VerifierCount
import Aggregate.Circuit.Proof.Fidelity.VerifierFront
import Aggregate.Circuit.Proof.Fidelity.VerifierQuery
import Aggregate.Circuit.Proof.Fidelity.WalkPlays
import Aggregate.Unregistered.Proof.Fidelity.InnerAux
open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Inner Aggregate.Iop.Inner.Any

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Inner hiding Parts Rm itemLen itemsA nItems packA packB pinnedClasses frontA
open Aggregate.Iop.Inner.Any (Rm itemLen itemsA nItems packA packB pinnedClasses any6 any8 any10)
open Aggregate.Iop.InnerGame hiding half openingQ trees
open Aggregate.Iop.InnerGame.Any (half openingQ trees)
open Aggregate.Circuit.Unregistered.Gm (claimK)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Any.Class} {Z : Digested}

theorem ItemsAre.append {a b : Both R} {lo n t} (ha : ItemsAre σ p a lo t)
    (hn : a.length = n) (hb : ItemsAre σ p b (lo + n) t) : ItemsAre σ p (a ++ b) lo t := by
  subst hn
  intro i hi
  by_cases h : i < a.length
  · rw [List.getD_append _ _ _ _ h]; exact ha i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← add_assoc]
    exact hb j (by simpa using hi)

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
    (h0 : p.lw0 = (132 + np p.n) / 2) (h1 : p.lw1 = (128 + np p.n) / 2)
    (hl : w.length = p.lw0 + p.lw1) (hw : ∀ a ∈ w, IsWord σ a)
    (hr : ∀ i, wd r i = (w.map (vk σ)).getD i 0) :
    Words σ (halvesOf p w).1 ((132 + np p.n) / 2) (half wd p.n 0 r) ∧
      Words σ (halvesOf p w).2 ((132 + np p.n) / 2) (half wd p.n 1 r) := by
  have ev_at : ∀ i < w.length, ev σ (w.getD i []) = algebraMap K R (wd r i) := fun i hi => by
    rw [hr, getD_vk, List.getD_eq_getElem _ _ hi]; exact hw _ (List.getElem_mem hi)
  have he : np p.n % 2 = 0 := by unfold np; omega
  refine ⟨⟨by simp [halvesOf]; omega, fun i hi => ?_⟩, by simp [halvesOf, resize]; omega, fun i hi => ?_⟩
  · rw [half, if_pos (by simp; omega)]
    simp only [halvesOf, if_true, Nat.zero_add]
    rw [← ev_at i (by omega)]
    simp [List.getD_eq_getElem?_getD, show i < p.lw0 by omega]
  · by_cases hi' : i < p.lw1
    · rw [half, if_pos (by simp; omega)]
      simp only [halvesOf, one_ne_zero, if_false]
      rw [← h0, ← ev_at (p.lw0 + i) (by omega)]
      simp [resize, List.getD_eq_getElem?_getD, show i < p.lw0 by omega,
        List.getElem?_append_left (show i < (w.drop p.lw0).length by simp; omega)]
    · rw [half, if_neg (by simp; omega), map_zero]
      simp only [halvesOf, resize, List.getD_eq_getElem?_getD, List.getElem?_take]
      rw [if_pos (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      split_ifs <;> simp

theorem cap_sizes (A : Agree p c Z) :
    (∃ tr ∈ (Ran.Any.sizes Z)[1]?, p.cap1 = 2 ^ tr.1) ∧ (∃ tr ∈ (Ran.Any.sizes Z)[2]?, p.cap2 = 2 ^ tr.1) ∧
      ∃ tr ∈ (Ran.Any.sizes Z)[3]?, p.cap3 = 2 ^ tr.1 := by
  have tr := A.trees.2.2.2.2
  obtain ⟨a0, a1, a2, a3, rest, e⟩ : ∃ a0 a1 a2 a3 rest, Ran.Any.sizes Z = a0 :: a1 :: a2 :: a3 :: rest :=
    ⟨_, _, _, _, _, rfl⟩
  rw [e] at tr ⊢
  simp only [List.take, List.map, List.cons.injEq] at tr
  exact ⟨⟨a1, rfl, tr.2.1.symm⟩, ⟨a2, rfl, tr.2.2.1.symm⟩, a3, rfl, tr.2.2.2.1.symm⟩

theorem Agree.front_eq (A : Agree p c Z) : Z.front =
    ⟨p.n, p.queries, p.capLog, p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound⟩ := by
  obtain ⟨a, b, c, -⟩ := A.front
  obtain ⟨d, e, f, g, h, i⟩ := A.nonces
  rw [Digested.front, a, b, c, d, e, f, g, h, i]

theorem frontAOk (T : Tied X φ lb) (A : Agree p c Z) : FrontAOk X σ p Z := by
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
  refine ⟨Any.packA p.n (nine (w ++ ws) 0) (fun i : Fin p.n => nine (w ++ ws) (i + 1)) v₁ x₁ s v₂ x₂, ?_,
    by simp [t3, a2, s3, b2, Any.itemsA, -List.length_flatten]; omega, ?_⟩
  · show Runs X (Inner.Any.frontA Z.front) _ _ _ _
    rw [A.front_eq, stepsA, List.append_assoc, List.append_assoc]
    refine Runs.ground N hg (ws := w ++ ws) (squeezes_append w2 t2) ?_ (a1 _ _ _ _ _ (s1.bind ?_))
    · simp [w1, t1, List.sum_flatten]; omega
    · simpa using b1 _ (fun v phi => ret (Any.packA p.n (nine (w ++ ws) 0)
        (fun i : Fin p.n => nine (w ++ ws) (i + 1)) v₁ x₁ s v phi)) [] _ _ (.ret _ _)
  · refine ((((ItemsAre.append (n := 1) ?_ rfl ?_).append (n := 1 + p.n) (by simp [t3, -List.length_flatten]; omega) ?_).append
      (n := 1 + p.n + 257) (by simp [t3, a2, -List.length_flatten]; omega) ?_).append (n := 1 + p.n + 257 + 4 * p.n)
      (by simp [t3, a2, s3, -List.length_flatten]; omega) ?_)
    · intro i hi
      obtain rfl : i = 0 := by simpa using hi
      refine Item.fits (y := (x, x)) (f := fun _ i => w.getD i 0) ⟨w3, w3⟩ (by simp [Any.itemLen]) fun π i hi => ?_
      show point (nine (w ++ ws) 0) i = _
      rw [point_nine _ _ hi, mul_zero, zero_add, List.getD_append _ _ _ _ (by omega)]
    · intro i hi
      rw [t3] at hi
      refine (t4 i hi).fits (by rw [Any.itemLen, if_pos (by omega)]) fun π j hj => ?_
      rw [Any.packA, if_neg (by omega), if_pos (by omega), show 0 + 1 + i - 1 = i by omega]
      rw [show point (fun i : Fin p.n => nine (w ++ ws) (i + 1)) i = nine (w ++ ws) (i + 1) from dif_pos hi,
        point_nine _ _ hj, show 9 * (i + 1) + j = 9 + (9 * i + j) by ring, getD_shift w1]
    · intro i hi
      rw [a2] at hi
      refine (a3 i hi).fits ?_ fun π j _ => ?_
      · unfold Any.itemLen; split_ifs <;> omega
      · rw [Any.packA, if_neg (by omega), if_neg (by omega)]
        by_cases h : i = 256
        · rw [if_neg (by omega), if_pos (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg h, show 0 + (1 + p.n) + i - (p.n + 1) = i by omega]
    · intro i hi
      rw [s3] at hi
      have e : 0 + (1 + p.n + 257) + i - (p.n + 258) = i := by omega
      refine (s4 i hi).fits ?_ fun π j _ => ?_
      · rw [Any.itemLen, if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
      · rw [Any.packA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), e]
    · intro i hi
      rw [b2] at hi
      refine (b3 i hi).fits ?_ fun π j _ => ?_
      · unfold Any.itemLen; split_ifs <;> omega
      · rw [Any.packA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        by_cases h : i = 11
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
    have e : 5 * p.n + 271 + p.queries + i - (5 * p.n + 271 + p.queries) = i := by omega
    refine (s4 i hi).fits ?_ fun π j _ => ?_
    · unfold Any.itemLen; rw [e]; split_ifs <;> omega
    · rw [Any.packB, if_neg (by unfold Any.itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), e, show 6 + p.n - 1 = p.n + 5 by omega]
  · intro i hi
    rw [f2] at hi
    refine (f3 i hi).fits ?_ fun π j _ => ?_
    · unfold Any.itemLen; split_ifs <;> omega
    · rw [Any.packB, if_neg (by unfold Any.itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      congr 1; omega

theorem pinned_queries (F : Z.Fits) (A : Agree p c Z) :
    (p.queries, p.capLog) ∈ [(20, 4), (25, 4), (34, 5)] := by
  rw [A.front.2.1, A.front.2.2.1]
  have := F.pin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  rcases this with h | h | h <;> rw [h] <;> simp [any6, any8, any10]

theorem family_places (F : Z.Fits) (A : Agree p c Z) :
    ((families p).map (2 ^ ·)).sum = p.queries ∧ ∀ i < (families p).length,
      (((families p).map (2 ^ ·)).take i).sum =
        p.queries / 2 ^ ((families p).getD i 0 + 1) * 2 ^ ((families p).getD i 0 + 1) := by
  have := pinned_queries F A
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
  unfold families
  rcases this with h | h | h <;> rw [h.1, h.2] <;> decide

theorem queryDrawsOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : QueryDrawsOk X σ p := by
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

theorem follows_frontA (N : Named X φ) (A : Agree p c Z) : Follows Z.parts.frontA (stepsA X p) := by
  show Follows (Inner.Any.frontA Z.front) _
  rw [A.front_eq, stepsA, List.append_assoc, List.append_assoc]
  refine Follows.ground N ?_ fun d => follows_round N fun _ _ => Follows.bind ?_ fun s => ?_
  · refine (((lawU_wordVec 9).pair ((lawU_wordVec 9).pi p.n)).cast (by simp [List.sum_flatten]; omega)).congr
      fun ws _ => Prod.ext (funext fun w => ?_) (funext fun i => funext fun w => ?_)
    · simp [nine, wordVec, List.getD_eq_getElem?_getD]
    · simp [nine, wordVec, List.getD_eq_getElem?_getD, mul_add, add_comm]
  · simpa using follows_rounds N p.gSlot 3 2 (List.range p.n) 0
  · exact (follows_round N (ss := []) fun _ _ => .ret _).congr rfl (List.append_nil _)

theorem inner_follows : InnerFollowsStmt := by
  intro R _ _ X φ lb p c Z sm sb so Row _ wd T _ A hm hb ho
  have N := T.named
  have hs (o : E4) : Follows (sampled Z.pins.g₁ o) (stepsS X φ (p.logMsg + 6 + (p.kappa - 1))) := by
    rw [A.oracles.2.1, A.oracles.2.2.1]
    exact .drawE (N.lawU_vec _) fun _ => .msgE fun _ => .ret _
  have hq := follows_queries (p := p) N
  have hr := follows_registry (p := p) N
  rw [A.front.2.1, A.front.2.2.1, A.nonces.2.2.2.2.1] at hq
  rw [A.front.1, A.nonces.2.2.2.2.2] at hr
  have e : innerSteps X φ p sm sb so = (stepsS X φ (Z.pins.n + 17) ++ stepsA X p) ++ (.cap 2 p.cap2 ::
      (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++ (stepsQ X p ++ (stepsR X p ++ (.cap 3 p.cap3 ::
      (stepsS X φ (p.logMsg + 6 + (p.kappa - 1)) ++ ((sm ++ (.more 4 :: .more 4 :: sb)) ++
        (so ++ [.skip [.boundary]])))))))) := by
    simp [innerSteps, A.front.1]
  rw [e]
  exact Follows.after (.drawE (N.lawU_vec _) fun _ => .msgE fun _ => (follows_frontA N A).map _) fun _ =>
    .cap _ ((hs 0).after fun _ => hq.after fun _ => .read fun _ => (hr _).after fun _ =>
      .cap _ ((hs 1).after fun _ => Follows.after ((hm _).bind fun _ => .more 4 (.more 4
        ((hb _ _ _).map _))) fun _ => followsQ_last (ho _ _ _) _))

theorem oracleOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : OracleOk X φ σ p Z := by
  intro o ho n
  have H := (rows_force K R X σ).1
  have hk : 1 ≤ Z.pins.g₁.kappa := by
    have := F.ok.sizes; have := F.sizes.2.2.2.2; omega
  obtain ⟨-, hm, hκ, -⟩ := A.oracles
  refine monoT (bindT (H.readDigests n) fun cap => bindT (t_chals H _) fun pt =>
    bindT (t_readE H) fun v => pureT _) ?_
  rintro h1 m _ _ ⟨cap, _, ⟨hl, hw, rfl⟩, pt, m₂, ⟨hp, hd⟩, v, m₃, hr, rfl, rfl⟩
  rw [hm, hκ] at hp ⊢
  set g := Z.pins.g₁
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
      simp [pv, Tree.ofList, List.getD_eq_getElem?_getD]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← ho']
      simp [show i - (pt.length - (g.logMsg + 6)) = 0 by omega]
  · simp [pv, Tree.ofList, List.getD_eq_getElem?_getD, hi]
  · simp [sample, pv, Tree.ofList, List.getD_eq_getElem?_getD, hi]

theorem fits_queries (F : Z.Fits) (A : Agree p c Z) : p.capLog ≤ 13 ∧
    ((families p).map (2 ^ ·)).sum = p.queries ∧ p.lw0 + p.lw1 = 130 + np Z.pins.n := by
  obtain ⟨h1, h2, h3, -, h4, h5, -⟩ := A.front
  have := F.pin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rw [families, h4, h5, h1, h2, h3]
  rcases this with h | h | h <;> rw [h] <;> decide

theorem sizes_zero (Z : Digested) : (Ran.Any.sizes Z)[0]? = some (Z.pins.capLog,
    List.replicate ((22 - Z.pins.capLog) % 2) 1 ++ List.replicate ((22 - Z.pins.capLog) / 2) 2,
    130 + np Z.pins.n) := by
  simp only [Ran.Any.sizes, trees, List.cons_append, List.map_cons, List.getElem?_cons_zero]

theorem openingsOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : OpeningsOk X σ p c Z := by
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
    have l2 : (opened σ o).row.length = 130 + np Z.pins.n := (List.length_map _).trans (o2.trans hlw)
    unfold Ran.Any.Opens
    refine ⟨l1, l2, ?_⟩
    dsimp only
    rw [tr, entries_com hcom, ← t1, ← T.word _ t4, Ran.Any.Class.doms, if_pos rfl, ← t2, ← t3,
      List.reverse_append, List.reverse_replicate, List.reverse_replicate, ← hc, ← hst]
    exact op
  · have := forall₂_getD all (i := q) (by rw [all.length_eq]; omega) 0 o
    rw [List.getD_eq_getElem?_getD (l := rs.flatten), Option.mem_def.1 ho, Option.getD_some] at this
    exact this.1

theorem countedOk (T : Tied X φ lb) (F : Z.Fits) (A : Agree p c Z) : CountedOk X σ p := by
  intro cnt
  have L := T.laws
  have hn : p.n ≤ 10 := by
    have := F.pin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rw [A.front.1]
    rcases this with h | h | h <;> rw [h] <;> decide
  refine spec_scope ?_
  refine (spec_seq _ (fun _ _ => True) _ fun _ _ => spec_hintK.mono fun _ _ _ => trivial).bind fun b => ?_
  refine (spec_allBits b).bind fun _ => (spec_combK _ _).bind fun t => (spec_eqK _ _).bind fun _ => Spec.pure ?_
  rintro - he ⟨-, hc⟩ h01 hl
  have hl : b.length = p.n + 1 := by simpa using hl.length_eq.symm
  obtain ⟨s, hs, hsp, hw⟩ := exists_spells L b h01
  rw [hl] at hs hsp hw
  have hs' : s < 2 ^ 64 := hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hh : Holds X σ cnt s := ⟨hs', by
    rw [← he, hc, comb_eq L, hw (by omega), hl]
    exact sum_congr rfl fun i hi => by simp [List.getD_eq_getElem?_getD, mem_range.1 hi]⟩
  simp only [T.num_vk hh]
  exact ⟨hs, hh, hsp⟩

theorem region_one (F : Z.Fits) (A : Agree p c Z) (t : Items K) (π : Fin 2) (its : List (List (Lc R)))
    (hw : ∀ i < Z.M.n + 1 + Z.M.nItems, Words σ (its.getD i []) (Z.M.itemLen i) (Z.M.itemWord t π i))
    (hf : regionFits p its = true) : IsRegion σ Z t π (region p its) := by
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
      rw [z, zero_add, hz, List.map_map, Any.Rm.clearWord, List.map_nil, List.sum_nil, add_zero, map_sum]
      refine Eq.trans (show _ = ∑ i ∈ range N, _ from rfl) (sum_congr rfl fun i hi => ?_)
      have := hw i (mem_range.1 hi)
      simp only [Function.comp, Covers, this.1]
      show _ = algebraMap K R (if Z.M.clearAt i ≤ j ∧ j < Z.M.clearAt i + Z.M.itemLen i then
        Z.M.itemWord t π i (j - Z.M.clearAt i) else 0)
      split_ifs with h
      · exact this.2 _ (by omega)
      · simp
    · rw [Any.Rm.clearWord, List.map_nil, List.sum_nil, add_zero]
      refine sum_eq_zero fun i hi => if_neg fun h => ?_
      have : Z.M.clearAt i + Z.M.itemLen i ≤ p.clearEnd := fit i (mem_range.1 hi)
      have h2 : j < Z.M.clearAt i + Z.M.itemLen i := h.2
      omega
  · rw [hz, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab j h1 h2 => ?_
    have := ((F.ok.places.1 b (by simpa using hb)).2.1 a hab)
    simp only [Covers, (hw a (by simpa using ha)).1, (hw b (by simpa using hb)).1] at h1 h2
    omega

theorem regionOk (F : Z.Fits) (A : Agree p c Z) : RegionOk (R := R) σ p Z := by
  intro sb b t _ hs hb hi f0 f1
  have hn : Z.M.n = p.n := F.sizes.2.1.trans A.front.1.symm
  have hI : Z.M.nItems = Any.nItems p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.items.1
  have hL : Z.M.len = Any.itemLen p.n p.queries := by
    rw [A.front.1, A.front.2.1]; exact F.items.2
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
        rw [Any.Rm.itemLen, if_pos (by omega)]
        refine ⟨rfl, fun w hw => ?_⟩
        rw [Any.Rm.itemWord, if_pos (by omega), hn]
        have := hs.2 (p.n - i) (by omega)
        interval_cases w
        · simpa [evs, apply_ite] using this
        all_goals simp
      rw [e]; exact ⟨w 0, w 1⟩
    · have e : ∀ π, Z.M.itemWord t π i = t π (0 + (i - (p.n + 1))) := fun π => by
        funext w; rw [Any.Rm.itemWord, if_neg (by omega), hn, zero_add]
      rw [List.getD_append_right _ _ _ _ (by omega), hl, e, e, Any.Rm.itemLen, if_neg (by omega), hL, hn,
        ← zero_add (i - (p.n + 1))]
      simpa using hi (i - (p.n + 1)) (by omega)
  refine ⟨region_one F A t 0 _ (fun i h => ?_) f0, region_one F A t 1 _ (fun i h => ?_) f1⟩
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.fst) ▸ (key i h).1
  · exact (List.getD_map (n := i) (sItems sb ++ b) ([], []) Prod.snd) ▸ (key i h).2

end Aggregate.Iop.Fidelity.Top.Any
