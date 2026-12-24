import Aggregate.Circuit.Proof.Fidelity.VerifierItems
open Aggregate.Iop.Inner

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {lb : R → ℕ → R} {p : Top.Pins} {c : Ran.Class} {Z : Statement}

theorem Agree.front_eq (A : Agree p c Z) : Z.front =
    ⟨p.n, p.queries, p.capLog, p.gW, p.gR, p.gSlot, p.gPhi, p.gReg, p.gRound⟩ := by
  obtain ⟨a, b, c, -⟩ := A.front
  obtain ⟨d, e, f, g, h, i⟩ := A.nonces
  rw [Statement.front, a, b, c, d, e, f, g, h, i]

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
  refine ⟨packA p.n (nine (w ++ ws) 0) (fun i : Fin p.n => nine (w ++ ws) (i + 1)) v₁ x₁ s v₂ x₂, ?_,
    by simp [t3, a2, s3, b2, itemsA, -List.length_flatten]; omega, ?_⟩
  · show Runs X (Inner.frontA Z.front) _ _ _ _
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
      refine Item.fits (y := (x, x)) (f := fun _ i => w.getD i 0) ⟨w3, w3⟩ (by simp [itemLen]) fun π i hi => ?_
      show point (nine (w ++ ws) 0) i = _
      rw [point_nine _ _ hi, mul_zero, zero_add, List.getD_append _ _ _ _ (by omega)]
    · intro i hi
      rw [t3] at hi
      refine (t4 i hi).fits (by rw [itemLen, if_pos (by omega)]) fun π j hj => ?_
      rw [packA, if_neg (by omega), if_pos (by omega), show 0 + 1 + i - 1 = i by omega]
      rw [show point (fun i : Fin p.n => nine (w ++ ws) (i + 1)) i = nine (w ++ ws) (i + 1) from dif_pos hi,
        point_nine _ _ hj, show 9 * (i + 1) + j = 9 + (9 * i + j) by ring, getD_shift w1]
    · intro i hi
      rw [a2] at hi
      refine (a3 i hi).fits ?_ fun π j _ => ?_
      · unfold itemLen; split_ifs <;> omega
      · rw [packA, if_neg (by omega), if_neg (by omega)]
        by_cases h : i = 256
        · rw [if_neg (by omega), if_pos (by omega), if_pos h]
        · rw [if_pos (by omega), if_neg h, show 0 + (1 + p.n) + i - (p.n + 1) = i by omega]
    · intro i hi
      rw [s3] at hi
      have e : 0 + (1 + p.n + 257) + i - (p.n + 258) = i := by omega
      refine (s4 i hi).fits ?_ fun π j _ => ?_
      · rw [itemLen, if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
      · rw [packA, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega), e]
    · intro i hi
      rw [b2] at hi
      refine (b3 i hi).fits ?_ fun π j _ => ?_
      · unfold itemLen; split_ifs <;> omega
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
    · unfold itemLen; rw [e]; split_ifs <;> omega
    · rw [packB, if_neg (by unfold itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), e, show 6 + p.n - 1 = p.n + 5 by omega]
  · intro i hi
    rw [f2] at hi
    refine (f3 i hi).fits ?_ fun π j _ => ?_
    · unfold itemLen; split_ifs <;> omega
    · rw [packB, if_neg (by unfold itemsA; omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      congr 1; omega

theorem word_thread {ι} {l : List ι} {m m'} {r : List (Lc R)}
    (h : Thread (fun _ m a m' => IsWord σ a ∧ Mach.squeeze X m 1 = some ([vk σ a], m')) l m r m') :
    r.length = l.length ∧ (∀ a ∈ r, IsWord σ a) ∧
      squeezes X (List.replicate r.length 1) m = some (r.map (vk σ), m') := by
  refine ⟨h.length, ?_⟩
  induction h with
  | nil => exact ⟨by simp, rfl⟩
  | cons h _ ih => exact ⟨by simpa [h.1] using ih.1, squeezes_cons h.2 ih.2⟩

theorem family_thread {l : List ℕ} {m m'} {r : List (List (Lc R))}
    (h : Thread (fun f m (r : List (Lc R)) m' => r.length = 2 ^ f ∧ (∀ a ∈ r, IsWord σ a) ∧
      squeezes X (List.replicate r.length 1) m = some (r.map (vk σ), m')) l m r m') :
    r.map List.length = l.map (2 ^ ·) ∧ (∀ a ∈ r.flatten, IsWord σ a) ∧
      squeezes X (List.replicate r.flatten.length 1) m = some (r.flatten.map (vk σ), m') := by
  induction h with
  | nil => exact ⟨rfl, by simp, rfl⟩
  | cons h _ ih =>
    refine ⟨by simp [h.1, ih.1], ?_, ?_⟩
    · simpa only [List.flatten_cons, List.mem_append, or_imp, forall_and] using ⟨h.2.1, ih.2.1⟩
    · rw [List.flatten_cons, List.length_append, List.replicate_add, List.map_append]
      exact squeezes_append h.2.2 ih.2.2

theorem flatten_getD {α} (d : α) : ∀ (w : List (List α)) (i j : ℕ), j < (w.getD i []).length →
    w.flatten.getD (((w.map List.length).take i).sum + j) d = (w.getD i []).getD j d
  | [], _, _, h => by simp at h
  | a :: w, 0, j, h => by simpa using List.getD_append _ _ _ _ h
  | a :: w, i + 1, j, h => by
    rw [List.map_cons, List.take_succ_cons, List.sum_cons, List.flatten_cons, add_assoc, getD_shift rfl]
    exact flatten_getD d w i j h

theorem pinned_queries (F : Z.Fits) (A : Agree p c Z) :
    (p.queries, p.capLog) ∈ [(25, 4), (34, 5), (50, 5)] := by
  rw [A.front.2.1, A.front.2.2.1]
  have := F.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  rcases this with h | h | h <;> rw [h] <;> simp [pins8, pins10, pins12]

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

theorem lawU_nine : LawU 9 (nine · 0) := lawU_wordVec 9

theorem follows_round (N : Named X φ) {S : Type} {g a b ss} {k : Read K a b → (Fin 9 → K) → Prot S}
    (h : ∀ v x, Follows (k v x) ss) :
    Follows (.send _ fun v => ground g _ (k v)) (roundS X g a b ++ ss) :=
  .msg _ _ fun v => Follows.ground N lawU_nine (h v)

theorem follows_rounds (N : Named X φ) {ι} (g a b : ℕ) (l : List ι) (s : Inner.Rounds K) :
    Follows (roundsTree g a b l.length s) (l.flatMap fun _ => roundS X g a b) := by
  induction l generalizing s with
  | nil => exact .ret _
  | cons i l ih => exact follows_round N fun _ _ => ih _

theorem follows_frontA (N : Named X φ) (A : Agree p c Z) : Follows Z.parts.frontA (stepsA X p) := by
  show Follows (Inner.frontA Z.front) _
  rw [A.front_eq, stepsA, List.append_assoc, List.append_assoc]
  refine Follows.ground N ?_ fun d => follows_round N fun _ _ => Follows.bind ?_ fun s => ?_
  · refine (((lawU_wordVec 9).pair ((lawU_wordVec 9).pi p.n)).cast (by simp [List.sum_flatten]; omega)).congr
      fun ws _ => Prod.ext (funext fun w => ?_) (funext fun i => funext fun w => ?_)
    · simp [nine, wordVec, List.getD_eq_getElem?_getD]
    · simp [nine, wordVec, List.getD_eq_getElem?_getD, mul_add, add_comm]
  · simpa using follows_rounds N p.gSlot 3 2 (List.range p.n) 0
  · exact (follows_round N (ss := []) fun _ _ => .ret _).congr rfl (List.append_nil _)

theorem top_bits {t f : ℕ} (h : t.testBit f) : t / 2 ^ (f + 1) * 2 ^ (f + 1) + 2 ^ f = t / 2 ^ f * 2 ^ f := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  generalize t / 2 ^ f = u at h
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
  rw [show (2 * v + 1) / 2 = v by omega]; ring

theorem query_bit {t cl : ℕ} (q : Query t cl) : t.testBit q.1 ∧ (q.2 : ℕ) < 2 ^ (q.1 : ℕ) := by
  have := q.2.2
  by_cases h : t.testBit q.1
  · exact ⟨h, by simpa [h] using this⟩
  · simp [h] at this

theorem query_lt {t cl : ℕ} (q : Query t cl) : t / 2 ^ (q.1.val + 1) * 2 ^ (q.1.val + 1) + q.2 < t := by
  have := top_bits (query_bit q).1
  have := (query_bit q).2
  have := Nat.div_mul_le_self t (2 ^ q.1.val)
  omega

theorem query_inj {t cl : ℕ} : Function.Injective fun q : Query t cl => (⟨_, query_lt q⟩ : Fin t) := by
  have key : ∀ q q' : Query t cl, q.1.val < q'.1.val →
      t / 2 ^ (q'.1.val + 1) * 2 ^ (q'.1.val + 1) + q'.2 < t / 2 ^ (q.1.val + 1) * 2 ^ (q.1.val + 1) := by
    intro q q' h
    have h1 := top_bits (query_bit q').1
    have h2 := (query_bit q').2
    obtain ⟨u, hu⟩ : 2 ^ (q.1.val + 1) ∣ t / 2 ^ q'.1.val * 2 ^ q'.1.val :=
      (pow_dvd_pow 2 h).mul_left _
    have h3 := Nat.div_mul_le_self t (2 ^ q'.1.val)
    have h4 : u ≤ t / 2 ^ (q.1.val + 1) :=
      (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm, ← hu]; exact h3)
    have h5 := Nat.mul_le_mul_right (2 ^ (q.1.val + 1)) h4
    rw [mul_comm u, ← hu] at h5
    omega
  intro q q' h
  have h := congrArg Fin.val h
  dsimp only at h
  rcases lt_trichotomy q.1.val q'.1.val with g | g | g
  · have := key q q' g; omega
  · obtain ⟨f, y⟩ := q
    obtain ⟨f', y'⟩ := q'
    obtain rfl : f = f' := Fin.ext g
    exact congrArg _ (Fin.ext (by dsimp only at h; omega))
  · have := key q' q g; omega

theorem follows_queries (N : Named X φ) :
    Follows (ground p.gReg ((Query p.queries p.capLog → Fin (2 ^ 64)) × (Fin 9 → K)) ret) (stepsQ X p) := by
  have h := ((N.lawU_nums p.queries).comp (keeps_restrict (query_inj (cl := p.capLog)))).pair lawU_nine
  have h' : LawU (List.replicate p.queries 1 ++ [7, 2]).sum fun ws : List K =>
      ((fun q : Query p.queries p.capLog => num X (ws.getD (p.queries / 2 ^ (q.1.val + 1) *
        2 ^ (q.1.val + 1) + q.2) 0)), nine (ws.drop p.queries) 0) := by
    refine (h.cast (by simp)).congr fun ws _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (query_lt _)]
  have := Follows.ground N (g := p.gReg) (ss := []) (k := ret) h' fun _ => .ret _
  rw [List.append_nil] at this
  exact this

theorem follows_registry (N : Named X φ) (F : Inner.Rounds K → Read K 2 2 → Items K) :
    Follows ((roundsTree p.gRound 2 2 (p.n + 6) 0).bind fun s => send (Read K 2 2) fun fu => ret (F s fu))
      (stepsR X p) :=
  Follows.bind (by simpa using follows_rounds N p.gRound 2 2 (List.range (p.n + 6)) 0) fun _ =>
    .msg _ _ fun _ => .ret _

theorem followsQ_last {Row S : Type} {q : Iop Row S} {ss : List (Step K)} (h : FollowsQ q ss) (ops) :
    FollowsQ q (ss ++ [.skip ops]) := by
  induction h with
  | refuse => exact .refuse _
  | ret s => exact .skip _ (.ret s)
  | skip o _ ih => exact .skip o ih
  | more n _ ih => exact .more n ih
  | msg o dec _ ih => exact .msg o dec ih
  | cap n _ ih => exact .cap n ih
  | draw a b dec hl _ ih => exact .draw a b dec hl ih
  | read _ ih => exact .read ih

theorem inner_follows : InnerFollowsStmt := by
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

end Aggregate.Iop.Fidelity.Top
