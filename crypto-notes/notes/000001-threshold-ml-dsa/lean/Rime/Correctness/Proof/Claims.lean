import Rime.Correctness.Proof.Run
import Rime.Witness.Honest
import Rime.Correctness.Proof.Keygen
import Rime.Correctness.Proof.Steer
import Fips204.Proof.Streams
/-! # The claims on an answered attempt -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Common.Hop Shared.Games Rime.Model Rime.Masked
open Rime.Witness.Honest (Agreed)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept maskOf sampleInBall w1Encode take steerAt muAt
variable {ρ : Row} {W : World ρ.n} {τ : (z : Ora (Model.signer ρ W)) → z.Ans} {x : Input ρ W} {r : Result ρ W} {k : Fin ρ.K} {p : Steered}

/-- The signed sum of a party's pair masks under a label. -/
def masksAt (a : Held (Model.setting ρ W)) (S : SignerSet (Model.setting ρ W)) (lab : Dig) : Vec 5 Fq := ∑ j, if a.i < j then
  (if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0) else
  -(if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0)
theorem share_some {a : Held (Model.setting ρ W)} {S v lb c z} (h : eval (hand τ a) (share a.toShare S v lb k c) = some z) :
    z = modq ((v.nonce k).getD 0).1 + scale c ((ρ.L : Fq)⁻¹ • modq (shareOf a.E a.i S).1) + masksAt a S (τ (.s (.mask lb k))) := by
  have m (lab) : eval (hand τ a) (masks a.toShare S lab) = masksAt a S lab := by
    have (j : Fin ρ.n) : eval (hand τ a) (if j ∈ S.1.erase a.i then maskOf <$> call (Ask.pair j (.mask (pairNumber a.i j) lab)) else pure 0) =
        if j ∈ S.1.erase a.i then maskOf (W.prf.use (a.pairKeys j) (.mask (pairNumber a.i j) lab)) else 0 := by split <;> rfl
    simp only [masks, eval_bind, eval_each, this, eval_pure, masksAt]
  simp only [share, eval_bind] at h
  split at h
  · simp only [eval_bind, eval_pure, m] at h; exact (Option.some.inj h).symm
  · cases h
theorem masks_cancel {g E} {a : Fin ρ.n → Held (Model.setting ρ W)} (ag : Agreed g E a) (S lab) : ∑ j ∈ S.1, masksAt (a j) S lab = 0 := by
  simp only [masksAt, fun i => (ag.2 i).1]
  convert Witness.Honest.Meet.cancel S.1 (fun i j => maskOf (W.prf.use ((a i).pairKeys j)
    (.mask (pairNumber (G := Model.setting ρ W) i j) lab))) fun i j ne => by
      rw [(ag.2 i).2.2 j ne, pairNumber, pairNumber, min_comm, max_comm]
  all_goals first | exact (ag.2 _).1 | rfl

variable (x r k p) in
/-- What the claims need of an answered attempt. -/
structure Good : Prop where
  pick : p.toPick = pickOf x.φ (muAt x.φ x.g.pk (format x.ctx x.msg)) p.w1
  passes : admissible p.c
  logged : Logged x r k p.point
  sum : total x r k p = p.u + modq (∑ i ∈ x.S.1, (r.nonce i k).1) + scale p.c (modq x.s.1)
  opened : (r.steer k).1 = openedAt x (r.nonce · k)
  placed : ∃ j, p.u = shiftOf (cells x.g.A ρ.hidden (r.steer k).1).shift ∧ p.w1 = (cells x.g.A ρ.hidden (r.steer k).1).w1 j
theorem Closed.good (hρ : ρ ∈ allowed) (h : Closed x r) (an : Answered x r k) : ∃ p ∈ (r.steer k).2, Good x r k p := by
  obtain ⟨ssid, lb, sg⟩ := h.signed
  obtain ⟨i₀, m₀⟩ : x.S.1.Nonempty := card_pos.1 (by rw [x.S.2]; exact lt_of_lt_of_le two_pos (allowed_sizes ρ hρ).1.1)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_isSome_bind ((sg i₀ m₀).2.1 k ▸ an i₀ m₀))
  obtain ⟨j, e, ad, back⟩ := pick_facts hy
  have op : (r.steer k).1 = openedAt x (r.nonce · k) := congrArg Prod.fst (h.steer k)
  have mem {i n} (q : n ∈ (r.kept i).2 ++ (r.last i).2) : (i, n) ∈ r.log :=
    List.mem_flatMap.2 ⟨i, List.mem_finRange _, List.mem_map.2 ⟨n, q, rfl⟩⟩
  have all (i) (a : i ∈ x.S.1) : (i, .bind x.S ssid (format x.ctx x.msg)) ∈ r.log ∧ ∃ pts, (i, .answer ssid pts) ∈ r.log ∧
      (k.val, y.point) ∈ pts := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (an i a)
    exact ⟨mem (List.mem_append_left _ ((sg i a).1 ▸ List.mem_singleton.2 rfl)), _, mem (List.mem_append_right _
      ((sg i a).2.2 ▸ List.mem_singleton.2 rfl)), List.mem_filterMap.2 ⟨k, List.mem_finRange _, by rw [hz, hy]; rfl⟩⟩
  refine ⟨⟨y, _, _⟩, (congrArg Prod.snd (h.steer k)).trans ?_, e, ad,
    ⟨⟨x.S, ssid, k, ⟨i₀, _, (all i₀ m₀).1⟩, fun i a _ => (all i a).2⟩, ssid, all⟩, ?_, op, j, rfl, rfl⟩
  · rw [op] at hy back
    exact (congrArg (Option.bind · _) hy).trans (op ▸ back)
  · have each (i) (a : i ∈ x.S.1) : (r.z i k).getD 0 = modq (r.nonce i k).1 + scale y.c ((ρ.L : Fq)⁻¹ •
        modq (shareOf (x.a i).E i x.S).1) + masksAt (x.a i) x.S (x.τ (.s (.mask lb k))) := by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (an i a)
      have e := ((sg i a).2.1 k).symm.trans hz
      rw [hy, Option.bind_some] at e
      have := share_some e
      have n : (x.v i).nonce k = some (r.nonce i k) := h.nonce i a k
      rw [hz, Option.getD_some, this, (x.agreed.2 i).1, n, Option.getD_some]
    rw [total, sum_congr rfl each, sum_add_distrib, sum_add_distrib, masks_cancel x.agreed, add_zero, ← modq_sum, ← scale_sum,
      Witness.Honest.Meet.shares hρ x.S x.E (fun i => (x.a i).E) fun i => (x.agreed.2 i).2.1, add_assoc,
      Input.s, Prod.fst_sum]
theorem cut_answered (h : Answered x (cut x r) k) : ∀ i ∈ x.S.1, (cut x r).z i k = r.z i k := fun i a => by
  have := h i a
  simp only [cut] at this ⊢
  split_ifs at this ⊢
  exacts [rfl, nomatch this]
theorem closed (h : Gives x false (.ok r)) : Closed x r := by
  rcases whole_upto _ h with ⟨_, e, -⟩ | ⟨_, e, c⟩ <;> cases e
  exact c
theorem ended {first} (h : Gives x first (.ok r)) : ∃ r', Closed x r' ∧ (r = r' ∨ r = cut x r') := by
  cases first
  · exact ⟨r, closed h, .inl rfl⟩
  · obtain ⟨_ | r', a, e⟩ := gives_first.1 h <;> cases e
    exact ⟨r', closed a, .inr rfl⟩
theorem good : Attempts Good := by
  intro ρ hρ W x first r h k an
  obtain ⟨r', c, rfl | rfl⟩ := ended h
  · exact c.good hρ an
  have e := cut_answered an
  obtain ⟨p, m, g⟩ := c.good hρ fun i a => e i a ▸ an i a
  refine ⟨p, m, g.pick, g.passes, g.logged, Eq.trans ?_ g.sum, g.opened, g.placed⟩
  exact congrArg (p.u + ·) (sum_congr rfl fun i a => by rw [e i a])
theorem Attempts.of {P : ∀ {ρ : Row} {W : World ρ.n}, Input ρ W → Result ρ W → Fin ρ.K → Steered → Prop}
    (h : ∀ {ρ : Row} {W : World ρ.n} {x : Input ρ W} {r k p}, ρ ∈ allowed → Good x r k p → P x r k p) : Attempts P :=
  fun ρ hρ W x first r e k an => (good ρ hρ W x first r e k an).imp fun _ g => ⟨g.1, h hρ g.2⟩

theorem key_eq (x : Input ρ W) : x.g.key = Common.image x.g.A x.s := by
  rw [Group.key, Input.s, image_sum]; exact sum_congr rfl fun C _ => x.agreed.1 C
theorem Good.seen_eq (g : Good x r k p) : seen x r k p = meant x r k p := by
  have key : x.g.key = x.g.A.app (modq x.s.1) + modq x.s.2 := key_eq x
  have up : scaleUp x.g.pk.t1 = x.g.A.app (modq x.s.1) + modq x.s.2 - modq (low x.g.key) :=
    eq_sub_of_add_eq ((scaleUp_high_add_low x.g.key).trans key)
  rw [seen, meant, g.sum, app_add, app_add, app_scale, modq_sum, app_sum, up, scale_sub, scale_add]
  abel
theorem Good.combined_eq (g : Good x r k p) : (combined x r k p).isSome ↔ Fits (total x r k p) p.w1 (meant x r k p) := by
  rw [← g.seen_eq, combined, combine_eq]
  change (if Fits _ _ (seen x r k p) then _ else _ : Option Sig).isSome ↔ _
  split <;> simp [*]
theorem Good.valid (g : Good x r k p) {σ} (h : combined x r k p = some σ) : Strong.sigDecode (bytes σ) = some σ ∧
    eval x.τ (accepts hash 55 x.g.pk (format x.ctx x.msg) σ) = True ∧ Reads x x.g.pk (format x.ctx x.msg) (bytes σ) (some p.point) ∧ σ.ct.length = 48 ∧
    size (centred σ.z) < 524288 - 196 ∧ weight σ.h ≤ 55 ∧ sampleInBall (x.φ σ.ct) = p.c := by
  obtain ⟨e₁, e₂, z, w1, n⟩ := combine_some h
  have f (y) : eval x.τ (hash y) = x.φ y := rfl
  have pt : p.point = muAt x.φ x.g.pk (format x.ctx x.msg) ++ w1Encode p.w1 := congrArg Pick.point g.pick
  have ct : σ.ct = take 48 (x.φ p.point) := by rw [e₁, pt]; exact congrArg Pick.ctilde g.pick
  have c : sampleInBall (x.φ σ.ct) = p.c := by rw [ct, pt]; exact (congrArg Pick.c g.pick).symm
  have l : σ.ct.length = 48 := ct ▸ length_take48 _
  obtain ⟨len, d⟩ := decode_bytes l (e₂ ▸ z) n
  have d := (strong_decode len d).trans (congrArg some (toSig_polys σ))
  have nr : NoDraw (recompute (hash (ρ := ρ) (W := W)) x.g.pk (format x.ctx x.msg) σ) :=
    noDraw_bind (nd_digest (fun _ => noDraw_call _) _ _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  have re : eval x.τ (recompute hash x.g.pk (format x.ctx x.msg) σ) = (muAt x.φ x.g.pk (format x.ctx x.msg), p.w1, p.c) := by
    simp only [recompute, eval_bind, eval_pure, eval_digest f, f, c, e₂]
    exact congrArg (fun w => (_, w, _)) w1
  have ve : eval x.τ (verify hash x.g.pk (format x.ctx x.msg) σ) = True := by
    simp only [verify, eval_bind, re, eval_pure, f, ← pt, ← ct]
    exact eq_true ⟨e₂ ▸ z, trivial⟩
  refine ⟨d, by simp only [accepts, eval_bind, ve, eval_pure, n, and_self], ?_, l, e₂ ▸ z, n, c⟩
  rw [Reads, pointOf, d, Option.elim_some, fixed_eval _ (by
    exact noDraw_bind (noDraw_bind nr fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) fun _ => noDraw_bind nr fun _ => trivial)]
  simp only [eval_bind, ve, re, eval_pure, if_true, pt]
theorem nd_accepts {Z : Type} {V : Z → Type} {H : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (H y)) (ω k m σ) : NoDraw (accepts H ω k m σ) :=
  noDraw_bind (noDraw_bind (noDraw_bind (nd_digest h _ _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ =>
    noDraw_bind (h _) fun _ => trivial) fun _ => trivial

theorem stopped {first w} (h : Gives x first (.error w)) : Why x w := by
  have one (h : Gives x false (.error w)) : Why x w := by
    rcases whole_upto _ h with ⟨_, e, u⟩ | ⟨_, e, -⟩ <;> cases e
    exact u
  cases first
  · exact one h
  · obtain ⟨_ | _, a, e⟩ := gives_first.1 h <;> cases e
    exact one a
theorem keys : Keys := fun _ hρ _ _ p seed => ⟨watch_eq hρ p seed, stops_true hρ p seed, fun _ => keygen_sub⟩
theorem nonce_eq (i k) : (x.v i).nonce k = x.nonce i k := by rw [vals_label, (x.agreed.2 i).1]; rfl
theorem unpicked {k} : Unpicked x k ↔ pickAt x (openedAt x fun i => ((x.v i).nonce k).getD 0) = none := by
  have h (y) : eval x.τ (hash y) = x.φ y := rfl
  rw [Unpicked, fixed_eval _ (noDraw_bind (nd_digest (fun _ => noDraw_call _) _ _) fun _ => nd_steer (fun _ => noDraw_call _) _ _ _ _ _),
    eval_bind, eval_digest h, eval_steer h]
  simp only [← nonce_eq]
  exact ⟨fun e => (PMF.mem_support_pure_iff _ _).1 (e ▸ (PMF.mem_support_pure_iff _ _).2 rfl), fun e => congrArg PMF.pure e⟩
theorem void_only (v : ∃ i ∈ x.S.1, ∃ k, x.nonce i k = none) {first o} (g : Gives x first o) : o = .error .commit := by
  obtain ⟨i, a, k, e⟩ := v
  have all : Upto x.τ (· = .commit) (whole x false) fun _ => False := by
    refine upto_bind (P := fun _ => False) ?_ fun _ h => h.elim
    refine upto_bind (upto_ask (Q := fun j _ => ∀ k, ((x.v j).nonce k).isSome) fun j b o u =>
      (commit_may (x.offered j b) u).imp (fun u => ⟨u.1, rfl⟩) fun ⟨_, e₁, e₂⟩ => ⟨_, e₁, e₂.1⟩) fun o h => ?_
    have := h i a k
    rw [nonce_eq, e] at this
    exact nomatch this
  have one (o) (g : Gives x false o) : o = .error .commit := by
    rcases all o g with ⟨w, rfl, rfl⟩ | ⟨_, -, u⟩
    exacts [rfl, u.elim]
  cases first
  · exact one o g
  · obtain ⟨o', g', rfl⟩ := gives_first.1 g
    rw [one o' g']; rfl
theorem ended_why {first} (h : Gives x first (.ok r)) : (∀ i ∈ x.S.1, ∀ k, (x.nonce i k).isSome) ∧ ∃ k, ¬ Unpicked x k := by
  refine ⟨fun i a k => Option.isSome_iff_ne_none.2 fun e => (nomatch void_only ⟨i, a, k, e⟩ h), ?_⟩
  obtain ⟨r', c, -⟩ := ended h
  obtain ⟨k, e⟩ := c.picked
  refine ⟨k, fun u => ?_⟩
  have q : (openedAt x fun i => ((x.v i).nonce k).getD 0) = openedAt x (r'.nonce · k) :=
    congrArg (openSum _) (sum_congr rfl fun i a => by simp only [c.nonce i a k, Option.getD_some])
  have := unpicked.1 u
  rw [q] at this
  rw [c.steer k] at e
  simp only [this] at e
  cases e
theorem stops : Stops := fun _ _ _ x first => by
  obtain ⟨o, run⟩ := (fixed x.τ (whole x first).run).support_nonempty
  refine ⟨stopped, ⟨fun h => ?_, fun v => void_only v run ▸ run⟩, ⟨fun h => ⟨fun i a k => ?_, fun k => unpicked.2 (stopped h k)⟩,
    fun ⟨s, u⟩ => ?_⟩, fun _ => ended_why⟩
  · obtain ⟨i, a, k, e⟩ := stopped h
    exact ⟨i, a, k, nonce_eq i k ▸ e⟩
  · exact Option.isSome_iff_ne_none.2 fun e => nomatch void_only ⟨i, a, k, e⟩ h
  rcases o with (_ | _ | _) | r
  · obtain ⟨i, a, k, e⟩ := stopped run
    have := s i a k
    rw [← nonce_eq, e] at this
    cases this
  exacts [run, (stopped run).elim, let ⟨k, n⟩ := (ended_why run).2; (n (u k)).elim]
theorem next : Next := ⟨fun _ _ _ _ _ _ e => offer_may (may_step.1 e), fun _ _ _ _ _ _ h => by
  obtain ⟨r', c, rfl | rfl⟩ := ended h <;> exact c.last⟩
theorem identity : Identity := Attempts.of fun _ g => ⟨key_eq _, g.sum, g.seen_eq⟩
theorem steers : Steers := Attempts.of fun {ρ W x r k p} hρ g => by
  obtain ⟨j, u, w1⟩ := g.placed
  have c : #x.S.1 = ρ.t := x.S.2
  refine ⟨?_, fun i => ?_, le_trans (card_le_card fun i m => ?_) (flips_card x.g.A ρ.hidden (r.steer k).1 j)⟩
  · rw [g.opened, openedAt, ← c]
    exact opened_near _ (card_pos.1 (by have := (allowed_sizes ρ hρ).1.1; omega)) _
  · have := cells_gap x.g.A ρ.hidden (r.steer k).1 j i
    rw [u, w1]; split_ifs at this <;> omega
  · have := cells_gap x.g.A ρ.hidden (r.steer k).1 j i
    have m := (mem_filter.1 m).2
    rw [u, w1] at m
    exact mem_filter.2 ⟨mem_univ _, fun z => by rw [if_pos z] at this; omega⟩
theorem valid : Valid := Attempts.of fun _ g => ⟨g.logged, fun _ h => let v := g.valid h
  ⟨v.1, by rw [fixed_eval _ (nd_accepts (fun _ => noDraw_call _) _ _ _ _), v.2.1], v.2.2.1⟩⟩
theorem Good.standard (g : Good x r k p) {σ} (h : combined x r k p = some σ) : Passes x (bytes σ) := fun F b ⟨f, B, hB, hA⟩ => by
  obtain ⟨-, acc, -, l, z, n, c⟩ := g.valid h
  have φ : x.φ = F.out := funext f
  have ad := g.passes
  unfold admissible at ad
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ad
  suffices all : ∀ b : Fips204.Bound, 256 ≤ b.ball → B ∈ Fips204.expandA Fips204.ml65 F b (List.ofFn x.g.rho) →
      Fips204.verify Fips204.ml65 F b x.g.pk.encode x.msg (bytes σ) x.ctx = some (some true) by
    intro v
    by_cases hb : 256 ≤ b.ball
    · exact .inl (all b hb hB)
    cases e : v with
    | none => exact .inr ⟨by omega, rfl⟩
    | some y => exact .inl (((Fips204.monotone Fips204.ml65 F x.g.pk.encode x.msg (bytes σ) x.ctx []).2.2.1 b { b with ball := 256 }
        ⟨by show b.ball ≤ 256; omega, le_rfl, le_rfl, le_rfl⟩ y e).symm.trans (all _ le_rfl hB))
  intro b hb hB
  refine verify_bytes F b x.g.pk x.ctx x.msg σ x.short hb hB (hA.symm.trans x.matrix.symm) l z n (by rw [← φ, c]; exact ad.1.2) ?_
  rw [fixed_eval _ (nd_accepts (fun _ => noDraw_call _) _ _ _ _), ← acc, ← φ]
  rfl
theorem standard : Standard := Attempts.of fun _ g _ h => g.standard h
theorem stands : Stands := by
  intro ρ W x
  unfold Standing
  generalize x.g.rho = seed
  let B : Vector (Vector Fips204.Rq 5) 6 := .ofFn fun r => .ofFn fun s => Fips204.ntt (.ofFn (x.τ (.a seed) r s))
  let v (y : Bytes) (t : ℕ) : ℕ := (B[Fin.ofNat 6 (y.getD 33 0)][Fin.ofNat 5 (y.getD 32 0)][Fin.ofNat 256 t]).val
  refine ⟨⟨fun y i => x.τ (.f y) (.ofNat 256 i), fun y i => .ofNat 256 (v y (i / 3) / 256 ^ (i % 3))⟩, ⟨256, 0, 256, 0⟩, rfl,
    fun y => funext fun i => congrArg _ (Fin.ext (Nat.mod_eq_of_lt i.2).symm), B,
    (Fips204.every_eq_some _ _).2 fun r => (Fips204.every_eq_some _ _).2 fun s => ?_, ?_⟩
  · generalize hy : List.ofFn seed ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1 = y
    have e (t : ℕ) : v y t = (B[r][s][Fin.ofNat 256 t]).val := by
      have a : Fin.ofNat 6 (y.getD 33 0) = r := by
        rw [← hy]; exact Fin.ext (by have : r.val < 6 := r.2; simp [Fips204.integerToBytes, List.getD_eq_getElem?_getD]; omega)
      have b : Fin.ofNat 5 (y.getD 32 0) = s := by
        rw [← hy]; exact Fin.ext (by have : s.val < 5 := s.2; simp [Fips204.integerToBytes, List.getD_eq_getElem?_getD]; omega)
      simp only [v, a, b]
    have one (t : ℕ) : Fips204.coeffFromThreeBytes (.ofNat 256 (v y (3 * t / 3) / 256 ^ (3 * t % 3)))
        (.ofNat 256 (v y ((3 * t + 1) / 3) / 256 ^ ((3 * t + 1) % 3))) (.ofNat 256 (v y ((3 * t + 2) / 3) / 256 ^ ((3 * t + 2) % 3))) =
        some B[r][s][Fin.ofNat 256 t] := by
      rw [show 3 * t / 3 = t by omega, show (3 * t + 1) / 3 = t by omega, show (3 * t + 2) / 3 = t by omega, show 3 * t % 3 = 0 by omega,
        show (3 * t + 1) % 3 = 1 by omega, show (3 * t + 2) % 3 = 2 by omega, e]
      generalize B[r][s][Fin.ofNat 256 t] = a
      have l : a.val < 8380417 := ZMod.val_lt a
      simp only [Fips204.coeffFromThreeBytes, Fin.val_ofNat]
      rw [if_neg (show ¬ _ > 127 by omega), show 2 ^ 16 * (a.val / 256 ^ 2 % 256) + 2 ^ 8 * (a.val / 256 ^ 1 % 256) + a.val / 256 ^ 0 % 256 = a.val by
        omega, if_pos l, ZMod.natCast_zmod_val]
    simp only [Fips204.rejNTTPoly, one, List.filterMap_eq_map', Fips204.first256]
    rw [if_pos (by simp)]
    refine congrArg some (Vector.ext fun i hi => ?_)
    simp [List.getD_eq_getElem?_getD, Fin.ofNat, Nat.mod_eq_of_lt hi]
  · funext r s k
    simp only [Fips204.toMat, B, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
attribute [local irreducible] each in
theorem carried : Carried := by
  intro ρ hρ W w F
  have nd (z : Ora (Model.signer ρ W)) : NoDraw ((both (code w)).text z) := noDraw_via (by cases z <;> exact fun _ => trivial) fun
    | .a _ => by rw [Wide.bytes, Wide.expandA]; exact noDraw_each fun _ => noDraw_each fun _ => noDraw_map _ (noDraw_call _)
    | .o _ => fun _ => trivial
  refine ⟨fun z => eval (functions w F) ((both (code w)).text z), fun α p => fixed_via (fun z => fixed_eval _ (nd z)) p, ?_⟩
  intro x e b hb full
  unfold Standing
  generalize x.g.rho = seed at full ⊢
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 full
  refine ⟨fun y => e ▸ funext fun i => ?_, B, hB, e ▸ funext fun r => funext fun s => ?_⟩
  · have l : 0 + i.val < (code w).L := by
      have := i.2
      have : 1 ≤ bits ρ.t * (ρ.K + 4) := Nat.mul_pos (Nat.size_pos.2 (by have := allowed_sizes ρ hρ; omega)) (by omega)
      show _ < 100 + _ + _ + 192 * bits ρ.t * (ρ.K + 4)
      rw [mul_assoc]; omega
    exact (dif_pos l).trans (congrArg (F.H y) (Nat.zero_add _))
  · have m : eval (functions w F) ((both (code w)).text (.a seed)) r s = Wide.intt (Wide.rej (Fips204.Streams.cut F
        (List.ofFn seed ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1))) := by
      show eval (functions w F) (Wide.expandA Wide.shake seed >>= pure) r s = _
      simp only [eval_bind, eval_pure, Wide.expandA, eval_each]; rfl
    have h := Fips204.expandA_keeps (p := Fips204.ml65) (X := F) (List.ofFn seed) b ⟨b.ball, b.bounded, 448, b.tries⟩
      ⟨le_rfl, le_rfl, hb, le_rfl⟩ B hB
    have u := (Fips204.every_eq_some _ _).1 ((Fips204.every_eq_some _ _).1 h r) s
    have t := Fips204.Streams.tie F (List.ofFn seed ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1) b.ball b.bounded b.tries
    refine m.trans ?_
    by_cases f : 256 ≤ (ExpandA.taken (Fips204.Streams.cut F (List.ofFn seed ++ Fips204.integerToBytes s 1 ++ Fips204.integerToBytes r 1))).length
    · obtain ⟨v, hv, k⟩ := t.1 f
      obtain rfl : v = B[r][s] := Option.some.inj (hv.symm.trans u)
      exact funext fun j => (k j).2.symm
    · exact absurd ((t.2 (by omega)).symm.trans u) nofun
theorem change_total (an : Answered x r k) {i} (a : i ∈ x.S.1) (δ) : total x (change r i k δ) k p = total x r k p + δ := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (an i a)
  rw [total, total, add_assoc, ← add_sum_erase _ _ a, ← add_sum_erase _ _ a, add_right_comm (Option.getD _ _)]
  simp only [change, update_self, e, Option.map_some, Option.getD_some]
  exact congrArg (fun s => p.u + (z + δ + s)) (sum_congr rfl fun j b => by rw [update_of_ne (mem_erase.1 b).1])
theorem change_seen (an : Answered x r k) {i} (a : i ∈ x.S.1) (δ) : seen x (change r i k δ) k p = seen x r k p + x.g.A.app δ := by
  rw [seen, seen, change_total an a, app_add, add_sub_right_comm]
theorem changes : Attempts fun x r k p => ∀ i ∈ x.S.1, ∀ δ, seen x (change r i k δ) k p = meant x r k p ↔ x.g.A.app δ = 0 :=
  fun ρ hρ W x first r e k an => (good ρ hρ W x first r e k an).imp fun _ g => ⟨g.1, fun i a δ => by
    rw [change_seen an a, g.2.seen_eq, add_eq_left]⟩
theorem exactly : Exactly := Attempts.of fun _ g => g.combined_eq
theorem signs : Signs := by
  intro ρ hρ W x first r h
  have g := good ρ hρ W x first r h
  refine ⟨?_, fun y hy => ?_⟩
  · rw [signature, List.findSome?_isSome_iff]
    refine exists_congr fun k => ?_
    rw [and_iff_right (List.mem_finRange k)]
    split
    · next an =>
      obtain ⟨p, m, g⟩ := g k an
      rw [and_iff_right an, show (r.steer k).2 = some p from m, Option.bind_some, Option.isSome_map, g.combined_eq]
      simp
    · next an => exact iff_of_false nofun fun u => an u.1
  · obtain ⟨k, -, e⟩ := List.exists_of_findSome?_eq_some hy
    split at e
    · next an =>
      obtain ⟨p, m, g⟩ := g k an
      rw [show (r.steer k).2 = some p from m, Option.bind_some] at e
      obtain ⟨σ, c, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨g.standard c, k, _, (g.valid c).2.2.1, g.logged⟩
    · cases e
end Rime.Correctness
