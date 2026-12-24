import Refine.Nunatak.Proof.JoinedLink.Wired
import Nunatak.Whole.Bound.Proof.Top
import Nunatak.Engine.Keygen.Main
/-! # A test on the result of the second stage, one pair at a time -/
noncomputable section
namespace Refine.Nunatak.Joined.Pairs
open Classical Finset Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine
open _root_.Nunatak.Whole hiding leaves_mono leaves_bind isRead
open _root_.Nunatak.Whole.Bytes (Both wired)
open _root_.Nunatak.Whole.Bound (paired BindCall BindReply pairAt Wins onPair front Kept Unkept through through_passes front_through
  front_length front_serve front_clear onPair_one serve_congr_inv serve_clear via_idle isGuarded isRead guard_idle guard_unread
  others_unkept wins_pair)
open _root_.Nunatak.Engine.Keygen.Bind (wireOn draws)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Engine.Keygen.FieldQ} {κ : Engine.Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} [EarlyRule] (c : Party)
  (D : Engine.Keygen.Wire.Code G L') (nm : Engine.Keygen.Str64 → Bytes → Engine.Keygen.Str64)
  (Mac : Engine.Keygen.Str32 → Bytes → Engine.Keygen.Wire.Tag)
  (prf : PairKey → Engine.Keygen.Name → Both L L' × Engine.Keygen.KRec G) (expandA : Rho → Mat) (dg : Engine.Keygen.Bind.Digest G κ)
  (k : ℕ) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (φ : α → Prop)
/-- The test under the front or above it. -/
theorem spot_front (p : Nunatak.Key → BothProg (paired G κ L c) F M (.plain H expandA) α) (s u)
    (h : Unkept c (pairAt c k) (s, u)) :
    Prod.fst <$> (Prod.fst <$> (spot c e e' Fw H expandA C φ k p).serve (front c D nm Mac prf expandA dg k) s).serve
        (Bytes.realRuns c D nm Mac prf expandA) u =
      Prod.fst <$> (spot (X := wired G κ L L') c e e' Fw H expandA C φ 0 fun pk =>
        Prod.fst <$> (p pk).serve (beside (front c D nm Mac prf expandA dg k)) s).serve (Bytes.realRuns c D nm Mac prf expandA) u := by
  by_cases both : pairAt c k (c + 1) < s.1.length ∧ pairAt c k (c + 2) < s.1.length
  · have all : ∀ i, pairAt c k i < s.1.length := fun i => by
      by_cases x : i = c + 1
      · exact x ▸ both.1
      · have := both.2
        simp only [pairAt, Engine.Keygen.Bind.pair, if_neg x, if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)] at this ⊢
        exact this
    have keep (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) :
        Leaves (fun r => ∀ i, pairAt c k i < r.2.1.length) (front c D nm Mac prf expandA dg k x s) :=
      Whole.leaves_mono (front_length c D nm Mac prf expandA dg k x s) fun r hr i => by have := hs i; omega
    rw [serve_congr_inv (front_through c D nm Mac prf expandA dg k) keep _ all,
      spot_passes c e e' Fw H expandA C φ (through_passes c D nm Mac prf expandA dg k)]
    congr 3
    funext pk
    congr 1
    refine (serve_congr_inv (Inv := fun s : Kept G κ L L' => ∀ i, pairAt c k i < s.1.length) ?_ ?_ _ all).symm
    · rintro (x | x) s hs
      · simp only [beside, front_through c D nm Mac prf expandA dg k x s hs]
      · rfl
    · rintro (x | x) s hs
      exacts [leaves_via (keep x s hs) _, fun _ => hs]
  obtain ⟨s, z⟩ := s
  have none (i) (l : ¬ pairAt c k i < s.length) : Engine.Keygen.Bind.shareOf c u 0 i = none := by
    unfold Engine.Keygen.Bind.shareOf
    split
    · rfl
    rcases x : u[0]? with _ | r
    exacts [rfl, h.2 i (not_lt.1 l) r x]
  have e₂ (i) : ((wired G κ L L').share 0 i).serve (Bytes.realRuns c D nm Mac prf expandA) u =
      pure (Engine.Keygen.Bind.shareOf c u 0 i, u) := by
    simp only [Bytes.askRun, serve_call]; rfl
  have e₁ (i) : (((paired G κ L c).share k i).serve (front c D nm Mac prf expandA dg k) (s, z)).serve
      (Bytes.realRuns c D nm Mac prf expandA) u = pure ((Engine.Keygen.Bind.shareOf c u 0 i, s, z), u) := by
    rw [front_serve]
    simp only [Nunatak.Whole.Bound.ask, serve_call, Engine.Keygen.Bind.others, true_and]
    split
    · rfl
    next l =>
    rw [none i l, Engine.Keygen.Bind.host_eq]
    simp only [Engine.Keygen.Bind.hostOn, Engine.Keygen.Bind.shareOf,
      List.getElem?_eq_none (show (s.map _).length ≤ _ by simpa using l), Option.bind_none, ite_self, via_pure, map_pure, serve_pure]
  simp only [spot, serve_seq, map_bind, e₁, e₂, pure_bind]
  rcases x₁ : Engine.Keygen.Bind.shareOf c u 0 (c + 1) with _ | v₁ <;> rcases x₂ : Engine.Keygen.Bind.shareOf c u 0 (c + 2) with _ | v₂
  iterate 3 rfl
  exact absurd ⟨by_contra fun l => by simp [none _ l] at x₁, by_contra fun l => by simp [none _ l] at x₂⟩ both

variable (B : Forger (paired G κ L c) F M (.plain H expandA))
  (p : B.σ → Nunatak.Key → BothProg (paired G κ L c) F M (.plain H expandA) α)
/-- The first stage, and the test on the pair that it names. -/
def marked : Engine.Keygen.Bind.Adversary G κ (Raw L) (ℕ × Prop) :=
  B.one >>= fun r => (r.1.1, ·) <$> spot c e e' Fw H expandA C φ r.1.1 fun pk => closed r.1.1 (p r.1.2 pk)
/-- The second stage over the front for pair k. -/
def under (y : (onPair c D nm Mac prf expandA dg k B).σ) (pk : Nunatak.Key) :
    BothProg (wired G κ L L') F M (.plain H expandA) α :=
  Prod.fst <$> (closed y.1.1 (p y.1.2 pk)).serve (beside (front c D nm Mac prf expandA dg k)) y.2
omit [EarlyRule] in
theorem closed_under (j y pk) : closed j (under c D nm Mac prf expandA dg k H B p y pk) = under c D nm Mac prf expandA dg k H B p y pk := by
  have h : (closed y.1.1 (p y.1.2 pk)).Calls (Sum.elim isRead fun _ => false) 0 :=
    closed_calls (X := paired G κ L c) (o := fun _ => false) (o₁ := isRead) _ guard_unread (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
  refine via_idle (o := Sum.elim isGuarded fun _ => false) ?_ (serve_clear ?_ h _).map
  · rintro (x | x) hx
    · exact (congrArg (Prog.via _) (guard_idle _ _ hx)).trans (via_call ..)
    · rfl
  · rintro (x | x) s hx
    exacts [calls_inl (front_clear c D nm Mac prf expandA dg k x s hx), (Prog.Calls.call_zero rfl 0).map]
theorem pair_spot : Engine.Keygen.Wire.realPr D nm Mac prf c expandA (Engine.Keygen.Bind.onePair c D nm Mac prf expandA dg (pairAt c k)
      ((fun y => y.1 = k ∧ y.2) <$> marked c expandA e e' Fw H C φ B p)) ≤
    Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {0} (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p)) := by
  have rhs : Prod.fst <$> (spotted c e e' Fw H expandA C φ {0} (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p)).serve (Bytes.realRuns c D nm Mac prf expandA) [] =
      (B.one.serve (Engine.Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k))
        ([], fun _ => none)).serve (wireOn c D nm Mac prf expandA fun _ => draws) [] >>= fun r => Prod.fst <$>
          (restAt c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p) {0}
            ((if r.1.1.1.1 = k then 0 else 1, r.1.1.1, r.1.2), [])).serve (Bytes.realRuns c D nm Mac prf expandA) r.2 := by
    have one := (congrArg (Prog.serve (Bytes.realRuns c D nm Mac prf expandA) · []) (onPair_one c D nm Mac prf expandA dg k H B)).trans
      ((serve_map ..).trans (congrArg _ (front_serve c D nm Mac prf expandA dg k ..)))
    exact (spotted_serve c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B) _ {0}
      (Bytes.realRuns c D nm Mac prf expandA) []).trans ((congrArg (· >>= _) one).trans (bind_map_left ..))
  rw [Engine.Keygen.Bind.wire_realPr_eq, Bytes.realPr, rhs]
  refine Prog.Below.pr ?_ _
  rw [Engine.Keygen.Bind.onePair, serve_map, Functor.map_map]
  refine (Prog.Below.map _ (B := fun r => r.1.1) fun _ h => h.1).trans ?_
  rw [marked, map_bind, serve_seq, serve_seq, map_bind]
  have inv : Leaves (fun r => Unkept c (pairAt c k) (r.1.2, r.2)) ((B.one.serve
      (Engine.Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k)) ([], fun _ => none)).serve
      (wireOn c D nm Mac prf expandA fun _ => draws) []) := by
    rw [serve_serve_pair]
    exact leaves_map _ (leaves_serve (others_unkept c D nm Mac prf expandA dg _) _ ⟨fun _ => rfl, fun _ _ _ h => by cases h⟩)
  refine below_leaves inv fun r hr => ?_
  by_cases x : r.1.1.1.1 = k
  · rw [restAt, if_pos ⟨if_pos x, nofun⟩, if_pos x]
    have two := funext (closed_under c D nm Mac prf expandA dg k H B p 0 (r.1.1.1, r.1.2))
    dsimp only at two ⊢
    rw [two]
    unfold under
    rw [← spot_front c D nm Mac prf expandA dg k e e' Fw H C φ _ _ _ hr, ← front_serve, x]
    simp only [serve_map, Functor.map_map]
    exact Prog.Below.map _ fun _ h => h.2
  · refine (below_of_leaves.2 ?_).trans (false_below _)
    simp only [serve_map, Functor.map_map]
    exact leaves_map _ (leaves_all (fun _ h => x h.1) _)
/-- The test passes only on a pair whose runs both started in the first stage. -/
theorem marked_first {n₁ : ℕ} (hn : B.first.Calls Engine.Keygen.Bind.isStart n₁) : Leaves (fun y => y.1.2 → y.1.1 < n₁ ^ 2)
    ((marked c expandA e e' Fw H C φ B p).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) := by
  have h1 : B.one.Calls Engine.Keygen.Bind.isStart n₁ := by
    rw [← one_mul n₁]
    exact hn.serve (fun x _ => by rw [one_mul]; exact (Nunatak.Whole.Bound.guarded_paired c _ (fun _ => False) x).map) _
  rw [marked, serve_seq]
  refine Nunatak.Whole.leaves_bind (Engine.Keygen.Bind.play_length c D nm Mac prf expandA dg _ h1) ?_
  rintro ⟨⟨⟨k, x⟩, opened⟩, s⟩ l
  dsimp only at l ⊢
  rw [serve_map]
  refine leaves_map _ ?_
  have read (i) : ((paired G κ L c).share k i).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s =
      pure (Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k i) i, s) := by
    simp only [Nunatak.Whole.Bound.ask, serve_call]; rfl
  have kept {j v} (h : Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k j) j = some v) : pairAt c k j < s.length := by
    by_contra z
    simp [Engine.Keygen.Bind.shareOf, List.getElem?_eq_none (not_lt.1 z)] at h
  simp only [spot, serve_seq, read, pure_bind]
  rcases x₁ : Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k (c + 1)) (c + 1) with _ | v₁ <;>
    rcases x₂ : Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c k (c + 2)) (c + 2) with _ | v₂
  iterate 3 exact fun h => h.elim
  refine leaves_all (fun _ _ => ?_) _
  have a := kept x₁
  have b := kept x₂
  simp only [pairAt, Engine.Keygen.Bind.pair, if_true, if_neg ((by decide : ∀ c : Party, c + 2 ≠ c + 1) c)] at a b
  rw [← Nat.pair_unpair k]
  exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left (by omega) 2)
/-- The test on a pair that counts, from the test on each pair over links that are bound to their run. -/
theorem marked_pairs (J : Set ℕ) {n₁ n : ℕ} (h₁ : B.first.Calls Engine.Keygen.Bind.isStart n₁) (hn : (marked c expandA e e' Fw H C φ B p).Calls Engine.Keygen.Bind.isStart n) :
    Engine.Keygen.Bind.chance c D nm Mac prf expandA dg (fun y N => Wins c y N ∧ y.1 ∈ J) (marked c expandA e e' Fw H C φ B p) ≤
      ∑ k ∈ Nunatak.Whole.Bound.pairs J n₁, Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {0}
        (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p)) +
      (Engine.Keygen.Bind.chance c D nm Mac prf expandA dg (fun _ => Engine.Keygen.Bind.Collides) (marked c expandA e e' Fw H C φ B p) +
        n ^ 2 / 2 ^ 255) := by
  have bd := Engine.Keygen.bindBinds G κ _ L' D nm Mac prf expandA c dg _ _ n
    (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))
  let q := (marked c expandA e e' Fw H C φ B p).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Engine.Keygen.Bind.Runs G κ (Raw L) L') : Prop :=
    (y.1.1 = k ∧ y.1.2) ∧ Engine.Keygen.Bind.Clean c (y.2.map (·.note)) (pairAt c k)
  have a := Env.pr_le_add_of_imp (Env.random Engine.Keygen.Call.law) q (A := fun y => Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J)
    (B := fun y => ∃ k ∈ Nunatak.Whole.Bound.pairs J n₁, A k y) (C := fun y => Engine.Keygen.Bind.Unbound c (y.2.map (·.note))) fun y hy h => by
      refine (Classical.em _).elim .inr fun nu => .inl ?_
      obtain ⟨g, cl⟩ := wins_pair c
        (Engine.Keygen.Bind.law_leaves _ (Engine.Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) y hy) h.1 nu
      exact ⟨_, mem_filter.2 ⟨mem_range.2 (Engine.Keygen.Bind.law_leaves _
        (marked_first c D nm Mac prf expandA dg e e' Fw H C φ B p h₁) y hy g), h.2⟩, ⟨rfl, g⟩, cl⟩
  have b := (Engine.Keygen.Bind.pr_exists_le (Env.random Engine.Keygen.Call.law) q (Nunatak.Whole.Bound.pairs J n₁) A).trans (sum_le_sum fun k _ =>
    le_of_eq_of_le (by rw [← Engine.Keygen.bindOnePair, Engine.Keygen.Bind.chance_eq, serve_map, Functor.map_map])
      (pair_spot c D nm Mac prf expandA dg k e e' Fw H C φ B p))
  rw [Engine.Keygen.Bind.chance_eq] at bd
  rw [Engine.Keygen.Bind.chance_eq]
  exact a.trans (add_le_add b bd)
theorem marked_calls {o : BindCall G κ L → Bool} {m : ℕ} (h₁ : ∀ k i, o (.inr (.share k i)) = false)
    (h₂ : ∀ k i p x, o (.inr (.batch k i p x)) = false) (h₃ : ∀ k i, o (.inr (.link k i)) = false)
    (h : ∀ pk, ((B.first.via fun y => call (R := Two (paired G κ L c).RO (BatchReply F M (.plain H expandA))) (.inl y)) >>=
      fun b => p b.2 pk).Calls (Sum.elim o fun _ => false) m) : (marked c expandA e e' Fw H C φ B p).Calls o m :=
  first_calls (Nunatak.Whole.Bound.guarded_paired c o) (ι := Nunatak.Key) B.first [] (f := fun i b => p b.2 i)
    (fun b _ hb => (spot_calls c e e' Fw H expandA C φ (X := paired G κ L c) ⟨fun _ _ => .call_zero (h₁ ..) 0,
      fun _ _ _ _ => .call_zero (h₂ ..) 0, fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩ b.1.1 fun pk =>
        closed_calls _ (Nunatak.Whole.Bound.guarded_paired c o _) (hb pk)).map) h
omit B p in
/-- The test on one run, from the byte game with random bytes. -/
theorem spot_single (kg : Engine.Keygen.Wire.Realizes) (hG : 2 ^ 16 < Fintype.card G.E)
    (B : Forger (wired G κ L L') F M (.plain H expandA))
    (p : B.σ → Nunatak.Key → BothProg (wired G κ L L') F M (.plain H expandA) α) (j : ℕ) {d q : ℕ}
    (h₁ : Stages expandA H B p Bytes.isDeliver d) (h₂ : Stages expandA H B p Bytes.isHash q) :
    Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {j} B p) ≤
      Bytes.keygenLoss c D nm Mac prf expandA (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j) d q +
        Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ B p prf (Bytes.front c D nm Mac prf expandA j) j ([], [])) := by
  refine (spot_one c D nm Mac prf expandA e e' Fw H C φ B p j).trans ?_
  have hA := spotRun_calls c D nm Mac prf expandA e e' Fw H C φ B p j h₁ h₂
  have h1 := kg G κ _ L' D nm Mac prf expandA c (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j) 1 d (q + 300 * d) hG
    (hA.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h))
    (hA.2.1.of_le (by rintro (_ | _ | _ | _ | _ | _) h <;> exact h)) hA.2.2
  have h2 : Engine.Keygen.idealPr prf c expandA (Engine.Keygen.Wire.toLink D nm Mac prf c
      (spotRun c D nm Mac prf expandA e e' Fw H C φ B p j)) ≤ Env.closed.Pr (sample (keyLaw expandA) >>=
        guessed c e e' Fw H expandA C φ B p prf (Bytes.front c D nm Mac prf expandA j) j ([], [])) := by
    refine le_of_eq_of_le (congrArg _ ?_) (spotted_le c e e' Fw H expandA C φ B p prf (Bytes.front_is c D nm Mac prf expandA j)
      Bytes.raw_law ([], []))
    rw [Engine.Keygen.Wire.toLink, spotRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    rfl
  have h4 := (abs_le.1 h1).2
  rw [Finset.sum_range_one, show q + 300 * d + d = q + 301 * d by omega] at h4
  simp only [Bytes.keygenLoss]
  linarith

end Refine.Nunatak.Joined.Pairs
