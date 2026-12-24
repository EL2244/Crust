import Refine.Nunatak.Proof.JoinedBound.LinkPair
import Nunatak.Whole.Late.Proof.Real
/-! # A test on the result of the second stage, one pair at a time, for the forger that waits for the pair to meet -/
noncomputable section
namespace Refine.Nunatak.Joined.Late
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine
open _root_.Nunatak.Whole hiding isRead
open _root_.Nunatak.Whole.Bytes (Both wired)
open _root_.Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open _root_.Nunatak.Whole.Late hiding realRest sideRest real_below planted_below realRest_plant sideRest_plant side_le pair_le
open _root_.Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low Left Right Near Broken Clean Collides Clash)
open Refine.Nunatak.Joined.Pairs (marked)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Engine.Keygen.FieldQ} {κ : Engine.Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Engine.Keygen.Wire.Code G L') (nm : Engine.Keygen.Str64 → Bytes → Engine.Keygen.Str64)
  (Mac : Engine.Keygen.Str32 → Bytes → Engine.Keygen.Wire.Tag)
  (prf : PairKey → Engine.Keygen.Name → Both L L' × Engine.Keygen.KRec G) (expandA : Rho → Mat) (dg : Engine.Keygen.Bind.Digest G κ)
  (k : ℕ)
section Tail
variable {W : World} (B : Forger (paired G κ L c) F M W) (t : B.σ → Engine.Keygen.Bind.Adversary G κ (Raw L) Prop)
/-- The tail over the real instances, if the named pair has met. -/
def realRest (new : Instances G κ L L' → OProg G κ (Draws κ)) (y : ((ℕ × B.σ) × List ℕ) × Instances G κ L L') : OProg G κ Prop :=
  if y.1.1.1 = k ∧ Met c (pairAt c k) (y.2.map (·.note)) ∧ ∀ i ≠ c, pairAt c k i < y.2.length then
    (fun z => z.1 ∧ Clean c (z.2.map (·.note)) (pairAt c k)) <$> (t y.1.1.2).serve
      (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg new) y.2
  else pure False
/-- The same over the byte game. -/
def sideRest (new : OProg G κ (Draws κ)) (y : ((ℕ × B.σ) × List ℕ) × Kept G κ L L' × Wired G κ (Raw L) L') : OProg G κ Prop :=
  if y.1.1.1 = k ∧ Met c (pairAt c k) (y.2.1.1.map (·.note)) ∧ ∀ i ≠ c, pairAt c k i < y.2.1.1.length then
    (fun z => z.1) <$> (t y.1.1.2).serve (beneath c D nm Mac prf expandA dg k new) y.2
  else pure False
theorem planted_below (w : Draws κ) :
    (B.one.serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w)) [] >>=
      realRest c D nm Mac prf expandA dg k B t (plant c (pairAt c k) w)).Below
    (B.one.serve (beneath c D nm Mac prf expandA dg k (pure w)) (([], fun _ => none), []) >>=
      sideRest c D nm Mac prf expandA dg k B t (pure w)) := by
  have inv (x) (s : Instances G κ L L') (i : Left c (pairAt c k) w s) :
      Leaves (fun y => Left c (pairAt c k) w y.2 ∧ (Broken c (pairAt c k) w (s.map (·.note)) →
        Broken c (pairAt c k) w (y.2.map (·.note)))) (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) :=
    leaves_mono (Engine.Keygen.Bind.Left.next D nm Mac prf expandA dg i x) fun _ e => ⟨e.1, fun b => b.more e.2⟩
  have inv' (x) (u : Kept G κ L L' × Wired G κ (Raw L) L') (i : Right c (pairAt c k) w u) :
      Leaves (fun y => Right c (pairAt c k) w y.2) (beneath c D nm Mac prf expandA dg k (pure w) x u) :=
    leaves_mono (Engine.Keygen.Bind.Right.next D nm Mac prf expandA dg (Steps.right_trim x i) x) fun _ e => e.1
  have step (x) (s : Instances G κ L L') (u : Kept G κ L L' × Wired G κ (Raw L) L') (i : Left c (pairAt c k) w s)
      (i' : Right c (pairAt c k) w u) (n : Near c (pairAt c k) w s u) :
      Engine.Keygen.Bind.Lock (fun y y' => y.1 = y'.1 ∧ Near c (pairAt c k) w y.2 y'.2)
          (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) (beneath c D nm Mac prf expandA dg k (pure w) x u) ∨
        Leaves (fun y => Broken c (pairAt c k) w (y.2.map (·.note)))
          (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w) x s) :=
    (Engine.Keygen.Bind.in_step D nm Mac prf expandA dg i (Steps.right_trim x i') (Steps.near_trim x n) x).imp_right And.left
  have second (p : Engine.Keygen.Bind.Adversary G κ (Raw L) Prop) (s u) (i : Left c (pairAt c k) w s) (i' : Right c (pairAt c k) w u)
      (n : Near c (pairAt c k) w s u) : ((fun z => z.1 ∧ Clean c (z.2.map (·.note)) (pairAt c k)) <$>
        p.serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg (plant c (pairAt c k) w)) s).Below
        ((fun z => z.1) <$> p.serve (beneath c D nm Mac prf expandA dg k (pure w)) u) :=
    Engine.Keygen.Bind.until_lost (Near := Near c (pairAt c k) w) (E := fun g s => g ∧ Clean c (s.map (·.note)) (pairAt c k))
      (E' := fun g _ => g) inv inv' step (fun _ _ i b e => b.unclean i.owns e.2) (fun _ _ _ _ e => e.1) p i i' n
  refine (until_led (o := fun _ => false) (Near := Near c (pairAt c k) w) inv inv'
    (fun x s u _ i i' n => (step x s u i i' n).elim Led.of_lock Led.of_dead) (.none _ _) (s := []) (t := (([], fun _ => none), []))
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ => rfl, fun e => absurd e (Nat.not_lt_zero _)⟩
    ⟨⟨rfl, fun _ _ _ e => by cases e⟩, fun e => absurd e (Nat.not_lt_zero _)⟩).below ?_ ?_
  · rintro y ⟨i, b⟩
    rw [realRest, if_neg fun m => b.unclean i.owns m.2.1.1]
    exact not_false
  · rintro ⟨r, s⟩ ⟨r', u⟩ ⟨rfl, i, i', n⟩
    have no : u.1.1.map (·.note) = s.map (·.note) := n.1.notes
    have le : u.1.1.length = s.length := n.1.1
    rw [realRest, sideRest]
    dsimp only
    rw [no, le]
    split
    · exact second _ s u i i' n
    · exact false_below _
theorem realRest_plant (w : Draws κ) : realRest c D nm Mac prf expandA dg k B t (fun _ => draws) =
    realRest c D nm Mac prf expandA dg k B t (plant c (pairAt c k) w) := by
  funext y
  unfold realRest
  split
  · next h =>
    refine congrArg _ (Nunatak.Whole.Bound.serve_congr_inv (Inv := fun s : Instances G κ L L' => ∀ i ≠ c, pairAt c k i < s.length)
      (fun x s hs => Engine.Keygen.Bind.host_congr c D nm Mac prf expandA dg x fun _ => ?_)
      (fun x s hs => leaves_mono (Engine.Keygen.Bind.host_length c D nm Mac prf expandA dg _ x s) fun r hr i hi => ?_) _ h.2.2)
    · have : Engine.Keygen.Bind.planted c (pairAt c k) w s.length = id := funext fun v =>
        Prod.ext (funext fun i => if_neg fun a => (hs i a.2).ne' a.1) (Prod.ext (funext fun i => if_neg fun a => (hs i a.2).ne' a.1) rfl)
      rw [Engine.Keygen.Bind.plant, this, id_map]
    · have := hs i hi; omega
  · rfl
theorem sideRest_plant (w : Draws κ) : sideRest c D nm Mac prf expandA dg k B t (pure w) =
    sideRest c D nm Mac prf expandA dg k B t draws := by
  funext y
  unfold sideRest
  split
  · next h =>
    have l : low c (pairAt c k) < y.2.1.1.length :=
      (min_le_left _ _).trans_lt (h.2.2 _ ((by decide : ∀ c : Party, c + 1 ≠ c) c))
    refine congrArg _ (Nunatak.Whole.Bound.serve_congr_inv (Inv := fun u : Kept G κ L L' × Wired G κ (Raw L) L' => low c (pairAt c k) < u.1.1.length)
      (fun x u hu => beneath_congr c D nm Mac prf expandA dg k _ _ x fun _ => hu.ne')
      (fun x u hu => leaves_mono (beneath_length c D nm Mac prf expandA dg k _ x u) fun r hr => by omega) _ l)
  · rfl
end Tail

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L) (H : Bytes → Out)
  (C : Engine.Wire.Code F M L) (φ : α → Prop) [EarlyRule]
theorem spot_both (p : Nunatak.Key → BothProg (paired G κ L c) F M (.plain H expandA) α) (s : Kept G κ L L')
    (all : ∀ i, pairAt c k i < s.1.length) :
    Prod.fst <$> (spot c e e' Fw H expandA C φ k p).serve (front c D nm Mac prf expandA dg k) s =
      spot (X := wired G κ L L') c e e' Fw H expandA C φ 0 fun pk =>
        Prod.fst <$> (p pk).serve (beside (front c D nm Mac prf expandA dg k)) s := by
  let thru (x : BindCall G κ L) (s : Kept G κ L L') := Nunatak.Whole.Bound.through c D nm Mac prf expandA dg k x (trim c k x s)
  have P := Nunatak.Whole.Bound.through_passes c D nm Mac prf expandA dg k
  have ps : Passes (paired G κ L c) (wired G κ L L') thru k 0 :=
    ⟨fun i s => (serve_call ..).trans ((serve_call ..).symm.trans (P.share i s)),
      fun i p x s => (serve_call ..).trans ((serve_call ..).symm.trans (P.bytes i p x s)), fun i s => P.link i s⟩
  have eq (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) : front c D nm Mac prf expandA dg k x s = thru x s := by
    rw [front_trim]
    exact Nunatak.Whole.Bound.front_through c D nm Mac prf expandA dg k x _ fun i => (hs i).trans_eq (Steps.trim_length x s).symm
  have keep (x) (s : Kept G κ L L') (hs : ∀ i, pairAt c k i < s.1.length) :
      Leaves (fun r => ∀ i, pairAt c k i < r.2.1.length) (front c D nm Mac prf expandA dg k x s) :=
    leaves_mono (front_length c D nm Mac prf expandA dg k x s) fun r hr i => by have := hs i; omega
  rw [Nunatak.Whole.Bound.serve_congr_inv eq keep _ all, spot_passes c e e' Fw H expandA C φ ps]
  congr 1
  funext pk
  congr 1
  refine (Nunatak.Whole.Bound.serve_congr_inv (Inv := fun s : Kept G κ L L' => ∀ i, pairAt c k i < s.1.length) ?_ ?_ _ all).symm
  · rintro (x | x) s hs
    · simp only [beside, eq x s hs]
    · rfl
  · rintro (x | x) s hs
    exacts [leaves_via (keep x s hs) _, fun _ => hs]
variable (B : Forger (paired G κ L c) F M (.plain H expandA))
  (p : B.σ → Nunatak.Key → BothProg (paired G κ L c) F M (.plain H expandA) α)
/-- The test on pair k. -/
abbrev tail (x : B.σ) : Engine.Keygen.Bind.Adversary G κ (Raw L) Prop := spot c e e' Fw H expandA C φ k fun pk => closed k (p x pk)
/-- The second stage over the front for pair k. -/
def under (y : (onPair c D nm Mac prf expandA dg k B).σ) (pk : Nunatak.Key) :
    BothProg (wired G κ L L') F M (.plain H expandA) α :=
  Prod.fst <$> (closed y.1.1 (p y.1.2 pk)).serve (beside (front c D nm Mac prf expandA dg k)) y.2
omit [EarlyRule] in
theorem closed_under (j y pk) : closed j (under c D nm Mac prf expandA dg k H B p y pk) = under c D nm Mac prf expandA dg k H B p y pk := by
  have h : (closed y.1.1 (p y.1.2 pk)).Calls (Sum.elim Nunatak.Whole.Bound.isRead fun _ => false) 0 :=
    closed_calls (X := paired G κ L c) (o := fun _ => false) (o₁ := Nunatak.Whole.Bound.isRead) _
      Nunatak.Whole.Bound.guard_unread (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
  refine Nunatak.Whole.Bound.via_idle (o := Sum.elim Nunatak.Whole.Bound.isGuarded fun _ => false) ?_
    (Nunatak.Whole.Bound.serve_clear ?_ h _).map
  · rintro (x | x) hx
    · exact (congrArg (Prog.via _) (Nunatak.Whole.Bound.guard_idle _ _ hx)).trans (via_call ..)
    · rfl
  · rintro (x | x) s hx
    exacts [calls_inl (front_clear c D nm Mac prf expandA dg k x s hx), (Prog.Calls.call_zero rfl 0).map]
theorem real_below : ((fun y => (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))) <$>
      (marked c expandA e e' Fw H C φ B p).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []).Below
    (B.one.serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) [] >>=
      realRest c D nm Mac prf expandA dg k B (tail c expandA k e e' Fw H C φ B p) fun _ => draws) := by
  rw [marked, serve_seq, map_bind]
  refine below_leaves (Engine.Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) ?_
  rintro ⟨⟨⟨j, x⟩, opened⟩, s⟩ t
  dsimp only at t ⊢
  rw [serve_map, Functor.map_map, realRest]
  split
  · next h =>
    obtain rfl : j = k := h.1
    exact Prog.Below.map _ fun _ a => ⟨a.1.2, a.2.1⟩
  next h =>
  refine below_of_leaves.2 (leaves_map _ ?_)
  by_cases hj : j = k
  swap
  · exact leaves_all (fun _ a => hj a.1.1) _
  subst hj
  have read (i) : ((paired G κ L c).share j i).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s =
      pure (Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j i) i, s) := by
    simp only [Nunatak.Whole.Bound.ask, serve_call]; rfl
  have dead {i v} (hv : Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j i) i = some v)
      (p : Engine.Keygen.Bind.Adversary G κ (Raw L) Prop) :
      Leaves (fun y => ¬ ((j = j ∧ y.1) ∧ Met c (pairAt c j) (y.2.map (·.note))))
        (p.serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) s) := by
    unfold Engine.Keygen.Bind.shareOf at hv
    split at hv
    · cases hv
    rw [List.getElem?_map] at hv
    rcases er : s[pairAt c j i]? with _ | r
    · rw [er] at hv; cases hv
    rw [er] at hv
    obtain ⟨a, pa⟩ := Option.isSome_iff_exists.1 (((t r (List.mem_of_getElem? er)).2 i).1.gate.resolve_right fun z => by
      rw [Option.map_some, Option.bind_some, z.2] at hv; cases hv)
    exact leaves_mono (more_stays c D nm Mac prf expandA dg _ p t) fun y m a => h ⟨rfl, met_back c t m a.2 er pa⟩
  rcases x₁ : Engine.Keygen.Bind.shareOf c (s.map (·.run)) (pairAt c j (c + 1)) (c + 1) with _ | v₁
  · simp only [spot, serve_seq, read, pure_bind, x₁]
    exact fun a => a.1.2
  · exact dead x₁ _
theorem side_le : (Env.random Engine.Keygen.Call.law).Pr (B.one.serve (beneath c D nm Mac prf expandA dg k draws)
      (([], fun _ => none), []) >>= sideRest c D nm Mac prf expandA dg k B (tail c expandA k e e' Fw H C φ B p) draws) ≤
    Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {0} (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p)) := by
  have rhs : Prod.fst <$> (spotted c e e' Fw H expandA C φ {0} (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p)).serve
      (Bytes.realRuns c D nm Mac prf expandA) [] = B.one.serve (beneath c D nm Mac prf expandA dg k draws) (([], fun _ => none), []) >>=
        fun r => Prod.fst <$> (restAt c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B)
          (under c D nm Mac prf expandA dg k H B p) {0}
          ((if r.1.1.1 = k ∧ Met c (pairAt c k) (r.2.1.1.map (·.note)) then 0 else 1, r.1.1, r.2.1), [])).serve
            (Bytes.realRuns c D nm Mac prf expandA) r.2.2 := by
    have one := (congrArg (Prog.serve (Bytes.realRuns c D nm Mac prf expandA) · []) (onPair_one c D nm Mac prf expandA dg k B)).trans
      ((serve_map ..).trans ((congrArg _ (front_serve c D nm Mac prf expandA dg k ..)).trans (Functor.map_map ..)))
    exact (spotted_serve c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B) _ {0}
      (Bytes.realRuns c D nm Mac prf expandA) []).trans ((congrArg (· >>= _) one).trans (bind_map_left ..))
  rw [Bytes.realPr, rhs]
  refine Prog.Below.pr (Prog.Below.right _ ?_) _
  rintro ⟨⟨⟨j, x⟩, opened⟩, t, l⟩
  unfold sideRest
  split
  · next h =>
    obtain rfl : j = k := h.1
    rw [restAt, if_pos ⟨if_pos ⟨rfl, h.2.1⟩, nofun⟩, if_pos ⟨rfl, h.2.1⟩]
    have two := funext (closed_under c D nm Mac prf expandA dg j H B p 0 ((j, x), t))
    dsimp only at two ⊢
    rw [two]
    unfold under
    rw [← spot_both c D nm Mac prf expandA dg j e e' Fw H C φ _ _ (all_started c j h.2.2), serve_map, front_serve]
    simp only [Functor.map_map]
    rfl
  · exact false_below _
theorem pair_le : (Env.random Engine.Keygen.Call.law).Pr ((fun y => (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))) <$>
      (marked c expandA e e' Fw H C φ B p).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []) ≤
    Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {0} (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p)) := by
  refine le_trans (Prog.Below.pr ((real_below c D nm Mac prf expandA dg k e e' Fw H C φ B p).trans ?_) _)
    (side_le c D nm Mac prf expandA dg k e e' Fw H C φ B p)
  refine (Prog.Below.of_same ((Engine.Keygen.Bind.early_left c D nm Mac prf expandA dg (pairAt c k) B.one).left _)).trans
    (Prog.Below.trans ?_ (Prog.Below.of_same ((beneath_early c D nm Mac prf expandA dg k B.one _).left _).symm))
  rw [bind_assoc, bind_assoc]
  refine Prog.Below.right _ fun w => ?_
  rw [realRest_plant c D nm Mac prf expandA dg k B _ w, ← sideRest_plant c D nm Mac prf expandA dg k B _ w]
  exact planted_below c D nm Mac prf expandA dg k B _ w
/-- The test on a pair that counts, from the test on each pair that has met. -/
theorem marked_late (J : Set ℕ) {n₁ n : ℕ} (h₁ : B.first.Calls Engine.Keygen.Bind.isStart n₁)
    (hn : (marked c expandA e e' Fw H C φ B p).Calls Engine.Keygen.Bind.isStart n) :
    Engine.Keygen.Bind.chance c D nm Mac prf expandA dg (fun y N => Nunatak.Whole.Bound.Wins c y N ∧ y.1 ∈ J)
        (marked c expandA e e' Fw H C φ B p) ≤
      ∑ k ∈ Nunatak.Whole.Bound.pairs J n₁, Bytes.realPr c D nm Mac prf expandA (spotted c e e' Fw H expandA C φ {0}
        (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p)) +
      (Engine.Keygen.Bind.chance c D nm Mac prf expandA dg (fun _ => Collides) (marked c expandA e e' Fw H C φ B p) +
        n ^ 2 / 2 ^ 255) := by
  have fp := Pairs.marked_first c D nm Mac prf expandA dg e e' Fw H C φ B p h₁
  have cr := Engine.Keygen.Bind.clash_rare c D nm Mac prf expandA dg _ hn
  let q := (marked c expandA e e' Fw H C φ B p).serve (Engine.Keygen.Bind.hostOn c D nm Mac prf expandA dg fun _ => draws) []
  let A (k : ℕ) (y : (ℕ × Prop) × Instances G κ L L') : Prop := (y.1.1 = k ∧ y.1.2) ∧ Met c (pairAt c k) (y.2.map (·.note))
  have a := Env.pr_le_add_of_imp (Env.random Engine.Keygen.Call.law) q
    (A := fun y => Nunatak.Whole.Bound.Wins c y.1 (y.2.map (·.note)) ∧ y.1.1 ∈ J)
    (B := fun y => ∃ k ∈ Nunatak.Whole.Bound.pairs J n₁, A k y)
    (C := fun y => Collides (y.2.map (·.note)) ∨ Clash c y.2) fun y hy h => by
      refine (Classical.em _).elim .inr fun nu => .inl ?_
      obtain ⟨g, m⟩ := wins_met c (Engine.Keygen.Bind.law_leaves _ (Engine.Keygen.Bind.play_inv c D nm Mac prf expandA dg _ _) y hy) h.1
        (not_or.1 nu).1 (not_or.1 nu).2
      exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Engine.Keygen.Bind.law_leaves _ fp y hy g), h.2⟩, ⟨rfl, g⟩, m⟩
  have b := (Engine.Keygen.Bind.pr_exists_le (Env.random Engine.Keygen.Call.law) q (Nunatak.Whole.Bound.pairs J n₁) A).trans
    (Finset.sum_le_sum fun k _ => pair_le c D nm Mac prf expandA dg k e e' Fw H C φ B p)
  have d := Env.pr_le_add_of_imp (Env.random Engine.Keygen.Call.law) q (A := fun y => Collides (y.2.map (·.note)) ∨ Clash c y.2)
    (B := fun y => Collides (y.2.map (·.note))) (C := fun y => Clash c y.2) fun _ _ h => h
  rw [Engine.Keygen.Bind.chance_eq, Engine.Keygen.Bind.chance_eq]
  exact a.trans (add_le_add b (d.trans (add_le_add le_rfl cr)))

end Refine.Nunatak.Joined.Late
