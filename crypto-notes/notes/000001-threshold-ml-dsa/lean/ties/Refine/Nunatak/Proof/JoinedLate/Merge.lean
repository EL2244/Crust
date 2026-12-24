import Refine.Nunatak.Proof.JoinedLate.Real
import Nunatak.Whole.Late.Proof.Merge
/-! # The pairs of one instance share one first stage, for any ending -/
noncomputable section
namespace Refine.Nunatak.Joined.Late
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine
open _root_.Nunatak.Whole hiding isRead
open _root_.Nunatak.Whole.Bytes (Both wired)
open _root_.Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open _root_.Nunatak.Whole.Late hiding forPair closing pair_below ending guess_eq
open _root_.Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Engine.Keygen.FieldQ} {κ : Engine.Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Engine.Keygen.Wire.Code G L') (nm : Engine.Keygen.Str64 → Bytes → Engine.Keygen.Str64) (Mac : Engine.Keygen.Str32 → Bytes → Engine.Keygen.Wire.Tag)
  (prf : PairKey → Engine.Keygen.Name → Both L L' × Engine.Keygen.KRec G) (expandA : Rho → Mat) (dg : Engine.Keygen.Bind.Digest G κ) (k : ℕ)
  (H : Bytes → Out) (B : Forger (paired G κ L c) F M (.plain H expandA)) (v : (Rho × Mat) × Pair)
  (E : ℕ × B.σ → Kept G κ L L' × Simulated G κ L L' → KeyTable G κ → Prog Empty (fun _ => Unit) Prop)
/-- The game of the reduction for pair k, with the ending E. -/
def forPair : Prog Empty (fun _ => Unit) Prop :=
  (B.one.serve (plantOn c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) k draws) (([], fun _ => none), image' c [])).serve tabled
    (fun _ => none) >>= fun y => if y.1.1.1.1 = k ∧ Met c (pairAt c k) (y.1.2.1.1.map (·.note)) then E y.1.1.1 y.1.2 y.2 else pure False
/-- What follows the first stage for one instance, counted for pair k alone. -/
def closing (y : (((ℕ × B.σ) × List ℕ) × Waiting G κ L L') × KeyTable G κ) : Prog Empty (fun _ => Unit) Prop :=
  match y.1.2 with
  | .inl _ => pure False
  | .inr (k', u) => if k' = k ∧ y.1.1.1.1 = k then E y.1.1.1 u y.2 else pure False
theorem pair_below (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) :
    (forPair c D nm Mac prf expandA dg k H B v E).Below
      (opening c D nm Mac prf expandA dg H B v k.unpair.1 >>= closing c expandA k H B E) := by
  have h : B.one.Calls Nunatak.Whole.Bound.isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (Nunatak.Whole.Bound.guard_unread x).map) (.none _ _) _
  refine (Prog.Below.of_same (((plant_early c D nm Mac prf expandA dg _ k one B.one _).serve tabled _).left _)).trans ?_
  rw [serve_seq, serve_sample, bind_map_left, bind_assoc]
  refine (Prog.Below.of_same (mix_same c _)).trans ?_
  rw [opening, bind_assoc]
  refine Prog.Below.trans ?_ (Prog.Below.of_same (Engine.Keygen.Bind.draws_same _).symm)
  refine Prog.Below.right _ fun spare => Prog.Below.trans ?_ (Prog.Below.of_same
    (((waiting_early c D nm Mac prf expandA dg _ k _ _ B.one).serve tabled _).left _).symm)
  rw [serve_seq, serve_sample, bind_map_left, bind_assoc]
  refine Prog.Below.right _ fun w => ?_
  have pl : plant (G := G) (Yb := Raw L) (L := L') c (pairAt c k) w = plant c (pairAt c k) (mix c w spare) := by
    funext s
    refine congrArg (· <$> draws) (funext fun u => Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl))
    all_goals
      simp only [Engine.Keygen.Bind.planted]
      split
      · exact (if_neg ‹_ ∧ _›.2).symm
      · rfl
  rw [pl]
  refine ((until_led (Near := Level c k (mix c w spare)) (fun x _ => planted_next c D nm Mac prf expandA dg _ k (mix c w spare) x)
    (fun x _ => waits_next c D nm Mac prf expandA dg _ k (mix c w spare) _ _ x)
    (fun x u t hx => level_step c D nm Mac prf expandA dg _ k (mix c w spare) spare ⟨if_pos rfl, if_pos rfl, rfl⟩ x hx) h
    (s := (([], fun _ => none), image' c [])) (t := .inl [])
    ⟨nofun, fun _ _ _ _ e => (by cases e), fun _ => rfl, fun e => absurd e (Nat.not_lt_zero _)⟩
    (fun s e => by cases e; exact ⟨⟨nofun, fun _ _ _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩, nofun⟩)
    (Or.inl ⟨[], [], rfl, ⟨⟨rfl, fun _ _ _ e => by cases e⟩, fun e => absurd e (Nat.not_lt_zero _)⟩, rfl, nofun,
      fun _ _ _ e => by cases e⟩)).serve tabled _).below ?_ ?_
  · rintro y ⟨a, b⟩
    rw [if_neg fun m => not_met c k _ a b m.2]
    exact not_false
  · rintro ⟨⟨r, u⟩, T⟩ ⟨⟨r', t⟩, T'⟩ ⟨⟨rfl, -, -, n⟩, rfl⟩
    dsimp only
    split
    · next m =>
      obtain rfl := level_met c k _ n m.2
      simp only [closing, m.1, and_self, if_true]
      rfl
    · exact false_below _
omit E in
theorem atRun_first (j : ℕ) : (Nunatak.Whole.Late.atRun c D nm Mac prf expandA dg H j B).first (v.1, image v.1.2 v.2) =
    opening c D nm Mac prf expandA dg H B v j >>= fun y => match y.1.2 with
      | .inl _ => pure (0, 0, none)
      | .inr (k, u) => pure ((((u.2.2.2 0).named).map Prod.fst).getD 0, keysAt c (u.2.2, y.2), if y.1.1.1.1 = k then
        some ⟨k, (v.1, image v.1.2 v.2), ((0, y.1.1.1, u.1), []), u.2.1, u.2.2, y.2⟩ else none) := by
  have keys (pk st ks T) : (pairKeys (X := wired G κ L L') c 0).serve (played (Q := Empty) (R := fun _ => Unit) c prf expandA
      (X := wired G κ L L') (Bytes.front c D nm Mac prf expandA 0) pk) (st, ks, T) = pure (keysAt c (ks, T), st, ks, T) := by
    rw [serve_played, (Bytes.front_is c D nm Mac prf expandA 0).passes.pairKeys, serve_map, pairKeys_played]
    rfl
  have w (spare) := funext₂ (waiting_eq c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) j spare)
  simp only [Nunatak.Whole.Late.atRun, opening, Engine.Keygen.Run.draw, draws, bind_assoc, pure_bind, w]
  refine congrArg _ (funext fun f => congrArg _ (funext fun cs => congrArg _ (funext fun key => congrArg _ (funext ?_))))
  rintro ⟨⟨r, _ | ⟨k, t, st, ks⟩⟩, T⟩
  · rfl
  · exact (congrArg (· >>= _) (keys ..)).trans (pure_bind ..)

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Engine.Wire.Record F M L) (C : Engine.Wire.Code F M L) (φ : α → Prop) [EarlyRule]
  (p : B.σ → Nunatak.Key → BothProg (paired G κ L c) F M (.plain H expandA) α)
/-- The test after the first stage, from the state of the reduction for pair k. -/
def ending (x : ℕ × B.σ) (u : Kept G κ L L' × Simulated G κ L L') (T : KeyTable G κ) : Prog Empty (fun _ => Unit) Prop :=
  if ∀ i ≠ c, (Engine.Keygen.idealShare c (u.2.2.2 0) i).isSome then
    secondAt c e e' Fw H expandA C φ v.1 v.2 (Engine.Keygen.idealPieces c v.2 (((u.2.2.2 0).named.map Prod.fst).getD 0)) (keysAt c (u.2.2, T))
      (playedTwo c H expandA (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p) prf
        (Bytes.front c D nm Mac prf expandA 0) 0 (v.1, image v.1.2 v.2) (x, u.1) (u.2.1, u.2.2, T))
  else pure False
omit E in
theorem guessed_eq : guessed c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p) prf
    (Bytes.front c D nm Mac prf expandA 0) 0 ([], []) v =
      forPair c D nm Mac prf expandA dg k H B v (ending c D nm Mac prf expandA dg k H B v e e' Fw C φ p) := by
  have a : ((B.one.serve (front c D nm Mac prf expandA dg k) ([], fun _ => none)).serve (Bytes.front c D nm Mac prf expandA 0)
      ([], [])).serve (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (([], fun _ => .init), fun _ => none) =
      (fun y => (((y.1.1, y.1.2.1), y.1.2.2.1), y.1.2.2.2, y.2)) <$> (B.one.serve
        (plantOn c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) k draws) (([], fun _ => none), image' c [])).serve tabled
          (fun _ => none) := by
    rw [← funext₂ (planting_eq c D nm Mac prf expandA dg _ k)]
    have p {β : Type} (q : KeyProg G κ (Both L L') β) (u T) : q.serve (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (u, T) =
        (fun r => (r.1.1, r.1.2, r.2)) <$> (q.serve (plantedHost c prf expandA (v.1, image v.1.2 v.2) 0) u).serve tabled T := by
      rw [serve_serve_pair, Functor.map_map]
      exact (id_map _).symm
    rw [p]
    refine Eq.trans ?_ (congrArg (fun p => _ <$> Prog.serve tabled p _) (serve_three (front c D nm Mac prf expandA dg k)
      (Bytes.front c D nm Mac prf expandA 0) (plantedHost c prf expandA (v.1, image v.1.2 v.2) 0) B.one
      (([], fun _ => none), ([], []), [], fun _ => .init)).symm)
    rw [serve_map, Functor.map_map]
  have one := congrArg (fun p => (p.serve (Bytes.front c D nm Mac prf expandA 0) ([], [])).serve
    (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (([], fun _ => .init), fun _ => none)) (onPair_one c D nm Mac prf expandA dg k B)
  refine (congrArg (· >>= _) (one.trans ((congrArg (Prog.serve _ · _) (serve_map ..)).trans ((serve_map ..).trans
    (congrArg _ a))))).trans ?_
  rw [Functor.map_map, bind_map_left, forPair]
  congr 1
  funext y
  by_cases h : y.1.1.1.1 = k ∧ Met c (pairAt c k) (y.1.2.1.1.map (·.note))
  · simp only [if_pos h, List.not_mem_nil, not_false_iff, true_and]; rfl
  · simp only [if_neg h, one_ne_zero, false_and, if_false]
omit v E k in
/-- The tests for the pairs of one instance, under any ending that is at least each of them. -/
theorem merged (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) (j : ℕ) (P : Finset ℕ) (hP : ∀ k ∈ P, k.unpair.1 = j)
    (fin : (Rho × Mat) × Pair → (((ℕ × B.σ) × List ℕ) × Waiting G κ L L') × KeyTable G κ → Prog Empty (fun _ => Unit) Prop)
    (h : ∀ v x o k u T, (ending c D nm Mac prf expandA dg k H B v e e' Fw C φ p (k, x) u T).Below (fin v ((((k, x), o), .inr (k, u)), T))) :
    ∑ k ∈ P, Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ (onPair c D nm Mac prf expandA dg k B)
      (under c D nm Mac prf expandA dg k H B p) prf (Bytes.front c D nm Mac prf expandA 0) 0 ([], [])) ≤
    Env.closed.Pr (sample (keyLaw expandA) >>= fun v => opening c D nm Mac prf expandA dg H B v j >>= fin v) := by
  have a (k) (hk : k ∈ P) : Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ
      (onPair c D nm Mac prf expandA dg k B) (under c D nm Mac prf expandA dg k H B p) prf (Bytes.front c D nm Mac prf expandA 0) 0 ([], [])) ≤
      Env.closed.Pr ((sample (keyLaw expandA) >>= fun v => (v, ·) <$> opening c D nm Mac prf expandA dg H B v j) >>= fun y =>
        closing c expandA k H B (ending c D nm Mac prf expandA dg k H B y.1 e e' Fw C φ p) y.2) := by
    refine Prog.Below.pr ?_ _
    rw [bind_assoc]
    refine Prog.Below.right _ fun v => ?_
    rw [bind_map_left, guessed_eq, ← hP k hk]
    exact pair_below c D nm Mac prf expandA dg k H B v _ one
  refine (Finset.sum_le_sum a).trans ((pr_merge _ _ _ (fun y => fin y.1 y.2) P ?_).trans_eq (congrArg _ ?_))
  swap
  · rw [bind_assoc]
    exact congrArg _ (funext fun v => bind_map_left ..)
  rintro ⟨v, ⟨⟨⟨k', x⟩, o⟩, _ | ⟨k, u⟩⟩, T⟩
  · exact ⟨0, false_below _, fun _ _ => rfl⟩
  refine ⟨k, ?_, fun k' ne => if_neg fun h => ne h.1.symm⟩
  simp only [closing, true_and]
  split
  · next z => subst z; exact h _ _ _ _ _ _
  · exact false_below _

end Refine.Nunatak.Joined.Late
