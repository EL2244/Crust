import Nunatak.Whole.Late.Proof.Steps
import Nunatak.Whole.Late.Proof.Real
import Nunatak.Whole.Bytes.Proof.Top
/-! # The pairs of one instance share one forger -/
noncomputable section
namespace Nunatak.Whole.Late
open Classical Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (BindCall BindReply paired pairAt Kept)
open Nunatak.Engine.Keygen (third)
open Nunatak.Engine.Keygen.Bind (OProg Draws Wired draws plant low sideOn Left Right Near Broken Owns Tidy More plain ahead)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Bind.Digest G κ)
  (pk : Nunatak.Key) (k : ℕ)

theorem serve_three {Q₁ Q₂ Q₃ Q₄ σ₁ σ₂ σ₃ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {R₄ : Q₄ → Type}
    (g₁ : (x : Q₁) → σ₁ → Prog Q₂ R₂ (R₁ x × σ₁)) (g₂ : (x : Q₂) → σ₂ → Prog Q₃ R₃ (R₂ x × σ₂))
    (g₃ : (x : Q₃) → σ₃ → Prog Q₄ R₄ (R₃ x × σ₃)) (p : Prog Q₁ R₁ α) (u : σ₁ × σ₂ × σ₃) :
    p.serve (fun x u => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((g₁ x u.1).serve g₂ u.2.1).serve g₃ u.2.2) u =
      (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> ((p.serve g₁ u.1).serve g₂ u.2.1).serve g₃ u.2.2 := by
  induction p using Prog.induction_do generalizing u with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, bind_map_left, map_bind, ih]
section General
variable {Y S : Type} [Fintype Y] [Nonempty Y] {X : Runs L} (prf : PairKey → Keygen.Name → Y × Keygen.KRec G) (H : Bytes → Out)
  (C : Wire.Code F M L) {raw : Y → Raw L} {front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)} (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (B : Forger X F M (.plain H expandA)) {j : ℕ} [EarlyRule] (strong : Bool) (s₀ : S)
variable (front j) in
/-- The byte game with random bytes for the key `v`, lost unless the forger named run `j`. -/
def guessIf (v : (Rho × Mat) × Pair) : Prog Empty (fun _ => Unit) Prop :=
  (B.one.serve front s₀).serve (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (([], fun _ => .init), fun _ => none) >>= fun y =>
    if y.1.1.1.1 = j then second c Fw H expandA C e e' strong v.1 v.2
      (Keygen.idealPieces c v.2 (((y.2.1.2 0).named.map Prod.fst).getD 0)) (keysAt c y.2)
      ((toBytes c prf expandA front s₀ H j B).rest ((v.1, image v.1.2 v.2), y.1.1, y.1.2, y.2)) else pure False
theorem ideal_le (hf : Front raw front j) (hr : (unif Y).map raw = unif (Raw L)) :
    Keygen.idealPr prf c expandA (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀ : KeyProg G κ Y Prop) ≤
      Env.closed.Pr (sample (keyLaw expandA) >>= guessIf c expandA prf H C front e e' Fw B j strong s₀) := by
  rw [Keygen.idealPr, Keygen.idealGame, (((early_host c prf expandA).run _ _).map Prod.fst).pr, pr_random]
  refine Prog.Below.pr ?_ _
  generalize hA : (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀ : KeyProg G κ Y Prop) = A
  simp only [serve_map, serve_seq, serve_sample, bind_map_left, map_bind, Functor.map_map, serve_serve_pair]
  refine below_sample _ fun v hv => ?_
  obtain ⟨a, s⟩ := v
  replace hv : (a, s) ∈ (keyLaw expandA).support := hv
  obtain ⟨ρ, -, hρ⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain ⟨s', hs', e1⟩ := (PMF.mem_support_map_iff _ _ _).1 hρ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  subst hA
  show (Prod.fst <$> (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀).serve
    (playedWith c prf expandA ((ρ, expandA ρ), image (expandA ρ) s') s') (([], fun _ => .init), fun _ => none)).Below _
  have e0 : ((([], fun _ => .init), fun _ => none) : KeyState G κ Y × KeyTable G κ) =
      filled (ρ, expandA ρ) s' (fun _ => none) (([], fun _ => .init), fun _ => none) := by
    simp only [filled, fill]; congr 2; exact (update_eq_self 0 _).symm
  rw [outer_front c H expandA C e e' Fw B hf, guessIf, serve_seq, map_bind]
  conv_lhs => rw [e0, blind_fill _ _ _ _ _ _ _ (one_blind H expandA B hf s₀), bind_map_left]
  refine Prog.Below.right _ fun ⟨⟨⟨⟨k, x⟩, opened⟩, st⟩, u⟩ => ?_
  dsimp only
  split
  · obtain ⟨rfl, ho⟩ := ‹k = j ∧ k ∉ opened›
    rw [if_pos rfl]
    exact after_below c prf H expandA C e e' Fw B hf strong s₀ hr rfl hs' x ho st u
  · exact false_below _
end General

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (C : Wire.Code F M L)
  [EarlyRule] (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (v : (Rho × Mat) × Pair)
/-- The batches and signing after the first stage, from the state of the reduction for pair `k`. -/
def ending (x : ℕ × B.σ) (u : Kept G κ L L' × Simulated G κ L L') (T : KeyTable G κ) : Prog Empty (fun _ => Unit) Prop :=
  second c Fw H expandA C e e' strong v.1 v.2 (Keygen.idealPieces c v.2 (((u.2.2.2 0).named.map Prod.fst).getD 0)) (keysAt c (u.2.2, T))
    ((Bytes.bytesAt c D nm Mac prf expandA H 0 (onPair c D nm Mac prf expandA dg k B)).rest
      ((v.1, image v.1.2 v.2), ((0, x, u.1), []), u.2.1, u.2.2, T))
/-- The oracles as a closed host. -/
abbrev tabled (y : Keygen.Call G κ) (T : KeyTable G κ) : Prog Empty (fun _ => Unit) (y.Reply × KeyTable G κ) :=
  keeps Keygen.Call.law (.inr y) T
/-- The game of the reduction for pair `k`. -/
def forPair : Prog Empty (fun _ => Unit) Prop :=
  (B.one.serve (plantOn c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) k draws) (([], fun _ => none), image' c [])).serve tabled
    (fun _ => none) >>= fun y => if y.1.1.1.1 = k ∧ Met c (pairAt c k) (y.1.2.1.1.map (·.note)) then
      ending c D nm Mac prf expandA dg k e e' Fw H C strong B v y.1.1.1 y.1.2 y.2 else pure False
/-- The first stage of the reduction for one instance. -/
def opening (j : ℕ) : Prog Empty (fun _ => Unit) ((((ℕ × B.σ) × List ℕ) × Waiting G κ L L') × KeyTable G κ) :=
  draws >>= fun spare => (B.one.serve (waitingOn c D nm Mac prf expandA dg (v.1, image v.1.2 v.2) j (Keygen.Bind.started 1 spare)
    fun _ => draws) (.inl [])).serve tabled fun _ => none
/-- What follows it, counted for pair `k` alone. -/
def closing (y : (((ℕ × B.σ) × List ℕ) × Waiting G κ L L') × KeyTable G κ) : Prog Empty (fun _ => Unit) Prop :=
  match y.1.2 with
  | .inl _ => pure False
  | .inr (k', u) => if k' = k ∧ y.1.1.1.1 = k then ending c D nm Mac prf expandA dg k e e' Fw H C strong B v y.1.1.1 u y.2
    else pure False
theorem guess_eq : guessIf c expandA prf H C (Bytes.front c D nm Mac prf expandA 0) e e' Fw (onPair c D nm Mac prf expandA dg k B) 0 strong
    ([], []) v = forPair c D nm Mac prf expandA dg k e e' Fw H C strong B v := by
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
  · simp only [if_pos h, if_true]; rfl
  · simp only [if_neg h, one_ne_zero, if_false]
/-- The draws with the honest parties' entries from `w` and the others from `spare`. -/
def mix (w spare : Draws κ) : Draws κ :=
  (fun i => if i = c then spare.1 i else w.1 i, fun i => if i = c then spare.2.1 i else w.2.1 i, spare.2.2)
omit [EarlyRule] in
theorem mix_same {β : Type} (g : Draws κ → Prog Empty (fun _ => Unit) β) : (sample (unif (Draws κ)) >>= g).Same
    (sample (unif (Draws κ)) >>= fun spare => sample (unif (Draws κ)) >>= fun w => g (mix c w spare)) := by
  have back (a b : Draws κ) : mix c (mix c a b) (mix c b a) = a :=
    Prod.ext (funext fun i => by simp only [mix]; split <;> rfl) (Prod.ext (funext fun i => by simp only [mix]; split <;> rfl) rfl)
  exact Prog.Same.symm ((Keygen.Bind.sample_prod fun spare w => g (mix c w spare)).trans ((Prog.Same.sample_unif_equiv
    (⟨fun x => (mix c x.2 x.1, mix c x.1 x.2), fun x => (mix c x.2 x.1, mix c x.1 x.2), fun x => Prod.ext (back x.1 x.2) (back x.2 x.1),
      fun x => Prod.ext (back x.1 x.2) (back x.2 x.1)⟩ : Draws κ × Draws κ ≃ Draws κ × Draws κ) fun x => g x.1).trans
    ((Keygen.Bind.sample_prod fun v _ => g v).symm.trans (Prog.Same.right _ fun v => Prog.Same.sample_const _ (g v)))))
theorem pair_below (one : ∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) :
    (forPair c D nm Mac prf expandA dg k e e' Fw H C strong B v).Below
      (opening c D nm Mac prf expandA dg H B v k.unpair.1 >>= closing c D nm Mac prf expandA dg k e e' Fw H C strong B v) := by
  have h : B.one.Calls Bound.isRead 0 :=
    Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x _ => (Bound.guard_unread x).map) (.none _ _) _
  refine (Prog.Below.of_same (((plant_early c D nm Mac prf expandA dg _ k one B.one _).serve tabled _).left _)).trans ?_
  rw [serve_seq, serve_sample, bind_map_left, bind_assoc]
  refine (Prog.Below.of_same (mix_same c _)).trans ?_
  rw [opening, bind_assoc]
  refine Prog.Below.trans ?_ (Prog.Below.of_same (Keygen.Bind.draws_same _).symm)
  refine Prog.Below.right _ fun spare => Prog.Below.trans ?_ (Prog.Below.of_same
    (((waiting_early c D nm Mac prf expandA dg _ k _ _ B.one).serve tabled _).left _).symm)
  rw [serve_seq, serve_sample, bind_map_left, bind_assoc]
  refine Prog.Below.right _ fun w => ?_
  have pl : plant (G := G) (Yb := Raw L) (L := L') c (pairAt c k) w = plant c (pairAt c k) (mix c w spare) := by
    funext s
    refine congrArg (· <$> draws) (funext fun u => Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl))
    all_goals
      simp only [Keygen.Bind.planted]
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
/-- What follows the first stage in the game of the forger for one instance. -/
def finish (j : ℕ) (y : (((ℕ × B.σ) × List ℕ) × Waiting G κ L L') × KeyTable G κ) : Prog Empty (fun _ => Unit) Prop :=
  match y.1.2 with
  | .inl _ => second c Fw H expandA C e e' strong v.1 v.2 (Keygen.idealPieces c v.2 0) 0
    ((atRun c D nm Mac prf expandA dg H j B).rest none)
  | .inr (k, u) => second c Fw H expandA C e e' strong v.1 v.2
    (Keygen.idealPieces c v.2 (((u.2.2.2 0).named.map Prod.fst).getD 0)) (keysAt c (u.2.2, y.2))
    ((atRun c D nm Mac prf expandA dg H j B).rest (if y.1.1.1.1 = k then
      some ⟨k, (v.1, image v.1.2 v.2), ((0, y.1.1.1, u.1), []), u.2.1, u.2.2, y.2⟩ else none))
theorem open_late (j : ℕ) : (rawGame e e' (.plain H expandA) (corrupt c) C Fw strong (atRun c D nm Mac prf expandA dg H j B)).Same
    (sample (keyLaw expandA) >>= fun v => opening c D nm Mac prf expandA dg H B v j >>=
      finish c D nm Mac prf expandA dg e e' Fw H C strong B v j) := by
  rw [open_eq]
  refine Prog.Same.trans ?_ (Prog.Same.sample_bind _ _ _).symm
  refine Prog.Same.right (sample (unif Rho)) fun ρ => Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm
  refine Prog.Same.right _ fun s => .of_eq ?_
  have keys (pk st ks T) : (pairKeys (X := wired G κ L L') c 0).serve (played (Q := Empty) (R := fun _ => Unit) c prf expandA
      (X := wired G κ L L') (Bytes.front c D nm Mac prf expandA 0) pk) (st, ks, T) = pure (keysAt c (ks, T), st, ks, T) := by
    rw [serve_played, (Bytes.front_is c D nm Mac prf expandA 0).passes.pairKeys, serve_map, pairKeys_played]
    rfl
  have e₁ : (atRun c D nm Mac prf expandA dg H j B).first ((ρ, expandA ρ), image (expandA ρ) s) =
      opening c D nm Mac prf expandA dg H B ((ρ, expandA ρ), s) j >>= fun y => match y.1.2 with
        | .inl _ => pure (0, 0, none)
        | .inr (k, u) => pure ((((u.2.2.2 0).named).map Prod.fst).getD 0, keysAt c (u.2.2, y.2), if y.1.1.1.1 = k then
          some ⟨k, ((ρ, expandA ρ), image (expandA ρ) s), ((0, y.1.1.1, u.1), []), u.2.1, u.2.2, y.2⟩ else none) := by
    have w (spare) := funext₂ (waiting_eq c D nm Mac prf expandA dg ((ρ, expandA ρ), image (expandA ρ) s) j spare)
    simp only [atRun, opening, Keygen.Run.draw, draws, bind_assoc, pure_bind, w]
    refine congrArg _ (funext fun f => congrArg _ (funext fun cs => congrArg _ (funext fun key => congrArg _ (funext ?_))))
    rintro ⟨⟨r, _ | ⟨k, t, st, ks⟩⟩, T⟩
    · rfl
    · exact (congrArg (· >>= _) (keys ..)).trans (pure_bind ..)
  refine (congrArg (· >>= _) e₁).trans ((bind_assoc ..).trans (congrArg _ (funext ?_)))
  rintro ⟨⟨r, _ | ⟨k, t, st, ks⟩⟩, T⟩ <;> rfl
omit [EarlyRule] in
theorem atRun_calls (j : ℕ) {o m} (h : B.BatchCalls o m) (y) : ((atRun c D nm Mac prf expandA dg H j B).rest y).Calls o m := by
  rcases y with _ | ⟨k, y⟩
  exacts [trivial, toBytes_calls c H expandA prf _ _ 0 _ (onPair_batches c D nm Mac prf expandA dg k B h) y]
omit [EarlyRule] in
theorem merges : Merges := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B j N P one hP hN W
  refine le_trans ?_ (raw_le e e' _ C Fw strong (atRun_calls c D nm Mac prf expandA dg H B j hN))
  refine le_trans ?_ ((open_late c D nm Mac prf expandA dg e e' Fw H C strong B j).pr Env.closed).ge
  have a (k) (hk : k ∈ P) : Keygen.idealPr prf c expandA (Keygen.Wire.toLink D nm Mac prf c
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (onPair c D nm Mac prf expandA dg k B))) ≤
      Env.closed.Pr ((sample (keyLaw expandA) >>= fun v => (v, ·) <$> opening c D nm Mac prf expandA dg H B v j) >>= fun y =>
        closing c D nm Mac prf expandA dg k e e' Fw H C strong B y.1 y.2) := by
    refine le_of_eq_of_le (congrArg _ ?_) ((ideal_le c expandA prf H C e e' Fw (onPair c D nm Mac prf expandA dg k B) strong ([], [])
      (Bytes.front_is c D nm Mac prf expandA 0) Bytes.raw_law).trans (Prog.Below.pr ?_ _))
    · rw [Keygen.Wire.toLink, Bytes.oneRun, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
      rfl
    · rw [bind_assoc]
      refine Prog.Below.right _ fun v => ?_
      rw [bind_map_left, guess_eq, ← hP k hk]
      exact pair_below c D nm Mac prf expandA dg k e e' Fw H C strong B v one
  refine (Finset.sum_le_sum a).trans ((pr_merge _ _ _
    (fun y => finish c D nm Mac prf expandA dg e e' Fw H C strong B y.1 j y.2) P ?_).trans_eq (congrArg _ ?_))
  swap
  · rw [bind_assoc]
    exact congrArg _ (funext fun v => bind_map_left ..)
  rintro ⟨v, ⟨r, _ | ⟨k, u⟩⟩, T⟩
  · exact ⟨0, false_below _, fun _ _ => rfl⟩
  refine ⟨k, ?_, fun k' ne => if_neg fun h => ne h.1.symm⟩
  simp only [closing, finish, true_and]
  split
  · next h => erw [if_pos h]; rfl
  · exact false_below _
end Nunatak.Whole.Late
