import Refine.Nunatak.Statement.JoinedLink
import Nunatak.Whole.Bytes.Proof.Top
/-! # A test on the result of the second stage, one run at a time and on the planted key -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Function Common _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Whole
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {X : _root_.Nunatak.Whole.Runs L} {α : Type} [EarlyRule]
  (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out) (expandA : Rho → Mat)
  (C : Wire.Code F M L) (φ : α → Prop)
omit [EarlyRule] in
theorem closed_calls {W : World} {o o₁ : X.O → Bool} {o' : BatchCall F M W → Bool} (k) {p : BothProg X F M W α} {m : ℕ}
    (hg : ∀ y, (X.guard (· = k) y).Calls o₁ (o y).toNat) (h : p.Calls (Sum.elim o o') m) : (closed k p).Calls (Sum.elim o₁ o') m := by
  rw [← one_mul m]
  refine h.via (k := 1) fun y => ?_
  rw [one_mul]
  rcases y with y | y
  · exact calls_inl (hg y)
  · exact Prog.Calls.call (o := Sum.elim o₁ o') _
theorem spot_calls {o : X.O → Bool} (ho : Unread X o) (k) {p : Nunatak.Key → BothProg X F M (.plain H expandA) α} {m : ℕ}
    (h : ∀ pk, (p pk).Calls (Sum.elim o fun _ => false) m) : (spot c e e' Fw H expandA C φ k p).Calls o m := by
  have z : ∀ {α β : Type} {p : Prog X.O X.RO α} {f : α → Prog X.O X.RO β}, p.Calls o 0 → (∀ a, (f a).Calls o m) →
      (p >>= f).Calls o m := fun hp hf => hp.bind_le hf (by omega)
  unfold spot
  refine z (ho.1 ..) fun u => z (ho.1 ..) fun v => ?_
  rcases u with _ | u <;> rcases v with _ | v
  iterate 3 trivial
  refine .ite (Prog.Calls.map (z (bind0 (ho.3 ..) fun _ => bind0 (ho.3 ..) fun _ => trivial) fun keys =>
    z (ho.2 ..) fun _ => z (ho.2 ..) fun _ => ?_)) trivial
  rw [← one_mul m]
  refine (batches_calls c Fw H expandA C _ _ _ _ (h _)).serve (fun y f => ?_) _
  rw [one_mul]
  rcases y with y | y | ⟨y, i, j⟩
  · exact (Prog.Calls.call (o := o) y).map
  all_goals exact bind0 (ho.2 ..) fun _ => bind0 (ho.2 ..) fun _ => trivial
variable (B : Forger X F M (.plain H expandA)) (p : B.σ → Nunatak.Key → BothProg X F M (.plain H expandA) α)
theorem spotted_calls {o : X.O → Bool} (hg : Guarded X o) (ho : Unread X o) (J) {m : ℕ}
    (h : ∀ pk, ((B.first.via fun y => call (R := Two X.RO (BatchReply F M (.plain H expandA))) (.inl y)) >>= fun b => p b.2 pk).Calls
      (Sum.elim o fun _ => false) m) : (spotted c e e' Fw H expandA C φ J B p).Calls o m :=
  first_calls hg (ι := Nunatak.Key) B.first [] (f := fun i b => p b.2 i)
    (fun b _ hb => .ite (spot_calls c e e' Fw H expandA C φ ho b.1.1 fun pk => closed_calls _ (hg _) (hb pk)) (Prog.Calls.pure _ _)) h
section General
variable {Q σ τ : Type} {R : Q → Type}
/-- What follows the first stage. -/
def restAt (J : Set ℕ) (r : (ℕ × B.σ) × List ℕ) : Prog X.O X.RO Prop :=
  if r.1.1 ∈ J ∧ r.1.1 ∉ r.2 then spot c e e' Fw H expandA C φ r.1.1 fun pk => closed r.1.1 (p r.1.2 pk) else pure False
theorem spotted_serve (J : Set ℕ) (h : (x : X.O) → σ → Prog Q R (X.RO x × σ)) (s : σ) :
    Prod.fst <$> (spotted c e e' Fw H expandA C φ J B p).serve h s =
      B.one.serve h s >>= fun r => Prod.fst <$> (restAt c e e' Fw H expandA C φ B p J r.1).serve h r.2 := by
  rw [spotted, serve_seq, map_bind]; rfl
theorem spotted_sum (E : Env Q R) (J : Finset ℕ) (h : (x : X.O) → σ → Prog Q R (X.RO x × σ)) (s : σ) :
    E.Pr (Prod.fst <$> (spotted c e e' Fw H expandA C φ J B p).serve h s) ≤
      ∑ j ∈ J, E.Pr (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve h s) := by
  have := pr_split E (B.one.serve h s) (fun J r => Prod.fst <$> (restAt c e e' Fw H expandA C φ B p J r.1).serve h r.2)
    (fun r => r.1.1.1) J fun r => ?_
  · rw [spotted_serve]
    exact this.trans_eq (Finset.sum_congr rfl fun j _ => by rw [spotted_serve])
  by_cases i : r.1.1.1 ∈ (J : Set ℕ) ∧ r.1.1.1 ∉ r.1.2
  · exact .inr ⟨i.1, by rw [restAt, if_pos i, restAt, if_pos ⟨rfl, i.2⟩]⟩
  · exact .inl (by rw [restAt, if_neg i]; rfl)
theorem spotted_split {j : ℕ} {h : (x : X.O) → σ → Prog Q R (X.RO x × σ)} {h' : (x : X.O) → τ → Prog Q R (X.RO x × τ)} (abs : τ → σ)
    {Inv : τ → Prop} (hg : Guarded X (opensAt X j)) (hs : ∀ x, (X.guard (· = j) x).Calls (opensAt X j) 0)
    (hu : Unread X (opensAt X j))
    (step : ∀ x t, opensAt X j x = false → Inv t → (fun r => (r.1, abs r.2)) <$> h' x t = h x (abs t))
    (keep : ∀ x t, opensAt X j x = false → Inv t → Leaves (fun r => Inv r.2) (h' x t)) {t : τ} (ht : Inv t) :
    (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve h (abs t)).Below
      (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve h' t) := by
  let note : (x : X.O) → List ℕ → Prog X.O X.RO (X.RO x × List ℕ) :=
    fun x opened => (·, (X.opens x).toList ++ opened) <$> X.guard (fun _ => False) x
  let rest := restAt c e e' Fw H expandA C φ B p {j}
  have kept : ∀ {α : Type} {p : Prog X.O X.RO α}, p.Calls (opensAt X j) 0 → ∀ t, Inv t → Leaves (fun r => Inv r.2) (p.serve h' t) :=
    fun hp t ht => leaves_mono (leaves_serve_calls (Inv := fun m t => m = 0 ∧ Inv t) (fun x t m hm hi =>
      leaves_mono (keep x t (by simpa [hi.1] using hm) hi.2) fun r hr => ⟨by rw [hi.1, Nat.zero_sub], hr⟩) hp ⟨rfl, ht⟩)
      fun r ⟨_, hr⟩ => hr.2
  have dead : ∀ (p : Prog X.O X.RO (ℕ × B.σ)) S, j ∈ S → Leaves Not (p.serve note S >>= rest) := fun p S hS =>
    leaves_bind (leaves_serve (Inv := (j ∈ ·)) (fun x S hS => leaves_map _
      (leaves_all (P := fun _ => j ∈ (X.opens x).toList ++ S) (fun _ => List.mem_append_right _ hS) _)) p hS)
      fun r hr => by
        simp only [rest]
        rw [restAt, if_neg fun h => h.2 (h.1 ▸ hr)]
        exact not_false
  suffices ∀ (p : Prog X.O X.RO (ℕ × B.σ)) S t, Inv t → (Prod.fst <$> (p.serve note S >>= rest).serve h (abs t)).Below
      (Prod.fst <$> (p.serve note S >>= rest).serve h' t) from this B.first [] t ht
  intro p
  induction p using Prog.induction_do with
  | hp a =>
    intro S t ht
    have : (rest (a, S)).Calls (opensAt X j) 0 := by
      simp only [rest, restAt]
      split
      · next hk =>
        obtain rfl : a.1 = j := hk.1
        exact spot_calls c e e' Fw H expandA C φ hu _ fun pk =>
          closed_calls _ (o := fun _ => false) hs (Prog.Calls.of_le (by rintro (_ | _) h <;> exact h) (.none _ _))
      · trivial
    refine .of_same (.of_eq ?_)
    rw [serve_pure, pure_bind, ← serve_abs_clear abs step keep this ht, Functor.map_map]
  | hs β l k ih =>
    intro S t ht
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, map_bind] at ih ⊢
    exact .right _ fun b => ih b S t ht
  | hc x k ih =>
    intro S t ht
    by_cases hx : X.opens x = some j
    · refine (below_of_leaves.2 (leaves_map _ (leaves_served ?_ _ _))).trans (false_below _)
      rw [serve_seq, serve_call, bind_assoc]
      exact leaves_bind (leaves_map _ (leaves_all (P := fun r => j ∈ (X.opens x).toList ++ S) (fun _ => by simp [hx]) _))
        fun r hr => dead _ _ hr
    · have h0 : (X.guard (fun _ => False) x).Calls (opensAt X j) 0 := (hg _ x).mono (by simp [opensAt, hx])
      simp only [note, serve_seq, serve_call, bind_map_left, bind_assoc, map_bind] at ih ⊢
      rw [← serve_abs_clear abs step keep h0 ht, bind_map_left]
      exact below_leaves (kept h0 t ht) fun r hr => ih r.1 _ r.2 hr
omit B p in
theorem spot_passes {X' : _root_.Nunatak.Whole.Runs L} {K : (x : X.O) → σ → Prog X'.O X'.RO (X.RO x × σ)} {j k : ℕ}
    (h : Passes X X' K j k) (p : Nunatak.Key → BothProg X F M (.plain H expandA) α) (s : σ) :
    Prod.fst <$> (spot c e e' Fw H expandA C φ j p).serve K s =
      spot (X := X') c e e' Fw H expandA C φ k fun pk => Prod.fst <$> (p pk).serve (beside K) s := by
  simp only [spot, serve_seq, h.share, bind_map_left, map_bind]
  congr 1; funext u; congr 1; funext v
  rcases u with _ | u <;> rcases v with _ | v
  iterate 3 rfl
  dsimp only
  split
  · rw [← h.handed, serve_map, Functor.map_map, Functor.map_map]
  · rfl
end General

/-! ## The planted key -/

variable {Y S : Type} [Fintype Y] [Nonempty Y] (prf : PairKey → Name → Y × KRec G) {raw : Y → Raw L}
  (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S)) (j : ℕ)
/-- The batches on a program with no outer call, with the honest pair's bytes random, and the test. -/
def secondAt (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
    (q : Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) α) : Prog Empty (fun _ => Unit) Prop :=
  aside (fun _ => unif (Raw L)) ((fun r => φ r.1.1 ∧ ¬ r.1.2.2 ∧ ¬ r.2) <$> (batches c Fw H expandA C a s piece keys
    (q.via fun y => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr y))).serve (readOne e e') False)
/-- The second stage with key generation played below it. -/
def playedTwo (pk : Nunatak.Key) (x : B.σ) (s : S × KeyState G κ Y × KeyTable G κ) :
    Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) α :=
  Prod.fst <$> (closed j (p x pk)).serve (fun
    | .inl y, s => played c prf expandA front pk y s
    | .inr y, s => (·, s) <$> call (R := BatchReply F M (.plain H expandA)) y) s
/-- The byte game with random bytes and the test, for the key v. -/
def guessed (s₀ : S) (v : (Rho × Mat) × Pair) : Prog Empty (fun _ => Unit) Prop := do
  let (r, u) ← (B.one.serve front s₀).serve (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (([], fun _ => .init), fun _ => none)
  if r.1.1.1 = j ∧ r.1.1.1 ∉ r.1.2 ∧ ∀ i ≠ c, (idealShare c (u.1.2 0) i).isSome then
    secondAt c e e' Fw H expandA C φ v.1 v.2 (idealPieces c v.2 (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
      (playedTwo c H expandA B p prf front j (v.1, image v.1.2 v.2) r.1.1.2 (r.2, u))
  else pure False
variable {front j} (hf : Front raw front j) (hr : (unif Y).map raw = unif (Raw L))
include hf
omit [EarlyRule] [Fintype Y] [Nonempty Y] in
theorem closed_blind (k) (q : BothProg X F M (.plain H expandA) α) (st) :
    (Prod.fst <$> (closed k q).serve (beside front) st : BothProg (inner G κ raw) F M (.plain H expandA) α).Calls
      (Sum.elim isRead fun _ => false) 0 := by
  rw [closed, serve_via]
  refine Prog.Calls.map (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun y u => ?_) (.none _ _) _)
  rcases y with y | y
  · dsimp only
    rw [beside_inl]
    exact calls_inl (hf.blind ..)
  · exact Prog.Calls.call_zero rfl _ |>.map
include hr
theorem spot_below {a : Rho × Mat} (ha : a.2 = expandA a.1) {s : Pair} (hs : s ∈ Stock.key.support) (x : B.σ) (st : S)
    (u : KeyState G κ Y × KeyTable G κ) :
    (Prod.fst <$> (spot (X := inner G κ raw) c e e' Fw H expandA C φ 0 fun pk =>
        Prod.fst <$> (closed j (p x pk)).serve (beside front) st).serve
        (playedWith c prf expandA (a, image a.2 s) s) (filled a s (fun _ => none) u)).Below
      (if ∀ i ≠ c, (idealShare c (u.1.2 0) i).isSome then
        secondAt c e e' Fw H expandA C φ a s (idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
          (playedTwo c H expandA B p prf front j (a, image a.2 s) x (st, u)) else pure False) := by
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  have h3 : ∀ i ≠ c, i = c + 1 ∨ i = c + 2 := (by decide : ∀ c i : Party, i ≠ c → i = c + 1 ∨ i = c + 2) c
  unfold spot
  simp only [serve_seq, share_played c prf expandA _ _ _ h1, share_played c prf expandA _ _ _ h2, pure_bind]
  simp only [filled, share_fill]
  by_cases k1 : Keeps (u.1.2 0) (c + 1) <;> by_cases k2 : Keeps (u.1.2 0) (c + 2) <;> simp only [k1, k2, if_true, if_false]
  iterate 1 rotate_left
  iterate 3 exact false_below _
  have held : Nunatak.Whole.Held c u.1.2 := ⟨k1.2.1, fun i hi => by rcases h3 i hi with rfl | rfl; exacts [k1.2.2, k2.2.2]⟩
  have e2 : (playedTwo c H expandA B p prf front j (a, image a.2 s) x (st, u)).via
      (fun y => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr y)) =
      Prod.fst <$> (Prod.fst <$> (closed j (p x (a, image a.2 s))).serve (beside front) st :
        BothProg (inner G κ raw) F M (.plain H expandA) α).serve (beside (playedWith c prf expandA (a, image a.2 s) 0)) u := by
    rw [playedTwo, via_map, via_serve, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
    congr 2; funext y v
    rcases y with y | y
    · simp only [played_serve, shut_via, beside, beside_inl, via_eq_shut, shut_map, via_map]
    · rfl
  rw [if_pos (agree_shareOf c expandA ha hs _),
    if_pos fun i hi => (share_isSome c _ _).2 (by rcases h3 i hi with rfl | rfl; exacts [k1, k2]), secondAt, e2, ← batches_serve]
  refine Prog.Below.trans ?_ (aside_raw raw hr _)
  refine Prog.Below.trans (.of_same (.of_eq ?_)) (aside_early 0 _)
  rw [handed, pieces_shareOf, keyOf_ideal c hs, serve_map, serve_seq, pairKeys_played, pure_bind]
  refine (congrArg (fun p => _ <$> _ <$> p) (both_fill c prf expandA a (image a.2 s) s raw _ u held 0 _)).trans ?_
  simp only [map_bind]
  congr 1; funext r
  have pf := pair_fill c prf expandA a (image a.2 s) s raw e e' (batches_calls c Fw H expandA C a s
    (idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
    (closed_blind H expandA hf j (p x (a, image a.2 s)) st)) u held r.2 False
  have pf' := congrArg ((fun r => φ r.1.1 ∧ ¬ r.1.2.2 ∧ ¬ r.2) <$> ·) pf
  simp only [Functor.map_map, via_map, serve_map, ne_eq, not_true] at pf' ⊢
  exact pf'
theorem spotted_below (s₀ : S) {a : Rho × Mat} (ha : a.2 = expandA a.1) {s : Pair} (hs : s ∈ Stock.key.support) :
    (Prod.fst <$> (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve front s₀).serve
      (playedWith c prf expandA (a, image a.2 s) s) (([], fun _ => .init), fun _ => none)).Below
      (guessed c e e' Fw H expandA C φ B p prf front j s₀ (a, s)) := by
  have e0 : ((([], fun _ => .init), fun _ => none) : KeyState G κ Y × KeyTable G κ) =
      filled a s (fun _ => none) (([], fun _ => .init), fun _ => none) := by
    simp only [filled, fill]; congr 2; exact (update_eq_self 0 _).symm
  rw [spotted_serve, guessed, serve_seq, map_bind]
  conv_lhs => rw [e0, blind_fill _ _ _ _ _ _ _ (one_blind H expandA B hf s₀), bind_map_left]
  refine Prog.Below.right _ fun ⟨⟨⟨⟨k, x⟩, opened⟩, st⟩, u⟩ => ?_
  dsimp only
  unfold restAt
  by_cases z : k = j ∧ k ∉ opened
  · obtain ⟨rfl, ho⟩ := z
    rw [if_pos ⟨rfl, ho⟩, spot_passes c e e' Fw H expandA C φ hf.passes]
    simp only [ho, not_false_iff, true_and]
    exact spot_below c e e' Fw H expandA C φ B p prf hf hr ha hs x st u
  · rw [if_neg (c := k ∈ ({j} : Set ℕ) ∧ _) z]
    exact false_below _
theorem spotted_le (s₀ : S) : idealPr prf c expandA
      (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve front s₀ : KeyProg G κ Y Prop) ≤
    Env.closed.Pr (sample (keyLaw expandA) >>= guessed c e e' Fw H expandA C φ B p prf front j s₀) := by
  rw [idealPr, idealGame, (((early_host c prf expandA).run _ _).map Prod.fst).pr, pr_random]
  refine Prog.Below.pr ?_ _
  generalize hA : (Prod.fst <$> (spotted c e e' Fw H expandA C φ {j} B p).serve front s₀ : KeyProg G κ Y Prop) = A
  simp only [serve_map, serve_seq, serve_sample, bind_map_left, map_bind, Functor.map_map, serve_serve_pair]
  refine below_sample _ fun v hv => ?_
  obtain ⟨a, s⟩ := v
  replace hv : (a, s) ∈ (keyLaw expandA).support := hv
  obtain ⟨ρ, -, hρ⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain ⟨s', hs', e1⟩ := (PMF.mem_support_map_iff _ _ _).1 hρ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  subst hA
  exact spotted_below c e e' Fw H expandA C φ B p prf hf hr s₀ rfl hs'

end Refine.Nunatak.Joined
