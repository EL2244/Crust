import Nunatak.Whole.Proof.Calls
import Common.Tools.Norm
/-! # The planted key

Over ideal key generation below a front, a win on run `j` is a win of the byte game with random bytes for the honest pair. -/
noncomputable section
namespace Nunatak.Whole
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L : ℕ} {Y S : Type} [Fintype Y] [Nonempty Y] {X : Runs L}
  (c : Party) (prf : PairKey → Name → Y × KRec G) (H : Bytes → Out) (expandA : Rho → Mat) (C : Wire.Code F M L)

/-! ## The shares of the ideal game -/
/-- Party `i` of a run may keep its share. -/
def Keeps {Y : Type} (ir : IRun Y) (i : Party) : Prop := ir.key.isSome ∧ ir.named.isSome ∧ ir.kept i
theorem share_isSome {Y : Type} (ir : IRun Y) (i : Party) : (idealShare c ir i).isSome ↔ Keeps ir i := by
  obtain ⟨_ | k, _ | n, kept, T⟩ := ir <;> simp [idealShare, Keeps]
/-- The share of party `i` of the key `s`. -/
def shareOf (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (i : Party) : Share :=
  ⟨fun p => if p = i then 0 else idealPieces c s named p, (a, image a.2 s)⟩
theorem share_fill {Y : Type} (a s) (τ : Sid → Option Y) (f : ℕ → IRun Y) (i : Party) :
    idealShare c (fill a s τ f 0) i =
      if Keeps (f 0) i then some (shareOf c a s (((f 0).named.map Prod.fst).getD 0) i) else none := by
  rw [fill_self]
  obtain ⟨_ | k, _ | n, kept, T⟩ := f 0 <;> simp [idealShare, Keeps, shareOf]
theorem pieces_shareOf (a s named) : piecesOf c (shareOf c a s named (c + 1)) (shareOf c a s named (c + 2)) = idealPieces c s named := by
  funext p
  have h : c + 1 ≠ c + 2 := by simp
  simp only [piecesOf, shareOf]
  split
  · rw [if_neg (‹p = c + 1› ▸ h)]
  · rfl
theorem keyOf_ideal {s : Pair} (hs : s ∈ Stock.key.support) (named) : keyOf (idealPieces c s named) = s := by
  have e : ∑ p, idealPieces c s named p = (modq s.1, modq s.2) := by
    rw [idealPieces, Finset.sum_update_of_mem (Finset.mem_univ c), Finset.sdiff_singleton_eq_erase, sub_add_cancel]
  have h := Stock.key_short hs
  rw [keyOf, e, centred_modq _ (h.1.trans (by decide)), centred_modq _ (h.2.trans (by decide))]
theorem agree_shareOf {a : Rho × Mat} (ha : a.2 = expandA a.1) {s : Pair} (hs : s ∈ Stock.key.support) (named) :
    Agree c expandA (shareOf c a s named (c + 1)) (shareOf c a s named (c + 2)) := by
  have h1 : c ≠ c + 1 := by simp
  have h2 : c ≠ c + 2 := (by decide : ∀ c : Party, c ≠ c + 2) c
  simp only [Agree, pieces_shareOf, keyOf_ideal c hs]
  exact ⟨rfl, ha, by simp only [shareOf, if_neg h1, if_neg h2], (Stock.key_short hs).1, (Stock.key_short hs).2, rfl⟩
/-- The pair keys as the simulator's honest parties hold them. -/
def keysAt (u : KeyState G κ Y × KeyTable G κ) : Party → PairKey := fun p =>
  (if p = c + 1 then ((u.1.1[0]?).bind fun sr => linkOf c sr.run (c + 2)).map Prod.snd
    else ((u.1.1[0]?).bind fun sr => linkOf c sr.run (c + 1)).map Prod.snd).getD 0
variable (raw : Y → Raw L)
theorem pairKeys_played (pk d) (u : KeyState G κ Y × KeyTable G κ) :
    (pairKeys (X := inner G κ raw) c 0).serve (playedWith c prf expandA pk d) u = pure (keysAt c u, u) := rfl
theorem share_played (pk d) (i : Party) (hi : i ≠ c) (u : KeyState G κ Y × KeyTable G κ) :
    (askKey (.share 0 i)).serve (playedWith c prf expandA pk d) u = pure (idealShare c (u.1.2 0) i, u) := by
  simp only [askKey, serve_call, playedWith, plantedHost, idealHost, if_neg hi]; rfl

variable (front : (x : X.O) → S → KeyProg G κ Y (X.RO x × S))
/-- The front passes the reads of run `j` on as reads of run 0, and reads no share and no record for a call of the forger. -/
structure Front (j : ℕ) : Prop where
  passes : Passes X (inner G κ raw) front j 0
  blind : ∀ shut x s, ((X.guard shut x).serve front s).Calls isRead 0
theorem serve_played {Q α : Type} {R : Q → Type} (pk) (p : Prog X.O X.RO α) (st : S) (u) :
    p.serve (played (R := R) c prf expandA front pk) (st, u) =
      shut ((fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve front st).serve (playedWith c prf expandA pk 0) u) := by
  rw [serve_serve_pair, Functor.map_map, shut_map, shut, via_serve]
  refine (id_map _).symm.trans ?_
  congr 2
  funext x v
  exact played_serve ..

variable (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (B : Forger X F M (.plain H expandA))
/-- The second stage over the front. -/
def twoOn (k : ℕ) (x : B.σ) (st : S) (pk : Nunatak.Key) (b : Bool) : BothProg (inner G κ raw) F M (.plain H expandA) (Bytes × Sig) :=
  Prod.fst <$> (B.two k x pk b).serve (beside front) st
variable {raw front} {j : ℕ} (hf : Front raw front j)
section Blind
include hf
omit [Fintype Y] [Nonempty Y]
theorem one_blind (s₀ : S) : (B.one.serve front s₀).Calls isRead 0 := by
  rw [Forger.one, serve_serve_pair]
  refine Prog.Calls.map (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun x u => ?_) (.none _ _) _)
  rw [serve_map]
  exact (hf.blind ..).map.map
theorem two_blind (k x st pk b) : (twoOn H expandA raw front B k x st pk b).Calls (Sum.elim isRead fun _ => false) 0 := by
  rw [twoOn, Forger.two, serve_via]
  refine Prog.Calls.map (Prog.Calls.serve (k := 0) (o := fun _ => false) (m := 0) (fun y u => ?_) (.none _ _) _)
  rcases y with y | y
  · dsimp only
    rw [beside_inl]
    exact calls_inl (hf.blind ..)
  · exact Prog.Calls.call_zero rfl _ |>.map
end Blind

variable [EarlyRule] (strong : Bool) (s₀ : S) (hr : (unif Y).map raw = unif (Raw L))
include hf hr
/-- **After the first stage**, on run `j`, which the forger did not open. -/
theorem after_below {a : Rho × Mat} (ha : a.2 = expandA a.1) {s : Pair} (hs : s ∈ Stock.key.support) (x : B.σ) {opened : List ℕ}
    (ho : j ∉ opened) (st : S) (u : KeyState G κ Y × KeyTable G κ) :
    (Prod.fst <$> (after c e e' Fw H expandA C strong 0 (twoOn H expandA raw front B j x st)).serve
        (playedWith c prf expandA (a, image a.2 s) s) (filled a s (fun _ => none) u)).Below
      (second c Fw H expandA C e e' strong a s (idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
        ((toBytes c prf expandA front s₀ H j B).rest ((a, image a.2 s), ((j, x), opened), st, u))) := by
  have h1 : c + 1 ≠ c := by simp
  have h2 : c + 2 ≠ c := (by decide : ∀ c : Party, c + 2 ≠ c) c
  have h3 : ∀ i ≠ c, i = c + 1 ∨ i = c + 2 := (by decide : ∀ c i : Party, i ≠ c → i = c + 1 ∨ i = c + 2) c
  have lone : ¬ (Keeps (u.1.2 0) (c + 1) ∧ Keeps (u.1.2 0) (c + 2)) → (Prod.fst <$>
      ((fun r => verdict H (.of a (image a.2 s)) r.1 r.2) <$>
        alone H expandA (twoOn H expandA raw front B j x st (a, image a.2 s) false)).serve
          (playedWith c prf expandA (a, image a.2 s) s) (filled a s (fun _ => none) u)).Below
      (second c Fw H expandA C e e' strong a s (idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
        ((toBytes c prf expandA front s₀ H j B).rest ((a, image a.2 s), ((j, x), opened), st, u))) := fun hk => by
    have e1 : (toBytes c prf expandA front s₀ H j B).rest ((a, image a.2 s), ((j, x), opened), st, u) = shut (Prod.fst <$>
        (alone H expandA (twoOn H expandA raw front B j x st (a, image a.2 s) false)).serve
          (playedWith c prf expandA (a, image a.2 s) 0) u) := by
      refine (if_neg fun h => hk ⟨(share_isSome c _ _).1 (h.2.2 _ h1), (share_isSome c _ _).1 (h.2.2 _ h2)⟩).trans ?_
      rw [serve_played, alone_serve, ← shut_map, Functor.map_map]
      simp only [twoOn, alone, via_map, aside_map, serve_map, Functor.map_map]
    refine .of_same (.of_eq ?_)
    rw [e1, second, shut_via, batches_shut, serve_map, serve_map, shut_serve,
      blind_fill c prf expandA a _ s _ (alone_calls H expandA (two_blind H expandA B hf ..))]
    simp only [Functor.map_map]
    rw [aside_map, ← bind_pure (shut _), aside_shut, shut_self]
    simp only [aside_pure, bind_pure, Functor.map_map]
    congr 1; funext r
    cases strong <;> simp [won]
  rw [after_eq]
  simp only [serve_seq, share_played c prf expandA _ _ _ h1, share_played c prf expandA _ _ _ h2, pure_bind]
  simp only [filled, share_fill]
  by_cases k1 : Keeps (u.1.2 0) (c + 1) <;> by_cases k2 : Keeps (u.1.2 0) (c + 2) <;> simp only [k1, k2, if_true, if_false]
  · have held : Held c u.1.2 := ⟨k1.2.1, fun i hi => by rcases h3 i hi with rfl | rfl; exacts [k1.2.2, k2.2.2]⟩
    have e2 : ((toBytes c prf expandA front s₀ H j B).rest ((a, image a.2 s), ((j, x), opened), st, u)).via
        (fun y => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr y)) =
        Prod.fst <$> (twoOn H expandA raw front B j x st (a, image a.2 s) true).serve
          (beside (playedWith c prf expandA (a, image a.2 s) 0)) u := by
      simp only [toBytes]
      rw [if_pos ⟨trivial, ho, fun i hi => (share_isSome c _ _).2 (by rcases h3 i hi with rfl | rfl; exacts [k1, k2])⟩, via_map,
        via_serve, twoOn, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
      congr 2; funext y v
      rcases y with y | y
      · simp only [played_serve, shut_via, beside, beside_inl, via_eq_shut, shut_map, via_map]
      · rfl
    rw [if_pos (agree_shareOf c expandA ha hs _), second, e2, ← batches_serve]
    refine Prog.Below.trans ?_ (aside_raw raw hr _)
    refine Prog.Below.trans (.of_same (.of_eq ?_)) (aside_early 0 _)
    rw [handed, pieces_shareOf, keyOf_ideal c hs, serve_map, serve_seq, pairKeys_played, pure_bind]
    refine (congrArg (fun p => _ <$> _ <$> p) (both_fill c prf expandA a (image a.2 s) s raw _ u held 0 _)).trans ?_
    simp only [map_bind]
    congr 1; funext r
    have pf := pair_fill c prf expandA a (image a.2 s) s raw e e' (batches_calls c Fw H expandA C a s
      (idealPieces c s (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
      (two_blind H expandA B hf j x st (a, image a.2 s) true)) u held r.2 False
    have pf' := congrArg (won H strong (.of a (image a.2 s)) <$> ·) pf
    simp only [Functor.map_map, via_map, serve_map, ne_eq, not_true] at pf' ⊢
    exact pf'
  · exact lone fun h => k2 h.2
  · exact lone fun h => k1 h.1
  · exact false_below _
omit hr in
theorem outer_front : Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀ = B.one.serve front s₀ >>= fun r =>
    if r.1.1.1 = j ∧ r.1.1.1 ∉ r.1.2 then after c e e' Fw H expandA C strong 0 (twoOn H expandA raw front B j r.1.1.2 r.2)
    else pure False := by
  rw [outer, serve_seq, map_bind]
  congr 1; funext ⟨⟨⟨k, x⟩, opened⟩, st⟩
  by_cases h : k = j ∧ k ∉ opened
  · obtain ⟨rfl, h⟩ := h
    simp only [Set.mem_singleton_iff, h, not_false_iff, and_self, if_true]
    exact hf.passes.after ..
  · simp only [Set.mem_singleton_iff, h, if_false]; rfl
omit hf hr in
variable (front j) in
/-- The byte game with random bytes, for the key `v`. -/
def guessAt (v : (Rho × Mat) × Pair) : Prog Empty (fun _ => Unit) Prop := do
  let (r, u) ← (B.one.serve front s₀).serve (playedWith c prf expandA (v.1, image v.1.2 v.2) 0) (([], fun _ => .init), fun _ => none)
  second c Fw H expandA C e e' strong v.1 v.2 (idealPieces c v.2 (((u.1.2 0).named.map Prod.fst).getD 0)) (keysAt c u)
    ((toBytes c prf expandA front s₀ H j B).rest ((v.1, image v.1.2 v.2), r.1, r.2, u))
theorem at_below {a : Rho × Mat} (ha : a.2 = expandA a.1) {s : Pair} (hs : s ∈ Stock.key.support) :
    (Prod.fst <$> (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀).serve
      (playedWith c prf expandA (a, image a.2 s) s) (([], fun _ => .init), fun _ => none)).Below
      (guessAt c prf H expandA C front e e' Fw B j strong s₀ (a, s)) := by
  have e0 : ((([], fun _ => .init), fun _ => none) : KeyState G κ Y × KeyTable G κ) =
      filled a s (fun _ => none) (([], fun _ => .init), fun _ => none) := by
    simp only [filled, fill]; congr 2; exact (update_eq_self 0 _).symm
  rw [outer_front c H expandA C e e' Fw B hf, guessAt, serve_seq, map_bind]
  conv_lhs => rw [e0, blind_fill _ _ _ _ _ _ _ (one_blind H expandA B hf s₀), bind_map_left]
  refine Prog.Below.right _ fun ⟨⟨⟨⟨k, x⟩, opened⟩, st⟩, u⟩ => ?_
  dsimp only
  split
  · obtain ⟨rfl, ho⟩ := ‹k = j ∧ k ∉ opened›
    exact after_below c prf H expandA C e e' Fw B hf strong s₀ hr ha hs x ho st u
  · exact false_below _
theorem at_le : idealPr prf c expandA (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀ : KeyProg G κ Y Prop) ≤
    Env.closed.Pr (sample (keyLaw expandA) >>= guessAt c prf H expandA C front e e' Fw B j strong s₀) := by
  rw [idealPr, idealGame, (((early_host c prf expandA).run _ _).map Prod.fst).pr, pr_random]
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
  exact at_below c prf H expandA C e e' Fw B hf strong s₀ hr rfl hs'
omit hr in
theorem open_guess : (rawGame e e' (.plain H expandA) (corrupt c) C Fw strong (toBytes c prf expandA front s₀ H j B)).Same
    (sample (keyLaw expandA) >>= guessAt c prf H expandA C front e e' Fw B j strong s₀) := by
  rw [open_eq]
  refine Prog.Same.trans ?_ (Prog.Same.sample_bind _ _ _).symm
  refine Prog.Same.right (sample (unif Rho)) fun ρ => Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm
  refine Prog.Same.right _ fun s => .of_eq ?_
  have e1 : ∀ {β γ : Type} (f : _ → β) (g : β → Prog Empty (fun _ => Unit) γ), ((do let r ← B.one; pure (r, ← pairKeys c j)).serve
      (played (κ := κ) c prf expandA front ((ρ, expandA ρ), image (expandA ρ) s)) (s₀, ([], fun _ => .init), fun _ => none) >>=
        fun r => pure (f r)) >>= g = (B.one.serve front s₀).serve (playedWith c prf expandA ((ρ, expandA ρ), image (expandA ρ) s) 0)
          (([], fun _ => .init), fun _ => none) >>= fun r => g (f ((r.1.1, keysAt c r.2), r.1.2, r.2)) := fun f g => by
    rw [serve_played, shut_self]
    simp only [serve_seq, hf.passes.pairKeys, bind_map_left, serve_map, pairKeys_played, bind_assoc, pure_bind, serve_pure,
      map_bind, map_pure]
  exact e1 _ _
/-- **The planted key**, below any front. -/
theorem plants_of {N : ℕ} (hN : B.BatchCalls (Wire.back FAsk.isRead) N) :
    idealPr prf c expandA (Prod.fst <$> (outer c e e' Fw H expandA C strong {j} B).serve front s₀ : KeyProg G κ Y Prop) ≤
      (World.plain H expandA).Pr (aside (fun _ => unif (Wire.Record F M L))
        (Wire.openProg (.plain H expandA) (corrupt c) C Fw strong (toBytes c prf expandA front s₀ H j B))) + N / 2 ^ 304 :=
  (at_le c prf H expandA C e e' Fw B hf strong s₀ hr).trans (((open_guess c prf H expandA C e e' Fw B hf strong s₀).pr
    Env.closed).ge.trans (raw_le e e' _ C Fw strong (toBytes_calls c H expandA prf front s₀ j B hN)))
end Nunatak.Whole
