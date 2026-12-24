import Nunatak.Band.Proof.Protocol.CoupleStep1
/-! # The step that settles an attempt is coupled

The lazy parties draw the hidden nonce piece and dither within the fiber of the rounding, then the offsets, and run the
attempt; the online game draws the same. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete lacking)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Settle
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- The lazy parties' step that settles attempt `j`: a draw of the hidden piece and dither, then the ideal step. -/
theorem lazy_settle (j : ℕ) (i : Signer) (msg : Bytes) (u : State M × Extra M) (t : AttemptRec M)
    (ht : u.1.attempts[j]? = some t) (hS : Settles c (.step1 j i msg) u.1 j) (ho : Open c t) :
    lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step1 j i msg)) u =
      (fiberOf c t).bind fun x => (unif Dither).bind fun d =>
        hostIX H E c a s (piecesOf s c named) (.inr (.step1 j i msg))
          (mapAt (onlyAt j (·.hide c (hiddenHid a.2 c t x d))) u.1, u.2) := by
  simp only [lazyHost, touched]
  rw [if_pos hS]
  simp only [kAt, ht, Option.elim, aKernel, if_pos ho, PMF.bind_bind, PMF.bind_map]
  rfl

theorem mapAt_set (st : State M) (j : ℕ) (g : AttemptRec M → AttemptRec M) (y : AttemptRec M) :
    (mapAt (onlyAt j g) st).attempts.set j y = st.attempts.set j y := by
  apply List.ext_getElem (by simp [mapAt])
  intro k h1 h2
  simp only [List.getElem_set]
  split
  · rfl
  · simp only [mapAt, List.getElem_mapIdx, onlyAt]; rename_i hk; rw [if_neg (Ne.symm hk)]

@[simp] theorem hide_roles' (t : AttemptRec M) (h : Hid M) : (t.hide c h).roles = t.roles := rfl
@[simp] theorem hide_message' (t : AttemptRec M) (h : Hid M) : (t.hide c h).message = t.message := rfl

theorem hide_X_J (t : AttemptRec M) (x : NoncePiece) (d : Dither) :
    (t.hide c (hiddenHid a.2 c t x d)).X (lackedBy (c.role t.roles)) = x := by
  show update t.X (t.hidden c) (hiddenHid a.2 c t x d).1 (t.hidden c) = x
  rw [update_self, hiddenHid_1]

theorem hide_u_J (t : AttemptRec M) (x : NoncePiece) (d : Dither) :
    (t.hide c (hiddenHid a.2 c t x d)).u (lackedBy (c.role t.roles)) = d := by
  show update t.u (t.hidden c) (hiddenHid a.2 c t x d).2.1 (t.hidden c) = d
  rw [update_self, hiddenHid_2]

theorem hide_omega (t : AttemptRec M) (x : NoncePiece) (d : Dither) (k : Signer) :
    ((t.hide c (hiddenHid a.2 c t x d)).own k).2 = (t.own k).2 := by
  show (if pieceOf k = t.hidden c then (hiddenHid a.2 c t x d).2.2.1 else t.own k).2 = _
  split
  · rename_i hk
    by_cases hJ : t.hidden c = 2
    · rw [hJ] at hk; fin_cases k <;> simp_all
    · rw [hiddenHid_own hJ]
      have : k = holder (t.hidden c) := (pieceOf_eq_iff hJ k).1 hk
      rw [this]
  · rfl

/-- The ideal step that settles attempt `j`, at the state whose attempt `j` holds a drawn hidden piece. -/
theorem ideal_settle_prog (j : ℕ) (i : Signer) (msg : Bytes) (st : State M) (t : AttemptRec M)
    (ht : st.attempts[j]? = some t) (h1 : ¬ c.At t.roles (roleOf i) ∧ t.message i = none)
    (h2 : c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg) (x : NoncePiece) (d : Dither) :
    partiesI (PW H E) c a s (piecesOf s c named) (.inr (.step1 j i msg))
        (mapAt (onlyAt j (·.hide c (hiddenHid a.2 c t x d))) st) =
      (fun ζT : Offsets × Table =>
        ((some (if c.At t.roles (roleOf i.rev) then
          some ((t.hide c (hiddenHid a.2 c t x d)).own i, (t.hide c (hiddenHid a.2 c t x d)).tag i) else none) :
            Two (PW H E).R Ask.Reply (.inr (.step1 j i msg))),
          (⟨ζT.2, st.attempts.set j { { t.hide c (hiddenHid a.2 c t x d) with message := update t.message i (some msg) }
            with trueOffsets := ζT.1 },
            (msg, (settleV H E a.2 s (namedOf (piecesOf s c named) { t.hide c (hiddenHid a.2 c t x d) with
              message := update t.message i (some msg) } (t.hidden c) ζT.1) x d ζT.1
              (muOf H E (.of a (image a.2 s)) msg)).2) :: st.log⟩ : State M))) <$>
        (lookupI (decide (t.hidden c ≠ 2)) st.table (pointOf j t) : (PW H E).Prog (Offsets × Table)) := by
  have hg : (mapAt (onlyAt j (·.hide c (hiddenHid a.2 c t x d))) st).attempts[j]? =
      some (t.hide c (hiddenHid a.2 c t x d)) := by rw [mapAt_onlyAt_get, ht]; rfl
  have hpt : (j, fun k => ({ t.hide c (hiddenHid a.2 c t x d) with message := update t.message i (some msg) }.own k).2) =
      pointOf j t := by
    simp only [pointOf]; congr 1; funext k; exact hide_omega c a t x d k
  have h2' : c.At t.roles (roleOf i.rev) ∨ update t.message i (some msg) i.rev = some msg := by
    rwa [update_of_ne (rev_ne i)]
  simp only [partiesI, hg]
  rw [if_pos (by exact h1), if_pos (by exact h2')]
  simp only [digest_eq, settle_eq, pw_pure_bind, mapAt_table, mapAt_set, hpt, hide_roles', hide_message',
    hide_X_J, hide_u_J, mapAt_log]
  rfl

/-- What the simulator returns when it settles attempt `j`, for the online game's draws. -/
def simOut (v : SimState M × Log) (j : ℕ) (i : Signer) (msg : Bytes) (t' : AttemptRec M) (ζT0 : Offsets × Table)
    (x : NoncePiece) (d : Dither) (ζ : Offsets) :
    (Two (PW H E).R Ask.Reply (.inr (Ask.step1 (M := M) j i msg)) × SimState M) × Log :=
  let t'1 : AttemptRec M := { t' with message := update t'.message i (some msg) }
  let J := lackedBy (c.role t'.roles)
  let p : Point := (j, fun k => (t'.own k).2)
  let r := settleV H E a.2 s (namedOf named t'1 J ζT0.1) x d ζ (muOf H E (.of a (image a.2 s)) msg)
  let own : Signer → Eta × Omega := fun k =>
    if pieceOf k = J then (t'.maskedW1 - r.1.1.w1 - (t'.own k.rev).1, (t'.own k).2) else t'.own k
  let tag : Signer → M.F := fun k => if pieceOf k = J then M.tag (t'.key k) (own k) else t'.tag k
  ((some (if c.At t'.roles (roleOf i.rev) then some (own i, tag i) else none),
    ⟨⟨if ζT0.2 p = none then update ζT0.2 p (some r.1.1.offsets) else ζT0.2,
      v.1.st.attempts.set j { t'1 with own := own, tag := tag }, []⟩, update v.1.online j (some r.1)⟩), (msg, r.2) :: v.2)

/-- The simulator's step that settles attempt `j`, above the online game. -/
theorem sim_settle_prog (j : ℕ) (i : Signer) (msg : Bytes) (v : SimState M × Log) (t' : AttemptRec M)
    (ht' : v.1.st.attempts[j]? = some t') (h1 : ¬ c.At t'.roles (roleOf i) ∧ t'.message i = none)
    (h2 : c.At t'.roles (roleOf i.rev) ∨ update t'.message i (some msg) i.rev = some msg) :
    (simulator (PW H E) c a (image a.2 s) named (.inr (.step1 j i msg)) v.1).serve (onlineHost H E a s) v.2 =
      ((if lackedBy (c.role t'.roles) = 2 then lookup v.1.st.table (j, fun k => (t'.own k).2)
          else pure (0, v.1.st.table)) : (PW H E).Prog (Offsets × Table)) >>= fun ζT0 =>
        sample (given (unif NoncePiece) fun y => gOf (update t'.X (lackedBy (c.role t'.roles)) y) = t'.g) >>= fun x =>
        sample (unif Dither) >>= fun d =>
        sample (if lackedBy (c.role t'.roles) = 2 then PMF.pure ζT0.1 else unif Offsets) >>= fun ζ =>
        pure (simOut H E c a s named v j i msg t' ζT0 x d ζ) := by
  simp only [simulator, ht']
  rw [if_pos h1, if_pos h2]
  by_cases hJ : lackedBy (c.role t'.roles) = 2
  · simp only [simOut, hJ, if_true, serve_seq, serve_lookup, serve_pure, serve_call, onlineHost, attempt, settle_eq,
      digest_eq, pw_pure_bind, LowerBounds.Exact.prog_bind_map, bind_assoc, Named.draw, namedOf]
    rfl
  · simp only [simOut, hJ, if_false, serve_seq, serve_pure, serve_call, onlineHost, attempt, settle_eq, digest_eq,
      pw_pure_bind, bind_assoc, Named.draw, namedOf]
end Settle

/-! ## The coupling of three draws -/

/-- Two programs that make the same three draws are coupled along a relation that their outcomes satisfy for each value
of the first draw in its support. -/
theorem coupled_bind3 {α β γ X Y : Type} {Rel : X → Y → Prop} (P1 : PMF α) (P2 : PMF β) (P3 : PMF γ)
    (F : α → β → γ → X) (G : α → β → γ → Y) (h : ∀ a ∈ P1.support, ∀ b, ∀ c ∈ P3.support, Rel (F a b c) (G a b c)) :
    Coupled Rel 1 0 (P1.bind fun a => P2.bind fun b => P3.map (F a b)) (P1.bind fun a => P2.bind fun b => P3.map (G a b)) := by
  refine Coupled.of_joint ((P1.bind fun a => P2.bind fun b => P3.map fun c => (a, b, c)).map
    fun r => (F r.1 r.2.1 r.2.2, G r.1 r.2.1 r.2.2)) ?_ ?_ ?_
  · simp only [PMF.map_comp, PMF.map_bind]; rfl
  · simp only [PMF.map_comp, PMF.map_bind]; rfl
  · intro r hr
    simp only [PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨a, b, c⟩, ⟨a', ha, b', -, hc⟩, rfl⟩ := hr
    obtain ⟨c', hc', e⟩ := hc
    cases e
    exact h a ha b c hc'

theorem settleV_offsets (H : Bytes → Out) (E : Rho → Mat) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither)
    (ζ : Offsets) (mu : Bytes) : (settleV H E A s n x u ζ mu).1.1.offsets = ζ := rfl

theorem settleV_w1 (H : Bytes → Out) (E : Rho → Mat) (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither)
    (ζ : Offsets) (mu : Bytes) : (settleV H E A s n x u ζ mu).1.1.w1 = highOf A (update n.X n.J x) (update n.u n.J u) :=
  rfl

theorem settleV_congr (H : Bytes → Out) (E : Rho → Mat) (A : Mat) (s : Pair) (n1 n2 : Named)
    (hJ : n1.J = n2.J) (hg : n1.g = n2.g) (hX : ∀ K, K ≠ n1.J → n1.X K = n2.X K) (hu : ∀ K, K ≠ n1.J → n1.u K = n2.u K)
    (hk : ∀ K, K ≠ n1.J → n1.key K = n2.key K) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    settleV H E A s n1 x u ζ mu = settleV H E A s n2 x u ζ mu := by
  unfold settleV; rw [settle_congr _ A s n1 n2 hJ hg hX hu hk]

theorem lookup_mem {T : Table} {p : Point} {ζT : Offsets × Table}
    (h : ζT ∈ (law (lookup T p : LowerBounds.Exact.Plain (Offsets × Table))).support) : ζT.2 p = some ζT.1 := by
  unfold lookup at h
  split at h
  · rename_i ζ hT
    rw [LowerBounds.Exact.law_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; exact hT
  · rw [LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.support_map] at h
    obtain ⟨ζ, -, rfl⟩ := h
    simp

theorem fiber_eq {c : Corruption} {t t' : AttemptRec M} (hr : t'.roles = t.roles) (hg : t'.g = t.g)
    (hX : ∀ K, K ≠ t.hidden c → t'.X K = t.X K) :
    (given (unif NoncePiece) fun y => gOf (update t'.X (lackedBy (c.role t'.roles)) y) = t'.g) = fiberOf c t := by
  unfold fiberOf
  congr 1
  funext y
  have e : update t'.X (lackedBy (c.role t'.roles)) y = update t.X (t.hidden c) y := by
    rw [hr]; funext K
    by_cases hK : K = t.hidden c
    · subst hK; simp [AttemptRec.hidden]
    · have hK' : K ≠ lackedBy (c.role t.roles) := hK
      rw [update_of_ne hK', update_of_ne hK, hX K hK]
  rw [e, hg]

/-- The shape of the settling step where the hidden piece is not `C`: the two sides make the same three draws. -/
theorem coupled_settle_open {X Y Z W : Type} {Rel : X → Y → Prop} (fib fib' : PMF NoncePiece) (hf : fib' = fib)
    (T T' : Table) (hT : T' = T) (p : Point) (f : NoncePiece → Dither → Offsets × Table → Z) (g : NoncePiece → Dither → Z → X)
    (S : NoncePiece → Dither → Offsets → W) (f' : W → Y)
    (h : ∀ x ∈ fib.support, ∀ d ζ, Rel (g x d (f x d (ζ, if T p = none then update T p (some ζ) else T))) (f' (S x d ζ))) :
    Coupled Rel 1 0 (fib.bind fun x => (unif Dither).bind fun d =>
        law (g x d <$> (f x d <$> (lookupI true T p : LowerBounds.Exact.Plain (Offsets × Table)))))
      (law (f' <$> ((pure (0, T') : LowerBounds.Exact.Plain (Offsets × Table)) >>= fun _ =>
        (sample fib' : LowerBounds.Exact.Plain NoncePiece) >>= fun x => (sample (unif Dither) : LowerBounds.Exact.Plain Dither) >>= fun d =>
          (sample (unif Offsets) : LowerBounds.Exact.Plain Offsets) >>= fun ζ => (pure (S x d ζ) : LowerBounds.Exact.Plain W)))) := by
  obtain rfl := hf
  obtain rfl := hT
  simp only [lookupI, if_true, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.map_comp, LowerBounds.Exact.law_bind,
    LowerBounds.Exact.law_pure, PMF.pure_bind, LowerBounds.Exact.law_sample_bind, PMF.map_bind, PMF.pure_map]
  refine coupled_bind3 _ (unif Dither) (unif Offsets) _ _ fun x hx d ζ _ => ?_
  exact h x hx d ζ

/-- The shape of the settling step where the hidden piece is `C`: `G` at the attempt's point comes first on the simulator's
side, and last on the lazy parties'. -/
theorem coupled_settle_C {X Y Z W : Type} {Rel : X → Y → Prop} (fib fib' : PMF NoncePiece) (hf : fib' = fib)
    (T T' : Table) (hT : T' = T) (p p' : Point) (hp : p' = p) (f : NoncePiece → Dither → Offsets × Table → Z)
    (g : NoncePiece → Dither → Z → X) (S : Offsets × Table → NoncePiece → Dither → Offsets → W) (f' : W → Y)
    (h : ∀ x ∈ fib.support, ∀ d, ∀ ζT ∈ (law (lookup T p : LowerBounds.Exact.Plain (Offsets × Table))).support,
      Rel (g x d (f x d ζT)) (f' (S ζT x d ζT.1))) :
    Coupled Rel 1 0 (fib.bind fun x => (unif Dither).bind fun d =>
        law (g x d <$> (f x d <$> (lookupI false T p : LowerBounds.Exact.Plain (Offsets × Table)))))
      (law (f' <$> ((lookup T' p' : LowerBounds.Exact.Plain (Offsets × Table)) >>= fun ζT =>
        (sample fib' : LowerBounds.Exact.Plain NoncePiece) >>= fun x => (sample (unif Dither) : LowerBounds.Exact.Plain Dither) >>= fun d =>
          (sample (PMF.pure ζT.1) : LowerBounds.Exact.Plain Offsets) >>= fun ζ => (pure (S ζT x d ζ) : LowerBounds.Exact.Plain W)))) := by
  obtain rfl := hf
  obtain rfl := hT
  obtain rfl := hp
  simp only [lookupI, Bool.false_eq_true, if_false, LowerBounds.Exact.law_map, PMF.map_comp, LowerBounds.Exact.law_bind,
    LowerBounds.Exact.law_pure, PMF.map_bind, PMF.pure_map, LowerBounds.Exact.law_sample, PMF.pure_bind]
  have e : ∀ (L : PMF (Offsets × Table)) (G' : Offsets × Table → NoncePiece → Dither → Y),
      (L.bind fun ζT => fib'.bind fun x => (unif Dither).bind fun d => PMF.pure (G' ζT x d)) =
        fib'.bind fun x => (unif Dither).bind fun d => L.map fun ζT => G' ζT x d := by
    intro L G'
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun x => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun d => ?_)
    rw [← PMF.bind_pure_comp]; rfl
  rw [e]
  exact coupled_bind3 _ (unif Dither) _ _ _ fun x hx d ζT hζT => h x hx d ζT hζT

theorem lookupI_fresh_law (T : Table) (p : Point) :
    law (lookupI true T p : LowerBounds.Exact.Plain (Offsets × Table)) =
      (unif Offsets).map fun ζ => (ζ, if T p = none then update T p (some ζ) else T) := by
  simp only [lookupI, if_true, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample]

section Couple
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)

/-- The lazy parties' attempt once settled with the drawn hidden values. -/
def settled3 (t : AttemptRec M) (x : NoncePiece) (d : Dither) (i : Signer) (msg : Bytes) (ζ : Offsets) : AttemptRec M :=
  { t.hide c (hiddenHid a.2 c t x d) with message := update t.message i (some msg), trueOffsets := ζ }

/-- The online game's outcome is the lazy parties' outcome of the attempt with the drawn hidden values. -/
theorem settle_same {o} (t t' : AttemptRec M) (hr : ARel H E c a s (piecesOf s c named) t t' o) (i : Signer) (msg : Bytes)
    (x : NoncePiece) (d : Dither) (ζ0 ζ : Offsets) (mu : Bytes) :
    settleV H E a.2 s (namedOf named { t' with message := update t'.message i (some msg) } (lackedBy (c.role t'.roles)) ζ0)
        x d ζ mu =
      settleV H E a.2 s (namedOf (piecesOf s c named) (settled3 c a t x d i msg ζ) (t.hidden c) ζ) x d ζ mu := by
  have hJ : lackedBy (c.role t'.roles) = t.hidden c := by rw [hr.roles]; rfl
  refine settleV_congr H E a.2 s _ _ hJ hr.g (fun K hK => ?_) (fun K hK => ?_) (fun K hK => ?_) x d ζ mu
  · have hK' : K ≠ t.hidden c := by rw [← hJ]; exact hK
    show t'.X K = update t.X (t.hidden c) (hiddenHid a.2 c t x d).1 K
    rw [update_of_ne hK', (hr.offJ K hK').1]
  · have hK' : K ≠ t.hidden c := by rw [← hJ]; exact hK
    show t'.u K = update t.u (t.hidden c) (hiddenHid a.2 c t x d).2.1 K
    rw [update_of_ne hK', (hr.offJ K hK').2]
  · have hK' : K ≠ t.hidden c := by rw [← hJ]; exact hK
    show keyPieceAt named t'.roles K = keyPieceAt (piecesOf s c named) t.roles K
    rw [hr.roles, keyPieceAt_named c s named t.roles K hK']

/-- The opening of the holder of the hidden piece, after the redraw, from the online `w₁`. -/
theorem settle_own {t t' : AttemptRec M} {o : Option Shown} (hr : ARel H E c a s (piecesOf s c named) t t' o)
    (hmw : t.hidden c ≠ 2 → t'.maskedW1 = t.maskedW1) (x : NoncePiece) (d : Dither) (w1 : Vec 6 (ZMod 16))
    (hw : w1 = highOf a.2 (update t.X (t.hidden c) x) (update t.u (t.hidden c) d)) :
    (fun k => if pieceOf k = lackedBy (c.role t'.roles) then (t'.maskedW1 - w1 - (t'.own k.rev).1, (t'.own k).2)
      else t'.own k) = (t.hide c (hiddenHid a.2 c t x d)).own := by
  have hJ : lackedBy (c.role t'.roles) = t.hidden c := by rw [hr.roles]; rfl
  funext k
  rw [hJ]
  show _ = (if pieceOf k = t.hidden c then (hiddenHid a.2 c t x d).2.2.1 else t.own k)
  by_cases hk : pieceOf k = t.hidden c
  · rw [if_pos hk, if_pos hk]
    have hJ2 : t.hidden c ≠ 2 := by rw [← hk]; fin_cases k <;> decide
    rw [hiddenHid_own hJ2]
    have hkh : k = holder (t.hidden c) := (pieceOf_eq_iff hJ2 k).1 hk
    have hkr : pieceOf k.rev ≠ t.hidden c := by
      rw [← hk]; intro e; exact rev_ne k ((by decide : Function.Injective (pieceOf : Signer → Piece)) e)
    rw [hmw hJ2, hw, (hr.ownOff k.rev hkr).1, hr.omega k, ← hkh]
  · rw [if_neg hk, if_neg hk, (hr.ownOff k hk).1]

theorem settle_tag {t t' : AttemptRec M} {o : Option Shown} (hr : ARel H E c a s (piecesOf s c named) t t' o)
    (x : NoncePiece) (d : Dither) (own' : Signer → Eta × Omega) (hown : own' = (t.hide c (hiddenHid a.2 c t x d)).own) :
    (fun k => if pieceOf k = lackedBy (c.role t'.roles) then M.tag (t'.key k) (own' k) else t'.tag k) =
      (t.hide c (hiddenHid a.2 c t x d)).tag := by
  have hJ : lackedBy (c.role t'.roles) = t.hidden c := by rw [hr.roles]; rfl
  funext k
  rw [hJ]
  show _ = (if pieceOf k = t.hidden c then (hiddenHid a.2 c t x d).2.2.2.1 else t.tag k)
  by_cases hk : pieceOf k = t.hidden c
  · rw [if_pos hk, if_pos hk]
    have hJ2 : t.hidden c ≠ 2 := by rw [← hk]; fin_cases k <;> decide
    have hkh : k = holder (t.hidden c) := (pieceOf_eq_iff hJ2 k).1 hk
    rw [hiddenHid_tag hJ2, hown, hr.key]
    show M.tag _ (if pieceOf k = t.hidden c then _ else _) = _
    rw [if_pos hk, ← hkh]
  · rw [if_neg hk, if_neg hk, (hr.ownOff k hk).2]

/-- After the redraw, the attempt's `ŵ₁` is its true `w₁` masked by the two openings. -/
theorem settle_mw (t : AttemptRec M) (x : NoncePiece) (d : Dither) :
    (t.hide c (hiddenHid a.2 c t x d)).maskedW1 =
      highOf a.2 (t.hide c (hiddenHid a.2 c t x d)).X (t.hide c (hiddenHid a.2 c t x d)).u +
        ((t.hide c (hiddenHid a.2 c t x d)).own 0).1 + ((t.hide c (hiddenHid a.2 c t x d)).own 1).1 := by
  show (hiddenHid a.2 c t x d).2.2.2.2 = highOf a.2 (update t.X (t.hidden c) (hiddenHid a.2 c t x d).1)
    (update t.u (t.hidden c) (hiddenHid a.2 c t x d).2.1) +
      (if pieceOf 0 = t.hidden c then (hiddenHid a.2 c t x d).2.2.1 else t.own 0).1 +
      (if pieceOf 1 = t.hidden c then (hiddenHid a.2 c t x d).2.2.1 else t.own 1).1
  rw [hiddenHid_1, hiddenHid_2]
  by_cases hJ : t.hidden c = 2
  · rw [hiddenHid_mw2 hJ, hJ, if_neg (by decide), if_neg (by decide)]
  · rw [hiddenHid_mw hJ, hiddenHid_own hJ]
    set k := holder (t.hidden c)
    have hk : pieceOf k = t.hidden c := pieceOf_holder hJ
    have hkr : pieceOf k.rev ≠ t.hidden c := by
      rw [← hk]; intro e; exact rev_ne k ((by decide : Function.Injective (pieceOf : Signer → Piece)) e)
    have hs := sum_sub_rev (fun i => ((if pieceOf i = t.hidden c then
      ((t.maskedW1 - highOf a.2 (update t.X (t.hidden c) x) (update t.u (t.hidden c) d) - (t.own k.rev).1, (t.own k).2) :
        Eta × Omega) else t.own i)).1) k
    simp only [if_pos hk, if_neg hkr] at hs
    linear_combination (-1 : Eta) * hs

theorem shownT_settled3 (t : AttemptRec M) (x : NoncePiece) (d : Dither) (i : Signer) (msg : Bytes) (ζ : Offsets) :
    shownT H E a s (piecesOf s c named) (settled3 c a t x d i msg ζ) msg c =
      settleV H E a.2 s (namedOf (piecesOf s c named) (settled3 c a t x d i msg ζ) (t.hidden c) ζ) x d ζ
        (muOf H E (.of a (image a.2 s)) msg) := by
  unfold shownT
  have h1 : (settled3 c a t x d i msg ζ).X ((settled3 c a t x d i msg ζ).hidden c) = x := hide_X_J c a t x d
  have h2 : (settled3 c a t x d i msg ζ).u ((settled3 c a t x d i msg ζ).hidden c) = d := hide_u_J c a t x d
  rw [h1, h2]; rfl

set_option linter.constructorNameAsVariable false in
/-- A piece drawn from the fiber has the attempt's rounding: every rounding has pieces. -/
theorem fiber_pass {t : AttemptRec M} {x : NoncePiece} (hx : x ∈ (fiberOf c t).support) :
    gOf (update t.X (t.hidden c) x) = t.g := by
  refine given_passes (test := fun y => gOf (update t.X (t.hidden c) y) = t.g) ?_ hx
  rw [event_ne_zero_iff]
  have hc := card_bandFiber (t.hidden c) t.X t.g
  have hpos : 0 < #{y : NoncePiece | gOf (update t.X (t.hidden c) y) = t.g} := by
    rw [hc]; exact pow_pos (by norm_num [q]) _
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  simp only [mem_filter, mem_univ, true_and] at hy
  exact ⟨y, hy, PMF.mem_support_uniformOfFintype y⟩

set_option linter.constructorNameAsVariable false in
/-- **What the two sides hold after settling an attempt is related.** -/
theorem settle_rel (j : ℕ) (i : Signer) (msg : Bytes) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) (t t' : AttemptRec M) (ht : u.1.attempts[j]? = some t)
    (ht' : v.1.st.attempts[j]? = some t') (hr : ARel H E c a s (piecesOf s c named) t t' (v.1.online j))
    (h1 : ¬ c.At t.roles (roleOf i)) (h2 : t.message i = none)
    (h3 : c.At t.roles (roleOf i.rev) ∨ t.message i.rev = some msg)
    (hop : Open c t) (hmw : t.hidden c ≠ 2 → t'.maskedW1 = t.maskedW1)
    (hh : ∀ i, t.topHeard i = none ∧ t.fineHeard i = none ∧ t.band i = none ∧ t.verdict i = none)
    (x : NoncePiece) (hx : gOf (update t.X (t.hidden c) x) = t.g) (d : Dither) (ζ : Offsets) (T1 : Table)
    (ζT0 : Offsets × Table) (hT : (if ζT0.2 (pointOf j t) = none then update ζT0.2 (pointOf j t) (some ζ) else ζT0.2) = T1)
    (e : Extra M) :
    (some (if c.At t.roles (roleOf i.rev) then some ((t.hide c (hiddenHid a.2 c t x d)).own i,
        (t.hide c (hiddenHid a.2 c t x d)).tag i) else none) : Option (Option (Opening M))) =
      (simOut H E c a s named v j i msg t' ζT0 x d ζ).1.1 ∧
    CInv H E c a s (piecesOf s c named)
      (⟨T1, u.1.attempts.set j (settled3 c a t x d i msg ζ), (msg, (settleV H E a.2 s (namedOf (piecesOf s c named)
          (settled3 c a t x d i msg ζ) (t.hidden c) ζ) x d ζ (muOf H E (.of a (image a.2 s)) msg)).2) :: u.1.log⟩, e)
      ((simOut H E c a s named v j i msg t' ζT0 x d ζ).1.2, (simOut H E c a s named v j i msg t' ζT0 x d ζ).2) := by
  have hsame := settle_same H E c a s named t t' hr i msg x d ζT0.1 ζ (muOf H E (.of a (image a.2 s)) msg)
  have hw : (settleV H E a.2 s (namedOf named { t' with message := update t'.message i (some msg) }
      (lackedBy (c.role t'.roles)) ζT0.1) x d ζ (muOf H E (.of a (image a.2 s)) msg)).1.1.w1 =
      highOf a.2 (update t.X (t.hidden c) x) (update t.u (t.hidden c) d) := by
    rw [settleV_w1]
    have hJ : lackedBy (c.role t'.roles) = t.hidden c := by rw [hr.roles]; rfl
    show highOf a.2 (update t'.X (lackedBy (c.role t'.roles)) x) (update t'.u (lackedBy (c.role t'.roles)) d) = _
    rw [hJ]
    congr 1 <;> funext K <;> by_cases hK : K = t.hidden c
    · subst hK; simp
    · rw [update_of_ne hK, update_of_ne hK, (hr.offJ K hK).1]
    · subst hK; simp
    · rw [update_of_ne hK, update_of_ne hK, (hr.offJ K hK).2]
  rw [hsame] at hw
  have hown := settle_own H E c a s named hr hmw x d _ hw
  have htag := settle_tag H E c a s named hr x d _ rfl
  set w1 := (settleV H E a.2 s (namedOf (piecesOf s c named) (settled3 c a t x d i msg ζ) (t.hidden c) ζ) x d ζ
    (muOf H E (.of a (image a.2 s)) msg)).1.1.w1 with hw1
  have hown_pt : ∀ k, (if pieceOf k = lackedBy (c.role t'.roles) then (t'.maskedW1 - w1 - (t'.own k.rev).1, (t'.own k).2)
      else t'.own k) = (t.hide c (hiddenHid a.2 c t x d)).own k := fun k => congrFun hown k
  have htag_pt : ∀ k, (if pieceOf k = lackedBy (c.role t'.roles) then M.tag (t'.key k) ((t.hide c (hiddenHid a.2 c t x d)).own k)
      else t'.tag k) = (t.hide c (hiddenHid a.2 c t x d)).tag k := fun k => congrFun htag k
  simp only [simOut]
  rw [hsame]
  simp only [← hw1]
  simp only [hown_pt]
  simp only [htag_pt]
  refine ⟨by rw [hr.roles], ?_⟩
  set r := settleV H E a.2 s (namedOf (piecesOf s c named) (settled3 c a t x d i msg ζ) (t.hidden c) ζ) x d ζ
    (muOf H E (.of a (image a.2 s)) msg) with hrdef
  have hlt : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  have hpt : ((j, fun k => (t'.own k).2) : Point) = pointOf j t := by
    simp only [pointOf]; congr 1; funext k; exact hr.omega k
  have hset : Settled c (settled3 c a t x d i msg ζ) :=
    settled_of (t := settled3 c a t x d i msg ζ) (msg := msg) (by simp [settled3]) h1
      (by rcases h3 with h | h
          · exact Or.inl h
          · exact Or.inr (by simp only [settled3]; rw [update_of_ne (rev_ne i)]; exact h))
  have hS3 : SetInv H E c a s (piecesOf s c named) (settled3 c a t x d i msg ζ) msg := by
    have hg3 : (settled3 c a t x d i msg ζ).g = gOf (settled3 c a t x d i msg ζ).X := by
      show t.g = gOf (update t.X (t.hidden c) (hiddenHid a.2 c t x d).1)
      rw [hiddenHid_1, hx]
    have hm3 : ∀ k, ¬ c.At (settled3 c a t x d i msg ζ).roles (roleOf k) →
        (settled3 c a t x d i msg ζ).message k = some msg := by
      intro k hk
      rcases signer_cases i k with rfl | rfl
      · simp [settled3]
      · show update t.message i (some msg) i.rev = some msg
        rw [update_of_ne (rev_ne i)]
        rcases h3 with h | h
        · exact absurd h hk
        · exact h
    have hb3 : ∀ k π, (settled3 c a t x d i msg ζ).band k ≠ some π := fun k π hb => by
      rw [show (settled3 c a t x d i msg ζ).band k = t.band k from rfl, (hh k).2.2.1] at hb; cases hb
    have hv3 : ∀ k b, (settled3 c a t x d i msg ζ).verdict k ≠ some b := fun k b hb => by
      rw [show (settled3 c a t x d i msg ζ).verdict k = t.verdict k from rfl, (hh k).2.2.2] at hb; cases hb
    exact ⟨hg3, settle_mw c a t x d, hm3, fun k _ hne => absurd (hop.2 k) hne, fun k _ => hop.2 k,
      fun k hne => absurd (hh k).1 hne, fun k hne => absurd (hh k).2.2.1 hne, fun k hne => absurd (hh k).2.2.2 hne,
      fun k _ _ hne => absurd (hh k).1 hne, fun k _ _ hne => absurd (hh k).2.2.1 hne,
      fun k _ _ hne => absurd (hh k).2.1 hne, fun k _ _ hne => absurd (hh k).2.2.2 hne,
      fun k π _ _ hb => absurd hb (hb3 k π), fun k b _ _ hb => absurd hb (hv3 k b)⟩
  have hnone' : ∀ k, t'.topHeard k = none ∧ t'.fineHeard k = none := fun k =>
    ⟨(hr.heardNone k).1.2 (hh k).1, (hr.heardNone k).2.2 (hh k).2.1⟩
  have hrel : ARel H E c a s (piecesOf s c named) (settled3 c a t x d i msg ζ)
      { t' with own := fun k => (t.hide c (hiddenHid a.2 c t x d)).own k, tag := fun k => (t.hide c (hiddenHid a.2 c t x d)).tag k, message := update t'.message i (some msg) }
      (some r.1) :=
    by
      have hoff : ∀ K, K ≠ (settled3 c a t x d i msg ζ).hidden c → t'.X K = (settled3 c a t x d i msg ζ).X K ∧
          t'.u K = (settled3 c a t x d i msg ζ).u K := fun K hK => by
        have hK' : K ≠ t.hidden c := hK
        refine ⟨?_, ?_⟩
        · show t'.X K = update t.X (t.hidden c) _ K; rw [update_of_ne hK', (hr.offJ K hK').1]
        · show t'.u K = update t.u (t.hidden c) _ K; rw [update_of_ne hK', (hr.offJ K hK').2]
      have hhb : ∀ k, c.At (settled3 c a t x d i msg ζ).roles (roleOf k.rev) →
          t'.topHeard k = (settled3 c a t x d i msg ζ).topHeard k ∧
          t'.fineHeard k = (settled3 c a t x d i msg ζ).fineHeard k := fun k _ =>
        ⟨(hnone' k).1.trans (hh k).1.symm, (hnone' k).2.trans (hh k).2.1.symm⟩
      have hhn : ∀ k, (t'.topHeard k = none ↔ (settled3 c a t x d i msg ζ).topHeard k = none) ∧
          (t'.fineHeard k = none ↔ (settled3 c a t x d i msg ζ).fineHeard k = none) := fun k =>
        ⟨⟨fun _ => (hh k).1, fun _ => (hnone' k).1⟩, ⟨fun _ => (hh k).2.1, fun _ => (hnone' k).2⟩⟩
      exact ⟨hr.roles, hr.g, hr.key, congrArg (fun f => update f i (some msg)) hr.message, hr.seen, hr.band,
        hr.verdict, hr.stopped, hoff, fun k => rfl, fun k _ => ⟨rfl, rfl⟩, hhb, hhn,
        fun _ => ⟨msg, by rw [shownT_settled3], hS3, rfl, rfl⟩, fun hn => absurd hset hn⟩
  refine ⟨by rw [hi.log], by rw [hpt, settleV_offsets]; exact hT, by simp [hi.len], fun k r1 r1' hk hk' => ?_,
    fun k hk => ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [List.getElem?_set_self hlt, Option.some.injEq] at hk
      simp only [List.getElem?_set_self (hi.len ▸ hlt), Option.some.injEq] at hk'
      subst hk; subst hk'
      simp only [update_self]
      exact hrel
    · simp only [List.getElem?_set_ne (Ne.symm hkj)] at hk hk'
      simp only [update_of_ne hkj]
      exact hi.rel k r1 r1' hk hk'
  · have hkj : k ≠ j := by simp at hk; omega
    simp only [update_of_ne hkj]
    exact hi.past k (by simpa using hk)

/-- **The step that settles an attempt is coupled.** -/
theorem couple_settle (j : ℕ) (i : Signer) (msg : Bytes) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) (hS : Settles c (.step1 j i msg) u.1 j) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step1 j i msg)) u)
      (hostO H E c a s named (.inr (.step1 j i msg)) v) := by
  obtain ⟨i0, msg0, t, e, ht, h1, h2, h3⟩ := id hS
  injection e with e1 e2 e3
  subst e2 e3
  obtain ⟨t', ht', hr⟩ := sim_some H E c a s named hi ht
  have hu : ¬ Settled c t := fun hs => (hs i h1).1 h2
  obtain ⟨ho, hop, hmw, hh⟩ := hr.unsettled hu
  have h1' : ¬ c.At t'.roles (roleOf i) ∧ t'.message i = none := by rw [hr.roles, hr.message]; exact ⟨h1, h2⟩
  have h3' : c.At t'.roles (roleOf i.rev) ∨ update t'.message i (some msg) i.rev = some msg := by
    rw [hr.roles, hr.message, update_of_ne (rev_ne i)]; exact h3
  rw [lazy_settle H E c a s named j i msg u t ht hS hop]
  have hI : ∀ x d, hostIX H E c a s (piecesOf s c named) (.inr (.step1 j i msg))
      (mapAt (onlyAt j (·.hide c (hiddenHid a.2 c t x d))) u.1, u.2) = law (_ <$> (_ <$>
        (lookupI (decide (t.hidden c ≠ 2)) u.1.table (pointOf j t) : (PW H E).Prog (Offsets × Table)))) :=
    fun x d => hostIX_of H E c a s _ _ _ _ (ideal_settle_prog H E c a s named j i msg u.1 t ht ⟨h1, h2⟩ h3 x d)
  simp only [hI]
  have hgiv := fiber_eq (c := c) hr.roles hr.g fun K hK => (hr.offJ K hK).1
  have hpt : ((j, fun k => (t'.own k).2) : Point) = pointOf j t := by
    simp only [pointOf]; congr 1; funext k; exact hr.omega k
  by_cases hJ : t.hidden c = 2
  · have hJ' : lackedBy (c.role t'.roles) = 2 := by rw [hr.roles]; exact hJ
    rw [hostO_of H E c a s named _ v (lookup v.1.st.table (j, fun k => (t'.own k).2) >>= fun ζT0 =>
        sample (given (unif NoncePiece) fun y => gOf (update t'.X (lackedBy (c.role t'.roles)) y) = t'.g) >>= fun x =>
        sample (unif Dither) >>= fun d => sample (PMF.pure ζT0.1) >>= fun ζ =>
        pure (simOut H E c a s named v j i msg t' ζT0 x d ζ))
      ((sim_settle_prog H E c a s named j i msg v t' ht' h1' h3').trans (by rw [if_pos hJ']; simp only [hJ', if_true])),
      show decide (t.hidden c ≠ 2) = false from decide_eq_false (not_not.2 hJ)]
    refine coupled_settle_C _ _ hgiv _ _ hi.table _ _ hpt _ _ _ _ fun x hx d ζT hζT => ?_
    have hT : (if ζT.2 (pointOf j t) = none then update ζT.2 (pointOf j t) (some ζT.1) else ζT.2) = ζT.2 := by
      rw [lookup_mem hζT]; rfl
    obtain ⟨e1, e2⟩ := settle_rel H E c a s named j i msg u v hi t t' ht ht' hr h1 h2 h3 hop hmw hh x
      (fiber_pass c hx) d ζT.1 ζT.2 ζT (by rw [← hpt] at hT ⊢; exact hT) (book c (.step1 j i msg) _ u.2)
    exact ⟨e1, e2⟩
  · have hJ' : ¬ lackedBy (c.role t'.roles) = 2 := by rw [hr.roles]; exact hJ
    rw [hostO_of H E c a s named _ v ((pure (0, v.1.st.table) : (PW H E).Prog (Offsets × Table)) >>= fun ζT0 =>
        sample (given (unif NoncePiece) fun y => gOf (update t'.X (lackedBy (c.role t'.roles)) y) = t'.g) >>= fun x =>
        sample (unif Dither) >>= fun d => sample (unif Offsets) >>= fun ζ =>
        pure (simOut H E c a s named v j i msg t' ζT0 x d ζ))
      ((sim_settle_prog H E c a s named j i msg v t' ht' h1' h3').trans (by rw [if_neg hJ']; simp only [hJ', if_false])),
      show decide (t.hidden c ≠ 2) = true from decide_eq_true hJ]
    refine coupled_settle_open _ _ hgiv _ _ hi.table _ _ _ _ _ fun x hx d ζ => ?_
    obtain ⟨e1, e2⟩ := settle_rel H E c a s named j i msg u v hi t t' ht ht' hr h1 h2 h3 hop hmw hh x
      (fiber_pass c hx) d ζ _ (0, v.1.st.table) (by rw [hi.table]) (book c (.step1 j i msg) _ u.2)
    exact ⟨e1, e2⟩

/-- **Step 1 is coupled.** -/
theorem couple_step1 (j : ℕ) (i : Signer) (msg : Bytes) (u : State M × Extra M) (v : SimState M × Log)
    (hi : CInv H E c a s (piecesOf s c named) u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ CInv H E c a s (piecesOf s c named) r.2 r'.2) 1 0
      (lazyHost H E c a s (piecesOf s c named) (aKernel a.2 c) (.inr (.step1 j i msg)) u)
      (hostO H E c a s named (.inr (.step1 j i msg)) v) := by
  by_cases hS : Settles c (.step1 j i msg) u.1 j
  · exact couple_settle H E c a s named j i msg u v hi hS
  · exact couple_step1_plain H E c a s named j i msg u v hi hS
end Couple
end Nunatak.Band.Protocol
