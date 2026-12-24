import Nunatak.Whole.Bound.Witness.Opened
import Nunatak.Whole.Witness.Play
/-! # What follows an honest run, in the game with the binding

At the end of an honest run between the two instances of a pair, the reads of the hand-over give shares that agree, the corrupt
party's pair keys and one function for the honest pair's bytes. -/
noncomputable section
namespace Nunatak.Whole.Bound.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen
open Nunatak.Engine.Keygen.Bind (draws)
open Nunatak.Whole.Bytes (Both)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {G : FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Engine.Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Str64 → Bytes → Str64)
  (Mac : Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Name → Both L L' × KRec G) (expandA : Rho → Mat)
  (dg : Bind.Digest G κ) (H : Bytes → Out) (C : Engine.Wire.Code F M L)

/-- The honest parties of the game, over the oracles. -/
abbrev real := Bind.hostOn c D nm Mac prf expandA dg fun _ => draws
/-- All three parties kept shares that agree, the honest ones in the instances of pair k, and the two holders of each pair key hold
one value. -/
def Ended (k : ℕ) (own : PState G κ) (s : State G κ L L') : Prop :=
  ∃ (st : Party → PState G κ) (key : Party → PairKey), AgreeShares expandA (fun i => (st i).kept) ∧ st c = own ∧
    (∀ i, ∀ p ≠ i, (st i).keys p = key p) ∧
    ∀ i ≠ c, (st i).stage = 10 ∧ ∃ r, s[pairAt c k i]? = some r ∧ r.run.party i = st i
theorem share_read {k : ℕ} {i : Party} (hi : i ≠ c) {s : State G κ L L'} {r} (h : s[pairAt c k i]? = some r) :
    ((paired G κ L c).share k i).serve (real c D nm Mac prf expandA dg) s = pure ((r.run.party i).kept, s) := by
  simp only [ask, serve_call, Bind.hostOn, Bind.shareOf, if_neg hi, List.getElem?_map, h, Option.map_some, Option.bind_some]
theorem ended_reads {k : ℕ} {own : PState G κ} {s : State G κ L L'} (h : Ended c expandA k own s) : ∃ u v w,
    Agree c expandA u v ∧ own.kept = some w ∧ w.key = u.key ∧ (∀ p ≠ c, w.pieces p = piecesOf c u v p) ∧
    ((paired G κ L c).share k (c + 1)).serve (real c D nm Mac prf expandA dg) s = pure (some u, s) ∧
    ((paired G κ L c).share k (c + 2)).serve (real c D nm Mac prf expandA dg) s = pure (some v, s) ∧
    (∃ keys, (∀ p ≠ c, keys p = own.keys p) ∧
      (pairKeys (X := paired G κ L c) c k).serve (real c D nm Mac prf expandA dg) s = pure (keys, s)) ∧
    ∃ y, ∀ i ≠ c, ∀ x,
      ((paired G κ L c).bytes k i c x).serve (real c D nm Mac prf expandA dg) s = pure (some (prf y (.inl x)).1.1, s) := by
  obtain ⟨st, key, ha, rfl, hk, hr⟩ := h
  obtain ⟨h1, h2, -, -, -, all⟩ := Control.parties c
  obtain ⟨u, v, hu, hv, ag, w, hw, hk', hp⟩ := Whole.Witness.agree_of c expandA ha
  have link : ∀ i ≠ c, ((paired G κ L c).link k i).serve (real c D nm Mac prf expandA dg) s = pure (some (key (third i c)), s) :=
    fun i hi => by
      obtain ⟨a, r, er, b⟩ := hr i hi
      simp only [ask, serve_map, serve_call, Bind.hostOn, Bind.linkAt, List.getElem?_map, er, Option.map_some, Option.bind_some,
        linkOf, ne_eq, hi, not_false_iff, b, a, true_and, map_pure, hk i _ (Bind.third_facts i c hi).2.1]
      rfl
  refine ⟨u, v, w, ag, hw, hk', hp, ?_, ?_, ⟨fun p => if p = c + 1 then key (third (c + 2) c) else key (third (c + 1) c),
    fun p hp => ?_, ?_⟩, key c, fun i hi x => ?_⟩
  · obtain ⟨-, r, er, b⟩ := hr _ h1
    rw [share_read c D nm Mac prf expandA dg h1 er, b, hu]
  · obtain ⟨-, r, er, b⟩ := hr _ h2
    rw [share_read c D nm Mac prf expandA dg h2 er, b, hv]
  · rw [hk c p hp]
    have := (by decide : ∀ c p : Party, p ≠ c → (if p = c + 1 then third (c + 2) c else third (c + 1) c) = p) c p hp
    exact (apply_ite key ..).symm.trans (congrArg key this)
  · simp only [pairKeys, serve_seq, link _ h1, link _ h2, pure_bind, serve_pure]
    congr 2; funext p; split <;> rfl
  · obtain ⟨-, r, er, b⟩ := hr i hi
    have kp : (st i).kept.isNone = false := by
      rcases all i with rfl | rfl | rfl
      exacts [absurd rfl hi, by rw [hu]; rfl, by rw [hv]; rfl]
    simp only [ask, serve_call, Bind.hostOn, Bind.batchOf, List.getElem?_map, er, Option.map_some, Option.bind_some, b, hi, hi.symm,
      kp, Bool.false_eq_true, or_self, if_false, hk i c hi.symm]

variable [EarlyRule]
/-- At the end of an honest run, a forger with no batch wins exactly if its signature is valid. -/
theorem after_ended (strong : Bool) (out : Nunatak.Key → Sig) {k : ℕ} {own : PState G κ} {s : State G κ L L'}
    (h : Ended c expandA k own s) : ∃ u v, Agree c expandA u v ∧
      (after (X := paired G κ L c) c e e' Fw H expandA C strong k fun pk _ => pure ([], out pk)).serve
        (real c D nm Mac prf expandA dg) s = pure (verdict H (.of u.key.1 u.key.2) [] (out u.key), s) := by
  obtain ⟨u, v, w, ag, -, -, -, r1, r2, ⟨keys, -, r3⟩, y, r4⟩ := ended_reads c D nm Mac prf expandA dg h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  have e₁ := Whole.batches_shut (RO := BindReply G κ L) c Fw H expandA C u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys
    (pure ([], out u.key) : Prog Empty (fun _ => Unit) (Bytes × Sig))
  refine ⟨u, v, ag, ?_⟩
  simp only [Whole.after_eq, serve_seq, r1, r2, pure_bind, if_pos ag, serve_map, handed, r3, r4 _ h1, r4 _ h2]
  refine (congrArg (fun p => _ <$> (Prog.serve _ p _).serve _ s) e₁).trans ?_
  refine congrArg (fun P => Prog.ret (P, s)) ?_
  cases strong <;> simp [Whole.won]
/-- If one instance alone kept a share, a forger with no call wins exactly if its signature is valid under that share's key. -/
theorem after_alone (strong : Bool) (σ : Nunatak.Key → Sig) {k : ℕ} {i : Party} (hi : i ≠ c) {s : State G κ L L'} {r r' u}
    (h : s[pairAt c k i]? = some r) (h' : s[pairAt c k (third i c)]? = some r') (hu : (r.run.party i).kept = some u)
    (hv : (r'.run.party (third i c)).kept = none) :
    (after (X := paired G κ L c) c e e' Fw H expandA C strong k fun pk _ => pure ([], σ pk)).serve
      (real c D nm Mac prf expandA dg) s = pure (verdict H (.of u.key.1 u.key.2) [] (σ u.key), s) := by
  obtain ⟨h1, h2, -, t1, t2, all⟩ := Control.parties c
  have a := share_read c D nm Mac prf expandA dg hi h
  have b := share_read c D nm Mac prf expandA dg (Bind.third_facts i c hi).1 h'
  rw [hu] at a
  rw [hv] at b
  rcases all i with rfl | rfl | rfl
  · exact absurd rfl hi
  · rw [t1] at b
    simp only [Whole.after_eq, serve_seq, a, b, pure_bind]
    rfl
  · rw [t2] at b
    simp only [Whole.after_eq, serve_seq, a, b, pure_bind]
    rfl

section Batch
open Whole.Witness Delivery
/-- The batches after an honest run read the honest pair's bytes from one function. -/
theorem handed_on {P : α × List (Bytes × Option Sig) → Prop} {k : ℕ} {s} {u v : Share} {keys} {y : Sid → Raw L}
    (r3 : (pairKeys (X := paired G κ L c) c k).serve (real c D nm Mac prf expandA dg) s = pure (keys, s))
    (r4 : ∀ x, ((paired G κ L c).bytes k (c + 1) c x).serve (real c D nm Mac prf expandA dg) s = pure (some (y x), s))
    (r5 : ∀ x, ((paired G κ L c).bytes k (c + 2) c x).serve (real c D nm Mac prf expandA dg) s = pure (some (y x), s))
    (q : Prog (BatchCall F M (.plain H expandA)) (BatchReply F M _) α)
    (h : ∀ o Hh, On o (fun r => P (r.1, r.2.1.2.proto.log)) (q.serve (Engine.Wire.Carried.fixedHost (.plain H expandA) C (corrupt c) Fw
      u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys (fun _ x => Labels.seedOf e e' (Labels.streamsOf (y x).1)) Hh
        fun p x => if p = c then (y x).2 else (Fw (keys p) x).2) ((RState.init F M, RandState.init), False))) :
    Leaves (fun r => P (r.1.1.1, r.1.1.2.1) ∧ r.2 = s) ((handed (X := paired G κ L c) c e e' Fw H expandA C k u v
      (q.via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x))).serve (real c D nm Mac prf expandA dg) s) := by
  let fix : (x : Empty ⊕ Read) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (Read.Reply F M L) x) := fun
    | .inl x => x.elim
    | .inr (.inl x) => pure (Labels.seedOf e e' (Labels.streamsOf (y x).1))
    | .inr (.inr x) => pure ((y x.1).2 x.2.1 x.2.2)
  have read : ∀ {β : Type} {Q : β → Prop} (Z : Prog (Empty ⊕ Read) (Two (fun _ => Unit) (Read.Reply F M L)) β) (f : Prop),
      Leaves Q (Z.via fix) → Leaves (fun r => Q r.1.1 ∧ r.2 = s) (((Prod.fst <$> Z.serve
        (beside (RO' := BindReply G κ L) fun x (_ : Unit) => x.elim) ()).serve (pairRead (X := paired G κ L c) c e e' k) f).serve
          (real c D nm Mac prf expandA dg) s) := fun Z => by
    induction Z using Prog.induction_do with
    | hp a => exact fun f h => ⟨h, rfl⟩
    | hs β l k ih => exact fun f h b => ih b f (h b)
    | hc x k ih =>
      intro f h
      rcases x with x | x | ⟨x, i, j⟩
      · exact x.elim
      all_goals
        simp only [serve_seq, serve_call, beside, _root_.bind_map_left, _root_.map_bind, pairRead, r4, r5, pure_bind,
          LawfulMonad.bind_assoc]
        exact ih _ _ h
  have e₁ := batches_serve c Fw H expandA C (RO := fun _ : Empty => Unit) (RO' := BindReply G κ L) (fun x (_ : Unit) => x.elim)
    u.key.1 (keyOf (piecesOf c u v)) (piecesOf c u v) keys
    (q.via fun x => call (R := Two (fun _ : Empty => Unit) (BatchReply F M _)) (.inr x)) ()
  rw [serve_via] at e₁
  replace e₁ := e₁.trans (congrArg _ ((congrArg (Prod.fst <$> ·)
    (serve_still (fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x)) q ())).trans (by rw [Functor.map_map, id_map'])))
  simp only [handed, serve_seq, r3, r4, r5, pure_bind]
  rw [← e₁]
  refine read (Q := fun r : α × List (Bytes × Option Sig) × Prop => P (r.1, r.2.1)) _ _ ?_
  rw [batches_eq, Engine.Wire.via_aside, Engine.Wire.via_aside]
  refine leaves_aside _ fun o => (on_map o).2 (on_aside o _ (P := fun r : α × List (Bytes × Option Sig) × Prop => P (r.1, r.2.1)) _ _ fun Hh _ => ?_)
  rw [via_via, via_map, via_serve, serve_via]
  refine (on_map o).2 ((congrArg (fun K => On o _ (q.serve K _)) (funext fun x => funext fun ⟨⟨z, st⟩, f⟩ => ?_)).mpr (h o Hh))
  rw [serve_call, Engine.Wire.via_eq_serve]
  refine (congrArg (Prod.fst <$> ·) (Engine.Wire.host_serve C (hash := fun y => pure (Hh y)) (fun _ _ => rfl) (pad := fun p nm i j =>
    pure ((if p = c then (y nm).2 else (Fw (keys p) nm).2) i j)) (fun p nm i j t => ?_) (Engine.Wire.hook_via _ Fw _ _ _ _ _ _ _) _ _ _ x z st f)).trans ?_
  · split <;> rfl
  · rw [Functor.map_map]
    refine (id_map' _).trans ?_
    congr 2
    funext x
    rcases x with x | x
    exacts [x.elim, rfl]
/-- After key generation, the network runs one batch and the five steps on `msg` through the hand-over of pair `k`, and plays the
corrupt party in its role on its own share and pair keys. The answer: the batch was delivered, and if the values of the three
seeds at its name pass both tests under a whole challenge, the output is their signature, the stock verifier accepts it, and the
log holds it. -/
def batchAndSign (k : ℕ) (roles : Roles) (n : B32) (msg : Bytes) (own : PState G κ) : Bind.Adversary G κ (Raw L) Prop := do
  let some u ← (paired G κ L c).share k (c + 1) | pure False
  let some v ← (paired G κ L c).share k (c + 2) | pure False
  let some w := own.kept | pure False
  let net := errandAt C (.plain H expandA) (corrupt c) Fw w.key w.pieces own.keys roles n msg
  let ((r, log, _), _) ← handed (X := paired G κ L c) c e e' Fw H expandA C k u v
    (net.via fun x => call (R := Two (BindReply G κ L) (BatchReply F M _)) (.inr x))
  let some (sd, true) := r.1 | pure False
  let some y ← (paired G κ L c).bytes k (c + 1) c sd | pure False
  let seed (K : Piece) := if roles (lacking K) = c then Labels.seedOf e e' (Labels.streamsOf y.1)
    else seedOf F M (Engine.Wire.seeds Fw) own.keys roles K sd
  let X (K : Piece) := (seed K).nonce 0
  let P (K : Piece) := (seed K).attempt 0
  let s := keyOf (piecesOf c u v)
  pure (∀ J σ, PassesBoth ‹EarlyRule› H u.key.1 s (piecesOf c u v) roles J X P msg σ →
    Protocol.Whole (cOf H (fixedMu H (.of u.key.1 u.key.2) msg) (highBitsOf u.key.1.2 X P)) →
    r.2 = some σ ∧ verdict H (.of u.key.1 u.key.2) msg σ ∧ (msg, some σ) ∈ log)
theorem signs_ended {k : ℕ} (roles : Roles) (n : B32) (msg : Bytes) {own : PState G κ} {s : State G κ L L'}
    (h : Ended c expandA k own s) : Leaves (fun y => y.1 ∧ y.2 = s)
      ((batchAndSign c e e' Fw expandA H C k roles n msg own).serve (real c D nm Mac prf expandA dg) s) := by
  obtain ⟨u, v, w, ag, hw, hk, hp, r1, r2, ⟨keys, hkeys, r3⟩, y, r4⟩ := ended_reads _ D nm Mac prf expandA dg h
  obtain ⟨h1, h2, -⟩ := Control.parties c
  let mark : Party → PairKey := fun p => Pi.single ⟨p.val, by omega⟩ 1
  have inj : Injective mark := fun p p' h => by
    by_contra ne
    have := congrFun h ⟨p.val, by omega⟩
    rw [show mark p _ = 1 from Pi.single_eq_same .., show mark p' _ = 0 from
      Pi.single_eq_of_ne (fun e => ne (Fin.ext (Fin.mk.inj e))) _] at this
    exact one_ne_zero this
  let SC (x : Sid) := Labels.seedOf e e' (Labels.streamsOf (prf y (.inl x)).1.1.1)
  let G' : Ctx F M := ⟨corrupt c, u.key.1, keyOf (piecesOf c u v), piecesOf c u v,
    fun x => if invFun mark x = c then SC else Engine.Wire.seeds Fw (keys (invFun mark x)), mark⟩
  have at' : ∀ p, G'.Fpr (G'.key p) = if p = c then SC else Engine.Wire.seeds Fw (keys p) := fun p => by
    simp only [G', leftInverse_invFun inj p]
  have hid : ∀ p, hiddenKey (corrupt c) p ↔ p = c := fun p => ⟨fun h => h rfl, fun h _ => h⟩
  have pk : u.key = (u.key.1, image u.key.1.2 (keyOf (piecesOf c u v))) := Prod.ext rfl ag.2.2.2.2.2
  simp only [batchAndSign, serve_seq, r1, r2, pure_bind, hw, hk]
  refine leaves_bind (handed_on _ e e' Fw D nm Mac prf expandA dg H C r3 (r4 _ h1) (r4 _ h2) _
    (P := fun r => ∃ sd, r.1.1 = some (sd, true) ∧ Engine.Wire.Carried.Signs G' roles msg H expandA sd r.1.2 r.2) fun o Hh => ?_) ?_
  · rw [pk]
    refine on_errandAt (G := G') C Hh _ o ag.2.2.2.1 ag.2.2.2.2.1 (Prod.ext (modq_centred _).symm (modq_centred _).symm)
      (fun p hp' => ?_) (fun p hp' => hp p fun e => hp' ((hid p).2 e)) n False fun p sd => ?_
    · have ne : p ≠ c := fun e => hp' ((hid p).2 e)
      rw [at', if_neg ne, ← hkeys p ne]
      exact funext fun s => Prod.ext rfl (if_neg ne).symm
    · rw [at']
      by_cases e : p = c
      · rw [if_pos e, if_pos ((hid p).2 e)]
      · rw [if_neg e, if_neg fun h => e ((hid p).1 h)]
  · rintro ⟨⟨⟨⟨_, out⟩, log, _⟩, _⟩, _⟩ ⟨⟨sd, rfl, hs⟩, rfl⟩
    simp only [serve_seq, r4 _ h1, pure_bind, serve_pure]
    have seeds : ∀ K, (if roles (lacking K) = c then SC sd else seedOf F M (Engine.Wire.seeds Fw) own.keys roles K sd) =
        seedOf F M G'.Fpr G'.key roles K sd := fun K => by
      rw [seedOf, seedOf, at']
      split
      · rfl
      · next ne => rw [hkeys _ ne]
    refine ⟨fun J σ a b => ?_, rfl⟩
    simp only [SC] at seeds
    simp only [seeds] at a b
    obtain ⟨e₁, e₂, e₃⟩ := hs J σ a (ag.2.2.2.2.2 ▸ b)
    refine ⟨e₁, ?_, e₃⟩
    rw [ag.2.2.2.2.2]
    exact of_eq_true (Prog.ret.inj ((accepts_pure (R := fun _ : Empty => Unit) H _ msg σ).symm.trans e₂))
end Batch
end Nunatak.Whole.Bound.Witness
