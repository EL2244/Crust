import Nunatak.Engine.Witness.WireRuns.Errand
/-! # The courier's errand, with the name of its batch

The errand of `Engine.Statement.Carried` runs one batch over bytes and the five steps of signing, with the corrupt party in any
role. Here it also returns the name of the batch and whether the batch was delivered. -/
noncomputable section
namespace Nunatak.Whole.Witness
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Delivery
open Nunatak.Engine.Wire.Carried
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
variable {F : Field₂} {M : EtaMac} {L : ℕ} (C : Wire.Code F M L)

/-- One batch with one nonce and one attempt, and the five steps on `msg`, by a network that plays the corrupt party as the
protocol says on its own pieces `named` and pair keys `keys`. It returns the name, whether the batch was delivered, and the
signature. -/
def errandAt (W : World) (c : Corruption) (Fw : PairKey → Sid → Wire.Record F M L) (pk : Nunatak.Key) (named : Party → ModPair)
    (keys : Party → PairKey) (roles : Roles) (n : B32) (msg : Bytes) : ByteNet W F M (Option (Sid × Bool) × Option Sig) :=
  let plan : Plan := ⟨roles, 1, [], [0]⟩
  if h : ∃ me, c.At roles (roleOf me) then do
    match ← Wire.Carried.beside C h.choose pk.1.2 (seedOf F M (Wire.seeds Fw) keys roles (pieceOf h.choose)) (Fw (keys (roles 0))) 0 n
      plan 0 with
    | none => pure (none, none)
    | some (ok, held) => (some (held.1.sid, ok), ·) <$> pass (signBeside W pk named held msg)
  else do
    let r ← Wire.Carried.schedule id (dealing c pk.1.2 named (Wire.seeds Fw) keys roles) plan 0
    (r.map (·.2), ·) <$> pass (Net.signing (deliver W msg 0 0 0))
variable [E : EarlyRule] {G : Ctx F M} (Hh : (y : Wire.Hash) → y.Reply) (Pd : Party → Sid → Wire.Pads L)
  (o : (x : Call F M) → Call.Reply F M x) {H : Bytes → Out} {expandA : Rho → Mat} {roles : Roles} {msg : Bytes}
  {Fw : PairKey → Sid → Wire.Record F M L} {named : Party → ModPair} {keys keys' : Party → PairKey} {sv : Party → Sid → Seed F M}
theorem on_errandAt (h1 : size G.s.1 ≤ 4) (h2 : size G.s.2 ≤ 4) (h3 : ∑ p, G.piece p = (modq G.s.1, modq G.s.2))
    (hs : ∀ p, ¬ hiddenKey G.c p → Fw (keys p) = fun s => (G.Fpr (G.key p) s, Pd p s))
    (hn : ∀ p, ¬ hiddenKey G.c p → named p = G.piece p) (n : B32) (f : Prop)
    (e : ∀ p sd, G.Fpr (G.key p) sd = if hiddenKey G.c p then sv p sd else Wire.seeds Fw (keys' p) sd) :
    On o (fun r => ∃ sd, r.1.1 = some (sd, true) ∧ Wire.Carried.Signs G roles msg H expandA sd r.1.2 r.2.1.2.proto.log)
      ((errandAt C (.plain H expandA) G.c Fw (G.a, image G.a.2 G.s) named keys roles n msg).serve
        (fixedHost (.plain H expandA) C G.c Fw G.a G.s G.piece keys' sv Hh Pd) ((RState.init F M, RandState.init), f)) := by
  suffices On o (fun r => ∃ sd, r.1.1 = some (sd, true) ∧ Wire.Carried.Signs G roles msg H expandA sd r.1.2 r.2.1.2.log)
      ((errandAt C (.plain H expandA) G.c Fw (G.a, image G.a.2 G.s) named keys roles n msg).serve
        (realHost (.plain H expandA) C Hh Pd G) ((RState.init F M, ⟨[], [], [], []⟩), f)) by
    erw [← serve_fixed _ C G.a G.s G.piece Hh Pd e _ (RState.init F M) RandState.init f, on_map] at this
    exact this
  have ok : (⟨roles, 1, [], [0]⟩ : Plan).Ok := by simp [Plan.Ok, Plan.nonces]
  have seed {r : Role} (h : G.c.At roles r) (K : Piece) (e : lacking K ≠ r) : seedOf F M (Wire.seeds Fw) keys roles K =
      seedOf F M G.Fpr G.key roles K ∧ keyPieceAt named roles K = keyPieceAt G.piece roles K :=
    ⟨funext fun s => congrArg Prod.fst (congrFun (hs _ (not_hidden h e)) s), hn _ (not_hidden h e)⟩
  unfold errandAt
  dsimp only
  split
  · next h =>
    have hc := h.choose_spec
    generalize h.choose = me at hc ⊢
    have off := lacking_ne me
    rw [(seed hc _ off.1).1, hs _ (not_hidden hc (Ctx.role_ne me).1), show (0 : ℕ → Vec 5 (ZMod 8)) =
      trueRoundings G.Fpr G.key ⟨roles, 1, [], [0]⟩ by funext j; simp [trueRoundings, Plan.oldAt], serve_seq]
    refine on_seq o (on_beside C Hh Pd o (plan := ⟨roles, 1, [], [0]⟩) (z := RState.init F M) (at_eq hc) ⟨ok, by simp⟩ n f) ?_
    rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨_, ⟨plan, n₁, n₂⟩, sd, x, rfl, rfl, -, h⟩
    obtain ⟨rfl, d, -, x₁, x₂⟩ := h (unused_init sd)
    obtain rfl := d.records
    dsimp only
    rw [serve_map, on_map]
    refine on_mono o (on_tail C Hh Pd o h1 h2 h3 (signing_beside ..).aloof (sd := sd) f' fun ch v σ p => ?_)
      fun r ⟨_, e₂, _⟩ => ⟨sd, rfl, e₂⟩
    obtain ⟨b, n', t, e, sound, unspent, vals⟩ := joined_sound (n₁ := n₁) (n₂ := n₂) p
    obtain ⟨r₁, r₂⟩ := Ctx.rounds_at o known ok (Ctx.trueOld_true (G := G) ⟨_, n₁, n₂⟩ sd) me x₁ x₂
    have tags : Part.tags F M ((G.exTrue o ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd).P me) = some (t.batch.keyTag me,
        fun a => if a.val < 1 then (signingTags G.a.2 ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd (seedOf F M G.Fpr G.key roles (pieceOf me))
          (seedOf F M G.Fpr G.key roles (verifierPiece me)) (pieceOf me) (keyPieceAt G.piece roles (pieceOf me))).2 a else 0) := by
      rw [(vals me).2.1]
      refine Eq.trans ?_ (congrArg (fun x => some (x.1, fun a : Fin cap => if a.val < 1 then x.2 a else 0))
        (G.tags_seeds ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd (pieceOf me) (verifierPiece me) (pieceOf me) _))
      rcases signer_cases me with rfl | rfl
      exacts [Deal.tags_one o _ _ known, Deal.tags_two o _ _ known]
    rw [e]
    refine sign_beside p sound unspent G.Fpr G.key z (at_eq hc) rfl (vals me).1.symm tags rfl ?_ ?_ (r₁ 0 one_pos)
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (seed hc _ off.1).2 (seed hc _ off.2).2
    · rw [(vals me).2.2]
      exact known.sameTags.2.1 F M G.a.2 ⟨⟨roles, 1, [], [0]⟩, n₁, n₂⟩ sd _ _ me (keyPieceAt G.piece roles (pieceOf me)) 0 _
    · rw [sound.high, p.high, (vals 0).1, (vals 1).1]
      exact r₂ 0 one_pos
  next h =>
  have hh := not_exists.1 h
  have deal : dealing (W := .plain H expandA) G.c G.a.2 named (Wire.seeds Fw) keys roles =
      dealing G.c G.a.2 G.piece G.Fpr G.key roles := by
    unfold dealing
    split
    · next hc => rw [(seed hc 0 (by decide)).1, (seed hc 1 (by decide)).1, (seed hc 0 (by decide)).2, (seed hc 1 (by decide)).2]
    · rfl
  rw [deal, serve_seq]
  refine on_seq o (on_schedule C Hh Pd o (z := RState.init F M) (leaving_dealing o _ _ _ _ _ _) hh (fun _ => ⟨ok, by simp⟩)
    (on_dealing G o (plan := ⟨roles, 1, [], [0]⟩) hh ok (by simp))
    (Φ := fun rq sd u => Delivered G.a.2 G.piece G.Fpr G.key rq sd (RState.init F M) ⟨[], [], [], []⟩ u.1 u.2) f) ?_
  rintro ⟨_, ⟨z, _⟩, f'⟩ ⟨⟨plan, n₁, n₂⟩, sd, _, rfl, rfl, -, h⟩
  obtain ⟨rfl, d, -⟩ := h (unused_init sd)
  obtain rfl := d.records
  rw [serve_map, on_map]
  refine on_mono o (on_tail C Hh Pd o h1 h2 h3 (signing_deliver ..).aloof (sd := sd) f' fun ch v σ p => ?_)
    fun r ⟨_, e₂, _⟩ => ⟨sd, rfl, e₂⟩
  obtain ⟨b, n', t, e, sound, unspent, -⟩ := joined_sound (n₁ := n₁) (n₂ := n₂) p
  rw [e]
  exact sign_honest p sound unspent G.Fpr G.key z hh 0 0 0
end Nunatak.Whole.Witness
