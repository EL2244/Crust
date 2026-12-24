import Sylvanite.Proof.Math.Final.LocalGames
import Sylvanite.Proof.Math.Final.LazySame
/-! The lazy scheme and its simulators ask no string of a kind set aside. -/
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Bridge Hash Nizk

theorem ownSpare_eq {G : Type} {RG : G → Type} {α : Type}
    (A : (rom Bytes (RB Bytes Block)).Adv G RG α) : ownSpare A = own Aside A := by
  unfold ownSpare own; congr 2; funext q L
  rcases q with (e | b) | q <;> rfl

theorem off_askUsed (b : Bytes) : Off Aside (askUsed b) := by
  unfold askUsed; split
  · exact .ask fun h => h.elim ‹Used b›.1 fun l => ‹Used b›.2.not_ge l.2
  · exact .pure' _

theorem off_askBlocks (s n) : Off Aside (askBlocks s n) := by
  induction n with
  | zero => exact .pure' _
  | succ n ih => exact ih.bind fun _ => (off_askUsed _).map _

theorem off_askNonce (B dom g h n) : Off Aside (askNonce B dom g h n) := by
  refine (off_askUsed _).bind fun b => ?_
  dsimp only; split
  · exact (off_askBlocks ..).bind fun _ => .pure' _
  · exact .pure' _

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- Strings of a kind set aside, among strings and typed queries. -/
def SpareT : TQ C N → Prop := Sum.elim Aside fun _ => False
instance : DecidablePred (SpareT (C := C) (N := N))
  | .inl b => inferInstanceAs (Decidable (Aside b))
  | .inr _ => inferInstanceAs (Decidable False)

theorem off_liftR {α} (c : (C.seeding N).M α) : Off SpareT (liftR c : Comp (TQ C N) (TR C N) α) :=
  Cost.liftR ((Cost.zero c).mono_weight fun _ => by simp [wSet, SpareT])

theorem off_hashStr {b : Bytes} (h : ¬ Aside b) : Off SpareT (hashStr (C := C) (N := N) b) :=
  (Off.ask (Sp := SpareT) (q := .inl b) h).map _

/-- A string whose first word is the tag `tg id k i` has kind `k`. -/
theorem kindOf_tg {b : Bytes} {id k i : ℕ} (h2 : k < 256) (h3 : i < 2 ^ 32)
    (h : wordAt b 0 = tg id k i) : kindOf b = k := by
  rw [kindOf, h, tg, BitVec.toNat_ofNat]; omega

theorem not_spare_derive (m l : Bytes) : ¬ Aside (deriveIn C m l) := by
  have : wordAt (deriveIn C m l) 0 =
      wordAt ("Sylvanit".toList.map (BitVec.ofNat 8 ·.toNat)) 0 := rfl
  have k : kindOf (deriveIn C m l) = 0x61 := by unfold kindOf; rw [this]; decide +kernel
  simp [Aside, Spare, k]

theorem not_spare_kid2 {π : List Word} (l : π.length < 2 ^ 18) : ¬ Aside (hashIn (tg C.id 0 2) π) := by
  refine fun h => h.elim ?_ fun h => by simp [hashIn] at h; omega
  unfold Spare
  rw [kindOf_tg (b := hashIn _ π) (id := C.id) (k := 0) (i := 2) (by decide) (by decide) (wordAt_zero ..)]; decide

theorem not_spare_h2In (k) : ¬ Aside (h2In C k) := by
  unfold Aside Spare
  rw [kindOf_tg (b := h2In C k) (id := C.id) (k := 2) (i := 0) (by decide) (by decide) (wordAt_zero ..)]; simp

variable {Leak : Type} (W : (C.suite N).Codec) (Y : Parties C N Leak) (Good : P.PkWit → Prop)

theorem typed_avoids : (typed W Y Good).Avoids SpareT where
  derive _ _ := (off_hashStr (not_spare_derive _ _)).map _
  keyGen s := by
    unfold typed; dsimp only; split
    exacts [.pure' _, off_liftR _]
  blindEval _ _ _ := off_liftR _
  evaluate _ _ _ := (off_liftR _).map _
  verify _ _ _ _ := off_liftR _
  upkeep _ := (off_liftR _).map _
  validate _ _ := (off_liftR _).map _
  shorten b := by
    unfold typed; dsimp only; split
    · exact .pure' _
    · rename_i e
      refine (off_liftR _).bind fun _ => ?_
      have l := congrArg List.length (partialInv_eq e)
      have : (cut b).length < 2 ^ 20 := by unfold cut; split; exacts [‹_›, by simp]
      simp [Consts.encPk, Consts.header] at l
      split
      exacts [(off_hashStr (not_spare_kid2 (by omega))).map _, .pure' _]
  stored _ _ := (off_liftR _).map _
  blind _ _ _ := (Off.coin _).bind fun _ => (off_liftR _).map _
  finalize
    | none, _ => .pure' _
    | some _, _ => (off_liftR _).map _
  fn _ _ _ _ := off_liftR _

theorem clientSim_avoids : (clientSim W Good).Avoids SpareT := by
  constructor <;> unfold clientSim <;> dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact off_liftR _ 
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

theorem lastT_avoids : (lastT W Good).Avoids SpareT := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | q) hq
    · show Option.map _ _ = none
      cases e : Function.partialInv (h2In C) b with
      | none => rfl
      | some k =>
        unfold Function.partialInv at e
        split at e
        · exact absurd (‹∃ _, _›.choose_spec ▸ hq) (not_spare_h2In _)
        · cases e
    · rfl
  all_goals unfold lastT; dsimp only
  all_goals repeat' first
    | exact Off.pure' _ | exact Off.coin _ | exact off_liftR _ 
    | refine Off.map ?_ _ | refine Off.bind ?_ ?_ | intro _ | split

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (β : Bridge Bytes Block (C.seeding (proofs C.hashes c k)).Q (C.seeding (proofs C.hashes c k)).R)

theorem cost_lazyRead (q) : (lazyRead β q).Cost (wSet Aside) (wSet SpareT q) := by
  have r : ∀ q, Off Aside ((β.read q).subst askUsed) := fun q =>
    Cost.subst off_askUsed (Cost.zero _)
  rcases q with b | (q | (q | _ | _) | (q | _ | _)) | q
  · exact Cost.ask _
  all_goals first | exact off_askNonce .. | exact r _

variable (W : (C.suite (proofs C.hashes c k)).Codec)

theorem lazy_avoids (Y : Parties C (proofs C.hashes c k) Leak) : (lazy β W Y Good).Avoids Aside :=
  (typed_avoids W Y Good).lower (cost_lazyRead β)

theorem lazy_clientSim_avoids : ((clientSim W Good).lower (lazyRead β)).Avoids Aside :=
  (clientSim_avoids W Good).lower (cost_lazyRead β)

theorem lazy_last_avoids : ((lastT W Good).left (lazyRead β)).Avoids Aside :=
  (lastT_avoids W Good).left (cost_lazyRead β) fun _ h => h

end Sylvanite.Final
