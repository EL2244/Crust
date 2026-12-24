import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Bound
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ChunkBase
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopJoin
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopNone
import MoulinMajority.Adaptive.Counted.Proof.TopUp
/-! # The layers above the ideal signer have the distribution of the simulator on bytes, and they answer queries as ansOf does -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Function Common Cost Cost.Val Moulin.Proof MoulinMajority.Counted.Join.Keyed
open MoulinMajority.Counted.Join (coreL core_a core_tie)
open MoulinMajority.Counted.Programs (Returns Yields Never worth_map limit_same callVal tieBytes)
open MoulinMajority.Counted.Programs.Flat (comp_run step_comp)
open MoulinMajority.Counted.Forgery (Piece rowAt)
open MoulinMajority.Counted.Forgery.Laws (oraVal)
open Circuits (UniformCell)
open MoulinMajority.Adaptive.OnBytes.Counted (Call chunk)
open Chunk (streamAt chunk_streamAt chunk_at cellVal worth_way)
open Quantum (Same)
variable {G : Setup} (k : Kit G) {α : Type}

abbrev wireL (M : ℕ) (α : Type) := limited' (Stored.wired k α) Call.isOra M noCall
abbrev relayL (M : ℕ) := limited' (relayed k Win) Beneath.isOra (2 ^ 20 * (M + 2)) noBeneath
abbrev actsL (G : Setup) (all : Bool) (M : ℕ) := limited' (Stored.acts G all) Act.isOra (2 ^ 18 * (M + 2)) noAct
abbrev upper (all : Bool) (M : ℕ) :=
  ((((wireL k M Win).comp (vault true (Party G → Bytes) Win)).comp (relayL k M)).comp (actsL G all M)).comp (Adaptive.Stored.book G)
theorem wired_run (A : Counted.Adversary G α) : (wire k α).run (Counted.onWire A) = (Stored.wired k α).run A := by
  funext i
  refine congrArg (fun p => aside (wire k α).ν (p >>= fun r => (wire k α).last r.1 r.2)) ((Common.serve_via ..).trans ?_)
  exact congrArg (Prog.serve · _ _) (funext₂ fun z s => (Common.via_serve ..).symm)
variable {k}
attribute [local irreducible] Common.Sends
theorem upper_same (one : Stored.RelayLaw k) (two : Stored.OnceLaw k) (three : ChunkLaw k) (four : Stored.ActsLaw k) (c : Counts k) (ok : k.Ok)
    (w : Counted.width k ≤ 2 ^ 16) (all : Bool) {M} {A : Counted.Adversary G Win} (h : Common.Sends Call.isOra A M) :
    let D := (trimmedFalls G all).run (reduced (k := k) (Counted.onWire A))
    Common.Sends IdealSigner.Call.isOra D (32 * (2 ^ 18 * (M + 2) + 2)) ∧ ∀ i, Same (D i) ((upper k all M).run A i) := by
  obtain ⟨_, _, r, -, b, -⟩ := leads_falls (G := G) profilesFalls all
  obtain ⟨-, c₂, c₃⟩ := c Win (Counted.onWire A) M true ok w (by unfold Common.Sends at h ⊢; exact calls_onWire (!·) h)
  refine ⟨Shared.Gauss.Top.sends_on Hop.tools r b c₃, fun i => (four all _ ok.1).trans ?_⟩
  rw [show reduced (k := k) (Counted.onWire A) = _ from (comp_run _ _ _).trans (comp_run _ _ _)] at c₃ ⊢
  have a := step_comp (L := vault true _ Win) (C := wireL k M Win) (D := (wire k Win).run (Counted.onWire A))
    (fun i => wired_run k A ▸ limit_same h i) fun _ => .refl _
  have a := step_comp (L := OnBytes.relay k Win) (L₁ := relayL k M) a fun i =>
    (one Win _).trans ((two Win _).trans ((three Win _).trans (limit_same c₂ i)))
  rw [comp_run]
  exact step_comp (step_comp (L₁ := actsL G all M) a (limit_same c₃)) (fun _ => .refl _) i

/-! ## The values of queries -/
section
variable (P : (z : UniformCell × Part) → Parts UniformCell z) (s : HiddenStore G) (m : Memo)
def streamVal : UniformCell → Stream
  | .own x => (known s m x).elim (streamAt P (.own x)) (Sum.elim id (headed (streamAt P (.own x)))) | c => streamAt P c
def askVal : (f : Fun) → f.Ans
  | .hash y => P (.pub (.hash y), .short) | .g w y => streamVal P s m (Stored.target s (.g w y))
  | .prf key w y => streamVal P s m (Stored.target s (.prf key w y))
theorem target_pub {f f' : Fun} (h : Stored.target s f = .pub f') : f' = f := by
  cases f <;> simp only [Stored.target] at h
  all_goals (repeat' split at h) <;> first | exact (UniformCell.pub.inj h).symm | cases h
theorem worth_ask (f : Fun) : Chunk.worth (cellVal P) (Stored.ask s m f) = some (askVal P s m f) := by
  have own (x) : Chunk.worth (cellVal P) (Stored.own s m x) = some (streamVal P s m (.own x)) := by
    simp only [Stored.own, streamVal]
    rcases known s m x with _ | _ | _ <;> rfl
  cases f
  · rfl
  all_goals
    simp only [Stored.ask, askVal]
    split
    · rw [‹Stored.target _ _ = _›]; exact own _
    · rename_i h; rw [h, target_pub s h]; rfl
variable {Q Z : Type} {R : Q → Type} {V : Z → Type} {A : (x : Q) → R x → Prop} {F : (z : Z) → V z} {P}
theorem piece_gives {cell} (h : ∀ z, Returns A F (cell z) (P z)) (c : UniformCell) (i : Fin (2 ^ 14)) :
    Returns A F (piece s m cell c i) (chunk i (streamVal P s m c)) := by
  cases c with
  | pub f => exact chunk_streamAt P _ i ▸ h (_, .chunk i)
  | own x =>
    simp only [piece, streamVal]
    rcases known s m x with _ | _ | b
    · exact chunk_streamAt P _ i ▸ h (_, .chunk i)
    · exact .ret
    · refine .of_eq (funext fun j => ?_) ((h (_, .chunk i)).map _)
      rw [← chunk_streamAt P]
      simp only [chunk, Moulin.Engine.nth, dif_pos (show 2048 * i.val + j.val < 2 ^ 25 by omega)]; rfl
end
/-- The value r is what ansOf gives for z, where O and P hold the values of the private oracles. -/
def Gives (O : (z : Piece) → z.Ans) (P : (z : UniformCell × Part) → z.2.Ans) (s : HiddenStore G × Memo) (key : Shared.Gauss.Key × Mat)
    (z : Call G) (r : z.Reply) : Prop := ∀ (Q Z : Type) (R : Q → Type) (V : Z → Type) (F : (z : Z) → V z) hash ora cell set,
  (∀ z, Returns (R' := R) Never F (ora z) (O z)) → (∀ z, Returns Never F (cell z) (P z)) →
  Returns Never F (ansOf hash ora cell s.1 s.2 key.1 key.2 set z) r
theorem gives_g {O P s key} (w y i) : Gives (G := G) O P s key (.g w y i)
    (chunk i (callVal (fun rid ω => oraVal O (.tie rid ω)) (.g w y) (askVal P s.1 s.2 (.g w y)))) := fun _ _ _ _ _ _ _ _ _ o c => by
  refine (piece_gives s.1 s.2 c _ i).bind ?_
  simp only [callVal, rowAt, askVal]
  split_ifs with h
  · by_cases e : i = 0
    · subst e
      refine .of_eq (funext fun j => ?_) ((o _).map _)
      simp only [chunk, Moulin.Engine.nth, dif_pos (show 2048 * (0 : Fin (2 ^ 14)).val + j.val < 2 ^ 25 by omega)]
      simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
      split_ifs <;> rfl
    · rw [Option.filter_some, if_neg (by simpa using e)]
      refine .of_eq (funext fun j => ?_) .ret
      have : i.val ≠ 0 := fun h => e (Fin.ext h)
      simp only [chunk, Moulin.Engine.nth, dif_pos (show 2048 * i.val + j.val < 2 ^ 25 by omega), if_neg (show ¬ 2048 * i.val + j.val < 1280 by omega)]
  · exact .ret

/-! ## Queries pass through the layers -/
section
variable {M : ℕ} {ideal : Bool} {A : (x : StepCall G ⊕ SecretCall G) → Beneath G x → Prop} {s t F F'}
theorem top_a {rho v} (h : A (.inl (.move (.online (.ora (.a rho))))) v) :
    Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.a rho) v :=
  .limited rfl (Returns.down (x := Vault.ora (.a rho)) (Returns.down h .ret) .ret)
theorem top_hash {y u} (e : A (.inr (.ask (.hash y))) u) : Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.hash y) u :=
  .limited rfl (Returns.down (x := Vault.sec (.ask (.hash y))) (Returns.down e .ret) .ret)
theorem top_prf {key w y i u} (e : A (.inr (.ask (.prf key w y))) u) :
    Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.prf key w y i) (chunk i u) :=
  .limited rfl (Returns.down (x := Vault.sec (.ask (.prf key w y))) (Returns.down e .ret) .ret)
theorem top_g {T w y i u} (h : ∀ rid ω, A (.inl (.move (.online (.ora (.tie rid ω))))) (T rid ω)) (e : A (.inr (.ask (.g w y))) u) :
    Yields (wireL k M α) s (Yields (vault ideal (Party G → Bytes) α) t A F') F (.g w y i) (chunk i (callVal T (.g w y) u)) := by
  refine .limited rfl ?_
  change Returns _ F (Prog.via (R' := Two Vault.Reply Nothing) (fun y => .ask (.inl y) .ret)
    (Prog.bind ((·, s.2) <$> callFun (.g w y)) fun r => .ret (chunk i r.1, r.2))) (_, s.2)
  simp only [callVal]
  by_cases c : w = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = tieBytes x.1 x.2.1 x.2.2
  · rw [dif_pos c, show callFun (G := G) (.g w y) = _ from congrArg (Prog.ask (Vault.sec (.ask (.g w y)))) (funext fun _ => dif_pos (by exact c))]
    exact Returns.down (x := Vault.sec (.ask (.g w y))) (Returns.down e .ret) (Returns.down (x := Vault.ora _) (Returns.down (h _ _) .ret) .ret)
  · rw [dif_neg c, show callFun (G := G) (.g w y) = _ from congrArg (Prog.ask (Vault.sec (.ask (.g w y)))) (funext fun _ => dif_neg (by exact c))]
    exact Returns.down (x := Vault.sec (.ask (.g w y))) (Returns.down e .ret) .ret
end
section
variable {M : ℕ} {all : Bool} {A : (x : IdealSigner.Call) → x.Reply → Prop} {s t t' F F' F''}
theorem low_ora {z v} (h : A (.ora z) v) : Yields (relayL k M) s (Yields (actsL G all M) t (Yields (Adaptive.Stored.book G) t' A F'') F') F
    (.inl (.move (.online (.ora z)))) v :=
  .limited rfl (.marked rfl (worth_way F) (Returns.down (x := Act.move (.online (.ora z))) (Yields.limited rfl
    (Returns.down (x := Adaptive.Stored.Note.box (.ora z)) (Returns.down (x := IdealSigner.Call.ora z) h .ret) .ret)) .ret))
theorem low_ask {A} (f) : Yields (relayL k M) s A F (.inr (.ask f)) (askVal F s.2.1.1 s.2.1.2 f) :=
  .limited rfl (.marked rfl (worth_way F) ((Returns.side (worth_map (worth_ask F _ _ f) _)).map _))
end
variable {I' Q' α' : Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I' R' α'}
/-- The layer L answers each query as ansOf does. -/
structure Passes (L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I' R' α') (hash : Bytes → Prog (Q' ⊕ L.Z) (Two R' L.V) Out)
    (ora : Piece → L.Z) (f : (z : Piece) → L.V (ora z) → z.Ans) (cell : UniformCell × Part → L.Z) (g : (z : UniformCell × Part) → L.V (cell z) → z.2.Ans)
    (safe : L.σ → HiddenStore G × Memo) (key : L.σ → Shared.Gauss.Key × Mat) (set : L.σ → Chain.Cover) : Prop where
  h : ∀ y s, L.host (.h y) s = ((set s y).elim (hash y) pure).bind fun r => .ret (r, s)
  rest : ∀ z : Call G, z.isOra → (∀ y, z ≠ .h y) → ∀ s F, ∃ r, (∀ A, Yields L s A F z r) ∧
    Gives (fun z => f z (F (ora z))) (fun z => g z (F (cell z))) (safe s) (key s) z r
theorem Passes.twin {hash ora f cell g safe key set} (h : Passes L hash ora f cell g safe key set) (z : Call G) (s) (o : z.isOra) :
    MoulinMajority.Counted.Programs.Twin (L.host z s) ((·, s) <$> ansOf hash (fun z => f z <$> call (R := Two R' L.V) (.inr (ora z)))
      (fun z => g z <$> call (R := Two R' L.V) (.inr (cell z))) (safe s).1 (safe s).2 (key s).1 (key s).2 (set s) z) := by
  by_cases e : ∃ y, z = .h y
  · obtain ⟨y, rfl⟩ := e; exact .inl (h.h y s)
  exact .inr fun F => let ⟨r, a, b⟩ := h.rest z o (fun y u => e ⟨y, u⟩) s F
    ⟨_, a _, (b _ _ _ _ F _ _ _ _ (fun _ => .own .ret) fun _ => .own .ret).map _⟩
theorem passes_chain {J γ all κ M N first} {out : Chain.Claim → Chain.State → γ} {first' : I' → _} :
    Passes (chain (J := J) G.caps κ N (upper k all M) first out first') (fun y => call (R := Two _ _) (.inl y)) (fun z => .inl (.inr z)) (fun _ => id)
      (fun z => .inl (.inl (.inl (.inl (.inl (.inr z)))))) (fun _ => id) (·.1.1.1.1.1.2.2.1) (fun s => (rhoOf s.1.2.2.2.1, s.1.2.2.1)) (·.2.2.set) := by
  refine ⟨fun y s => chain_h (x := Call.h y) (s := s) (g := id) rfl, fun z o n s F => ?_⟩
  have one {A F z v} (h : A (.ora z) v) : Yields (limited' (Reduction.oneKey G.caps κ) IdealSigner.Call.isOra N MoulinMajority.Counted.Programs.noBox)
    s.1.1.2 A F (.ora z) v := .limited rfl (Returns.down (x := IdealSigner.Call.ora z) h .ret)
  cases z with
  | h y => exact absurd rfl (n y)
  | a rho => exact ⟨_, fun _ => .comp (.comp (.comp (.comp (.comp (.comp (.comp (top_a (low_ora (one (core_a rho)))))))))),
      fun _ _ _ _ _ _ _ _ _ o _ => Returns.ite id .ret (o (.a rho))⟩
  | hash y => exact ⟨_, fun _ => .comp (.comp (.comp (.comp (.comp (.comp (.comp (top_hash (low_ask _)))))))), fun _ _ _ _ _ _ _ _ _ _ c => c _⟩
  | g w y i => exact ⟨_, fun _ => .comp (.comp (.comp (.comp (.comp (.comp (.comp (top_g (fun _ _ => low_ora (one (core_tie ..))) (low_ask _)))))))),
      gives_g w y i⟩
  | prf key w y i => exact ⟨_, fun _ => .comp (.comp (.comp (.comp (.comp (.comp (.comp (top_prf (low_ask _)))))))),
      fun _ _ _ _ _ _ _ _ _ _ c => piece_gives _ _ c _ i⟩
  | _ => cases o
theorem Passes.bottom {I α σ : Type} {L : Layer (Party G → Bytes) (Call.Reply (G := G)) Win I Counted.Hash α'} {first : I' → Prog Q' R' (I × σ)}
    {last : α' → σ → Prog Q' R' α} {ora f cell g safe key set} (h : Passes L (fun y => call (R := Two Counted.Hash L.V) (.inl y)) ora f cell g safe key set)
    {x : Bytes → Q'} {u : ∀ y, R' (x y) → Out} :
    Passes (L.comp (Adaptive.Code.bottom (fun y => .ask (x y) fun r => .ret (u y r)) first last)) (fun y => .ask (.inl (x y)) fun r => .ret (u y r))
      (fun z => .inl (ora z)) f (fun z => .inl (cell z)) g (fun s => safe s.1) (fun s => key s.1) fun s => set s.1 := by
  refine ⟨fun y s => ?_, fun z o n s F => (h.rest z o n s.1 fun z => F (.inl z)).imp fun _ r => ⟨fun _ => .comp (r.1 _), r.2⟩⟩
  change _ <$> (L.host (.h y) s.1).serve _ _ = _
  rw [h.h]
  cases set s.1 y <;> rfl
end MoulinMajority.Adaptive.OnBytes.Code
