import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemPlan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.TopLaw
/-! # The solver against ML-KEM answers queries in place -/
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
open Classical Function Shared.Games Moulin.Proof Common
open MoulinMajority.Counted.Programs (Returns Yields Never callVal split_host twin_same)
open MoulinMajority.Counted.Forgery (Piece rowAt)
open MoulinMajority.Counted.Forgery.Laws (oraVal worth_ora)
open Circuits (UniformCell)
open Counted (Call chunk)
open Counted.Kem (Asked)
open Chunk (way streamAt chunk_streamAt cellVal cellFront worth_way worth_light)
variable {G : Setup} {k : Kit G} {p : Party G × Party G} {M : ℕ} {d₁ : (z : Call G) → z.Reply} {d₃ : (x : StepCall G ⊕ SecretCall G) → Beneath G x}
  {d₄ : (x : SecretCall G) → x.Reply}
attribute [local irreducible] Stored.whole Stored.head

section
variable (P : (z : UniformCell × Part) → Parts UniformCell z)
def flagVal : (z : Bool × UniformCell) → z.2.Ans | (true, c) => cellVal P c | (false, c) => cellFront c (cellVal P c)
theorem worth_flag : ∀ z, Chunk.worth P (way z) = some (flagVal P z) | (true, c) => worth_way P c | (false, c) => worth_light P c
/-- The value of a call in the open that the safe answers itself. -/
def safeVal (s : Safe G) : (f : Fun) → f.Ans
  | .g w y => match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
    | some x => let t := y.drop (encode [x.1]).length; let u := streamAt P (.own (3, x.2.1, label "source", t))
      if t = x.2.2.1 then headed u x.2.2.2 else u
    | none => streamAt P (.pub (.g w y))
  | f => cellVal P (.pub f)
variable {P} {Q Z : Type} {R : Q → Type} {V : Z → Type} {F : (z : Z) → V z} {O : (z : Piece) → z.Ans} {ora : (z : Piece) → Prog _ (Two R V) z.Ans}
  {cell : (z : UniformCell × Part) → Prog _ (Two R V) z.2.Ans}
theorem gen_gives (h : ∀ z, Returns Never F (cell z) (P z)) (s : Safe G) (w y i) : Returns Never F (gen cell s w y i) (chunk i (safeVal P s (.g w y))) := by
  simp only [gen, safeVal]
  cases List.find? _ s.opened <;> dsimp only
  · exact chunk_streamAt P _ i ▸ h (_, .chunk i)
  refine .of_eq (funext fun j => ?_) ((h (_, .chunk i)).map _)
  rw [← chunk_streamAt P]
  split_ifs
  · simp only [chunk, Moulin.Engine.nth, dif_pos (show 2048 * i.val + j.val < 2 ^ 25 by omega)]; rfl
  · rfl
theorem g_gives (o : ∀ z, Returns Never F (ora z) (O z)) (h : ∀ z, Returns Never F (cell z) (P z)) (s : Safe G) (w y i) :
    Returns Never F (answers ora cell s (.g w y i)) (chunk i (callVal (fun rid ω => oraVal O (.tie rid ω)) (.g w y) (safeVal P s (.g w y)))) := by
  refine (gen_gives h s w y i).bind ?_
  generalize safeVal P s (.g w y) = u
  simp only [callVal, rowAt]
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
end

theorem safe_ask {s A F} (f : Fun) (h : ∀ key y, f ≠ .prf key (label "pair") y) : Yields (safeL k M d₄) s A F (.ask f) (safeVal F s.2.1 f) := by
  refine .limited rfl (.split (worth_flag F) ?_)
  change Returns _ _ (Prog.via _ (_ <$> _ <$> s.2.1.ask f)) _
  cases f <;> simp only [Safe.ask, safeVal]
  · exact .own .ret
  · cases List.find? _ s.2.1.opened <;> exact .own .ret
  · rw [if_neg fun e => h _ _ (by rw [e])]; exact .own .ret
theorem core_ora {s A F} (z) : Yields (coreL M d₃) s A F (.inl (.move (.online (.ora z)))) (oraVal F z) :=
  .limited rfl (.split (worth_ora F) (Returns.own .ret))
theorem core_ask {s F f u} {A : (x : SecretCall G) → x.Reply → Prop} (h : A (.ask f) u) : Yields (coreL M d₃) s A F (.inr (.ask f)) u :=
  .limited rfl (.split (worth_ora F) (Returns.down (x := SecretCall.ask f) h .ret))
theorem passes_twin (z : Call G) (s) (o : Counted.Kem.Call.passes z) :
    MoulinMajority.Counted.Programs.Twin ((chain k p M d₁ d₃ d₄).host z s) ((·, s) <$> answers oraK safeK s.1.2.2.1 z) := .inr fun F => by
  have top {z : Call G} {s A F r} (o : z.isOra) (h : Yields (Code.wireL k M Win) s A F z r) : Yields (wireL k M d₁) s A F z r := by
    unfold Yields at h ⊢; dsimp only at h ⊢; rwa [if_pos o] at h ⊢
  cases z
  case h y => exact ⟨_, Yields.comp (.comp (.comp (.comp (.limited rfl (Returns.down (x := Vault.ora (.h y)) (Returns.down (core_ora _) .ret) .ret))))),
    .own .ret⟩
  case a rho => exact ⟨_, Yields.comp (.comp (.comp (.comp (top rfl (top_a (core_ora _)))))), .own .ret⟩
  case hash y => exact ⟨_, Yields.comp (.comp (.comp (.comp (top rfl (top_hash (core_ask (safe_ask _ nofun))))))), .own .ret⟩
  case g w y i => exact ⟨_, Yields.comp (.comp (.comp (.comp (top rfl (top_g (fun _ _ => core_ora _) (core_ask (safe_ask _ nofun))))))),
    (g_gives (ora := oraK) (cell := safeK) (fun _ => .own .ret) (fun _ => .own .ret) ..).map _⟩
  case prf key w y i =>
    refine ⟨_, Yields.comp (.comp (.comp (.comp (top rfl (top_prf (core_ask (safe_ask _ fun _ _ e => ?_))))))), .map (.of_eq ?_ (.own .ret)) _⟩
    · cases e; simp [Counted.Kem.Call.passes] at o
    · exact (chunk_streamAt (fun z => F (.inl (.inr z))) _ i).symm
  all_goals cases o
theorem ring_peeks {F} (key y i) (s : Keys G) : ∃ u t, Returns Never (fun z => F (.inr z)) ((split (ringM k p) (V' := Parts UniformCell)
    (fun z => Stored.Part.law z.2) way).host (true, .ask key y) s) (u, t) ∧ Returns (R' := Asked) (V := KemV) Never F (peek ringK key y i s) (chunk i u, t) := by
  obtain ⟨s, pk, l, stop⟩ := s
  rw [split_host]
  cases stop <;> dsimp only [toKem, peek]
  · rw [if_neg (by simp), if_neg (by simp), Ring.step]
    generalize s.point true key y = x
    rcases x with ⟨a | a, b⟩ <;> exact ⟨_, _, .through (worth_flag _) (.own .ret),
      .map (.of_eq (chunk_streamAt (fun z => F (.inr z)) _ i).symm (.own .ret)) _⟩
  · rw [if_pos (by simp), if_pos rfl]; exact ⟨_, _, .ret, .ret⟩
theorem safe_logs (key y t) : (safeL k M d₄).host (.ask (.prf key (label "pair") y)) t = .ask (.inl (true, .ask key y)) fun r => .ret (r, t) := by
  change _ <$> Prog.via _ (Prog.via _ (_ <$> _ <$> t.2.1.ask _)) = _
  rw [Safe.ask, if_pos rfl]; rfl
theorem chain_logs (key y i s) : (chain k p M d₁ d₃ d₄).host (.prf key (label "pair") y i) s =
    (right ((ringL k p).host (true, .ask key y) s.2)).bind fun r => .ret (chunk i r.1, s.1, r.2) := by
  have e : ((((wireL k M d₁).comp (vault false (Party G → Bytes) Win)).comp (coreL M d₃)).comp (safeL k M d₄)).host (.prf key (label "pair") y i) s.1 =
      .ask (.inl (true, .ask key y)) fun r => .ret (chunk i r, s.1) := by
    change _ <$> Prog.bind (right ((safeL k M d₄).host (.ask (.prf key (label "pair") y)) s.1.2)) _ = _
    rw [safe_logs]; rfl
  exact (congrArg (fun q => _ <$> Prog.serve _ q s.2) e).trans (Law.bind_assoc ..)
theorem logged_twin (key y i) (s) : MoulinMajority.Counted.Programs.Twin ((chain k p M d₁ d₃ d₄).host (.prf key (label "pair") y i) s)
    (logged k p M d₁ d₃ d₄ (.prf key (label "pair") y i) s) := by
  have go {q q'} (e : (ringL k p).host (true, .ask key y) s.2 = q) (e' : logged k p M d₁ d₃ d₄ (.prf key (label "pair") y i) s = q') :=
    congrArg₂ MoulinMajority.Counted.Programs.Twin ((chain_logs key y i s).trans (congrArg (fun q => (right q).bind _) e)) e'
  by_cases h : s.2.1 < 2 ^ 280
  · refine (go (if_pos h) (if_pos h)).mpr (.inr fun F => ?_)
    obtain ⟨u, t, a, b⟩ := ring_peeks (k := k) (p := p) (F := F) key y i s.2.2
    exact ⟨_, ((a.map _).right).bind .ret, b.map _⟩
  · exact (go (if_neg h) (if_neg h)).mpr (.inl rfl)
variable (k p)
theorem flatLaw : FlatLaw k p := fun M d₁ d₃ d₄ A i hi => by
  have := twin_same (chain k p M d₁ d₃ d₄) call (flat k p M d₁ d₃ d₄).host (fun z s => ?_) A i
  · simp only [Common.via_self] at this
    rwa [show (chain k p M d₁ d₃ d₄).first i = (flat k p M d₁ d₃ d₄).first i from congrArg _ (if_pos hi).symm] at this
  rw [show (call z).serve (chain k p M d₁ d₃ d₄).host s = (chain k p M d₁ d₃ d₄).host z s from Cost.Sim.bind_ret _]
  by_cases h : Counted.Kem.Call.passes z
  · exact (congrArg _ (if_pos h)).mpr (passes_twin z s h)
  refine (congrArg (MoulinMajority.Counted.Programs.Twin _) (if_neg h)).mpr ?_
  cases z
  case prf key w y j => obtain rfl : w = label "pair" := by simpa [Counted.Kem.Call.passes] using h
                        exact logged_twin ..
  all_goals exact .inl rfl
end MoulinMajority.Adaptive.OnBytes.Code.Solver
