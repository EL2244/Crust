import Rime.Proof.Adaptive.Narrow
import Rime.Proof.HashBytes.CleanSize
import Rime.Proof.HashBytes.OrderKey
import Rime.Proof.HashBytes.Read
import Rime.Proof.KeyGeneration.NameTool
import Rime.Reasons.Statement.Claims
import Rime.Witness.Live.KeyEval
open Rime.Model Rime.Whole
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {W : World ρ.n} {α β ι : Type}

def Plain : Ora (signer ρ W) → Prop
  | .h x => Whole.Small x | .a _ => True | .s (.commit ..) => True | _ => False
def Only (p : Y (signer ρ W) α) : Prop := Asks Plain p.run
theorem Only.pure (a : α) : Only (Pure.pure a : Y (signer ρ W) α) := trivial
theorem Only.failure : Only (Alternative.failure : Y (signer ρ W) α) := trivial
theorem Only.bind {p : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} (h : Only p) (h' : ∀ a, Only (f a)) : Only (p >>= f) :=
  asks_bind (p := p.run) h fun | none => trivial | some a => h' a
theorem Only.H {x : Point (setting ρ W)} (h : Whole.Small x) : Only (Rime.H (T := signer ρ W) x) := ⟨h, fun _ => trivial⟩
theorem Only.expand (x : Key) : Only (expandA (T := signer ρ W) x) := ⟨trivial, fun _ => trivial⟩
theorem Only.commit (gid j sd) : Only (OptionT.lift (call (Ora.s (T := signer ρ W) (Masked.Point.commit gid j sd))) : Y (signer ρ W) _) :=
  ⟨trivial, fun _ => trivial⟩
theorem Only.need (o : Option α) : Only (Rime.need o : Y (signer ρ W) α) := trivial
theorem Only.test (b : Prop) : Only (Rime.test b : Y (signer ρ W) Unit) := by unfold Rime.test; split <;> trivial
theorem Only.tested {b : Prop} {f : Unit → Y (signer ρ W) β} (h : b → Only (f ())) : Only (Rime.test b >>= f) := by
  unfold Rime.test; split
  exacts [h ‹_›, trivial]
theorem Only.needed {o : Option α} {f : α → Y (signer ρ W) β} (h : ∀ a ∈ o, Only (f a)) : Only (Rime.need o >>= f) := by
  cases o; exacts [trivial, h _ rfl]
theorem Only.ite {c : Prop} {d : Decidable c} {p q : Y (signer ρ W) α} (h : Only p) (h' : Only q) : Only (@_root_.ite _ c d p q) := by
  split <;> assumption
theorem Only.elim {o : Option ι} {p : Y (signer ρ W) α} {f : ι → Y (signer ρ W) α} (h : Only p) (h' : ∀ a, Only (f a)) : Only (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem Only.mapM {l : List ι} {f : ι → Y (signer ρ W) α} (h : ∀ a, Only (f a)) : Only (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem Only.all {l : List ι} {f : ι → Y (signer ρ W) Unit} (h : ∀ a, Only (f a)) : Only (Rime.all l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Only.bind (h a) fun _ => ih
theorem Only.attempt {c : Y (signer ρ W) α} (h : Only c) : Only (Reasons.attempt c) := asks_bind (p := c.run) h fun _ => trivial
theorem Only.failing {c : Party (setting ρ W) → Y (signer ρ W) Unit} {l} (h : ∀ j ∈ l, Only (c j)) : Only (Reasons.failing c l) := by
  induction l with
  | nil => trivial
  | cons j l ih => exact (h j (by simp)).attempt.bind fun _ => .ite (ih fun i m => h i (by simp [m])) (.pure _)
theorem Only.orSay {w} {c : Y (signer ρ W) Unit} (h : Only c) : Only (Reasons.orSay w c) := h.attempt.bind fun _ => .pure _
theorem Only.naming {l} {c : Party (setting ρ W) → Y (signer ρ W) Unit} (h : ∀ j ∈ l, Only (c j)) : Only (Reasons.naming l c) :=
  (Only.failing h).bind fun _ => .pure _
theorem Only.unnamed {l} {c : Party (setting ρ W) → Y (signer ρ W) Unit} (h : ∀ j ∈ l, Only (c j)) : Only (Reasons.unnamed l c) :=
  (Only.failing h).bind fun _ => .pure _
theorem Only.namingBelow {i} {c : Party (setting ρ W) → Y (signer ρ W) Unit} (h : ∀ j, Only (c j)) : Only (Reasons.namingBelow i c) :=
  (Only.failing fun j _ => h j).bind fun _ => .pure _
theorem Only.firstOf {c : Y (signer ρ W) (Option Why)} {l d} (h : Only c) (h' : Only (Reasons.firstOf l d)) : Only (Reasons.firstOf (c :: l) d) :=
  h.bind fun _ => .elim h' fun _ => .pure _
theorem Only.last {d : Y (signer ρ W) Why} (h : Only d) : Only (Reasons.firstOf [] d) := h
theorem Only.guard {w} {b : Prop} {l d} (h : b → Only (Reasons.firstOf (W := W) l d)) :
    Only (Reasons.firstOf (Reasons.orSay w (Rime.test b) :: l) d) := by
  unfold Rime.test; split
  exacts [h ‹_›, trivial]
theorem Only.sized {l : List ι} {f : ι → Y (signer ρ W) α} {k : List α → Y (signer ρ W) β} (h : ∀ a, Only (f a))
    (h' : ∀ r : List α, r.length = l.length → Only (k r)) : Only (l.mapM f >>= k) := by
  induction l generalizing k with
  | nil => exact h' [] rfl
  | cons a l ih =>
    rw [List.mapM_cons, LawfulMonad.bind_assoc]
    refine (h a).bind fun x => ?_
    rw [LawfulMonad.bind_assoc]
    exact ih fun r e => by rw [LawfulMonad.pure_bind]; exact h' _ (by simp [e])
attribute [local irreducible] Only
theorem only_tries (key sid) (C : PieceSet (setting ρ W)) (l) : Only (pieceTries (T := signer ρ W) key sid C l) := by
  induction l with
  | nil => exact .failure
  | cons r l ih => rw [pieceTries]; exact (Only.H (x := .piece ..) trivial).bind fun _ => (Only.need _).bind fun _ => .ite (.pure _) ih
theorem only_piece (s sid) (C : PieceSet (setting ρ W)) : Only (piece (T := signer ρ W) s sid C) :=
  (Only.H (x := .pieceKey ..) trivial).bind fun _ => only_tries ..
theorem only_keyId (K sid) (i j : Party (setting ρ W)) : Only (keyId (T := signer ρ W) K sid i j) :=
  (Only.H (x := .id _) trivial).bind fun _ => .pure _
variable (few : ρ.n ≤ 5)
include few
theorem only_view (V) {k : ℕ} (hk : k < 2 ^ 16) {es : Party (setting ρ W) → Entry (setting ρ W)} (h : ∀ j, Whole.Small (.entry (es j))) :
    Only (view (T := signer ρ W) V k es) :=
  Only.sized (fun j => .H (h j)) fun _ e => .H (x := .view ..) ⟨hk, by rw [e, parties_len]; change ρ.n < _; omega, by simp⟩
omit few in
theorem only_loadWhy (i) (P : Public (setting ρ W)) (x) : Only (loadWhy i P x) := by
  unfold loadWhy
  repeat' first
    | with_reducible first
      | exact Only.pure _ | exact Only.test _ | exact Only.expand _ | exact only_piece .. | exact only_keyId ..
      | apply Only.firstOf | apply Only.last | apply Only.attempt | apply Only.orSay | apply Only.namingBelow
      | apply Only.bind | apply Only.mapM | apply Only.ite | intro _
    | exact Only.H (x := .rootKey _) trivial | dsimp only
theorem only_roundWhy {p : Description (setting ρ W)} (h : p.name.length < 256) (i x) (a : Run (setting ρ W)) (r) : Only (roundWhy p i x a r) := by
  have n := Whole.num_lt (G := setting ρ W) few
  cases a <;> cases r <;> unfold roundWhy <;> try exact .pure _
  case three.three =>
    refine .guard fun t => .firstOf (.naming fun j m => ?_) (.firstOf (.naming fun j m => ?_) (.last (.pure _)))
    · refine (Only.H (x := .pair ..) ⟨n _, n _⟩).bind fun _ => (Only.H (x := .tag ..) ?_).bind fun _ => .test _
      have := Whole.sent_lt (G := setting ρ W) few j i; have := t.2.1 j m; show _ < _; omega
    · exact (Only.H (x := .description _) h).bind fun _ => (Only.H (x := .pair ..) ⟨n _, n _⟩).bind fun _ =>
        (Only.H (x := .pad _) trivial).bind fun _ => (Only.H (x := .dealDigest ..) (Whole.hide_lt few ..)).bind fun _ => .test _
  all_goals repeat' first
    | with_reducible first
      | exact Only.pure _ | exact Only.test _ | exact only_loadWhy ..
      | apply Only.firstOf | apply Only.last | apply Only.orSay | apply Only.naming | apply Only.unnamed
      | apply Only.bind | apply Only.mapM | apply Only.all | apply Only.elim | intro _
    | refine Only.H ?_; first | trivial | exact h | exact ⟨by omega, n _⟩ | (show _ < _; simp)
    | dsimp only
theorem only_whyFrom (d) (y : Move ρ W) {s : Model.State ρ W} (h : ∀ p ∈ s.description, p.name.length < 256) : Only (whyFrom d y s) := by
  cases y with
  | name => exact .failure
  | start | ack => exact (Only.test _).bind fun _ => .pure _
  | deliver m r =>
    refine .needed fun p e => (Only.need _).bind fun ⟨j, _⟩ => (Only.need _).bind fun a => (Only.test _).bind fun _ =>
      Only.bind ?_ fun _ => only_roundWhy few (h p e) ..
    cases a <;> cases r <;> unfold keysFrom <;> first
      | exact .pure _ | exact Only.bind (Only.mapM fun j => .H (x := .pairKey (d.pairs.getD j.val 0)) trivial) fun _ => .pure _
  | recover j r =>
    exact (Only.need _).bind fun _ => (Only.test _).bind fun _ => ((Only.test _).bind fun _ => .pure _).attempt.bind fun _ =>
      .firstOf (.orSay (.test _)) (.last (.elim (.pure _) fun _ => only_loadWhy ..))
  | request m y =>
    refine (Only.need _).bind fun ⟨_, _⟩ => (Only.test _).bind fun _ => ?_
    cases y
    · exact .failure
    · exact (Only.test _).bind fun _ => .pure _
    · exact (Only.test _).bind fun _ => .pure _
    · exact (Only.need _).bind fun _ => (Only.failing fun _ _ => (Only.commit ..).bind fun _ => .test _).bind fun _ => .pure _
omit few

theorem via_only {Z : Type} {V : Z → Type} {r r' : (z : Ora (signer ρ W)) → Prog Z V z.Ans} (e : ∀ z, Plain z → r z = r' z)
    {p : X (signer ρ W) α} (h : Asks Plain p) : p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => exact (congrArg (· >>= _) (e z h.1)).trans (congrArg _ (funext fun b => ih b (h.2 b)))
section
variable (hρ : ρ ∈ allowed) {w : Encoding.Wire (setting ρ W)} (hw : Model.Wired w)
include hρ hw
theorem shown_read (whole : Bool) {z : Ora (signer ρ W)} (h : Plain z) (n : ∀ rho, z ≠ .a rho) (o) :
    (code w).reading (Whole.stream (Whole.shown (code w) whole ((code w).code z) o)) z = (code w).reading (Whole.stream o) z := by
  have S := Whole.sounds.2 ρ hρ W w hw.1 hw.2.2
  obtain ⟨hn, ht, hK⟩ := (show ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 by have := allowed_sizes ρ hρ; omega)
  have good : Whole.Good (code w) z := by
    rcases z with x | rho | x | y
    · exact Whole.good_small S ⟨hw.1, hw.2.1, hn, hw.2.2.short⟩ h
    · exact (n rho rfl).elim
    · cases x <;> first | exact h.elim | skip
      exact Whole.good_own S (z := .s (.commit ..)) ⟨trivial, sizeMasked hn ht hK hw.2.2.short (.commit ..) trivial fun _ _ _ _ _ e => nomatch e⟩
    · exact h.elim
  unfold Whole.shown
  split
  · rfl
  · rw [good.resolve_left fun ⟨rho, e⟩ => n rho e]; exact S.fill z _ _ n
end
theorem reads_same (hρ : ρ ∈ allowed) : Readers fun (Φ : Face (signer ρ W)) read _ =>
    Φ.Steady ∧ ∀ z, Plain z → (read z).via Φ.shown = Φ.text z := by
  refine ⟨⟨(steadies ρ W).1, fun _ _ => rfl⟩, fun w hw => ⟨fun whole => ⟨((steadies ρ W).2 w hw).1 whole, fun z h => ?_⟩,
    ⟨((steadies ρ W).2 w hw).2, fun z h => ?_⟩, Adaptive.Narrow.full_steady _, fun z _ => Small.via_call _⟩⟩
  · have e := shown_read hρ hw whole h
    rcases z with x | rho | x | y
    · exact congrArg (Prog.ask _) (funext fun o => congrArg Prog.ret (e nofun o))
    · rfl
    · exact congrArg (Prog.ask _) (funext fun o => congrArg Prog.ret (e nofun o))
    · exact h.elim
  · have e := shown_read hρ hw false h
    rcases z with x | rho | x | y
    · exact congrArg (Prog.ask _) (funext fun o => congrArg Prog.ret (e nofun o))
    · refine Eq.trans ?_ (bind_pure (Wide.expandA Wide.shake rho)).symm
      simp only [readBoth, Wide.expandA, Moves.via_each]
      exact congrArg (each 6) (funext fun r => congrArg (each 5) (funext fun s => rfl))
    · exact congrArg (Prog.ask _) (funext fun o => congrArg Prog.ret (e nofun o))
    · exact h.elim
end Rime.Reasons
