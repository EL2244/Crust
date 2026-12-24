import Rime.Proof.Identity.Carry
import Rime.Proof.IdentityClaims
open Rime.Identity
noncomputable section
namespace Rime.Model.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Identity
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type} {G : Setting} {T : Signer G}

theorem step_kept {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') {x : Q} {s : L.σ}
    {τ' : (y : Q') → Prog Q' R' (R' y)} (k : Keygen.Asks (fun y => Identity.beside (V := L.V) τ' y = call y) (L.host x s)) :
    Alike ((call x).serve L.host s) (((call x).serve L.host s).via (Identity.beside τ')) := by
  rw [show (call x).serve L.host s = L.host x s from bind_pure (L.host x s), via_kept k]

def hedgeSend : (y : O ⊕ Send ρ W) → Prog (O ⊕ Send ρ W) (Lower ρ W Rep) (Lower ρ W Rep y)
  | .inr (.ack i gid _) => .draw (unif Key) fun r => call (Sum.inr (Send.ack i gid r))
  | y => call y
def hedgeAsk (C : Whole.Coding T) : (x : Whole.Ask C) → Prog (Whole.Ask C) Whole.Ask.Reply x.Reply
  | .send (.away i (.ack gid _)) _ => .draw (unif Key) fun r => call (Whole.Ask.send (.away i (.ack gid r)) trivial)
  | .send (.away ..) _ => pure none
  | x => call x
def hedgeBare (C : Whole.Coding T) : (x : Wide.Ask (Wide.Bare C)) →
    Prog (Wide.Ask (Wide.Bare C)) (Wide.Ask.Reply Whole.Ask.Reply) (x.Reply Whole.Ask.Reply)
  | .send (.send (.away i (.ack gid _)) _) _ =>
      .draw (unif Key) fun r => call (Wide.Ask.send (Whole.Ask.send (.away i (.ack gid r)) trivial) nofun)
  | .send (.send (.away ..) _) _ => pure none
  | x => call x
def hedgePlain : (x : Wide.Ask (Wide.Plain (T := T))) →
    Prog (Wide.Ask (Wide.Plain (T := T))) (Wide.Ask.Reply (Call.Reply (T := T))) (x.Reply Call.Reply)
  | .send (.away i (.ack gid _)) _ => .draw (unif Key) fun r => call (Wide.Ask.send (Call.away i (.ack gid r)) nofun)
  | .send (.away ..) _ => pure none
  | x => call x

theorem down_hedged (A) (i) : Alike ((down ρ W Rep).run A i) (((down ρ W Rep).run A i).via hedgeSend) := by
  refine carry _ call _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (fun i => alike_of_eq (via_id _).symm) i
  have f (m s) : Keygen.Asks (fun y => Identity.beside (V := Nothing) (hedgeSend (Rep := Rep)) y = call y)
      (fresh (ρ := ρ) (W := W) (Rep := Rep) m s) :=
    ⟨rfl, fun _ => trivial⟩
  rcases x with o | (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩⟩)
  case inr.ack => exact alike_again _ _
  all_goals refine step_kept _ ?_
  · exact ⟨rfl, fun _ => trivial⟩
  · simp only [down, relay]; split_ifs
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact f ..
  · simp only [down, relay]; split
    · exact asks_bind ⟨rfl, fun _ => trivial⟩ fun | some _ => asks_bind (f ..) fun _ => trivial | none => trivial
    · trivial
  · simp only [down, relay]; split
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · simp only [down, relay]; split
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
theorem typed_hedged {B} (h : ∀ i, Alike (B i) ((B i).via hedgeSend)) : Hedged (T := signer ρ W) ((toTyped ρ W).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with o | y
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem bytes_hedged (C : Whole.Coding (signer ρ W)) (whole) {B} (h : ∀ i, Alike (B i) ((B i).via hedgeSend)) (i) :
    Alike ((toBytes C whole).run B i) (((toBytes C whole).run B i).via (hedgeAsk C)) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with o | y
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem both_hedged (C : Whole.Coding (signer ρ W)) {B} (h : ∀ i, Alike (B i) ((B i).via hedgeSend)) (i) :
    Alike ((toBoth C).run B i) (((toBoth C).run B i).via (hedgeBare C)) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with (o | o) | y
  · exact .refl _
  · exact .refl _
  · cases y <;> first | exact alike_again _ _ | exact .refl _
theorem sorted_hedged (C : Whole.Coding T) (whole) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeAsk C))) :
    Hedged ((Whole.toTyped C whole).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with (y | rho) | ⟨x, ok⟩
  · cases whole <;> exact .refl _
  · exact .refl _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem wide_hedged (C : Whole.Coding T) {B} (h : ∀ i, Alike (B i) ((B i).via (hedgeBare C))) (i) :
    Alike ((Wide.toWide C).run B i) (((Wide.toWide C).run B i).via hedgePlain) := by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨(y | rho) | ⟨x, ok⟩, u⟩
  · exact .refl _
  · exact .refl _
  · exact (u rho rfl).elim
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem mat_hedged {B} (h : ∀ i, Alike (B i) ((B i).via hedgePlain)) : Hedged ((Wide.toMat T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  rcases x with p | ⟨x, u⟩
  · exact .refl _
  · cases x
    case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
    all_goals exact .refl _
theorem rec_hedged {B : Rime.Attacker T} (h : Hedged B) : Hedged ((Whole.toRec T).run B) := fun i => by
  refine carry _ _ _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) h i
  cases x
  case away j x => cases x <;> first | exact alike_again _ _ | exact .refl _
  all_goals exact .refl _
theorem faced : Faced := fun _ _ =>
  have two {B} (h : Hedged B) := And.intro h (rec_hedged h)
  ⟨fun A => two (typed_hedged (down_hedged A)), fun C => ⟨fun whole A => two (sorted_hedged C whole (bytes_hedged C whole (down_hedged A))),
    fun A => two (mat_hedged (wide_hedged C (both_hedged C (down_hedged A))))⟩⟩
end Rime.Model.Identity
