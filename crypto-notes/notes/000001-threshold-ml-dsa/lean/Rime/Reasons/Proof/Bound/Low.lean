import Rime.Proof.Identity.Game.Top
import Rime.Proof.Identity.Top
import Rime.Reasons.Statement.Claims
open Rime.Bound Rime.Encoding Rime.Model Rime.Model.Identity
noncomputable section
namespace Rime.Reasons.Tops
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Tool Rime.Identity
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

abbrev Lowered (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Keys ρ W → Prog (O ⊕ Send ρ W) (Lower ρ W Rep) (Forgery (setting ρ W))
def Fresh (B : Lowered ρ W Rep) : Prop := ∀ i, Common.Alike (B i) ((B i).via hedgeSend)
theorem down_fresh (A) : Fresh ((down ρ W Rep).run A) := fun i => by
  refine carry _ call _ (fun _ => .refl _) (fun x s => ?_) (fun _ _ => .refl _) (fun i => alike_of_eq (via_id _).symm) i
  have f (m s) : Keygen.Asks (fun y => Identity.beside (V := Nothing) (hedgeSend (Rep := Rep)) y = call y)
      (Model.fresh (ρ := ρ) (W := W) (Rep := Rep) m s) :=
    ⟨rfl, fun _ => trivial⟩
  rcases x with o | (p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩⟩)
  case inr.ack => exact alike_again _ _
  all_goals refine step_kept _ ?_
  · exact ⟨rfl, fun _ => trivial⟩
  · refine asks_bind ?_ fun _ => trivial
    simp only [Model.relay]; split_ifs
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact asks_bind (f ..) fun _ => trivial
  · refine asks_bind ?_ fun _ => trivial
    simp only [Model.relay]; split
    · exact asks_bind ⟨rfl, fun _ => trivial⟩ fun | some _ => asks_bind (f ..) fun _ => trivial | none => trivial
    · trivial
  · refine asks_bind ?_ fun _ => trivial
    simp only [Model.relay]; split
    exacts [⟨rfl, fun _ => trivial⟩, trivial]
  · refine asks_bind ?_ fun _ => trivial
    simp only [Model.relay]; split
    exacts [⟨rfl, fun _ => trivial⟩, trivial]

section
variable {v : Gains} {M : ℕ}
theorem pass_typed (B : Lowered ρ W (typed (signer ρ W)).Rep) (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) :
    v.Bounds Call.isOra ((toTyped ρ W).run B) ∧ Sends Call.isOra ((toTyped ρ W).run B) M := by
  have r := (Model.relayed ρ W).2 _ _ _ _ _ (Call.Reply (T := signer ρ W)) (fun | .inl z => .ora z | .inr y => y.call)
    (fun | .inl _, r => r | .inr _, r => r) Sum.isLeft Call.isOra (by rintro (z | y); rfl; cases y <;> rfl) B v M
  exact ⟨r.1 b, r.2 n⟩
theorem pass_bytes (C : Whole.Coding (signer ρ W)) (whole) (B : Lowered ρ W (bytes C whole).Rep) (b : v.Bounds Sum.isLeft B)
    (n : Sends Sum.isLeft B M) : v.Bounds Whole.Ask.isOra ((toBytes C whole).run B) ∧ Sends Whole.Ask.isOra ((toBytes C whole).run B) M := by
  unfold toBytes
  refine ((Model.relayed ρ W).2 _ _ _ _ _ _ _ _ Sum.isLeft Whole.Ask.isOra ?_ _ v M).imp (· b) (· n)
  rintro (z | y) <;> rfl
theorem pass_both (C : Whole.Coding (signer ρ W)) (B : Lowered ρ W (both C).Rep) (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) :
    v.Bounds (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run B) ∧ Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth C).run B) M := by
  unfold toBoth
  refine ((Model.relayed ρ W).2 _ _ _ _ _ _ _ _ Sum.isLeft (Wide.Ask.isOra Whole.Ask.isOra) ?_ _ v M).imp (· b) (· n)
  rintro ((z | z) | y) <;> rfl
theorem pass_mat (C : Whole.Coding (signer ρ W)) (B : Lowered ρ W (both C).Rep) (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) :
    (v.under (· + 1) 0).Bounds Call.isOra ((Wide.toMat _).run ((Wide.toWide C).run ((toBoth C).run B))) ∧
    Sends Call.isOra ((Wide.toMat _).run ((Wide.toWide C).run ((toBoth C).run B))) M := by
  obtain ⟨b₀, n₀⟩ := pass_both C B b n
  obtain ⟨b₁, n₁⟩ := ((Wide.passing tools).2 _ _).1 C _ v _ b₀ n₀
  obtain ⟨b₂, n₂⟩ := (Wide.passing tools).1 _ _ _ _ Call.isOra Wide.Plain (.ora <| .a ·) (fun _ A => A) _ v _ (fun _ => rfl) b₁ n₁
  exact ⟨b₂, n₂⟩
theorem hedged_mat (C : Whole.Coding (signer ρ W)) {B : Lowered ρ W (both C).Rep} (h : Fresh B) :
    Hedged ((Wide.toMat _).run ((Wide.toWide C).run ((toBoth C).run B))) :=
  mat_hedged (wide_hedged C (both_hedged C h))
end

variable (hρ : ρ ∈ allowed) {C' : PieceSet (setting ρ W)} {ld : Fin ρ.n} {y : Choice} (f : Bound.Fit C' ld) (oy : y.Ok) {m : Notion W.identity} (u : m.Ok)
  {weak : Bool} {v : Gains} {M : ℕ} (p : Pos v)
include hρ f oy u p
theorem low_typed (B : Lowered ρ W (typed (signer ρ W)).Rep) (h : Fresh B) (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) :
    (Model.below (typed _) (Model.claim weak)).chance B ≤ terms m C' ld y (Model.claim weak) ((toTyped ρ W).run B) v M := by
  obtain ⟨b', n'⟩ := pass_typed B b n
  rw [(Model.renamed ρ W _).1]
  refine ((Bound.claims.1.2 ρ hρ W C' ld y f oy _ v _ p b' n').1 _).trans ?_
  cases m with
  | named => exact le_rfl
  | hedged δ d =>
    have a := Identity.whole_le (d := d) hop (fitMasked hρ f) u p b' n' (typed_hedged h) (Model.claim weak) (masked C' y)
    unfold terms Bound.termsMasked Identity.termsMasked
    exact a
theorem low_bytes {w : Wire (setting ρ W)} (hw : Wired w) {whole} (B : Lowered ρ W (bytes (code w) whole).Rep) (h : Fresh B)
    (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) :
    let A := (Whole.toTyped (code w) whole).run ((toBytes (code w) whole).run B); let v' := v.under (Whole.weight whole) 0
    (Model.below (bytes (code w) whole) (Model.claim weak)).chance B ≤ terms m C' ld y (Model.claim weak) A v' M + heading m A v' M := by
  intro A v'
  obtain ⟨b', n'⟩ := pass_bytes (code w) whole B b n
  have e := ((Whole.claims.1.2 ρ hρ W C' ld y f oy w whole _ v _ hw ⟨p, b'⟩ n').1 (Model.claim weak)).1
  refine ((((Model.renamed ρ W _).2 _).1 whole _).le.trans e).trans ?_
  cases m with
  | named => exact le_rfl
  | hedged δ d =>
    obtain ⟨b₁, n₁⟩ := Whole.typed_pass (code w) tools whole b' n'
    have h' := sorted_hedged (code w) whole (bytes_hedged (code w) whole h)
    have p' := pos_under p (Whole.weight whole) 0
    have a := add_le_add (Identity.whole_le (d := d) hop (fitMasked hρ f) u p' b₁ n₁ h' (Model.claim weak) (masked C' y))
      (heading_le (d := d) hop (fitMasked hρ f) u p' b₁ n₁ h')
    unfold terms heading Bound.termsMasked Identity.termsMasked
    exact a
theorem low_both {w : Wire (setting ρ W)} (hw : Wired w) (B : Lowered ρ W (both (code w)).Rep) (h : Fresh B)
    (b : v.Bounds Sum.isLeft B) (n : Sends Sum.isLeft B M) : let A := (Wide.toWide (code w)).run ((toBoth (code w)).run B)
    (Model.below (both (code w)) (Model.claim weak)).chance B ≤ Wide.hidden v (30 * calls (setting ρ W) (Share.work ρ) M)
      (wide m C' ld y (Model.claim weak) A v M + heading m ((Wide.toMat _).run A) (v.under (· + 1) 0) M) := by
  intro A
  obtain ⟨b', n'⟩ := pass_both (code w) B b n
  have e := ((Wide.claims.2.1.2 ρ hρ W C' ld y f oy).2 w _ v _ hw ⟨p, b'⟩ n').1 (Model.claim weak)
  refine ((((Model.renamed ρ W _).2 _).2 _).le.trans e).trans ?_
  cases m with
  | named => exact le_rfl
  | hedged δ d =>
    obtain ⟨b₁, n₁⟩ := pass_mat (code w) B b n
    have a := hidden_le (A := A) (d := d) hop (fitMasked hρ f) u p b₁ n₁ (hedged_mat (code w) h) (Model.claim weak) (masked C' y)
      (30 * calls (setting ρ W) (Share.work ρ) M)
    unfold wide heading
    exact a
end Rime.Reasons.Tops
