import Gyre.Async.Proof.Keys.CoverOwn
import Gyre.Async.Proof.Keys.CoverRun
import Gyre.Async.Proof.Keys.CoverStab
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Gyre.Async.Base.Cover Classical
variable {L : Type} [Field L] [Algebra Fq L]
variable {H : Bytes → Common.Out}

inductive Tables (L : Type)
  | h (x : Place (V L)) | g (x : Place (V L)) | m (x : MulCall (V L)) | r (x : SaltName (V L)) | p (x : PadName L)
theorem local_holds : Game.Local L := fun p u τ τ' υ ς π H m a σ => by
  let X : Tables L → Type := fun | .h _ => V L | .g _ => V L | .m _ => V L | .r _ => ℕ | .p _ => V L
  let join (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
 : (i : _) → X i :=
    fun | .h x => τ x | .g x => τ' x | .m x => υ x | .r x => ς x | .p x => π x
  let z := join τ τ' υ ς π
  have h1 (x) := read_near z (.h x)
  have h2 (x) := read_near z (.g x)
  have h3 (x) := read_near z (.m x)
  have h4 (x) := read_near z (.r x)
  have h5 (x) := read_near z (.p x)
  obtain ⟨S, hS, h⟩ := exists_of_near (Loc.comp₂ Prod.mk (Cover.move_loc (H := fun _ => H) p u h1 h3 h4 h5 (fun _ => rfl) a σ)
    (Loc.comp₂ Prod.mk (Cover.play_loc (H := H) p u h1 h2 h3 h4 h5 m a σ) (Cover.ahead_loc (H := H) p u h1 h2 h3 h4 h5 m a)))
  have part {Y : Type} (e : Y → Tables L) (he : Function.Injective e) : ∃ S' : Finset Y, ∀ x, e x ∈ S → x ∈ S' :=
    ⟨(hS.preimage he.injOn).toFinset, fun x hx => (Set.Finite.mem_toFinset _).2 hx⟩
  obtain ⟨S1, e1⟩ := part .h fun _ _ e => by cases e; rfl
  obtain ⟨S2, e2⟩ := part .g fun _ _ e => by cases e; rfl
  obtain ⟨S3, e3⟩ := part .m fun _ _ e => by cases e; rfl
  obtain ⟨S4, e4⟩ := part .r fun _ _ e => by cases e; rfl
  obtain ⟨S5, e5⟩ := part .p fun _ _ e => by cases e; rfl
  refine ⟨((S1 ∪ S2, S3, S4), S5), fun τ₁ τ₁' υ₁ ς₁ π₁ a1 a3 a4 a5 => ?_⟩
  have e := h (join τ₁ τ₁' υ₁ ς₁ π₁) fun i hi => by
    cases i
    exacts [(a1 _ (Finset.mem_union_left _ (e1 _ hi))).1, (a1 _ (Finset.mem_union_right _ (e2 _ hi))).2, a3 _ (e3 _ hi),
      a4 _ (e4 _ hi), a5 _ (e5 _ hi)]
  exact ⟨(Prod.ext_iff.1 e).1, Prod.ext_iff.1 (Prod.ext_iff.1 e).2⟩
theorem Cover.calls (p : Game.Setup L) : Cover.Calls p H where
  reply u x σ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ := Cover.reply_loc (H := fun _ => H) p u h1 h2 h3 h4 (fun _ => rfl) x σ
  keys u σ _ _ _ _ _ _ _ _ h1 h2 _ h4 _ := Cover.keysIn_loc (H := fun _ => H) p u h1 h2 h4 (fun _ => rfl) σ
  answer u _ h x m s _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 := Cover.answer_loc p u h1 h2 h3 h4 h5 h x m s
variable [Fintype L]
theorem settles_holds : Settles L := Cover.settles_of fun p _ => Cover.calls p
theorem long_real₃ (E : Env L) (H : Bytes → Common.Out) (a : Foe L) : ∃ I₀ : Idx L, ∀ I : Idx L, I.H = H → I₀.S ⊆ I.S → I₀.M ⊆ I.M →
    I₀.R ⊆ I.R → I₀.P ⊆ I.P → I₀.T ⊆ I.T → I₀.K ⊆ I.K → I₀.C ⊆ I.C →
    ∀ a', Resolves a a' → Enough E I a' ∧ Covers E I a' := Cover.long_real E H a
theorem sim_range₃ (p : Game.Setup L) (u : Public) (a : Foe L) (m : Rec L) {σ : Type}
    (h : (x : Ask) → σ → Coin.P (x.Reply × σ)) (s : σ) :
    (Set.range fun z : (Place (V L) → V L) × (Place (V L) → V L) × (MulCall (V L) → V L) ×
        (SaltName (V L) → Fin (2 ^ 256)) × (PadName L → V L) =>
      (a.serve (p.answer u H z.1 z.2.1 z.2.2.1 (fun x => (z.2.2.2.1 x).val) z.2.2.2.2) m).serve h s).Finite := by
  have _ (i : Cover.Five (Place (V L)) (Place (V L)) (MulCall (V L)) (SaltName (V L)) (PadName L)) :
      Finite (Cover.Five.Ans (V L) (V L) (V L) (Fin (2 ^ 256)) (V L) i) := by
    rcases i with _ | _ | _ | _ | _ <;> infer_instance
  refine (finite_range (X := Cover.Five.Ans (V L) (V L) (V L) (Fin (2 ^ 256)) (V L))
    (f := fun t => (a.serve (p.answer u H (fun x => t (.inl x)) (fun x => t (.inr (.inl x))) (fun x => t (.inr (.inr (.inl x))))
      (fun x => (t (.inr (.inr (.inr (.inl x))))).val) fun x => t (.inr (.inr (.inr (.inr x))))) m).serve h s) fun t₀ =>
      Cover.sim_reads (Cover.calls p) u σ h a m s _ _ t₀ _ _ _ _ _ (fun _ => read_near t₀ _) (fun _ => read_near t₀ _)
        (fun _ => read_near t₀ _) (fun _ => read_near t₀ _) fun _ => read_near t₀ _).subset ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨Cover.Five.pack z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2, rfl⟩
end Gyre.Async.Coupling
