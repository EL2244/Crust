import Glaze.Game.Quantum.Proof.Argument.Plan
import Glaze.Game.Quantum.Databases.Proof.Follows
/-! # Rules for linked code, and what all worlds share -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Board
open Common hiding Vec
open Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Databases (Linked Surely)

section Rules
variable {P α α' β β' : Type} {RP : P → Type} {Out Rel : β → β' → Prop}
theorem linked_pure {b b'} (h : Out b b' ∨ Rel b b') : Linked Out Rel 0 (pure b : Prog P RP β) (pure b') :=
  fun _ _ _ => Coupled.pure (h.imp id fun r => ⟨r, rfl⟩)
theorem linked_bind {R₀ : α → α' → Prop} {p : Prog P RP α} {p' : Prog P RP α'} {f : α → Prog P RP β} {f' : α' → Prog P RP β'}
    (h : Linked (fun _ _ => False) R₀ 0 p p') (k : ∀ a a', R₀ a a' → Linked Out Rel 0 (f a) (f' a')) :
    Linked Out Rel 0 (p >>= f) (p' >>= f') := fun τ g u => by
  rw [lawWith_seq, lawWith_seq]
  simpa using (h τ g u).bind fun r r' e => by
    obtain ⟨e, e'⟩ := e.resolve_left id
    rw [← e']; exact k _ _ e τ g r.2
/-- The same code first, whose results meet `I`. -/
theorem linked_same {I : α → Prop} {p : Prog P RP α} {f : α → Prog P RP β} {f' : α → Prog P RP β'} (h : Leaves I p)
    (k : ∀ a, I a → Linked Out Rel 0 (f a) (f' a)) : Linked Out Rel 0 (p >>= f) (p >>= f') := by
  refine linked_bind (R₀ := fun a a' => a = a' ∧ I a) (fun τ g u => ?_) fun a a' e => e.1 ▸ k a e.2
  refine .of_joint ((lawWith g p u).map fun r => (r, r)) ?_ ?_ fun c hc => ?_
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact PMF.map_id _
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact .inr ⟨⟨rfl, lawWith_leaves h u r hr⟩, rfl⟩
theorem linked_both (p : Prog P RP α) {f : α → Prog P RP β} {f' : α → Prog P RP β'}
    (k : ∀ a, Linked Out Rel 0 (f a) (f' a)) : Linked Out Rel 0 (p >>= f) (p >>= f') := linked_same (Hop.leaves_true p) fun a _ => k a
/-- A draw on the right alone. -/
theorem linked_right (μ : PMF α') {p : Prog P RP β} {f' : α' → Prog P RP β'} (k : ∀ b ∈ μ.support, Linked Out Rel 0 p (f' b)) :
    Linked Out Rel 0 p (sample μ >>= f') := fun τ g u F F' one le => by
  rw [mean_lawWith_sample_seq, one_mul, add_zero]
  exact le_mean _ fun b hb => by simpa using k b hb τ g u F F' one le
theorem linked_lost {p : Prog P RP β} (h : Leaves (fun b => ∀ b', Out b b') p) (p' : Prog P RP β') : Linked Out Rel 0 p p' :=
  fun _ g u F F' _ le => by
    rw [one_mul, add_zero]
    exact mean_le _ fun a ha => le_mean _ fun b _ => le a b (.inl (lawWith_leaves h u a ha b.1))
theorem linked_map {γ γ' : Type} {Out' Rel' : γ → γ' → Prop} {p : Prog P RP γ} {p' : Prog P RP γ'} {f : γ → β} {f' : γ' → β'}
    (h : Linked Out' Rel' 0 p p') (a : ∀ b b', Out' b b' → Out (f b) (f' b')) (b : ∀ b b', Rel' b b' → Rel (f b) (f' b')) :
    Linked Out Rel 0 (f <$> p) (f' <$> p') := fun τ g u => by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((h τ g u).mono (fun r r' c => c.imp (a _ _) fun c => ⟨b _ _ c.1, c.2⟩) le_rfl le_rfl)
theorem surely_of {E : β → Prop} {p : Prog P RP β} (h : Leaves E p) : Surely E p := fun _ _ u => lawWith_leaves h u
theorem leaves_then {E : β → Prop} (p : Prog P RP α) {f : α → Prog P RP β} (h : ∀ a, Leaves E (f a)) : Leaves E (p >>= f) :=
  Hop.leaves_bind (Hop.leaves_true p) fun a _ => h a
theorem leaves_fmap {E : β → Prop} {p : Prog P RP α} {f : α → β} (h : Leaves (fun a => E (f a)) p) : Leaves E (f <$> p) :=
  Hop.leaves_bind h fun _ e => e
theorem leaves_serve {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog P RP (R x × σ)} {I : σ → Prop}
    (keep : ∀ x s, I s → Leaves (I ·.2) (h x s)) (p : Prog Q R α) {s} (hs : I s) : Leaves (I ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact Hop.leaves_bind (keep x s hs) fun r e => ih r.1 e
end Rules

variable {Γ : Setting} {α β σ : Type}
theorem slot_pure (a : α) : Slot (fun _ => true) 1 (pure a : Deep Γ α) := .inr ⟨pure a, trivial, rfl⟩
theorem slot_apart (z : Apart Γ) : Slot (fun _ => true) 1 (apart z) := .inr ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_stored (c : Cell Γ) : Slot (fun _ => true) 1 (stored c) := .inl ⟨c, id, rfl⟩
theorem slot_narrow (c : Cell Γ) : Slot (fun _ => true) 1 (narrow <$> stored c) := .inl ⟨c, narrow, rfl⟩
theorem slot_elim (o : Option β) {p : Deep Γ α} {f : β → Deep Γ α} (h : Slot (fun _ => true) 1 p) (h' : ∀ b, Slot (fun _ => true) 1 (f b)) :
    Slot (fun _ => true) 1 (o.elim p f) := by cases o; exacts [h, h' _]
theorem slot_salted {X : Type} (o x salt) (cell : Option B24 → Cell Γ) : Slot (fun _ => true) 1 (salted (X := X) o x salt cell) := by
  unfold salted
  cases o.filter _
  · exact slot_narrow _
  · dsimp only [Option.elim]; split_ifs; exacts [slot_pure _, slot_narrow _]
/-- A read is one query, one call of a private oracle, or a listed value. -/
theorem slot_read (g : Bench Γ) (z : Ora₃ Γ) : Slot (fun _ => true) 1 (g.read z) := by
  cases z with
  | leaf b p x salt => unfold Bench.read; dsimp only; exact slot_elim _ (slot_apart (.inl _)) fun _ => slot_salted ..
  | entries b k x salt =>
    unfold Bench.read; dsimp only; split_ifs
    · exact slot_elim _ (slot_apart (.inl _)) fun _ => slot_salted ..
    · exact slot_apart _
  | node l r => exact slot_narrow _
  | block b root t => unfold Bench.read; dsimp only; cases short b; exacts [slot_apart _, slot_narrow _]
  | tree l r => unfold Bench.read; dsimp only; cases List.findSome? _ _; exacts [slot_stored _, slot_pure _]
  | finish t q v n => unfold Bench.read; dsimp only; cases Option.filter _ _; exacts [slot_apart (.inl (.finish t q v n)), slot_apart (.inr _)]
  | degree b root => exact slot_apart _
  | mix t => exact slot_apart _
  | points t q => exact slot_apart _
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
theorem host_read (run : Uses' Γ σ) (s₀ : σ) (last : Prop → Bench Γ × σ → β) (z : Ora₃ Γ) (s) :
    (world₄ C cap run s₀ last).host (.inl z) s = (·, s) <$> s.2.1.read z := Functor.map_map ..
theorem answers (run : Uses' Γ σ) (s₀ : σ) (last : Prop → Bench Γ × σ → β) :
    (world₄ C cap run s₀ last).Answers Sum.isLeft (fun _ => true) 1 := by
  rintro (z | x) s hx
  · exact ⟨_, slot_read _ z, host_read ..⟩
  · cases hx
theorem deeply_eq (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (𝒟 : User Γ) (E : β → Prop) :
    deeply F 𝒟 E = (Common.mean (Databases.Proof.played mark (Env.random Apart.law).answer (F.player 𝒟 ())
      (Extract.empty 𝒟.start, ∅, fun _ => none)) fun r => ind (E r.1)).toReal := by
  rw [deeply, Env.pr_eq_mean]
  exact congrArg _ ((mean_pure ..).trans (mean_lawWith_map ..))
/-- A program with writes keeps the honest pools. -/
theorem pen_faked (toils : Bool) (p : Pen Γ α) (g : Bench Γ) : Leaves (·.2.faked = g.faked) (g.pen toils p) := by
  refine leaves_serve (I := fun g' : Bench Γ => g'.faked = g.faked) ?_ p rfl
  rintro (z | ⟨z, d⟩) g' e <;> cases z <;> first | exact e | exact Hop.leaves_map _ fun _ => e | skip
  exact Hop.leaves_map _ fun _ => by dsimp only; split_ifs <;> exact e
end Glaze.Game.Quantum.Argument.Board
