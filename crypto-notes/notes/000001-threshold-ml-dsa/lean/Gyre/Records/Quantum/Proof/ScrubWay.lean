import Gyre.Records.Quantum.Proof.ScrubBase
import Gyre.Records.Quantum.Proof.Lazy
/-! # Which tags honest code reads in a move, and how its process moves on -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Scrub
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start Path lawWith_serve_eq)
open Gyre.Keyed.Typed (flat embed opens)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The process tests no more, so its keys stay. -/
def Locked (x : Proc p π) : Prop := x.halted = true ∨ x.seen.isSome
def Fit (x : Proc p π) : Prop := ∀ i, (x.keys i).isSome → Locked x
structure Moves (x y : Proc p π) : Prop where
  party : y.party = x.party
  duty : y.duty = x.duty
  batch : ∀ b, x.batch = some b → y.batch = some b
  said : x.said ⊆ y.said
  lock : Locked x → Locked y ∧ y.keys = x.keys
  fit : Fit x → Fit y
theorem Moves.refl (x : Proc p π) : Moves x x := ⟨rfl, rfl, fun _ => id, fun _ => id, fun h => ⟨h, rfl⟩, id⟩
theorem Moves.of {x y : Proc p π} (h₁ : y.party = x.party) (h₀ : y.duty = x.duty) (h₂ : y.batch = x.batch) (h₃ : x.said ⊆ y.said)
    (h₄ : y.keys = x.keys) (h₅ : Locked x → Locked y) : Moves x y :=
  ⟨h₁, h₀, fun _ h => h₂.trans h, h₃, fun h => ⟨h₅ h, h₄⟩, fun h i e => h₅ (h i (h₄ ▸ e))⟩
theorem Moves.num {x y : Proc p π} (h : Moves x y) : y.num = x.num := funext fun _ => by rw [Proc.num, Proc.num, h.duty]
/-- The tags that a call may read. -/
def Tags (P : Digest → ℕ → ℕ → Digest → Prop) : Service p.N π ⊕ In p π → Prop
  | .inr (.tag _ sid i l y) => P sid i l y
  | _ => True
/-- Digests are those of the table. -/
def AsT (T : Table p π) : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr (.hash h), d => d = T.hash h
  | _, _ => True
variable {T : Table p π} {P : Digest → ℕ → ℕ → Digest → Prop} {enc : Use × Digest → Bytes}
abbrev Way (T : Table p π) (P : Digest → ℕ → ℕ → Digest → Prop) (post : α → Prop) (c : Code p π α) : Prop :=
  Path (Tags P) (AsT T) post c
abbrev Any : α → Prop := fun _ => True
theorem w_ask {y : In p π} (h : Tags P (.inr y)) : Way T P Any (ask y) := ⟨h, fun _ _ => trivial⟩
theorem w_use (y : Service p.N π) : Way T P Any (use y) := ⟨trivial, fun _ _ => trivial⟩
theorem w_hash (x : Node p π) : Way T P (· = T.hash x) (hash x) := ⟨trivial, fun _ h => h⟩
theorem w_hash' (x : Node p π) : Way T P Any (hash x) := ⟨trivial, fun _ _ => trivial⟩
theorem w_seq {post : β → Prop} {c : Code p π α} {f : α → Code p π β} (h : Way T P Any c) (hf : ∀ a, Way T P post (f a)) :
    Way T P post (c >>= f) := h.bind fun a _ => hf a
theorem w_map {post : β → Prop} {c : Code p π α} {f : α → β} (h : Way T P Any c) (hf : ∀ a, post (f a)) : Way T P post (f <$> c) :=
  h.map fun a _ => hf a
theorem w_elim {γ : Type} {post : α → Prop} (o : Option γ) {a : Code p π α} {f : γ → Code p π α} (ha : Way T P post a)
    (hf : ∀ c, o = some c → Way T P post (f c)) : Way T P post (o.elim a f) := by
  cases o
  · exact ha
  · exact hf _ rfl
theorem w_ite {c : Prop} {i : Decidable c} {post : α → Prop} {a b : Code p π α} (ha : c → Way T P post a) (hb : ¬ c → Way T P post b) :
    Way T P post (@ite _ c i a b) := by
  split
  exacts [ha ‹_›, hb ‹_›]
theorem w_checked (c : Record p π) (i u d s) : Way T P Any (checked enc c i u d s) :=
  w_elim _ trivial fun _ _ => w_ite (fun _ => trivial) fun _ => w_use _
theorem w_signedBy (c : Record p π) (i u x s) : Way T P Any (signedBy enc c i u x s) := w_seq (w_hash' _) fun _ => w_checked ..
theorem w_signOn (i : Party p) (u : Use) (x : Node p π) : Way T P Any (signOn enc i u x) := w_seq (w_hash' _) fun _ => w_use _
theorem w_masked (b c sid i l κ k) : Way T P Any (masked b c sid i l κ k) := w_map (w_ask (by trivial)) fun _ => trivial
theorem w_gamma (sid i d) : Way T P Any (gamma sid i d) := w_seq (w_hash' _) fun _ => w_ask (by trivial)
theorem w_tagsOn {x : Proc p π} {sid y : Digest} (h : ∀ i, (x.keys i).isSome → P sid (x.num i) (x.num x.party) y) : Way T P Any (tagsOn x sid y) :=
  Path.each' fun l => w_elim _ trivial fun k e => by
    exact w_seq (w_ask (by trivial)) fun _ => w_map (w_ask (by exact h l (by rw [e]; rfl))) fun _ => trivial
theorem w_valid {x : Proc p π} {b : Batch p π} {y : Party p → Digest} {τ : Proofs p π}
    (h : ∀ i a, (b.M i).isSome → τ i = some (.inl a) → P b.sid (x.num x.party) (x.num i) (y i)) : Way T P Any (valid enc x b y τ) :=
  w_map (Path.each' fun i => w_ite (fun _ => trivial) fun hi => by
    split
    · next a e => exact w_seq (w_ask (by trivial)) fun _ => w_map (w_ask (by exact h i a (by simpa [Option.isSome_iff_ne_none] using hi) e)) fun _ => trivial
    · exact w_checked ..
    · trivial) fun _ => trivial
theorem w_part (x : Proc p π) (sid g : Digest) (G : Finset (Party p)) (b : ℕ) (a : List Fq) : Way T P Any (part x sid g G b a) :=
  Path.foldlM _ (fun _ _ _ => by
    exact w_seq (w_ask (by trivial)) fun _ => w_seq (w_ask (by trivial)) fun _ => w_seq (w_ask (by trivial)) fun _ => trivial) _
theorem w_unmask (x : Proc p π) (b : Batch p π) (i : Party p) (w : Parcel π) (a : Option (π.kem.CT × Key)) :
    Way T P Any (unmask x b i w a) := by
  unfold unmask
  dsimp only
  split
  · exact w_seq trivial fun _ => w_seq (w_ask (by trivial)) fun _ => w_seq (w_ask (by trivial)) fun _ => trivial
  · exact w_seq (w_use _) fun _ => w_seq (w_ask (by trivial)) fun _ => w_seq (w_ask (by trivial)) fun _ => trivial
theorem w_sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) :
    Way T P (· = T.hash (.statement (if locked then 3 + shown else 2) sid V (T.hash (.body v)))) (sharing locked shown sid V v) :=
  (w_hash _).bind fun _ e => e ▸ w_hash _
theorem w_allowed (c : Record p π) (approved : Option Digest) (key : Digest × Digest) (m : Bytes) (σ : Option (Sigs p π)) :
    Way T P Any (allowed enc c approved key m σ) := by
  cases σ with
  | none => exact w_map (w_hash' _) fun _ => trivial
  | some σ => exact w_seq (w_hash' _) fun _ => w_map (Path.each' fun _ => w_checked ..) fun _ => trivial
theorem w_linkTo (σ : Drawn p π) (a i u c ek) : Way T P Any (linkTo σ a i u c ek) := by
  unfold linkTo
  split
  exacts [w_elim _ trivial fun _ _ => w_use _, w_elim _ trivial fun _ _ => w_use _, w_use _]
theorem w_reach (σ : Drawn p π) (x) : Way T P Any (reach σ x) :=
  w_map (Path.each' fun _ => w_ite (fun _ => w_linkTo ..) fun _ => trivial) fun _ => trivial
theorem w_signGifts (i) (d : Duty p π) (sid V w) : Way T P Any (signGifts enc i d sid V w) :=
  w_seq (Path.mapM _ fun _ _ => w_elim _ trivial fun _ _ => w_hash' _) fun _ => w_seq (w_signOn ..) fun _ => trivial
theorem w_named (c : Record p π) : Way T P Any (named c) := w_seq (w_hash' _) fun _ => w_map (w_hash' _) fun _ => trivial
theorem w_sound (u) (c : Record p π) (s) : Way T P Any (sound enc u c s) :=
  w_map (Path.each' fun _ => w_ite (fun _ => w_signedBy ..) fun _ => trivial) fun _ => trivial
theorem w_enlist (σ : Drawn p π) (disk i job c links) : Way T P Any (enlist enc σ disk i job c links) := by
  unfold enlist
  dsimp only
  repeat' first
    | exact trivial | exact w_hash' _ | exact w_named _ | exact w_sound .. | refine w_elim _ ?_ fun _ _ => ?_
    | refine w_seq ?_ fun _ => ?_ | refine w_map ?_ fun _ => trivial | split
theorem w_welcome (σ : Drawn p π) (disk j who key c links sid V gifts cs) : Way T P Any (welcome enc σ disk j who key c links sid V gifts cs) := by
  unfold welcome
  repeat' first
    | exact trivial | exact w_hash' _ | exact w_named _ | exact w_sound .. | exact w_signedBy .. | refine Path.each' fun _ => ?_
    | refine w_elim _ ?_ fun _ _ => ?_ | refine w_seq ?_ fun _ => ?_ | refine w_map ?_ fun _ => trivial | split
theorem w_checkList (σ : Drawn p π) (x M a o) : Way T P (fun r => r.isSome → x.batch = none) (checkList enc σ x M a o) := by
  unfold checkList
  refine w_seq (w_seq (Path.each' fun _ => w_elim _ trivial fun _ _ => w_signedBy ..) fun _ => w_seq (Path.each' fun _ => Path.each' fun _ =>
    w_elim _ trivial fun _ _ => w_map (w_signedBy ..) fun _ => trivial) fun _ => trivial) fun _ => w_ite (fun _ h => by cases h) fun h => ?_
  exact w_seq (w_hash' _) fun _ => w_seq (Path.each' fun _ => w_ite (fun _ => w_linkTo ..) fun _ => trivial) fun _ _ => (not_not.1 h).1
theorem w_body {x : Proc p π} (hx : x.batch = none) (sid M o e k) : Way T P (fun r => Moves x r.2) (bodyOf enc x sid M o e k) := by
  unfold bodyOf parcels
  refine w_seq (Path.each' fun _ => w_ite (fun _ => w_map (w_ask (by trivial)) fun _ => trivial) fun _ => trivial) fun s =>
    w_seq (w_seq (Path.each' fun l => w_elim _ trivial fun _ _ => ?_) fun _ => w_map (Path.mapM _ fun _ _ => w_hash' _) fun _ => trivial) fun ⟨w, d⟩ =>
      w_seq (w_gamma ..) fun _ => w_seq (w_signOn ..) fun _ => ⟨rfl, rfl, fun b h => (by rw [hx] at h; cases h), fun _ => id, fun h => ⟨h, rfl⟩, id⟩
  split
  exacts [w_seq (w_ask (by trivial)) fun _ => w_seq (w_masked ..) fun _ => trivial, trivial]
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem w_test {x : Proc p π} (hx : ¬ Locked x) (b : Batch p π) (D : Finset (Party p))
    (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    Way T P (fun r => Moves x r.2) (test enc mat x b D h w sg a) := by
  have done {y : Proc p π} (h₁ : y.party = x.party) (h₀ : y.duty = x.duty) (h₂ : y.batch = x.batch) (h₃ : y.said = x.said) (h₄ : Locked y) :
      Moves x y := ⟨h₁, h₀, fun _ h => h₂.trans h, h₃ ▸ fun _ => id, fun h => (hx h).elim, fun _ _ _ => h₄⟩
  unfold test
  refine w_seq (w_map (Path.each' fun i => w_elim _ trivial fun _ _ => w_signedBy ..) fun _ => trivial) fun v => ?_
  try dsimp only
  split
  · exact .refl x
  refine w_seq (w_seq (Path.each' fun i => w_hash' _) fun _ => w_seq (Path.each' fun i => w_ite (fun _ => w_elim _ trivial fun _ _ =>
    w_gamma ..) fun _ => trivial) fun _ => trivial) fun o => ?_
  obtain ⟨ok, γ⟩ := o
  try dsimp only
  split
  · exact done rfl rfl rfl rfl (.inl rfl)
  refine w_seq (Path.each' fun i => w_elim _ trivial fun _ _ => w_unmask ..) fun keys => ?_
  try dsimp only
  split
  · refine w_seq (Path.each' fun i => ?_) fun _ => .of rfl rfl rfl (fun _ => id) rfl id
    split
    · exact w_signOn ..
    · trivial
  refine w_seq (Path.each' fun i => ?_) fun _ => ?_
  · split
    · exact w_map (w_ask (by trivial)) fun _ => trivial
    · trivial
  split
  · split
    · exact w_seq trivial fun _ => w_map (w_hash' _) fun _ => done rfl rfl rfl rfl (.inr rfl)
    · exact w_seq (w_map (w_hash' _) fun _ => trivial) fun _ => w_map (w_hash' _) fun _ => done rfl rfl rfl rfl (.inr rfl)
  · exact done rfl rfl rfl rfl (.inl rfl)
end Gyre.Records.Typed.Lifted.Scrub
