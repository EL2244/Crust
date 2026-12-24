import Gyre.Keyed.Quantum.Proof.ScrubNear
/-! # Which tags honest code reads in a move, and how its process moves on -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted.Scrub
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
variable {p : Setup} {π : Primitives} {α β : Type}

theorem any_ans {Q : Type} {R : Q → Type} {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop} {c : Prog Q R α}
    (h : Path ok (fun _ _ => True) post c) : Path ok ans post c := by
  induction c with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r _ => ih r (h.2 r trivial)⟩
/-- The process tests no more, so its keys stay. -/
def Locked (x : Proc p π) : Prop := x.halted = true ∨ x.seen.isSome
def Fit (x : Proc p π) : Prop := ∀ i, (x.keys i).isSome → Locked x
structure Moves (x y : Proc p π) : Prop where
  party : y.party = x.party
  batch : ∀ b, x.batch = some b → y.batch = some b
  said : x.said ⊆ y.said
  lock : Locked x → Locked y ∧ y.keys = x.keys
  fit : Fit x → Fit y
theorem Moves.refl (x : Proc p π) : Moves x x := ⟨rfl, fun _ => id, fun _ => id, fun h => ⟨h, rfl⟩, id⟩
theorem Moves.of {x y : Proc p π} (h₁ : y.party = x.party) (h₂ : y.batch = x.batch) (h₃ : x.said ⊆ y.said) (h₄ : y.keys = x.keys)
    (h₅ : Locked x → Locked y) : Moves x y :=
  ⟨h₁, fun _ h => h₂.trans h, h₃, fun h => ⟨h₅ h, h₄⟩, fun h i e => h₅ (h i (h₄ ▸ e))⟩
/-- The tags that a call may read. -/
def Tags (P : Digest → Party p → Party p → Digest → Prop) : Service p.N π ⊕ In p π → Prop
  | .inr (.tag _ sid i l y) => P sid i l y
  | _ => True
/-- Digests are those of the table. -/
def AsT (T : Table p π) : (x : Service p.N π ⊕ In p π) → Two Service.Reply In.Out x → Prop
  | .inr (.hash h), d => d = T.hash h
  | _, _ => True
variable {T : Table p π} {P : Digest → Party p → Party p → Digest → Prop} {enc : Use × Digest → Bytes}
abbrev Way (T : Table p π) (P : Digest → Party p → Party p → Digest → Prop) (post : α → Prop) (c : Code p π α) : Prop :=
  Path (Tags P) (AsT T) post c
abbrev Any : α → Prop := fun _ => True
theorem of_plain {post : α → Prop} {c : Code p π α} (h : Path (NoStream (p := p) (π := π)) (fun _ _ => True) post c) : Way T P post c :=
  any_ans (h.mono (fun x h => by rcases x with _ | x; trivial; cases x <;> first | trivial | exact h.elim) fun _ => id)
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
theorem w_checked (i : Party p) (u : Use) (d : Digest) (sg : Option π.sig.Sig) : Way T P Any (checked enc i u d sg) :=
  w_elim _ trivial fun _ _ => w_use _
theorem w_signedBy (i : Party p) (u : Use) (x : Node p π) (sg : Option π.sig.Sig) : Way T P Any (signedBy enc i u x sg) :=
  of_plain (pn_signedBy ..)
theorem w_signOn (i : Party p) (u : Use) (x : Node p π) : Way T P Any (signOn enc i u x) := of_plain (pn_signOn ..)
theorem w_tagsOn {x : Proc p π} {sid y : Digest} (h : ∀ i, (x.keys i).isSome → P sid i x.party y) : Way T P Any (tagsOn x sid y) :=
  Path.each' fun l => w_elim _ trivial fun k e => by
    exact w_seq (w_ask (by trivial)) fun _ => w_map (w_ask (by exact h l (by rw [e]; rfl))) fun _ => trivial
theorem w_valid {x : Proc p π} {b : Batch p π} {y : Party p → Digest} {τ : Proofs p π}
    (h : ∀ i a, τ i = some (.inl a) → P b.sid x.party i (y i)) : Way T P Any (valid enc x b y τ) :=
  w_map (Path.each' fun i => by
    split
    · next a e => exact w_seq (w_ask (by trivial)) fun _ => w_map (w_ask (by exact h i a e)) fun _ => trivial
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
theorem w_allowed (approved : Option Digest) (key : Digest × Digest) (m : Bytes) (σ : Option (Sigs p π)) :
    Way T P Any (allowed enc approved key m σ) := by
  cases σ with
  | none => exact w_map (w_hash' _) fun _ => trivial
  | some σ => exact w_seq (w_hash' _) fun _ => w_map (Path.each' fun _ => w_checked ..) fun _ => trivial
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem w_test (c : Record p π) {x : Proc p π} (hx : ¬ Locked x) (b : Batch p π) (D : Finset (Party p))
    (h : Party p → Option (Head p)) (w : Party p → Option (Parcel π)) (sg : Sigs p π) (a : Party p → Option (π.kem.CT × Key)) :
    Way T P (fun r => Moves x r.2) (test enc mat c x b D h w sg a) := by
  have done {y : Proc p π} (h₁ : y.party = x.party) (h₂ : y.batch = x.batch) (h₃ : y.said = x.said) (h₄ : Locked y) : Moves x y :=
    ⟨h₁, fun _ h => h₂.trans h, h₃ ▸ fun _ => id, fun h => (hx h).elim, fun _ _ _ => h₄⟩
  unfold test
  refine w_seq (w_map (Path.each' fun i => w_elim _ trivial fun _ _ => w_signedBy ..) fun _ => trivial) fun v => ?_
  try dsimp only
  split
  · exact .refl x
  refine w_seq (w_seq (Path.each' fun i => w_hash' _) fun _ => w_seq (Path.each' fun i => w_elim _ trivial fun _ _ =>
    of_plain (pn_gamma ..)) fun _ => trivial) fun o => ?_
  obtain ⟨ok, γ⟩ := o
  try dsimp only
  split
  · exact done rfl rfl rfl (.inl rfl)
  refine w_seq (Path.each' fun i => w_elim _ trivial fun _ _ => w_unmask ..) fun keys => ?_
  try dsimp only
  split
  · refine w_seq (Path.each' fun i => ?_) fun _ => .of rfl rfl (fun _ => id) rfl id
    split
    · exact w_signOn ..
    · trivial
  refine w_seq (Path.each' fun i => ?_) fun _ => ?_
  · split
    · exact w_map (w_ask (by trivial)) fun _ => trivial
    · trivial
  split
  · split
    · exact w_seq trivial fun _ => w_map (w_hash' _) fun _ => done rfl rfl rfl (.inr rfl)
    · exact w_seq (w_map (w_hash' _) fun _ => trivial) fun _ => w_map (w_hash' _) fun _ => done rfl rfl rfl (.inr rfl)
  · exact done rfl rfl rfl (.inl rfl)
end Gyre.Keyed.Typed.Lifted.Scrub
