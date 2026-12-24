import SpongeEnd.Kem
/-! How often the adversaries against ML-KEM read the tables. -/
namespace Threshold.Moulin.Perm
open Skel E2E.RO E2E.AK
open Lang (Oracle)

/-- A program that asks a game and points, with the points answered by O; f and g carry queries and answers of the game. -/
def feed {Q A Q' A' α : Type} (O : Oracle) (f : Q → Q') (g : A' → A) : Prog (Q ⊕ XQ) (A ⊕ E2E.Y) α → Prog Q' A' α
  | .ret x => .ret x
  | .ask (.inl q) k => .ask (f q) fun a => feed O f g (k (.inl (g a)))
  | .ask (.inr p) k => feed O f g (k (.inr (O p)))
  | .coin d k => .coin d fun b => feed O f g (k b)
/-- The value of a program in each state, if r values results and a values a query from the values of its answers. Coins are averaged. -/
def worth {Q A α σ : Type} (r : α → σ → Rat) (a : Q → (A → σ → Rat) → σ → Rat) : Prog Q A α → σ → Rat
  | .ret x => r x
  | .ask q k => a q fun y => worth r a (k y)
  | .coin d k => fun s => d.E fun b => worth r a (k b) s
/-- One program that asks at most u points has the values of D O for each O. -/
def Reads {Q A α : Type} {Q' A' : Oracle → Type} (f : ∀ O, Q → Q' O) (g : ∀ O, A' O → A) (u : Nat) (D : ∀ O, Prog (Q' O) (A' O) α) : Prop :=
  ∃ P : Prog (Q ⊕ XQ) (A ⊕ E2E.Y) α, P.Budget (Sum.elim (fun _ => 0) fun _ => 1) u ∧
    ∀ O (σ : Type) r a, worth (σ := σ) r a (feed O (f O) (g O) P) = worth r a (D O)
variable (O : Oracle)
/-- The same queries and answers, at the types of the other KEM. -/
def toQ : KemQ mlkem.toKem → KemQ (mlkemAt O).toKem | .ek p => .ek p | .enc p => .enc p | .dec p c => .dec p (@id Bytes c)
def ofA : E2E.RO.KemA (mlkemAt O).toKem → E2E.RO.KemA mlkem.toKem | .ek e => .ek (@id Bytes e) | .ct c k => .ct (@id Bytes c) k | .key k => .key k
def toO : OQ mlkem → OQ (mlkemAt O)
  | .ek p => .ek p | .enc p => .enc p | .dec p c => .dec p (@id Bytes c) | .test c k => .test (@id Bytes c) k | .corruption p l => .corruption p (@id (List Bytes) l)
def ofM (e : Made (mlkemAt O)) : Made mlkem := ⟨e.p, @id Bytes e.ct, e.m, e.k⟩
def ofO : OA (mlkemAt O) → OA mlkem
  | .ek e => .ek (@id Bytes e) | .ct e c o => .ct (@id Bytes e) (@id Bytes c) (o.map (ofM O)) | .key k => .key k | .ok => .ok | .won => .won
  | .opened e d l => .opened (@id Bytes e) (@id Bytes d) (l.map (ofM O))
end Threshold.Moulin.Perm
