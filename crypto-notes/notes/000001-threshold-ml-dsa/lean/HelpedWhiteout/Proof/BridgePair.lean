import HelpedWhiteout.Proof.BridgeTied
import HelpedWhiteout.Proof.PlanGame
/-! # The two hosts of the public part, and one program under both -/
noncomputable section
namespace HelpedWhiteout.Bridge
open Common Common.Hop Classical Finset Function Plan
variable {G : Setting} {α β : Type}

/-- What the dealer drew. -/
structure Drawn (G : Setting) where (a : Rho × Mat) (t : Vec 6 Fq) (F : Party G → Share G) (key : Party G × Party G → Key)
/-- The secrets of tokens on the left, the record of the sessions, and their secrets of tokens. -/
structure Core (G : Setting) where
  (mine : ℕ × Label G → Share G × Seed) (L : Sessions.Log G) (tok : Label G → Share G × Seed)
abbrev Inner (G : Setting) := ((Rho × Mat) × Vec 6 Fq × (Party G → Share G)) × Sessions.Log G × (Label G → Share G × Seed)
abbrev Left (G : Setting) := List (Word G) × Secrets G
abbrev Right (G : Setting) := ((Party G × Party G → Key) × List (Word G)) × Inner G
abbrev Table (G : Setting) := (z : Side G ⊕ Sessions.Point G) → Both G z
def Drawn.left (c : Drawn G) (l : List (Word G)) (J : Core G) : Left G := (l, ⟨c.a.2, c.F, c.key, J.mine⟩)
def Drawn.inner (c : Drawn G) (J : Core G) : Inner G := ((c.a, c.t, c.F), J.L, J.tok)
def Drawn.right (c : Drawn G) (l : List (Word G)) (J : Core G) : Right G := ((c.key, l), c.inner J)
/-- Hidden keys under strict tags. -/
def leftHost : (x : Hook G) → Left G → OnBoth G (x.Ans × Left G) := Law.nest strictly hiddenHost
/-- The host of the sessions. -/
def innerHost (x : Sessions.Call G) (s : Inner G) : Prog (Sessions.Point G) Sessions.Point.Ans (x.Reply × Inner G) :=
  (fun r => (r.1, s.1, r.2)) <$> Sessions.step (Sessions.real s.1.1.2 s.1.2.2) x s.2
abbrev below : (y : Sessions.Call G ⊕ Side G) → Inner G → OnBoth G (Two Sessions.Call.Reply Side.Ans y × Inner G) :=
  under Side.Ans innerHost
/-- The front over the sessions. -/
def rightHost : (x : Hook G) → Right G → OnBoth G (x.Ans × Right G) :=
  Law.nest (fun x s => (fun r => (r.1, s.1, r.2)) <$> outer s.1 x s.2) below

/-- Related results: the left one is lost, or the values are equal and the states come from one joint state. -/
def Joined (c : Drawn G) (D : α → Prop) (P : α → Core G → Prop) (r : α × Left G) (r' : α × Right G) : Prop :=
  D r.1 ∨ r.1 = r'.1 ∧ ∃ l J, P r.1 J ∧ r.2 = c.left l J ∧ r'.2 = c.right l J
/-- The program runs under both hosts from a joint state, with any list of sent tags. -/
def Pair (g : Table G) (c : Drawn G) (p : Code G α) (J : Core G) (D : α → Prop) (P : α → Core G → Prop) : Prop :=
  ∀ l, Tied g (Joined c D P) (p.serve leftHost (c.left l J)) (p.serve rightHost (c.right l J))
abbrev Never : α → Prop := fun _ => False
variable {g : Table G} {c : Drawn G} {p : Code G α} {J : Core G} {D D' : α → Prop} {P P' : α → Core G → Prop}
theorem Pair.pure {a : α} (h : P a J) : Pair g c (pure a) J D P := fun l => .pure (.inr ⟨rfl, l, J, h, rfl, rfl⟩)
theorem Pair.mono (h : Pair g c p J D P) (d : ∀ a, D a → D' a) (i : ∀ a J, P a J → P' a J) : Pair g c p J D' P' := fun l =>
  (h l).mono fun _ _ e => e.imp (d _) fun ⟨e, l, J, k, a⟩ => ⟨e, l, J, i _ _ k, a⟩
theorem Pair.bind {f : α → Code G β} {D : β → Prop} {S : β → Core G → Prop} (h : Pair g c p J Never P)
    (h' : ∀ a J, P a J → Pair g c (f a) J D S) : Pair g c (p >>= f) J D S := fun l => by
  rw [serve_seq, serve_seq]
  refine (h l).bind ?_
  rintro ⟨a, s⟩ ⟨a', t⟩ (e | ⟨rfl, l, J, e, rfl, rfl⟩)
  exacts [e.elim, h' a J e l]
theorem Pair.map {f : α → β} {D : β → Prop} {S : β → Core G → Prop} (h : Pair g c p J Never fun a => S (f a)) :
    Pair g c (f <$> p) J D S := h.bind fun _ _ e => .pure e
theorem Pair.draw {γ : Type} {μ : PMF γ} {f : γ → Code G α} (h : ∀ x ∈ μ.support, Pair g c (f x) J D P) :
    Pair g c (.draw μ f) J D P := fun l => .draw fun x m => h x m l
theorem Pair.dead (h : Leaves D p) : Pair g c p J D P := fun _ => (Tied.dead (leaves_serve h _ _)).mono fun _ _ e => .inl e
theorem Pair.call {x : Hook G} {D} {P : x.Ans → Core G → Prop}
    (h : ∀ l, Tied g (Joined c D P) (leftHost x (c.left l J)) (rightHost x (c.right l J))) : Pair g c (call x) J D P := fun l => by
  rw [serve_call, serve_call]; exact h l
end HelpedWhiteout.Bridge
