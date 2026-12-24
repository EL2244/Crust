import OneRound.Primitives
import OneRound.Tight

/-! The one-round protocol (Figure 2), for one name. Passwords are elements of the field `F`. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Sharing

/-- The parameters: thresholds, the cap, the indices and points of the servers, the commitment scheme and its contexts. -/
structure Params {X : Type} (Y : X → Type) (Server F : Type) where
  (T f₀ B : ℕ)
  index : Server ↪ ℕ
  point : Server ↪ F
  Ctx : Type
  Com : Commitment Y Ctx F
  ctx : Sets Server T → Server → Ctx

variable {X : Type} {Y : X → Type} {Server F : Type} (π : Params Y Server F) (V Key : Type)

/-- A set of servers with a string for each member. -/
abbrev Label := Sets Server π.T × (Server → Option π.Com.Γ)

/-- The names of the keys `κ_A` and `μ_ik`. -/
abbrev Name := Sets Server π.f₀ ⊕ Sym2 Server

/-- The calls that parties make: to `H₁`, from which the PRF and the commitments may be built, to `H₂`, and to the PRF
under a named key. -/
inductive Call
  | pub (x : X)
  | h₂ (p : F × F)
  | prf (name : Name π) (key : Key) (ℓ : Label π)

@[reducible] def Value : Call π Key → Type
  | .pub x => Y x
  | .h₂ _ => V × V
  | .prf .. => F

structure Stored where
  (s p : F)
  C : V
  key : Name π → Option Key

structure Req where
  ℓ : Label π
  x : F
  ω : π.Com.Opening

inductive Client
  | fresh (S : Sets Server π.T)
  | asked (ℓ : Label π) (pw : F)
  | done

variable {V Key} [Fintype Server] [Field F] [Fintype F]

local notation "Alg'" => Alg (Value π V Key)

def pub {α : Type} (A : Alg Y α) : Alg' α := A.sub fun x => Alg.query (Y := Value π V Key) (.pub x)
def h₂ (p : F × F) : Alg' (V × V) := Alg.query (Y := Value π V Key) (.h₂ p)
def prf (name : Name π) (key : Key) (ℓ : Label π) : Alg' F := Alg.query (Y := Value π V Key) (.prf name key ℓ)

/-- The share of `k` under the polynomial that differs from `c` by a constant and has the value `x` at 0. -/
noncomputable def share {d : ℕ} (c : Poly F d) (x : F) (k : Server) : F := c.1.eval (π.point k) - c.1.eval 0 + x

noncomputable def β (S : Finset Server) (k : Server) : F := ∏ i ∈ S.erase k, π.point i / (π.point i - π.point k)

noncomputable def φ (A : Finset Server) (k : Server) : F := ∏ i ∈ A, (1 - π.point k / π.point i)

/-- The keys that the server `k` holds. -/
def Holds (k : Server) : Name π → Prop
  | .inl A => k ∉ A.1
  | .inr e => k ∈ e ∧ ¬ e.IsDiag

noncomputable def setup (pw : F) :
    F × Poly F (π.T - 1) × Poly F π.f₀ × (Name π → Key) → Alg' (V × (Server → Stored π V Key))
  | (s, cs, cp, key) => do
    let (C, K) ← h₂ π (s, pw)
    pure (K, fun k => ⟨share π cs s k, share π cp pw k, C, fun n => if Holds π k n then some (key n) else none⟩)

/-- The value of the PRF under a key that the server holds. -/
noncomputable def eval (st : Stored π V Key) (ℓ : Label π) (n : Name π) : Alg' F :=
  match st.key n with
  | some key => prf π n key ℓ
  | none => pure 0

/-- The value `r_k` of line 3. -/
noncomputable def value (k : Server) (st : Stored π V Key) (ℓ : Label π) (x : F) : Alg' F := do
  let κ ← Alg.each fun A : Sets Server π.f₀ => eval π st ℓ (.inl A)
  let μ ← Alg.each fun i => if i ∈ ℓ.1.1.erase k then eval π st ℓ (.inr s(i, k)) else pure 0
  let a := ∑ A with k ∉ A.1, φ π A.1 k * κ A
  let ζ := ∑ i ∈ ℓ.1.1 with π.index k < π.index i, μ i - ∑ i ∈ ℓ.1.1 with π.index i < π.index k, μ i
  pure (β π ℓ.1.1 k * (st.s + a * (st.p - x)) + ζ)

/-- Lines 2 and 3. The state is the count; a session records whether the server has replied in it. -/
noncomputable def serve (k : Server) (st : Stored π V Key) (count : ℕ) (replied : Bool) (req : Req π) :
    Alg' (Option (V × F) × ℕ × Bool) :=
  match req.ℓ.2 k with
  | none => pure (none, count, true)
  | some γ =>
    if replied = false ∧ (∀ i, req.ℓ.2 i ≠ none ↔ i ∈ req.ℓ.1.1) ∧ count < π.B then do
      let opens ← pub π (π.Com.opens (π.ctx req.ℓ.1 k) γ req.x req.ω)
      if opens then do
        let r ← value π k st req.ℓ req.x
        pure (some (st.C, r), count + 1, true)
      else pure (none, count, true)
    else pure (none, count, true)

/-- Lines 1 and 4. -/
noncomputable def next (now : Client π) (pw : F) (coins : Poly F π.f₀ × (Server → π.Com.Rand))
    (replies : Server → Option (V × F)) : Alg' (Client π × (Server → Option (Req π)) × Option (Option V)) :=
  match now with
  | .fresh S => do
    let x := share π coins.1 pw
    let made ← Alg.each fun k =>
      if k ∈ S.1 then some <$> pub π (π.Com.commit (π.ctx S k) (x k) (coins.2 k)) else pure none
    let ℓ : Label π := (S, fun k => (made k).map Prod.fst)
    pure (.asked ℓ pw, fun k => (made k).map fun m => ⟨ℓ, x k, m.2⟩, none)
  | .asked (S, _) typed =>
    if h : ∃ C, ∀ k ∈ S.1, (replies k).map Prod.fst = some C then do
      let (C, K) ← h₂ π (∑ k ∈ S.1, ((replies k).map Prod.snd).getD 0, typed)
      pure (.done, fun _ => none, some (if C = h.choose then some K else none))
    else pure (.done, fun _ => none, some none)
  | .done => pure (.done, fun _ => none, none)

variable (V Key) [Fintype Key] [Nonempty Key]

/-- The channels show the adversary the label of every request of an honest client. -/
@[reducible] noncomputable def scheme : Scheme (Value π V Key) Server π.T F V where
  Stored := Stored π V Key
  State := ℕ
  Session := Bool
  Req := Req π
  Rep := V × F
  Shown := Label π
  Client := Client π
  Coins₀ := F × Poly F (π.T - 1) × Poly F π.f₀ × (Name π → Key)
  Coins := Poly F π.f₀ × (Server → π.Com.Rand)
  Public x := match x with | .prf .. => False | _ => True
  Counted x := match x with | .h₂ _ => True | _ => False
  setup := setup π
  state := 0
  session := false
  serve := serve π
  Last _ := True
  shown := Req.ℓ
  start := .fresh
  next := next π

variable {V Key} (PRF : Key → Label π → Alg Y F)

def oracle : Oracle Y × (F × F → V × V) → Oracle (Value π V Key)
  | (O, _), .pub x => O x
  | (_, H₂), .h₂ p => H₂ p
  | (O, _), .prf _ key ℓ => (PRF key ℓ).run O

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype V]

variable (V) in
/-- The game with the corrupt servers `M`. -/
@[reducible] noncomputable def game (M : Finset Server) (C : Type) {D I : Type} [Fintype C] [Fintype D] (word : D ↪ F)
    (typed : I → D → F) : (scheme π V Key).Game :=
  { D, C, I, M, word, typed, Ω := Oracle Y × (F × F → V × V), oracle := oracle π PRF }

/-! The adversaries against the primitives. All of them run the game `blind`. -/

variable {π PRF} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ F} {typed : I → D → F}
  (A : (game π V PRF M C word typed).Adversary) (qS qH qU : ℕ)

section
variable {X' : Type} {Y' : X' → Type} (call : ∀ x, Alg Y' (Value π V Key x))
  (commit : C → ∀ S : Sets Server π.T, S.1 → F → Alg Y' π.Com.Γ)

/-- Honest parties for the challenge bit 0 that do not compute the values of honest servers for honest clients: a client
succeeds if it has the right password and the corrupt servers sent `C` and values with the prescribed sum. All calls go to
`call`, and the commitments for honest servers come from `commit`. -/
noncomputable def parties (draw : (game π V PRF M C word typed).Draw) (key : V) (stored : Server → Stored π V Key) :
    (game π V PRF M C word typed).Parties Y' where
  ask := call
  key := key
  hide _ := draw.2.1
  serve k n count replied req := match n with
    | .inl _ => (serve π k (stored k) count replied req).sub call
    | .inr _ =>
      if replied = false ∧ count < π.B then pure (some ((stored k).C, 0), count + 1, true) else pure (none, count, true)
  next c m now replies :=
    let pw := draw.1
    let coins := draw.2.2.2 c
    match now with
    | .fresh S => do
      let x := share π coins.1 (typed m pw)
      let made ← Alg.each fun k =>
        if h : k ∈ S.1 then
          if k ∈ M then some <$> (pub π (π.Com.commit (π.ctx S k) (x k) (coins.2 k))).sub call
          else (fun γ => some (γ, default)) <$> commit c S ⟨k, h⟩ (x k)
        else pure none
      let ℓ : Label π := (S, fun k => (made k).map Prod.fst)
      pure (.asked ℓ (typed m pw), fun k => (made k).map fun m => ⟨ℓ, if k ∈ M then x k else 0, m.2⟩, none)
    | .asked ℓ pw' => do
      let r ← Alg.each fun k =>
        if k ∈ ℓ.1.1 ∩ M then (value π k (stored k) ℓ (share π coins.1 pw' k)).sub call else pure 0
      let good := pw' = word pw ∧ (∀ k ∈ ℓ.1.1, (replies k).map Prod.fst = some (stored k).C) ∧
        ∑ k ∈ ℓ.1.1 ∩ M, ((replies k).map Prod.snd).getD 0 = ∑ k, r k
      pure (.done, fun _ => none, some (if good then some key else none))
    | .done => pure (.done, fun _ => none, none)

/-- The game with these parties, stopped at the bounds. -/
noncomputable def blind (draw : (game π V PRF M C word typed).Draw) : Alg Y' (game π V PRF M C word typed).Run := do
  let (key, stored) ← (setup π (word draw.1) draw.2.2.1).sub call
  Prod.snd <$> (A draw.2.1 fun k => stored k).play (parties call commit draw key stored).step (·.Within qS qH qU) (.init _)

end

/-- The adversary queried `H₂` at the point of the set-up. -/
noncomputable def hit (draw : (game π V PRF M C word typed).Draw) (s : (game π V PRF M C word typed).Run) : Bool :=
  decide (Call.h₂ (draw.2.2.1.1, word draw.1) ∈ s.asked)

variable (M) in
/-- The keys that the proof replaces: `κ_{A*}` for a set `A* ⊇ M`, and `μ_ik` for honest `i ≠ k`. -/
def Hidden (star : Sets Server π.f₀) : Name π → Prop
  | .inl A => A = star
  | .inr e => ¬ e.IsDiag ∧ ∀ k ∈ e, k ∉ M

variable (star : Sets Server π.f₀)

/-- The adversary against the PRFs under the hidden keys. -/
noncomputable def keys : (F × F → V × V) × (game π V PRF M C word typed).Draw →
    Alg (Both Y fun _ : Subtype (Hidden M star) × Label π => F) Bool
  | (H₂, draw) => hit draw <$> blind A qS qH qU
    (fun
      | .pub x => .inl x
      | .h₂ p => .ret (H₂ p)
      | .prf n key ℓ => if h : Hidden M star n then .inr (⟨n, h⟩, ℓ) else (PRF key ℓ).left)
    (fun c S k x => Prod.fst <$> (π.Com.commit (π.ctx S k) x ((draw.2.2.2 c).2 k)).left) draw

variable (PRF M) in
/-- The calls, with uniform functions `f` under the hidden keys. -/
noncomputable def ideal (H₂ : F × F → V × V) (f : Subtype (Hidden M star) → Label π → F) : ∀ x, Alg Y (Value π V Key x)
  | .pub x => .query x
  | .h₂ p => .ret (H₂ p)
  | .prf n key ℓ => if h : Hidden M star n then .ret (f ⟨n, h⟩ ℓ) else PRF key ℓ

/-- The coins of the next two adversaries. -/
abbrev Coins (G : (scheme π V Key).Game) :=
  (F × F → V × V) × (Subtype (Hidden G.M star) → Label π → F) × G.Draw

/-- The adversary against hiding: a commitment is named by its client and its place in `S`; the one named `i` is the
challenge, those in `J` are to 0, and the others are to the shares. -/
noncomputable def hider (J : Finset (C × Fin π.T)) (i : C × Fin π.T) :
    Coins star (game π V PRF M C word typed) → Alg (Both Y fun _ : π.Ctx × F => π.Com.Γ) Bool
  | (H₂, f, draw) => hit draw <$> blind A qS qH qU (fun x => (ideal PRF M star H₂ f x).left)
    (fun c S k x =>
      let name := (c, S.1.equivFinOfCardEq S.2 k)
      if name = i then .inr (π.ctx S k, x)
      else Prod.fst <$> (π.Com.commit (π.ctx S k) (if name ∈ J then 0 else x) ((draw.2.2.2 c).2 k)).left) draw

/-- The game with uniform functions and commitments to 0. -/
noncomputable def zero : Coins star (game π V PRF M C word typed) → Alg Y (game π V PRF M C word typed).Run
  | (H₂, f, draw) => blind A qS qH qU (ideal PRF M star H₂ f)
    (fun c S k _ => Prod.fst <$> π.Com.commit (π.ctx S k) 0 ((draw.2.2.2 c).2 k)) draw

/-- The adversary against binding: two served requests to one server on one label with different shares. -/
noncomputable def binder (coins : Coins star (game π V PRF M C word typed)) :
    Alg Y (Option (π.Com.Γ × (π.Ctx × F × π.Com.Opening) × π.Ctx × F × π.Com.Opening)) := do
  let s ← zero A qS qH qU star coins
  pure (if h : ∃ t : Server × Req π × Req π, (t.1, t.2.1, true) ∈ s.requests ∧ (t.1, t.2.2, true) ∈ s.requests ∧
        t.2.1.ℓ = t.2.2.ℓ ∧ t.2.1.x ≠ t.2.2.x then
      let (k, a, b) := h.choose
      (a.ℓ.2 k).map fun γ => (γ, (π.ctx a.ℓ.1 k, a.x, a.ω), π.ctx b.ℓ.1 k, b.x, b.ω)
    else none)

end OneRound.Sharing
