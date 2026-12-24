import GyreHelped.Links.Statement.Service
import Common.Tools.OracleTable
import Common.Tools.Prog
/-! # The link service with symbolic keys, and the steps of `Hides`

The service is written once more (`sym`), on the state of the ideal service, where each call of the oracle is a *read* that
names both its input in the real service, with symbols in place of hidden keys and secrets, and its place in the ideal tables.
Read at the real inputs it is the real service; read at the ideal places, with unmade MACs skipped, it is the ideal one. -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
/-- The number of runs that are served. -/
class Slots where n : ℕ
variable [Slots] {N : Net} {κ : Capsule Key}

/-- An end: a run, the pass, a party and its peer. -/
abbrev EndIx (N : Net) := N.R × Bool × N.P × N.P
/-- A hidden key of an honest pair: that of one end alone (`true`), or the one that both ends share. -/
abbrev GK (N : Net) := EndIx N × Bool
/-- The hidden values that are drawn at the start: the secrets of links and the private seeds. -/
abbrev Ix (N : Net) := (N.Link Slots.n) ⊕ N.R × Bool × N.P
/-- A key or secret: a hidden value, a known one, or the key that an end has read. -/
inductive Sym (N : Net) | var (i : Ix N) | val (k : Key) | endKey (e : EndIx N)
def Sym.eval (ρ : Ix N → Key) (v : EndIx N → Key) : Sym N → Key | .var i => ρ i | .val k => k | .endKey e => v e
def shared (r : N.R) (f : Bool) (a b : N.P) : GK N := ((r, f, min a b, max a b), false)
/-- The private seed of `a` in run `r`: the lasting one, or the fresh one. -/
def seedIx (r : N.R) (f : Bool) (a : N.P) : Ix N := .inr (r, f, a)

/-- A read of the oracle. -/
inductive Read (N : Net) (κ : Capsule Key)
  | pub (x : Raw N κ) (asked : Bool) | key (e : EndIx N) (mine theirs : Sym N) | gk (e : EndIx N) (mine theirs : Sym N) (h : GK N)
  | link (K : Sym N) (r : N.R) (a b : N.P) (cts : Option (κ.CT × κ.CT)) (e e' : κ.EK) (c : κ.CT)
  | use (K : Sym N) (r : N.R) (a b : N.P) (y : N.Y) | tag (K : Sym N) (r : N.R) (a b : N.P) (z : N.Z)
  | nonce (K : Sym N) (a : N.P) (seed : Key) (n : ℕ) (x : N.A)
/-- The ideal tables with the hidden keys. -/
abbrev Far (N : Net) (κ : Capsule Key) := Cell N κ ⊕ GK N
abbrev Far.Out : Far N κ → Type := Two Cell.Out fun _ => Key
def Far.law : (w : Far N κ) → PMF w.Out | .inl w => w.law | .inr _ => unif Key
/-- The real input of a read. -/
abbrev Read.raw (ρ : Ix N → Key) (v : EndIx N → Key) : Read N κ → Raw N κ
  | .pub x _ => x
  | .key e m t | .gk e m t _ => ordered e.2.1 e.1 e.2.2.1 e.2.2.2 (m.eval ρ v) (t.eval ρ v)
  | .link K r a b _ e e' c => .link (K.eval ρ v) r a b e e' c
  | .use K _ a b y => .use (K.eval ρ v) a b y | .tag K _ a b z => .tag (K.eval ρ v) a b z
  | .nonce K a s _ x => .nonce (K.eval ρ v) a s x
/-- Its ideal place. -/
abbrev Read.tgt : Read N κ → Far N κ
  | .pub x _ => .inl (.inl x) | .key e .. => .inl (.inr (.key e.1 e.2.1 e.2.2.1 e.2.2.2)) | .gk _ _ _ h => .inr h
  | .link _ r a b n e e' c => .inl (.inr (.link r a b n e e' c)) | .use _ r a b y => .inl (.inr (.use r a b y))
  | .tag _ r a b z => .inl (.inr (.tag r a b z)) | .nonce _ a _ n _ => .inl (.inr (.nonce a n))
/-- What the service gets back: nothing for a hidden key. -/
abbrev Read.Ans : Read N κ → Type
  | .pub x _ => x.Out | .gk .. => Unit | .key .. | .link .. | .tag .. => Key | .use _ _ _ _ y => N.Out y | .nonce .. => Digest
/-- The value in the cell. -/
abbrev Read.Out : Read N κ → Type
  | .pub x _ => x.Out | .gk .. | .key .. | .link .. | .tag .. => Key | .use _ _ _ _ y => N.Out y | .nonce .. => Digest
def Read.ans : (a : Read N κ) → a.Out → a.Ans
  | .gk .., _ => () | .pub .., v | .key .., v | .link .., v | .tag .., v | .use .., v | .nonce .., v => v
/-- The keys of ends after a read. -/
def Read.set (v : EndIx N → Key) : (a : Read N κ) → a.Out → EndIx N → Key | .gk e .., k => update v e k | _, _ => v
theorem Read.raw_out (ρ v) (a : Read N κ) : (a.raw ρ v).Out = a.Out := by cases a <;> rfl
theorem Read.tgt_out (a : Read N κ) : a.tgt.Out = a.Out := by cases a <;> rfl
/-- Two reads meet at one place and not at the other. Each read comes with the keys of ends at its time. -/
def Parts (ρ : Ix N → Key) (l : List (Read N κ × (EndIx N → Key))) : Prop :=
  ∃ a ∈ l, ∃ b ∈ l, ¬ (a.1.raw ρ a.2 = b.1.raw ρ b.2 ↔ a.1.tgt = b.1.tgt)

/-- A read, or a read that is noted and skipped. -/
abbrev SCall (N : Net) (κ : Capsule Key) := Read N κ ⊕ Read N κ
abbrev SCall.Ans : SCall N κ → Type := Two Read.Ans fun _ => Unit
abbrev SCode (N : Net) (κ : Capsule Key) := Prog (SCall N κ) SCall.Ans
def rd (a : Read N κ) : SCode N κ a.Ans := call (R := SCall.Ans) (.inl a)
def skip (a : Read N κ) : SCode N κ Unit := call (R := SCall.Ans) (.inr a)

section Sym
variable (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (filter : Bool)
def ct (x : (N.Link Slots.n)) : κ.CT := (z.links x).1
/-- The secret of a link, and of a ciphertext under an honest key. -/
def secSym (x : (N.Link Slots.n)) : Sym N := .var (.inl ((Kem.owner N.host (ct z) (N.host x) (ct z x)).getD x))
def openSym (k : (N.Pair Slots.n)) (c : κ.CT) : Sym N :=
  (Kem.owner N.host (ct z) k c).elim (.val (κ.decaps (z.keys k).2 c)) fun x => .var (.inl x)
/-- The link under which `a` sends to `p` in step 2. -/
def freshLink (σ : Fin Slots.n) (a p : N.P) (e : κ.EK) : Option (N.Link Slots.n) :=
  if e = (z.keys (some σ, p)).1 then N.link σ true a p else none
def enclose (x : Option (N.Link Slots.n)) (e : κ.EK) : SCode N κ (κ.CT × Key) := x.elim (sample (κ.encaps e)) fun x => pure (ct z x, 0)
/-- The hidden key of an end with an honest peer: the shared one if it sent under a link and took the peer's link. -/
def handle (f : Bool) (r : N.R) (σ : Fin Slots.n) (a p : N.P) (x : Option (N.Link Slots.n)) (c : κ.CT) : GK N :=
  if x.isSome ∧ (N.link σ f p a).map (ct z) = some c then shared r f a p else ((r, f, a, p), true)
/-- The key of `a` with `p`, where `x` is the link that `a` sent, if any, and `mine` its secret otherwise. -/
def keyWith (f : Bool) (r : N.R) (σ : Fin Slots.n) (a p : N.P) (x : Option (N.Link Slots.n)) (mine : Key) (c : κ.CT) : SCode N κ Key :=
  let m := x.elim (.val mine) (secSym z); let t := openSym z (N.pair σ f a) c
  if p ∈ N.honest then (fun _ => 0) <$> rd (.gk (r, f, a, p) m t (handle z f r σ a p x c))
  else if (Kem.owner N.host (ct z) (N.pair σ f a) c).isSome then rd (.key (r, f, a, p) m t)
  else rd (.pub (ordered f r a p mine (κ.decaps (z.keys (N.pair σ f a)).2 c)) false)
/-- The key of a linked party with an honest member. -/
def keySym (r : N.R) (me p : N.P) (x : N.Y ⊕ N.Z) : Sym N :=
  if p = me then .var (seedIx r (!N.lasting x) me) else .endKey (r, !N.lasting x, me, p)
/-- A MAC of an honest author under test: read if it was made or if nothing is filtered, and else skipped. -/
def tested (made : Prop) (a : Read N κ) (h : a.Ans = Key) : SCode N κ Key :=
  if made ∨ filter = false then cast h <$> rd a else (fun _ => 0) <$> skip a
/-- The ideal book, with the seeds of nonces so far. -/
abbrev SBook (N : Net) (κ : Capsule Key) := Book N κ × List (N.R × N.P × Key)
/-- The service on symbolic keys. -/
def sym : (x : Ask N κ) → SBook N κ → SCode N κ (x.Reply × SBook N κ)
  | .first r a keys, (b, l) => match b.ends r a, N.slot Slots.n (N.enter b.started r) r with
    | .idle, some σ => if a ∈ N.honest then do
        let sent ← peers a fun p => enclose z (N.link σ false a p) (keys p)
        pure (some ((z.keys (some σ, a)).1, fun p => (sent p).map (·.1)),
          { b with ends := b.ends.put r a (.first sent), started := N.enter b.started r }, l)
      else pure (none, b, l)
    | _, _ => pure (none, b, l)
  | .second r a fresh cts, (b, l) => match b.ends r a, N.slot Slots.n b.started r with
    | .first sent, some σ => do
      let own := (z.keys (some σ, a)).1
      let y ← peers a fun p => do
        let k ← keyWith z false r σ a p (N.link σ false a p) (((sent p).map (·.2)).getD 0) (cts p)
        let c ← enclose z (freshLink z σ a p (fresh p)) (fresh p)
        let τ : Key ← if p ∈ N.honest then rd (.link (.endKey (r, false, a, p)) r a p ((sent p).map (·.1, cts p)) own (fresh p) c.1)
          else rd (.pub (.link k r a p own (fresh p) c.1) false)
        pure (k, c, τ)
      pure (some fun p => (y p).map fun y => (y.2.1.1, y.2.2), { b with
        ends := b.ends.put r a (.second (fun p => ((y p).map (·.1)).getD 0) (fun p => (sent p).map (·.1, cts p)) fresh
          fun p => ((y p).map (·.2.1.2)).getD 0)
        made := N.honest.toList.filterMap (fun p => (y p).map fun y =>
          .link r a p ((sent p).map (·.1, cts p)) own (fresh p) y.2.1.1) ++ b.made }, l)
    | _, _ => pure (none, b, l)
  | .third r a cts tags, (b, l) => match b.ends r a, N.slot Slots.n b.started r with
    | .second lasting names fresh sent, some σ => do
      let own := (z.keys (some σ, a)).1
      let ok ← peers a fun p => if p ∈ N.honest then
          let made : Prop := .link r p a ((names p).map .swap) (fresh p) own (cts p) ∈ b.made
          (fun τ => (made ∨ filter = false) ∧ tags p = τ) <$> tested filter made
            (.link (.endKey (r, false, a, p)) r p a ((names p).map .swap) (fresh p) own (cts p)) rfl
        else (fun (τ : Key) => tags p = τ) <$> rd (.pub (.link (lasting p) r p a (fresh p) own (cts p)) false)
      if ∀ p, ∀ y ∈ ok p, y then do
        let run ← peers a fun p => keyWith z true r σ a p (freshLink z σ a p (fresh p)) (sent p) (cts p)
        pure (true, { b with ends := b.ends.put r a (.linked lasting fun p => (run p).getD 0) }, l)
      else pure (false, { b with ends := b.ends.put r a .failed }, l)
    | _, _ => pure (false, b, l)
  | .raw x, u => (·, u) <$> rd (.pub x true)
  | .use r me p out y, (b, l) => (b.ends.key r me p (.inl y)).elim (pure (default, b, l)) fun k =>
      if p ∈ N.honest then
        (if out then (·, { b with used := (r, me, p, .inl y) :: b.used }, l) <$> rd (.use (keySym r me p (.inl y)) r me p y)
          else (·, { b with used := (r, p, me, .inl y) :: b.used }, l) <$> rd (.use (keySym r me p (.inl y)) r p me y))
      else (·, b, l) <$> if out then rd (.pub (.use k me p y) false) else rd (.pub (.use k p me y) false)
  | .tag r me p t, (b, l) => (b.ends.key r me p (.inr t)).elim (pure (0, b, l)) fun k =>
      if p ∈ N.honest then (·, { b with made := .tag r me p t :: b.made, used := (r, me, p, .inr t) :: b.used }, l) <$>
        rd (.tag (keySym r me p (.inr t)) r me p t)
      else (·, b, l) <$> rd (.pub (.tag k me p t) false)
  | .test r me S t τ, (b, l) => if b.ends r me matches .linked .. then do
      let τs ← eachOf fun p => if p ∈ S then (b.ends.key r me p (.inr (t p))).elim (pure 0) fun k =>
        if p ∈ N.honest then tested filter (.tag r p me (t p) ∈ b.made) (.tag (keySym r me p (.inr (t p))) r p me (t p)) rfl
        else show SCode N κ Key from rd (.pub (.tag k p me (t p)) false) else pure 0
      pure (((∀ p ∈ S ∩ N.honest, .tag r p me (t p) ∈ b.made) ∨ filter = false) ∧ τ = ∑ p, τs p,
        { b with used := (S ∩ N.honest).toList.map (fun p => (r, p, me, .inr (t p))) ++ b.used }, l)
    else pure (False, b, l)
  | .nonce r me x, (b, l) => if b.ends r me matches .linked .. then do
      let seed ← sample (unif Key)
      (·, { b with nonces := b.nonces + 1 }, (r, me, seed) :: l) <$> rd (.nonce (.var (seedIx r false me)) me seed b.nonces x)
    else pure (0, b, l)
end Sym

/-! ## Slots -/
omit [Slots] in
theorem slot_some {S : ℕ} {l : List N.R} {r σ} (h : N.slot S l r = some σ) : r ∈ l ∧ l.idxOf r = σ.val := by
  unfold Net.slot at h; split at h
  · next c => cases h; exact ⟨c.1, rfl⟩
  · cases h
omit [Slots] in
theorem slot_inj {S : ℕ} {l : List N.R} {r r' σ} (h : N.slot S l r = some σ) (h' : N.slot S l r' = some σ) : r = r' := by
  obtain ⟨a, b⟩ := slot_some h; obtain ⟨a', b'⟩ := slot_some h'
  exact (List.idxOf_inj a).1 (b.trans b'.symm)
omit [Slots] in
theorem slot_enter {S : ℕ} {l : List N.R} {r σ} (r' : N.R) (h : N.slot S l r = some σ) : N.slot S (N.enter l r') r = some σ := by
  obtain ⟨a, b⟩ := slot_some h
  unfold Net.enter; split
  · exact h
  · have e : (l ++ [r']).idxOf r = σ.val := by rw [List.idxOf_append_of_mem a, b]
    unfold Net.slot
    rw [dif_pos ⟨List.mem_append_left _ a, e ▸ σ.2⟩]
    exact congrArg some (Fin.ext e)

/-! ## Three readers -/

/-- Reads at the real inputs. -/
def host₁ (ρ : Ix N → Key) : (x : SCall N κ) → (EndIx N → Key) × Tab (Raw.Out (N := N) (κ := κ)) →
    PMF (x.Ans × (EndIx N → Key) × Tab (Raw.Out (N := N) (κ := κ)))
  | .inl a, u => (ro Raw.law (a.raw ρ u.1) u.2).map fun r =>
      (a.ans (cast (a.raw_out ρ u.1) r.1), a.set u.1 (cast (a.raw_out ρ u.1) r.1), r.2)
  | .inr _, u => .pure ((), u)
abbrev Log₂ (N : Net) (κ : Capsule Key) := List (Read N κ × (EndIx N → Key))
/-- Reads at the ideal places, with a log. -/
def host₂ : (x : SCall N κ) → ((EndIx N → Key) × Log₂ N κ) × Tab (Far.Out (N := N) (κ := κ)) →
    PMF (x.Ans × ((EndIx N → Key) × Log₂ N κ) × Tab (Far.Out (N := N) (κ := κ)))
  | .inl a, u => (ro Far.law a.tgt u.2).map fun r =>
      (a.ans (cast a.tgt_out r.1), (a.set u.1.1 (cast a.tgt_out r.1), (a, u.1.1) :: u.1.2), r.2)
  | .inr a, u => .pure ((), (u.1.1, (a, u.1.1) :: u.1.2), u.2)
/-- The hidden key that each end holds. -/
abbrev Hd (N : Net) := EndIx N → Option (GK N)
abbrev Log₃ (N : Net) (κ : Capsule Key) := List (Read N κ × Hd N)
abbrev Tab₃ (N : Net) (κ : Capsule Key) := Tab (Cell.Out (N := N) (κ := κ))
/-- The cell of a read other than that of a hidden key. -/
def Read.cell : (a : Read N κ) → Option {w : Cell N κ // w.Out = a.Ans}
  | .pub x _ => some ⟨.inl x, rfl⟩ | .key e .. => some ⟨.inr (.key e.1 e.2.1 e.2.2.1 e.2.2.2), rfl⟩ | .gk .. => none
  | .link _ r a b n e e' c => some ⟨.inr (.link r a b n e e' c), rfl⟩ | .use _ r a b y => some ⟨.inr (.use r a b y), rfl⟩
  | .tag _ r a b z => some ⟨.inr (.tag r a b z), rfl⟩ | .nonce _ a _ n _ => some ⟨.inr (.nonce a n), rfl⟩
/-- Reads at the ideal places, where a hidden key is only named. -/
def host₃ : (x : SCall N κ) → (Hd N × Log₃ N κ) × Tab₃ N κ → PMF (x.Ans × (Hd N × Log₃ N κ) × Tab₃ N κ)
  | .inl a@(.gk e _ _ h), u => .pure ((), (update u.1.1 e (some h), (a, u.1.1) :: u.1.2), u.2)
  | .inl a@(.pub x _), u => (ro Cell.law (.inl x) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inl a@(.key e ..), u => (ro Cell.law (.inr (.key e.1 e.2.1 e.2.2.1 e.2.2.2)) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inl a@(.link _ s b c n e e' d), u => (ro Cell.law (.inr (.link s b c n e e' d)) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inl a@(.use _ s b c y), u => (ro Cell.law (.inr (.use s b c y)) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inl a@(.tag _ s b c y), u => (ro Cell.law (.inr (.tag s b c y)) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inl a@(.nonce _ b _ n _), u => (ro Cell.law (.inr (.nonce b n)) u.2).map fun r => (r.1, (u.1.1, (a, u.1.1) :: u.1.2), r.2)
  | .inr a, u => .pure ((), (u.1.1, (a, u.1.1) :: u.1.2), u.2)
/-- The keys of ends under the hidden keys `k`. -/
def Hd.keys (k : GK N → Key) (hd : Hd N) (e : EndIx N) : Key := ((hd e).map k).getD 0
def Log₃.fill (k : GK N → Key) (l : Log₃ N κ) : Log₂ N κ := l.map fun a => (a.1, a.2.keys k)
/-- A seed of a nonce repeats at one party. -/
def Repeats (l : List (N.R × N.P × Key)) : Prop := ¬ (l.map (·.2)).Nodup

abbrev State₃ (N : Net) (κ : Capsule Key) := SBook N κ × (Hd N × Log₃ N κ) × Tab₃ N κ
def start₃ : State₃ N κ := ((.empty, []), (fun _ => none, []), fun _ => none)
/-- The run of a client on symbolic keys, read at the ideal places. -/
def run₃ (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (filter : Bool) (B : N.Client κ) : PMF (Prop × State₃ N κ) :=
  lawWith (under host₃ (sym z filter)) (B fun a => (z.keys (none, a)).1) start₃
def run₁ (ρ : Ix N → Key) (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (B : N.Client κ) :=
  lawWith (under (host₁ ρ) (sym z false)) (B fun a => (z.keys (none, a)).1) ((.empty, []), 0, fun _ => none)

/-! ## The steps -/
/-- One guess of 32 bytes. -/
abbrev ε : ℝ≥0∞ := (2 ^ 256)⁻¹
/-- The real links on the ideal KEM are the symbolic service read at the real inputs. -/
def Opens : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ), N.honest ⊆ N.members →
  Kem.chance N.host true (onKem Slots.n B) = (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (unif (N.R × Bool × N.P → Key)) fun o =>
    mean (run₁ (Sum.elim z.uniform o) z B) fun r => ind r.1).toReal
/-- Any program of reads may be read at the ideal places until two reads part, and hidden keys may be drawn at the start. -/
def Moves : Prop := ∀ (N : Net) (κ : Capsule Key) (α : Type) (c : SCode N κ α) (ρ : Ix N → Key) (φ : α → Prop),
  mean (lawWith (host₁ ρ) c (0, fun _ => none)) (fun r => ind (φ r.1)) ≤ mean (unif (GK N → Key)) fun k =>
    mean (lawWith host₃ c ((fun _ => none, []), fun _ => none)) fun r => ind (φ r.1 ∨ Parts ρ (r.2.1.2.fill k))
/-- Unmade MACs may be skipped, at one guess for each test. -/
def Scrubs : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (Q : ℕ) (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n))
    (φ : Prop × SBook N κ × Hd N × Log₃ N κ → Prop), N.honest ⊆ N.members → (∀ e, (B e).Calls Ask.guesses Q) →
  mean (run₃ z false B) (fun r => ind (φ (r.1, r.2.1, r.2.2.1))) ≤
    mean (run₃ z true B) (fun r => ind (φ (r.1, r.2.1, r.2.2.1))) + (Q + Fintype.card (N.Link Slots.n)) * ε
/-- With no clash and no repeated seed, two reads part only on a guess or a coincidence of hidden values. -/
def Guesses : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (Q : ℕ) (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)),
    N.honest ⊆ N.members → (∀ e, (B e).Calls Ask.guesses Q) → ∀ r ∈ (run₃ z true B).support,
  (mean (unif (Ix N → Key)) fun ρ => mean (unif (GK N → Key)) fun k =>
    ind (Parts ρ (r.2.2.1.2.fill k) ∧ ¬ r.2.1.1.Clash ∧ ¬ Repeats r.2.1.2)) ≤ (3 * Q + 2 * Fintype.card (N.Link Slots.n)) * ε
/-- Seeds rarely repeat. -/
def Seldom : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (Nn : ℕ) (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)),
    (∀ e a, (B e).Calls (Ask.draws a) Nn) →
  mean (run₃ z true B) (fun r => ind (Repeats r.2.1.2)) ≤ #N.honest * (Nn : ℝ≥0∞) ^ 2 / 2 ^ 257
/-- With unmade MACs skipped, the symbolic service is the ideal one. -/
def Erases : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ),
  (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (run₃ z true B) fun r => ind (r.1 ∨ r.2.1.1.Clash)).toReal = Net.chance Slots.n B
end GyreHelped.Links.Hide
