import Rime.Estimates.Repair.Proof.MovePlan
/-! # Suites 7 and 11: the layer to the keys of repair

The layer toLasting plays the game opened under moves at level 1. It takes the key of each label, the ciphertext and
key of each message to an honest party, and each decapsulation of a Restore from the game below (lasting). All other
tables are its own. lastMoves is moves at level 1 with these three calls sent below, and openedL is the game opened
with them passed on. The distinguisher of ML-KEM-1024 for repairs and the program of slip stand below toLasting. -/
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Common
open Rime.Estimates.Repair.Still (Offer)
open Rime.Estimates.Repair.Still.Keygen (Cell Below)
variable {G : Setting} {T : Signer G} {α β : Type}
/-- A label: a new seed, a group identifier and a party. -/
abbrev Lab (G : Setting) := ℕ × Dig × Party G
/-- The calls on the keys of repair, with messages as tags. -/
abbrev Last (G : Setting) := Lasting G.W.kem (Lab G) (Gift G)
/-- A program of lastMoves. It calls the keys of repair, the game below repair and the private tables. -/
abbrev Top (T : Signer G) := Prog ((Last G ⊕ Still.Call T) ⊕ Spot G) (Two (Two Lasting.Reply Still.Call.Reply) Spot.Ans)
/-- A program of moves as a program of lastMoves. -/
def up (p : Mid T α) : Top T α := p.via fun
  | .inl x => call (Sum.inl (Sum.inr x)) | .inr c => call (Sum.inr c)
/-- A call on the keys of repair. -/
def kem (x : Last G) : Top T (Lasting.Reply x) := call (Sum.inl (Sum.inl x))
variable (s : Over G)
/-- checked at level 1. -/
def lastChecked (r : RecoveryData G) (no : β) (f : Dig → Over G → Top T (β × Over G)) : Top T (β × Over G) := do
  match ← up (s.params.elim (pure none) fun p => text (.inr 0) (check p r)) with
  | some g =>
    if 1 ≤ 1 ∧ (g.gid ∈ s.far ∨ ∃ y ∈ s.near, y.1 = g.gid ∧ y.2 ≠ r.publicValues) then pure (no, { s with lost := true })
    else f g.gid { s with near := (g.gid, r.publicValues) :: s.near }
  | none => pure (no, s)
/-- give at level 1, where the ciphertext to an honest party and its key come from below, under the label of new seed k. -/
def lastGive (n : ℕ) (h : Home G) (gid : Dig) (i q : Party G) (ek : G.W.kem.EK) (m k : ℕ) : Top T (Option (Parcel G) × Over G) :=
  if G.W.kem.valid ek then do
    let c ← if Honest q then kem (.enc (k, gid, q) (h, gid, i, q, ek))
      else up ((some ∘ G.W.kem.enc ek) <$> side (.mend h gid (.coin (number i) (number q) ek)))
    match c with
    | some c =>
      let old := s.sent.find? (·.m = m); let o : Sent G := old.getD ⟨m, k, gid, i, q, c.1, n⟩
      let s := if Honest q ∧ old.isNone then { s with sent := s.sent ++ [o] } else s
      let x := (← up (below (.spare n none q))).getD []
      let y := hide x (← up (plain c.2 gid i q c.1))
      pure (if y = x then none else some (c.1, y), s)
    | none => pure (none, s)
  else pure (none, s)
/-- What one message offers to the label (k, gid, q), by a decapsulation from below. -/
def lastOffers (k : ℕ) (gid : Dig) (q : Party G) (b : Party G × Parcel G) : Top T (List (Offer G)) := do
  match ← kem (.dec (k, gid, q) b.2.1) with
  | some key => (fun y => (common b.1 q).zip ((hide b.2.2 y).map .inl)) <$> up (plain key gid b.1 q b.2.1)
  | none => pure []
variable [M : Caps]
/-- act at level 1, where publish, give and take use the keys from below. -/
def lastAct : (x : Call T) → Over G → Top T (x.Reply × Over G)
  | .publish k r q, s => if k < M.devices ∧ Honest q then lastChecked s r none fun gid s =>
      (addPair s.pairs (k, gid, q)).elim (pure (none, s)) fun l => do
        match ← kem (.key (k, gid, q)) with
        | some e => pure (some e, { s with pairs := l, shown := (gid, q, e, k) :: s.shown })
        | none => pure (none, s)
    else pure (none, s)
  | .give n q ek, s => match s.signers[n]? with
    | some (n', h, gid, i) => if Honest q then
        match addGift s.gifts (h, gid, i, q, ek), s.shown.reverse.find? fun y => (y.1, y.2.1, y.2.2.1) = (gid, q, ek) with
        | some l, some y => lastGive { s with gifts := l } n' h gid i q ek (l.idxOf (h, gid, i, q, ek)) y.2.2.2
        | _, _ => pure (none, s)
      else lastGive s n' h gid i q ek 0 0
    | none => pure (none, s)
  | .take k r q l, s => if k < M.devices ∧ Honest q then lastChecked s r (none, [], []) fun gid s =>
      match if l.length ≤ G.n ∧ s.takes < M.restores then addPair s.pairs (k, gid, q) else none with
      | some c => do
        let _ ← kem (.key (k, gid, q)); let s := { s with pairs := c, takes := s.takes + 1 }
        let x ← (l.filter fun b => b.2.2.length = (common b.1 q).length).mapM (lastOffers k gid q)
        let y ← up (below (.adopt r q x.flatten))
        if y.1 then (fun z => ((z.1.1, y.2.1, z.1.2), z.2)) <$> up (cover' 1 { s with count := s.count + 1 } k gid q s.count)
        else pure ((none, y.2), s)
      | none => pure ((none, [], []), s)
    else pure ((none, [], []), s)
  | x, s => up (act 1 x s)
/-- moves at level 1, whose uses of the keys of repair go below. -/
def lastMoves (T : Signer G) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Two (Lasting.Reply (K := G.W.kem) (L := Lab G) (D := Gift G)) (Still.Call.Reply (T := T))) (Forgery G) where
  σ := Over G
  Z := Spot G
  V := Spot.Ans
  ν := Spot.law
  first vk := pure (vk, ⟨vk, none, [], 0, [], [], [], [], 0, [], [], [], [], [], false⟩)
  host x s := if s.lost then (·, s) <$> up (refused x) else lastAct x s
  last f s := pure (if s.lost then { f with ctx := List.replicate 256 0 } else f)
/-- A program of a game, as one that may also call the keys of repair. -/
def pass {Z : Type} {V : Z → Type} (p : Prog (Empty ⊕ Z) (Two Nothing V) α) : Prog (Last G ⊕ Z) (Two Lasting.Reply V) α :=
  p.via fun | .inl e => e.elim | .inr z => call (Sum.inr z)
/-- The game opened as a layer. It passes the calls on the keys of repair on and returns the verdict. -/
def openedL (T : Signer G) (c : Win) : Layer (Party G → Option G.W.identity.VK)
    (Two (Lasting.Reply (K := G.W.kem) (L := Lab G) (D := Gift G)) (Still.Call.Reply (T := T))) (Forgery G) Unit
    (Lasting.Reply (K := G.W.kem) (L := Lab G) (D := Gift G)) Bool where
  σ := Still.State T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := pass ((opened T c).first ())
  host
    | .inl x, s => .ask (.inl x) fun r => .ret (r, s)
    | .inr x, s => pass ((opened T c).host x s)
  last f s := pass ((opened T c).last f s)
/-- The layer from the inner game to the keys of new seeds. It plays the game and passes each use of these keys on. -/
def toLasting (T : Signer G) (c : Win) : ToLasting T := (lastMoves T).comp (openedL T c)
def oraBy : (x : Call T) → Prog (Last G ⊕ Spot G ⊕ Ora T ⊕ Cell G) (Two Lasting.Reply (Two Spot.Ans (Below T))) x.Reply
  | .ora z => call (Sum.inr (Sum.inr (Sum.inl z))) | .name _ => pure () | .recover .. | .reload .. => pure (false, [])
  | .take .. => pure (none, [], [])
  | .start _ | .step .. | .request .. | .away .. | .publish .. | .give .. | .other .. | .bare .. => pure none
def LastShape : Prop := ∀ G (T : Signer G) c C' ld w o', Still.Keygen.Fit T C' ld w → let L := toLasting T c
  L.Reads Call.isOra o' (fun _ => ()) (fun _ => oraBy) (fun _ => 1) ∧
  L.Steps Call.isOra (Sum.elim o' fun _ => true) (fun _ => True) (Keygen.work G w) ∧
  ∀ A, Law.Calls (· matches .dec ..) (L.run A ()) (G.n * M.restores)
end Rime.Estimates.Repair.Moves
