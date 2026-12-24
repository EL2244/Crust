import Refine.AllLive.Statement.Link
import Refine.AllLive.Statement.Asked
import Refine.AllLive.Statement.Quantum
/-! # The forgery game with heads

The host of this game serves Commit, Reveal, Flag and Respond by the public calls of link.rs. The adversary names the request of each
Commit, and it sends and gets messages with heads. All else is as in Game. The claims say that heads add no term: they are functions of
public values, so a player of the game without heads forms them alone.

Deal and Load stay the inner calls, so no parcel here carries a seal. That the seal shows nothing rests on the secrecy of a lasting key,
which the model's theorem does not give, and only section 5 of proofs/all-live.md argues it. The hash in the heads of replies is cSHAKE256 itself, and no count covers its calls. The
adversary names the state that a request reaches, where a host finds it by the head. -/
noncomputable section
namespace AllLive.Tie
open Classical Function Aeneas Aeneas.Std Rust all_live
open Common hiding fixed
open AllLive (Row Record Ora Room Figures format rows stock3of5 advCpa advKey advTarget)
variable {Y : Setup}

/-! ## The game -/
/-- A move of Game with the request of Commit beside it, which no other move reads. -/
abbrev Sent (Y : Setup) := Ora Y.r Y.φ.kem ⊕ Move Y × Slice U8
abbrev Heard (Y : Setup) : Sent Y → Type := Two Ora.Ans fun _ => Said
abbrev Headed (Y : Setup) := (Y.r.Party → Option Bytes) → Prog (Sent Y) (Heard Y) (Bytes × Bytes × Bytes)
/-- The play, and for each state after Flag the name of its session, which link.rs keeps with it. -/
abbrev Table (Y : Setup) := Play Y × (ℕ → Array U8 64#usize)
def Table.start : Table Y := (⟨false, none, fun _ => none, [], [], false⟩, fun _ => arr _ 0)
/-- One move. A Commit that is refused as malformed makes no state. -/
def serveHeads [all_live.Ext] (seeds : Y.r.Party → Dig) (coins : Dig) (fresh : Seed) : Move Y × Slice U8 → Table Y → Result (Said × Table Y)
  | (.commit i, request), (s, a) => match s.signers i with
    | some x => if s.states.length < Y.qc then do
        let y ← link.Signer.commit ⟨x⟩ request (arr _ fresh)
        match y with
        | .Ok (c, out) => .ok (.gave [bytes out.val], { s with states := s.states ++ [(i, x, .committed c)] }, a)
        | .Err .Malformed => .ok (.refused .malformed, s, a)
        | .Err e => .ok (.refused (why e), { s with states := s.states ++ [(i, x, .spent)] }, a)
      else .ok (.away, s, a)
    | none => .ok (.away, s, a)
  | (.reveal n request ctx msg, _), (s, a) => match s.states[n]? with
    | some (i, x, .committed c) => if Room (G := Y.G) s.bound i then do
        let y ← link.Signer.reveal ⟨x⟩ c request ctx msg
        match y with
        | .Ok (v, out) => .ok (.gave [bytes out.val], { s with
            states := s.states.set n (i, x, .revealed v), bound := (i, dig v.session, bytes ctx.val, bytes msg.val) :: s.bound }, a)
        | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) }, a)
      else .ok (.away, s, a)
    | _ => .ok (.away, s, a)
  | (.flag n request, _), (s, a) => match s.states[n]? with
    | some (i, x, .revealed v) => do
      let y ← link.Signer.flag ⟨x⟩ v request
      match y with
      | .Ok (f, out) => .ok (.gave [bytes out.val], { s with states := s.states.set n (i, x, .flagged f.inner) }, update a n f.session)
      | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) }, a)
    | _ => .ok (.away, s, a)
  | (.respond n request, _), (s, a) => match s.states[n]? with
    | some (i, x, .flagged f) => do
      let y ← link.Signer.respond ⟨x⟩ ⟨f, a n⟩ request
      match y with
      | .Ok out => .ok (.gave [bytes out.val], { s with states := s.states.set n (i, x, .spent) }, a)
      | .Err e => .ok (.refused (why e), { s with states := s.states.set n (i, x, .spent) }, a)
    | _ => .ok (.away, s, a)
  | (y, _), (s, a) => do let z ← serve seeds coins fresh y s; .ok (z.1, z.2, a)
variable (K : Calls Y)
def hostHeads (g : Y.Tables) (d : Y.Dealings) (seeds : Y.r.Party → Dig) (coins : Dig) : (y : Sent Y) → Table Y → PMF (Heard Y y × Table Y)
  | .inl z, s => .pure (g z, s)
  | .inr y, s => (fun fresh : Seed => (returned (@serveHeads Y (K.X g d) seeds coins fresh y s)).getD
      (.away, { s.1 with broke := true }, s.2)) <$> unif Seed
/-- The chance of a win on the tables g, as played gives it in the game without heads. -/
def playedHeads (B : Y.Dealings → Headed Y) (g : Y.Tables) : ENNReal := ((unif (Y.r.Party → Dig)).bind fun seeds =>
  (unif Dig).bind fun coins => (unif Y.Dealings).bind fun d => (returned (enrolled (X := K.X g d) seeds)).elim (.pure true) fun own =>
    (lawWith (hostHeads K g d seeds coins) (B d fun i => if i ∈ Y.C then none else some (bytes (own i).val)) .start).map
      fun z => decide (Wins g z.1 z.2.1)) true
def chanceHeads (A : Headed Y) : ℝ := above (playedHeads K fun _ => A)

/-! ## The player of the game without heads -/
/-- What the player notes: the record with its name, the parties that loaded, and for each state its party with its digest after Commit
and the name of its session after Reveal. -/
structure Seen (r : Row) where (dealt : Option (Record r × Dig)) (loaded : r.Party → Bool) (states : List (r.Party × Dig))
abbrev Inner (Y : Setup) := Prog (Ora Y.r Y.φ.kem ⊕ Move Y) (Replies Y)
def move (y : Move Y) : Inner Y Said := call (R := Replies Y) (.inr y)
/-- A reply with a head before it. -/
def Said.under (head : Bytes) : Said → Said | .gave l => .gave (l.map (head ++ ·)) | y => y
/-- The reply at a wrong head, from the reply to a malformed request. -/
def Said.shut : Said → Said | .away => .away | _ => .refused .refused
def blank : Slice U8 := .from [] (Nat.zero_le _)
/-- The player passes each call of an oracle on, and each move as one move at most, without its head. It finds the name of the group by
one call and that of a session by three. At a wrong head it uses the state up by an empty request. -/
def strip : (y : Sent Y) → Seen Y.r → Inner Y (Heard Y y × Seen Y.r)
  | .inl z, t => (·, t) <$> call (R := Replies Y) (.inl z)
  | .inr (.deal keys, _), t => move (.deal keys) >>= fun
    | .gave (b :: l) => if h : ∃ rec : Record Y.r, Fits rec.toHead ∧ b = recordBytes Y.r rec then
        (fun gid => (.gave (b :: l), { t with dealt := some (h.choose, gid) })) <$> call (R := Replies Y) (.inl (.inr (.group h.choose)))
      else pure (.gave (b :: l), t)
    | y => pure (y, t)
  | .inr (.load i parcel, _), t =>
    (fun | .gave l => (.gave l, { t with loaded := update t.loaded i true }) | y => (y, t)) <$> move (.load i parcel)
  | .inr (.commit i, request), t => if request.length ≠ 32 then
      pure (if t.loaded i ∧ t.states.length < Y.qc then .refused .malformed else .away, t) else
    (fun | .away => (.away, t)
         | .refused w => (.refused w, { t with states := t.states ++ [(i, 0)] })
         | .gave l => ((Said.gave l).under (replyHead (t.dealt.elim 0 (·.2)) (i.val + 1) 0 (bytes request.val)),
            { t with states := t.states ++ [(i, part l.flatten 0 64)] })) <$> move (.commit i)
  | .inr (.reveal n request ctx msg, _), t => match t.dealt, t.states[n]? with
    | some (rec, gid), some (i, cm) => let q := revealOf Y.r (bytes (body request).val)
      digest (M := Inner Y) (fun y => call (R := Replies Y) (.inl (.inl y))) ⟨rec.rho, 0, rec.t1⟩ (format (bytes ctx.val) (bytes msg.val)) >>= fun mu =>
      call (R := Replies Y) (.inl (.inr (.session gid mu q.1 q.2))) >>= fun ssid : Dig =>
      if ((body request).length = revealLen Y.r ∧ q.1 i = cm ∧ ctx.length < 256) ∧ ¬ short ssid 1 <+: bytes request.val then
        (·.shut, t) <$> move (.reveal n blank ctx msg) else
      (fun | .gave l => ((Said.gave l).under (replyHead ssid (i.val + 1) 1 []), { t with states := t.states.set n (i, ssid) })
           | y => (y, t)) <$> move (.reveal n (body request) ctx msg)
    | _, _ => pure (.away, t)
  | .inr (.flag n request, _), t => match t.states[n]? with
    | some (i, ssid) => if ¬ short ssid 2 <+: bytes request.val then (·.shut, t) <$> move (.flag n blank) else
      (·.under (replyHead ssid (i.val + 1) 2 []), t) <$> move (.flag n (body request))
    | none => pure (.away, t)
  | .inr (.respond n request, _), t => match t.states[n]? with
    | some (i, ssid) => if ¬ short ssid 3 <+: bytes request.val then (·.shut, t) <$> move (.respond n blank) else
      (·.under (replyHead ssid (i.val + 1) 3 (bytes (body request).val)), t) <$> move (.respond n (body request))
    | none => pure (.away, t)
def Seen.start {r : Row} : Seen r := ⟨none, fun _ => false, []⟩
def Headed.plain (A : Headed Y) : Player Y := fun i => (·.1) <$> (A i).serve strip .start
def Headed.Counted (A : Headed Y) (q M : ℕ) : Prop := (∀ i, Law.Calls Sum.isLeft (A i) q) ∧ Sends Sum.isLeft A M

/-! ## The claims -/
/-- **Heads add no term.** The chances agree on each table and in the mean, and the player adds at most three calls a move. -/
def Unheaded : Prop := ∀ (Y : Setup) (K : Calls Y), Y.r ∈ rows →
  (∀ (B : Y.Dealings → Headed Y) g, playedHeads K B g = played K (fun d => (B d).plain) g) ∧
  ∀ A : Headed Y, chanceHeads K A = chance K A.plain ∧ ∀ q M, A.Counted q M → Counted A.plain (q + 3 * M) M
/-- **The bound of Secure holds with heads**, under its premises and limits. -/
def SecureHeads : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Headed Y) (S : Finset Y.r.Party) (α : ℝ)
  (F : Figures Y.r Y.Cᶜ.card α) (q M Qh : ℕ), Y.r ∈ rows → Y.C.card < Y.r.T → Disjoint S Y.C → S.card = Y.r.h → 2 ≤ α →
  0 < Y.r.π → 1 ≤ Y.qs → A.Counted q M → Y.qc ≤ M → q + (Y.r.N + 3) * M + Y.r.work * (M + 2) ≤ Qh →
  chanceHeads K A ≤ AllLive.bound Y.G S (toModel A.plain) Qh F
/-- An adversary that also calls the hash of a dealing, its play on a table of that hash, and the one of Asked that strips its heads. -/
abbrev HeadedAsker (Y : Setup) := (Y.r.Party → Option Bytes) →
  Prog ((Dig × (Y.r.Party → Rime.B 1568)) ⊕ Sent Y) (Two (fun _ => Dig) (Heard Y)) (Bytes × Bytes × Bytes)
def HeadedAsker.on (B : HeadedAsker Y) (d : Y.Dealings) : Headed Y := fun i => (B i).via fun | .inl z => pure (d z.1 z.2) | .inr y => call y
def HeadedAsker.plain (B : HeadedAsker Y) : Asker Y := fun i => (·.1) <$> (B i).serve
  (fun | .inl z, t => (·, t) <$> call (R := Two (fun _ => Dig) (Replies Y)) (.inl z)
       | .inr y, t => (strip y t).via fun x => call (R := Two (fun _ => Dig) (Replies Y)) (.inr x)) Seen.start
/-- **The number of AskedNumbers holds with heads**, at eight calls a move in place of five. -/
def NumbersHeads : Prop := ∀ φ C qc qs, let Y : Setup := ⟨φ, stock3of5, C, qc, qs⟩
  ∀ (K : Calls Y) (B : HeadedAsker Y) (S : Finset stock3of5.Party) (n q M : ℕ), (∀ i, Law.Calls Sum.isLeft (B i) n) → n ≤ 2 ^ 96 →
    C.card < 3 → Disjoint S C → S.card = 3 → 1 ≤ qs → qs ≤ 2 ^ 64 → qc ≤ 2 ^ 68 → (∀ d, (B.on d).Counted q M) → qc ≤ M →
    q + 8 * M + 1740 * (M + 2) ≤ 2 ^ 96 → (∀ j ∉ C, advCpa (toModel B.plain.alone) j ≤ 1 / 2 ^ 128) → φ.kem.fails ≤ 1 / 2 ^ 128 →
    advKey S (toModel B.plain.alone) ≤ 1 / 2 ^ 128 → advTarget S (toModel B.plain.alone) ≤ 1 / 2 ^ 128 →
    above (playedHeads K B.on) ≤ 21 / 2 ^ 128 + 1 / 2 ^ 416
abbrev QuantumHeaded (Y : Setup) := Quantum.Attacker (Y.r.Party → Option Bytes) (Sent Y) (Heard Y) (Bytes × Bytes × Bytes)
def QuantumHeaded.plain (A : QuantumHeaded Y) : QuantumPlayer Y :=
  ⟨A.S, A.start, fun i => (A.tree i).serve strip (fun o _ => pure o) Seen.start⟩
/-- **The bound of SecureQuantum holds with heads**, under its premises and limits. -/
def QuantumHeads : Prop := ∀ (Y : Setup) (K : Calls Y) (A : QuantumHeaded Y) (S : Finset Y.r.Party) (α : ℝ)
  (F : Figures Y.r Y.Cᶜ.card α) (q d h M : ℕ), Y.r ∈ rows → Y.C.card < Y.r.T → Disjoint S Y.C → S.card = Y.r.h → 2 ≤ α →
  0 < Y.r.π → 1 ≤ Y.qs → A.Caps Sum.isLeft 1 q d h → A.Meets (!·.isLeft) (fun _ => True) q d M →
  (fronted A.plain).Caps Sum.isLeft 1 q d (h + 3 * M + Y.r.N * M) ∧ Sends Sum.isLeft (fronted A.plain).shadow M ∧
  chanceHeads K A.shadow ≤ AllLive.rooted Y.G S (fronted A.plain).shadow (.quantum q d (h + 3 * M + Y.r.N * M)) M F

/-! ## Controls -/
/-- The tables that moves reach from the start. -/
inductive Table.Reached [all_live.Ext] (seeds : Y.r.Party → Dig) (coins : Dig) : Table Y → Prop
  | start : Reached seeds coins .start
  | step {s f y z} : Reached seeds coins s → serveHeads seeds coins f y s = .ok z → Reached seeds coins z.2
/-- A Reveal binds a session only if its request begins with the head of that session. No claim says that two sessions have two heads. -/
def HeadBinds : Prop := ∀ (Y : Setup) O [all_live.Ext], Computes Y.φ O → Y.r ∈ rows → ∀ seeds coins (s : Table Y), s.Reached seeds coins →
  ∀ f n request ctx msg u, ∃ z, serveHeads seeds coins f (.reveal n request ctx msg, u) s = .ok z ∧ (z.2.1.bound = s.1.bound ∨
    ∃ i ssid, short ssid 1 <+: bytes request.val ∧ z.2.1.bound = (i, ssid, bytes ctx.val, bytes msg.val) :: s.1.bound)
/-- Under some outside calls, moves reach a table at which two requests of Reveal differ in their heads alone. One binds a session,
and the other is refused and binds none. -/
def BothHeads : Prop := ∃ (Y : Setup) (O : Oracles) (_ : all_live.Ext), Computes Y.φ O ∧ Y.r ∈ rows ∧ ∃ seeds coins, ∃ s : Table Y,
  s.Reached seeds coins ∧ ∃ n request request' ctx msg, body request = body request' ∧ ∀ f u,
    (∃ z, serveHeads seeds coins f (.reveal n request ctx msg, u) s = .ok z ∧ z.2.1.bound ≠ s.1.bound) ∧
    ∃ z, serveHeads seeds coins f (.reveal n request' ctx msg, u) s = .ok z ∧ z.1 = .refused .refused ∧ z.2.1.bound = s.1.bound
/-- Under some outside calls, moves go through Commit, Reveal and Flag to a table at which Respond gives a reply. In the proof one
party plays, and the session's name is zero. -/
def Through : Prop := ∃ (Y : Setup) (O : Oracles) (_ : all_live.Ext), Computes Y.φ O ∧ Y.r ∈ rows ∧ ∃ seeds coins, ∃ s : Table Y,
  s.Reached seeds coins ∧ ∃ n request, ∀ f u, ∃ l s', serveHeads seeds coins f (.respond n request, u) s = .ok (.gave l, s')
/-- The counts of NumbersHeads are met with the calls and moves of CountsMet, and some adversary meets those of QuantumHeads. -/
def CountsHeads : Prop := (∃ M : ℕ, 20 * 2 ^ 64 ≤ M ∧ 2 ^ 68 ≤ M ∧ 2 ^ 95 + 8 * M + 1740 * (M + 2) ≤ 2 ^ 96) ∧
  ∀ Y : Setup, ∃ A : QuantumHeaded Y, A.Caps Sum.isLeft 1 1 1 1 ∧ A.Meets (!·.isLeft) (fun _ => True) 1 1 1 ∧ ¬ A.Caps Sum.isLeft 1 0 1 1
/-- The game with heads can be won, with fewer than T corrupt parties. In the proof the forger asks for the deal alone. -/
def WinnableHeads : Prop := ∃ (Y : Setup) (K : Calls Y) (A : Headed Y), Y.r ∈ rows ∧ Y.C.card < Y.r.T ∧ 0 < chanceHeads K A
end AllLive.Tie
