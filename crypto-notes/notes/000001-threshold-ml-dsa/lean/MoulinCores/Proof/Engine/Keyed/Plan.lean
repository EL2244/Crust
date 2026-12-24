import MoulinCores.Statement.Engine.KeyedSecond
import MoulinCores.Proof.Engine.Specified.Second

/-! # Second kind on keys: the games between the two ends, and the steps -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Tested Rings Last With look Message Table)
open Run.Frame Frame.Supply Enters
open Run.Swap (hosting barePorts)
open Stack (move)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-! ## The functionality, with each entry handed in at its call -/
/-- The state of the functionality and of its oracle. -/
abbrev Below := (func X.profile X.matching).σ
def passed (c : (F.setting C C').Both) (u : Below X) : PMF (Both.Ans _ c × Below X) := lawWith (func X.profile X.matching).answer (passing (fun _ => ()) c) u
/-- The chance of a true result. -/
def starPr (x : Prog (F.setting C C').Both (Both.Ans _) Prop) : ℝ := (func X.profile X.matching).Pr (x.via (passing fun _ => ()))
/-- On each path of code above the functionality the result and the last state meet `Φ`. -/
def Walk {β : Type} (Φ : β → Below X → Prop) : F.Code (F.setting C C').Both (Both.Ans _) β → Below X → Prop
  | .ret a, u => Φ a u
  | .draw l k, u => ∀ b ∈ l.support, Walk Φ (k b) u
  | .ask (.inl (.inl c)) k, u => ∀ r ∈ (passed X c u).support, Walk Φ (k r.1) r.2
  | .ask (.inl (.inr _)) k, u | .ask (.inr _) k, u => ∀ r, Walk Φ (k r) u

/-! ## The host of `through` -/
variable (K RB) in
abbrev Reply : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party → Type :=
  Two (fun _ => Out) (Two (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB) fun _ => Prop)
abbrev Side := K.Memory Z × Notes F C C'
def down {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) : F.RunPlayer C C' (β × Side Z) :=
  (fun r => (r.1.1, r.1.2, { s.2 with toTrack := r.2 })) <$> (x.serve (K.stack X opens Z w) s.1).serve (fun c t => (fun a => (a, t.see c a)) <$>
    moves (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) (fun c => move (.inr (.engine c))) c) s.2.toTrack
/-- The pieces of known seeds under a name. -/
def pieces (s : K.Memory Z) (d : F.Dg) (U : Sets p.Party p.f) : F.rings.Secrets := if U = C' then 0 else L.pieces d (K.known Z w s (.inl U) (L.release d))
/-- The layer key of a pair with a corrupt end. -/
def layerKey (s : K.Memory Z) (a : Sym2 p.Party) : L.Key := L.cut (K.known Z w s (.inr (.inl a)) L.label)
def named (u : Side Z) : MoulinCores.Call p → F.rings.Marks
  | .act n (.release i j) => u.2.orders[n]?.elim (unmarked _) fun o =>
      marks o.crew (pieces L Z w u.1 (L.name (title p (u.2.digest j) (.release (n, i) (u.2.view (n, i) j).2))))
  | _ => unmarked _
/-- The pads with corrupt senders, as the adversary of the functionality computes them. -/
def added (u : Side Z) (j : p.Party) (l : Label) : l.Msg F.rings := u.2.orders[l.attempt.1]?.elim 0 fun o => known C o.crew j l fun i =>
  padFor (m := Id) (L.pad (layerKey L Z w u.1 s(j, i))) s(j, i) (L.digest (title p (u.2.digest j) l), o.crew) l
def relay : (c : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) → Side Z → F.RunPlayer C C' (Reply K RB c × Side Z)
  | .inl z, s => (·, s) <$> move (.inl z)
  | .inr (.inl (.hash z)), s => (·, s) <$> move (.inr (.hash z))
  | .inr (.inl (.key a b)), s => (·, s) <$> move (.inr (.key a b))
  | .inr (.inl (.fail j n)), s => (·, s) <$> move (.inr (.fail j n))
  | .inr (.inl (.draw j)), s => down X opens Z w (call (R := Port.Ans RB) (.draw j)) s
  | .inr (.inl (.start j x)), s => down X opens Z w (K.run (.start j x 0)) s
  | .inr (.inl (.engine z)), s => down X opens Z w ((K.barring B RB L.own).pass z) s
  | .inr (.inl (.collect j m)), s => (fun ok : Prop => (ok, if ok then (s.1, { s.2 with toTrack := s.2.pass j m }) else s)) <$> move (.inr (.collect j m))
  | .inr (.inr j), s => (fun r => (r.1 ≠ none, r.2.1, if r.1 = none then r.2.2 else { r.2.2 with keyed := insert j r.2.2.keyed })) <$>
      down X opens Z w (L.derive j) s
  | .inr (.inl (.late x _)), s => if ∀ j, sender x = some j → j ∈ s.2.keyed then
      (fun r : x.Reply × Option (Message F.rings) => ((r.1, (sender x).bind fun j => r.2.map fun m => ⟨m.1, m.2 + added L Z w s j m.1⟩),
        s.1, s.2.step x r.1 (r.2.map (·.1)))) <$> move (.inr (.late x (named L Z w s x)))
      else pure ((MoulinCores.Wire.Call.refuse x, none), s)
theorem through_eq (P : Player K B RB α) :
    through X L opens Z P = sample (K.lots Z) >>= fun w => Prod.fst <$> P.serve (relay X L opens Z w) (K.first Z w, {}) := by
  refine congrArg (sample (K.lots Z) >>= ·) (funext fun w => ?_)
  show Prod.fst <$> P.serve _ _ = _
  congr; funext c s
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, _⟩ | _) | _ <;> rfl

/-! ## The game and this host together, for each way to form a message -/
/-- The memory of the signers, and that of the adversary of the functionality. -/
abbrev St := F.Home C C' × Side Z
variable (key : Key)
/-- A move, through `relay` and the game on the functionality. -/
def common (c : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) (u : St Z) : F.Code (F.setting C C').Both (Both.Ans _) (Reply K RB c × St Z) :=
  (fun r => (r.1.1, r.2, r.1.2)) <$> (relay X L opens Z w c u.2).serve (hosting ν N (barePorts F C C') key) u.1
/-- The last digests that `j` got at its passes. -/
def digests (s : F.Home C C') (j : p.Party) (n : ℕ) : Option F.Dg := (s.results j n).map (·.digest)
section By
variable {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c))
  (snd : St Z → MoulinCores.Request p → p.Party → (l : Label) → F.Code Q A (l.Msg F.rings))
/-- Code above the functionality, above another family of calls. -/
def lifted {β : Type} (x : F.Code (F.setting C C').Both (Both.Ans _) β) : F.Code Q A β :=
  x.via fun | .inl (.inl c) => port (emb c) | .inl (.inr z) => hashed z | .inr z => look z
/-- The book after a step, the desk with the marks that `relay` names, and the message that is due. -/
def booked (x : MoulinCores.Call p) (u : St Z) (r : x.Reply × Book p) : F.Home C C' × Option ((p.Party × Label) × MoulinCores.Request p) :=
  let o := u.1.desk.note (fun _ => default) (named L Z w u.2 x) r.2 x r.1
  ({ u.1 with desk := o.1 }, o.2.bind fun m => (r.2.requests[m.2.attempt.1]?).map (m, ·))
/-- A step after the message. -/
def lateBy (x : MoulinCores.Call p) (u : St Z × List (Title F.Dg)) : F.Code Q A ((x.Reply × Option (Message F.rings)) × St Z × List (Title F.Dg)) :=
  if Late x ∧ u.1.1.desk.Admits N x ∧ ∀ j, sender x = some j → j ∈ u.1.2.2.keyed then do
    let r ← (Book.step C N x u.1.1.desk.book).via fun | .inl z => hashed z | .inr z => pure z.refuse
    let b := booked L Z w x u.1 r
    match b.2 with
    | some ((j, l), req) => do
      let m ← snd (b.1, u.1.2) req j l
      pure ((r.1, some ⟨l, m⟩), (b.1, u.1.2.1, u.1.2.2.step x r.1 (some l)), title p (digests b.1 j) l :: u.2)
    | none => pure ((r.1, none), (b.1, u.1.2.1, u.1.2.2.step x r.1 none), u.2)
  else pure ((MoulinCores.Wire.Call.refuse x, none), u)
def hostBy : (c : Bytes ⊕ F.Turn (K.Post B) ⊕ p.Party) → St Z × List (Title F.Dg) → F.Code Q A (Reply K RB c × St Z × List (Title F.Dg))
  | .inr (.inl (.late x _)), u => lateBy L Z w N snd x u
  | c, u => (fun r => (r.1, r.2, u.2)) <$> lifted emb (common X L opens Z w ν N key c u.1)
end By
/-- The whole run, with the titles of all messages. -/
def playBy {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c))
    (snd : Key → St Z → MoulinCores.Request p → p.Party → (l : Label) → F.Code Q A (l.Msg F.rings)) (P : Opened → Player K B RB (Bytes × Sig)) :
    Prog Q A (Prop × List (Title F.Dg)) := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let o ← sample (opened key.2.1)
  let r ← (P o).serve (hostBy X L opens Z w ν N key emb (snd key)) (({}, K.first Z w, {}), [])
  pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.1.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.desk.book.signed, r.2.2)

/-- The message of the game on ideal pads, with the known pads added. -/
def sendR (u : St Z) (req : MoulinCores.Request p) (j : p.Party) (l : Label) : F.Code (F.setting C C').Both (Both.Ans _) (l.Msg F.rings) :=
  let a := l.attempt; let σ := { u.1.desk.setting req l with holds := u.1.slots req a l.kit, lead := u.1.lead j a }
  (· + added L Z w u.2 j l) <$> (ownSend C C'.1 σ (u.1.points key j a (req.nonce a.2) l.kit) (u.1.noise a j) j l).via fun | .inl z => hashed z | .inr z => look z
variable (F C C') in
/-- The answers to calls of the functionality, of pads of honest pairs and of pieces of the hidden seed. -/
abbrev Mid : ((F.setting C C').Both ⊕ Pad p (F.Dg × p.Crew)) ⊕ F.Dg → Type := Two (Two (Both.Ans _) (Pad.Val F.rings)) fun _ => F.rings.Secrets
/-- The message on keys, where pads of honest pairs and pieces of the hidden seed are calls. -/
def sendM (u : St Z) (req : MoulinCores.Request p) (j : p.Party) (l : Label) : F.Code _ (Mid F C C') (l.Msg F.rings) :=
  let a := l.attempt; let t := title p (digests u.1 j) l
  send req.crew (u.1.slots req a l.kit) (u.1.lead j a) (u.1.points key j a (req.nonce a.2) l.kit) (u.1.noise a j) j l
    (fun i => padFor (m := F.Code _ (Mid F C C')) (fun z => if z.1 ∈ quiet C then port (call (R := Mid F C C') (.inl (.inr z)))
      else pure (L.pad (layerKey L Z w u.2.1 z.1) z)) s(j, i) (L.digest t, req.crew) l)
    fun U => if U = C' then port (call (R := Mid F C C') (.inr (L.name t))) else pure (pieces L Z w u.2.1 (L.name t) U)
/-- The middle game. -/
def middle (P : Opened → Player K B RB (Bytes × Sig)) : Prog _ (Mid F C C') (Prop × List (Title F.Dg)) :=
  playBy X L opens Z w ν N (fun c => call (R := Mid F C C') (.inl (.inl c))) (sendM L Z w) P
/-- A forgery, with no two titles under one digest or name. -/
def Clean (o : Prop × List (Title F.Dg)) : Prop := o.1 ∧ ¬ ∃ t ∈ o.2, ∃ t' ∈ o.2, t ≠ t' ∧ (L.digest t = L.digest t' ∨ L.name t = L.name t')
/-- The middle game with uniform pads and pieces. -/
def closed (P : Opened → Player K B RB (Bytes × Sig)) : Prog (F.setting C C').Both (Both.Ans _) Prop :=
  aside (fun z : Pad p (F.Dg × p.Crew) => unif (z.Val F.rings)) (aside (fun _ : F.Dg => unif F.rings.Secrets) (Clean L <$> middle X L opens Z w ν N P))

/-! ## What holds of the memories and the functionality -/
/-- The title `t` is that of the label `l` at some party that holds the digests which it reads. -/
def Titled (s : F.Home C C') (l : Label) (t : Title F.Dg) : Prop := ∃ j, t = title p (digests s j) l ∧ digests s j l.attempt.1 ≠ none ∧
  match l with | .top .. => True | .stage _ n v => if n = p.last then digests s j v.kit.1 ≠ none else v.kit.1 = 0 | .release _ v => digests s j v.kit.1 ≠ none
/-- What stays from one state to a later one. -/
structure Stays (u u' : St Z) : Prop where
  results : ∀ j n o, u.1.results j n = some o → u'.1.results j n = some o
  keyed : u.2.2.keyed ⊆ u'.2.2.keyed
  named : u.2.2.keyed.Nonempty → u'.2.1.1.2.2 = u.2.1.1.2.2
  orders : ∀ (n : ℕ) o, u.2.2.orders[n]? = some o → u'.2.2.orders[n]? = some o
/-- What a message that is due finds. -/
structure Due (u : St Z) (x : MoulinCores.Call p) (s : F.Home C C') (req : MoulinCores.Request p) (j : p.Party) (l : Label) : Prop where
  honest : j ∉ C
  keyed : j ∈ u.2.2.keyed
  titled : Titled s l (title p (digests s j) l)
  digest : u.2.2.digest j = digests s j
  crew : ∃ o, u.2.2.orders[l.attempt.1]? = some o ∧ o.crew = req.crew
  /-- The marks change at a Release alone, where the first naming counts. -/
  marks : s.desk.marks = match l with
    | .release a v => update u.1.desk.marks a (update (u.1.desk.marks a) v (some ((u.1.desk.marks a v).getD
        (marks req.crew (pieces L Z w u.2.1 (L.name (title p (digests s j) l)))))))
    | _ => u.1.desk.marks
/-- An invariant with all that the coupling of tables reads. -/
structure Kept (Inv : St Z → Below X → Prop) : Prop where
  first : ∀ f ∈ (func X.profile X.matching).start.support, Inv ({}, K.first Z w, {}) f
  common : ∀ c u f, (∀ x m, c ≠ .inr (.inl (.late x m))) → Inv u f →
    Walk X (fun r f' => Inv r.2 f' ∧ Stays Z u r.2 ∧ r.2.1.desk.marks = u.1.desk.marks) (common X L opens Z w ν N key c u) f
  late : ∀ x u f, Late x → (∀ j, sender x = some j → j ∈ u.2.2.keyed) → Inv u f →
    Leaves (fun r => let b := booked L Z w x u r; let u' : St Z := (b.1, u.2.1, u.2.2.step x r.1 (b.2.map (·.1.2)))
      Inv u' f ∧ Stays Z u u' ∧ b.2.elim (b.1.desk.marks = u.1.desk.marks) fun m => Due L Z w u x b.1 m.2 m.1.1 m.1.2)
      ((Book.step C N x u.1.desk.book).via (R' := fun _ : Bytes => Out) fun | .inl z => call z | .inr z => pure z.refuse)
  agree : ∀ u f l t t', Inv u f → Titled u.1 l t → Titled u.1 l t' → t = t'
  apart : ∀ u f l l' t, Inv u f → Titled u.1 l t → Titled u.1 l' t → l = l'

/-! ## The steps -/
/-- Keys give way to uniform pads and pieces. -/
def StepKeys : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (P : Opened → Player K B RB (Bytes × Sig))
  (r : ℕ) (δ : ℝ), L.Ok δ → (∀ w, (P w).Calls (fun | .inr (.inl (.late (.act _ (.release ..)) _)) => true | _ => false) r) →
  Specified.goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (game L ν N P)) ≤
    starPr X (sample (K.lots Z) >>= fun w => closed X L opens Z w ν N P) + error X L ν N opens Z P r δ
/-- There is such an invariant. -/
def StepKept : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (w : K.Lots Z) (key : Key),
  ∃ Inv, Kept X L opens Z w ν N key Inv
/-- Tables by digest give way to tables by label. -/
def StepTables : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (P : Opened → Player K B RB (Bytes × Sig)) (ε : ℝ), p.Ok → C ⊆ C'.1 → F.rings.Ok ε →
  starPr X (closed X L opens Z w ν N P) ≤ starPr X (Prod.fst <$> playBy X L opens Z w ν N call (sendR L Z w) P)
/-- The last game is the game on the functionality at `through`. -/
def StepRight : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (L : Later K)
  (N : Counts) (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (P : Opened → Player K B RB (Bytes × Sig)),
  starPr X (sample (K.lots Z) >>= fun w => Prod.fst <$> playBy X L opens Z w ν N call (sendR L Z w) P) =
    (func X.profile X.matching).Pr (playShown ν N (F.runPorts C C') fun w => through X L opens Z (P w))

end MoulinCores.Run.Keyed
