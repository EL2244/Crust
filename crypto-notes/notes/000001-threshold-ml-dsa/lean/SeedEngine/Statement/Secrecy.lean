import SeedEngine.Statement.Promise

/-! # The engine on seeds: what the functionality shows and hides

Claims on the functionality alone. Any program makes calls on both sides, as in `Statement.Promise`. The first claim is the step to
the form of the functionality in `proofs/seed-engine.md`. This form keeps the rest of the hidden stream, with stand-ins for the matched
pieces that are functions of the rest. It shows a uniform value `τ` at a loose place and sets the mask to `φ - τ` before a verdict. At a
covered place it also draws `τ` first and fits the matched source to it, where that file draws the source. The step is an
identity of distributions. The form sets streams by choice and reads a table for all names, so no reduction can run it as written.

**What is hidden.** Two claims swap lasting values only, with the same points at `C`, and one swaps private values of a party outside
`C⁺` in a sealed program. Each holds before a pass, or over all batches if no result is read and if late reads and outputs with an
address do not show the swapped values. This premise (`Shields`, `Guards`) is asked of all programs of the profile. No claim hides entries, private terms, sources that are not matched, carried values or
outputs, and none holds after a result is read. `Statement.Hidden` carries the claims to the engine.

**What shows.** The points of `C` on lasting wires, the values of open places with each private or carried value that they read,
notes, the inputs of honest members of `C⁺` under known masks, and cut terms with their sums. A spoil shows the rest of the hidden
stream, the carried values and the private values of its batch. A program that plays the honest side too gets salts, names, early
reads, late reads after a pass, and so whether a batch has passed.

The last claim ties results to what was stored, shown, noted and named. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen]

/-! ## The form of `proofs/seed-engine.md` -/

/-- The place is loose or covered. -/
def Program.Veiled (P : G.Program) (p : G.Place) : Prop := P.Loose p ∨ P.Opens p .covered

/-- The state with a hidden stream under the name `rid` that has the rest of the old one and meets `T`. -/
def Func.reset (s : G.Func) (P : G.Program) (M : G.Matching) (rid : G.Dg) (T : (G.Sets → G.Stream) → Prop) : G.Func :=
  let t := s.streams P rid
  { s with hid := update s.hid rid (epsilon fun a => M.rest (pick a t) = M.rest t ∧ T (pick a t)) }

section Drawn
variable (X : G.Profile) (M : G.Program → G.Matching) (τ : G.Dg → G.Replies)

/-- The side of honest parties. At a start it forgets all of the hidden stream but its rest. -/
def forgetting : (c : G.User) → G.Func → Prog G.Hash (Hash.Ans G) (User.Ans G c × G.Func)
  | .start i x priv, s =>
    (fun o => (o.1, ((X.parse x).bind fun y => o.1.map fun a => o.2.reset y.prog (M y.prog) a.1 fun _ => True).getD o.2)) <$>
      user X (.start i x priv) s
  | c, s => user X c s

/-- The side of the adversary. At a loose or covered place it shows the entry of the table `τ`. Before a verdict it sets the hidden
stream so that these entries are the true replies. So the mask of a loose place is `φ - τ`. -/
def drawing : (c : G.Adv) → G.Func → Prog G.Hash (Hash.Ans G) (Adv.Ans G c × G.Func)
  | .show rid places, s =>
    (fun o => (fun p => if ∃ B, s.records rid = some B ∧ B.Joined ∧ p ∈ places ∧ B.req.prog.round p ≤ B.stage + 1 ∧
      B.req.prog.Veiled p then τ rid p else o.1 p, s)) <$> adversary M (.show rid places) s
  | .judge i n o, s => adversary M (.judge i n o) <|
    match s.stand i n with
    | .going rid _ => ((s.records rid).bind fun B => (B.priv i).map fun x => s.reset B.req.prog (M B.req.prog) rid fun t =>
        ∀ p, B.req.prog.Veiled p → B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p = τ rid p).getD s
    | _ => s
  | c, s => adversary M c s

/-- The functionality in the form of `proofs/seed-engine.md`, for the table `τ`. -/
def drawn : Env G.Both (Both.Ans G) :=
  ⟨(func X M).σ, (func X M).start, under G.oracle.answer fun | .inl c => forgetting X M c | .inr c => drawing M τ c⟩
end Drawn

/-! ## Two sharings for a lasting wire -/

variable (G) in
/-- An offer of two values with their points. -/
structure Offer where
  s : G.S
  l : G.Las s
  v : Bool → (G.kind s).P
  y : Bool → G.H → (G.kind s).P

/-- Both are sharings of degree `f`, with the same points at corrupt holders. -/
def Offer.Fair (o : G.Offer) : Prop :=
  (∀ b, o.v b ∈ (G.kind o.s).W ∧ (G.kind o.s).pts.Shares ((G.kind o.s).slot (G.lasSlot o.s o.l)) Set.univ G.f (o.y b) (o.v b)) ∧
  ∀ j ∈ G.corrupt, o.y false j = o.y true j

variable (G) in
/-- Programs on both sides that may also make offers. -/
abbrev Offering := Prog (G.Both ⊕ G.Offer) (Two (Both.Ans G) fun _ => Unit)

/-- Sharing `b` of each fair offer is stored, and all other calls go on. -/
def choosing (b : Bool) : (c : G.Both ⊕ G.Offer) → Prog G.Both (Both.Ans G) (Two (Both.Ans G) (fun _ => Unit) c)
  | .inl c => call c
  | .inr o => if o.Fair then call (R := Both.Ans G) (.inl (.store o.s o.l (o.v b) (o.y b))) else pure ()

/-- Late reads and outputs with an address show no lasting value. Take two whole runs that differ in matched pieces and in lasting
values. If they agree at loose and covered places, they agree in late reads and in these outputs. -/
def Program.Shields (P : G.Program) (M : G.Matching) : Prop := ∀ h h' x named r, P.Values h → P.Values h' → M.Alike h h' →
  let e := P.run h x named r
  let e' := P.run h' x named r
  P.depth ≤ r → (∀ p, P.Veiled p → P.truth h x e p = P.truth h' x e' p) →
    (∀ j, P.late j (held j h.t) = P.late j (held j h'.t)) ∧
    ∀ s o u, P.out s o = some u → u.tag.isSome → P.wire u.wire none h e = P.wire u.wire none h' e'

/-! ## Two private values for a start -/

variable (G) in
/-- A choice of two private values for the start of a party on an input. -/
structure Choice where
  i : G.H
  x : G.Name
  a : Bool → G.Priv

/-- Honest code of `j` may hand in both values, and its notes and private terms do not tell them apart. -/
def Program.Blind (P : G.Program) (j : G.H) (a a' : G.Priv) : Prop := P.allowed j a ∧ P.allowed j a' ∧ ∀ t x p,
  (∀ value, P.role p = .note j value → value ⟨t, x, a⟩ = value ⟨t, x, a'⟩) ∧
  ∀ e y, P.privately j ⟨t, x, a⟩ e y p = P.privately j ⟨t, x, a'⟩ e y p

/-- The party lies outside `C⁺`, and the program is sealed and blind to the choice. -/
def Choice.Fair (c : G.Choice) (X : G.Profile) : Prop :=
  c.i ∉ G.plus.1 ∧ ∀ y, X.parse c.x = some y → y.prog.Sealed ∧ y.prog.Blind c.i (c.a false) (c.a true)

variable (G) in
/-- Programs on both sides that may also make choices. -/
abbrev Choosing := Prog (G.Both ⊕ G.Choice) (Two (Both.Ans G) fun _ => Option (G.Dg × ℕ))

/-- The party starts with value `b` of each fair choice, and all other calls go on. -/
def picking (X : G.Profile) (b : Bool) :
    (c : G.Both ⊕ G.Choice) → Prog G.Both (Both.Ans G) (Two (Both.Ans G) (fun _ => Option (G.Dg × ℕ)) c)
  | .inl c => call c
  | .inr c => if c.Fair X then call (R := Both.Ans G) (.inl (.start c.i c.x (c.a b))) else pure none

/-- Late reads and outputs with an address show no private value. Take two whole runs of a sealed program that differ in matched
pieces and in private values to which it is blind. If they agree at loose and covered places, they agree in late reads and in these
outputs. -/
def Program.Guards (P : G.Program) (M : G.Matching) : Prop := P.Sealed → ∀ h h' x x' named r, P.Values h → M.Alike h h' →
  h.las = h'.las → (∀ j, x j = x' j ∨ j ∉ G.plus.1 ∧ P.Blind j (x j) (x' j)) →
  let e := P.run h x named r
  let e' := P.run h' x' named r
  P.depth ≤ r → (∀ p, P.Veiled p → P.truth h x e p = P.truth h' x' e' p) →
    (∀ j, P.late j (held j h.t) = P.late j (held j h'.t)) ∧
    ∀ s o u, P.out s o = some u → u.tag.isSome → P.wire u.wire none h e = P.wire u.wire none h' e'

/-! ## What was stored, shown, noted and named -/

namespace Log

/-- The store after the calls of the log. -/
def store : G.Log → G.Store
  | [] => fun _ _ => none
  | ⟨.inl (.store s n v y), _⟩ :: l => (store l).put s n v y
  | _ :: l => store l

/-- All honest targets have joined the name. -/
def Joined (l : G.Log) (X : G.Profile) (rid : G.Dg) : Prop :=
  ∃ y, l.Names X rid y ∧ ∀ j ∈ y.prog.targets, j ∉ G.corrupt → ∃ n x a, l.Started j n x a rid

/-- The number of calls that name a round of the batch after all honest targets have joined. -/
def named (X : G.Profile) (rid : G.Dg) : G.Log → ℕ
  | [] => 0
  | c :: l => named X rid l + if (∃ e, c.1 = .inr (.name rid e)) ∧ Joined l X rid then 1 else 0

/-- What the run `n` of `i` showed as it entered. Each answer is zero outside its round, so the sum holds them all. -/
def entered (i : G.H) (n : ℕ) : G.Log → G.Replies
  | [] => 0
  | ⟨.inr (.enter j m ..), a⟩ :: l => (if j = i ∧ m = n then a else 0) + entered i n l
  | _ :: l => entered i n l

/-- The round that the run `n` of a preparer `i` on the name enters next, or zero before it goes on, with the entry that waits. -/
def turn (X : G.Profile) (rid : G.Dg) (i : G.H) (n : ℕ) : G.Log → ℕ × Option (G.Read → G.Entry)
  | [] => (0, none)
  | c :: l =>
    let t := turn X rid i n l
    match c.1 with
    | .inl (.give j m z) => if j = i ∧ m = n then (t.1, some z) else t
    | .inr (.go j m) => if j = i ∧ m = n ∧ t.1 = 0 ∧ (∃ x a, Started l i n x a rid) ∧ Joined l X rid then (1, t.2) else t
    | .inr (.enter j m ..) => if j = i ∧ m = n ∧ t.1 ≠ 0 ∧ t.2.isSome ∧ t.1 ≤ named X rid l + 1 then (t.1 + 1, none) else t
    | _ => t

/-- After the calls `l₂`, the run enters round `r` with the entry `z` and these offsets. -/
def Enters (l : G.Log) (X : G.Profile) (rid : G.Dg) (i : G.H) (n r : ℕ) (z : G.Read → G.Entry) (offset : G.Replies) (l₂ : G.Log) :
    Prop :=
  l₂.turn X rid i n = (r, some z) ∧ r ≤ l₂.named X rid + 1 ∧ ∃ l₁ e a, l = l₁ ++ ⟨.inr (.enter i n e offset), a⟩ :: l₂

/-- Nothing that follows a pass on the name `rid` with the digest `g` has shown: no result, no late read, and no start that carries
an output. -/
def Unseen (l : G.Log) (X : G.Profile) (rid g : G.Dg) : Prop :=
  (∀ j out, ¬ l.Passed rid j out) ∧ (∀ j n x a r, l.Started j n x a rid → ⟨.inl (.peek j n true), some r⟩ ∉ l) ∧
  ∀ rid' y s c, l.Names X rid' y → (y.prog.reads s c).isSome → (y.source s c).1 ≠ g
end Log

/-- The private terms `b j` and the padded terms `d j` of honest senders at the sum places of a name, and the notes. -/
structure Reading.Terms (R : G.Reading) (X : G.Profile) (l : G.Log) (rid : G.Dg) (P : G.Program) (b d : G.H → G.Replies) : Prop where
  zero : ∀ j p, d j p ≠ 0 → ∃ S t w cut k, P.role p = .sum S t w cut k ∧ j ∈ S
  /-- The cut of a padded term was shown. A private term reads the public values of the run and the entry for its round. -/
  sent : ∀ p S t w cut k, P.role p = .sum S t w cut k → ∀ j ∈ S, ∀ n x a, l.Started j n x a rid → cut (d j p) = l.entered j n p ∧
    ∃ z offset l₂, l.Enters X rid j n (P.round p) z offset l₂ ∧
      b j p = P.privately j (P.own j (R.hand rid) a) (R.run rid) (z (P.early j (Program.held j (R.hand rid).t))) p
  /-- The padded terms add up to the private terms, the value of the wire and the offset of the sender that entered last. -/
  sum : ∀ p S t w cut k, P.role p = .sum S t w cut k → (S \ G.corrupt).Nonempty →
    ∃ j ∈ S \ G.corrupt, ∃ n x a z offset l₂, l.Started j n x a rid ∧ l.Enters X rid j n (P.round p) z offset l₂ ∧
      (∀ i ∈ (S \ G.corrupt).erase j, ∀ m x a, l.Started i m x a rid → P.round p < (l₂.turn X rid i m).1) ∧
      ∑ i ∈ S \ G.corrupt, d i p = ∑ i ∈ S \ G.corrupt, b i p + P.summed (R.hand rid) (R.run rid) p + offset p
  /-- The note of an honest party stands as it was shown. It is the value of its code on the public values of the run and on its
  padded terms of the round. -/
  notes : ∀ p j value, P.role p = .note j value → ∀ n x a, l.Started j n x a rid → R.run rid p = l.entered j n p ∧
    R.run rid p = value (P.own j (R.hand rid) a) (P.pub (P.before (P.round p) (R.run rid)))
      fun p' => if P.round p' = P.round p then d j p' else 0

/-- The reading agrees with what was stored, shown, noted and named. -/
structure Reading.Shows (R : G.Reading) (X : G.Profile) (l : G.Log) : Prop where
  /-- A lasting wire has the value in the store. -/
  stored : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ s n, y.prog.needs s n → ∃ z, l.store s n = some ((R.hand rid).las s n, z)
  /-- Take a value that was shown after all had joined and all earlier rounds were named. At an open place it is the reply, and at
  a loose place the mask is `φ` less this value. -/
  shown : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∀ places a (l₁ l₂ : G.Log), l = l₁ ++ ⟨.inr (.show rid places), a⟩ :: l₂ →
    l₂.Joined X rid → ∀ p ∈ places, y.prog.round p ≤ l₂.named X rid + 1 →
      (∀ how, y.prog.Opens p how → a p = R.run rid p) ∧ ∀ S φ w, y.prog.role p = .loose S φ w →
        (G.kind _).pr (y.prog.masked p none (R.hand rid)) =
          (G.kind _).pr (y.prog.form φ 1 none (R.hand rid) (y.prog.before (y.prog.round p) (R.run rid))) - a p
  /-- Terms and notes of honest parties stand. -/
  terms : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∃ b d, R.Terms X l rid y.prog b d
  /-- The points of `C⁺` on outputs are those that the adversary named in a call for a pass on the name, before anything that follows
  a pass had shown. The clause gives one of these early calls and does not say that it was the first accepted one. With the value
  the points fix those of all others. -/
  points : ∀ rid ∈ R.done, ∀ y, l.Names X rid y → ∃ (i : G.H) (n : ℕ) (e got : _) (z : G.Outs) (l₁ l₂ : G.Log),
    l = l₁ ++ ⟨.inr (.judge i n (some (R.digest rid, e, got, z))), ()⟩ :: l₂ ∧ (∃ x a, l₂.Started i n x a rid) ∧
      l₂.Unseen X rid (R.digest rid) ∧ ∀ s o, (y.prog.out s o).isSome → ∀ j ∈ G.plus.1, R.pts rid s o j = z s o j

end Setting
open Setting

/-- **The form of `proofs/seed-engine.md`.** Let `C ⊆ C⁺`, and let all programs meet the rules. Then each program on both sides gets one
distribution from the functionality and from its form with a uniform table `τ`. -/
def PaperForm : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : Prog G.Both (Both.Ans G) α),
    (func X M).law A = (unif (G.Dg → G.Replies)).bind fun τ => (drawn X M τ).law A

/-- **Lasting values are hidden before a pass.** A program that names no pass gets one distribution, whichever sharing of its
offers is stored. It may spoil. -/
def HidesBefore : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : G.Offering α),
    A.Calls (fun | .inl (.inr (.judge _ _ (some _))) => true | _ => false) 0 →
      (func X M).law (A.via (choosing false)) = (func X M).law (A.via (choosing true))

/-- **They stay hidden over all batches,** with passes, spoils and carried wires, from a program that reads no result, if late
reads and outputs with an address show no lasting value in any program of the profile. -/
def Hides : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X ∧ y.prog.Shields (M y.prog)) → ∀ (α : Type) (A : G.Offering α),
    A.Calls (fun | .inl (.inl (.result ..)) => true | _ => false) 0 →
      (func X M).law (A.via (choosing false)) = (func X M).law (A.via (choosing true))

/-- **Private values are hidden** from a program that names no pass, and from one that reads no result if late reads and outputs
with an address show no private value. The second case asks `Guards` of all programs of the profile, also of those on which no
choice is made. -/
def HidesPrivate : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X) → ∀ (α : Type) (A : G.Choosing α),
    (A.Calls (fun | .inl (.inr (.judge _ _ (some _))) => true | _ => false) 0 ∨
      A.Calls (fun | .inl (.inl (.result ..)) => true | _ => false) 0 ∧ ∀ x y, X.parse x = some y → y.prog.Guards (M y.prog)) →
      (func X M).law (A.via (picking X false)) = (func X M).law (A.via (picking X true))

/-- **Results agree with what was stored, shown, noted and named.** Let `C ⊆ C⁺`, and let all programs have their shape. Each log has a
reading that explains it and agrees with it. -/
def Stands : Prop := ∀ (G : Setting) [G.Chosen], G.corrupt ⊆ G.plus.1 → ∀ (X : G.Profile) (M : G.Program → G.Matching),
  (∀ x y, X.parse x = some y → y.prog.Shape X) → ∀ l : G.Log, l.Occurs X M → ∃ R : G.Reading, R.Explains X l ∧ R.Shows X l

end SeedEngine
