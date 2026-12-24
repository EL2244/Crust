import Rime.Proof.Box.Tries
/-! # Suites 7 and 11: the game after key generation, on residuals

A stage of the proof below the layer toShown. One piece, that of the set C', is hidden. The caller names all other
pieces and, for each signer set, the value that a party subtracts from its share, so that the key check and the accept
test read a residual. The game draws the hidden piece with its bare estimates, shows the estimates and the image of
the piece, and runs the sessions of the honest parties. Keys of F of honest parties and honest pairs are random
functions here. -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Rest
open Classical Finset Function Shared.Games Common
variable {G : Setting}
/-- The places of what a party holds: one for each piece, and one for the value that it subtracts for each signer set. -/
inductive Slot (G : Setting) | part (C : PieceSet G) | centre (S : SignerSet G)
instance : Coe (PieceSet G) (Slot G) := ⟨.part⟩
/-- The residual: the integer share of party i in S less the value held for S. -/
def shareOf (E : Slot G → Pair) (i : Party G) (S : SignerSet G) : Pair := Rime.shareOf (fun C => E C) i S - E (.centre S)
/-- A party, a seed for a session key, which the masked signer does not read, and its pieces with the values to subtract. -/
structure Share (G : Setting) where (i : Party G) (ks : Key) (E : Slot G → Pair)
/-- A signing form for this stage: its inputs of the hash, requests, links, one step, the rule for release, the law star
of the hidden piece with its bare estimates, and the test short that Load runs on a residual. -/
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Link : Type) (empty : Link)
  (step : Group G → Share G → Room → (x : Req) → Link → Prog (Ask G P) (Ask.Reply A) (Option (Rep x) × Link × List (Note G)))
  (Released : List (Party G × Note G) → (msg point : Bytes) → Prop)
  (star : PMF (Option (List Pair × Pair))) (short : Pair → Bool)
def verdict {Q : Type} {R : Q → Type} (T : Signer G) (c : Win) (hash : Bytes → Prog Q R Out) (k : PK)
    (l : List (Party G × Note G)) (ctx M first second : Bytes) : Prog Q R Bool := do
  let msg := format ctx M; let a ← pointOf hash k msg first; let b ← pointOf hash k msg second
  pure (decide (ctx.length < 256 ∧ ∃ x ∈ a, match c with
    | .weak => ∀ i S ct, (i, .bind S ct msg) ∉ l
    | .released => ¬ T.Released l msg x
    | .strong => ¬ T.Released l msg x ∨ (first ≠ second ∧ b = some x)))
/-- The bare estimates of s: for each pair of variances in l, the scaled s plus noise from the sampler, given that the
draw does not fail. -/
def hintLaw (l : List (ℕ × ℕ)) (s : Pair) : PMF (List Pair) :=
  (each l.length fun k => sampLaw (l[k].1, 1) (l[k].2, 1)).map fun z => .ofFn fun k => z k + scaled s
/-- One try of the sampler for the hidden piece, with its bare estimates, or none if the try fails. -/
def starLaw (G : Setting) (l : List (ℕ × ℕ)) : PMF (Option (List Pair × Pair)) :=
  (tryLaw G).bind fun | none => pure none | some s => (hintLaw l s).map fun y => some (y, s)
variable {T : Signer G}
namespace Dealt
/-- s calls the hash at the signer's inputs, and f the hash of FIPS 204. tries draws the hidden piece and shows its bare
estimates. deal takes the other images and shows the image of the hidden piece. load takes the other pieces of an
honest party, its values to subtract and its pair keys. It tests the images of the held pieces and runs short on each
residual, and a failure loses the game. name takes the group identifier and the session keys, once all honest parties
are loaded. request passes a request to a loaded party once the group is named, where free says whether the cap on
offers, which counts all groups, leaves room. -/
inductive Call (T : Signer G)
  | s (x : T.P) | f (y : Bytes) | tries | deal (img : PieceSet G → Vec 6 Fq) | load (i : Party G) (E : Slot G → Pair) (k : Party G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
/-- The type of the reply to each call. A request also shows the records that it made. -/
abbrev Call.Reply : Call T → Type
  | s x => T.A x | f _ => Out | tries => Option (List Pair) | deal _ => Option (Vec 6 Fq) | load .. => Bool | name .. => Unit
  | request _ _ _ x => Option (T.Rep x) × List (Note G)
def Call.isOra : Call T → Bool | s _ | f _ => true | _ => false
inductive Ora (T : Signer G) | s (x : T.P) | f (y : Bytes) | own (i : Party G) (u : Use) | pair (i j : Party G) (u : Use)
abbrev Ora.Ans : Ora T → Type | s x => T.A x | f _ => Out | own _ u => u.Ans | pair _ _ u => u.Ans
def Ora.law : (z : Ora T) → PMF z.Ans | s x => T.law x | f _ => unif _ | own _ u => u.law | pair _ _ u => u.law
structure State (T : Signer G) where
  (rho : Key) (A : Mat) (ks : Party G → Key) (star : Option (Option (List Pair × Pair))) (img : Option (PieceSet G → Vec 6 Fq))
  (shares : Party G → Option ((Slot G → Pair) × (Party G → Key))) (lost : Bool) (group : Option (Group G))
  (links : Party G × ℕ × ℕ → T.Link) (log : List (Party G × Note G))
/-- What the caller gets first: ρ, A and a public session key for each party, which the masked signer does not use. -/
abbrev Input (G : Setting) := Key × Mat × (Party G → G.W.identity.VK)
/-- A context, a message and two signatures as bytes. -/
abbrev Output := Bytes × Bytes × Bytes × Bytes
variable (C' : PieceSet G)
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Prog (Ora T) Ora.Ans (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => call (Ora.own i u)
  | .pair j u => if G.pairs ∧ j ≠ i ∧ Honest j then call (Ora.pair (min i j) (max i j) u) else pure (G.W.prf.use (k j) u)
def answer : (x : Call T) → State T → Prog (Ora T) Ora.Ans (x.Reply × State T)
  | .s x, s => (·, s) <$> call (Ora.s x)
  | .f y, s => (·, s) <$> call (Ora.f y)
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample T.star else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (Common.image s.A x.2), { s with img := some (update img C' (Common.image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E k, s => pure <| match s.star, s.img with
    | some (some x), some img => if Honest i ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held i, Common.image s.A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → T.short (shareOf E i S) then
          (true, { s with shares := update s.shares i (some (E, k)) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .name gid vs, s => pure ((), match s.img with
    | some img => if s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome then { s with group := some ⟨gid, s.rho, s.A, img,
        fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen (s.ks j)).1 else vs j⟩ } else s
    | none => s)
  | .request i l free x, s => match s.group, s.shares i with
    | some g, some (E, k) =>
      let r := room (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1, r.2.2), { s with links := update s.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ s.log })) <$>
        (T.step g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (serves i k)
    | _, _ => pure ((none, []), s)
end Dealt
def dealtGame (T : Signer G) (c : Win) (C' : PieceSet G) : Game (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first _ := do
    let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
  host x s := lower (Dealt.answer C' x s)
  last o s := lower <| if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
end Rime.Estimates.Rest
