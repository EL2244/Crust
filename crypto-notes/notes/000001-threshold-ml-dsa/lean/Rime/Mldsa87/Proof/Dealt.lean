import Rime.Mldsa87.Proof.Problems
/-! # Rime at ML-DSA-87: the game after key generation

The game of a group whose key generation has been replaced by an honest dealer of one piece. It is the stage between
key generation and sessions in the bound. One run has the keys of F of honest parties and honest pairs as random
functions, ρ and A as draws, and the piece s_* of one set C' of T - 1 parties as a draw on uniform bytes. In the
claims C' contains every corrupt party, so that no corrupt party holds s_*. The caller plays the rest of key
generation: it names the other images and sees t_*, hands each honest party its other pieces and its pair keys with
corrupt parties, and names the group identifier. Then it sends session requests, and wins as in the inner game. It
loses if an honest party refuses its share. -/
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- One try for a piece, on uniform bytes. -/
def tryLaw (G : Setting) : PMF (Option Pair) := (unif Strings).map G.dist.draw
/-- The law of a draw on uniform bytes, given that it succeeds. -/
def PieceDist.given (d : PieceDist) : PMF Pair := (Common.given ((unif Strings).map d.draw) (·.isSome)).map (·.getD 0)
/-- Piece on uniform bytes, with the number of the try that it returns. -/
def pieceLaw (G : Setting) : List (Fin 64) → PMF (Option (Fin 64 × Pair))
  | [] => pure none
  | r :: l => (tryLaw G).bind fun
    | none => pure none
    | some E => if G.t < G.n ∨ G.redraw (scaled E) then pure (some (r, E)) else pieceLaw G l
namespace Dealt
/-- The caller's calls. s and f call the hash of sessions and FIPS 204's hash. tries draws s_* once and shows the number
of its try. deal takes the other images and shows t_*. load takes a party's other pieces and pair keys, and runs the
checks of Load on images and shares. name takes the group identifier and the session keys that the game does not fix
itself. request sends a session request, where free says whether the cap on offers, which counts all keys, leaves
room, and its reply shows the step's records too. -/
inductive Call (T : Signer G)
  | s (x : T.P) | f (y : Bytes) | tries | deal (img : PieceSet G → Vec 8 Fq) | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
abbrev Call.Reply : Call T → Type
  | s x => T.A x | f _ => Out | tries => Option (Fin 64) | deal _ => Option (Vec 8 Fq) | load .. => Bool | name .. => Unit
  | request _ _ _ x => Option (T.Rep x) × List (Note G)
def Call.isOra : Call T → Bool | s _ | f _ => true | _ => false
/-- The two hashes, and the random functions that stand for F under the keys of honest parties and of honest pairs. -/
inductive Ora (T : Signer G) | s (x : T.P) | f (y : Bytes) | own (i : Party G) (u : Use) | pair (i j : Party G) (u : Use)
abbrev Ora.Ans : Ora T → Type | s x => T.A x | f _ => Out | own _ u => u.Ans | pair _ _ u => u.Ans
def Ora.law : (z : Ora T) → PMF z.Ans | s x => T.law x | f _ => unif _ | own _ u => u.law | pair _ _ u => u.law
/-- The state: ρ, A, the second halves of the hashes of roots, the drawn piece with its try, the images, the shares and
pair keys that were loaded, a mark that a load failed, the group, the links and the log. -/
structure State (T : Signer G) where
  (rho : Key) (A : Mat) (ks : Party G → Key) (star : Option (Option (Fin 64 × Pair))) (img : Option (PieceSet G → Vec 8 Fq))
  (shares : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (lost : Bool) (group : Option (Group G))
  (links : Party G × ℕ × ℕ → T.Link) (log : List (Party G × Note G))
/-- What the game shows first: ρ, A and a public session key for each party. -/
abbrev Input (G : Setting) := Key × Mat × (Party G → G.W.identity.VK)
/-- A context, a message and two strings. -/
abbrev Output := Bytes × Bytes × Bytes × Bytes
variable (C' : PieceSet G)
/-- How the calls of an honest signer are answered: F under its root key and under a pair key with an honest party by
random functions, and F under a pair key with a corrupt party by the key that the caller handed in. -/
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Prog (Ora T) Ora.Ans (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => call (Ora.own i u)
  | .pair j u => if G.pairs ∧ j ≠ i ∧ Honest j then call (Ora.pair (min i j) (max i j) u) else pure (G.W.prf.use (k j) u)
/-- How the game answers each call. The group can be named once, after every honest party has loaded its share. -/
def answer : (x : Call T) → State T → Prog (Ora T) Ora.Ans (x.Reply × State T)
  | .s x, s => (·, s) <$> call (Ora.s x)
  | .f y, s => (·, s) <$> call (Ora.f y)
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw G (List.finRange 64)) else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (image s.A x.2), { s with img := some (update img C' (image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E k, s => pure <| match s.star, s.img with
    | some (some x), some img => if Honest i ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held i, image s.A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S) then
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
/-- The game after key generation for the win c and the set C'. -/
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
end Rime.Mldsa87
