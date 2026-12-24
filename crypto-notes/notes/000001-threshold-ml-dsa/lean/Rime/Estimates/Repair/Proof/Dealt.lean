import Rime.Estimates.Proof.Dealt
import Rime.Estimates.Repair.Model.Protocol
import Rime.Model.Dealer
/-! # Suites 7 and 11: the game after key generation -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
namespace Dealt
/-- The calls of the game. s and f are the hash in signing and FIPS 204's hash. tries draws the hidden piece and shows the
number of its try, and deal takes the other images and shows that of the hidden piece. load takes an honest party's
other pieces and its pair keys with corrupt parties, and runs the checks of Load on images and shares. name takes the
group identifier, sid and the session keys, and runs ready for each honest party. In request, free lets the caller
refuse an offer, since the cap on offers also counts those of other groups. -/
inductive Call (T : Signer G)
  | s (x : T.P) | f (y : Bytes) | tries | deal (img : PieceSet G → Vec 6 Fq) | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key)
  | name (gid sid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (link : ℕ × ℕ) (free : Bool) (x : T.Req)
/-- The type of the reply to each call. -/
abbrev Call.Reply : Call T → Type
  | s x => T.A x | f _ => Out | tries => Option (Fin 64) | deal _ => Option (Vec 6 Fq) | load .. => Bool | name .. => Unit
  | request _ _ _ x => Option (T.Rep x) × List (Note G)
def Call.isOra : Call T → Bool | s _ | f _ => true | _ => false
/-- The two hashes, and a random function in place of F for each honest party and each pair of honest parties. -/
inductive Ora (T : Signer G) | s (x : T.P) | f (y : Bytes) | own (i : Party G) (u : Use) | pair (i j : Party G) (u : Use)
/-- The type of the answer of each oracle. -/
abbrev Ora.Ans : Ora T → Type | s x => T.A x | f _ => Out | own _ u => u.Ans | pair _ _ u => u.Ans
/-- The law of the answer of each oracle. -/
def Ora.law : (z : Ora T) → PMF z.Ans | s x => T.law x | f _ => unif _ | own _ u => u.law | pair _ _ u => u.law
/-- ρ, the matrix, session seeds, the hidden piece (star), the images, the loaded shares with their pair keys, a flag for
a failed check, the group, the states of links and the records. -/
structure State (T : Signer G) where
  (rho : Key) (A : Mat) (ks : Party G → Key) (star : Option (Option (Fin 64 × Pair))) (img : Option (PieceSet G → Vec 6 Fq))
  (shares : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (lost : Bool) (group : Option (Group G))
  (links : Party G × ℕ × ℕ → T.Link) (log : List (Party G × Note G))
variable (C' : PieceSet G)
/-- How the game answers the calls of party i's signer. F under its own key is a random function, and so is F under its
key with another honest party if parties share pair keys. Otherwise F is computed under the key k j, as for a corrupt
party j. -/
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Prog (Ora T) Ora.Ans (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => call (Ora.own i u)
  | .pair j u => if G.pairs ∧ j ≠ i ∧ Honest j then call (Ora.pair (min i j) (max i j) u) else pure (G.W.prf.use (k j) u)
/-- How the game answers each call. A failed check of images or shares at load, or a failed ready at name, sets lost, and
the game is then not won. -/
def answer : (x : Call T) → State T → Prog (Ora T) Ora.Ans (x.Reply × State T)
  | .s x, s => (·, s) <$> call (Ora.s x)
  | .f y, s => (·, s) <$> call (Ora.f y)
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw G (List.finRange 64)) else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (Common.image s.A x.2), { s with img := some (update img C' (Common.image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E k, s => pure <| match s.star, s.img with
    | some (some x), some img => if Honest i ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held i, Common.image s.A (E C) = img C) ∧ ∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S) then
          (true, { s with shares := update s.shares i (some (E, k)) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .name gid sid vs, s => match s.img with
    | some img => if s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome then
        (fun ok : List Bool => ((), { s with
          group := some ⟨⟨gid, s.rho, s.A, img, fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen (s.ks j)).1 else vs j⟩, sid⟩
          lost := s.lost || !ok.all id })) <$> (parties G).mapM fun i => (s.shares i).elim (pure true) fun a =>
            T.ready i a.1 <$> (noise (T.tag sid) (T.label sid) i).via (serves i a.2)
      else pure ((), s)
    | none => pure ((), s)
  | .request i l free x, s => match s.group, s.shares i with
    | some g, some (E, k) =>
      let r := room (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1, r.2.2), { s with links := update s.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ s.log })) <$>
        (T.step g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).via (serves i k)
    | _, _ => pure ((none, []), s)
end Dealt
/-- The game after key generation, for a set C' of T - 1 parties that contains every corrupt party. The game holds the
hidden piece, and the caller deals the others. -/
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
end Rime.Estimates.Repair
