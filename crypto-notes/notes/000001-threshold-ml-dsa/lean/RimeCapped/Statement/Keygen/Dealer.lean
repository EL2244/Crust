import RimeCapped.Statement.Keygen.Problems
/-! # The game after key generation

This game is a stage of the proof. One run has the honest parties' keys of F as random functions, ρ and A as draws, and one piece as a draw of the search,
for a set C' of t - 1 parties that holds every corrupt party. The adversary plays the rest of key generation. It names the other images and sees the image
of the hidden piece, hands each honest party its other pieces and its pair keys with corrupt parties, and names the group's identifier. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Common.Hop
variable {G : Setting} {T : Signer G}
/-- The search for a piece on uniform strings. -/
def pieceLaw (G : Setting) : List (Fin 64) → List G.Samples → PMF (Option (Tried G × Pair))
  | [], _ => pure none
  | r :: l, seen => ((unif Strings).map G.draw).bind fun
    | none => pure none
    | some E => ((unif Tape).map G.samples).bind fun x =>
      if G.check E x then pure (some ((r, seen ++ [x]), E)) else pieceLaw G l (seen ++ [x])
namespace Dealt
inductive Call (T : Signer G)
  | s (x : T.P) | f (y : Bytes) | tries | deal (img : PieceSet G → Vec 6 Fq) | load (i : Party G) (E : PieceSet G → Pair) (k : Party G → Key)
  | name (gid : Dig) (vs : Party G → Option G.W.identity.VK) | request (i : Party G) (x : T.Req)
abbrev Call.Reply : Call T → Type
  | s x => T.A x | f _ => Out | tries => Option (Tried G) | deal _ => Option (Vec 6 Fq) | load .. => Bool | name .. => Unit
  | request _ x => Option (T.Rep x)
def Call.isOra : Call T → Bool | s _ | f _ => true | _ => false
inductive Ora (T : Signer G) | s (x : T.P) | f (y : Bytes) | own (i : Party G) (u : Use) | pair (i j : Party G) (u : Use)
abbrev Ora.Ans : Ora T → Type | s x => T.A x | f _ => Out | own _ u => u.Ans | pair _ _ u => u.Ans
def Ora.law : (z : Ora T) → PMF z.Ans | s x => T.law x | f _ => unif _ | own _ u => u.law | pair _ _ u => u.law
/-- star holds the result of the search, and shares what each honest party was handed. The game is lost if a handed piece misses its image. -/
structure State (T : Signer G) where
  (rho : Key) (A : Mat) (ks : Party G → Key) (star : Option (Option (Tried G × Pair))) (img : Option (PieceSet G → Vec 6 Fq))
  (shares : Party G → Option ((PieceSet G → Pair) × (Party G → Key))) (lost : Bool) (group : Option (Group G))
  (records : Party G → T.Record)
abbrev Input (G : Setting) := Key × Mat × (Party G → G.W.identity.VK)
/-- A context, a message and the bytes of a signature. -/
abbrev Output := Bytes × Bytes × Bytes
variable (C' : PieceSet G)
def serves (i : Party G) (k : Party G → Key) : (x : Ask G T.P) → Prog (Ora T) Ora.Ans (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => call (Ora.own i u)
  | .pair j u => if G.pairs ∧ j ≠ i ∧ Honest j then call (Ora.pair (min i j) (max i j) u) else pure (G.W.prf.use (k j) u)
/-- The search runs once, the images are named once after it, and requests are answered once each honest party has its pieces and the group its name. -/
def answer : (x : Call T) → State T → Prog (Ora T) Ora.Ans (x.Reply × State T)
  | .s x, s => (·, s) <$> call (Ora.s x)
  | .f y, s => (·, s) <$> call (Ora.f y)
  | .tries, s => if s.star = none then
      (fun r => (r.map (·.1), { s with star := some r })) <$> sample (pieceLaw G (List.finRange 64) []) else pure (none, s)
  | .deal img, s => pure <| match s.star, s.img with
    | some (some x), none => (some (G.image s.A x.2), { s with img := some (update img C' (G.image s.A x.2)) })
    | _, _ => (none, s)
  | .load i E k, s => pure <| match s.star, s.img with
    | some (some x), some img => if Honest i ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if ∀ C ∈ held i, G.image s.A (E C) = img C then
          (true, { s with shares := update s.shares i (some (E, k)) }) else (false, { s with lost := true })
      else (false, s)
    | _, _ => (false, s)
  | .name gid vs, s => pure ((), match s.img with
    | some img => if s.group = none ∧ ∀ i, Honest i → (s.shares i).isSome then { s with group := some ⟨gid, s.rho, s.A, img,
        fun j => if Honest j ∧ ¬ G.pairs then some (G.W.identity.gen (s.ks j)).1 else vs j⟩ } else s
    | none => s)
  | .request i x, s => match s.group, s.shares i with
    | some g, some (E, k) => (fun r => (some r.1, { s with records := update s.records i r.2 })) <$>
        (T.step g ⟨i, s.ks i, E⟩ x (s.records i)).via (serves i k)
    | _, _ => pure (none, s)
end Dealt
/-- The game after key generation. -/
def dealtGame (T : Signer G) (c : Win T) (C' : PieceSet G) : Game (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first _ := do
    let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty⟩)
  host x s := lower (Dealt.answer C' x s)
  last o s := lower <| if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.records o.1 o.2.1 o.2.2
end RimeCapped.Keygen
