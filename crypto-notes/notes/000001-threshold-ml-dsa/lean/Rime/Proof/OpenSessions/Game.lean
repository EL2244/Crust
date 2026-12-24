import Rime.Proof.Box.Tries
open Common
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {Q α : Type} {R : Q → Type}
abbrev Sig (ℓ : Line) (W : World ℓ.n) := Open.signer ℓ W
abbrev Pt (ℓ : Line) (W : World ℓ.n) := Open.Point ℓ W
abbrev Parties (ℓ : Line) := Fin ℓ.n
abbrev Set (ℓ : Line) (W : World ℓ.n) := SignerSet (setting ℓ W)
abbrev Wraps (ℓ : Line) := Index ℓ → Wrap ℓ.t

inductive Stem (ℓ : Line) (W : World ℓ.n)
  | ns (gid : Dig) (i : Parties ℓ) (k : Index ℓ) | cs (gid : Dig) (i : Parties ℓ) (k : Index ℓ) | cm (gid : Dig) (i : Parties ℓ) (S : Set ℓ W)
abbrev Stem.Ans : Stem ℓ W → Type | ns .. => Dig × Key × Dig | cs .. => Dig × B 8 | cm .. => Dig × Wraps ℓ
def Stem.law : (st : Stem ℓ W) → PMF st.Ans | ns .. | cs .. | cm .. => unif _
def Stem.pt : Stem ℓ W → Seed → Pt ℓ W | ns g i k, x => .ns g i k x | cs g i k, x => .cs g i k x | cm g i S, x => .cm g i S x
def Stem.digest : (st : Stem ℓ W) → st.Ans → Dig | ns .., v => v.1 | cs .., v => v.1 | cm .., v => v.1
def Stem.read {M : Type → Type 1} (h : (x : Pt ℓ W) → M x.Ans) : (st : Stem ℓ W) → Seed → M st.Ans
  | ns g i k, x => h (.ns g i k x) | cs g i k, x => h (.cs g i k x) | cm g i S, x => h (.cm g i S x)
def split {M : Type → Type 1} (seeded : (st : Stem ℓ W) → Seed → M st.Ans) (other : (x : Pt ℓ W) → M x.Ans) :
    (x : Pt ℓ W) → M x.Ans
  | .ns g i k x => seeded (.ns g i k) x | .cs g i k x => seeded (.cs g i k) x | .cm g i S x => seeded (.cm g i S) x
  | x => other x
def mark : (x : Pt ℓ W) → x.Ans → Option Dig
  | .offer .., v | .handle _, v | .tau .., v | .ct .., v => some v
  | .ns .., v => some v.1 | .cs .., v => some v.1 | .cm .., v => some v.1 | .nonce .., _ | .floor .., _ => none
structure Kept (ℓ : Line) (W : World ℓ.n) where
  (cells : (p : Stem ℓ W × Seed) → Option p.1.Ans) (log : List ((Pt ℓ W ⊕ Bytes) × Dig)) (shown : List (Stem ℓ W × Seed))
  (next : ℕ) (made : ℕ → Seed) (rows : List (Parties ℓ × Set ℓ W)) (slots : ℕ)
  (passed : List (Set ℓ W × Dig × (Parties ℓ → W.identity.Sig)))
def Kept.empty : Kept ℓ W := ⟨fun _ => none, [], [], 0, fun _ => 0, [], 0, []⟩
def Kept.Clear (K : Kept ℓ W) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
def Kept.Apart (K : Kept ℓ W) : Prop := K.Clear ∧ K.shown.Nodup
def Kept.note (K : Kept ℓ W) (x : Pt ℓ W ⊕ Bytes) (d : Dig) : Kept ℓ W := { K with log := (x, d) :: K.log }
def Kept.show (K : Kept ℓ W) (st : Stem ℓ W) (x : Seed) (v : st.Ans) : Kept ℓ W :=
  { K.note (.inl (st.pt x)) (st.digest v) with shown := (st, x) :: K.shown }
abbrev M (ℓ : Line) (W : World ℓ.n) (R : Q → Type) := StateT (Kept ℓ W) (Prog Q R)

structure Off (ℓ : Line) where (no : ℕ) (cell : Index ℓ → (Dig × Key × Dig) × Dig × B 8) (u : Dig)
abbrev Coins := Strings × Seed × Key × (Fin 160 → B 8)
structure Tok (ℓ : Line) (W : World ℓ.n) where
  (o : Off ℓ) (S : Set ℓ W) (mask pair : Index ℓ → Key × Dig) (x : Index ℓ → Pair) (hv : Index ℓ → High) (dv : Pair)
  (rnd : Key) (coins : Fin 160 → B 8) (sd : Seed) (no : ℕ) (cm : Dig) (sw : Wraps ℓ) (slot : ℕ)
structure Cont (ℓ : Line) where (mu : Dig) (pick : Key) (ct : Dig) (cms : Parties ℓ → Dig) (sealed : Fin ℓ.K → Wrap ℓ.t)
def Cont.content (c : Cont ℓ) : Content ℓ := ⟨c.mu.bytes, c.pick, c.ct, c.cms, c.sealed⟩
structure Link (ℓ : Line) (W : World ℓ.n) where (offer : Option (Off ℓ)) (other : Option (Tok ℓ W × Option (Cont ℓ)))
abbrev Results (ℓ : Line) := Fin ℓ.K → Option (Pick × Tries.Result)
structure Sim (ℓ : Line) (W : World ℓ.n) (R : Q → Type) where
  (h : (x : Pt ℓ W) → Kept ℓ W → Prog Q R x.Ans) (f : Bytes → Prog Q R Out)
  (seeds : Dig → Parties ℓ → M ℓ W R (Index ℓ → Seed × Seed)) (coins : Parties ℓ → Dig → Prog Q R Coins)
  (close : (st : Stem ℓ W) → Seed → ℕ → M ℓ W R st.Ans) («show» : (st : Stem ℓ W) → ℕ → st.Ans → M ℓ W R Seed)
  (sign : Parties ℓ → Key → Bytes → Key → Prog Q R (Option W.identity.Sig))
  (tries : Prog Q R (Option (Fin 64 × Pair))) (deal : Mat → Pair → Vec 6 Fq → Prog Q R (Vec 6 Fq))
  (check : ℕ → (star e : Pair) → Prog Q R Bool)
  (renew : Group (setting ℓ W) → Parties ℓ → Tok ℓ W → Cont ℓ → M ℓ W R (Option (Tok ℓ W)))
  (results : Group (setting ℓ W) → Share (setting ℓ W) → Tok ℓ W → Cont ℓ → (pad : Wraps ℓ) → (U : Fin ℓ.K → B 8) →
    Prog Q R (Results ℓ))
variable (m : Sim ℓ W R) (C' : PieceSet (setting ℓ W))
def Hidden (i : Parties ℓ) (S : Set ℓ W) : Prop := (S.1 \ C'.1).min = some i
def up (p : Prog Q R α) : M ℓ W R α := fun K => (·, K) <$> p
def ask (x : Pt ℓ W) : M ℓ W R x.Ans := fun K => (·, K) <$> m.h x K
def look (x : Pt ℓ W) : M ℓ W R x.Ans := fun K => (fun v => (v, (mark x v).elim K (K.note (.inl x)))) <$> m.h x K
def muOf (f : Bytes → Prog Q R Out) (k : PK) (msg : Bytes) : M ℓ W R Dig := fun K => do
  let y := take 64 (← f k.encode) ++ msg; let o ← f y; pure (B.take 64 o, K.note (.inr y) (B.take 64 o))
def number (n : ℕ) : M ℓ W R ℕ := fun K => pure (K.next, { K with next := K.next + n })
def resultsOf (f : Bytes → Prog Q R Out) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (k : Tok ℓ W) (c : Cont ℓ)
    (pad : Wraps ℓ) (dv : Pair) (u : Fin ℓ.K → B 8 × B 8) : Prog Q R (Results ℓ) :=
  (fun p j => (p j).map fun x => (x, Tries.result (placeOf ℓ a.i k.S.1) x.c (shareOf a.E a.i k.S) (k.x (live ℓ.K c.pick j))
    (dither dv (live ℓ.K c.pick j)) (u j).1 (u j).2)) <$> picks g f c.content pad
def eager (f : Bytes → Prog Q R Out) (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (k : Tok ℓ W) (c : Cont ℓ)
    (pad : Wraps ℓ) (U : Fin ℓ.K → B 8) : Prog Q R (Results ℓ) :=
  resultsOf f g a k c pad k.dv fun j => (U j, k.coins (.ofNat _ (live ℓ.K c.pick j)))
def resOf (g : Group (setting ℓ W)) (i : Parties ℓ) (k : Tok ℓ W) (j : Index ℓ) (c : Challenge) (z : Vec 5 ℤ) : Vec 6 ℤ :=
  centred (g.A.app (modq z) - scale c (rowImage g i k.S) - decodeHigh (k.hv j))
def xorPair (a b : Key × Dig) : Key × Dig := (xor a.1 b.1, xor a.2 b.2)

variable (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
def offer : M ℓ W R (Off ℓ) := do
  let s ← m.seeds g.gid a.i; let no ← number (2 * (ℓ.K + 4))
  let cell ← each (M := M ℓ W R) _ fun k : Index ℓ => do
    pure (← m.close (.ns g.gid a.i k) (s k).1 (no + 2 * k), ← m.close (.cs g.gid a.i k) (s k).2 (no + 2 * k + 1))
  pure ⟨no, cell, ← look m (.handle (digests cell))⟩
def commit (o : Off ℓ) (salt : Key) (S : Set ℓ W) : M ℓ W R (Option (Tok ℓ W)) := do
  let tau ← look m (.tau g.gid a.i o.u salt S); let mask ← each (M := M ℓ W R) _ fun k => ask m (.nonce tau k)
  let (str, sd, rnd, coins) ← up (m.coins a.i tau)
  let pair := fun k => xorPair (o.cell k).1.2 (mask k); let x := fun k => nonceOf (W := W) (placeOf ℓ a.i S.1) (pair k)
  let dv := gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) str
  if (∀ k, (x k).isSome) ∧ dv.isSome then do
    let no ← number 1
    let v ← if Hidden C' a.i S then m.close (.cm g.gid a.i S) sd no else look m (.cm g.gid a.i S sd)
    let hv := fun k => encodeHigh (Common.image g.A ((x k).getD 0))
    pure (some ⟨o, S, mask, pair, fun k => (x k).getD 0, hv, dv.getD 0, rnd, coins, sd, no, v.1, fun k => (hv k).wrap + v.2 k, 0⟩)
  else pure none
def shows (k : Tok ℓ W) (pick : Key) : M ℓ W R (Seed × List Seed) := do
  let sd ← if Hidden C' a.i k.S then m.show (.cm g.gid a.i k.S) k.no (k.cm, fun j => k.sw j - (k.hv j).wrap) else pure k.sd
  pure (sd, ← ((List.finRange _).filter (· ∈ audited ℓ.K pick)).mapM fun j : Index ℓ =>
    m.show (.ns g.gid a.i j) (k.o.no + 2 * j) ((k.o.cell j).1.1, xorPair (k.pair j) (k.mask j)))
def answers (k : Tok ℓ W) (c : Cont ℓ) (r : Results ℓ) : List (Challenge × Vec 5 ℤ × Vec 6 ℤ) :=
  (List.finRange ℓ.K).filterMap fun j => match r j with
    | some (p, .accept z) => let res := resOf g a.i k (live ℓ.K c.pick j) p.c z
      if short (placeOf ℓ a.i k.S.1) z res then some (p.c, z, res) else none
    | _ => none
def outcomes (k : Tok ℓ W) (c : Cont ℓ) (fl : Fin ℓ.K → B 8) (r : Results ℓ) : M ℓ W R (Fin ℓ.K → Outcome) :=
  each (M := M ℓ W R) _ fun j => let n := live ℓ.K c.pick j; match r j with
    | none => pure .idle
    | some (p, .accept z) => pure (if short (placeOf ℓ a.i k.S.1) z (resOf g a.i k n p.c z) then .answer z else .mark)
    | some (_, .excuse U) => .excuse <$> m.show (.cs g.gid a.i n) (k.o.no + 2 * n + 1) ((k.o.cell n).2.1, xor U (fl j))
    | some (_, .mark) => pure .mark
def step (room : Room) : (x : Req ℓ W) → Link ℓ W → M ℓ W R ((Option x.Rep × Link ℓ W × List (Note (setting ℓ W))) × Bool)
  | .offer, s => if s.offer = none ∧ room.offer then do
      let o ← offer m g a; pure ((some o.u, { s with offer := o }, [.offer]), false)
    else pure ((none, s, []), false)
  | .commit u salt S, s => match s.offer with
    | some o => if o.u = u ∧ a.i ∈ S.1 ∧ room.offer ∧ room.commit then do
        match ← commit m C' g a o salt S with
        | some k => do
          let o' ← offer m g a
          pure ((some (k.cm, k.sw, digests o.cell, o'.u), ⟨o', some (k, none)⟩, [.offer, .commit]), false)
        | none => pure ((none, { s with offer := none }, [.commit]), false)
      else pure ((none, s, []), false)
    | none => pure ((none, s, []), false)
  | .reveal u pick cms sealed ctx M', s => match s.other with
    | some (k, none) => if k.o.u = u ∧ ctx.length < 256 then
        let gone := (none, { s with other := none }, [])
        if cms a.i = k.cm then do
          let mu ← muOf m.f g.pk (format ctx M'); let ct ← look m (.ct g.gid mu.bytes k.S pick (cms ·) sealed)
          if room.bind ct then do
            match ← up (m.sign a.i a.ks (signed g.gid (_root_.Rime.number a.i) ct) k.rnd) with
            | some sig => do
              let c : Cont ℓ := ⟨mu, pick, ct, cms, sealed⟩
              match ← if Hidden C' a.i k.S then m.renew g a.i k c else pure (some k) with
              | some k => do
                let r ← shows m C' g a k pick
                pure ((some (r.1, r.2, sig), { s with other := some (k, some c) }, [.bind k.S ct (format ctx M')]), false)
              | none => pure (gone, true)
            | none => pure (gone, false)
          else pure (gone, false)
        else pure (gone, false)
      else pure ((none, s, []), false)
    | _ => pure ((none, s, []), false)
  | .sign u sd sig, s => match s.other with
    | some (k, some c) => if k.o.u = u then do
        let s' := { s with other := none }
        let o ← each (M := M ℓ W R) ℓ.n fun j => if j ∈ k.S.1 then look m (.cm g.gid j k.S (sd j)) else pure (c.cms j, 0)
        if (∀ j, (o j).1 = c.cms j) ∧ ∀ j ∈ k.S.1.erase a.i, ∃ v ∈ g.vs j,
            W.identity.verify v (ascii "rime/open-65/session") (signed g.gid (_root_.Rime.number j) c.ct) (sig j) then do
          modify fun K => { K with passed := (k.S, c.ct, sig) :: K.passed }
          let fl ← each (M := M ℓ W R) ℓ.K fun j => ask m (.floor c.ct a.i (live ℓ.K c.pick j))
          let U := fun j => xor (k.o.cell (live ℓ.K c.pick j)).2.2 (fl j); let pad := ∑ j, (o j).2
          let r ← up (if Hidden C' a.i k.S then m.results g a k c pad U else eager m.f g a k c pad U)
          let note := [Note.answer c.ct (points c.pick fun j => (r j).map (·.1))]
          if (∃ j, (r j).isSome) ∧ sumTest (placeOf ℓ a.i k.S.1) (answers g a k c r) then do
            pure ((some (← outcomes m g a k c fl r), s', note), false)
          else pure ((none, s', note), false)
        else pure ((none, s', []), false)
      else pure ((none, s, []), false)
    | _ => pure ((none, s, []), false)

structure State (ℓ : Line) (W : World ℓ.n) where
  (rho : Key) (A : Mat) (ks : Parties ℓ → Key) (vs : Parties ℓ → W.identity.VK) (star : Option (Option (Fin 64 × Pair)))
  (img : Option (PieceSet (setting ℓ W) → Vec 6 Fq)) (shares : Parties ℓ → Option (PieceSet (setting ℓ W) → Pair)) (lost : Bool)
  (group : Option (Group (setting ℓ W))) (links : Parties ℓ × ℕ × ℕ → Link ℓ W) (log : List (Parties ℓ × Note (setting ℓ W)))
  (kept : Kept ℓ W)
def State.start (rho : Key) (A : Mat) (ks : Parties ℓ → Key) (vs : Parties ℓ → W.identity.VK) : State ℓ W :=
  ⟨rho, A, ks, vs, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, [], .empty⟩
def restOf (E : PieceSet (setting ℓ W) → Pair) (i : Parties ℓ) (S : Set ℓ W) : Pair :=
  ∑ C ∈ univ.erase C', (setting ℓ W).weight i S.1 C.1 • E C
def hiddenSets (i : Parties ℓ) : List (Set ℓ W) := (univ.filter (Hidden C' i)).toList
def answer : (x : Dealt.Call (Sig ℓ W)) → State ℓ W → Prog Q R (x.Reply × State ℓ W)
  | .s x, s => (·, s) <$> m.h x s.kept
  | .f y, s => (·, s) <$> m.f y
  | .tries, s => if s.star = none then (fun r => (r.map (·.1), { s with star := some r })) <$> m.tries else pure (none, s)
  | .deal img, s => match s.star, s.img with
    | some (some x), none => (fun t => (some t, { s with img := some (update img C' t) })) <$>
        m.deal s.A x.2 (∑ C ∈ univ.erase C', img C)
    | _, _ => pure (none, s)
  | .load i E _, s => match s.star, s.img with
    | some (some x), some img => if Honest (G := setting ℓ W) i ∧ s.shares i = none then
        let E := if i ∈ C'.1 then E else update E C' x.2
        if (∀ C ∈ held (G := setting ℓ W) i, C ≠ C' → Common.image s.A (E C) = img C) ∧ ∀ S : Set ℓ W, i ∈ S.1 → ¬ Hidden C' i S →
            (setting ℓ W).check i S.1 (shareOf E i S) then do
          let ok : List (Set ℓ W × Bool) ← (hiddenSets C' i).mapM fun S => (S, ·) <$> m.check #(S.1.filter (· < i)) x.2 (restOf C' E i S)
          let s := { s with kept := { s.kept with rows := s.kept.rows ++ (ok.filter Prod.snd).map fun y : Set ℓ W × Bool => (i, y.1) } }
          pure (if ok.all Prod.snd then (true, { s with shares := update s.shares i (some E) }) else (false, { s with lost := true }))
        else pure (false, { s with lost := true })
      else pure (false, s)
    | _, _ => pure (false, s)
  | .name gid vs, s => pure ((), match s.img with
    | some img => if s.group = none ∧ ∀ i, Honest (G := setting ℓ W) i → (s.shares i).isSome then
        { s with group := some ⟨gid, s.rho, s.A, img, fun j => if Honest (G := setting ℓ W) j then some (s.vs j) else vs j⟩ } else s
    | none => s)
  | .request i l free x, s => match s.group, s.shares i with
    | some g, some E =>
      let r := room (G := setting ℓ W) (s.log.map (g.gid, ·)) g.gid
      (fun r => ((r.1.1.1, r.1.1.2.2), { s with
        links := update s.links (i, l) r.1.1.2.1, log := r.1.1.2.2.map (i, ·) ++ s.log, lost := s.lost || r.1.2, kept := r.2 })) <$>
        (step m C' g ⟨i, s.ks i, E⟩ { r with offer := free && r.offer } x (s.links (i, l))).run s.kept
    | _, _ => pure ((none, []), s)
def State.Backed (s : State ℓ W) : Prop :=
  ∀ p ∈ s.kept.passed, ∀ j ∈ p.1.1, Honest (G := setting ℓ W) j → ∃ S msg, (j, Note.bind S p.2.1 msg) ∈ s.log
def ending (c : Win) (E : Bool → State ℓ W → Prop) (o : Dealt.Output) (s : State ℓ W) : Prog Q R Bool :=
  s.group.elim (pure (decide (E false s))) fun g => do
    let ok ← verdict (Sig ℓ W) c m.f g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
    let r ← muOf m.f g.pk (format o.1 o.2.1) s.kept
    pure (decide (E (ok && !s.lost) { s with kept := r.2 }))
end Rime.Sess
