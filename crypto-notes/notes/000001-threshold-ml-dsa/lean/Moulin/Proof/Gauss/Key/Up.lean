import Common.Hops.Game
import Moulin.Proof.Gauss.Key.Box
open Common
noncomputable section
namespace Shared.Gauss.Keygen
open Classical Finset Function Common
variable {G : Setting} {T : Signer G} {α : Type}
abbrev Mid (T : Signer G) := Prog (Op T) Op.Reply
abbrev W (T : Signer G) := OptionT (Mid T)
def pub (z : Ora T) : Mid T z.Ans := call (Op.pub z)
def route (i : Seat G) (m : ℕ) : (z : Ora T) → Mid T z.Ans
  | .h (.host _) => (·.getD 0) <$> call (Op.own i .host)
  | .h (.run _ V r) => (·.getD 0) <$> call (Op.own i (.run V r))
  | .h (.mac _ gid j x) => (·.getD 0) <$> call (Op.own i (.mac gid j x))
  | .h (.box _ mac) => (·.getD 0) <$> call (Op.own i (.box mac))
  | .h (.draw _ V .sig) => (·.getD 0) <$> call (Op.draw m V .sig)
  | .h (.draw _ V (.m j ek)) => (·.getD 0) <$> call (Op.draw m V (.m j ek))
  | .h (.deal _ .coin) => (·.getD 0) <$> call (Op.deal m .coin)
  | .h (.deal _ .root) => (·.getD 0) <$> call (Op.deal m .root)
  | .h (.deal _ (.seed C)) => (·.getD 0) <$> call (Op.deal m (.seed C))
  | .h (.deal _ (.si V)) => (·.getD 0) <$> call (Op.deal m (.si V))
  | z => pub z
def text (i : Seat G) (m : ℕ) (p : Y T α) : W T α := OptionT.mk (p.run.via (route i m))
def quit : W T α := OptionT.mk ((fun _ => none) <$> call (Op.quit (T := T)))
def keep (p : Prop) : W T Unit := if p then pure () else quit
structure Run (G : Setting) where
  (ms : Seat G → ℕ) (e₁ : Seat G → One) (two : Seat G → Option (Second G)) (e₂ : Option (Seat G → Second G))
  (three : Seat G → Option (Third G × List (Parcel G))) (rest : Seat G → Seat G → List Key) (e₃ : Option (Seat G → Third G))
  (shown : Bool) (e₄ : Option (Seat G → Option Seed)) (sealed : Seat G → Option (Dig × Dig × Public G × Box)) (named : Bool)
structure Up (T : Signer G) where
  (vk : Seat G → Option G.W.L.VK) (params : Option (Params G)) (away : List (Params G))
  (insts : List (Seat G × Option (Inst G))) (firsts : List (Seat G × One)) (mine : Option ℕ) (run : Option (Run G))
  (signers : List ((Group G × Held G) ⊕ Dig × Seat G)) (links : ℕ × ℕ → T.Link) (log : List (Dig × Seat G × Note G))
variable (C' : Part G) (ld : Seat G) (p : Params G) (i : Seat G) (m : ℕ)
def restOf (j : Seat G) : W T (List Key) := (sent i j).mapM fun C => if C = C' then pure 0 else text i m (H (.deal 0 (.seed C)))
def start (mine : Bool) : W T One := do
  let pid ← text i m (H (.params p)); let nonce ← OptionT.mk (call (Op.make m i pid mine))
  let coin ← if mine then OptionT.mk (call Op.coinDig) else text i m do H (.coin pid i (← H (.deal 0 .coin)))
  let deals ← (above i).mapM fun j => do
    let x ← restOf C' i m j; if C' ∈ sent i j then OptionT.mk (call (Op.dealt m j x)) else text i m (H (.dealt pid i j x))
  pure ⟨nonce, coin, deals⟩
def found (s : Up T) (V : Dig) (e : Seat G → One) : W T (Key × Option (Run G)) := do
  let ms (j : Seat G) := if j = i then m else s.firsts.idxOf (j, e j)
  if ∀ j, Honest j → (j, e j) ∈ s.firsts then do
    keep (∀ j, Honest j → j ≠ i → ∃ a, s.insts[ms j]? = some (j, some a) ∧
      match a with | .one .. => True | .two _ _ _ e' _ => e' = e | _ => False)
    OptionT.mk (call (Op.star ms))
    let cs ← (seats G).mapM fun j => if Honest j ∧ j ≠ i then text j (ms j) (H (.deal 0 .coin)) else pure 0
    let c ← OptionT.mk (call (Op.toss V (fun j => cs.getD j 0) fun j => (e j).coin))
    pure (c, some ⟨ms, e, fun j => match s.insts[ms j]? with | some (_, some (.two _ _ _ _ x)) => some x.1 | _ => none,
      none, fun _ => none, fun _ _ => [], none, false, none, fun _ => none, false⟩)
  else do
    (seats G).forM fun j => OptionT.mk (call (Op.watch (e j).nonce))
    pure (← OptionT.mk (call (Op.toss V 0 0)), none)
def replyOne (s : Up T) (mine : One) (e : Seat G → One) : W T (Second G × G.W.L.Sig × Dig × Option (Run G)) := do
  let V₁ ← text i m do
    let pid ← H (.params p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (seats G) fun j => all ((above j).filter (sent j · = [])) fun k => do test ((e j).deal j k = some (← H (.dealt pid j k [])))
    view pid 1 fun j => .one (e j)
  let ek ← OptionT.mk (call (Op.ek m V₁))
  let (c, run) ← if s.mine = some m then found i m s V₁ e else (·, s.run) <$> text i m (H (.deal 0 .coin))
  let x : Second G := ⟨ek, c⟩
  let sig ← text i m do hostSign 0 "flight" (← H (.flight V₁ 2 (num i) (← H (.entry (.two x))))) (← H (.draw 0 V₁ .sig))
  pure (x, sig, V₁, run.map fun R => if R.ms i = m then { R with two := update R.two i (some x) } else R)
def replyThree (V₂ : Dig) (e₁ : Seat G → One) (rho : Key) (sid : Dig) (mine₀ : Seat G → Dig) (mine : Third G)
    (e : Seat G → Third G) (parcel : Seat G → Parcel G) : W T (Message G × Option (Inst G)) := do
  let pid ← text i m (H (.params p))
  text i m (test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine))
  let got ← (below i).mapM fun j => do
    let key ← OptionT.mk (call (Op.dec m (parcel j).1))
    text i m do
      let s ← H (.pair key V₂ (num j) (num i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
  text i m do
    test (∀ j, Listed j (e j).ids (e j).vs ∧ (e j).img.map (·.2.length) = if led j = [] then none else some (led j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealt pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if led i = [] then pure none else some <$> H (.deal 0 (.si V₂))
    pure (.four si, some (.four 0 0 V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
def onRun (R : Run G) : Inst G → Reply G → W T (Message G × Option (Inst G) × Run G)
  | .two _ _ V₁ e₁ mine, .two e => do
    let V₂ ← text i m do
      let pid ← H (.params p); test (e i = mine)
      all (others i) fun j => do test (G.W.L.verify (p.vk j) (context "flight")
        (← H (.flight V₁ 2 (num j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
      test (∀ j, G.W.K.valid (e j).1.ek)
      all (seats G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
      view V₁ 2 fun j => .two (e j).1
    keep ((∀ j, Honest j → R.two j = some (e j).1) ∧ ∀ e' ∈ R.e₂, e' = fun j => (e j).1)
    let (rho, sid, A) ← OptionT.mk (call (Op.seen fun j => (e j).1.coin))
    let rest ← (above i).mapM (restOf C' i m)
    let out ← ((above i).zip rest).mapM fun (j, y) => if Honest j then
        (fun r : Parcel G × Dig => (r.1, r.2, (0 : Dig))) <$> OptionT.mk (call (Op.send i j V₂ y))
      else text i m do
        let (ct, key) := G.W.K.enc (e j).1.ek (← H (.draw 0 V₂ (.m (num j) (e j).1.ek)))
        let s ← H (.pair key V₂ (num i) (num j) ct); let x := hide y (← H (.pad s))
        pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => (if Honest j then OptionT.mk (call (Op.ids i j))
      else text i m (do keyId (← H (.pairKey o.2.2)) sid i j) : W T Dig) else pure []
    let E ← (led i).mapM fun C => if C = C' then do
        let r ← OptionT.mk (call Op.tries); r.elim quit fun r => pure (r, (0 : Pair))
      else text i m do piece (← H (.deal 0 (.seed C))) sid C
    let img ← if i = ld then some <$> OptionT.mk (call (Op.image V₂ (E.map fun x => Common.image A x.2)))
      else if led i = [] then pure none else text i m do
        let (di, pad) ← H (.image V₂ i (← H (.deal 0 (.si V₂))))
        pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let kid ← OptionT.mk (call (Op.kid i)); let vs ← if G.pairs then pure none else some <$> OptionT.mk (call (Op.vs i))
    let x : Third G := ⟨out.map (·.2.1), kid, ids, vs, img⟩
    pure (.three x (out.map (·.1)) (E.map (·.1)),
      some (.three 0 0 V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) x),
      { R with e₂ := some fun j => (e j).1, three := update R.three i (some (x, out.map (·.1)))
               rest := update R.rest i fun j => rest.getD ((above i).idxOf j) [] })
  | .three _ _ _ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← text i m (H (.params p))
    text i m (test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine))
    (seats G).forM fun a => if Honest a ∧ R.three a = none then do OptionT.mk (call (Op.guessKid a (e a).kid)); failure else pure ()
    keep ((∀ a, Honest a → ∀ x ∈ R.three a, x.1 = e a ∧ (a < i → x.2[(above a).idxOf i]? = some (parcel a))) ∧ ∀ e' ∈ R.e₃, e' = e)
    let got ← (below i).mapM fun j => if Honest j then pure (R.rest j i, (0 : Dig)) else do
      let s ← OptionT.mk (call (Op.take i j V₂ (parcel j).1))
      text i m do
        test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
        let x := hide (parcel j).2 (← H (.pad s)); test ((e₁ j).deal j i = some (← H (.dealt pid j i x))); pure (x, ← H (.give s))
    let V₃ ← text i m do
      test (∀ j, Listed j (e j).ids (e j).vs ∧ (e j).img.map (·.2.length) = if led j = [] then none else some (led j).length)
      view V₂ 3 fun j => .three (e j)
    let si ← if i = ld then some <$> OptionT.mk (call (Op.showSi fun j => (e j).img))
      else if led i = [] then pure none else text i m (some <$> H (.deal 0 (.si V₂)))
    pure (.four si, some (.four 0 0 V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si), { R with e₃ := e, shown := R.shown || i = ld })
  | .four _ _ _ V₃ rho sid e₃ s got mine, .four e => do
    text i m (test (e i = mine ∧ ∀ j, (e j).isSome ↔ led j ≠ []))
    if ¬ R.shown then do OptionT.mk (call (Op.guessSi ((e ld).getD 0))); failure
    keep (∀ e' ∈ R.e₄, e' = e)
    let img ← OptionT.mk (call (Op.opened fun j => (e j).getD 0))
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).kid, (e₃ j).ids, (e₃ j).vs), img⟩
    let V₄ ← text i m (view V₃ 4 fun j => .four (e j))
    let gid ← text i m do H (.group (← H (.params p)) V₄ (← H (.pub P)))
    let k ← (seats G).mapM fun j => if G.pairs ∧ ¬ Honest j then text i m (H (.pairKey (s j))) else pure 0
    let xs ← (held i).mapM fun C => if C = C' then pure (0, 0) else text i m do
      let x ← match lead C with
        | some j => if j = i then H (.deal 0 (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
        | none => failure
      pure (x, (← piece x sid C).2)
    let x (C : Part G) : Key × Pair := xs.getD ((held i).idxOf C) 0
    discard (OptionT.mk (call (Op.load i (fun C => (x C).2) fun j => k.getD j 0)))
    let b ← OptionT.mk (call (Op.close i gid (fun j => k.getD j 0) fun C => (x C).1))
    let sig ← text i m do hostSign 0 "seal" (← H (.sealed gid (num i) b)) (← H (.draw 0 V₄ .sig))
    pure (.sealed V₄ P (b, sig), none, { R with e₄ := e, sealed := update R.sealed i (some (gid, V₄, P, b)) })
  | _, _ => failure
def step (s : Up T) (a : Inst G) (r : Reply G) : W T (Message G × Option (Inst G) × Option (Run G)) :=
  let ours : Option (Run G) := s.run.filter fun R => R.ms i = m
  let go : W T (Message G × Option (Inst G) × Option (Run G)) := match a, r, ours with
    | .one _ _ mine, .one e, _ => do
      keep (∀ R ∈ ours, R.e₁ = e); let x ← replyOne p i m s mine e
      pure (.two (x.1, x.2.1), some (.two 0 0 x.2.2.1 e (x.1, x.2.1)), x.2.2.2)
    | a, r, some R => (fun x => (x.1, x.2.1, some x.2.2)) <$> onRun C' ld p i m R a r
    | .three _ _ _ V₂ e₁ rho sid k mine, .three e parcel, none =>
      (fun x => (x.1, x.2, s.run)) <$> replyThree p i m V₂ e₁ rho sid k mine e parcel
    | a, r, none => (fun x => (x.1, x.2, s.run)) <$> text i m (a.step p 0 i r)
  if ours.isSome ∨ s.mine = some m then go <|> quit else go
def spill : Inst G → Reply G → W T (Message G)
  | .three .., .three _ parcel => (.ended · 0 []) <$> (below i).mapM fun j => OptionT.mk (call (Op.dec m (parcel j).1))
  | a, r => text i m (a.spill i r)
def claim (s : Up T) (r : Rec G) (g : Group G) : W T (Option (Run G)) :=
  match s.run.filter fun R => ∃ j, (R.sealed j).map (·.1) = some g.gid with
  | some R => do
    keep (∀ j, Honest j → R.sealed j = some (g.gid, r.V, r.pub, (r.seals j).1))
    if ¬ R.named then OptionT.mk (call (Op.name g.gid g.vs))
    pure (some { R with named := true })
  | none => pure none
def recover (s : Up T) (r : Rec G) : W T (Up T) := do
  let g ← text i 0 (check p r)
  match ← claim s r g with
  | some R => pure { s with run := R, signers := s.signers ++ [.inr (g.gid, i)] }
  | none => do
    keep (∃ n, s.insts[n]?.map (·.1) = some G.W.h ∧ s.mine ≠ some n)
    (fun x => { s with signers := s.signers ++ [.inl x] }) <$> text i 0 (Gauss.recover p 0 i r)
def serve (r : ℕ) : (x : Call T) → Up T → Mid T (x.Reply × Up T)
  | .ora z, s => (·, s) <$> pub z
  | .name p, s => pure ((), if s.params = none ∧ p ∉ s.away ∧ Injective p.vk ∧ ∀ i, Honest i → s.vk i = some (p.vk i)
      then { s with params := p } else s)
  | .start i, s => match s.params with
    | some p => if Honest i ∧ s.insts.length < G.W.Ni ∧ (i = G.W.h → s.insts.countP (·.1 = i) < G.W.R) then
        let mine := i = G.W.h ∧ s.insts.countP (·.1 = i) = r
        (fun e => (e.map .one, { s with
          insts := s.insts ++ [(i, e.map (.one 0 0))], firsts := s.firsts ++ [(i, e.getD ⟨0, 0, []⟩)]
          mine := if mine then some s.insts.length else s.mine })) <$> (start C' p i s.insts.length mine).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m x, s => match s.params, s.insts[m]? with
    | some p, some (i, some a) => (step C' ld p i m s a x).run >>= fun o => (·, { s with
        insts := s.insts.set m (i, o.bind (·.2.1)), run := (o.map (·.2.2)).getD s.run }) <$>
        o.elim (spill i m a x).run fun y => pure (some y.1)
    | _, _ => pure (none, s)
  | .recover i x, s => match s.params with
    | some p => if Honest i then (recover p i s x).run >>= fun o => (fun b => ((o.isSome, b.getD []), o.getD s)) <$>
        o.elim (text i 0 (unboxed p 0 i x)).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n l x, s => match s.signers[n]? with
    | some (.inl (g, a)) => (fun o => (o.1, { s with
        links := update s.links (n, l) o.2.1, log := o.2.2.map (g.gid, a.i, ·) ++ s.log })) <$>
        ((T.step g a.toShare (room s.log g.gid) x (s.links (n, l))).via a.answer).via pub
    | some (.inr (gid, i)) => (fun o : Option (Option (T.Rep x) × List (Note G)) =>
        (o.bind (·.1), { s with log := ((o.map (·.2)).getD []).map (gid, i, ·) ++ s.log })) <$>
        call (Op.request i (n, l) (room s.log gid).offer x)
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.params, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (text i 0 (x.answer 0)).run
    else pure (none, s)
def alone {Q : Type} {R : Q → Type} (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun z => call (Sum.inl z)
def upper (T : Signer G) (r : ℕ) : Layer (Seat G → Option G.W.L.VK) (Call.Reply (T := T)) (Forgery G) Unit (Op.Reply (T := T))
    (Option Dealt.Output) where
  σ := Up T
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := alone do
    let xi ← each G.n fun i => if Honest i then (text (T := T) i 0 (H (.host 0))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.L.gen x).1
    pure (vk, ⟨vk, none, [], [], [], none, none, [], fun _ => T.empty, []⟩)
  host x s := alone (serve C' ld r x s)
  last f s := alone <| OptionT.run do
    let p ← OptionT.mk (pure s.params); let g ← text G.W.h 0 (check p f.data)
    discard (OptionT.mk (pure (← claim s f.data g))); pure (f.ctx, f.M, f.first, f.second)
end Shared.Gauss.Keygen
