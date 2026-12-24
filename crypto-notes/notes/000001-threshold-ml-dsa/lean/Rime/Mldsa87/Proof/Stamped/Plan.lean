import Rime.Mldsa87.Proof.Stamped.Layer
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q α : Type} {R : Q → Type}
abbrev Play (ρ : Row) (W : World ρ.n) := Game (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Sg ρ W)) Dealt.Output
def marked : Pt ρ W → Bool | .digits .. | .offset .. => false | _ => true
def mark : (x : Pt ρ W) → x.Ans → Dig
  | .commit .., v => v.1 | .digits .., _ | .offset .., _ => 0
  | .handle _, v | .token .., v | .nonce .., v | .stamp .., v | .session .., v | .challenges .., v | .coin .., v | .mask .., v => v
def start : Prog Q R (Dealt.Input (Gs ρ W) × Dealt.State (Sg ρ W)) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Fin ρ.n → Key))
  pure ((rho, A, fun i => (W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => ⟨none, none⟩, []⟩)
def roomOf (s : Dealt.State (Sg ρ W)) (gid : Dig) (free : Bool) : Room :=
  let r := room (s.log.map (gid, ·)) gid; { r with offer := free && r.offer }

abbrev Calls (ρ : Row) (W : World ρ.n) := List (Pt ρ W × Dig)
def Calls.Apart (l : Calls ρ W) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1) ∧ (l.filterMap fun | (.handle r, _) => some r | _ => none).Nodup
def noting (i : Fin ρ.n) (k : Fin ρ.n → Key) : (x : Ask (Gs ρ W) (Pt ρ W)) → Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply Stamped.Point.Ans × Calls ρ W)
  | .h x, l => (fun v => (v, if marked x then (x, mark x v) :: l else l)) <$>
      call (R := Dealt.Ora.Ans) (Dealt.Ora.s (T := Sg ρ W) x)
  | x, l => (·, l) <$> Dealt.serves (T := Sg ρ W) i k x
variable (C' : PieceSet (Gs ρ W))
def noted : (x : Dealt.Call (Sg ρ W)) → Dealt.State (Sg ρ W) × Calls ρ W →
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans (x.Reply × Dealt.State (Sg ρ W) × Calls ρ W)
  | .request i l free x, (s, K) => match s.group, s.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        { s with links := update s.links (i, l) r.1.2.1, log := r.1.2.2.map (i, ·) ++ s.log }, r.2)) <$>
      (Stamped.step g ⟨i, s.ks i, E⟩ (roomOf s g.gid free) x (s.links (i, l))).serve (noting i k) K
    | _, _ => pure ((none, []), s, K)
  | x, (s, K) => (fun r => (r.1, r.2, K)) <$> Dealt.answer C' x s
def logged (bad : Bool) : Play ρ W :=
  .on Dealt.Ora.law ((fun r => (r.1, r.2, [])) <$> start) (noted C') fun o s => if bad then pure (decide ¬ Calls.Apart s.2) else
    (· && decide (Calls.Apart s.2)) <$> Hop.raise ((dealtGame (Sg ρ W) .released C').last o s.1)

structure Content (ρ : Row) where (pads : Fin ρ.n → Dig) (D : Dig) (msg : Bytes) (mu ct : Dig)
structure Kept (ρ : Row) (W : World ρ.n) where
  (book : Book ρ W) (log : List (Low ρ W × Dig)) (seen : List Dig) (met : Bool)
  (sent : Dig × Fin ρ.K → Fin ρ.n → Option (Vec 7 Fq × Vec 7 Fq)) (opened : List (Fin ρ.n × Tok ρ W × Batch ρ))
  (signed : List (Fin ρ.n × Tok ρ W × Batch ρ × Content ρ))
def Kept.empty : Kept ρ W := ⟨.empty, [], [], false, fun _ _ => none, [], []⟩
def Kept.note (K : Kept ρ W) (z : Low ρ W) (d : Dig) : Kept ρ W := { K with log := (z, d) :: K.log }
def Kept.Apart (K : Kept ρ W) : Prop := ∀ a ∈ K.log, ∀ b ∈ K.log, a.2 = b.2 → a.1 = b.1
def Kept.Good (K : Kept ρ W) : Prop := K.Apart ∧ (∀ y d, (Low.f y, d) ∈ K.log → y.take 64 ≠ d.bytes) ∧ K.met = false
def Book.written (b : Book ρ W) : Pt ρ W → Bool
  | .commit gid i sd => (b.cells ((gid, i), sd)).isSome | x => (b.stamps x).isSome
structure Sim (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) where
  (h : Book ρ W → (x : Pt ρ W) → Prog Q R x.Ans) (f : Book ρ W → Bytes → Prog Q R Out)
  (close : Stem ρ → Fin W.qC → Prog Q R (Seed × Dig × Dig))
  (plan : Group (Gs ρ W) → Fin ρ.n → Tok ρ W → Batch ρ → Kept ρ W → Prog Q R (Unit × Kept ρ W))
  (shown : Stem ρ → Tok ρ W → Book ρ W → Prog Q R (Seed × Dig))
  (mask : Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 7 Fq → Kept ρ W → Prog Q R (Vec 7 Fq × Kept ρ W))
abbrev KS (ρ : Row) (W : World ρ.n) {Q : Type} (R : Q → Type) := StateT (Kept ρ W) (Prog Q R)
variable (m : Sim ρ W R)
def look (x : Pt ρ W) : KS ρ W R x.Ans :=
  fun K => (fun v => (v, if marked x ∧ ¬ K.book.written x then K.note (.s x) (mark x v) else K)) <$> m.h K.book x
def onF (p : P α) : KS ρ W R α := fun K => p.serve (fun y K => (fun o => (o, K.note (.f y) (B.take 64 o))) <$> m.f K.book y) K
def up (p : Prog Q R α) : KS ρ W R α := fun K => (·, K) <$> p
def offer : KS ρ W R Dig := do look m (.handle (← up (sample (unif Seed))))
variable (g : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key)
def share (a : Tok ρ W) (ct X : Dig) (u : Fin 64 → B 8) (j : Fin ρ.K) (d : Digits ρ) (c : Challenge) : KS ρ W R (Option (Vec 7 Fq)) :=
  let N := shareOf E i a.S
  if accept ρ.Z ρ.L ρ.lnMZ c N (a.body.x j) u then do
    let lab ← look m (.mask X j)
    some <$> m.mask i a.S (ct, j) lab (bare a.body j d c N + outer i k a.S lab)
  else pure none
def answers (a : Tok ρ W) (total : Wh ρ) (D mu ct : Dig) (d : Fin ρ.K → Digits ρ) :
    KS ρ W R ((Fin ρ.K → Option Pick) × (Fin ρ.K → Option (Vec 7 Fq))) := do
  let p ← onF m (picks call g.A total mu d (← each ρ.K fun j => look m (.offset D mu j)))
  let X ← look m (.challenges ct (cts p)); let coins ← up (sample (unif (Fin ρ.K → Fin 64 → B 8)))
  pure (p, ← each ρ.K fun j => (p j).elim (pure none) fun x => share m i E k a ct X (coins j) j (d j) x.c)
def step (room : Room) (n : ℕ) : (x : Req ρ W) → Link ρ W → KS ρ W R (Option x.Rep × Link ρ W × List (Note (Gs ρ W)))
  | .offer, s => if room.offer then do let u ← offer m; pure (some u, { s with offer := u }, [.offer]) else pure (none, s, [])
  | .commit u _ S, s => if h : n < W.qC ∧ s.offer = some u ∧ i ∈ S.1 ∧ room.offer ∧ room.commit then do
      (← up (sample (Box.bodyLaw ρ))).elim (pure (none, { s with offer := none }, [.commit])) fun b => do
        let n : Fin W.qC := ⟨n, h.1⟩
        let v ← up (m.close (g.gid, i) n)
        modify fun K => { K.note (.tok n) v.2.1 with
          book := { K.book with made := (n, i, v.2.1) :: K.book.made }, met := K.met || decide (v.2.1 ∈ K.seen) }
        let u' ← offer m
        pure (some (v.2.1, shown g.A b, u'), ⟨u', some (⟨n, u, S, b, v.1, v.2.1, v.2.2⟩, none)⟩, [.offer, .commit])
    else pure (none, s, [])
  | .bind u cms total, s => match s.other with
    | some (a, none) => if a.u = u then
        if cms i = a.cm then do
          m.plan g i a ⟨cms, total⟩
          let v ← up (m.shown (g.gid, i) a (← get).book); let b := { a with sd := v.1, pad := v.2 }
          modify fun K => { K with book := K.book.bound g.gid i b, opened := (i, b, ⟨cms, total⟩) :: K.opened }
          pure (some v.1, { s with other := some (b, some ⟨cms, total⟩) }, [])
        else pure (none, { s with other := none }, [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
  | .sign u sd ctr ctx M, s => match s.other with
    | some (a, some c) => if a.u = u ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most then do
        let s' := { s with other := none }
        let o ← each ρ.n fun j => if j ∈ a.S.1 then look m (.commit g.gid j (sd j)) else pure (c.cms j, 0)
        if ∀ j, (o j).1 = c.cms j then do
          let D ← look m (.stamp g.gid a.S (c.cms ·) c.total fun j => (o j).2)
          let msg := format (D.bytes ++ ctr.bytes ++ ctx) M
          let mu ← onF m (muOf call g.pk msg); let ct ← look m (.session D mu)
          modify fun K => { K with signed := (i, a, c, ⟨fun j => (o j).2, D, msg, mu, ct⟩) :: K.signed }
          if low ρ.wb ct then do
            let d ← each ρ.K fun j => look m (.digits D mu j)
            if narrow d ∧ room.bind ct then do
              if ← up (sample (Box.abortLaw ρ)) then pure (some fun _ => none, s', []) else do
                let r ← answers m g i E k a c.total D mu ct d
                pure (some r.2, s', [.bind a.S ct msg, .answer ct (given r.1 r.2)])
            else pure (none, s', [])
          else pure (none, s', [])
        else pure (none, s', [])
      else pure (none, s, [])
    | _ => pure (none, s, [])
structure State (ρ : Row) (W : World ρ.n) where
  (base : Dealt.State (Sg ρ W)) (links : Fin ρ.n × ℕ × ℕ → Link ρ W) (kept : Kept ρ W)
def answer : (x : Dealt.Call (Sg ρ W)) → State ρ W → Prog Q R (x.Reply × State ρ W)
  | .s x, s => (·, s) <$> m.h s.kept.book x
  | .f y, s => (·, s) <$> m.f s.kept.book y
  | .request i l free x, s => match s.base.group, s.base.shares i with
    | some g, some (E, k) => (fun r => ((r.1.1, r.1.2.2),
        ⟨{ s.base with log := r.1.2.2.map (i, ·) ++ s.base.log }, update s.links (i, l) r.1.2.1, r.2⟩)) <$>
      step m g i E k (roomOf s.base g.gid free) (commits s.base.log) x (s.links (i, l)) s.kept
    | _, _ => pure ((none, []), s)
  | x, s => (fun r => (r.1, { s with base := r.2 })) <$> (Dealt.answer C' x s.base).via fun z => sample z.law
def final (sharp : Bool) (o : Dealt.Output) (s : State ρ W) : Prog Q R Bool :=
  if s.base.lost then pure false else s.base.group.elim (pure false) fun g =>
    (fun r => r.1 && (!sharp || decide r.2.Good)) <$>
      onF m (verdict (Sg ρ W) .released call g.pk s.base.log o.1 o.2.1 o.2.2.1 o.2.2.2) s.kept
def begin : Prog Q R (Dealt.Input (Gs ρ W) × State ρ W) := (fun r => (r.1, ⟨r.2, fun _ => ⟨none, none⟩, .empty⟩)) <$> start
def stored (even : Bool) (m : Sim ρ W (Low.Ans (ρ := ρ) (W := W))) (sharp : Bool) : Play ρ W :=
  .on (Low.law even) begin (answer C' m) (final m sharp)
abbrev L (ρ : Row) (W : World ρ.n) := Prog (Low ρ W) Low.Ans
def inner (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (_ : Dig × Fin ρ.K) (lab : Dig) (v : Vec 7 Fq) (K : Kept ρ W) :
    L ρ W (Vec 7 Fq × Kept ρ W) := (fun m => (v + ∑ j, if i < j then m j else -m j, K)) <$>
  each ρ.n fun j => if j ∈ S.1.erase i ∧ j ∉ W.C then call (Low.mk (min i j) (max i j) lab) else pure 0
def summed (i : Fin ρ.n) (S : SignerSet (Gs ρ W)) (a : Dig × Fin ρ.K) (_ : Dig) (v : Vec 7 Fq) (K : Kept ρ W) :
    Prog Q R (Vec 7 Fq × Kept ρ W) :=
  (fun z => (z, { K with sent := update K.sent a (update (K.sent a) i (some (z, v))) })) <$>
    if ∀ j ∈ (S.1 \ W.C).erase i, (K.sent a j).isSome then
      pure (v - ∑ j ∈ (S.1 \ W.C).erase i, (K.sent a j).elim 0 fun y => y.1 - y.2)
    else sample (unif _)
def Kept.planned (K : Kept ρ W) (g : Group (Gs ρ W)) (P : Plan ρ W) : Kept ρ W := { K with
  book := { K.book with plans := P :: K.book.plans }, log := (.dig P.n, P.D) :: (.f g.pk.encode, P.tr) :: K.log
  seen := (((List.finRange ρ.n).filter fun j => j ∈ P.S.1 ∧ (P.slot j).isRight).map P.batch.cms) ++ K.seen }
def planning (low : (z : Low ρ W) → Prog Q R z.Ans) (f : Book ρ W → Bytes → Prog Q R Out) (g : Group (Gs ρ W)) (i : Fin ρ.n)
    (a : Tok ρ W) (c : Batch ρ) (K : Kept ρ W) : Prog Q R (Unit × Kept ρ W) :=
  if K.book.Opens i a then do
    let tr ← f K.book g.pk.encode; let sl ← slots low K.book g.gid i a c.cms
    pure ((), K.planned g ⟨a.n, a.S, c, sl, B.take 64 tr, ← low (.dig a.n)⟩)
  else pure ((), K)
def early : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) where
  h _ x := call (Low.s x)
  f _ y := call (Low.f y)
  close st _ := do let sd ← sample (unif Seed); (sd, ·) <$> call (Low.s (.commit st.1 st.2 sd))
  plan _ _ _ _ K := pure ((), K)
  shown _ a _ := pure (a.sd, a.pad)
  mask := inner
def late : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := reads call false false
  close := fun _ _ => (0, ·) <$> sample (unif (Dig × Dig))
  shown := fun _ a _ => (·, a.pad) <$> sample (unif Seed) }
def moved (split : Bool) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { early with
  h := reads call split false
  close := fun _ n => (0, ·, 0) <$> call (Low.tok n)
  shown := fun _ _ _ => do let sd ← sample (unif Seed); (sd, ·) <$> sample (unif Dig) }
abbrev Masking (ρ : Row) (W : World ρ.n) :=
  Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 7 Fq → Kept ρ W → L ρ W (Vec 7 Fq × Kept ρ W)
def phase (μ : Masking ρ W) (active named : Bool) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { moved true with
  h := reads call true active, f := hashes call active named, plan := planning call (hashes call active named), mask := μ }
abbrev salted : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := phase inner false false
abbrev flat : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := phase summed false false
abbrev active (named : Bool) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := phase summed true named

def Each (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Player ρ W → Prop) : Prop :=
  ∀ (ρ : Row) (W : World ρ.n) C' B, #W.C < ρ.t → P ρ W C' B
def Ruled (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Gs ρ W) → Player ρ W → Gains → ℕ → Prop) : Prop :=
  Each fun ρ W C' B => ∀ (v : Gains) N, v.Bounds isOra B → Sends isOra B N → P ρ W C' B v (mine ρ N)
def Splits : Prop := Each fun ρ W C' B =>
  (dealtGame (Sg ρ W) .released C').chance B ≤ (logged C' false).chance B + (logged C' true).chance B
def Clashes : Prop := Ruled fun _ W C' B v n => (logged C' true).chance B ≤ v.collide 1 n (1 / 2 ^ 512) + W.qOff ^ 2 / 2 ^ 385
def Draws : Prop := Each fun _ _ C' B => (logged C' false).chance B ≤ (stored C' false early false).chance B
def Seals : Prop := Ruled fun _ W C' B v n => let μ : ℝ := W.qC / 2 ^ 384
  ∃ p : ℝ, 0 ≤ p ∧ (stored C' false early false).chance B ≤ p + W.qC ^ 2 / 2 ^ 385 ∧
    Near p ((stored C' false late false).chance B) (v.hideX 1 n μ) (v.hideE 1 n μ)
def Moves : Prop := Each fun _ _ C' B => (stored C' false late false).chance B ≤ (stored C' false (moved false) false).chance B
def Factors : Prop := Ruled fun _ _ C' B v n =>
  (stored C' false (moved false) false).chance B ≤ (stored C' false (moved true) false).chance B + v.factor 1 n (2 ^ 512)
def Stamps : Prop := Ruled fun _ W C' B v n => Near ((stored C' false (moved true) false).chance B)
  ((stored C' false salted false).chance B) (v.freshX 2 n W.qC (1 / 2 ^ 512)) (v.freshE 2 n W.qC (1 / 2 ^ 512))
def Stops : Prop := Ruled fun ρ W C' B v n =>
  (stored C' false salted false).chance B ≤ (stored C' false salted true).chance B + stops ρ W v n
def Evens : Prop := Each fun ρ W C' B => ∀ a : ℝ, 1 < a → (stored C' false salted true).chance B ≤
  maskMoment a ^ (drawn ρ W / a) * (stored C' true salted true).chance B ^ (1 - 1 / a)
def Flats : Prop := Each fun _ _ C' B => (stored C' true salted true).chance B ≤ (stored C' true flat true).chance B
def Opens : Prop := Ruled fun _ W C' B v n => Near ((stored C' true flat true).chance B)
  ((stored C' true (active false) true).chance B) (v.freshX 2 n W.qC (1 / 2 ^ 512)) (v.freshE 2 n W.qC (1 / 2 ^ 512))
def Names : Prop := Each fun ρ _ C' B => ∀ (w : More) N, w.Bounds isOra B → Sends isOra B N →
  Near ((stored C' true (active false) true).chance B) ((stored C' true (active true) true).chance B)
    (w.partX 2 (mine ρ N) (2 ^ 440)) (w.partE 2 (mine ρ N) (2 ^ 440))
def Boxes : Prop := Each fun ρ W C' B =>
  (stored C' true (active true) true).chance B ≤ (Mldsa87.box ρ W C').chance ((toBox C').run B)
end Rime.Mldsa87.Share
