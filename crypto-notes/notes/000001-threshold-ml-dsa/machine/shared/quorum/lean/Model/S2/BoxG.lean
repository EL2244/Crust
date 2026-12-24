import Model.S2.Store
namespace E2E.RO
open Lean.Grind MM Fields Classical Skel E2E
class Tb (K : Kem1) where
  g : Call K → Big
variable {K : Kem1} [Tb K]
/-- Streams are the only entries of ro that the store programs. -/
def isVis : Call K → Prop | .key _ (.stream ..) => True | _ => False
namespace ISt
variable (s : ISt K)
noncomputable def peek (c : Call K) : Big := if isVis c then (look s.ro c).getD (Tb.g c) else Tb.g c
noncomputable def callG {α : Type} (c : Call K) (f : ISt K → Big → KP K α) : KP K α :=
  match S2.own s c, look s.ro c with
  | some x, _ => s.under x.1 x.2 f
  | none, some b => f s b
  | none, none => .coin (.pure (Tb.g c)) fun b => if S2.clash s c b then Prog.fail else f (S2.record s c b) b
noncomputable def halfG {α : Type} (n : KN K) (c : KCall K) (f : ISt K → KN K → KP K α) : KP K α :=
  match n with
  | .val v => s.callG (.key v c) fun s x => f s (.val (x.take 64))
  | n => f s n
noncomputable def compsG {α : Type} (th : Y) (i : Id) (w : Wt) :
    List (Id × KN K) → ISt K → (ISt K → List (Id × KN K) → KP K α) → KP K α
  | [], s, f => f s []
  | (j, .val v) :: l, s, f => s.callG (.key v (.vtag j i th w)) fun s a => compsG th i w l s fun s r => f s ((0, .val (a.take 64)) :: r)
  | x :: l, s, f => compsG th i w l s fun s r => f s (x :: r)
end ISt

noncomputable def boxG (cd : Codec) (kem : Bool) (s : ISt K) : BQ K → KP K (BA K × ISt K)
  | .hash x => .coin (lazy (univ Y) s.τ x) fun r => .ret (.y r.1, { s with τ := r.2 })
  | .ro c => if ¬ S2.isApart c ∧ S2.own s c = none then .ret (.big (s.peek c), s) else s.callG c fun s b => .ret (.big b, s)
  | .ek p => .ask (.ek p) fun a => match a with | .ek e => .ret (.ek e, s) | _ => Prog.fail
  | .mention y => .ret (.bit true, { s with seen := y :: s.seen })
  | .tell h => .ret (match s.name h with | .val v => .bytes v | _ => .bit false, s)
  | .hedge p => s.give (.hedge p)
  | .derive h c => match s.name h, c with
      | .val v, c => s.callG (.key v c) fun s x => s.give (.val (x.take c.len))
      | n, .seed .. => if kem then s.give (.der n c) else s.under n c fun s x => s.give (.val (x.take 64))
      | n, .vtag .. => (match look s.priv (n, c) with | some x => s.give (.val (x.take 64)) | none => s.give (.der n c))
      | n, c => s.give (.der n c)
  | .enc sv tk i j p => match look s.encs ((s.name sv, tk), i, j, .inl p) with
      | some c => s.again c
      | none => .ask (.enc p) fun a => match a with
        | .ct ct k => if ct ∈ s.made.map (·.2.1) ∨ ct ∈ s.decd then Prog.fail else
            let n : KN K := if kem then .base s.names.length else .val (bytesOf k)
            ISt.again { s with encs := (((s.name sv, tk), i, j, .inl p), (ct, n)) :: s.encs, made := (p, ct, n) :: s.made } (ct, n)
        | _ => Prog.fail
  | .encTo sv tk i j e => match look s.encs ((s.name sv, tk), i, j, .inr e) with
      | some c => s.again c
      | none => .coin (K.enc e) fun r => ISt.again
          { s with encs := (((s.name sv, tk), i, j, .inr e), (r.1, .val (bytesOf r.2))) :: s.encs } (r.1, .val (bytesOf r.2))
  | .dec p ct => .ask (.dec p ct) fun a => match a, s.made.find? fun e => kem ∧ e.1 = p ∧ e.2.1 = ct with
      | .key _, some e => ISt.give { s with decd := ct :: s.decd } e.2.2
      | .key k, none => ISt.give { s with decd := ct :: s.decd } (.val (bytesOf k))
      | _, _ => Prog.fail
  | .pair a b i j cx lo hi => s.halfG (s.name a) (.pair i j cx lo hi) fun s u => s.halfG (s.name b) (.pair j i cx lo hi) fun s v =>
      match u, v with
      | .val x, .val y => s.give (.val (xorB x y))
      | u, v => s.give (if i < j then .pair u v i j cx lo hi else .pair v u j i cx lo hi)
  | .eval h c => match s.name h, c with
      | .val v, c => s.callG (.key v c) fun s x => .ret (.big x, s)
      | n, .vtag .. => s.send cd n c fun s x => .ret (.big x, s)
      | n, .nonce .. => (match look s.priv (n, c) with
        | some x => .ret (.big x, s)
        | none => .coin (unifT Big) fun x => if x.y ∈ s.seen then Prog.fail else
            .ret (.big x, { s with priv := ((n, c), x) :: s.priv, seen := x.y :: s.seen }))
      | n, c => s.under n c fun s x => .ret (.big x, s)
  | .check h c n tag => match s.name h with
      | .val v => s.callG (.key v c) fun s x => .ret (.bit (decide (tag = x.take n)), s)
      | k => .ret (.bit (match look s.priv (k, c) with | some x => decide (tag = x.take n) | none => false), s)
  | .vkey th i w l => ISt.compsG th i w (l.map fun x => (x.1, s.name x.2)) s fun s r =>
      let n : KN K := .vk th i w (r.map (·.1)) (r.map (·.2))
      if s.bytes n = none ∧ n ∉ s.names ∧ ∀ x ∈ r, s.Known th i w x then
        ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
      else if n ∈ s.names ∨ s.waiting th i w = [] then s.give n
      else ISt.sendAll cd ((n :: s.waiting th i w).flatMap ISt.secretTags) s fun s =>
        ISt.give { s with opened := (n, sumOf (r.map (s.tagOf th i w))) :: s.opened } n
  | .seal sk th i w m hs =>
      let n := s.name sk; let l := hs.map s.name
      match s.bytes n, s.oldest n, s.pend.find? fun e => e.sk = n ∧ e.m = m ∧ e.hs = l with
      | some v, _, _ => ISt.exposeAll l s fun s => s.callG (.key v (.stream th i w)) fun s z =>
          .ret (.bytes (xorB (cd.plain m (s.vals l)) (z.take (cd.plain m (s.vals l)).length)), s)
      | none, _, some e => .ret (.bytes e.c, s)
      | none, none, none => .coin (unifT Big) fun z =>
          let c := z.take (64 + 64 * l.length + (cd.enc m).length)
          .ret (.bytes c, { s with pend := ⟨n, m, l, z, c⟩ :: s.pend })
      | none, some e, none =>
          if e.m = m ∧ e.hs.length = l.length then ISt.tieAll (e.hs.zip l) s fun s ds =>
            let c := xorB e.c (List.replicate 64 0 ++ ds.flatten ++ List.replicate (cd.enc m).length 0)
            .ret (.bytes c, { s with pend := ⟨n, m, l, e.z, c⟩ :: s.pend })
          else ISt.exposeAll (e.hs ++ l) s fun s =>
            let p := cd.plain m (s.vals l)
            let c := xorB p ((ISt.streamOf (cd.plain e.m (s.vals e.hs)) e.z).take p.length)
            .ret (.bytes c, { s with pend := ⟨n, m, l, e.z, c⟩ :: s.pend })
  | .sum sk b => .ret (.bit (match s.bytes (s.name sk) with | some v => decide (b = v) | none => false), s)
/-- real: the KEM below is the real one. -/
noncomputable def boxGSys (K : Kem1) [Tb K] (cd : Codec) (nk cm : Nat) (kem real : Bool) : Sys (BQ K) (BA K) :=
  over (boxG cd kem) {} (kemSys K.toKem nk cm real)
noncomputable def boxFSys (K : Kem1) [Tb K] (cd : Codec) (nk cm : Nat) : Sys (BQ K) (BA K) :=
  over (early (boxG cd true)) {} (kemSys K.toKem nk cm false)

end E2E.RO
