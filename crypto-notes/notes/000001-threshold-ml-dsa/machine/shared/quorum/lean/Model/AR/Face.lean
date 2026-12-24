import Model.AR.Rel
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

structure Ext (s s' : RWorld K) : Prop where
  disk : ∀ p, ∀ d ∈ s.disk p, d ∈ s'.disk p
  eks : ∀ p e, s.eks p = some e → s'.eks p = some e
  rids : s.rids <+: s'.rids
  kgs : ∀ r ∈ s.kgs, r ∈ s'.kgs
  bats : ∀ r ∈ s.bats, r ∈ s'.bats
  marks : ∀ e ∈ s.marks, e ∈ s'.marks
  log : ∀ e ∈ s.log, e ∈ s'.log
structure Mono (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (s' : RWorld K) (y : SB K) (σ' : Sh K) (z' : RW K) : Prop where
  ext : Ext s s'
  grow : Grow x y
  rids : σ.w.rids <+: σ'.w.rids
  names : ∀ a v, look σ.names a = some v → look σ'.names a = some v
  hs : ∀ a v, look σ.hs a = some v → look σ'.hs a = some v
  two : ∀ Q ∈ σ.two, Q ∈ σ'.two
  alts : σ.alts <+: σ'.alts
  blk : ∀ a v, look σ.blk a = some v → look σ'.blk a = some v
  recs : ∀ a v, look σ.recs a = some v → look σ'.recs a = some v
  msgs : ∀ a v, look σ.msgs a = some v → look σ'.msgs a = some v
  line : ∀ a v, look σ.line a = some v → look σ'.line a = some v
  fin : ∀ a ∈ σ.fin, a ∈ σ'.fin
  marked : ∀ a ∈ σ.marked, a ∈ σ'.marked
  burnt : ∀ a ∈ σ.burnt, a ∈ σ'.burnt
  shown : ∀ a ∈ σ.shown, a ∈ σ'.shown
  used : ∀ k ∈ z.used, k ∈ z'.used
  known : ∀ k ∈ z.known, k ∈ z'.known
  runs : ∀ (n : Nat) r, z.w.1.runs[n]? = some r → z'.w.1.runs[n]? = some r
  ptags : ∀ g ∈ z.w.1.tags, g ∈ z'.w.1.tags
  etags : ∀ (n : Nat) R ω p t, z.w.2.2.2[n]? = some (some (R, ω, p, t)) →
    ∃ ω' p' t', z'.w.2.2.2[n]? = some (some (R, ω', p', t')) ∧ ∀ g ∈ t.tags, g ∈ t'.tags
  disk : ∀ p d, z.w.1.disk p = some d → z'.w.1.disk p = some d ∧ z'.w.2.1.disk p = z.w.2.1.disk p
  mark : ∀ p, z.w.1.mark p = true → z'.w.1.mark p = true
  appr : (∀ a ∈ z.w.1.appr, a ∈ z'.w.1.appr) ∧ ∀ a ∈ z.w.1.holds, a ∈ z'.w.1.holds
  ilog : ∀ e ∈ z.w.1.log, e ∈ z'.w.1.log
  precs : ∀ a v, look σ.precs a = some v → look σ'.precs a = some v
  said : ∀ a ∈ σ.said, a ∈ σ'.said

def KeyAt (x : SB K) (h : Nat) (bad : Bool) : Prop :=
  h < x.1.names.length ∧ (isVal (x.1.name h) = true → bad = true) ∧
    (isVal (x.1.name h) = true ∨ ∃ a b i' j' cx l r, x.1.name h = .pair a b i' j' cx l r)
structure Says (c : Cx) (s : RWorld K) (x : SB K) (P : RProc K) (u : Msg) (ρ : Rec K) : Prop where
  static : Static c s x P
  entry : ρ.P = eraseP P
  rid : P.rid = some ρ.rid ∧ ρ.rid ∈ s.rids ∧ ∃ (ns : Id → Y) (th₁ : Y), Hs x (.rid P.hd P.name ((c.U.par P.hd).places.map ns)) ρ.rid ∧
    ns P.i = P.nonce ∧ (∀ j ∈ (c.U.par P.hd).places, ns j ∈ x.1.seen) ∧
    Hs x (.first ρ.rid ((c.U.par P.hd).places.map ns) P.rc) th₁ ∧ Seeds c x P th₁ P.seeds ∧ (csOf P = [] → P.th = th₁)
  round : P.round = 2 + (csOf P).length
  chain : csOf P ≠ [] → if ρ.x = none then ChainB x c.U ρ.rid P.hd (csOf P) P.th else Chain x c.U ρ.rid P.hd (csOf P) P.th
  fresh : P.dead = false ∧ P.t.dead P.i = false ∧ P.st = [] ∧ P.unused = [] ∧ P.phases = []
  pk : ∀ j ∈ others c.U P, KeyAt x (P.pk j) ((c.U.par P.hd).C j)
  rk : P.rk.map (·.1) = partners (c.U.par P.hd) P.i ∧
    ∀ e ∈ P.rk, e.2 < x.1.names.length ∧ DerN x (x.1.name (P.pk e.1)) (.run ρ.rid (lo P.i e.1) (hi P.i e.1)) (x.1.name e.2)
  ent : P.cs ≠ none → (csOf P).length ≠ 22 ∨ P.hd.kind ≠ .keygen → u.ent = P.sent
  join : ∃ J, P.t.join P.i = some J ∧ J.link = (fun _ => true) ∧ J.key = P.share ∧
    Fetched x.1 ρ.rid (fcalls (c.U.par P.hd) P.i P.pk P.rk) J.known ∧ (P.cs = none →
      u = (c.U.par P.hd).send (view (alone (c.U.par P.hd) P.i).C P.ω P.i J) P.share P.i (P.t.tr P.i) ∧
      (P.hd.kind = .batch → P.t.tr P.i ≠ [] → Dithers x.1 P ρ.rid (saltOf P) P.ω))
  tl : ∀ e ∈ ρ.tl, e.2 ∈ peers c.U P.hd P.i P.round
  cold : ∀ j ∈ others c.U P, (c.U.par P.hd).C j = false → Cold x (x.1.name (P.pk j))
structure Base (c : Cx) (s : RWorld K) (x : SB K) : Prop where
  sound : Sound x
  felt : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q
  one : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p, d.name = d'.name → d.key = d'.key ∧ d.share = d'.share ∧ d.old = d'.old ∧
    ∀ j : Id, j.val < (c.U.com p.1).N → j ≠ oldId p.2 → x.1.name (d.pk j) = x.1.name (d'.pk j)
  keys : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ (j : Fin 128), j.val < (c.U.com p.1).N → j ≠ p.2 → KeyAt x (d.pk (oldId j)) ((c.U.com p.1).bad j)
  pair : ∀ p p', ¬ Corrupted c.U p → ¬ Corrupted c.U p' → ∀ d ∈ s.disk p, ∀ d' ∈ s.disk p', d.name = d'.name → p.1 = p'.1 → p.2 ≠ p'.2 →
    x.1.name (d.pk (oldId p'.2)) = x.1.name (d'.pk (oldId p.2))
  slot : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, p.2.val < (c.U.com p.1).N
  bad : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ (j : Fin 128), j.val < (c.U.com p.1).N → j ≠ p.2 → (c.U.com p.1).bad j = true →
    Hot x (x.1.name (d.pk (oldId j)))
  cold : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ (j : Fin 128), j.val < (c.U.com p.1).N → j ≠ p.2 → (c.U.com p.1).bad j = false →
    Cold x (x.1.name (d.pk (oldId j)))

def after (s : RWorld K) (h : Nat) (P : RProc K) (rid : Y) (sk : Nat) : RWorld K :=
  { s.put h { P with sk := sk, round := P.round + 1 } with log := .tagged P.hd rid P.i (P.round + 1) P.th :: s.log }
structure Due (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (m : Inner) (hs : List Nat)
    (ρ : Rec K) : Prop where
  inv : Inv0 c cur s x σ z
  reg : Reg c s x σ (x.1.name P.sk) P m hs ρ
  new : look σ.msgs (x.1.name P.sk) = none
  done : ∀ th i ids l, (look x.1.opened (.vk th i false ids l)).isSome → .vk th i false ids l ≠ x.1.name P.sk →
    (look σ.msgs (.vk th i false ids l)).isSome
  cur : ∀ C, cur = some C → C.th = P.th
  peers : ∀ j ∈ peers c.U P.hd P.i P.round, if (c.U.par P.hd).C j then Hot x (x.1.name (P.pk j)) else
    ∃ Q m' hs' ρ', Sent c s x Q m' hs' ρ' ∧ Anc σ Q ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j)
  line : ρ.x ≠ none → (∀ t, look σ.line (ρ.rid, P.round) = some t → t = P.th) ∧ (ρ.rid ∈ σ.burnt → P.round < (c.U.par P.hd).k + 8)
  down : ∀ Q m' ρ', Open c s x σ Q m' ρ' → 4 ≤ Q.round →
    ∃ Q₀ m₀ ρ₀, Open c s x σ Q₀ m₀ ρ₀ ∧ ρ₀.x ≠ none ∧ ρ₀.rid = ρ'.rid ∧ Q₀.i = Q.i ∧ Q₀.round + 1 = Q.round
  away : ∀ P₀ y sum rc, P.hd.kind = .batch → P.round = (c.U.par P.hd).k + 9 → Got c x P₀ y sum rc P.th → WarmAt x P₀.th false
def Advanced (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (P : RProc K) (m : Inner)
    (r : Inner × Sh K) (v : RW K) : Prop :=
  r.1 = m ∧ Inv0 c cur s x r.2 v ∧ Mono s x σ z s x r.2 v ∧ r.2.w = σ.w ∧ r.2.msgs = (x.1.name P.sk, m) :: σ.msgs ∧
    r.2.recs = σ.recs ∧ r.2.frecs = σ.frecs ∧ r.2.burnt = σ.burnt ∧
    v.x.1.pend = z.x.1.pend.map fun e => if e.sk = x.1.name P.sk then { e with m := m } else e
def Burnt (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (rid : Y) (σ' : Sh K) (v : RW K) : Prop :=
  Inv0 c cur s x σ' v ∧ Mono s x σ z s x σ' v ∧ σ'.w = σ.w ∧ σ'.msgs = σ.msgs ∧ σ'.recs = σ.recs ∧ σ'.frecs = σ.frecs ∧
    (∀ r, r ∈ σ'.burnt ↔ r = rid ∨ r ∈ σ.burnt) ∧ v.x = z.x

def StAdvance (K : Kem1) : Prop := ∀ (c : Cx) cur (s : RWorld K) x σ z P m hs ρ, Due c cur s x σ z P m hs ρ →
  Tri c No (.ret ()) (advance c.U c.cap σ (x.1.name P.sk) ρ) x z fun _ y r v => y = x ∧ Advanced c cur s x σ z P m r v
def StBurn (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z Q rid, Inv0 c none s x σ z → Two σ Q rid → Q.hd.kind = .batch →
  (∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome) →
  (∀ i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places, .failed Q.hd rid i ∈ s.log ∧ ∃ Q', Two σ Q' rid ∧ Q'.i = i) →
  look σ.line (rid, (c.U.par Q.hd).k + 8) = none →
  Tri c No (.ret ()) (burn c.U c.cap σ rid Q.hd) x z fun _ y σ' v => y = x ∧ Burnt c none s x σ z rid σ' v
def StEmit (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) x σ z (h : Nat) (P : RProc K) m hs (ρ : Rec K) ph (sk₀ : Nat),
  h < s.procs.length → s.procs.length ≤ c.np →
  Inv c (some { P with sk := sk₀, round := P.round + 1 }) (after s h P ρ.rid sk₀) x σ z →
  Sent c (after s h P ρ.rid sk₀) x { P with sk := sk₀, round := P.round + 1 } m hs
    { ρ with P := eraseP { P with sk := sk₀, round := P.round + 1 } } → Anc σ P →
  ρ.P = eraseP P → σ.w.put h ρ.P = (erase s).put h ρ.P → Inner.shape m = Inner.shape (holder ph ρ.tl) →
  (∀ (h' : Nat) Q, h' ≠ h → s.procs[h']? = some Q → ¬ Corrupted c.U Q.p → PInv c s x σ Q) →
  Tri c (Lost c.U) (emit c.U s h P ρ.rid m hs) (sEmit c.cd c.U c.cap c.nk c.cm σ h ρ ph hs) x z (Rel c)

end E2E.AR
