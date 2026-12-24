import Rime.Mldsa87.Proof.Stamped.Eval
import Rime.Mldsa87.Proof.Stamped.Plan
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q : Type} {R : Q → Type}

def Keeps (μ : Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 7 Fq → Kept ρ W → Prog Q R (Vec 7 Fq × Kept ρ W)) : Prop :=
  ∀ i S a lab v K, Leaves (fun r => r.2 = { K with sent := r.2.sent }) (μ i S a lab v K)
def Slots (b : Book ρ W) (i : Fin ρ.n) (a : Tok ρ W) (cms : Fin ρ.n → Dig) (sl : Fin ρ.n → Fin W.qC ⊕ Dig) : Prop :=
  sl i = .inl a.n ∧ ∀ j ∈ a.S.1, j ≠ i → (sl j).getLeft? = b.find j (cms j)
structure Sim.Tame (m : Sim ρ W R) : Prop where
  plan : ∀ g i a c K, Leaves (fun r => r.2 = K ∨ K.book.Opens i a ∧
    ∃ sl tr D, Slots K.book i a c.cms sl ∧ r.2 = K.planned g ⟨a.n, a.S, c, sl, tr, D⟩) (m.plan g i a c K)
  mask : Keeps m.mask
structure Under (G : Group (Gs ρ W)) (s : State ρ W) : Prop where
  link : ∀ i l a c, (s.links (i, l)).other = some (a, c) → (a.n, i, a.cm) ∈ s.kept.book.made ∧ i ∈ a.S.1 ∧
    (∀ i' l' a' c', (s.links (i', l')).other = some (a', c') → a'.n = a.n → (i', l') = (i, l)) ∧
    a.n ∉ s.kept.signed.map (·.2.1.n) ∧ (c = none → a.n ∉ s.kept.opened.map (·.2.1.n)) ∧ ∀ c' ∈ c, (i, a, c') ∈ s.kept.opened
  madeOnce : (s.kept.book.made.map (·.1)).Nodup
  made : ∀ n i d, (n, i, d) ∈ s.kept.book.made → n.val < commits s.base.log ∧ i ∉ W.C ∧ (Low.tok n, d) ∈ s.kept.log
  openedOnce : (s.kept.opened.map (·.2.1.n)).Nodup
  opened : ∀ i a c, (i, a, c) ∈ s.kept.opened →
    (a.n, i, a.cm) ∈ s.kept.book.made ∧ i ∈ a.S.1 ∧ c.cms i = a.cm ∧ s.kept.book.pads a.n = some a.pad
  pads : ∀ n, (s.kept.book.pads n).isSome → n ∈ s.kept.opened.map (·.2.1.n)
  cells : ∀ p v, s.kept.book.cells p = some v →
    ∃ i a c, (i, a, c) ∈ s.kept.opened ∧ p = ((G.gid, i), a.sd) ∧ v = (a.cm, a.pad)
  plansOnce : (s.kept.book.plans.map (·.n)).Nodup
  plans : ∀ P ∈ s.kept.book.plans, (Low.dig P.n, P.D) ∈ s.kept.log ∧ (Low.f G.pk.encode, P.tr) ∈ s.kept.log ∧
    ∃ i a, (i, a, P.batch) ∈ s.kept.opened ∧ a.n = P.n ∧ a.S = P.S ∧ Box.Leads i P.S ∧ P.slot i = .inl P.n ∧
      ∀ j ∈ P.S.1, (∀ n, P.slot j = .inl n → (n, j, P.batch.cms j) ∈ s.kept.book.made) ∧ ((P.slot j).isRight →
        P.batch.cms j ∈ s.kept.seen ∧ (s.kept.met = false → ∀ n, (n, j, P.batch.cms j) ∉ s.kept.book.made))
  stamps : ∀ x D, s.kept.book.stamps x = some D → ∃ P ∈ s.kept.book.plans, P.point G.gid s.kept.book.pads = some x ∧ P.D = D
  due : ∀ P ∈ s.kept.book.plans, ∀ x ∈ P.point G.gid s.kept.book.pads, (s.kept.book.stamps x).isSome
  signedOnce : (s.kept.signed.map (·.2.1.n)).Nodup
  signed : ∀ i a c e, (i, a, c, e) ∈ s.kept.signed → (i, a, c) ∈ s.kept.opened ∧ (Low.s (.session e.D e.mu), e.ct) ∈ s.kept.log ∧
    ∃ (ctr : B 2) (ctx M : Bytes), e.msg = format (e.D.bytes ++ ctr.bytes ++ ctx) M ∧ ctx.length ≤ 189 ∧ M.length ≤ ρ.most
  bind : ∀ i S ct msg, (i, .bind S ct msg) ∈ s.base.log → ∃ a c e, (i, a, c, e) ∈ s.kept.signed ∧ a.S = S ∧ e.ct = ct ∧ e.msg = msg
structure Tidy (s : State ρ W) : Prop where
  few : commits s.base.log ≤ W.qC
  honest : ∀ i, (s.base.shares i).isSome → i ∉ W.C
  fresh : s.base.group = none → s.base.log = [] ∧ s.kept = .empty ∧ ∀ x, s.links x = ⟨none, none⟩
  named : ∀ G ∈ s.base.group, G.A = s.base.A ∧ G.rho = s.base.rho ∧ s.base.img = some G.img ∧
    (∀ i ∉ W.C, (s.base.shares i).isSome) ∧ Under G s

abbrev Table (ρ : Row) (W : World ρ.n) := (z : Low ρ W) → z.Ans
variable (g : Table ρ W) (act named : Bool)
def Table.f : Bytes → Out := fun y => g (.f y)
def readAt (b : Book ρ W) (x : Pt ρ W) : x.Ans := Hop.eval g (reads call true act b x)
def hashAt (b : Book ρ W) (y : Bytes) : Out := Hop.eval g (hashes call act named b y)
def valueAt (b : Book ρ W) : Low ρ W → Dig
  | .s x => mark x (readAt g act { Book.empty with plans := b.plans } x) | .f y => B.take 64 (hashAt g act named b y)
  | .tok n => g (.tok n) | .dig n => g (.dig n) | _ => 0
def Source (G : Group (Gs ρ W)) (K : Kept ρ W) (j : Fin ρ.n) (d pad : Dig) : Prop :=
  (∃ a c, (j, a, c) ∈ K.opened ∧ a.cm = d ∧ pad = a.pad) ∨
  ∃ sd, (Low.s (.commit G.gid j sd), d) ∈ K.log ∧ pad = g (.pad G.gid j d)
def stampOf (G : Group (Gs ρ W)) (a : Tok ρ W) (c : Batch ρ) (e : Content ρ) : Pt ρ W :=
  .stamp G.gid a.S (c.cms ·) c.total fun j => e.pads j
def digitsOf (b : Book ρ W) (e : Content ρ) (k : Fin ρ.K) : Digits ρ := readAt g act b (.digits e.D e.mu k)
def picksOf (G : Group (Gs ρ W)) (b : Book ρ W) (c : Batch ρ) (e : Content ρ) : Fin ρ.K → Option Pick :=
  picksAt g.f G.A c.total e.mu (digitsOf g act b e) fun k => readAt g act b (.offset e.D e.mu k)
structure Sound (G : Group (Gs ρ W)) (s : State ρ W) : Prop where
  true : ∀ e ∈ s.kept.log, e.2 = valueAt g act named s.kept.book e.1
  led : ∀ i a c, (i, a, c) ∈ s.kept.opened → Box.Leads i a.S → a.n ∈ s.kept.book.plans.map (·.n)
  slot : ∀ P ∈ s.kept.book.plans, ∀ j ∈ P.S.1, ∀ d, P.slot j = .inr d → d = g (.pad G.gid j (P.batch.cms j))
  signed : ∀ i a c e, (i, a, c, e) ∈ s.kept.signed → (∀ j ∈ a.S.1, Source g G s.kept j (c.cms j) (e.pads j)) ∧
    ((∃ P ∈ s.kept.book.plans, P.point G.gid s.kept.book.pads = some (stampOf G a c e) ∧ P.D = e.D) ∨
      (Low.s (stampOf G a c e), e.D) ∈ s.kept.log ∧
        ∀ P ∈ s.kept.book.plans, P.point G.gid s.kept.book.pads ≠ some (stampOf G a c e)) ∧
    ∃ tr : Dig, (Low.f G.pk.encode, tr) ∈ s.kept.log ∧ (Low.f (tr.bytes ++ e.msg), e.mu) ∈ s.kept.log
  asked : ∀ y d, (Low.f y, d) ∈ s.kept.log → y = G.pk.encode ∨ y.length = 64 ∨
    ∃ x ∈ s.kept.signed, (∃ tr : Dig, y = tr.bytes ++ x.2.2.2.msg) ∨ ∃ w, y = x.2.2.2.mu.bytes ++ w
  read : ∀ D mu d, (Low.s (.session D mu), d) ∈ s.kept.log → ∃ x ∈ s.kept.signed, x.2.2.2.D = D
  give : ∀ i ct pts, (i, .answer ct pts) ∈ s.base.log → ∃ a c e, (i, a, c, e) ∈ s.kept.signed ∧ e.ct = ct ∧
    ∀ y ∈ pts, ∃ k : Fin ρ.K, ∃ p ∈ picksOf g act G s.kept.book c e k, y = (k.val, p.point)
structure Live (s : State ρ W) : Prop where
  good : s.kept.Good
  tidy : Tidy s
  sound : ∀ G ∈ s.base.group, Sound g act named G s
end Rime.Mldsa87.Share
