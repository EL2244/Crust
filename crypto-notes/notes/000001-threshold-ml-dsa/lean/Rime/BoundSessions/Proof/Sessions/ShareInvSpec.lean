import Rime.BoundSessions.Proof.Sessions.SharePlan
noncomputable section
namespace Rime.BoundSessions.Share
open Classical Finset Function Shared.Games Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n}
abbrev Table (ρ : Row) (W : World ρ.n) := (z : Low ρ W) → z.Ans
abbrev Masking (ρ : Row) (W : World ρ.n) :=
  Fin ρ.n → SignerSet (Gs ρ W) → Dig × Fin ρ.K → Dig → Vec 5 Fq → Kept ρ W → L ρ W (Vec 5 Fq × Kept ρ W)
def masked (μ : Masking ρ W) : Sim ρ W (Low.Ans (ρ := ρ) (W := W)) := { redrawn true with mask := μ }
theorem masked_inner : masked (ρ := ρ) (W := W) inner = redrawn true := rfl
theorem masked_summed : masked (ρ := ρ) (W := W) summed = flat := rfl
def Masking.Keeps (μ : Masking ρ W) : Prop := ∀ i S a lab v K, Leaves (fun r => r.2 = { K with sent := r.2.sent }) (μ i S a lab v K)

def steerAt (f : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (hidden : ℕ) (mu : Bytes) (w : Vec 6 Fq) : Option Pick :=
  let C := cells A hidden w; let ct (j : Fin 8) := take 48 (f (mu ++ w1Encode (C.w1 j)))
  (choose hidden t C fun j => sampleInBall (f (ct j))).map fun j => ⟨mu ++ w1Encode (C.w1 j), ct j, sampleInBall (f (ct j))⟩
def picksAt (f : Bytes → Out) (G : Group (Gs ρ W)) (c : Masked.Session ρ W) (pad : Wraps ρ) : Fin ρ.K → Option Pick :=
  fun k => steerAt f G.A G.key ρ.hidden c.mu (openSum ρ.t (c.sum k - pad k))
def muIn (f : Bytes → Out) (k : PK) (msg : Bytes) : Bytes := take 64 (f k.encode) ++ msg
variable (g : Table ρ W)
def Table.f : Bytes → Out := fun y => g (.f y)
def Table.value : Low ρ W → Dig | .s x => mark x (g (.s x)) | .f y => head (g (.f y)) | .tok n => g (.tok n) | _ => 0
def Grown (K K' : Kept ρ W) : Prop := ∃ l, K' = { K with log := l ++ K.log } ∧ ∀ e ∈ l, e.2 = g.value e.1
def Source (G : Group (Gs ρ W)) (K : Kept ρ W) (j : Fin ρ.n) (d : Dig) (pad : Wraps ρ) : Prop :=
  (∃ a c, (j, a, c) ∈ K.opened ∧ a.cm = d ∧ pad = a.sw - highs G.A a.x) ∨
  ∃ sd, (Low.s (.commit G.gid j sd), d) ∈ K.log ∧ pad = g (.pad G.gid j d)
structure Under (G : Group (Gs ρ W)) (s : State ρ W) : Prop where
  link : ∀ i l u a c, (s.links (i, l)).other = some ((u, a), c) → (Low.tok a.n, a.cm) ∈ s.kept.log ∧ a.n < commits s.base.log ∧
    (∀ i' l' u' a' c', (s.links (i', l')).other = some ((u', a'), c') → a'.n = a.n → (i', l') = (i, l)) ∧
    a.n ∉ s.kept.signed.map (·.2.1.n) ∧ (c = none → a.n ∉ s.kept.opened.map (·.2.1.n)) ∧ ∀ c' ∈ c, (i, a, c') ∈ s.kept.opened
  openedOnce : (s.kept.opened.map (·.2.1.n)).Nodup
  opened : ∀ i a c, (i, a, c) ∈ s.kept.opened → (Low.tok a.n, a.cm) ∈ s.kept.log ∧ a.n < commits s.base.log ∧ i ∈ c.S.1 ∧
    i ∉ W.C ∧ c.commits i = a.cm ∧ (Low.s (.session G.gid c.mu c.S (c.commits ·) c.sum (c.hds ·)), c.ssid) ∈ s.kept.log ∧
    ∃ msg, (i, .bind c.S c.ssid msg) ∈ s.base.log ∧ c.mu = take 64 (g.f (muIn g.f G.pk msg)) ∧
      (Low.f (muIn g.f G.pk msg), head (g.f (muIn g.f G.pk msg))) ∈ s.kept.log
  bind : ∀ i S ct msg, (i, .bind S ct msg) ∈ s.base.log →
    ∃ a c, (i, a, c) ∈ s.kept.opened ∧ c.S = S ∧ c.ssid = ct ∧ c.mu = take 64 (g.f (muIn g.f G.pk msg))
  cells : ∀ p v, s.kept.cells p = some v →
    ∃ i a c, (i, a, c) ∈ s.kept.opened ∧ p = ((G.gid, i), a.sd) ∧ v = (a.cm, a.sw - highs G.A a.x)
  signedOnce : (s.kept.signed.map (·.2.1.n)).Nodup
  signed : ∀ i a c o, (i, a, c, o) ∈ s.kept.signed → (i, a, c) ∈ s.kept.opened ∧ (∀ j ∉ c.S.1, o j = 0) ∧
    ∀ j ∈ c.S.1, Source g G s.kept j (c.commits j) (o j)
  give : ∀ i ct pts, (i, .answer ct pts) ∈ s.base.log → ∃ a c o, (i, a, c, o) ∈ s.kept.signed ∧ c.ssid = ct ∧
    ∀ y ∈ pts, ∃ k : Fin ρ.K, ∃ p ∈ picksAt g.f G c (∑ j, o j) k, y = (k.val, p.point)
structure Inv (s : State ρ W) : Prop where
  true : ∀ e ∈ s.kept.log, e.2 = g.value e.1
  few : commits s.base.log ≤ W.qC
  honest : ∀ i, (s.base.shares i).isSome → i ∉ W.C
  fresh : s.base.group = none → s.base.log = [] ∧ s.kept = .empty ∧ ∀ x, s.links x = ⟨none, none⟩
  named : ∀ G ∈ s.base.group, G.A = s.base.A ∧ G.rho = s.base.rho ∧ s.base.img = some G.img ∧
    (∀ i ∉ W.C, (s.base.shares i).isSome) ∧ Under g G s
end Rime.BoundSessions.Share
