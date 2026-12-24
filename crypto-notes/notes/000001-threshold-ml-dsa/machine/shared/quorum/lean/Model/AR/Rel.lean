import Model.AR.RelC
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1}

section
variable (c : Cx) (cur : Option (RProc K)) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K)
def Known (P : RProc K) (m : Inner) (hs : List Nat) (ρ : Rec K) : Prop :=
  Reg c s x σ (x.1.name P.sk) P m hs ρ ∨ (cur = some P ∧ Sent c s x P m hs ρ ∧ Anc σ P)

def LinkSrc : Prop := ∀ e ∈ x.1.link, ∀ a, a = e.1 ∨ a = e.2.1 → ∃ d ∈ x.1.pend, isFail d.sk = true ∧ d.sk ∈ x.1.names ∧ a ∈ d.hs
theorem LinkSrc.grow {x y : SB K} (h : LinkSrc x) (g : Grow x y) (e : y.1.link = x.1.link) : LinkSrc y := fun u hu a ha =>
  let ⟨d, h1, h2, h3, h4⟩ := h u (e ▸ hu) a ha
  ⟨d, g.pend d h1, h2, by obtain ⟨l, q⟩ := g.names; rw [q]; exact List.mem_append_left _ h3, h4⟩
structure InvS : Prop where
  same : Same x z
  sound : Sound x
  rids : σ.w.rids = s.rids
  stat : ∀ Q ∈ s.procs, ¬ Corrupted c.U Q.p → Static c s x Q
  two : ∀ Q ∈ σ.two, ∃ P u ρ, Core c s x P u ρ ∧ P.round = 2 ∧ Q = { eraseP P with sk := Q.sk }
  recs : ∀ n ρ, look σ.recs n = some ρ → (∃ P m hs, Reg c s x σ n P m hs ρ) ∨ (Gone x n ∧ Corrupted c.U ρ.P.p)
  vk : ∀ th i ids l, .vk th i false ids l ∈ x.1.names → (look σ.recs (.vk th i false ids l)).isSome
  true_msg : ∀ n m, look σ.msgs n = some m → (∃ P hs ρ, Reg c s x σ n P m hs ρ) ∨ Gone x n
  pend : ((x.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup ∧ ∀ e ∈ x.1.pend, isPh e.sk = false → (Gone x e.sk ∧ ∀ a ∈ e.hs, Hot x a) ∨
    if isFail e.sk then e.m = ({}, []) ∧ ∃ Q rid ids l, Two σ Q rid ∧ e.sk = .vk rid Q.i true ids l ∧ e.hs = secretsOf x.1 Q
    else ∃ P hs ρ, Reg c s x σ e.sk P e.m hs ρ ∧ e.hs = hs.map x.1.name
  waits : ∀ n P m hs ρ, Reg c s x σ n P m hs ρ → look x.1.opened n = none → cur ≠ some P → ∃ e ∈ x.1.pend, e.sk = n
  line : ∀ rid r th, look σ.line (rid, r) = some th ↔
    ∃ P m ρ, Open c s x σ P m ρ ∧ ρ.x ≠ none ∧ ρ.rid = rid ∧ P.round = r ∧ P.th = th
  vtag : ∀ k i j th v, look x.1.priv (k, .vtag i j th false) = some v → Hot x k ∨ ∃ P m hs ρ, Known c cur s x σ P m hs ρ ∧
    P.i = i ∧ P.th = th ∧ j ∈ peers c.U P.hd P.i P.round ∧ x.1.name (P.pk j) = k
  ftag : ∀ k i j y v, look x.1.priv (k, .vtag i j y true) = some v → Hot x k ∨ ∃ Q, Two σ Q y ∧ Q.i = i ∧ Q.hd.kind = .batch ∧ j ∈ others c.U Q ∧
    x.1.name (Q.pk j) = k ∧ .failed Q.hd y i ∈ s.log
  echo : ∀ k nm i j th v u, look x.1.priv (k, .echo nm i j th v) = some u → Hot x k ∨
    (∃ P m hs ρ, Known c cur s x σ P m hs ρ ∧ P.i = i ∧ P.th = th ∧ (nm, j) ∈ ρ.tl ∧ v = tval (P.at c.U).f nm m.1.ent j ∧
      x.1.name (P.pk j) = k ∧ (P.round = 3 → (k, .echo nm i j th v) ∈ σ.shown)) ∨ Aside c s x σ k nm i j th v
  shown : ∀ k ∈ σ.shown, (valAt x.1 k.1 k.2).isSome
  logged : ∀ P m ρ, Open c s x σ P m ρ → ∀ e ∈ ρ.tl,
    (x.1.name (P.pk e.2), .echo e.1 P.i e.2 P.th (tval (P.at c.U).f e.1 m.1.ent e.2)) ∈ σ.shown ∧
    (ρ.x ≠ none → ρ.rid ∉ σ.burnt → Logged z (σ.num ρ.rid) e.1 P.i e.2 (csOf P) (tval (P.at c.U).f e.1 m.1.ent e.2))
  fvk : ∀ y i ids l, .vk y i true ids l ∈ x.1.names →
    (Gone x (.vk y i true ids l) ∧ ∃ hd name nl, Hs x (.rid hd name nl) y ∧ (c.U.par hd).C i = true) ∨ ∃ Q sk, Two σ Q y ∧ Q.i = i ∧ Q.hd.kind = .batch ∧
    SealedAt x Q y true (others c.U Q) sk ∧ x.1.name sk = .vk y i true ids l ∧ look σ.frecs (.vk y i true ids l) = some (y, Q.hd) ∧
    .failed Q.hd y i ∈ s.log
  burnt : ∀ rid ∈ σ.burnt, ∃ Q, look σ.line (rid, (c.U.par Q.hd).k + 8) = none ∧ Two σ Q rid ∧ Q.hd.kind = .batch ∧
    ∀ i ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places, .failed Q.hd rid i ∈ s.log ∧ ∃ Q', Two σ Q' rid ∧ Q'.i = i
  link : ∀ e ∈ x.1.link, (Under x e.1 ∧ Under x e.2.1 ∧ ∃ k k' t t' i i' a, e.1 = .der k (.seed t i a) ∧ e.2.1 = .der k' (.seed t' i' a)) ∨
    ∃ (Q Q' : RProc K) (rid : Y) (n a a' : Nat), Two σ Q rid ∧ Two σ Q' rid ∧ Q.i = Q'.i ∧ Q.seeds[n]? = some a ∧
    Q'.seeds[n]? = some a' ∧ e.1 = x.1.name a ∧ e.2.1 = x.1.name a'
  expo : ∀ n, (look x.1.opened n).isSome → Hot x n ∨ (n.opens = some .run → ∃ rid ∈ σ.burnt, ∃ k l h, n = .der k (.run rid l h)) ∧
    (n.opens = some .seed → ∃ (Q : RProc K) (rid : Y) (a d : Nat), Two σ Q rid ∧ Q.seeds[a]? = some d ∧ x.1.name d = n ∧
      (rid ∈ σ.burnt ∨ Aud c s x σ rid Q.i a))
  src : LinkSrc x
  felt : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q
  ps : PS c s x σ

structure InvG : Prop where
  alts : σ.alts.length ≤ 255 * (s.procs.countP (·.rid.isSome)) ∧ (∀ e ∈ σ.alts, isVal e.2 = true ∨ ∃ Q j, Two σ Q e.1 ∧ e.2 = x.1.name (Q.pk j) ∧
      j ∈ keyPlaces (c.U.par Q.hd) Q.i ∧ (c.U.par Q.hd).C j = false) ∧
    ∀ Q rid, Two σ Q rid → ∀ j ∈ others c.U Q, (c.U.par Q.hd).C j = false →
      ((rid, x.1.name (Q.pk j)) ∈ σ.alts ↔ j ∈ keyPlaces (c.U.par Q.hd) Q.i ∧ ¬ TrueKey c.U x Q rid j)
  eng : ∀ Q rid, Two σ Q rid → RunAt c s σ z rid Q.hd Q.name ∧ ∃ ω p t, z.w.2.2.2[σ.num rid]? = some (some (c.U.par Q.hd, ω, p, t)) ∧
    (∀ y, Reads Q.i (kix σ.alts x.1 Q) y → y.2.2.1 ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places →
      y.2.2.2 ∈ (c.U.par Q.hd).hon (c.U.par Q.hd).places → y.2.2.1 ≠ y.2.2.2 → p.s y = true) ∧
    ∀ e ∈ planS c.U σ.alts x.1 Q rid, e.1 ∈ z.used ∧ ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω v ∧ look σ.rest e.1 = some (blank e.2 v)
  pins : ∀ rid ∈ s.rids, ∀ R ω p t, z.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) →
    (∀ y, p.s y = true → y.2.2.1 ∈ R.hon R.places → y.2.2.2 ∈ R.hon R.places → y.2.2.1 ≠ y.2.2.2 →
      ∃ Q, Two σ Q rid ∧ Reads Q.i (kix σ.alts x.1 Q) y) ∧
    ∀ i, (t.join i ≠ none ↔ (look σ.hs (rid, i)).isSome) ∧ (t.join i = none → R.C i = false → p.b i = false ∧ t.tr i = [] ∧ t.dead i = false)
  blk : ∀ rid i l, look σ.blk (rid, i) = some l → (∃ P m ρ, Open c s x σ P m ρ ∧ ρ.rid = rid ∧ P.i = i ∧ P.round = 3 ∧ l = planB x.1 ρ) ∧
    ∀ R ω p t, z.w.2.2.2[σ.num rid]? = some (some (R, ω, p, t)) → ∀ e ∈ l, e.1 ∈ z.used ∧ p.b i = true ∧
      ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω v ∧ look σ.rest e.1 = some (blank e.2 v)
  blk_of : ∀ P m ρ, Open c s x σ P m ρ → P.round = 3 → ρ.rid ∉ σ.burnt → look σ.blk (ρ.rid, P.i) = some (planB x.1 ρ)
  wides : ∀ P m ρ, Open c s x σ P m ρ → ρ.seed ≠ none → ∀ e ∈ planB x.1 ρ, e.1 ∈ z.used ∧
    ∀ R ω p t, z.w.2.2.2[σ.num ρ.rid]? = some (some (R, ω, p, t)) → p.b P.i = true ∧
      ∃ v, look z.Γ e.1 = some v ∧ Has e.2 ω v ∧ look σ.rest e.1 = some (blank e.2 v)
  used : ∀ k ∈ z.used, (k ∈ z.known ∧ (Hot x k.1 ∨ ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk,
    (c.U.par Q.hd).C (far Q.i e) = true ∧ k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2))) ∨ (∃ Q rid, Two σ Q rid ∧ k ∈ (planS c.U σ.alts x.1 Q rid).map (·.1)) ∨
    (∃ e l, look σ.blk e = some l ∧ k ∈ l.map (·.1)) ∨ ∃ P m ρ, Open c s x σ P m ρ ∧ ρ.seed ≠ none ∧ k ∈ (planB x.1 ρ).map (·.1)
  known : ∀ k ∈ z.known, k ∈ z.used ∨ ((look x.1.opened k.1).isSome ∨ Hot x k.1) ∨ (∃ rid ∈ σ.burnt, OfRun k rid) ∨
    ∃ Q rid m, Two σ Q rid ∧ ∃ e ∈ fcalls (c.U.par Q.hd) Q.i Q.pk Q.rk, (c.U.par Q.hd).C (far Q.i e) = true ∧
      k = (x.1.name e.1, fcall rid m e.2.1 e.2.2.1 e.2.2.2)
  taught : (∀ rid ∈ σ.burnt, ∀ k ∈ z.used, OfRun k rid → k ∈ z.known) ∧
    ∀ rid i a l, Aud c s x σ rid i a → look σ.blk (rid, i) = some l → ∀ e ∈ l, e.2 = .b i (Fin.ofNat 64 a) → e.1 ∈ z.known

structure InvI : Prop where
  ridok : ∀ rid ∈ s.rids, ∃ hd name nl ω p t, Hs x (.rid hd name nl) rid ∧ RunAt c s σ z rid hd name ∧
    z.w.2.2.2[σ.num rid]? = some (some (c.U.par hd, ω, p, t))
  hs : ∀ rid i h, look σ.hs (rid, i) = some h → ∃ Q P', Two σ Q rid ∧ Q.i = i ∧ z.w.1.procs[h]? = some P' ∧ Alike c σ rid Q P' ∧
    (rid ∈ σ.burnt ∨ ∃ P m ρ, Open c s x σ P m ρ ∧ ρ.x ≠ none ∧ ρ.rid = rid ∧ P.i = i)
  iproc : ∀ (h : Nat) P', z.w.1.procs[h]? = some P' → (∃ n ns r, P'.run = some (n, ns) ∧ z.w.1.runs[n]? = some r ∧ ((wide c.U c.cap).par r.hd).C P'.i = true) ∨
    ∃ rid, look σ.hs (rid, P'.i) = some h
  top : ∀ P m ρ, Top c s x σ P m ρ → ρ.rid ∉ σ.burnt →
    (look σ.hs (ρ.rid, P.i)).isSome ∧ ∃ P', z.w.1.procs[σ.proc ρ.rid P.i]? = some P' ∧ Cur c s x σ z P ρ.rid P'
  fin : ∀ rid i, (rid, i) ∈ σ.fin → rid ∉ σ.burnt ∧ ∃ P m ρ, Top c s x σ P m ρ ∧ ρ.rid = rid ∧ P.i = i ∧ P.round = lastRound (c.U.par P.hd) ∧
    (c.U.par P.hd).keeps i
  marked : ∀ rid i, (rid, i) ∈ σ.marked → (rid, i) ∈ σ.fin ∧ ∀ Q, Two σ Q rid → Q.i = i → z.w.1.mark (partyI c σ rid Q) = true
  runs : z.w.1.runs.length = s.rids.length ∧ z.w.2.2.2.length = c.cap.run ∧ z.w.2.1.kinds = z.w.1.runs.map (·.hd.kind) ∧
    s.rids.Nodup ∧ s.rids.length ≤ c.cap.run
  unused : ∀ n : Nat, s.rids.length ≤ n → n < c.cap.run → z.w.2.2.2[n]? = some none
  kgs : z.w.1.kgs.Nodup ∧ s.kgs.Nodup ∧ s.kgs.length ≤ c.cap.kg ∧ ∀ n ∈ z.w.1.kgs, ∃ rid ∈ s.kgs, rid ∈ s.rids ∧ n = σ.num rid
  bats : z.w.1.bats.Nodup ∧ s.bats.Nodup ∧ s.blocks ≤ c.cap.blk ∧ (∀ rid ∈ s.bats, rid ∈ s.rids) ∧ ∃ kOf : Nat → Nat,
    s.blocks = (s.bats.map fun rid => kOf (σ.num rid)).sum ∧ z.w.1.blocks = (z.w.1.bats.map kOf).sum ∧
    (∀ rid (r : Rid), rid ∈ s.bats → z.w.1.runs[σ.num rid]? = some r → kOf (σ.num rid) = r.hd.K / 4) ∧ ∀ n ∈ z.w.1.bats, ∃ rid ∈ s.bats, n = σ.num rid
  names : ∀ y t n, look σ.names y = some (t, n) → NameAt c s x σ z y t n
  disk : ∀ p, ∀ d ∈ s.disk p, (Corrupted c.U p ∧ DiskWas c σ z p d) ∨ DiskOk c s x σ z p d
  idisk : ∀ p d', z.w.1.disk p = some d' → Corrupted (wide c.U c.cap) p ∨ d'.link = (fun _ => true) ∧ (∃ h o n l, d'.name = .at h d'.old n l ∧ o = d'.old) ∧
    ∃ Q rid, Two σ Q rid ∧ (rid, Q.i) ∈ σ.fin ∧ Q.hd.kind ≠ .batch ∧ p = partyI c σ rid Q
  marks : ∀ p y, (p, y) ∈ s.marks → (∃ d ∈ s.disk p, d.name = y) ∧ z.w.1.mark (code c.cap p.1 (idxOf σ.names (some y)), p.2) = true
  quiet : z.w.1.okRun = []
  appr : ∀ a ∈ s.appr, a.2.M.head? ≠ some 255
  said : Heard c s x σ z
  wrote : ∀ hd p k, .wrote hd p k ∈ s.log → ∃ (n : Nat) (r : Rid) (p' : Party), z.w.1.runs[n]? = some r ∧ r.hd.kind = hd.kind ∧
    .wrote n p' k ∈ z.w.1.log

structure Inv0 : Prop extends InvS c cur s x σ z, InvG c s x σ z, InvI c s x σ z
structure Inv : Prop extends Inv0 c cur s x σ z where
  msgs : ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look x.1.opened (.vk th i false ids l)).isSome
  burns : ∀ y i ids l, (look x.1.opened (.vk y i true ids l)).isSome → y ∈ σ.burnt ∨ Gone x (.vk y i true ids l)
  warm : Warm x

structure PInv (P : RProc K) : Prop where
  static : Static c s x P
  idle : P.rid = none → P.dead = false → Idle P
  live : ∀ rid, P.rid = some rid → P.dead = false → P.t.dead P.i = false → ∃ P₀ u ρ, Core c s x P₀ u ρ ∧ ρ.rid = rid ∧ Anc σ P₀ ∧
    (P₀.round = 2 ∨ ∃ m hs, Sent c s x P₀ m hs ρ ∧ Sealed c.U x P₀ ∧ (look σ.recs (x.1.name P₀.sk)).isSome) ∧
    (P = P₀ ∨ (Ready c s x σ P₀ P rid ∧ ((∀ a ∈ P.unused, Had c σ P.hd (csOf P₀) rid a) ∧ PskOk c x P) ∧
      ∀ k, P.hd.kh = some k → ∀ φ ∈ P.phases, PhReal c s x σ P rid k (csOf P) φ))
  dead_t : P.t.dead P.i = true → P.cs = none
end

structure RInv (c : Cx) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) : Prop where
  inv : Inv c none s x σ z
  shadow : σ.w = erase s
  procs : ∀ P ∈ s.procs, ¬ Corrupted c.U P.p → PInv c s x σ P
  len : s.procs.length ≤ c.np
def Rel (c : Cx) (r : RAns K × RWorld K) (x : SB K) (r' : RAns K × Sh K) (z : RW K) : Prop := r'.1 = r.1 ∧ RInv c r.2 x r'.2 z
def Keeps (c : Cx) (q : RCmd K) : Prop := ∀ s x σ z, RInv c s x σ z → Cool x → (∀ p, AX.partySlot s q = some p → ¬ Corrupted c.U p) →
  Tri c (Lost c.U) (rstep c.U c.cap c.E c.np c.named s q) (sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q) x z (Rel c)

end E2E.AR
