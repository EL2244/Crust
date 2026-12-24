import Model.AR.SimX
import Model.AR.Face
/-! The steps that adaptive corruption adds. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO E2E.AX
variable {K : Kem1}

theorem mem_firsts {Z : Type} {l : Table (KN K) Z} {r : KN K × Z} : r ∈ firsts l ↔ look l r.1 = some r.2 := by
  have m : ∀ {u : Table (KN K) Z}, look u r.1 = some r.2 → r ∈ u := fun {u} h => by
    induction u with
    | nil => cases h
    | cons e u ih =>
      obtain ⟨a, b⟩ := e
      simp only [look] at h; split at h
      · rename_i q; cases h; cases q; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  refine List.mem_filterMap.trans ⟨fun ⟨e, _, q⟩ => ?_, fun h => ⟨r, m h, by rw [h]; rfl⟩⟩
  obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 q; exact a
noncomputable def Cx.add (c : Cx) (p : Party) : Cx := { c with U := c.U.add p }
noncomputable def Cx.kx (c : Cx) (K : Kem1) := AR.kx (K := K) (RO.early (boxI c.cd true)) c.nk c.cm
noncomputable def Cx.sa (c : Cx) (K : Kem1) := ksA (K := K) (RO.early (boxI c.cd true)) c.nk c.cm
/-- The lazy runs at a corruption. -/
def Pin.add (p : Pin) (i : Id) : Pin := ⟨fun y => p.s y || decide (y.2.2.1 = i ∨ y.2.2.2 = i), fun j => p.b j || decide (j = i)⟩
noncomputable def expoL (i : Id) : LSt → Dist (Om × LSt)
  | some (R, ω, p, t) => (unifT Om).map fun c => let v := p.merge ω c; (AD.shows R i v, some (R.addC i, v, p.add i, AD.release R.C v t i))
  | none => .zero
noncomputable def expoAll : List (Nat × Id) → List LSt → Dist (List Om × List LSt)
  | [], es => .pure ([], es)
  | a :: l, es => match es[a.1]? with
    | some e => (expoL a.2 e).bind fun r => (expoAll l (es.set a.1 r.2)).map fun u => (r.1 :: u.1, u.2)
    | none => .zero
noncomputable def corI (U : Setup) (cap : Caps) (p : Party) (w : IW) : Dist (Shown × IW) :=
  let W := wide U cap; let D := fun n => n / (cap.run + 1) = p.1
  let pl := AL.placesOf W D p.2 w.1; let ps := AL.writers W D p.2 w.1
  (expoAll pl w.2.2.2).map fun r => ((pl.zip r.1, ps.zip (ps.map w.2.1.disk)), AL.killed W D p.2 w.1, w.2.1, w.2.2.1, r.2)
noncomputable def implGA (cap : Caps) (E : Env) (s : Setup × RS K) : SQA K → GP K (SAA K × (Setup × RS K))
  | .q x => (implG s.1 cap E s.2 x).map fun r => (.a r.1, s.1, r.2)
  | .cor p => .coin (corI s.1 cap p s.2.2.2) fun r => .ret (.opened r.1, s.1.add p, s.2.1, s.2.2.1, r.2)

def Pinned (p : Pin) : Sl → Prop | .p k l a b => p.s (k, l, a, b) = true | .q k l a b => p.s (k, l, a, b) = true | .b j _ => p.b j = true
/-- What corruptions do to one run. -/
structure Exp (R R' : Par) (ω ω' : Om) (p p' : Pin) (t t' : RunSt) : Prop where
  s : ∀ y, (p.s y = true → p'.s y = true) ∧ (p'.s y = true → R'.C y.2.2.1 = false → R'.C y.2.2.2 = false → p.s y = true)
  b : ∀ j, R'.C j = false → p'.b j = p.b j
  has : ∀ e v, Pinned p e → Has e ω v → Has e ω' v
  out : ∀ j, R'.C j = true → R.C j = false → t'.join j = none
  old : ∀ j, t.join j = none → t'.join j = none
  tags : ∀ g ∈ t.tags, R'.C g.i = false → g ∈ t'.tags
  stay : ∀ j, R'.C j = false → t'.tr j = t.tr j ∧ t'.dead j = t.dead j ∧ (t'.join j = none ↔ t.join j = none) ∧
    ∀ J, t.join j = some J → J.link = (fun _ => true) → (∀ y, Reads j (fun _ => .inl ()) y → p.s y = true) → ∃ J', t'.join j = some J' ∧
      J'.link = J.link ∧ J'.key = J.key ∧ (view R'.C ω' j J').s = (view R.C ω j J).s ∧ (p.b j = true → (view R'.C ω' j J').blk = (view R.C ω j J).blk)
/-- The ideal world w' and the answer o after p is corrupted. -/
structure CorOut (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (σ : Sh K) (w : IW) (o : Shown) (w' : IW) : Prop where
  world : w'.1 = AL.killed (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 w.1
  rest : w'.2.1 = w.2.1 ∧ w'.2.2.1 = w.2.2.1 ∧ w'.2.2.2.length = w.2.2.2.length ∧ ∀ n : Nat, s.rids.length ≤ n → w'.2.2.2[n]? = w.2.2.2[n]?
  eng : ∀ rid hd name nl ω q t, Hs x (.rid hd name nl) rid → rid ∈ s.rids → w.2.2.2[σ.num rid]? = some (some (c.U.par hd, ω, q, t)) →
    (∃ ω' q' t', w'.2.2.2[σ.num rid]? = some (some ((c.U.add p).par hd, ω', q', t')) ∧ Exp (c.U.par hd) ((c.U.add p).par hd) ω ω' q q' t t') ∧
    ∀ e v j, Pinned q e → Has e ω v → (∀ a ∈ e.ends, a ∈ (c.U.par hd).hon (c.U.par hd).places) → j ∈ e.ends → partyAt hd j = p →
      (c.U.par hd).Ok → (hd.kind = .reshare → hd.desc ≠ hd.newDesc) → Has e ((look o.1 (σ.num rid, j)).getD zeroOm) v
  disk : ∀ d ∈ s.disk p, look o.2 (holderOf c.cap σ p (some d.name)) = some d.share
/-- The simulator has entered what was shown: v is z but for the ideal world, known and the messages under sums. -/
structure CutOut (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (σ : Sh K) (z : RW K) (ms : List (KN K × Inner)) (v : RW K) : Prop where
  same : Same x v
  zz : v.used = z.used ∧ v.Γ = z.Γ
  known : (∀ k ∈ z.known, k ∈ v.known) ∧ (∀ e ∈ plansOf c.U σ x.1 p, e.2.1 ∈ v.known) ∧ ∀ k ∈ v.known, k ∈ z.known ∨ k ∈ z.used ∨
    (look x.1.opened k.1).isSome ∨ ∃ P u ρ, Core c s x P u ρ ∧ P.p = p ∧
      ((∃ e ∈ fcalls (c.U.par P.hd) P.i P.pk P.rk, k.1 = x.1.name e.1) ∨ ∃ e ∈ blocksOf x.1 ρ, k = e.1)
  msgs : ∀ n, (look ms n).isSome ↔ look σ.msgs n = none ∧ ∃ ρ, look σ.recs n = some ρ ∧ ρ.P.p = p
  patched : ∀ n, look x.1.opened n = none → (∃ ρ, look σ.recs n = some ρ ∧ ρ.P.p = p) ∨ (∃ ρ, look σ.precs n = some ρ ∧ ρ.P.p = p) →
    x.1.pend.filter (·.sk = n) = v.x.1.pend.filter (·.sk = n)
/-- The store after keys have opened and labels were given. -/
structure CorruptionOut (p : Party) (x y : SB K) : Prop where
  eq : y = setL x { x.2.L with n := { x.2.L.n with corrupted := y.2.L.n.corrupted, opn := y.2.L.n.opn, lab := y.2.L.n.lab }, t := y.2.L.t }
  sound : Sound y
  corrupted : (∀ q ∈ x.2.L.n.corrupted, q ∈ y.2.L.n.corrupted) ∧ (∀ q ∈ y.2.L.n.corrupted, q ∈ x.2.L.n.corrupted ∨ q = p) ∧ ((x.2.keys p).isSome → p ∈ y.2.L.n.corrupted)
  opn : ∀ m, (look x.2.L.n.opn m).isSome → (look y.2.L.n.opn m).isSome
  all : (x.2.keys p).isSome → ∀ k i j q ct m, look x.1.encs (k, i, j, .inl q) = some (ct, .base m) → q = p ∨ AK.Under p k.1 →
    (look y.2.L.n.opn m).isSome
  recv : (x.2.keys p).isSome → ∀ ct m, (p, ct, .base m) ∈ x.1.made → (look y.2.L.n.opn m).isSome
/-- The relation while tags are still to be sent. -/
structure Mid (c : Cx) (s : RWorld K) (y : SB K) (σ : Sh K) (v : RW K) : Prop where
  inv : Inv0 c none s y σ v
  shadow : σ.w = erase s
  procs : ∀ P ∈ s.procs, ¬ Corrupted c.U P.p → PInv c s y σ P
  len : s.procs.length ≤ c.np
  msgs : ∀ th i ids l, (look σ.msgs (.vk th i false ids l)).isSome ↔ (look y.1.opened (.vk th i false ids l)).isSome ∨
    (.vk th i false ids l ∈ y.1.names ∧ Gone y (.vk th i false ids l))
  burns : ∀ r i ids l, (look y.1.opened (.vk r i true ids l)).isSome → r ∈ σ.burnt ∨ Gone y (.vk r i true ids l)
  patched : ∀ n, Gone y n → look y.1.opened n = none → y.1.pend.filter (·.sk = n) = v.x.1.pend.filter (·.sk = n)
  away : ∀ n P m hs ρ P₀ r sum rc, Reg c s y σ n P m hs ρ → P.hd.kind = .batch → P.round = (c.U.par P.hd).k + 9 →
    Got c y P₀ r sum rc P.th → WarmAt y P₀.th false
  /-- a sum of a corrupted place shares hash, place and kind with no sum of an honest place -/
  apart : ∀ th i w ids l ids' l', .vk th i w ids l ∈ y.1.names → .vk th i w ids' l' ∈ y.1.names → Gone y (.vk th i w ids l) →
    look y.1.opened (.vk th i w ids l) = none → Gone y (.vk th i w ids' l')
/-- Facts that each step keeps on the left alone. -/
structure Lite (a : ZA K) (x : SB K) (t : Nat) : Prop where
  cool : Cool x
  lt : (∀ h n, look x.2.L.mk' h = some n → h < x.1.names.length) ∧ ∀ e ∈ x.2.L.cold, (look x.2.L.mk' e.x.2).isSome
  fuel : x.2.L.cold.length ≤ t
  met : ∀ q, q ∈ a.met ↔ (x.2.keys q).isSome
  eks : ∀ q, ¬ Cor a.U q ∨ q ∈ a.gone → a.s.eks q = none
  proc : ∀ P ∈ a.s.procs, P.p ∈ a.met ∧ (a.U.par P.hd).places.Nodup

def StCor (K : Kem1) : Prop := ∀ (c : Cx) p (s : RWorld K) x σ z, RInv c s x σ z → c.U.Can p →
  (corI c.U c.cap p z.w).mass = 1 ∧ ∀ r, (corI c.U c.cap p z.w).Supp r → CorOut c p s x σ z.w r.1 r.2
def StCut (K : Kem1) : Prop := ∀ (c : Cx) p (s : RWorld K) x σ z o w, RInv c s x σ z → c.U.Can p → CorOut c p s x σ z.w o w →
  Tri (c.add p) No (.ret ()) (sCut c.U c.cap c.E σ o p) x { z with w := w } fun _ y σ' v =>
    y = x ∧ v.w = w ∧ ∃ ms, σ' = purge (c.U.add p) σ x.1 p ms ∧ CutOut c p s x σ z ms v
def StCorruption0 (K : Kem1) : Prop := ∀ (c : Cx) p (x : SB K) z, Same x z → Sound x → (x.2.keys p).isSome →
  TriD c No (((AK.corruption0 x.2.L p).run (c.kx K) x).map fun r => (r.1.1, setL r.2 r.1.2)) (onX c.cd c.nk c.cm (AK.corruption0 · p)) z
    fun a y b v => b = a ∧ CorruptionOut p x y ∧ v = { z with x := setL z.x y.2.L }
def StAfter (K : Kem1) : Prop := ∀ (c : Cx) p (s : RWorld K) x σ z o ms v y, RInv c s x σ z → Cool x → c.U.Can p → s.eks p = none →
  CorOut c p s x σ z.w o v.w → CutOut c p s x σ z ms v → CorruptionOut p x y →
  Mid (c.add p) s y (purge (c.U.add p) σ x.1 p ms) { v with x := setL v.x y.2.L }
def StLoop (K : Kem1) : Prop := ∀ (c : Cx) (s : RWorld K) y σ v, Mid c s y σ v →
  Tri c (fun _ _ => Doom c.U s) (each (fun e : AK.Await => getBig e.call) y.2.L.due) (sends c.cd c.U c.cap c.nk c.cm y.2.L y.2.L.due σ) y v
    fun _ u σ' v' => u.2.L = y.2.L ∧ RInv c s (setL u y.2.L.sent) σ' { v' with x := setL v'.x y.2.L.sent }
def StAdv (K : Kem1) : Prop := ∀ (c : Cx) q (s : RWorld K) x σ z, RInv c s x σ z → Cool x →
  TriD c No (c.sa K x (.adv q)) (onX c.cd c.nk c.cm (AK.boxL · (.adv q))) z fun a y b v => b = a ∧ RInv c s y σ v
def StTask (K : Kem1) : Prop := ∀ (c : Cx) l p hd name per seed (s : RWorld K) x σ z, RInv c s x σ z → ¬ Corrupted c.U p →
  Tri c (Lost c.U) (rstep (c.U.less l) c.cap c.E c.np c.named s (.task p hd name per seed))
    (sstep0 c.cd (c.U.less l) c.cap c.E c.np c.nk c.cm c.named σ (.task p hd name per seed)) x z (Rel c)
def StLite (K : Kem1) : Prop := ∀ (c : Cx) (a : ZA K) x t q, Lite a x t →
  ∀ r, ((rctrlA c.cap c.E c.np c.named a (.c q)).run (c.sa K) x).Supp r →
    Lite r.1.2 r.2 (t + 255 * q.isMsg) ∧ (r.2 = x → Lite r.1.2 r.2 t)

/-- The step keeps the relation, and a dispute is not answered by cut. -/
def Uncut (c : Cx) (q : RCmd K) : Prop := ∀ s x σ z, RInv c s x σ z → Cool x → (∀ p, partySlot s q = some p → ¬ Corrupted c.U p) →
  Tri c (Lost c.U) (rstep c.U c.cap c.E c.np c.named s q) (sstep0 c.cd c.U c.cap c.E c.np c.nk c.cm c.named σ q) x z
    fun a y b v => Rel c a y b v ∧ (q.isHear && a.1.isCut) = false
def Usual : RCmd K → Prop | .ro _ => False | .task .. => False | _ => True
structure AllSteps (K : Kem1) : Prop where
  keeps : ∀ (c : Cx) (q : RCmd K), Usual q → Keeps c q
  hear : ∀ (c : Cx) p name q, Uncut (K := K) c (.hear p name q)
  task : StTask K
  adv : StAdv K
  cor : StCor K
  cut : StCut K
  corruption0 : StCorruption0 K
  after : StAfter K
  loop : StLoop K
  lite : StLite K

end E2E.AR
