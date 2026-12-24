import LedgerRules.SlotPrivacyNotions
import LedgerRules.FoldedEventReadback
import LedgerRules.LayoutPlansClosed
/-! Plain runs of the recursive design: names of the words that honest code shows, their values, and when they are shown. -/
namespace LedgerRules.Criterion.PlanWorlds.ReadBack
open LedgerRules.Own
open LedgerRules.PassiveSlot
open LedgerRules.ChainCircuits

variable {P : Par} {Hs : Hist} {Ok : OrdC} {accts : List Acct} {roles : List Role}
variable (p : KP P Hs accts roles)

variable (h : Nat)   -- horizon: events below h

abbrev fx : List Ev := p.x.map (foldE P p.x)
/-- a closed plan and the events behind it -/
structure PlanIs (r q : Nat) (pl : Plan Term) (ins : List (Acct × NRef)) (outs : List (Option Acct × Nat × Nat)) (pub : Int) (cap : Nat)
    (chg : Option Acct) (len : Nat) (ext : Ext) (hk ord : List Nat) : Prop where
  ev : (∃ tip o c h, .plan r q tip ins o pub c chg r len ext h 0 true ∈ p.x) ∧ .join r [] 0 ord true ∈ fx p ∧
    ∃ tip, .plan r q tip (ins.map fun y => (y.1, ren P p.x y.2)) outs pub cap chg r len ext hk 0 true ∈ fx p
  perm : ord.Perm (List.range (ins.length + outs.length)) ∧ (wired pl).length = ord.length ∧ 0 < ord.length
  hd : pl.q.hd = ⟨.ofNat ord.length, pl.q.hd.As, ofInt pub, P.branch, .ofNat ext.till, ext.coin, .num 0, (List.range len).map ((env p).memo (2 * r))⟩
  As : pl.q.hd.As.length = P.cells ord.length
  sp : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some i → (wired pl)[t]? = some (a, j) → i < ins.length →
    a.sp = true ∧ ∃ m, ins[i]? = some ((q, j), m) ∧ noteAt p.w m = some a.nt
  out : ∀ (t i : Nat) (a : Act Term) (j : Nat), ord[t]? = some (ins.length + i) → (wired pl)[t]? = some (a, j) → a.sp = false ∧
    (∀ i0, rn P p.x r i0 = i → noteAt p.w (.out r i0) = some a.nt) ∧
    ∃ y, outs[i]? = some y ∧ a.nt.v = .ofNat y.2.1 ∧ KeyIs p y.1 hk[i]? a.nt.pk
  none : ∀ i, outs.length ≤ rn P p.x r i → noteAt p.w (.out r i) = none
  chg : ∃ n, pl.q.chg (symOps p.lt) P = some n ∧ n.v = .ofNat cap ∧ KeyIs p chg hk[outs.length]? n.pk ∧ pl.q.hd.As.getLast? = some n.psi
  made : ∀ (y : Head Term) n, y.txid = pl.q.hd.m (symOps p.lt) P → pl.q.chg (symOps p.lt) P = some n →
    madeBy p.w y = (((wired pl).filter (!·.1.sp)).map (·.1.nt) ++ [atFee n y.fee] : List (Note Term))
/-- One world: plans, versions and entries in closed form. -/
structure Forms : Prop where
  len : p.x.length = p.ms.length ∧ p.w.view.length = p.ms.length
  plan : ∀ r q pl, Shut p r q pl → ∃ ins outs pub cap chg len ext hk ord, PlanIs p r q pl ins outs pub cap chg len ext hk ord
  one : ∀ e ∈ p.x, ∀ e' ∈ p.x, match e, e' with
    | .plan r .., .plan r' .. | .join r .., .join r' .. => r = r' → e = e'
    | .prove v r .., .prove v' r' .. => v = v' ∨ r = r' → e = e'
    | .prove v .., .offer v' _ => v ≠ v' | _, _ => True
  once : ∀ k k' v, Made p k v → Made p k' v → k = k'
  ver : ∀ k v r f an e, Ver p k v r f an e → ∃ y q pl n nd, p.w.pack? v = some y ∧ Shut p r q pl ∧ ChgOf p r n ∧ p.w.nodes[an]? = some nd ∧
    y.pack = [(⟨pl.q.hd, .ofNat e, (wired pl).map (pairOf p q e), .ofNat f, (atFee n f).cm (symOps p.lt)⟩, nd.chain.length, anchor p nd)] ∧
    y.rel = k + 1 ∧ e = P.x nd.chain.length ∧ f < 2 ^ 64 ∧ okd p y = true ∧
    Before p k an ∧ ∀ i ∈ y.oks, i = pl.q.hd.m (symOps p.lt) P
  agg : ∀ k v tip op args, Agg p k v tip op args → ∃ y ks nd l st, p.w.pack? v = some y ∧ args.mapM p.w.pack? = some ks ∧ p.w.nodes[tip]? = some nd ∧
    Before p k tip ∧ (∀ u ∈ args, ∃ k' < k, Made p k' u) ∧
    ChainCircuits.agg (symOps p.lt) P (arch (symOps p.lt) P (nrm P Hs) nd.chain) op (ks.map (·.pack)) = some (l, st) ∧
    y.pack = Doc.sortOn p.lt (kS (symOps p.lt) P) l ∧ y.oks = oksIn y.pack ((if op == .merge then ks else ks.take 1).flatMap (·.oks)) ∧
    y.rel = ((ks.find? fun x => dPack x.pack == dPack y.pack).map (·.rel)).getD (k + 1)
  /-- a pack that is shown was made before, by a prove, an offer or an aggregation -/
  pack : ∀ k j v y, PackAt p k j v → p.w.pack? v = some y → ∃ k' < k, Made p k' v
  kind : ∀ (k : Nat) (e : Ev) m, p.x[k]? = some e → p.ms[k]? = some m → match e with
    | .block _ _ _ _ _ false _ | .offer .. | .deliver .. | .absorb _ _ _ false => True
    | .plan .. => ∃ l, m.input = .ws l | _ => m.input = .nil
  ent : ∀ k e, p.x[k]? = some e → EntIs p (fun b s => k + 1 = p.x.length → s = owedD p b) k (ent p k) e
  free : ∀ y : Head Term, (∀ r q pl, Shut p r q pl → y.txid ≠ pl.q.hd.m (symOps p.lt) P) → madeBy p.w y = []
  hostile : ∀ n, (∃ r, ChgOf p r n ∨ ∃ t, OutAt p r t n) → ∀ f, hostileKey (env p) p.w (atFee n f) = (acct p n.pk).isNone ∧
    hostileKey (env p) p.w n = (acct p n.pk).isNone
  vis : ∀ h ν a, Shown p h ν → Val p ν a → ∃ k < h, a ∈ (PlanWorlds.ent p k).words

variable {p}
theorem Forms.oneX (F : Forms p) : ∀ e ∈ fx p, ∀ e' ∈ fx p, match e, e' with
    | .plan r .., .plan r' .. | .join r .., .join r' .. => r = r' → e = e'
    | .prove v r .., .prove v' r' .. => v = v' ∨ r = r' → e = e' | _, _ => True := fun e m e' m' => by
  obtain ⟨b, u, x⟩ := List.mem_map.1 m; obtain ⟨b', u', x'⟩ := List.mem_map.1 m'
  have o := F.one b u b' u'; have y := unfold_ev x; have y' := unfold_ev x'
  split
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := y; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := y'
    exact fun q => by rw [← x, ← x', o q]
  · obtain ⟨_, _, _, _, rfl⟩ := y; obtain ⟨_, _, _, _, rfl⟩ := y'; exact fun q => by rw [← x, ← x', o q]
  · cases y; cases y'; exact o
  · trivial
end LedgerRules.Criterion.PlanWorlds.ReadBack
