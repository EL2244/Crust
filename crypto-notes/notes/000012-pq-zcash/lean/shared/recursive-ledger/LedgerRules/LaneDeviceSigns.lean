import LedgerRules.BuiltLaneNode
import LedgerRules.LaneKeysPress
/-! The lane's device: it signs only messages of the section that it shows, so LaneSafe.auth binds them. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List LedgerRules.ChainCircuits.TransparentLane _root_.Lane
variable {net : Prim} {o : Ops W4} {P : ChainCircuits.Par} {d : Nat} {c : Cf W4 Bytes} {seed : Nat}
theorem mapM_back {α β} {f : α → Option β} {l r} (h : List.mapM f l = some r) : ∀ b ∈ r, ∃ a ∈ l, f a = some b := by
  induction l generalizing r with
  | nil => cases h; nofun
  | cons a l ih =>
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, e, r, g, rfl⟩ := h
    exact forall_mem_cons.2 ⟨⟨a, .head _, e⟩, fun x m => let ⟨y, p, q⟩ := ih g x m; ⟨y, .tail _ p, q⟩⟩
/-- who signs: seed, key label, public key, coins, the account's view of the lane -/
structure Sgn where
  (seed l pk : Nat)
  rnd : Bytes
  v : TransparentLane.View
variable (net o seed) in
def sgnOf (k : Card W4) (z : Text) (rnd : Bytes) : Sgn :=
  ⟨seed, lab net k.label z.less, z.keys.getD k.place 0, rnd, view net o z (k.view o (acctSeed net seed))⟩
variable (net) in
/-- the signer's call on message g -/
def sigOf (k : Sgn) (g : Nat) : Bytes := net.sign (sec net k.seed k.l 0) (sec net k.seed k.l 1) (Codec.toLE 32 k.pk) (lctx net) (Codec.toLE 32 g) k.rnd
variable (net c) in
/-- Screen s names every output of x but some at the account's own addresses, which it sums; each signature is the signer's call
    on the lane message of (x, m, vbal) under a leaf of the account. The leaf is the one shown. (Not stated: marks, the rule on timed leaves.) -/
def Signs (k : Sgn) (y : Nat) (x : Sec Bytes) (m : Option W4) (vbal : Int) (s : TransparentLane.Scr × List ((Nat × Nat) × Bytes)) : Prop :=
  (s.1.vin = x.vin ∧ (s.1.exp = x.exp ∧ x.exp ≠ 0 ∧ s.1.branch = c.branch y) ∧ s.1.memo = x.memo ∧ s.1.rest = x.vin + vbal - vO x.outs ∧ (0 ≤ s.1.rest ∧ s.1.leaf.length ≤ 1) ∧
    ∃ kp, (∀ q, kp q = true → k.v.own net q = true) ∧ s.1.kept = vO (x.outs.filter kp) ∧ s.1.named = x.outs.filter (!kp ·)) ∧
  ∀ e ∈ s.2, (e.1.1 = k.pk ∧ ∃ l ∈ k.v.leaves, e.1.2 = lw net l ∧ (l.th, l.abs) ∈ s.1.leaf) ∧
    ∃ t ∈ m, ∃ g, laneMsg c y x t vbal e.1.2 = some g ∧ e.2 = sigOf net k g
theorem devLane_signs {test k z y x v m cl ks rnd s} (h : devLane net o d c seed test k z y x v m cl ks rnd = some s) :
    Signs net c (sgnOf net o seed k z rnd) y x m v s := by
  simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, g, _, el, gs, e, rfl⟩ := h
  have g := (Option.ite_none_right_eq_some.1 g).1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  refine ⟨⟨rfl, ⟨rfl, bne_iff_ne.1 g.1.1, rfl⟩, rfl, rfl, ⟨by show 0 ≤ _ - _; omega,
    Nat.le_trans (length_filterMap_le ..) g.2⟩, _, fun _ t => (Bool.and_eq_true_iff.1 t).2, rfl, rfl⟩, forall_mem_map.2 fun u mu => ?_⟩
  obtain ⟨w, mw, q⟩ := mapM_back e u mu
  obtain ⟨t, mt, mw⟩ := mem_flatMap.1 mw
  obtain ⟨a, ma, rfl⟩ := mem_map.1 mw
  obtain ⟨j, p, rfl⟩ := Option.map_eq_some_iff.1 q
  refine ⟨⟨rfl, ?_⟩, t, Option.mem_toList.1 mt, j, p, rfl⟩
  obtain ⟨i, mi, b⟩ := mapM_back el a ma
  obtain ⟨_, n, b⟩ := Option.map_eq_some_iff.1 b; exact ⟨_, mem_of_getElem? n, b.symm, mem_filterMap.2 ⟨_, mi, by simp [n]⟩⟩
theorem devFree_signs {test k en z y x ks rnd s} (h : devFree net o P d c seed test k en z y x ks rnd = some s) :
    ∃ t ∈ text net o P d seed k en z, Signs net c (sgnOf net o seed k t rnd) y x (some (x.head c).1) 0 s :=
  let ⟨t, a, b⟩ := Option.bind_eq_some_iff.1 h; ⟨t, a, devLane_signs b⟩
/-- Lane authority with a log of screens (height, section, word signed on, vbal, output). An input leaves on a message msg
    of a leaf of its policy; every logged signature on msg was made on a screen of this txid and this effect. -/
theorem LaneSafe.logged {B Sh ls ch st} (h : LaneSafe o P c (c.lim B) Sh ls ch st) {Lg : List (Nat × Sec Bytes × W4 × Int × TransparentLane.Scr × List ((Nat × Nat) × Bytes))}
    {key : _ → Sgn}
    (lg : ∀ p ∈ Lg, Signs net c (key p) p.1 p.2.1 (some p.2.2.1) p.2.2.2.1 p.2.2.2.2 ∧ ((p.1, false, p.2.1), p.2.2.1, p.2.2.2.1) ∈ Sh ∧
      ∀ e ∈ p.2.2.2.2.2, ∀ mu ∈ hMu c.P (p.2.1.tx c p.1 p.2.2.1 p.2.2.2.1 0).eff, (tMsg, [mu, e.1.2]) ∈ B)
    {y x e} (my : y ∈ lblks o P ls ch) (mx : x ∈ (reads (c.lim B)).secs y) (fe : Fil (c.lim B).P e) (ie : e.id ∈ (reads (c.lim B)).ids x.1) :
    ∃ n mu f q, LeftBy c (c.lim B) (lblks o P ls ch) e.id x.2.1 n mu f q ∧
      ((q.tris.any fun u => !c.P.isLock u.alg) = true ∧
        ∀ pol rho t, polRoot (c.lim B).P pol = some rho → (c.lim B).P.h tO [rho, t] = some e.w → ∃ e' l lam msg, leafHash (c.lim B).P l = some lam ∧
          (c.lim B).P.h tMsg [mu, lam] = some msg ∧ _root_.Lane.Via (c.lim B).P pol n msg e' q l) ∧ ∀ p ∈ Lg, ∀ s ∈ p.2.2.2.2.2, ∃ g,
      laneMsg c p.1 p.2.1 p.2.2.1 p.2.2.2.1 s.1.2 = some g ∧ s.1.1 = (key p).pk ∧ s.2 = sigOf net (key p) g ∧ ∀ lam, (c.lim B).P.h tMsg [mu, lam] = some g →
        p.2.2.1 = x.2.1 ∧ (p.2.1.tx c p.1 p.2.2.1 p.2.2.2.1 0).eff = f.eff := by
  obtain ⟨n, mu, f, q, a, b, z⟩ := h.auth y my x mx e fe ie
  refine ⟨n, mu, f, q, a, z, fun p m s ms => ?_⟩
  obtain ⟨u, v, w⟩ := lg p m
  obtain ⟨i, _, ⟨⟩, g, k, l⟩ := u.2 s ms
  exact ⟨g, k, i.1, l, fun lam t => b lam g t _ v (gives_of k (w s ms))⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.LaneSafe.logged
