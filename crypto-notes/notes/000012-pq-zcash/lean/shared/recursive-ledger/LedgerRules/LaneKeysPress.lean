import LedgerRules.LaneMintRows
/-! The lane's Keys and Press. The device holds seed; the account's seed is acctSeed. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable (net : Prim) (o : Ops W4) (P : ChainCircuits.Par) (d : Nat) (c : Cf W4 Bytes) (seed : Nat)
def acctSeed : W4 := net.H 303 [.ofNat seed]
def lab (label : W4) (less : List Nat) : Nat := hN net 88 (label.toNat :: less)
/-- Export (a press), and LK of lzOk -/
def laneKey (_ label : W4) (less : List Nat) : Nat := pkOf net seed (lab net label less)
def Text.lz (z : Text) : W4 := if (z.less ++ z.keys).all (· < 2 ^ 256) then .ofNat (hN net 19 (z.less ++ z.keys)) else .z
def Text.wf (z : Text) : Bool := z.ver == 1 && (z.th' == 0) == (z.abs == 0) && z.abs < 2 ^ 32 && z.th' < z.th
/-- The reader for enrolN; Enrol prints z.less -/
def lzRead (KL : W4 → W4 × W4) (z : Text) (sd : W4) (R : Roster W4) : Bool := z.wf && lzOk o c KL (laneKey net seed) z sd R
/-- The pool admission: form, kinds, floor, then admit -/
def admitF (u : _root_.Lane.St Nat) (h : Option (LHead W4)) (x : Option (Sec Bytes)) (memo : List Bytes := []) : Option (_root_.Lane.St Nat) :=
  let b : Wire Bytes := ⟨[], x.toList, u.ht, 0, [], 0, 0⟩; let lb := wireM.enc (b, memo)
  if (c.dec lb).isSome && capB net.v0 b 0 lb.length then admit c u h x else none
def troot (t : Nat) : Nat → List Nat → Nat
  | f + 1, l@(_ :: _ :: _) => hN net t [troot t f (l.take ((l.length + 1) / 2)), troot t f (l.drop ((l.length + 1) / 2))] | _, l => l.headD 0
def tpath (t : Nat) : Nat → List Nat → Nat → List (Bool × Nat)
  | f + 1, l@(_ :: _ :: _), i => let m := (l.length + 1) / 2
      if i < m then (false, troot net t f (l.drop m)) :: tpath t f (l.take m) i else (true, troot net t f (l.take m)) :: tpath t f (l.drop m) (i - m)
  | _, _, _ => []
/-- what a host holds: from text and view root. The time-locked leaf has the same key root, the lower threshold th' and the height abs (th' = 0: none).
    Lane keys do not depend on the view root. With several keys ws ends in the view leaf, a hash of the view root under type 255, where the built lane verifies nothing;
    it binds the key root, and so each signed leaf word, to one account (lam_au). -/
structure View where
  (keys ws : List Nat)
  leaves : List (_root_.Lane.Leaf Nat)
  (rho kt : Nat)
def lw (l : _root_.Lane.Leaf Nat) : Nat := hN net 2 [l.th, l.kr, l.abs]
def view (z : Text) (vr : W4) : View := let r := (key o vr 7 0).toNat
  let ws := z.keys.map (hN net 4 [1, ·]) ++ if z.keys.length = 1 then [] else [hN net 4 [255, hN net 89 [r]]]; let kr := troot net 5 7 ws
  let ls := ⟨z.th, kr, 0⟩ :: if z.th' = 0 then [] else [⟨z.th', kr, z.abs⟩]
  ⟨z.keys, ws, ls, troot net 3 4 (ls.map (lw net)), hN net 90 [r, z.ver]⟩
def View.t (v : View) (j : Nat) : Nat := hN net 85 [v.kt, j, v.rho]
def View.addr (v : View) (j a : Nat) : Out Nat := ⟨0, a, j, hN net 1 [v.rho, v.t net j]⟩
def View.own (v : View) (q : Out Nat) : Bool := q == v.addr net q.d q.v
def View.coins (v : View) (s : _root_.Lane.St Nat) := s.U.filter fun e => v.own net ⟨0, e.v, e.d, e.w⟩ && (!e.cb || e.ht + net.wait ≤ s.ht)
/-- who: rising places of the signers; k: the leaf -/
def View.draft (v : View) (es : List (Ent Nat)) (outs : List (Out Nat)) (exp : Nat) (who := [0]) (k := 0) (memo := 0) : Sec Bytes :=
  ⟨vE es, exp, memo, es.map fun e =>
    ⟨e.id, v.t net e.d, v.leaves.getD k ⟨0, 0, 0⟩, tpath net 3 4 (v.leaves.map (lw net)) k, who.map fun i => ⟨tpath net 5 7 v.ws i, 1, v.keys.getD i 0, []⟩⟩, outs⟩
def fill (x : Sec Bytes) (sg : List ((Nat × Nat) × Bytes)) : Sec Bytes := { x with ins := x.ins.map fun i => { i with tris := i.tris.map fun q =>
  { q with ev := (sg.lookup (q.key, lw net i.leaf)).getD q.ev } } }
/-- wallet default expiry heights -/
def expPay (tip : Nat) : Nat := tip + 40
def expExit (tip : Nat) : Nat := (tip / (c.P.D / 8) + 8) * (c.P.D / 8)
/-! The device. -/
def single (label : W4) : Text := ⟨1, 1, 0, 0, [laneKey net seed .z label [1, 1, 0, 0, 1]]⟩
/-- the account's text: a constant, or the host's if it opens lz and holds the own key -/
def text (k : Card W4) (en : W4) (z : Option Text) : Option Text := if !k.ok o P d (acctSeed net seed) en then none else if k.single then single net seed k.label else
  z.filter fun z => (z.lz net == k.lz && k.lz != .z) && z.keys[k.place]? == some (laneKey net seed .z k.label z.less)
/-- SHOW: (th', abs) and the whole address (0, d, w), compared whole -/
def showL (k : Card W4) (en : W4) (z : Option Text) (j : Nat) : Option ((Nat × Nat) × Nat × Nat × Nat) :=
  ((text net o P d seed k en z).filter fun _ => j < 2 ^ 96).map fun z => ((z.th', z.abs), 0, j, ((view net o z (k.view o (acctSeed net seed))).addr net j 1).w)
structure Scr where
  (vin kept exp memo branch : Nat)
  leaf : List (Nat × Nat)      -- (th, abs) signed under
  (named marked : List (Out Nat))
  rest : Int
  deriving Repr
/-- m: what the lane keys sign on, if anything; ks: the leaf to sign under, one at most; cells: the press also spends notes -/
def devLane (test : W4 → W4 → Nat × Nat × W4 × U → Bool) (k : Card W4) (z : Text) (y : Nat) (x : Sec Bytes) (vbal : Int) (m : Option W4) (cells : Bool)
    (ks : List Nat) (rnd : Bytes) : Option (Scr × List ((Nat × Nat) × Bytes)) := do
  let sd := acctSeed net seed; let v := view net o z (k.view o sd); let pk := z.keys.getD k.place 0; let l := lab net k.label z.less
  let kp (q : Out Nat) := !(cells && z.th' != 0) && v.own net q
  guard (x.exp != 0 && (vO x.outs : Int) ≤ x.vin + vbal && ks.length ≤ 1)
  let lams ← ks.mapM fun i => v.leaves[i]?.map (lw net)
  let gs ← (m.toList.flatMap fun m => lams.map (m, ·)).mapM fun (m, a) => (laneMsg c y x m vbal a).map (a, ·)
  pure (⟨x.vin, vO (x.outs.filter kp), x.exp, x.memo, c.branch y, ks.filterMap (v.leaves[·]?.map fun l => (l.th, l.abs)), x.outs.filter (!kp ·), marks (fun m => m.1 / 2 ^ 96 == 1 && test (k.avk o d sd) (k.view o sd) m) x ++ x.outs.filter fun q => v.own net q && !kp q,
    x.vin + vbal - vO x.outs⟩, gs.map fun (a, g) => ((pk, a), net.sign (sec net seed l 0) (sec net seed l 1) (Codec.toLE 32 pk) (lctx net) (Codec.toLE 32 g) rnd))
/-- PRESS with no bundle -/
def devFree (test) (k : Card W4) (en : W4) (z : Option Text) (y : Nat) (x : Sec Bytes) (ks rnd) :=
  (text net o P d seed k en z).bind fun z => devLane net o d c seed test k z y x 0 (some (x.head c).1) false ks rnd
variable {c} in
/-- The message and the screen are those of Lane.press, so Lane.holdings, loss apply. -/
theorem msg_press {y x m v lam g} (own) (h : laneMsg c y x m v lam = some g) : ∃ r, _root_.Lane.press c.P own lam r = some ((x.vin, vO (x.outs.filter own), x.outs.filter (!own ·)), g) := by
  simp only [laneMsg, hMu, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, t, _, mu, ⟨a, _, k⟩, f⟩ := h
  exact ⟨⟨x.vin, a, x.outs, v.toNat, (-v).toNat, x.exp, (x.ctx c y m).getD 0⟩, Option.bind_eq_some_iff.mpr ⟨mu, k, Option.bind_eq_some_iff.mpr ⟨g, f, rfl⟩⟩⟩
theorem text_ok {k en z t} (h : text net o P d seed k en z = some t) : k.ok o P d (acctSeed net seed) en = true ∧
    (t = single net seed k.label ∨ ((t.lz net = k.lz ∧ k.lz ≠ .z) ∧ t.keys[k.place]? = some (laneKey net seed .z k.label t.less))) := by
  unfold text at h; split at h; · cases h
  rename_i g; refine ⟨by simpa using g, ?_⟩
  split at h
  · exact .inl (Option.some.inj h).symm
  · exact .inr (by simpa using (Option.filter_eq_some_iff.mp h).2)
#print axioms msg_press
end LedgerRules.ChainCircuits.TransparentLane
