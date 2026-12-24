import Gyre.Async.Proof.Keys.LuckMulGame
import Gyre.Async.Quantum.Proof.Hashed.Open
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Loc
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Base.Luck Gyre.Async.Luck Gyre.Async.Luck.Vec
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Alike (c c' : Ctx K A P) : Prop :=
  ∃ Fm Mk W CF CM Cw Pw W' l, c' = setMul (rp c Fm Mk W CF CM Cw Pw) W' l
variable {c c' : Ctx K A P} {D D' : Digs P A} {x : Proc P A} {way : Way A} {au : P → Signed P A → Bool}
theorem isSome_ite {α : Type} {p : Prop} [Decidable p] {a b : α} :
    (if p then some a else none).isSome = (if p then some b else none).isSome := by
  split_ifs <;> rfl
namespace Alike
variable (e : Alike c c')
include e
theorem live : c'.live = c.live := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem prevFor : c'.prevFor = c.prevFor := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem onHeld : c'.onHeld = c.onHeld := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem myPt : c'.myPt = c.myPt := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem shapes : c'.shapes = c.shapes := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem shapeOn : c'.shapeOn = c.shapeOn := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem mkItem : c'.mkItem = c.mkItem := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem mkRoot : c'.mkRoot = c.mkRoot := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem dealTot : c'.dealTot = c.dealTot := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem dealPt : c'.dealPt = c.dealPt := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem layout : c'.layout = c.layout := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem itemVals : c'.itemVals = c.itemVals := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem evalAt : c'.evalAt = c.evalAt := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem ptFrom : c'.ptFrom = c.ptFrom := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem keyFrom : c'.keyFrom = c.keyFrom := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem itemFrom : c'.itemFrom = c.itemFrom := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem goodFacts : c'.goodFacts = c.goodFacts := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem mkLeaf : c'.mkLeaf = c.mkLeaf := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem itemAt : c'.itemAt = c.itemAt := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem total : c'.total = c.total := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem slice : c'.slice = c.slice := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem sliceOk : c'.sliceOk = c.sliceOk := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem stream : c'.stream = c.stream := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem cols : c'.cols = c.cols := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem atPosition : c'.atPosition = c.atPosition := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem sumName : Hashed.sumName c' = Hashed.sumName c := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem totals : Hashed.totals c' = Hashed.totals c := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem I : c'.I = c.I := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem circ : c'.circ = c.circ := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem auth : c'.auth = c.auth := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem committeeOk : c'.committeeOk = c.committeeOk := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rfl
theorem gate : c'.gate = c.gate := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [Mul.gate_set, gate_rp]
theorem mulOn : c'.mulOn = c.mulOn := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [Mul.mulOn_set, mulOn_rp]
theorem wires : c'.wires = c.wires := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [wires_set, wires_rp]
theorem colsOn : c'.colsOn = c.colsOn := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [colsOn_set, colsOn_rp]
theorem masksOn : c'.masksOn = c.masksOn := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [masksOn_set, masksOn_rp]
theorem stepVals : c'.stepVals = c.stepVals := by obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e; rw [Mul.stepVals_set, stepVals_rp]
theorem chkOn {s pub st j dg} (h : c'.digestW dg = c.digestW dg) (pt) :
    c'.chkOn .none s pub st j dg pt = c.chkOn .none s pub st j dg pt := by
  simp only [Ctx.chkOn, Ctx.chkPoint, e.stepVals, e.wires, e.shapeOn, e.circ, h]
theorem step (σ a) (h : ∀ pid b, a ≠ .loc pid b) : c'.step .none a σ = c.step .none a σ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e
  rw [Mul.step_set σ a h, step_rp σ a h]
theorem deal (s b keys N) : (c'.actDeal .none x s b keys N).isSome = (c.actDeal .none x s b keys N).isSome := by
  unfold Ctx.actDeal
  rw [e.live, e.prevFor, e.circ]
  cases c.live x s with
  | none => exact Eq.refl false
  | some y =>
    cases c.prevFor .none x s b with
    | none => exact Eq.refl false
    | some prev =>
      simp only [Option.bind_some]
      exact isSome_ite
theorem send (s st salts) : (c'.actMulSend .none x s st salts).isSome = (c.actMulSend .none x s st salts).isSome := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := e
  rw [Coupling.Luck.mulSend_isSome]
  exact congrArg Option.isSome (actCalc_rp (fun _ _ => true) x (.mulSend s st salts) nofun nofun nofun)
theorem tested (b) : Hashed.tested c' x b = Hashed.tested c x b := by
  unfold Hashed.tested
  simp only [e.live]
theorem trees (b) : Hashed.trees c' x b = Hashed.trees c x b := by
  unfold Hashed.trees
  simp only [e.live, e.deal, e.prevFor, e.mkItem, e.mkRoot]
theorem summed (b) : Hashed.summed c' x b = Hashed.summed c x b := by
  unfold Hashed.summed
  simp only [e.live, e.tested]
theorem keyed (b) : Hashed.keyed c' x b = Hashed.keyed c x b := by
  unfold Hashed.keyed
  simp only [e.tested, e.keyFrom]
theorem vecs (b) : Hashed.vecs c' x b = Hashed.vecs c x b := by
  unfold Hashed.vecs
  simp only [e.live, e.send, e.gate, e.colsOn, e.masksOn, e.myPt]
section
variable {s : Sid P A} {i : ℕ} {H : Header P A} (hH : HdAgree c c' s i H.prev H.N H.roots H.masked)
include hH
omit e in
theorem weighs : c'.weighs s i H = c.weighs s i H := hH.2.1
theorem scored (l k) : Hashed.scored c' way s i H l k = Hashed.scored c way s i H l k := by
  refine decide_eq_decide.2 ?_
  rw [Ctx.score, Ctx.score, Ctx.score, Ctx.score, weighs hH, hH.2.2, e.total, e.stream, e.evalAt]
theorem valid {l h lf} (h1 : leads D' way s i H l (stub D' lf) = leads D way s i H l (stub D lf))
    (h2 : rooted D' c' way s i H l = rooted D c way s i H l) : Hashed.valid D' c' way s i H l h lf = Hashed.valid D c way s i H l h lf := by
  simp only [Hashed.valid, h1, h2, weighs hH, e.sliceOk]
theorem agree {l h k} (h1 : D'.leaf (keyLeaf s H.b i l k) 0 = D.leaf (keyLeaf s H.b i l k) 0) :
    Hashed.agree D' c' way s i H l h k = Hashed.agree D c way s i H l h k := by simp only [Hashed.agree, h1, e.scored hH]
theorem pass {l key item} (hR : rootOn D' s H.b i l (c.mkRoot s i H.prev H.N l key item) =
    rootOn D s H.b i l (c.mkRoot s i H.prev H.N l key item)) (h2 : rooted D' c' way s i H l = rooted D c way s i H l) :
    Hashed.pass D' c' way s i H l key item = Hashed.pass D c way s i H l key item := by
  simp only [Hashed.pass, e.itemVals, e.mkRoot, e.evalAt, e.ptFrom, hR, hH.1, h2, weighs hH, e.scored hH, e.total, e.itemAt]
end
end Alike
theorem deal_some (s b keys N) : (dealing D c au x way (.deal s b keys N)).isSome = (c.actDeal .none x s b keys N).isSome := by
  simp only [dealing, Ctx.actDeal, Basic.none_apply, Bool.false_or, Bool.false_and, Bool.or_false]
  rcases c.live x s with _ | y <;> rcases c.prevFor .none x s b with _ | pub <;> simp only [Option.bind_none, Option.bind_some]
  split_ifs <;> rfl
theorem send_some (s st salts) : (mulSend D c x s st salts).isSome = (c.actMulSend .none x s st salts).isSome := by
  simp only [mulSend, Ctx.actMulSend, Basic.none_apply, Bool.false_or]
  rcases c.live x s with _ | y <;> rcases c.gate .none x s st 2 with _ | pub <;> simp only [Option.bind_none, Option.bind_some]
  split_ifs <;> rfl
def hsOf (D : Digs P A) (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (st : Step) (salts : List ℕ) (j : ℕ) (pub : Pub P A) :
    List (List A × ℕ) := s.positions.map fun k => (([] : List A), D.vec s st j k
      (vecFor (c.colsOn .none s pub st j (c.myPt x s)) (c.masksOn .none s pub st j (c.myPt x s)) k, salts.getD (k - 1) 0))
def tsOf (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (st : Step) (j : ℕ) (pub : Pub P A) (w : ℕ → A) : List A :=
  (List.range (s.f + 1)).map fun g => (c.masksOn .none s pub st j (c.myPt x s)).getD g 0 +
    weighted w ((c.colsOn .none s pub st j (c.myPt x s)).map fun col => col.getD g 0)
def pfOf (D : Digs P A) (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (st : Step) (salts : List ℕ) (j : ℕ) (pub : Pub P A) :
    Proof P A := let hs := hsOf D c x s st salts j pub; let ts := tsOf c x s st j pub (c.weight s pub.deals st j hs)
  ⟨none, hs, ts, c.mulMasked s (c.shapes .none s pub.deals) pub st j hs ts (c.wires .none s pub (c.myPt x s))⟩
structure Agree (c c' : Ctx K A P) (D D' : Digs P A) (x : Proc P A) (way : Way A) (b : Local P A) : Prop where
  path : ∀ z ∈ tested c x b, leads D' way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub D' z.2.2.2.2) =
    leads D way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub D z.2.2.2.2) ∧
      (leads D way z.1 z.2.1 z.2.2.1 z.2.2.2.1 (stub D z.2.2.2.2) → stub D' z.2.2.2.2 = stub D z.2.2.2.2)
  stub : ∀ z ∈ stubs x b, leads D' way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = leads D way z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  sum : ∀ z ∈ summed c x b, rooted D' c' way z.1 z.2.1 z.2.2.1 z.2.2.2 = rooted D c way z.1 z.2.1 z.2.2.1 z.2.2.2
  key : guard c x way D b → ∀ z ∈ keyed c x b, D'.leaf (keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) 0 =
    D.leaf (keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) 0
  tree : guard c x way D b → ∀ z ∈ trees c x b,
    rootOn D' z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = rootOn D z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  vec : ∀ z ∈ vecs c x b, D'.vec z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = D.vec z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  deal : ∀ s n keys N y prev, b = .deal (.deal s n keys N) → c.live x s = some y → c.prevFor .none x s n = some prev →
    (c.actDeal .none x s n keys N).isSome → header D' c' s y.1 prev N keys y.2 = header D c s y.1 prev N keys y.2
  hd : ∀ z ∈ summed c x b, HdAgree c c' z.1 z.2.1 z.2.2.1.prev z.2.2.1.N z.2.2.1.roots z.2.2.1.masked
  check : ∀ s st y pub dg, b = .arith (.check s st) → c.live x s = some y → c.mulOn .none x s st 1 = some pub →
    x.heldDigest s st = some dg → c'.checkOn .none s pub st y.1 dg (c.myPt x s) = c.checkOn .none s pub st y.1 dg (c.myPt x s)
  take : ∀ s st js dg, b = .arith (.take s st js) → x.heldDigest s st = some dg → c'.digestW dg = c.digestW dg
  ends : ∀ s st j pub pf y, b = .arith (.endsShow s st 1 j) → c.live x s = some y → x.heldProof s st 1 j = some pf →
    c'.chkForms s (c.shapeOn .none s pub) pub st j pf = c.chkForms s (c.shapeOn .none s pub) pub st j pf
  held : ∀ s st run j pub pf y, run ≠ 1 → c.live x s = some y → c.mulOn .none x s st run = some pub →
    x.heldProof s st run j = some pf → c'.weight s pub.deals st j pf.hashes = c.weight s pub.deals st j pf.hashes ∧
      c'.mulForms s (c.shapes .none s pub.deals) pub st j pf = c.mulForms s (c.shapes .none s pub.deals) pub st j pf
  send : ∀ s st salts y pub, b = .arith (.mulSend s st salts) → c.live x s = some y → c.gate .none x s st 2 = some pub →
    (c.actMulSend .none x s st salts).isSome → pfOf D' c' x s st salts y.1 pub = pfOf D c x s st salts y.1 pub
theorem none_of {α : Type} {o o' : Option α} (h : o.isSome = false) (h' : o'.isSome = false) : o' = o := by
  cases o <;> cases o' <;> simp_all
theorem all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem places_take {s : Sid P A} {lvs : List (Leaf P A)} (h : placesOk .none s lvs = true) :
    lvs.take (s.f + 1) = lvs ∧ lvs ≠ [] := by
  simp only [placesOk, Basic.none_apply, Bool.false_eq_true, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨List.take_of_length_le h.2.le, fun e => by simp [e] at h⟩
variable {b : Local P A}
theorem mem_summed {z} (h : z ∈ tested c x b ∨ z ∈ stubs x b) : (z.1, z.2.1, z.2.2.1, z.2.2.2.1) ∈ summed c x b :=
  List.mem_append_left _ (List.mem_map.2 ⟨z, List.mem_append.2 h, rfl⟩)
theorem Agree.valid (e : Alike c c') (g : Agree c c' D D' x way b) {s i H l lf} (hz : (s, i, H, l, lf) ∈ tested c x b) (h) :
    Hashed.valid D' c' way s i H l h lf = Hashed.valid D c way s i H l h lf :=
  e.valid (g.hd _ (mem_summed (.inl hz))) (g.path _ hz).1 (g.sum _ (mem_summed (.inl hz)))
end Gyre.Async.Hashed.Loc
