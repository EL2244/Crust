import Shamir.Protocol.CoupleBasic
import Shamir.Protocol.CoupleSum
import Shamir.Protocol.CoupleShape
import Shamir.Protocol.Paths
import Shamir.Protocol.Basic
import Rep3.Protocol.PrivacyOrder
/-! The offsets are the same whichever of the two runs they are computed from. -/
namespace Faest.Shamir.Cpl
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {F E : Full G} {C : Choice n} {P : Program} {D : Nat} {hw : Wire → K} {θ : Offsets n}

structure Mirror (F E : Full G) (C : Choice n) (P : Program) (D : Nat) (hw : Wire → K) (θ : Offsets n) : Prop where
  good : E.Good C P D
  hid : HidFacts E hw θ C P
  sh : Shifted F E θ
  quiet : ∀ r, Quiet F E θ r

namespace Mirror
variable (m : Mirror F E C P D hw θ)
include m

theorem twin (r) : Twin F E θ r := twinStep n G F E θ C P D m.good m.sh r fun s _ => m.quiet s
theorem H : F.H = E.H := Tw.H_eq m.sh
theorem op (r) : F.op r = E.op r := Tw.op_eq m.sh r
theorem lawsF : G.scheme.LawsFor F.H := m.H ▸ m.good.lawsH

theorem share {r i it} (hi : E.Honest i) {h h' : Item → K} (e : θ.hid E.path r it = h it) (e' : h' it = h it) (p) :
    (lift F h r i).share it p = (E.me r i).share it p ∧ (lift E h' r i).share it p = (F.me r i).share it p := by
  have t := (m.twin r i hi).share it p
  rw [e] at t
  refine ⟨?_, ?_⟩
  · show (F.state r i).share it p + (G.scheme.one F.H).scale (h it) i p = (E.state r i).share it p
    rw [t, m.H]; grind
  · show (E.state r i).share it p + (G.scheme.one E.H).scale (h' it) i p = (F.state r i).share it p
    rw [t, e']

theorem get {a b r i} (e : E.branch C = a ++ b) (le : pos C.settings P.inputs a ≤ r) (hi : E.Honest i) {h h' : Item → K}
    (x : ∀ w, h (.wire w) = hw w) (x' : ∀ w, h' (.wire w) = hw w) {l : Lin} (av : l.Available P.inputs a) :
    (lift F h r i).get l = (E.me r i).get l ∧ (lift E h' r i).get l = (F.me r i).get l := by
  have pub : (F.state r i).pub = (E.state r i).pub := (m.twin r i hi).pub
  have s (w) (d : Defined P.inputs a w) := m.share (r := r) (it := .wire w) hi (h := h) (h' := h')
    ((m.hid.wire a b r w e le d).trans (x w).symm) ((x' w).trans (x w).symm)
  refine ⟨funext fun k => ?_, funext fun k => ?_⟩
  · show l ⟨_, (F.state r i).pub⟩ + times _ (l ⟨_, (F.state r i).pub⟩) = l ⟨_, (E.state r i).pub⟩ + times _ (l ⟨_, (E.state r i).pub⟩)
    rw [pub]; exact congrArg (· + _) (av.2 _ _ (fun w d => (s w d k).1) fun _ _ => rfl)
  · show l ⟨_, (E.state r i).pub⟩ + times _ (l ⟨_, (E.state r i).pub⟩) = l ⟨_, (F.state r i).pub⟩ + times _ (l ⟨_, (F.state r i).pub⟩)
    rw [pub]; exact congrArg (· + _) (av.2 _ _ (fun w d => (s w d k).2) fun _ _ => rfl)

theorem diff {r p} (hp : p ∈ (E.op r).products) (i) : diff F hw r p i = diff E hw r p i := by
  cases hH : E.H i with
  | false => rw [diff_out m.good.lawsH hH, diff_out m.lawsF (m.H ▸ hH)]
  | true =>
    have hi := Full.H_honest hH
    obtain ⟨a, ps, b, br, rfl, hp, -⟩ := m.good.layer_place hp
    have av := Three.Priv.available_at m.good.wellFormed br (p := p) hp
    have g (l) (x : l ∈ p.operands) := m.get br (Nat.le_refl _) hi (h := ofWires hw) (h' := ofWires hw) (fun _ => rfl) (fun _ => rfl) (av l x)
    have gx := g p.x (by simp [Product.operands])
    have gy := g p.y (by simp [Product.operands])
    have ga := g p.a (by simp [Product.operands])
    have c {u v : Me G} (x : u.get p.x = v.get p.x) (y : u.get p.y = v.get p.y) (z : u.get p.a = v.get p.a) : core u p = core v p := by
      unfold core Me.operand; rw [x, y, z]
    rw [Cpl.diff, Cpl.diff, c gx.1 gy.1 ga.1, c gx.2 gy.2 ga.2]; grind

theorem hpart : hpart F hw = hpart E hw := by
  funext q l
  have w : witness F q = witness E q := by
    unfold witness
    congr 1; funext i
    refine decide_eq_decide.2 (and_congr (by simp only [Full.Honest, m.sh.corrupt]) (forall_congr' fun r => forall_congr' fun p =>
      forall_congr' fun s => forall_congr' fun b => ?_))
    rw [m.op]
    exact imp_congr_right fun e => by rw [Tw.passes_eq m.sh (m.twin _) (m.quiet _) (by rw [e]; trivial)]
  simp only [Cpl.hpart, m.op, w, m.sh.path]
  cases someStep (IsVerify E.path q) with
  | none => rfl
  | some r =>
    cases e : witness E q with
    | none => rfl
    | some i =>
      have hi : E.Honest i := by have := List.find?_some e; simp only [decide_eq_true_eq] at this; exact this.1
      have t := m.twin (r + 1) i hi
      dsimp only
      unfold partOf
      split
      · simp only [t.pub, t.tosses]
      · rfl

theorem withParts : withParts F hw = withParts E hw := by
  funext it; cases it <;> simp only [Cpl.withParts, m.hpart]

theorem rediffAt (r slot i) : rediffAt F hw r slot i = rediffAt E hw r slot i := by
  unfold Cpl.rediffAt
  rw [m.op, m.withParts]
  split
  next q p ps s o =>
    split
    next hm =>
      cases hH : E.H i with
      | false => rw [lift_out m.good.lawsH hH, lift_out m.lawsF (m.H ▸ hH), K.add_self, K.add_self]
      | true =>
        have hi := Full.H_honest hH
        obtain ⟨hs, ⟨a, ⟨b, br⟩, le, pv, rfl⟩, -, tp⟩ := (shapeStep n G E C P D m.good).reshare r q p ps s o
        have ts : (F.state r i).tosses = (E.state r i).tosses := (m.twin r i hi).tosses
        have g {l} (av : Lin.Available l P.inputs a) := m.get br le hi (h := Cpl.withParts E hw)
          (h' := Cpl.withParts E hw) (fun _ => rfl) (fun _ => rfl) av
        have av (p) (hp : p ∈ unchecked a) : ∀ l ∈ p.operands, l.Available P.inputs a := by
          obtain ⟨j, hj, hp⟩ := List.mem_flatMap.1 (Three.Val.unchecked_sub hp)
          obtain ⟨a₁, a₂, e⟩ := List.append_of_mem hj
          intro l hl
          have := Three.Priv.available_at m.good.wellFormed (a := a₁) (i := j) (b := a₂ ++ .check :: b) (by rw [Full.branch, br, e]; simp) hp l hl
          exact e ▸ Three.Val.available_mono this
        have part (ef : s = p.folds.length) (l) (hl : l < 2 * p.length) (k) :=
          let ⟨t, l', id, lt, e, x⟩ := tp ef l hl
          m.share (r := r) (it := .part q l) hi (h := Cpl.withParts E hw) (h' := Cpl.withParts E hw) (m.hid.taken t l' _ id r e x lt) rfl k
        have key {u v : Me G} (t : u.tosses = v.tosses) (x : ∀ l, Lin.Available l P.inputs a → u.get l = v.get l)
            (y : s = p.folds.length → ∀ l, l < 2 * p.length → ∀ k, u.share (.part q l) k = v.share (.part q l) k) :
            inn u q p (unchecked a) s slot = inn v q p (unchecked a) s slot := by
          unfold inn; rw [t]
          refine sum_congr fun k => inner_sum_congr pv _ hs hm (fun t => ?_) fun ef l hl => y ef l hl k
          simp only [Me.memory, Memory.load]
          cases e : (unchecked a)[t]? with
          | none => simp only [Option.elim, and_self]
          | some p =>
            have := av p (List.mem_of_getElem? e)
            simp only [Option.elim, x p.x (this _ (by simp [Product.operands])), x p.y (this _ (by simp [Product.operands])), and_self]
        rw [key (u := lift F _ r i) (v := E.me r i) ts (fun _ av => (g av).1) (fun ef l hl k => (part ef l hl k).1),
          key (u := lift E _ r i) (v := F.me r i) ts.symm (fun _ av => (g av).2) (fun ef l hl k => (part ef l hl k).2)]
        grind
    next => rfl
  next => rfl

theorem rediff : rediff F hw = rediff E hw := by
  funext q s slot i; simp only [Cpl.rediff, m.sh.path, m.rediffAt]

theorem spread : spread F = spread E := by funext v i; simp only [Cpl.spread, m.H]

theorem hrole : hrole F hw = hrole E hw := by funext it; cases it <;> simp only [Cpl.hrole, m.rediff, m.withParts]
theorem orole : orole F hw = orole E hw := by funext i it; cases it <;> simp only [Cpl.orole, m.rediff, m.withParts, m.spread]
theorem hstock : hstock F hw = hstock E hw := by funext it; cases it <;> simp only [Cpl.hstock, m.hrole, m.sh.path]

theorem hpadAt (r) : hpadAt F hw r = hpadAt E hw r := by
  unfold Cpl.hpadAt
  rw [m.op, m.hstock]
  split
  next c s mono fresh o =>
    obtain ⟨b, l, u, e, -, ga, -⟩ := (shapeStep n G E C P D m.good).certify _ _ _ _ _ o
    obtain rfl : r = b + 2 := by omega
    have g : gammaAt F (b + 2) c = gammaAt E (b + 2) c := by
      have ps := Tw.passes_eq m.sh (m.twin (b + 2)) (m.quiet _) (by rw [ga]; trivial)
      simp only [gammaAt, ps, m.sh.corrupt]
      cases e : (finRange n).find? fun i => !E.corrupt i && E.passes (b + 2) i with
      | none => exact (Option.elim_none ..).trans (Option.elim_none ..).symm
      | some j =>
        have := List.find?_some e
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        rw [Option.elim_some, Option.elim_some, (m.twin (b + 2 + 1) j this.1).gamma]
    rw [g]
  next => rfl

theorem oall : oall F hw = oall E hw := by
  have p : hpad F hw = hpad E hw := by funext c; simp only [hpad, m.sh.path, funext m.hpadAt]
  have h : hall F hw = hall E hw := by funext it; cases it <;> simp only [hall, p, m.hstock]
  funext i it; cases it <;> simp only [Cpl.oall, h, m.orole, m.spread, m.sh.path]

end Mirror

theorem mirrorStep : MirrorStep := by
  intro n G F E C P D hw x c g sol hid sh quiet
  have m : Mirror F E C P D hw (theta E hw x) := ⟨g, hid, sh, quiet⟩
  refine ⟨⟨fun r p hp => ?_, fun w h => sol.rest w fun r p hp => h r p (m.op r ▸ hp)⟩, ?_⟩
  · rw [m.op] at hp
    rw [sol.made r p hp]; exact sum_congr fun i => (m.diff hp i).symm
  · unfold theta
    congr 1
    · funext r t i
      rw [m.op]
      cases o : E.op r with
      | layer ps k v u =>
        dsimp only
        cases e : (ordinary ps)[t]? with
        | none => simp only [Option.elim]
        | some p => exact m.diff (by rw [o]; exact (List.mem_filter.1 (List.mem_of_getElem? e)).1) i
      | draw l u => simp only [m.oall]
      | _ => rfl
    · funext r t i
      rw [m.op]
      cases e : (E.op r).products[t]? with
      | none => simp only [Option.elim]
      | some p => simp only [Option.elim, m.diff (List.mem_of_getElem? e), m.spread]

end Faest.Shamir.Cpl
