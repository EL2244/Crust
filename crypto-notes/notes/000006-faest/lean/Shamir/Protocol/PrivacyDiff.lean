import Shamir.Protocol.PrivacyAlg
import Shamir.Protocol.Basic
import Shamir.Protocol.Paths
import Rep3.Protocol.Check
import Rep3.Protocol.PrivacyMasks
/-! How the shares of two shifted runs differ, for `Privacy.lean`. -/
namespace Faest.Shamir.Pv
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Pairs Secret)
open List (finRange range)
open Paths
variable {n : Nat} {G : Committee n} {F E : Full G} {θ : Offsets n} {C : Choice n} {P : Program} {D : Nat}

structure Ctx (F E : Full G) (θ : Offsets n) (C : Choice n) (P : Program) (D : Nat) : Prop where
  e : E.Good C P D
  f : F.Good C P D
  fits : θ.Fits E P
  sh : Shifted F E θ
  tw : ∀ r, Twin F E θ r
  quiet : ∀ r, Quiet F E θ r

/-- The linear part of an operand. -/
def lin (pub : Name → K) (l : Lin) (v : Wire → K) : K := l ⟨v, pub⟩ + l ⟨fun _ => 0, pub⟩

theorem lin_add {l : Lin} (h : l.Affine) (pub) : Add (lin pub l) := fun x y => by
  simp only [lin, h pub x y]; grind

theorem get_eq (me : Me G) (l : Lin) (k) : me.get l k =
    lin me.pub l (fun w => me.share (.wire w) k) + G.scheme.unit.scale (l ⟨fun _ => 0, me.pub⟩) me.i k := by
  simp only [Me.get, lin, Table.scale]
  cases G.scheme.unit me.i k <;> simp <;> grind

theorem worth_get (g : F.Good C P D) {r i} (hi : F.Honest i) (ag : F.Agreed r) {l : Lin} (h : l.Affine) :
    F.worth (fun j => (F.me r j).get l) = l ⟨fun w => F.worth (F.sharing r (.wire w)), (F.state r i).pub⟩ := by
  rw [g.worth_congr (y := fun j k => lin (F.state r i).pub l (fun w => F.sharing r (.wire w) j k) +
      G.scheme.unit.scale (l ⟨fun _ => 0, (F.state r i).pub⟩) j k) fun j hj => funext fun k => by
        rw [get_eq, ← ag j i hj hi]; rfl,
    Full.worth_add, g.worth_unit]
  have := (lin_add h (F.state r i).pub).worth G.scheme F.H fun w => F.sharing r (.wire w)
  refine Eq.trans (congrArg (· + _) this) ?_
  simp only [lin, Full.worth]; grind

def hidMem (θ : Offsets n) (path : List (Op n)) (r q : Nat) (ps : List Product) (pub : Name → K) : Memory
  | .reshared s slot => θ.hid path r (.reshared q s slot)
  | .part l => θ.hid path r (.part q l)
  | c => Memory.load ps (fun l => lin pub l fun w => θ.hid path r (.wire w)) c

theorem hid_plus (θ : Offsets n) (path r) {it : Item} (h : ∀ w, it ≠ .wire w) : θ.hid path r it = sum (θ.hidPlus path r it) := by
  induction r generalizing it with
  | zero => simp [Offsets.hid, Offsets.hidPlus]
  | succ r ih =>
    have rest (op : Op n) : (op.draws.zipIdx.find? (·.1.1 = it)).elim (θ.hid path r it) (fun e => sum (θ.o r e.2)) =
        sum ((op.draws.zipIdx.find? (·.1.1 = it)).elim (θ.hidPlus path r it) fun e => θ.o r e.2) := by
      cases op.draws.zipIdx.find? (·.1.1 = it) with
      | none => exact ih h
      | some e => rfl
    rw [Offsets.hid.eq_def, Offsets.hidPlus.eq_def]
    dsimp only
    cases e : opAt path r with
    | take l => exact ih (by cases l.lookup it <;> first | exact h | nofun)
    | _ => cases it <;> first | exact absurd rfl (h _) | exact rest _

/-- What a step after reshare k of check q leaves as it is. -/
structure Still (q k f : Nat) (l l' : Local n G.ν) : Prop where
  tosses : ∀ t, t ≤ k → l'.tosses q t = l.tosses q t
  part : k = f → ∀ x, l'.share (.part q x) = l.share (.part q x)
  plus : ∀ slot, l'.plus (.reshared q k slot) = l.plus (.reshared q k slot)

theorem find_cert (c s) {extra : Items} (h : ∀ e ∈ extra, ∃ id, e.1 = .stock id) {it : Item} (h1 : ∀ id, it ≠ .stock id) (h2 : it ≠ .pad c)
    (h3 : ∀ k, it ≠ .gamma c k) : (certDraw c s extra).zipIdx.find? (·.1.1 = it) = none := by
  refine List.find?_eq_none.2 fun e m x => ?_
  have m := List.fst_mem_of_mem_zipIdx m
  have x : e.1.1 = it := by simpa using x
  simp only [certDraw, List.mem_append, List.mem_map, List.mem_cons] at m
  rcases m with m | ⟨y, rfl | ⟨k, -, rfl⟩, z⟩
  · obtain ⟨id, y⟩ := h _ m; exact h1 id (x ▸ y)
  · exact h2 (by rw [← x, ← z])
  · exact h3 k (by rw [← x, ← z])

theorem lookup_none {l : List Item} {f : Item → Nat} {it} (h : it ∉ l) : (l.map fun x => (x, f x)).lookup it = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 h.1, ih h.2]

theorem still_step (g : E.Good C P D) {a b} (e : E.branch C = a ++ .check :: b) {k v} (h1 : mainAt C.settings P.inputs a (2 * k + 1) ≤ v)
    (h2 : v ≤ verifyAt C.settings P.inputs a) (me : Me G) (inbox) :
    Still a.length k (C.settings.plan a).folds.length me.toLocal (me.update (E.op v) inbox) := by
  have ck := g.checkAt e
  have later {m} (x : start C.settings P.inputs a m ≤ v) (y : v < mainAt C.settings P.inputs a m) : 2 * k + 1 < m := by
    refine Nat.lt_of_not_le fun z => ?_
    rcases Nat.eq_or_lt_of_le z with rfl | z
    · omega
    · have := main_lt_start C.settings P.inputs a z
      have := start_le_take C.settings P.inputs a (2 * k + 1)
      have := take_lt_main C.settings P.inputs a (2 * k + 1)
      omega
  have p0 := pos_le_start C.settings P.inputs a (2 * k + 1)
  have p1 := start_le_take C.settings P.inputs a (2 * k + 1)
  have p2 := take_lt_main C.settings P.inputs a (2 * k + 1)
  rcases check_cases C.settings P.inputs a (r := v) (by omega) h2 with
    ⟨m, j, x, y, z, w⟩ | ⟨m, x, w⟩ | ⟨s, x, y, w⟩ | ⟨s, x, w⟩ | ⟨s, x, w⟩ | w | ⟨y, w⟩ | w
  · have c := ck.cert m x y
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [Full.op, w, Nat.add_zero, c.draw]
      have st : ∀ e ∈ stocked C.settings a m, ∃ id, e.1 = .stock id := fun e h => by
        obtain ⟨id, -, rfl⟩ := List.mem_map.1 h; exact ⟨id, rfl⟩
      refine ⟨fun _ _ => rfl, fun _ _ => ?_, fun _ => ?_⟩ <;> simp only [Me.update, Me.drawn, Op.draws] <;>
        rw [find_cert _ _ st] <;> first | rfl | nofun
    · rw [Full.op, w, c.compare]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    · rw [Full.op, w, c.gamma]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    · rw [Full.op, w, c.certify]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · have := later (m := m) (w ▸ start_le_take ..) (w ▸ take_lt_main ..)
    rw [Full.op, w, ck.take m x]
    unfold last at x
    refine ⟨fun _ _ => rfl, fun hk _ => ?_, fun _ => ?_⟩ <;> simp only [Me.update, takenAt] <;> rw [lookup_none] <;> first | rfl | skip
    all_goals
      unfold needs
      split
      · simp
      · simp; omega
  · rw [Full.op, w, ck.spreadToss s x y]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · have : k < s := Nat.lt_of_not_le fun z => by
      have := main_lt_start C.settings P.inputs a (show 2 * s < 2 * k + 1 by omega); omega
    rw [Full.op, w, ck.toss s x]
    exact ⟨fun t ht => by simp only [Me.update]; rw [ite_eq_right (by omega)]; rfl, fun _ _ => rfl, fun _ => rfl⟩
  · rw [Full.op, w, ck.reshare s x]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · rw [Full.op, w, ck.compare]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · rw [Full.op, w, ck.spreadVerify y]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · rw [Full.op, w, ck.verify]; exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem still (g : E.Good C P D) {a b} (e : E.branch C = a ++ .check :: b) {k r} (h1 : mainAt C.settings P.inputs a (2 * k + 1) ≤ r)
    (h2 : r ≤ verifyAt C.settings P.inputs a) (i) :
    Still a.length k (C.settings.plan a).folds.length (E.state (mainAt C.settings P.inputs a (2 * k + 1)) i) (E.state r i) := by
  induction h1 with
  | refl => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | @step v l ih =>
    have x := ih (by omega)
    have y := still_step g e l (by omega) (E.me v i) (E.inbox v i)
    exact ⟨fun t h => (y.tosses t h).trans (x.tosses t h), fun h z => (y.part h z).trans (x.part h z), fun s => (y.plus s).trans (x.plus s)⟩

theorem verify_place (g : E.Good C P D) {r q p ps pb} (o : (E.op r).core = .verify q p ps pb) : ∃ a b, E.branch C = a ++ .check :: b ∧
    start C.settings P.inputs a (last C.settings a) < r ∧ r ≤ verifyAt C.settings P.inputs a ∧ q = a.length ∧ p = C.settings.plan a ∧
    ps = unchecked a := by
  generalize x : E.op r = op at o
  cases op <;> simp only [Op.core, reduceCtorEq] at o
  · subst o
    obtain ⟨a, i, b, e, ⟨s, -, -, -, -, h⟩ | ⟨rfl, w, rfl, h⟩ | ⟨_, -, -, -, h⟩⟩ := g.place x <;> cases h
    exact ⟨a, b, e, by omega, by unfold verifyAt; omega, rfl, rfl, rfl⟩
  · cases o
    obtain ⟨a, b, e, rfl, rfl, rfl, rfl, -⟩ := g.place x
    exact ⟨a, b, e, by unfold verifyAt; omega, Nat.le_refl _, rfl, rfl, rfl⟩

theorem found_idx {l : List Product} (nd : (l.map (·.name)).Nodup) {p} (hp : p ∈ l) :
    let t := (l.map (·.name)).idxOf p.name
    l[t]? = some p ∧ (l.map fun p => ((Item.wire (.result p.name), p.field) : Item × Subfield)).zipIdx.find? (·.1.1 = .wire (.result p.name)) =
      some ((.wire (.result p.name), p.field), t) := by
  suffices ∀ o, l[(l.map (·.name)).idxOf p.name]? = some p ∧
      ((l.map fun p => ((Item.wire (.result p.name), p.field) : Item × Subfield)).zipIdx o).find? (·.1.1 = .wire (.result p.name)) =
      some ((.wire (.result p.name), p.field), o + (l.map (·.name)).idxOf p.name) by simpa using this 0
  induction l with
  | nil => cases hp
  | cons x l ih =>
    intro o
    rw [List.map_cons, List.nodup_cons] at nd
    by_cases e : x.name = p.name
    · have : p = x := by
        rcases List.mem_cons.1 hp with h | h
        · exact h
        · exact (nd.1 (e ▸ List.mem_map_of_mem h)).elim
      subst this
      simp [List.zipIdx_cons]
    · have hp' : p ∈ l := (List.mem_cons.1 hp).resolve_left fun h => e (h ▸ rfl)
      have := ih nd.2 hp' (o + 1)
      simp [List.zipIdx_cons, List.idxOf_cons, e, this.1, this.2, Nat.add_assoc, Nat.add_comm 1, (beq_eq_false_iff_ne.2 e : (x.name == p.name) = false)]

theorem named_masked {ps : List Product} (nd : (ps.map (·.name)).Nodup) {p} (hp : p ∈ ps) :
    (named (Three.maskedOf ps) p.name).isSome = p.masked := by
  cases m : p.masked
  · rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, named, List.find?_eq_none]
    intro x hx e
    have ⟨hx, mx⟩ := List.mem_filter.1 hx
    have := Three.Priv.eq_of_name nd hx hp (by simpa using e)
    simp_all
  · rw [named, List.find?_isSome]
    exact ⟨p, List.mem_filter.2 ⟨hp, m⟩, by simp⟩

namespace Ctx
variable (c : Ctx F E θ C P D)
include c

theorem op (r) : F.op r = E.op r := by simp only [Full.op, c.sh.path]
theorem H : F.H = E.H := by simp only [Full.H, c.sh.corrupt]
theorem worth : F.worth = E.worth := by funext x; simp only [Full.worth, c.H]
theorem honest {i} : F.Honest i ↔ E.Honest i := by simp only [Full.Honest, c.sh.corrupt]
theorem branch : F.branch C = E.branch C := by simp only [Full.branch, c.sh.out]
theorem agreed {r} (h : E.Agreed r) : F.Agreed r := fun i j hi hj => by
  rw [(c.tw r i (c.honest.1 hi)).pub, (c.tw r j (c.honest.1 hj)).pub, h i j (c.honest.1 hi) (c.honest.1 hj)]

theorem hid_eq (r it) : θ.hid E.path r it = E.worth (F.sharing r it) + E.worth (E.sharing r it) := by
  rw [c.e.worth_shift (x := F.sharing r it) (y := E.sharing r it) fun i hi p => (c.tw r i hi).share it p]; grind

theorem o_sum (r t) : (sum fun i => times (E.H i) (θ.o r t i)) = sum (θ.o r t) :=
  sum_congr fun i => by
    cases h : E.H i
    · rw [c.fits.o, h]; rfl
    · rfl
theorem z_sum (r t) : (sum fun i => times (E.H i) (θ.z r t i)) = 0 :=
  (sum_congr fun i => by
    cases h : E.H i
    · rw [c.fits.z, h]; rfl
    · rfl).trans (c.fits.sum r t)

theorem hidPlus_out (r it) {i} (h : E.H i = false) : θ.hidPlus E.path r it i = 0 := by
  induction r generalizing it with
  | zero => rfl
  | succ r ih =>
    have rest (op : Op n) : ((op.draws.zipIdx.find? (·.1.1 = it)).elim (θ.hidPlus E.path r it) fun e => θ.o r e.2) i = 0 := by
      cases op.draws.zipIdx.find? (·.1.1 = it) with
      | none => exact ih _
      | some e => show θ.o r e.2 i = 0; rw [c.fits.o, h]; rfl
    rw [Offsets.hidPlus.eq_def]
    dsimp only
    cases opAt E.path r with
    | take l => exact ih _
    | _ => exact rest _

theorem get_diff {r j} (hj : E.Honest j) {l : Lin} (h : l.Affine) (k) : (F.me r j).get l k = (E.me r j).get l k +
    (G.scheme.one E.H).scale (lin (E.state r j).pub l fun w => θ.hid E.path r (.wire w)) j k := by
  have t := c.tw r j hj
  rw [get_eq, get_eq]
  simp only [Full.me_toLocal, Full.me_i, t.pub, t.share, lin_add h _ _ _, Table.scale, (lin_add h _).times]
  grind

theorem cells_diff {r q ps j} (hj : E.Honest j) (af : ∀ p ∈ ps, ∀ l ∈ p.operands, Lin.Affine l) (x k) :
    F.cells r q ps x j k = E.cells r q ps x j k + (G.scheme.one E.H).scale (hidMem θ E.path r q ps (E.state r j).pub x) j k := by
  have t := c.tw r j hj
  have pr (A : Subfield) (l : Lin) (h : l.Affine) : A.proj ((F.me r j).get l k) = A.proj ((E.me r j).get l k) +
      (G.scheme.one E.H).scale (A.proj (lin (E.state r j).pub l fun w => θ.hid E.path r (.wire w))) j k := by
    rw [c.get_diff hj h, A.proj_add, Table.map_scale (additive_proj A)]
  cases x with
  | reshared s slot => exact t.share _ k
  | part l => exact t.share _ k
  | x t =>
    simp only [Full.cells, Me.memory, hidMem, Memory.load]
    cases e : ps[t]? with
    | none => simp
    | some p => exact pr _ _ (af p (List.mem_of_getElem? e) _ (by simp [Product.operands]))
  | y t =>
    simp only [Full.cells, Me.memory, hidMem, Memory.load]
    cases e : ps[t]? with
    | none => simp
    | some p => exact pr _ _ (af p (List.mem_of_getElem? e) _ (by simp [Product.operands]))
  | z t =>
    simp only [Full.cells, Me.memory, hidMem, Memory.load]
    cases e : ps[t]? with
    | none => simp
    | some p =>
      simp only [Option.elim]
      rw [pr _ _ (af p (List.mem_of_getElem? e) _ (by simp [Product.operands])),
        c.get_diff hj (l := (·.val (.result p.name))) (fun _ _ _ => by simp), Table.scale_add]
      grind

end Ctx
end Faest.Shamir.Pv
