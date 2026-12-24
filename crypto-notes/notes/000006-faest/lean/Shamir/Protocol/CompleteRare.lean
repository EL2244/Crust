import Shamir.Protocol.CompleteStop
import Shamir.Protocol.Twin
import Shamir.Protocol.Basic
import Shamir.Protocol.Place
import Rep3.Protocol.Stops
import Rep3.Protocol.Paths
import Faest.Proof.ProbBasic
/-! Step V1 rarely stops. -/
namespace Faest.Shamir.Rare
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan element)
open List (finRange range)
variable {n : Nat} {G : Committee n} {F E : Full G} {θ : Offsets n}

variable {C : Choice n} {P : Program} {D : Nat}

def Plain : Item → Prop | .toss .. | .stock _ => True | _ => False

theorem plain_source {it} (h : Plain it) (l : List (Item × Nat)) : Plain ((l.lookup it).elim it .stock) := by
  cases l.lookup it
  · exact h
  · trivial

theorem update_plain (me : Me G) {op} (no : ∀ l, op ≠ .take l) (inbox) {it} (h : Plain it) :
    (me.update op inbox).share it = (me.drawn op inbox).share it := by
  cases it <;> first | cases h | skip
  all_goals cases op <;> first | rfl | exact absurd rfl (no _)

theorem hid_plain (θ : Offsets n) {path r} (no : ∀ l, opAt path r ≠ .take l) {it} (h : Plain it) :
    θ.hid path (r + 1) it = Tw.hidDrawn θ path r it := by
  simp only [Offsets.hid, Tw.hidDrawn]
  cases it <;> first | cases h | skip
  all_goals cases e : opAt path r <;> first | rfl | exact absurd e (no _)

theorem hid_take (θ : Offsets n) {path r l} (e : opAt path r = .take l) (it) :
    θ.hid path (r + 1) it = θ.hid path r ((l.lookup it).elim it .stock) := by
  simp only [Offsets.hid, e]

theorem share_take (F : Full G) {r l} (e : F.op r = .take l) (i it) :
    (F.state (r + 1) i).share it = (F.state r i).share ((l.lookup it).elim it .stock) := by
  rw [Full.state_succ', e]; simp only [Me.update, Me.drawn_none (op := .take l) _ rfl rfl]; rfl

theorem share_plain (sh : Shifted F E θ) {i} (hi : E.Honest i) (r) {it} (h : Plain it) (p) : (F.state r i).share it p =
    (E.state r i).share it p + (G.scheme.one E.H).scale (θ.hid E.path r it) i p := by
  induction r generalizing it with
  | zero => simp [Full.state, Offsets.hid]
  | succ r ih =>
    by_cases t : ∃ l, E.op r = .take l
    · obtain ⟨l, e⟩ := t
      rw [share_take E e, share_take F ((Tw.op_eq sh r).trans e), hid_take θ e]
      exact ih (plain_source h l)
    have no (l) : E.op r ≠ .take l := fun e => t ⟨l, e⟩
    rw [Full.state_succ', Full.state_succ', Tw.op_eq sh, update_plain _ no _ h, update_plain _ no _ h, hid_plain θ no h]
    simp only [Me.drawn, Tw.hidDrawn]
    cases x : (opAt E.path r).draws.zipIdx.find? (·.1.1 = it) with
    | none => exact ih h
    | some e => exact sh.double r i e.2 e.1 hi (Tw.found x) p

theorem big_stock (g : E.Good C P D) {r id A} (m : (Item.stock id, A) ∈ (E.op r).draws) : A = .big := by
  cases e : E.op r <;> simp only [e, Op.draws, List.not_mem_nil] at m
  · obtain ⟨a, i, b, k, -, -, -, ⟨j, -, -, rfl⟩ | ⟨x, B, -, -, rfl⟩ | ⟨extra, c, rfl⟩⟩ := g.place e
    · simp at m
    · simp at m
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨_, -, z⟩ := c.stock m; exact (Prod.mk.inj z).2
      · obtain ⟨_, -, z⟩ := List.mem_map.1 m; exact (Prod.mk.inj z).2.symm
  · simp [results] at m

theorem lookup_map {α : Type} [DecidableEq α] (l : List α) (f : α → Nat) (a) : (l.map fun x => (x, f x)).lookup a = if a ∈ l then some (f a) else none := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases e : a = b
    · subst e; simp
    · have : (a == b) = false := by simpa using e
      simp [List.lookup, this, ih, e]

theorem take_stock (g : E.Good C P D) {r l} (e : E.op r = .take l) (id) : l.lookup (Item.stock id) = none := by
  by_cases z : l = []
  · subst z; rfl
  obtain ⟨a, b, m, -, -, -, rfl⟩ := g.place e fun x => z (Op.take.inj x)
  rw [Paths.takenAt, lookup_map, ite_eq_right]
  unfold needs
  split <;> simp

def pick (ids : List Nat) (v : Nat → K) : Item → K | .stock id => if id ∈ ids then v (ids.idxOf id) else 0 | _ => 0

def offsets (path : List (Op n)) (lead : Fin n) (q : List Nat) (v : Nat → K) : Offsets n where
  o r t i := if i = lead then (opAt path r).draws[t]?.elim 0 fun e => e.2.proj (pick q v e.1) else 0
  z _ _ _ := 0
  x _ _ := false

theorem fits {lead} (h : E.H lead = true) (P q v) : (offsets E.path lead q v).Fits E P where
  o r t i := by
    simp only [offsets]
    by_cases e : i = lead
    · subst e; simp only [h, ite_true]
      cases (opAt E.path r).draws[t]? <;> simp
    · simp only [e, ite_false]
      cases (opAt E.path r).draws[t]? <;> simp
  z r t i := by
    simp only [offsets]
    cases (E.op r).products[t]? <;> simp
  sum _ _ := sum_zero
  x _ _ := nofun

theorem hid_stock (g : E.Good C P D) (lead ids v id r) (h : id ∈ (E.path.take r).flatMap Op.stocked) :
    (offsets E.path lead ids v).hid E.path r (.stock id) = pick ids v (.stock id) := by
  induction r with
  | zero => cases h
  | succ r ih =>
    have old (no : ∀ A, (Item.stock id, A) ∉ (E.op r).draws) : id ∈ (E.path.take r).flatMap Op.stocked := by
      by_cases l : r < E.path.length
      · rw [Paths.take_succ l, List.flatMap_append] at h
        refine (List.mem_append.1 h).resolve_right fun m => ?_
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Op.stocked, List.mem_filterMap] at m
        obtain ⟨⟨it, A⟩, m, x⟩ := m
        cases it <;> simp at x
        exact no A (x ▸ m)
      · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.le_of_not_lt l)] at h
    by_cases t : ∃ l, E.op r = .take l
    · obtain ⟨l, e⟩ := t
      rw [hid_take _ e, take_stock g e]
      exact ih (old fun A m => by simp [e, Op.draws] at m)
    rw [hid_plain _ (fun l e => t ⟨l, e⟩) (it := .stock id) trivial, Tw.hidDrawn]
    cases x : (opAt E.path r).draws.zipIdx.find? (·.1.1 = Item.stock id) with
    | none =>
      refine ih (old fun A m => ?_)
      obtain ⟨t, ht, e⟩ := List.getElem_of_mem m
      have := List.find?_eq_none.1 x (_, t) (List.mk_mem_zipIdx_iff_getElem?.2 (e ▸ List.getElem?_eq_getElem ht))
      simp at this
    | some e =>
      have f := Tw.found x
      have it : e.1.1 = .stock id := by simpa using List.find?_some x
      have b : e.1.2 = .big := big_stock g (r := r) (id := id) (it ▸ List.mem_of_getElem? f)
      rw [Option.elim_some, sum_single lead fun b ne => by simp [offsets, ne]]
      simp [offsets, f, it, b]

/-- The stock items that become the first toss. -/
theorem toss_ids (g : E.Good C P D) {r q p b} (e : E.op r = .toss q p 0 b) : ∃ ids : List Nat, ∀ lead v k, k < p.vars →
    (offsets E.path lead ids v).hid E.path r (.toss q 0 k) = v k := by
  obtain ⟨a, c, x, rfl, rfl, rfl, l, rfl⟩ := g.place e
  let S := C.settings
  have tk := (g.checkAt x).take 0 (by unfold Paths.last; omega)
  have tn : Paths.takenAt S a 0 = ((range (S.plan a).vars).map (Item.toss a.length 0)).map fun it => (it, S.taken a it) := rfl
  let ids := (range (S.plan a).vars).map fun k => S.taken a (.toss a.length 0 k)
  have ti : (opAt E.path (Paths.takeAt S P.inputs a 0)).taken = ids := by rw [tk, tn]; simp [Op.taken, ids]
  have lt : Paths.takeAt S P.inputs a 0 < E.path.length := Nat.lt_trans (Paths.take_lt_main ..) (Paths.lt_of_opAt e)
  have nd : ids.Nodup := ti ▸ (List.sublist_flatten_of_mem (List.mem_map_of_mem (Paths.opAt_mem lt))).nodup (List.flatMap_def ▸ g.fits.taken)
  refine ⟨ids, fun lead v k hk => ?_⟩
  have m : S.taken a (.toss a.length 0 k) ∈ ids := List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have one : (offsets E.path lead ids v).hid E.path (Paths.takeAt S P.inputs a 0 + 1) (.toss a.length 0 k) = v k := by
    rw [hid_take _ tk, tn, lookup_map, ite_eq_left (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩), Option.elim_some,
      hid_stock g _ _ _ _ _ (g.fits.inStock _ _ (ti ▸ m)), pick, ite_eq_left m]
    congr 1
    have : k < ids.length := by simpa [ids] using hk
    rw [show S.taken a (.toss a.length 0 k) = ids[k] by simp [ids]]
    exact nd.idxOf_getElem ..
  rw [Paths.main_even _ _ _ (by omega)]
  cases w : S.parts a (2 * 0)
  · exact one
  · have sp := (g.checkAt x).spreadToss 0 (by omega) w
    exact (hid_plain _ (by rw [sp]; nofun) (it := .toss a.length 0 k) trivial).trans (by rw [Tw.hidDrawn, sp]; exact one)

theorem toss_value (g : E.Good C P D) (all : E.AllHonest) (st : ∀ r, HonestState E r) {r q p s b} (e : E.op r = .toss q p s b) (j) {k}
    (hk : k < p.tossed s) : (G.values j (E.op r) (E.inbox r j)).getD k 0 = value (E.sharing r (.toss q s k)) := by
  have sec {t} (c : (E.op t).core = .toss q p s b) (i k) : E.shown t i k = if k < p.tossed s then E.sharing t (.toss q s k) else fun _ _ => 0 := by
    rw [Full.shown_unforced (Full.forces_of_not_opening (by simp [Op.isOpening, c]) i)]
    have (l : Fin n) : (E.me t l).secrets i (E.op t) = (range (p.tossed s)).map fun k => (E.state t l).share (.toss q s k) := by
      cases o : E.op t <;> simp only [o, Op.core] at c <;> first | cases c | skip
      all_goals rfl
    funext l
    by_cases y : k < p.tossed s <;> simp [Full.secret, this, y, Full.sharing]
  have val {t} (c : (E.op t).core = .toss q p s b) (i k) : G.scheme.valid (E.shown t i k) = true := by
    rw [sec c]; split
    · exact (st t).valid _
    · exact Scheme.valid_zero
  have hs : k < G.shows j (E.op r) := by rw [e]; exact hk
  cases b
  · have c : (E.op r).core = .toss q p s false := by rw [e]; rfl
    have np : (E.op r).parts = false := by rw [e]; rfl
    have ns : (E.op r).isSpread = false := by rw [e]; rfl
    have hg := G.lt_groups g.laws np ns hs
    rw [G.getD_values g.laws _ np ns _ hs, show (E.inbox r j).group (k / G.ν) = _ from funext fun l => Full.group_honest (by rw [e]; rfl) np ns j (all l) hg,
      (g.laws.pack _ fun _ => val c _ _).2]
    simp only [Nat.div_add_mod', sec c, hk, ite_true]
  · have hp : (E.op r).parts = true := by rw [e]; rfl
    obtain ⟨t, rfl, sp⟩ := g.before_parts hp
    have c : (E.op t).core = .toss q p s true := by rw [sp, e]; rfl
    have ha : k / G.scheme.batch < G.groups j (E.op (t + 1)) := G.width_parts hp ▸ G.lt_groups' g.laws hs
    have x := g.laws.extend (fun m => G.scheme.packed fun o => G.scheme.recovered E.H
      (E.shown t j ((k / G.scheme.batch * (G.scheme.d + 1) + m) * G.ν + o))) fun m =>
        (g.laws.pack _ fun _ => by rw [g.lawsH.recover _ (val c _ _)]; exact val c _ _).1
    have gr : (E.inbox (t + 1) j).group (k / G.scheme.batch) = _ := funext fun l => by
      obtain ⟨-, gl, sh, -⟩ := Full.public_spread sp hp l j
      rw [Full.group_parts hp j (all l) ha, g.entry_eq sp (fun _ => .of_valid (val c _ _)) (by rw [(st t).passes, sp])
        (by rw [gl, sp, G.groups_spread j hp]; exact ha), sh]
    rw [G.getD_values_parts g.laws _ hp _ hs, gr, x.2.2, Scheme.unpacked,
      (g.laws.pack _ fun _ => by rw [g.lawsH.recover _ (val c _ _)]; exact val c _ _).2]
    simp only [G.split_batch g.laws]
    rw [g.lawsH.recover _ (val c _ _), sec c, ite_eq_left hk]
    refine congrArg value (funext fun l => ?_)
    rw [Full.sharing, Full.sharing, Full.state_spread sp]

theorem tosses_succ {r q p s b j} (hj : E.Honest j) (e : E.op r = .toss q p s b) :
    (E.state (r + 1) j).tosses q s = fun k => (G.values j (E.op r) (E.inbox r j)).getD k 0 := by
  rw [Tw.state_succ E r hj, e]; simp [Me.update]; rfl

theorem stops_congr (p : Plan) {a b : Nat → K} (h : ∀ k, k < p.vars → a k = b k) : p.stops a = p.stops b := by
  unfold Plan.stops
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.any_eq_true, List.mem_range]
  exact exists_congr fun k => and_congr_right fun m => by rw [h k m]

theorem element_elements (a : Nat → K) {m k} (h : k < m) : element (Three.elements ((range m).map a)) k = a k := by
  simp [h]

theorem rare_toss (ho : OffsetStep) (hs : StateStep) (I : Inst n) (all : ∀ i, I.corrupt i = false) (sent out) {r q p b}
    (e : opAt (I.path out) r = .toss q p 0 b) :
    avg (fun σ => ind (∃ j, (I.full σ (fun _ _ => []) sent out).passes r j = false)) ≤ ((2 ^ 64 + p.vars : Nat) : Rat) / 2 ^ 128 := by
  obtain ⟨shift, hsh⟩ := ho n I
  obtain ⟨lead, hl⟩ := (I.good 0 (fun _ _ => []) sent out).exists_H
  obtain ⟨ids, hid⟩ := toss_ids (I.good 0 (fun _ _ => []) sent out) e
  let δ (v : BitVec (128 * p.vars)) := shift (I.path out) (offsets (I.path out) lead ids (element (toBits v)))
  have move (v) : avg (fun σ => ind (∃ j, (I.full σ (fun _ _ => []) sent out).passes r j = false)) =
      avg (fun σ => ind (∃ j, (I.full (σ ^^^ δ v) (fun _ _ => []) sent out).passes r j = false)) := (Reg.xor_right (δ v) _).symm
  rw [← avg_const (α := BitVec (128 * p.vars)) (avg _), avg_congr move, avg_comm]
  refine avg_le fun σ => ?_
  let E := I.full σ (fun _ _ => []) sent out
  let a (k : Nat) := (I.G.values lead (E.op r) (E.inbox r lead)).getD k 0
  refine Rat.le_trans (avg_mono fun v => ind_mono fun ⟨j, hj⟩ => ?_)
    (Three.Live.rare_any (k := 64) (by decide) (a := Three.elements ((range p.vars).map a)) (by simp))
  have sh := hsh σ (fun _ _ => []) (fun _ _ => []) sent out _ (fits (E := E) hl I.P ids (element (toBits v))) fun _ _ _ => rfl
  have st := hs n _ _ _ _ _ (I.good (σ ^^^ δ v) (fun _ _ => []) sent out) all
  have eF : (I.full (σ ^^^ δ v) (fun _ _ => []) sent out).op r = .toss q p 0 b := e
  rw [(st r).passes, eF] at hj
  simp only [Bool.not_eq_false'] at hj
  rw [(st (r + 1)).tosses j lead, tosses_succ (all lead) eF] at hj
  refine Eq.trans (stops_congr p fun k hk => ?_) hj
  rw [Three.element_xor (by simp), element_elements a hk]
  have gE := I.good σ (fun _ _ => []) sent out
  rw [toss_value (I.good (σ ^^^ δ v) _ sent out) all st eF lead hk]
  show _ + _ = _
  rw [show a k = _ from toss_value gE all (hs n _ _ _ _ _ gE all) e lead hk,
    ← (gE.lawsH.one (element (toBits v) k)).2, ← value_add]
  refine congrArg value (funext fun l => funext fun c => ((share_plain sh (all l) r (it := .toss q 0 k) trivial c).trans ?_).symm)
  rw [← hid lead (element (toBits v)) k hk]; rfl

theorem rare_path (ho : OffsetStep) (hs : StateStep) (I : Inst n) (all : ∀ i, I.corrupt i = false) (sent out) :
    avg (fun σ => ind (∃ r q p b j, opAt (I.path out) r = .toss q p 0 b ∧ (I.full σ (fun _ _ => []) sent out).passes r j = false)) ≤
      (stopWeight (I.path out) : Rat) / 2 ^ 128 := by
  have e : I.path out = (range (I.path out).length).map (opAt (I.path out)) := List.ext_getElem (by simp) fun i a _ => by simp [opAt, a]
  rw [congrArg stopWeight e, stopWeight, List.map_map]
  refine Rat.le_trans (avg_mono fun σ => ind_mono fun hy => ?_)
    (Three.Live.union _ (fun r σ => ∃ q p b j, opAt (I.path out) r = .toss q p 0 b ∧ (I.full σ (fun _ _ => []) sent out).passes r j = false) _
      fun r _ => ?_)
  · obtain ⟨r, q, p, b, j, x, y⟩ := hy
    exact ⟨r, List.mem_range.2 (Nat.lt_of_not_le fun h => by simp [opAt, h] at x), q, p, b, j, x, y⟩
  · by_cases t : ∃ q p b, opAt (I.path out) r = .toss q p 0 b
    · obtain ⟨q, p, b, t⟩ := t
      simp only [Function.comp, t]
      exact Rat.le_trans (avg_mono fun σ => ind_mono fun ⟨_, _, _, j, _, y⟩ => ⟨j, y⟩) (rare_toss ho hs I all sent out t)
    · exact Three.Live.never (fun σ ⟨q, p, b, _, x, _⟩ => t ⟨q, p, b, x⟩) _

end Rare
open Rare

theorem rarelyStops_of (ho : OffsetStep) (hc : CoupleStep) (hs : StateStep) (hp : StopStep) : RarelyStops := by
  intro n G P choice D ident w laws valid hw
  obtain ⟨N, hN⟩ := bounded_path (choice ident) P.inputs
  refine ⟨N, fun input h f E i all => ?_⟩
  let I : Inst n := ⟨G, P, choice ident, D, laws, valid, E.corrupt, by simp [Members.size, show E.corrupt = fun _ => false from funext all], fun _ _ _ => false⟩
  obtain ⟨Ψ, reg, hΨ⟩ := hc n I input (sentOf h) fun i x => by simp [I, all] at x
  simp only [Prog.prob_eq, Prog.expect_bind, Prog.expect_bits, Prog.expect_pure]
  refine (by grind : ∀ a b c : Rat, a = b → a ≤ c → b ≤ c) _ _ _ (reg _) ?_
  rw [avg_prod]
  refine avg_le fun c => Rat.le_trans (Rat.le_trans (avg_mono fun σ => ind_mono fun s => ?_) (rare_path ho hs I all (sentOf h)
      (G.roles.only E.corrupt (P.run (I.inputs input (sentOf h)) c))))
    (div_le_div_right' (Rat.pow_nonneg (by decide)) (Rat.natCast_le_natCast.2 (hw _ (Rep3.Three.Paths.follow_branch ..))))
  obtain ⟨coins, θ, -, sh, bal⟩ := hΨ c σ
  obtain ⟨r, q, p, b, j, e, x⟩ := hp n I E choice ident input N h (Ψ (c, σ)) c rfl all rfl (fun _ => hN _) f coins i (by
    revert s
    cases (E.real (protocol G P.inputs choice) G.ids (cut G.ids D (Ψ (c, σ))) h).status i <;> simp)
  refine ⟨r, q, p, b, j, e, Eq.trans (Tw.passes_eq sh ?_ (bal.quiet r) ?_ j).symm x⟩
  · exact twinStep _ _ _ _ _ _ _ _ (I.good ..) sh r fun s _ => bal.quiet s
  · exact (congrArg Tw.Plain e).mpr trivial

end Faest.Shamir
