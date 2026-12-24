import Refine.Seed.Proof.BatchTop.Machine.Notes
import Refine.Seed.Proof.BatchTop.Machine.ReplayGen

/-! # The replay on both sides -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Plan Env Member Body Ctx Step Inbox Got Post Part Point Dealing Slot Host Scene Act active nameOf
  runOf frameOf countedOf seedOf context view under catchUp recorded seedsIn joinsIn trueDeal trueShare trueSlices trueRead
  keyPair capsule streamTo sharing parts dealing checked nodes valuesOf maskedOf extract slices note late)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (Wide rising parties present following packF unpackF setOfPoints words octets numbers sourceOf)
open _root_.Refine.Seed.SessionTop (Block ofBlock toBlock Posts fit vec ringOf ran Ct Vk Msg ctBytes tabled decoded)
open _root_.Refine.Seed.SessionTop.Proof.Machine (Bytes)
open _root_.Refine.Seed.Batch.Proof (Inv Core Many Joined Noted Under)
attribute [local irreducible] rising ofBlock toBlock List.ofFn vec keysWidth ranks squaresList
open _root_.Refine.Seed.Batch.Proof (catchUp_shape active_planOf mem_committee_parties last_some spread_fst width_pos noted_bytes
  contexts_reveal joinsAfter)

variable {st : setup.Setup} {G : Given st}

theorem find_first {α β : Type} {_ : DecidableEq β} {g : α → β} {l k : List α} {p : α} (hp : p ∈ l) (h : ∀ u ∈ l, g u = g p → u = p) :
    (l ++ k).find? (g · = g p) = some p := by
  rw [List.find?_append]
  rcases e : l.find? (g · = g p) with _ | u
  · simpa using List.find?_eq_none.1 e p hp
  · rw [h u (List.mem_of_find?_eq_some e) (by simpa using List.find?_some e)]; rfl

namespace Setting
variable {S : Setting G}

/-- The state that has noted the late posts, and the joins under which the replay runs. -/
abbrev n (S : Setting G) := catchUp S.q S.m S.i
abbrev nA (S : Setting G) := catchUp S.qA S.d S.iA
abbrev J (S : Setting G) := (host S.y).listed S.m S.i
theorem n_shape : ∃ a d, S.n = { S.m with joins := joinsAfter S.q S.m S.i, seen := a, twice := d } :=
  let ⟨a, d, e, _⟩ := catchUp_shape S.q S.m S.i; ⟨a, d, e⟩
theorem n_batch : S.n.batch = S.m.batch := by obtain ⟨_, _, e⟩ := n_shape (S := S); rw [e]
theorem n_out : S.n.out = S.m.out := by obtain ⟨_, _, e⟩ := n_shape (S := S); rw [e]
theorem n_last : S.n.last = S.m.last := by obtain ⟨_, _, e⟩ := n_shape (S := S); rw [e]
theorem n_squares : S.n.squares = S.m.squares := by obtain ⟨_, _, e⟩ := n_shape (S := S); rw [e]
theorem n_active : active S.q S.n = S.A := by rw [q_active, n_out]
theorem tb_eq : S.tb = tB S.y S.m S.J := rfl
theorem qA_eq : S.qA = pA S.m S.H (if S.m.went then keysWidth (st := st) (S.m.squares.getD 0) else width st) := rfl

variable (f : S.Fine) (ap : S.Apart) (hl : S.m.last = some .reveal)
include hl
theorem J_eq : S.J = (frameOf S.q S.n).joins := by
  unfold J Host.listed
  rw [if_neg (by rw [hl]; simp), if_pos hl]
theorem frame_B : frameOf S.q S.n = frB S.m S.J := by
  rw [J_eq hl]
  unfold frameOf
  rw [n_active, q_nameOf, n_batch, n_out]
theorem H_reveal : S.H = callsOf S.T S.Nm (fresh S.T S.Nm S.vk S.j S.b S.y S.g ++ S.g.known) S.m S.y S.J
    (trueRead S.q S.tb S.n (seedsIn S.q S.m S.X)) (junk S.T S.Nm S.vk S.j S.b S.y S.g) S.sk S.j := by
  unfold H callsAt
  dsimp only
  rw [if_pos hl]
theorem fresh_mem {l r s p} (h1 : l ∈ S.A) (h2 : seedsIn S.q S.m S.X l = some s)
    (h3 : parts S.q S.tb (frameOf S.q S.n) l s r = some p) : p ∈ fresh S.T S.Nm S.vk S.j S.b S.y S.g := by
  unfold fresh
  dsimp only
  rw [if_pos hl]
  refine List.mem_flatMap.2 ⟨l, mem_committee_parties.1 (mem_sdiff.1 h1).1, List.mem_filterMap.2 ⟨r, ?_, ?_⟩⟩
  · have h4 := h3
    unfold parts at h4
    have : r ∈ active S.q S.n := (SessionTop.Proof.Machine.in_erase.1 (Option.ite_none_right_eq_some.1 h4).1).2
    rw [n_active] at this
    exact mem_committee_parties.1 (mem_sdiff.1 this).1
  · exact (congrArg (Option.bind · _) h2).trans h3

include f
theorem not_went : S.m.went = false := by
  have := (f.good.inv S.c f.batch f.left).went
  rw [last_some (m := down S.h S.T S.Nm [] S.m S.t S.j) hl] at this
  exact this
theorem nA_eq : S.nA = { S.dn S.n with twice := S.nA.twice } := catchUp_seen f hl
theorem nA_active : active S.qA S.nA = S.A := by
  rw [nA_eq f hl, active_planOf]
  show committee st \ S.n.out = _
  rw [n_out]
theorem nA_name : nameOf S.qA S.nA = S.Nm (S.m.batch, S.m.out) := by
  rw [nA_eq f hl]; exact name_down f n_batch n_out
theorem nA_joins : S.nA.joins = S.n.joins.map joinsDown := by rw [nA_eq f hl]; rfl

theorem trueKey_down (l : F) (s : Key) :
    (keyPair S.qA (tables S.H st) (nameOf S.qA (catchUp S.qA S.d S.iA)) l s).1 =
      ofBlock (keyPair S.q S.tb (nameOf S.q S.m) l s).1 := key_is (H_reveal hl) f.ok _ l s

variable (hj : (catchUp S.q S.m S.i).joins.isSome)
include hj
omit f in
theorem joins_J : S.n.joins = some S.J := by
  obtain ⟨L, e⟩ := Option.isSome_iff_exists.1 hj
  rw [J_eq hl, e]
  unfold frameOf
  rw [e]; rfl
theorem joined_J : Joined S.H S.A (joinsDown S.J) := catchUp_joined f hl _ (joins_J hl hj)
theorem frame_A : frameOf S.qA S.nA = frA S.Nm S.m S.J := by
  unfold frameOf
  rw [nA_active f hl, nA_name f hl, nA_joins f hl, joins_J hl hj]; rfl
include ap
theorem dealing_true {l s} (h : l ∈ S.A) (hs : seedsIn S.q S.m S.X l = some s) :
    dealing S.qA (tables S.H st) (frameOf S.qA S.nA) l s = dealing S.q S.tb (frameOf S.q S.n) l s := by
  rw [frame_A f hl hj, qA_eq]
  refine (dealing_down (H_reveal hl) f.ok (many f (by simp [hl])) (joined_J f hl hj) h (.inr (.inr hl)) s
    fun r p hp => ?_).trans (by rw [frame_B hl, tb_eq])
  have hm : p ∈ fresh S.T S.Nm S.vk S.j S.b S.y S.g := fresh_mem hl h hs (by rw [frame_B hl]; exact hp)
  exact find_first hm fun u hu e => ap.twins u hu p hm e

theorem trueDeal_down {l} (h : l ∈ S.A) :
    trueDeal S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l =
      trueDeal S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m S.X) l := by
  unfold trueDeal
  rw [seeds_down f hl]
  rcases e : seedsIn S.q S.m S.X l with _ | s
  · rfl
  · exact congrArg some (dealing_true f ap hl hj h e)
theorem trueShare_down (l : F) {i} (h : i ∈ S.A) :
    trueShare S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l i =
      (trueShare S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m S.X) l i).map (cutShares (#S.A)) := by
  have hA := many f (by simp [hl])
  have hJ := joined_J f hl hj
  unfold trueShare
  rw [seeds_down f hl]
  rcases e : seedsIn S.q S.m S.X i with _ | s
  · rfl
  rcases seedsIn S.q S.m S.X l with _ | s'
  · rfl
  simp only [Option.bind_some]
  rw [dealing_true f ap hl hj h e, frame_A f hl hj, frame_B hl, qA_eq, tb_eq]
  split
  · exact congrArg some (funext fun κ => congrArg Prod.fst (sharing_down (H_reveal hl) f.ok hA hJ h s κ i))
  rw [parts_down (H_reveal hl) f.ok hA hJ h]
  rcases g : parts S.q (tB S.y S.m S.J) (frB S.m S.J) i s l with _ | p
  · rfl
  · exact checked_cut (H_reveal hl) f.ok hA hJ h _ l s' (parts_shape (H_reveal hl) f.ok hA hJ h s l g).1
theorem trueShare_all (l i : F) :
    trueShare S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) l i =
      (trueShare S.q S.tb S.n (seedsIn S.q S.m S.X) l i).map (cutShares (#S.A)) := by
  by_cases h : i ∈ S.A
  · exact trueShare_down f ap hl hj l h
  · have : seedsIn S.q S.m S.X i = none := if_neg (by rwa [q_active])
    unfold trueShare
    rw [seeds_down f hl, this]; rfl
theorem trueSlices_down (l r : F) :
    trueSlices S.qA (tables S.H st) (catchUp S.qA S.d S.iA) (seedsIn S.qA S.d S.XA) l r =
      trueSlices S.q S.tb (catchUp S.q S.m S.i) (seedsIn S.q S.m S.X) l r := by
  unfold trueSlices
  rw [nA_active f hl, n_active, funext (trueShare_all f ap hl hj l), qA_eq]
  exact congrArg (slices S.A · r) (maskedOf_cut f.ok _ S.A _)

/-! ## What the replay compares -/

omit ap hj hl f in
theorem ctxDown_n : ctxDown S.Nm S.n = ctxDown S.Nm S.m := funext fun k => by
  cases k <;> simp only [ctxDown, n_out]
omit ap hj hl f in
theorem bodyA_n (s l x) : bodyA S.T S.y S.n S.j s l x = bodyA S.T S.y S.m S.j s l x :=
  (body_is (H := rest S.T S.Nm S.y S.m 0 S.j) (u := bare S.n) rfl rfl (.inr rfl) l rfl).symm.trans
    (body_is rfl n_out (.inr n_squares) l rfl)

omit ap hj in
/-- What the replay's state has noted of l's post of the step s, on both sides. -/
theorem seen_rel (s : Step) (l : F) : (S.n.seen s l = none ∧ S.nA.seen s l = none) ∨ ∃ k x, Own S.m k ∧ Bytes x.body ∧
    (S.trailTo S.n).first s l = some x ∧ S.n.seen s l = some (k, bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x)) ∧
    S.nA.seen s l = some (ctxDown S.Nm S.m k, bodyA S.T S.y S.m S.j s l x) := by
  have hA : S.nA.seen s l = (S.n.seen s l).bind fun y => (S.t.first s l <|> S.P s l).map fun x =>
      (ctxDown S.Nm S.m y.1, bodyA S.T S.y S.m S.j s l x) := by
    rw [nA_eq f hl, ← ctxDown_n, ← funext (bodyA_n s l)]
    unfold dn
    rw [down_known]
    rfl
  have hT : (S.trailTo S.n).first s l = (S.t.first s l <|> if (S.n.seen s l).isSome then S.P s l else none) := by
    unfold Setting.trailTo BatchTop.trailTo
    rw [if_neg (by rw [n_last, hl]; simp)]
  obtain ⟨a, b⟩ := notes_catchUp f hl s l
  rcases e : S.t.first s l with _ | x
  · rcases b e with b | ⟨x, hx, -, -, b⟩
    · exact .inl ⟨b, by rw [hA, b]; rfl⟩
    · exact .inr ⟨_, x, own_context f s, (P_bytes f.bytes hx).1, by rw [hT, e, b, show S.P s l = _ from hx]; rfl, b,
        by rw [hA, e, b, show S.P s l = _ from hx]; rfl⟩
  · obtain ⟨k, o, b⟩ := f.good.seen s l x e
    obtain ⟨-, _, -, nt, -⟩ := (f.good.inv S.c f.batch f.left).first s l x e
    have b' := (a x e).trans b
    exact .inr ⟨k, x, o, noted_bytes nt, by rw [hT, e]; rfl, b', by rw [hA, e, b']; rfl⟩

omit ap hj hl f in
theorem pair_iff {k c : Ctx (τ G)} (hk : Own S.m k) (hc : Own S.m c) {u v : Body F (types st)} {U V : Body F (τ G)}
    (h : u = v ↔ U = V) : (ctxDown S.Nm S.m k, u) = (ctxDown S.Nm S.m c, v) ↔ (k, U) = (c, V) := by
  rw [Prod.mk.injEq, Prod.mk.injEq, h]
  exact and_congr_left' ⟨ctxDown_inj hk hc, congrArg _⟩

omit ap hj in
theorem compare_down {s} {c : Ctx (τ G)} (hc : Own S.m c) {b b'} (h2 : ∀ l ∈ S.A, b l = none ↔ b' l = none)
    (h3 : ∀ l ∈ S.A, ∀ x ∈ (S.trailTo S.n).first s l, Bytes x.body → ∀ y ∈ b l, ∀ y' ∈ b' l,
      bodyA S.T S.y S.m S.j s l x = y ↔ bodyUp S.h x.id l (bodyA S.T S.y S.m S.j s l x) = y') :
    _root_.Seed.Phase.compare S.qA S.nA s (ctxDown S.Nm S.m c) b = _root_.Seed.Phase.compare S.q S.n s c b' := by
  refine compare_congr ((nA_active f hl).trans n_active.symm) (fun l _ => ?_) (fun l h => h2 l (n_active ▸ h))
    fun l h u hu u' hu' y hy y' hy' => ?_
  all_goals rcases seen_rel f hl s l with ⟨a, d⟩ | ⟨k, x, o, hb, t, a, d⟩
  · simp [a, d]
  · simp [a, d]
  · rw [a] at hu'; cases hu'
  · rw [a] at hu'; rw [d] at hu
    cases hu; cases hu'
    exact pair_iff o hc (h3 l (n_active ▸ h) x t hb y hy y' hy')

omit ap hj in
theorem joins_down : _root_.Seed.Phase.compare S.qA S.nA .join (.name (nameOf S.qA S.nA))
      (fun l => (seedsIn S.qA S.d S.XA l).map fun s => .join (keyPair S.qA (tables S.H st) (nameOf S.qA S.nA) l s).1) =
    _root_.Seed.Phase.compare S.q S.n .join (.name (nameOf S.q S.n))
      fun l => (seedsIn S.q S.m S.X l).map fun s => .join (keyPair S.q S.tb (nameOf S.q S.n) l s).1 := by
  have en : nameOf S.q S.n = nameOf S.q S.m := by rw [q_nameOf, q_nameOf, n_batch, n_out]
  have ec : Ctx.name (nameOf S.qA S.nA) = ctxDown S.Nm S.m (.name (nameOf S.q S.m)) := by rw [nA_name f hl]; rfl
  simp only [trueKey_down f hl]
  rw [ec, en, seeds_down f hl]
  refine compare_down f hl (fun n e => (Ctx.name.inj e).symm) (fun l _ => by simp) fun l _ x _ hb y hy y' hy' => ?_
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hy'
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  unfold bodyA bodyOf
  dsimp only
  split
  · rename_i c
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [e]; exact congrArg Body.join (SessionTop.Proof.Machine.toBlock_ofBlock _)
    · rw [← Body.join.inj e]; exact congrArg Body.join (SessionTop.Proof.Machine.ofBlock_toBlock hb c.1).symm
  · exact iff_of_false nofun nofun

omit ap in
theorem run_A : runOf S.qA S.nA = (runOf S.q S.n, S.A) := by
  obtain ⟨a, b⟩ := run_dn f n_batch n_out (catchUp_joined f hl)
  rw [nA_eq f hl]
  exact Prod.ext a (b hj)

theorem deals_down : _root_.Seed.Phase.compare S.qA S.nA .deal (.run (runOf S.qA S.nA))
      (fun i => (trueDeal S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) i).map .deal) =
    _root_.Seed.Phase.compare S.q S.n .deal (.run (runOf S.q S.n))
      fun i => (trueDeal S.q S.tb S.n (seedsIn S.q S.m S.X) i).map .deal := by
  rw [run_A f hl hj]
  refine compare_down f hl (c := .run (runOf S.q S.n)) nofun (fun l h => by rw [trueDeal_down f ap hl hj h]; simp)
    fun l h x _ _ y hy y' hy' => ?_
  rw [Option.mem_def, trueDeal_down f ap hl hj h] at hy
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.1 hy'
  obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
  generalize bodyA S.T S.y S.m S.j .deal l x = u
  cases u
  case deal => exact ⟨fun e => by cases e; rfl, fun e => by cases e; rfl⟩
  all_goals exact iff_of_false nofun nofun

omit ap hj in
theorem entry_down (l i : F) : _root_.Seed.Phase.entry S.nA l i = _root_.Seed.Phase.entry S.n l i := by
  unfold _root_.Seed.Phase.entry
  rcases seen_rel f hl .state l with ⟨a, d⟩ | ⟨k, x, -, -, -, a, d⟩ <;> rw [a, d]
  generalize bodyA S.T S.y S.m S.j .state l x = u
  cases u <;> rfl

theorem trueId_down {i} (h : i ∈ S.A) : _root_.Seed.Phase.trueId S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) i =
    _root_.Seed.Phase.trueId S.q S.tb S.n (seedsIn S.q S.m S.X) i := by
  unfold _root_.Seed.Phase.trueId
  rw [trueDeal_down f ap hl hj h, run_A f hl hj]
  unfold trueDeal
  rcases seedsIn S.q S.m S.X i with _ | s
  · rfl
  have hA := many f (by simp [hl])
  rw [frame_B hl]
  exact congrArg some (id_is (H_reveal hl) f.ok hA h _
    (dealing_canon (H_reveal hl) f.ok hA (joined_J f hl hj) h s))

theorem share_isSome (l i : F) : (trueShare S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) l i).isSome =
    (trueShare S.q S.tb S.n (seedsIn S.q S.m S.X) l i).isSome := by
  rw [trueShare_all f ap hl hj, Option.isSome_map]

omit ap hj in
theorem unseen_iff (s l) : S.nA.seen s l = none ↔ S.n.seen s l = none := by
  rcases seen_rel f hl s l with ⟨a, d⟩ | ⟨k, x, -, -, -, a, d⟩ <;> simp [a, d]

theorem statements_down : _root_.Seed.Phase.statements S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) =
    _root_.Seed.Phase.statements S.q S.tb S.n (seedsIn S.q S.m S.X) := by
  refine statements_congr (a := id) (a' := id) Function.injective_id Function.injective_id
    ((nA_active f hl).trans n_active.symm) (fun i h => ?_) (fun l i => ?_) (share_isSome f ap hl hj) (unseen_iff f hl _)
  · rw [trueId_down f ap hl hj (n_active ▸ h)]
  · rw [entry_down f hl]

omit ap hj in
theorem gather_iff (r z) : (∃ c, S.nA.seen .gather r = some (c, .gather z)) ↔ ∃ c, S.n.seen .gather r = some (c, .gather z) := by
  rcases seen_rel f hl .gather r with ⟨a, d⟩ | ⟨k, x, -, -, -, a, d⟩ <;> rw [a, d]
  · simp
  generalize bodyA S.T S.y S.m S.j .gather r x = u
  cases u
  case gather => exact ⟨fun ⟨_, e⟩ => ⟨k, by cases e; rfl⟩, fun ⟨_, e⟩ => ⟨_, by cases e; rfl⟩⟩
  all_goals exact iff_of_false (fun ⟨_, e⟩ => nomatch e) fun ⟨_, e⟩ => nomatch e

theorem results_down : _root_.Seed.Phase.results S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) =
    _root_.Seed.Phase.results S.q S.tb S.n (seedsIn S.q S.m S.X) := by
  have e1 : trueRead S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) = trueRead S.q S.tb S.n (seedsIn S.q S.m S.X) :=
    read_is (H_reveal hl) _ _
  have e2 : ∀ r, _root_.Seed.Phase.result (τ := types st) S.A
      (trueSlices S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) · r) =
      _root_.Seed.Phase.result (τ := τ G) S.A (trueSlices S.q S.tb S.n (seedsIn S.q S.m S.X) · r) := fun r => by
    rw [funext fun l => trueSlices_down f ap hl hj l r]; rfl
  refine results_congr ((nA_active f hl).trans n_active.symm) (unseen_iff f hl _) (fun r => ?_) (fun r => ?_) fun r => ?_
  · rw [n_active, e2]
  · rw [n_active, e1, e2]
    exact ⟨fun ⟨c, z, a, d⟩ => let ⟨c, a⟩ := (gather_iff f hl r _).1 ⟨c, a⟩; ⟨c, z, a, d⟩,
      fun ⟨c, z, a, d⟩ => let ⟨c, a⟩ := (gather_iff f hl r _).2 ⟨c, a⟩; ⟨c, z, a, d⟩⟩
  · rw [e1]
    exact ⟨fun ⟨c, z, a⟩ => let ⟨c, a⟩ := (gather_iff f hl r _).1 ⟨c, a⟩; ⟨c, z, a⟩,
      fun ⟨c, z, a⟩ => let ⟨c, a⟩ := (gather_iff f hl r _).2 ⟨c, a⟩; ⟨c, z, a⟩⟩

omit ap hj hl f in
theorem sliceUp_iff {h : In (frame G).toCore Dig → Dig} (hm : (marks h).Nodup) (d : Dig) :
    (∀ e, e ∉ (marks h).take 3 → (d = e ↔ sliceUp h d = e)) ∧
    (d ≠ h (.part (some (failing G))) → (d = h (.part none) ↔ sliceUp h d = h (.slice none))) := by
  simp only [marks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.take_succ_cons, List.take_zero]
    at hm ⊢
  obtain ⟨⟨m1, m2, -⟩, ⟨m3, -⟩, -⟩ := hm
  unfold sliceUp
  refine ⟨fun e ⟨e1, e2, e3⟩ => ?_, fun e => ?_⟩ <;> split_ifs with a b
  · exact iff_of_false (fun k => a.elim (e1 <| k ▸ ·) (e2 <| k ▸ ·)) (Ne.symm e3)
  · exact iff_of_false (fun k => e3 (k ▸ b)) (Ne.symm e1)
  · rfl
  · exact iff_of_true (a.resolve_right e) rfl
  · exact iff_of_false (fun k => a (.inl k)) m2
  · exact iff_of_false (fun k => a (.inl k)) b

omit ap in
theorem spreads_down (calm : S.Calm) :
    _root_.Seed.Phase.compare S.qA S.nA .spread (.counted (recorded S.qA S.nA))
      (fun l => some (.spread fun r => S.qA.slice (trueSlices S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) l r))) =
    _root_.Seed.Phase.compare S.q S.n .spread (.counted (recorded S.q S.n))
      fun l => some (.spread fun r => S.q.slice (trueSlices S.q S.tb S.n (seedsIn S.q S.m S.X) l r)) := by
  have ap := calm.toApart
  rw [recorded_down f hl]
  simp only [trueSlices_down f ap hl hj]
  refine compare_down f hl (c := .counted (recorded S.q S.n)) nofun (fun l h => by simp) fun l h x hx _ y hy y' hy' => ?_
  cases hy; cases hy'
  have sp := calm.special hl l x hx
  have ag := ap.again hl l
  generalize hs : trueSlices S.q S.tb S.n (seedsIn S.q S.m S.X) l = sl at sp ag
  have s1 : ∀ r ∈ S.A, ∃ z, sl r = some z := fun r hr => by
    rw [← hs]; unfold trueSlices slices; rw [n_active]; exact ⟨_, if_pos hr⟩
  have s2 : ∀ r ∉ S.A, sl r = none := fun r hr => by
    rw [← hs]; unfold trueSlices slices; rw [n_active]; exact if_neg hr
  have eA : ∀ r, S.qA.slice (sl r) = .inl (if r ∈ S.A then S.h (.slice (sl r)) else S.h (.part none)) := fun r => by
    rw [qA_eq, not_went f hl, if_neg Bool.false_ne_true]
    refine congrArg Sum.inl ?_
    by_cases w : r ∈ S.A
    · obtain ⟨z, e⟩ := s1 r w
      rw [e, if_pos w]
      exact slice_is (H_reveal hl) f.ok (by simp [hl]) (by rw [not_went f hl]; rfl) (width_pos f.ok.2.2.1)
        (fun _ => not_went f hl) fun c hc => absurd c.isLt (not_lt.2 hc)
    · rw [s2 r w, if_neg w]; exact part_nil (H_reveal hl)
  have z0 : (0 : F) ∉ committee st := fun k => by
    have := (Batch.Proof.mem_committee' f.ok.2.1.2.1).1 k
    simp at this
  have m3 := ap.marks
  simp only [marks, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at m3
  by_cases c : x.parts.length = st.n.val
  swap
  · have : bodyA S.T S.y S.m S.j .spread l x = .malformed .spread x.id := by
      unfold bodyA bodyOf; dsimp only; rw [if_pos c]
    rw [this]
    exact iff_of_false nofun nofun
  have dn : ∀ r ∉ committee st, Batch.digestsOf (reading S.h S.T [] S.m) st x.parts r = S.h (.part none) := fun r hr => by
    unfold Batch.digestsOf Session.digestsOf
    rw [if_neg (mt mem_committee_parties.2 hr)]
    simp [reading, partIn, partUp]
  unfold bodyA
  rw [spread_fst c]
  generalize Batch.digestsOf (reading S.h S.T [] S.m) st x.parts = d at dn
  generalize hy : (fun r : F => if r = 0 ∧ x.body ≠ [] then (Sum.inr x.id : Dig ⊕ Dig) else .inl (d r)) = y
  simp only [bodyUp, Body.spread.injEq, q_slice, eA]
  by_cases k : (y 0).isRight ∨ ∃ r ∈ committee st, y r = .inl (S.h (.part (some (failing G))))
  · refine iff_of_false (fun e => ?_) fun e => ?_
    · rw [e] at k
      rcases k with k | ⟨r, -, k⟩
      · cases k
      · replace k := Sum.inl.inj k
        split at k
        · obtain ⟨z, e⟩ := s1 r ‹_›
          exact ag r z e (by rw [← e, k]; simp [marks])
        · exact m3.1.1 k
    · have := congrFun e l
      rw [if_neg (not_not.2 (mem_sdiff.1 h).1), if_pos ⟨rfl, k⟩] at this
      exact sp this
  have b : x.body = [] := by_contra fun b => k (.inl (by rw [← hy]; simp [b]))
  have ey : ∀ r, y r = .inl (d r) := fun r => by rw [← hy]; simp [b]
  rw [funext_iff, funext_iff]
  refine forall_congr' fun r => ?_
  rw [ey r, Sum.inl.injEq]
  by_cases a : r ∈ committee st
  swap
  · have : r ∉ S.A := fun w => a (mem_sdiff.1 w).1
    rw [if_neg this, if_pos a, s2 r this]
    exact iff_of_true (dn r a) rfl
  rw [if_neg (not_not.2 a), if_neg (c := r = l ∧ _) fun w => k w.2]
  by_cases w : r ∈ S.A
  · obtain ⟨z, e⟩ := s1 r w
    rw [if_pos w, e]
    exact (sliceUp_iff ap.marks (d r)).1 _ (ag r z e)
  · rw [if_neg w, s2 r w]
    exact (sliceUp_iff ap.marks (d r)).2 fun u => k (.inr ⟨r, a, by rw [ey, u]⟩)

omit ap hj hl f in
theorem second_iff {τ : _root_.Seed.Phase.Types} {z0 z1 : τ.Junk} (h01 : z0 ≠ z1) {k : Ctx τ} {s : Step}
    {o : Option Log.Message} {g : Log.Message → Got F τ} {p : Log.Message → Prop} {i0 : DecidablePred p}
    {i1 : ∀ x, Decidable ((g x).1 = .malformed s z0)} {i : DecidablePred fun x : Ctx τ × Got F τ => x.1 = k}
    {i' : DecidablePred fun x : Ctx τ × Body F τ => x.1 = k} :
    (∃ a ∈ ((o.map fun x => (k, g x)).filter fun x => @decide (x.1 = k) (i x)).map (·.2),
      ∃ b ∈ (((o.filter fun x => @decide (p x) (i0 x)).map fun x =>
        (k, @ite _ ((g x).1 = .malformed s z0) (i1 x) (Body.malformed s z1) (.malformed s z0))).filter
        fun x => @decide (x.1 = k) (i' x)).map (·.2), a.1 ≠ b) ↔ ∃ x ∈ o, p x := by
  rcases o with _ | x
  · simp
  by_cases c : p x
  · by_cases e : (g x).1 = .malformed s z0 <;> simp [c, e, h01, Option.filter]
  · simp [c, Option.filter]

omit ap hj in
theorem two_down : {l ∈ active S.qA S.d | ∃ a ∈ (view S.qA S.d S.iA).1 .reveal l, ∃ b ∈ (view S.qA S.d S.iA).2 .reveal l, a.1 ≠ b} =
    {l ∈ active S.q S.m | ∃ a ∈ (view S.q S.m S.i).1 .reveal l, ∃ b ∈ (view S.q S.m S.i).2 .reveal l, a.1 ≠ b} := by
  have kA : S.KA .reveal = context S.qA S.d .reveal := (contexts_reveal (m := S.d) hl S.b).2.2.1
  have kB : S.K .reveal = context S.q S.m .reveal := by
    unfold K contexts
    dsimp only
    rw [if_neg (not_not.2 hl), if_neg (by simp)]
    obtain ⟨_, _, e, -⟩ := catchUp_shape S.q S.m (inboxAt S.h S.T S.Nm S.vk S.g.known S.m S.t S.j S.b (context S.q S.m))
    exact (congrArg (context S.q · .reveal) e).trans rfl
  have rd : Reads S.m .reveal := ⟨_, hl, .inl rfl⟩
  have h01 : ∀ n, 0 < n → (0 : Fin n → Fin 256) ≠ 1 := fun n h e => by cases congrFun e ⟨0, h⟩
  rw [active_planOf, q_active, active_d]
  refine filter_congr fun l _ => ?_
  have a := posts_alike f rd (context_digest f rd) l
  unfold view under
  dsimp only
  rw [← kA, ← kB]
  refine (second_iff (τ := types st) (h01 48 (by norm_num))).trans
    (Iff.trans ?_ (second_iff (τ := τ G) (h01 32 (by norm_num))).symm)
  change (∃ x ∈ S.PA .reveal l, _) ↔ ∃ x ∈ S.P .reveal l, _
  change (S.PA .reveal l).map strip = (S.P .reveal l).map strip at a
  generalize S.PA .reveal l = u at a ⊢
  generalize S.P .reveal l = v at a ⊢
  rcases u with _ | x <;> rcases v with _ | x'
  · simp
  · cases a
  · cases a
  · have e : strip x = strip x' := Option.some.inj a
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    rw [show x.twice = x'.twice from (congrArg Log.Message.twice e :), show x.id = x'.id from (congrArg Log.Message.id e :)]

omit ap hj in
theorem replay_down (calm : S.Calm) (two : Finset F) :
    _root_.Seed.Phase.replay S.qA (tables S.H st) S.nA (seedsIn S.qA S.d S.XA) two =
      _root_.Seed.Phase.replay S.q S.tb S.n (seedsIn S.q S.m S.X) two := by
  refine replay_congr ((nA_active f hl).trans n_active.symm) (congrArg (·.twice) (catchUp_down f calm.repeats hl)) rfl
    (fun l => ?_) (joins_down f hl) (by rw [nA_joins f hl]; simp) fun hj => ?_
  · rcases seen_rel f hl .join l with ⟨a, d⟩ | ⟨k, x, -, -, -, a, d⟩ <;> rw [a, d]
    · simp
    generalize bodyA S.T S.y S.m S.j .join l x = u
    cases u
    case malformed => exact ⟨fun ⟨_, _, e⟩ => ⟨k, _, by cases e; rfl⟩, fun ⟨_, _, e⟩ => ⟨_, _, by cases e; rfl⟩⟩
    all_goals exact iff_of_false (fun ⟨_, _, e⟩ => nomatch e) fun ⟨_, _, e⟩ => nomatch e
  · have hj : S.n.joins.isSome := Option.ne_none_iff_isSome.1 hj
    exact ⟨deals_down f calm.toApart hl hj, statements_down f calm.toApart hl hj, share_isSome f calm.toApart hl hj,
      spreads_down f hl hj calm, results_down f calm.toApart hl hj⟩

omit ap hj in
theorem blame_rel (calm : S.Calm) :
    S.Rel (_root_.Seed.Phase.blame S.qA (tables S.H st) S.d S.iA) (_root_.Seed.Phase.blame S.q S.tb S.m S.i) := by
  have tw : S.m.twice ⊆ active S.q S.m := by rw [q_active]; exact (f.good.inv S.c f.batch f.left).twice
  have e := replay_down f hl calm
  unfold _root_.Seed.Phase.blame
  dsimp only
  rw [two_down f hl, e]
  generalize ht : {l ∈ active S.q S.m | ∃ a ∈ (view S.q S.m S.i).1 .reveal l, ∃ b ∈ (view S.q S.m S.i).2 .reveal l, a.1 ≠ b} = two
  have sub := replay_sub (H := S.tb) (sd := seedsIn S.q S.m S.X) (two := two) (catchUp_twice (x := S.i) tw)
    (by rw [n_active, ← ht]; exact (filter_subset _ _).trans (q_active _).subset)
  rw [n_active] at sub
  generalize _root_.Seed.Phase.replay S.q S.tb S.n (seedsIn S.q S.m S.X) two = y at sub
  by_cases c : ¬ S.q.timely ∧ ¬ y.2.2 ⊆ y.1
  · rw [if_pos c, if_pos (by exact c)]
    exact ⟨_, none, rfl, fun a => by simp [n_last, hl] at a,
      fun _ => ⟨catchUp_down f calm.repeats hl, n_batch, n_out⟩, trivial⟩
  · rw [if_neg c, if_neg (by exact c)]
    have hb := (f.good.joined (by simp [hl])).1
    refine ⟨_, none, rfl, fun _ => ⟨rfl, rfl, hl, rfl, rfl, Fin.val_add_one_of_lt (Nat.lt_succ_of_le hb),
      fun r hr => ?_, fun r hr => ?_⟩, fun a => absurd rfl a, trivial⟩
    · simp [hr]
    · simp only [mem_union] at hr
      rcases hr with (hr | hr) | hr
      · exact f.good.out.2 hr
      · exact (mem_sdiff.1 (sub.1 hr)).1
      · split at hr
        exacts [(mem_sdiff.1 (sub.2 hr)).1, absurd hr (notMem_empty _)]
end Setting

end Refine.Seed.BatchTop.Proof.Machine
