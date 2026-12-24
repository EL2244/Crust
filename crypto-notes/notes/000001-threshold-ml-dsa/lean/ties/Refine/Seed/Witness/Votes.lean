import Refine.Seed.Witness
import Refine.Seed.Proof.Bridge.Bytes
import Seed.Proof.SessionTrueAlg

/-! # An honest run goes on to its seeds

After the honest run of the session, each party votes on a view from its own table, each table passes each field, and
the fields of any T parties open one seed. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness

/-! ## The table of the machine's run -/

namespace Honest
open Classical Finset _root_.Seed _root_.Seed.Uq _root_.Seed.Session
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {τ : Types} (q : Plan p τ) (e : F → Env p τ)

/-- The point P_v(x) of the run: the pads of the T lowest parties fix it. -/
def value (v : V) (x : F) : p.Pad v := (through (q.low (p.T (e 0).s) (party e)) (fun k => (point q e k 0).1) x v).1

theorem point_zero (i : F) : (point q e i 0).1 = pairs q (E e i) (dealt q e) i 0 (e i).own := by
  rw [point, sharing, nodes, through_node (mem_insert_self ..), if_pos rfl]
  rfl
theorem poly_value (v : V) : Poly #(q.low (p.T (e 0).s) (party e)) (value q e v) :=
  have h : Poly #(q.low (p.T (e 0).s) (party e)) fun x =>
      through (q.low (p.T (e 0).s) (party e)) (fun k => (point q e k 0).1) x v :=
    (poly_through _ fun k => (point q e k 0).1).map (LinearMap.proj (R := F) (φ := fun v => p.Pair v) v)
  h.map (LinearMap.fst F _ _)

variable {q e}
/-- A party's own key passes on the final table, and shows its point. -/
theorem final_reads (slots : ∀ l l' : Fin (p.f (e 0).s + 1), (l.val : F) = l'.val → l = l')
    (back : q.unflat (e 0).s (party e) (q.flat (e 0).s (party e) (entriesAt q e 0)) = entriesAt q e 0)
    {j : F} (hj : j ∈ party e) {pad} (v : V) {ks : F → τ.K} (hk : pad (run q e) v j 0 (ks 0) = (point q e j 0).1 v) :
    (final q e).Passes pad v j {0} ks ∧ (final q e).read pad v j {0} ks = value q e v j := by
  have d : j ∈ (final q e).dealers := (dealers_of (q := q) 0 _ rfl).ge hj
  have en : (final q e).entry v j 0 = ((through (q.low (p.T (e 0).s) (party e)) (fun k => (point q e k 0).1) j v -
      (point q e j 0).1 v).1, tag (coinAt q e 0) ((point q e j 0).1 v)) := by
    have : (fun l : Fin (p.f (e 0).s + 1) => sliceAt q e 0 (-((l.val : F) + 1))) =
        q.flat (e 0).s (party e) (entriesAt q e 0) := funext fun l => sum_basis slots _ l
    refine (if_pos rfl).trans ?_
    rw [this, back]
    exact if_pos hj
  refine ⟨⟨by rw [Table.places, if_pos d], by rw [if_pos d, card_singleton], fun h hh => ?_⟩, ?_⟩
  · rw [mem_singleton.1 hh, en]
    exact congrArg (tag _) hk
  · rw [Table.read, through_singleton, en]
    exact (congrArg (fun y => y.1 + _) hk).trans (add_sub_cancel _ _)
end Honest

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open _root_.Seed.Uq
attribute [local irreducible] rising

/-! ## The claims -/

section Code
variable [varve.Ext] (st : setup.Setup) (id : ℕ → setup.Identity)
/-- T parties in rising order, with their fields. -/
def Quorum (field : ℕ → alloc.vec.Vec U8) (voters : Slice U16) (fields : Slice (alloc.vec.Vec U8)) : Prop :=
  voters.length = st.t.val ∧ voters.val.Pairwise (·.val < ·.val) ∧ (∀ j ∈ voters.val, Of st j) ∧
    fields.val = voters.val.map fun j => field j.val
/-- On the view, each party's voter gives a field from its own table x j, at the row that place_of names. Each such row
passes the field of j with the point P j, T parties can be named, and the fields of any T parties open the value P 0 and
its seed at each row. -/
def Opens (x : ℕ → table.Table) (view : U64) (P : F → List F) : Prop :=
  ∃ (row : ℕ → table.Row) (field : ℕ → alloc.vec.Vec U8) (seed : Array U8 32#usize),
    (∀ j, Of st j → (∃ k, table.Table.place_of (x j.val) st view = ok (some k) ∧ (x j.val).rows.val[k.val]? = some (row j.val)) ∧
      ∃ vt, table.Voter.new (id j.val) j (x j.val).head (x j.val).capsules.slice = ok (some vt) ∧
        table.Voter.field vt st (x j.val).head (row j.val) view = ok (some (field j.val))) ∧
    (∃ voters fields, Quorum st field voters fields) ∧
    ∀ i, Of st i →
      (∀ j, Of st j → ∃ y, table.Row.check (row i.val) st (x i.val).head view j (field j.val).slice = ok (some y) ∧
        nats y.val = residues (P (pt j))) ∧
      (∀ b : Slice U8, nats b.val = packF ((P 0).take 21) → hash.seed (x i.val).head.run view b = ok seed) ∧
      ∀ voters fields, Quorum st field voters fields →
        ∃ y, table.Row.open_seed (row i.val) st (x i.val).head view voters fields = ok (some (seed, y)) ∧
          nats y.val = residues (P 0)
/-- Each member finishes with its table x j under one root and a proof that certifies it. View 1 reads a row, and each view
that reads a row opens. -/
def Seeded (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop := ∃ root x,
  (∀ j, Of st j → ∃ d z r', log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok z, r') ∧
    z.table = x j.val ∧ table.Table.root z.table = ok root ∧ session.certified st root z.proof.slice = ok true) ∧
  setup.Plan.row st.plan 1#u64 = ok (some 1#usize) ∧
  ∀ view u, setup.Plan.row st.plan view = ok (some u) → ∃ P, Opens st id x view P
end Code

/-! ## The proofs -/

theorem row_range {pl : setup.Plan} {a u : ℕ} (h : rowOfView pl a = some u) : 1 ≤ u ∧ u ≤ rowsOf pl := by
  unfold rowOfView at h
  unfold rowsOf
  dsimp only at h
  split_ifs at h <;> cases h <;> omega

theorem quorum_exists {st : setup.Setup} (hs : SetupOk st) (field : ℕ → alloc.vec.Vec U8) :
    ∃ voters fields, Quorum st field voters fields := by
  have ht : st.t.val ≤ st.n.val := (sizes hs).2.1.trans (sizes hs).1.le
  have hn := hs.2.1
  have big := usize_big
  let w : ℕ → U16 := fun a => ⟨BitVec.ofNat 16 a⟩
  have ew : ∀ a ≤ 128, (w a).val = a := fun a ha => by
    show (BitVec.ofNat 16 _).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  let voters : Slice U16 := .from ((List.range' 1 st.t.val).map w) (by simp; scalar_tac)
  have ev : voters.val = (List.range' 1 st.t.val).map w := by simp [voters]
  refine ⟨voters, .from (voters.val.map fun j => field j.val) (by simp [ev]; scalar_tac), by simp [Slice.length, ev], ?_,
    fun j hj => ?_, by simp⟩
  · rw [ev, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := 1) (n := st.t.val) (step := 1)).imp_of_mem fun {a b} ha hb h => ?_
    rw [List.mem_range'_1] at ha hb
    rwa [ew a (by omega), ew b (by omega)]
  · rw [ev] at hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    rw [List.mem_range'_1] at ha
    rw [Of, ew a (by omega)]
    omega

section Run
variable [varve.Ext] {H : Calls} {st : setup.Setup} {id : ℕ → setup.Identity} {fresh : ℕ → Array U8 32#usize}
  {signer : F → ext.SigningKey} {vk : F → List ℕ} {r : ℕ → session.Member} {bs : Slice (alloc.vec.Vec U8)}
abbrev last (H : Calls) (st : setup.Setup) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize) : Bridge.Made st :=
  Honest.final (plan H st st.n.val) (es H st id fresh)

/-- The table that a member gives at its end holds the table of the run. -/
theorem Stage.table (h : Smooth H st id fresh signer vk) (hH : CallsAre H) (g : Stage H st id fresh signer 8 r bs) {j : F}
    (hj : j ∈ party st) {b z r'} (e : session.Member.finish (r j.val) st b = ok (.Ok z, r')) :
    TableIs H (last H st id fresh) z.table := by
  have ho := post (Session.Proof.finish H st _ _ _ _ b hH (h.ready _ hj) (g.reached _ hj) (g.holds _ hj)) e
  rw [show (σ H st id fresh 8 j).table = some (Honest.final _ _) from rfl] at ho
  obtain ⟨t, ht, tis⟩ : ∃ x ∈ (r j.val).table, TableIs H (last H st id fresh) x :=
    (g.holds _ hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at ho
  split at ho
  · cases ho
  · split_ifs at ho
    · cases ho
    · obtain ⟨x, eo, t1, -⟩ := ho
      cases eo
      rwa [Option.some.inj (t1.trans ht)]

variable {K : Kems} {sd : Dig → ℕ → List ℕ → Key} (hs : SetupOk st)
include hs
/-- A party's key passes on the table of the run, and shows its point. -/
theorem own_reads {j : F} (hj : j ∈ party st) (v : Session.Rows st) {ks : F → Key}
    (hk : ks 0 = Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st id fresh) v j 0) :
    _root_.Seed.Session.Table.Passes (τ := types st) (last H st id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j {0} ks ∧
    _root_.Seed.Session.Table.read (τ := types st) (last H st id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j {0} ks =
      Honest.value (plan H st st.n.val) (es H st id fresh) v j := by
  have hn := hs.2.1
  have hf : 2 * st.f.val + 1 ≤ st.n.val := (sizes hs).2.2.1.trans (sizes hs).1.le
  refine Honest.final_reads (fun l l' e => Fin.ext ?_) (Params.unflat_flat hs (by rw [(sizes hs).1]; omega)
    (fun v i hi => if_neg hi) fun v i hi => ?_) hj v ?_
  · have a : l.val < st.f.val + 1 := l.isLt
    have b : l'.val < st.f.val + 1 := l'.isLt
    rw [← val_cast (k := l.val) (by omega), e, val_cast (by omega)]
  · have m : i ∈ party st := (card_low (sizes hs).2.1).1 hi
    refine (congrArg Prod.fst (if_pos m)).trans ?_
    exact (congrArg (fun y : _root_.Seed.Session.Pairs (model st) => (y v - _).1) (through_node hi _)).trans
      (congrArg Prod.fst (sub_self _))
  · rw [hk, Honest.point_zero, Bridge.keyOf, if_pos rfl]
    rfl
end Run

/-- On tables that hold the table of the run, each view that reads a row opens. -/
theorem opens [varve.Ext] {H : Calls} {st : setup.Setup} {id fresh} {K sd} (hO : Bridge.CallsAre ⟨H, K, sd⟩)
    (hs : SetupOk st) (ht : Bridge.Formed (last H st id fresh)) {x : ℕ → table.Table}
    (hx : ∀ j, Of st j → TableIs H (last H st id fresh) (x j.val)) {view u} (hu : setup.Plan.row st.plan view = ok (some u)) :
    ∃ v : Session.Rows st, v.val + 1 = u.val ∧
      Opens st id x view fun a => padList (Honest.value (plan H st st.n.val) (es H st id fresh) v a) := by
  have hn := hs.2.1
  have ev : rowOfView st.plan view.val = some u.val := (post (Refine.Seed.Proof.Trees.row_spec st.plan view hs.2.2.2.2) hu).symm
  obtain ⟨u1, u2⟩ := row_range ev
  let v : Session.Rows st := ⟨u.val - 1, by omega⟩
  replace ev : rowOfView st.plan view.val = some (v.val + 1) := ev.trans (congrArg some (by show _ = u.val - 1 + 1; omega))
  refine ⟨v, by show u.val - 1 + 1 = _; omega, ?_⟩
  let ks (j : F) := Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st id fresh) v j
  let val := Honest.value (plan H st st.n.val) (es H st id fresh) v
  have deals : ∀ j ∈ party st, j ∈ (last H st id fresh).dealers := fun j hj =>
    (Honest.dealers_of (q := plan H st st.n.val) (e := es H st id fresh) 0 _ rfl).ge hj
  have one : Of st 1#u16 := ⟨by simp, by have := hs.1; simp; omega⟩
  -- The row and the field of each party.
  have each : ∀ j, Of st j → ∃ rw b, (x j.val).rows.val[v.val]? = some rw ∧
      (∃ vt, table.Voter.new (id j.val) j (x j.val).head (x j.val).capsules.slice = ok (some vt) ∧
        table.Voter.field vt st (x j.val).head rw view = ok (some b)) ∧
      Bridge.fieldOf ⟨H, K, sd⟩ (last H st id fresh) v (pt j) (ks (pt j)) = some (nats b.val) := fun j hj => by
    obtain ⟨p, e⟩ := of_iff hs hO.1 hj
    obtain ⟨rw, hrw, -⟩ := Bridge.Proof.reads _ st _ _ hO hs ht (hx j hj) v
    obtain ⟨_, e1, vt, rfl, hv⟩ := spec_imp_exists (Bridge.Proof.votes _ st _ _ hO hs ht (hx j hj) (id j.val) j
      (x j.val).capsules.slice (by have := hj.2; omega) rfl)
    obtain ⟨o, e2, ho⟩ := spec_imp_exists (hv v rw hrw view)
    rw [if_pos ev, ← e] at ho
    have : Bridge.fieldOf ⟨H, K, sd⟩ (last H st id fresh) v (pt j) (ks (pt j)) = some (keyBytes (ks (pt j) 0)) :=
      if_pos (deals _ p)
    obtain ⟨b, rfl, -⟩ := Option.map_eq_some_iff.1 (ho.trans this)
    exact ⟨rw, b, hrw, ⟨vt, e1, e2⟩, ho.symm⟩
  have all : ∀ a : ℕ, ∃ rw b, ∀ j, Of st j → j.val = a → (x j.val).rows.val[v.val]? = some rw ∧
      (∃ vt, table.Voter.new (id j.val) j (x j.val).head (x j.val).capsules.slice = ok (some vt) ∧
        table.Voter.field vt st (x j.val).head rw view = ok (some b)) ∧
      Bridge.fieldOf ⟨H, K, sd⟩ (last H st id fresh) v (pt j) (ks (pt j)) = some (nats b.val) := fun a => by
    by_cases c : ∃ j, Of st j ∧ j.val = a
    · obtain ⟨j, hj, rfl⟩ := c
      obtain ⟨rw, b, h⟩ := each j hj
      exact ⟨rw, b, fun j' _ e => by rw [UScalar.eq_of_val_eq e]; exact h⟩
    · obtain ⟨rw, b, -⟩ := each _ one
      exact ⟨rw, b, fun j hj e => absurd ⟨j, hj, e⟩ c⟩
  choose row field h using all
  -- What a field shows on the table of party i.
  have shown : ∀ i j, Of st i → Of st j → ∃ J, decodeField st (x i.val).head j (field j.val).val = some J ∧
      _root_.Seed.Session.Table.Passes (τ := types st) (last H st id fresh) (Bridge.pads st ⟨H, K, sd⟩) v (pt j) J.1 J.2 ∧
      _root_.Seed.Session.Table.read (τ := types st) (last H st id fresh) (Bridge.pads st ⟨H, K, sd⟩) v (pt j) J.1 J.2 =
        val (pt j) := fun i j hi hj => by
    obtain ⟨p, -⟩ := of_iff hs hO.1 hj
    obtain ⟨J, ks', d, ek, hJ⟩ := Bridge.Proof.decode_field hs ht (TableRead.names_of (hx i hi)) (by have := hj.2; omega)
      (h _ j hj rfl).2.2
    rw [if_pos (deals _ p)] at hJ
    subst hJ
    exact ⟨_, d, own_reads hs p v (ek 0 (mem_singleton_self _))⟩
  have passes : ∀ i j, Of st i → Of st j →
      (shows H Bridge.nobody (last H st id fresh) (x i.val).head v j (field j.val).val).isSome := fun i j hi hj => by
    obtain ⟨J, d, p, -⟩ := shown i j hi hj
    rw [shows, d, Option.bind_some]
    exact (congrArg Option.isSome (if_pos p)).trans rfl
  refine ⟨row, field, ka (sd (last H st id fresh).run.1 view.val (packF (List.ofFn (n := 21) (val 0).1))), fun j hj => ⟨?_, (h _ j hj rfl).2.1⟩,
    quorum_exists hs field, fun i hi => ?_⟩
  · have hr := (h _ j hj rfl).1
    obtain ⟨o, e, ho⟩ := spec_imp_exists (Refine.Seed.Proof.row_places (x j.val) st view hs.2.2.2.2)
    rw [ev, Option.bind_some, if_pos (show v.val + 1 ≤ (x j.val).rows.val.length from (List.getElem?_eq_some_iff.1 hr).1)] at ho
    obtain ⟨k, rfl, ek⟩ := Option.map_eq_some_iff.1 ho
    exact ⟨k, e, by rw [ek]; exact hr⟩
  obtain ⟨rw, hrw, -, ck, op⟩ := Bridge.Proof.reads _ st _ _ hO hs ht (hx i hi) v
  obtain rfl : rw = row i.val := Option.some.inj (hrw.symm.trans (h _ i hi rfl).1)
  refine ⟨fun j hj => ?_, fun b hb => ?_, fun voters fields ⟨q1, q2, q3, q4⟩ => ?_⟩
  · obtain ⟨o, e, red, ho⟩ := spec_imp_exists (ck view j (field j.val).slice)
    obtain ⟨J, d, p, rd⟩ := shown i j hi hj
    rw [if_pos ev, shows, show decodeField st _ j (field j.val).slice.val = _ from d, Option.bind_some] at ho
    obtain ⟨y, rfl, ey⟩ := Option.map_eq_some_iff.1 (ho.trans (if_pos p))
    exact ⟨y, e, (is_iff.2 ⟨red _ rfl, ey.trans (congrArg padList rd)⟩ :)⟩
  · obtain ⟨a, e, ha⟩ := spec_imp_exists (hO.2.2 (x i.val).head.run view b)
    rw [e, ← ka_eq a, ha, show dig (x i.val).head.run = _ from congrArg (·.2.1) (hx i hi).1, hb]
    exact congrArg (fun l => ok (ka (sd _ _ (packF l)))) (List.take_left' List.length_ofFn)
  obtain ⟨o, e, red, ho⟩ := spec_imp_exists (op view voters fields)
  have place : ∀ k (hk : k < voters.val.length), voters.val[k]! = voters.val[k] ∧ fields.val[k]! = field voters.val[k].val :=
    fun k hk => ⟨getElem!_pos .., by rw [q4, getElem!_pos _ k (by simpa using hk), List.getElem_map]⟩
  have small : ∀ j ∈ voters.val, j.val < 3329 := fun j hj => by have := (q3 j hj).2; omega
  have card : #(pts voters.val) = st.t.val := by
    rw [← rising_length, ← q1, Slice.length, ← nats_length, Bridge.Proof.Back.numbers_pts q2 small, numbers, List.length_map]
  rw [if_pos ev, Bridge.openedBy, if_pos ⟨q1, by rw [q4, List.length_map]; exact q1, q2, fun k hk => by
    rw [(place k hk).1, (place k hk).2]; exact passes i _ hi (q3 _ (List.getElem_mem hk))⟩] at ho
  dsimp only at ho
  rw [_root_.Seed.Session.Table.opened, through_congr (y' := val) fun j hj => ?_,
    through_poly (Honest.poly_value _ _ v) ((card_low (sizes hs).2.1).2.trans card.symm).le] at ho
  · obtain ⟨⟨a, y⟩, rfl, ea⟩ := Option.map_eq_some_iff.1 (ho.trans rfl)
    exact ⟨y, by rw [← (Prod.mk.inj ea).1, ka_eq]; exact e, (is_iff.2 ⟨red _ rfl, (Prod.mk.inj ea).2⟩ :)⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    have lt : voters.val.findIdx (pt · = pt w) < voters.val.length := List.findIdx_lt_length_of_exists ⟨w, hw, by simp⟩
    have eq : pt voters.val[voters.val.findIdx (pt · = pt w)] = pt w := by simpa using List.findIdx_getElem (w := lt)
    obtain ⟨J, d, -, rd⟩ := shown i _ hi (q3 _ (List.getElem_mem lt))
    rw [(place _ lt).1, (place _ lt).2, d, Option.getD_some, ← eq]
    exact rd

/-- A smooth run ends with certified tables, from which each view that reads a row opens. -/
theorem seeded [varve.Ext] {H : Calls} {st id fresh signer vk} {K} (hH : CallsAre H) (hK : KemsAre K)
    (hS : ∀ r view b, Ends (hash.seed r view b)) (hs : SetupOk st) (h : Smooth H st id fresh signer vk) :
    ∃ r bs, Ran st id fresh 8 r bs ∧ Seeded st id r bs := by
  obtain ⟨r, bs, a, g⟩ := stages hs h hH
  obtain ⟨root, hd⟩ := g.done hs h hH
  have all : ∀ a : ℕ, ∃ t, ∀ j, Of st j → j.val = a → TableIs H (last H st id fresh) t ∧ ∃ d z r',
      log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok z, r') ∧ z.table = t ∧
        table.Table.root z.table = ok root ∧ session.certified st root z.proof.slice = ok true := fun a => by
    by_cases c : ∃ j, Of st j ∧ j.val = a
    · obtain ⟨j, hj, rfl⟩ := c
      obtain ⟨d, z, r', e1, e2, e3⟩ := hd j hj
      obtain ⟨p, e⟩ := of_iff hs hH hj
      refine ⟨z.table, fun j' _ e' => ?_⟩
      obtain rfl := UScalar.eq_of_val_eq e'
      exact ⟨g.table h hH p (e.symm ▸ e2), d, z, r', e1, e2, rfl, e3⟩
    · obtain ⟨d, z, -⟩ := hd 1#u16 ⟨by simp, by have := hs.1; simp; omega⟩
      exact ⟨z.table, fun j hj e => absurd ⟨j, hj, e⟩ c⟩
  choose x hx using all
  have one : (1 : F) ∈ party st := (mem_committee hs.2.1).2 (by have := hs.1; rw [ZMod.val_one]; omega)
  refine ⟨r, bs, a, root, x, fun j hj => (hx _ j hj rfl).2, ?_, fun view u hu => (opens
    (sd := fun a u b => read (hash.seed (da a) (num _ u) (sl b)) key 0) ⟨hH, hK, fun a u b => ?_⟩ hs
    (Bridge.Proof.formed_of (g.reached 1 one) rfl) (fun j hj => (hx _ j hj rfl).1) hu).elim fun _ h => ⟨_, h.2⟩⟩
  · obtain ⟨o, e, ho⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.row_spec st.plan 1#u64 hs.2.2.2.2)
    rw [rowOfView, if_neg (by simp), if_pos (by simpa using hs.2.2.2.2.1)] at ho
    obtain ⟨u, rfl, eu⟩ := Option.map_eq_some_iff.1 ho
    rw [e, UScalar.eq_of_val_eq (i := u) (j := 1#usize) (by simpa using eu)]
  · simp only [da_eq, num_eq, sl_eq]
    exact reads (hS ..) _ _

/-- With words of 64 bits, all n parties of a founded session go through the eight rounds of an honest run and finish with
certified tables. On each view that reads a row, each then gives a field, each table passes each field, and the fields of
any T parties open one value and its seed. -/
theorem honest_votes [varve.Ext] {H : Setup.Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hC : Correct H)
    {K} (hK : KemsAre K) (hS : ∀ r view b, Ends (hash.seed r view b)) (big : 2 ^ 63 ≤ Usize.max)
    {caller pl ls st seed secret id fresh} (hF : Founded caller pl ls st seed secret id)
    (hl : Lucky H.toSession st id fresh) : ∃ r bs, Ran st id fresh 8 r bs ∧ Seeded st id r bs :=
  let ⟨hs, _, _, h⟩ := smooth hH hL hC big hF hl
  seeded hH.1 hK hS hs h

/-- The same on the code as it runs, if ML-KEM returns and the streams hold values. That Lucky holds of some run of this
code is not shown. -/
theorem running_votes (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (big : 2 ^ 63 ≤ Usize.max)
    {caller pl ls st seed secret id fresh} (hF : @Founded (running kem).toExt caller pl ls st seed secret id)
    (hl : Lucky (@calls (running kem)).toSession st id fresh) :
    ∃ r bs, @Ran (running kem).toExt st id fresh 8 r bs ∧ @Seeded (running kem).toExt st id r bs := by
  have hk' := @KemReturns.mk (running kem).toExt hk.1 hk.2 hk.3 hk.4 hk.5
  letI := running kem
  have hh := hashes_run kem hs
  obtain ⟨K, hK⟩ := kems hh hk'
  exact honest_votes (calls_are hh hk' (signs_run kem)) (laws hk' (signs_run kem)) (correct (signs_run kem)) hK hh.seed big hF hl

/-- For each size of committee and each plan in range, under stand-ins that meet Premises, the premises of honest_votes
hold together, and the run goes on to its seeds. -/
theorem stand_in_votes (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    ∃ X : varve_keys.Ext, @Premises X ∧ ∃ H, @Setup.CallsAre X.toExt H ∧ Setup.Laws H ∧ Correct H ∧
      ∃ caller ls st seed secret id fresh r bs, st.n.val = n ∧ @Founded X.toExt caller pl ls st seed secret id ∧
        Lucky H.toSession st id fresh ∧ @Ran X.toExt st id fresh 8 r bs ∧ @Seeded X.toExt st id r bs := by
  obtain ⟨sk, vk, -, hh, hk, hs, ha, caller, ls, st, seed, secret, id, fresh, hn, hF, hl⟩ := stand_in n n4 n128 pl hp
  letI X := standIn sk vk
  obtain ⟨K, hK⟩ := kems hh hk
  obtain ⟨r, bs, h⟩ := honest_votes (calls_are hh hk hs) (laws hk hs) (correct hs) hK hh.seed big hF hl
  exact ⟨X, premises hh hk hs ha, calls, calls_are hh hk hs, laws hk hs, correct hs, caller, ls, st, seed, secret, id, fresh,
    r, bs, hn, hF, hl, h⟩

end Refine.Seed.Witness
