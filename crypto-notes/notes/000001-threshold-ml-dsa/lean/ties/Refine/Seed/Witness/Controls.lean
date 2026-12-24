import Refine.Seed.Witness.AbsentRun
import Refine.Seed.Witness.FalsePart

/-! # Controls, and a run off the calm path

false_signature, false_part and false_key (Refused, FalseKey, FalsePart) show the code's checks refuse. Here up to f
parties post nothing, the members make files for them, and each party, missing or not, votes on the certified table. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.Witness.Absent

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust varve Refine.Seed.Session Refine.Seed.Session.Proof Classical Finset
open _root_.Seed.Uq
attribute [local irreducible] rising

/-! ## The claims -/

section Claims
variable (H : Calls) (st : setup.Setup) (M : Finset F) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize)
/-- Each missing party decapsulates the ciphertext of each listed file to its key. -/
def Opened (K : Kems) : Prop := ∀ i ∈ party st, i ∉ M → ∀ h ∈ listed (plan H st #M) (es H st id fresh) M,
  let c := sealed (plan H st #M) (es H st id fresh) M i h
  (K.decaps (K.expanded (K.kemSeed (nats (id i.val).secret.val))) c.1).getD 0 = c.2
/-- The calls of this run that may fail by chance do not: ML-DSA makes the keys of each member and its nine signatures,
and ML-KEM decapsulates each ciphertext of a dealing and of a listed file to its key. -/
def Lucky (K : Kems) : Prop := Exact (plan H st #M) (es H st id fresh) M ∧ Opened H st M id fresh K ∧
  ∀ j ∈ M, ∃ a ∈ phaseKeys H st (π H st id fresh j), ∀ k < 9,
    (reply H st (π H st id fresh j) (σ H st M id fresh (k + 1) j) (id j.val).signing a.1 (y H st M id fresh k j)).isSome
/-- Each member finishes with its table x j under one root and a proof that certifies it. Each such table names
the parties of M as dealers and the others as missing, and each of these takes the table of a member. View 1 reads a row, and each view that reads a row
opens: all n parties give fields that pass, and those of any T open one value and its seed. -/
def Seeded [varve.Ext] (r : ℕ → session.Member) (bs : Slice (alloc.vec.Vec U8)) : Prop := ∃ root x,
  (∀ j, In st M j → ∃ d z r', log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok z, r') ∧
    z.table = x j.val ∧ table.Table.root z.table = ok root ∧ session.certified st root z.proof.slice = ok true ∧
    ∀ a, Of st a → (a ∈ z.table.head.dealers.val ↔ pt a ∈ M) ∧ (a ∈ z.table.head.missing.val ↔ pt a ∉ M)) ∧
  (∀ j, Of st j → pt j ∉ M → ∃ i, In st M i ∧ x j.val = x i.val) ∧
  setup.Plan.row st.plan 1#u64 = ok (some 1#usize) ∧
  ∀ view u, setup.Plan.row st.plan view = ok (some u) → ∃ P, Opens st id x view P
end Claims

/-! ## The proofs -/

abbrev last (H : Calls) (st : setup.Setup) (M : Finset F) (id : ℕ → setup.Identity) (fresh : ℕ → Array U8 32#usize) :
    Bridge.Made st := final (plan H st #M) (es H st id fresh) M

section Run
variable {H : Calls} {st : setup.Setup} {M : Finset F} {id : ℕ → setup.Identity} {fresh : ℕ → Array U8 32#usize}
  {signer : F → ext.SigningKey} {vk : F → List ℕ} {r : ℕ → session.Member} {bs : Slice (alloc.vec.Vec U8)}
  {K : Kems} {sd : Dig → ℕ → List ℕ → Key}

/-- The table that a member gives at its end holds the table of the run. -/
theorem Stage.table [varve.Ext] (h : Smooth H st M id fresh signer vk) (hH : CallsAre H)
    (g : Stage H st M id fresh signer 9 r bs) {j : F} (hj : j ∈ M) {b z r'}
    (e : session.Member.finish (r j.val) st b = ok (.Ok z, r')) : TableIs H (last H st M id fresh) z.table := by
  have ho := post (Session.Proof.finish H st _ _ _ _ b hH (h.ready _ hj) (g.reached _ hj) (g.holds _ hj)) e
  rw [show (σ H st M id fresh 9 j).table = some (final _ _ _) from rfl] at ho
  obtain ⟨t, ht, tis⟩ : ∃ x ∈ (r j.val).table, TableIs H (last H st M id fresh) x :=
    (g.holds _ hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at ho
  split at ho
  · cases ho
  · split_ifs at ho
    · cases ho
    · obtain ⟨x, eo, t1, -⟩ := ho
      cases eo
      rwa [Option.some.inj (t1.trans ht)]

variable (hs : SetupOk st) (hM : Short st M)
include hs hM
theorem dealers_last : (last H st M id fresh).dealers = M := final_dealers (fits hs hM)

/-- The keys that a missing party derives are those of the files. -/
theorem helped (hc : Opened H st M id fresh K) {j : F} (hj : j ∈ party st) (c : j ∉ M) (v : Session.Rows st) :
    let ks := Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st M id fresh) v j
    (∀ h ∈ (last H st M id fresh).listed, _root_.Seed.Session.tag (last H st M id fresh).coin
      (Bridge.pads st ⟨H, K, sd⟩ (last H st M id fresh).run v j h (ks h)) = ((last H st M id fresh).entry v j h).2) ∧
    ∀ J ⊆ (last H st M id fresh).listed, #J = st.f.val + 1 →
      _root_.Seed.Session.Table.read (τ := types st) (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j J ks =
        value (plan H st #M) (es H st id fresh) M v j := by
  have hf := fits (H := H) (o := owns id) (sd := seeds H st id fresh) hs hM
  rw [show (last H st M id fresh).listed = _ from final_listed hf]
  refine missing_reads hf (mem_gone.2 ⟨hj, c⟩) v fun h hh => ?_
  have h0 : h ≠ 0 := fun e => hf.zero (hf.sub (hf.listed.1 (e ▸ hh)))
  rw [Bridge.keyOf, if_neg h0, show (last H st M id fresh).capsule j h = some _ from
    congrArg (Option.map Prod.fst) (file_at hf (mem_gone.2 ⟨hj, c⟩) hh), Option.map_some, Option.getD_some,
    show Bridge.decaps ⟨H, K, sd⟩ (id j.val) _ = _ from hc j hj c h hh]
  rfl

theorem has_field (hc : Opened H st M id fresh K) {j : F} (hj : j ∈ party st) (v : Session.Rows st) :
    ∃ l, Bridge.fieldOf ⟨H, K, sd⟩ (last H st M id fresh) v j
      (Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st M id fresh) v j) = some l := by
  have hf := fits (H := H) (o := owns id) (sd := seeds H st id fresh) hs hM
  unfold Bridge.fieldOf
  by_cases c : j ∈ M
  · exact ⟨_, if_pos ((dealers_last hs hM).ge c)⟩
  · rw [if_neg (by rwa [dealers_last hs hM]), if_pos (show j ∈ others _ from mem_sdiff.2 ⟨hj, by rwa [dealers_last hs hM]⟩)]
    refine ⟨_, if_pos ?_⟩
    rw [List.filter_eq_self.2 fun h hh => decide_eq_true ((helped hs hM hc hj c v).1 h (mem_rising.1 hh)), rising_length,
      show (last H st M id fresh).listed = _ from final_listed hf, hf.listed.2]
    show _ ≤ 2 * st.f.val + 1
    omega

/-- The keys of a party's field pass on the table of the run, and show its point. -/
theorem field_reads (hc : Opened H st M id fresh K) {j : F} (hj : j ∈ party st) (v : Session.Rows st) {J ks}
    (ek : ∀ a ∈ J, ks a = Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st M id fresh) v j a)
    (hJ : if j ∈ (last H st M id fresh).dealers then J = {0} else _root_.Seed.Session.Table.Passes (τ := types st)
      (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j J (Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st M id fresh) v j)) :
    _root_.Seed.Session.Table.Passes (τ := types st) (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j J ks ∧
    _root_.Seed.Session.Table.read (τ := types st) (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v j J ks =
      value (plan H st #M) (es H st id fresh) M v j := by
  have hn := hs.2.1
  have hf := card_le hs hM
  by_cases c : j ∈ M
  · rw [if_pos ((dealers_last hs hM).ge c)] at hJ
    subst hJ
    refine member_reads (fits hs hM) (fun l l' e => Fin.ext ?_) (Params.unflat_flat hs (by omega)
      (fun v i hi => if_neg hi) fun v i hi => ?_) c v ?_
    · have a : l.val < st.f.val + 1 := l.isLt
      have b : l'.val < st.f.val + 1 := l'.isLt
      rw [← val_cast (k := l.val) (by omega), e, val_cast (by omega)]
    · refine (congrArg Prod.fst (if_pos ((card_low hM.2.1).1 hi))).trans ?_
      exact (congrArg (fun y : _root_.Seed.Session.Pairs (model st) => (y v - _).1) (through_node hi _)).trans
        (congrArg Prod.fst (sub_self _))
    · rw [ek 0 (mem_singleton_self _), point_zero, Bridge.keyOf, if_pos rfl]
      rfl
  · have d : j ∉ (last H st M id fresh).dealers := by rwa [dealers_last hs hM]
    rw [if_neg d] at hJ
    refine ⟨(Bridge.Proof.passes_iff ek).2 hJ, (Bridge.Proof.read_same ek).trans ((helped hs hM hc hj c v).2 J ?_ ?_)⟩
    · exact hJ.1.trans (if_neg d).le
    · exact hJ.2.1.trans (if_neg d)

variable [varve.Ext]
/-- On tables that hold the table of the run, each view that reads a row opens. -/
theorem opens (hO : Bridge.CallsAre ⟨H, K, sd⟩) (hc : Opened H st M id fresh K) (ht : Bridge.Formed (last H st M id fresh)) {x : ℕ → table.Table}
    (hx : ∀ j, Of st j → TableIs H (last H st M id fresh) (x j.val)) {view u} (hu : setup.Plan.row st.plan view = ok (some u)) :
    ∃ v : Session.Rows st, v.val + 1 = u.val ∧
      Opens st id x view fun a => padList (value (plan H st #M) (es H st id fresh) M v a) := by
  have hn := hs.2.1
  have ev : rowOfView st.plan view.val = some u.val := (post (Refine.Seed.Proof.Trees.row_spec st.plan view hs.2.2.2.2) hu).symm
  obtain ⟨u1, u2⟩ := row_range ev
  let v : Session.Rows st := ⟨u.val - 1, by omega⟩
  replace ev : rowOfView st.plan view.val = some (v.val + 1) := ev.trans (congrArg some (by show _ = u.val - 1 + 1; omega))
  refine ⟨v, by show u.val - 1 + 1 = _; omega, ?_⟩
  let ks (j : F) := Bridge.keyOf ⟨H, K, sd⟩ (id j.val) (last H st M id fresh) v j
  let val := value (plan H st #M) (es H st id fresh) M v
  have one : Of st 1#u16 := ⟨by simp, by have := hs.1; simp; omega⟩
  -- The row and the field of each party.
  have each : ∀ j, Of st j → ∃ rw b, (x j.val).rows.val[v.val]? = some rw ∧
      (∃ vt, table.Voter.new (id j.val) j (x j.val).head (x j.val).capsules.slice = ok (some vt) ∧
        table.Voter.field vt st (x j.val).head rw view = ok (some b)) ∧
      Bridge.fieldOf ⟨H, K, sd⟩ (last H st M id fresh) v (pt j) (ks (pt j)) = some (nats b.val) := fun j hj => by
    obtain ⟨p, e⟩ := of_iff hs hO.1 hj
    obtain ⟨rw, hrw, -⟩ := Bridge.Proof.reads _ st _ _ hO hs ht (hx j hj) v
    obtain ⟨_, e1, vt, rfl, hv⟩ := spec_imp_exists (Bridge.Proof.votes _ st _ _ hO hs ht (hx j hj) (id j.val) j
      (x j.val).capsules.slice (by have := hj.2; omega) rfl)
    obtain ⟨o, e2, ho⟩ := spec_imp_exists (hv v rw hrw view)
    rw [if_pos ev, ← e] at ho
    obtain ⟨l, this⟩ := has_field hs hM hc p v (sd := sd)
    obtain ⟨b, rfl, -⟩ := Option.map_eq_some_iff.1 (ho.trans this)
    exact ⟨rw, b, hrw, ⟨vt, e1, e2⟩, ho.symm⟩
  have all : ∀ a : ℕ, ∃ rw b, ∀ j, Of st j → j.val = a → (x j.val).rows.val[v.val]? = some rw ∧
      (∃ vt, table.Voter.new (id j.val) j (x j.val).head (x j.val).capsules.slice = ok (some vt) ∧
        table.Voter.field vt st (x j.val).head rw view = ok (some b)) ∧
      Bridge.fieldOf ⟨H, K, sd⟩ (last H st M id fresh) v (pt j) (ks (pt j)) = some (nats b.val) := fun a => by
    by_cases c : ∃ j, Of st j ∧ j.val = a
    · obtain ⟨j, hj, rfl⟩ := c
      obtain ⟨rw, b, h⟩ := each j hj
      exact ⟨rw, b, fun j' _ e => by rw [UScalar.eq_of_val_eq e]; exact h⟩
    · obtain ⟨rw, b, -⟩ := each _ one
      exact ⟨rw, b, fun j hj e => absurd ⟨j, hj, e⟩ c⟩
  choose row field h using all
  -- What a field shows on the table of party i.
  have shown : ∀ i j, Of st i → Of st j → ∃ J, decodeField st (x i.val).head j (field j.val).val = some J ∧
      _root_.Seed.Session.Table.Passes (τ := types st) (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v (pt j) J.1 J.2 ∧
      _root_.Seed.Session.Table.read (τ := types st) (last H st M id fresh) (Bridge.pads st ⟨H, K, sd⟩) v (pt j) J.1 J.2 =
        val (pt j) := fun i j hi hj => by
    obtain ⟨p, -⟩ := of_iff hs hO.1 hj
    obtain ⟨J, ks', d, ek, hJ⟩ := Bridge.Proof.decode_field hs ht (TableRead.names_of (hx i hi)) (by have := hj.2; omega)
      (h _ j hj rfl).2.2
    exact ⟨_, d, field_reads hs hM hc p v ek hJ⟩
  have passes : ∀ i j, Of st i → Of st j →
      (shows H Bridge.nobody (last H st M id fresh) (x i.val).head v j (field j.val).val).isSome := fun i j hi hj => by
    obtain ⟨J, d, p, -⟩ := shown i j hi hj
    rw [shows, d, Option.bind_some]
    exact (congrArg Option.isSome (if_pos p)).trans rfl
  refine ⟨row, field, ka (sd (last H st M id fresh).run.1 view.val (packF (List.ofFn (n := 21) (val 0).1))), fun j hj => ⟨?_, (h _ j hj rfl).2.1⟩,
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
    through_poly (poly_value v) ((card_low hM.2.1).2.trans card.symm).le] at ho
  · obtain ⟨⟨a, y⟩, rfl, ea⟩ := Option.map_eq_some_iff.1 (ho.trans rfl)
    exact ⟨y, by rw [← (Prod.mk.inj ea).1, ka_eq]; exact e, (is_iff.2 ⟨red _ rfl, (Prod.mk.inj ea).2⟩ :)⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    have lt : voters.val.findIdx (pt · = pt w) < voters.val.length := List.findIdx_lt_length_of_exists ⟨w, hw, by simp⟩
    have eq : pt voters.val[voters.val.findIdx (pt · = pt w)] = pt w := by simpa using List.findIdx_getElem (w := lt)
    obtain ⟨J, d, -, rd⟩ := shown i _ hi (q3 _ (List.getElem_mem lt))
    rw [(place _ lt).1, (place _ lt).2, d, Option.getD_some, ← eq]
    exact rd

end Run

/-- A smooth run ends with certified tables, from which each view that reads a row opens. -/
theorem seeded [varve.Ext] {H : Calls} {st M id fresh signer vk} {K} (hH : CallsAre H) (hK : KemsAre K)
    (hS : ∀ r view b, Ends (hash.seed r view b)) (hs : SetupOk st) (h : Smooth H st M id fresh signer vk)
    (hc : Opened H st M id fresh K) : ∃ r bs, Ran st M id fresh 9 r bs ∧ Seeded st M id r bs := by
  obtain ⟨r, bs, a, g⟩ := stages hs h hH
  obtain ⟨root, hd⟩ := g.done hs h hH
  have hn := hs.2.1
  obtain ⟨w, hw⟩ : M.Nonempty := card_pos.1 (by have := (card_le hs h.short).2.1; omega)
  obtain ⟨w1, w2⟩ := (mem_committee hn).1 (h.short.1 hw)
  let i : U16 := ⟨BitVec.ofNat 16 w.val⟩
  have ei : i.val = w.val := by show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat]; omega
  have hi : In st M i := ⟨⟨ei ▸ w1, ei ▸ w2⟩, by rwa [show pt i = w from (congrArg (Nat.cast : ℕ → F) ei).trans (cast_val w)]⟩
  have all : ∀ a : ℕ, ∃ t, ∀ j, In st M j → j.val = a → TableIs H (last H st M id fresh) t ∧ ∃ d z r',
      log.deliver bs j = ok d ∧ session.Member.finish (r j.val) st d.slice = ok (.Ok z, r') ∧ z.table = t ∧
        table.Table.root z.table = ok root ∧ session.certified st root z.proof.slice = ok true := fun a => by
    by_cases c : ∃ j, In st M j ∧ j.val = a
    · obtain ⟨j, hj, rfl⟩ := c
      obtain ⟨d, z, r', e1, e2, e3⟩ := hd j hj
      refine ⟨z.table, fun j' _ e' => ?_⟩
      obtain rfl := UScalar.eq_of_val_eq e'
      exact ⟨g.table h hH hj.2 ((of_iff hs hH hj.1).2.symm ▸ e2), d, z, r', e1, e2, rfl, e3⟩
    · obtain ⟨d, z, -⟩ := hd i hi
      exact ⟨z.table, fun j hj e => absurd ⟨j, hj, e⟩ c⟩
  choose x hx using all
  have ht := Bridge.Proof.formed_of (g.reached w hw) rfl
  let x' (a : ℕ) := if (a : F) ∈ M then x a else x i.val
  have e1 : ∀ j : U16, pt j ∈ M → x' j.val = x j.val := fun j c => if_pos c
  have e2 : ∀ j : U16, pt j ∉ M → x' j.val = x i.val := fun j c => if_neg c
  have tis : ∀ j, Of st j → TableIs H (last H st M id fresh) (x' j.val) := fun j hj => by
    by_cases c : pt j ∈ M
    · rw [e1 j c]; exact (hx _ j ⟨hj, c⟩ rfl).1
    · rw [e2 j c]; exact (hx _ i hi rfl).1
  refine ⟨r, bs, a, root, x', fun j hj => ?_,
    fun j hj c => ⟨i, hi, (e2 j c).trans (e1 i hi.2).symm⟩, ?_, fun view u hu => (opens hs h.short
    (sd := fun a u b => read (hash.seed (da a) (num _ u) (sl b)) key 0) ⟨hH, hK, fun a u b => ?_⟩ hc ht tis hu).elim
      fun _ h => ⟨_, h.2⟩⟩
  · rw [e1 j hj.2]
    obtain ⟨t, d, z, r', a1, a2, a3, a4, a5⟩ := hx _ j hj rfl
    refine ⟨d, z, r', a1, a2, a3, a4, a5, fun a ha => ?_⟩
    have mem : ∀ (l : alloc.vec.Vec U16) (N : Finset F), words l = numbers N → (a ∈ l.val ↔ pt a ∈ N) := fun l N e => by
      refine Iff.trans ⟨fun c => List.mem_map_of_mem c, fun c => ?_⟩ (e ▸ mem_numbers (k := a.val) (by have := ha.2; omega))
      obtain ⟨z, hz, ez⟩ := List.mem_map.1 c
      exact UScalar.eq_of_val_eq ez ▸ hz
    rw [a3, mem _ _ (congrArg (·.2.2.1) t.1), mem _ _ (congrArg (·.2.2.2.1) t.1), others, mem_sdiff, dealers_last hs h.short]
    exact ⟨Iff.rfl, and_iff_right (of_iff hs hH ha).1⟩
  · obtain ⟨o, e, ho⟩ := spec_imp_exists (Refine.Seed.Proof.Trees.row_spec st.plan 1#u64 hs.2.2.2.2)
    rw [rowOfView, if_neg (by simp), if_pos (by simpa using hs.2.2.2.2.1)] at ho
    obtain ⟨u, rfl, eu⟩ := Option.map_eq_some_iff.1 ho
    rw [e, UScalar.eq_of_val_eq (i := u) (j := 1#usize) (by simpa using eu)]
  · simp only [da_eq, num_eq, sl_eq]
    exact reads (hS ..) _ _

/-- With words of 64 bits, the parties of M, at least T and not all, go through nine rounds while the others post
nothing, and finish with certified tables. On each view that reads a row, each of the n parties then gives a field that
passes, and the fields of any T parties open one value and its seed. -/
theorem missing_votes [varve.Ext] {H : Setup.Calls} (hH : Setup.CallsAre H) (hL : Setup.Laws H) (hC : Correct H)
    {K} (hK : KemsAre K) (hS : ∀ r view b, Ends (hash.seed r view b)) (big : 2 ^ 63 ≤ Usize.max)
    {caller pl ls st seed secret id fresh} (hF : Founded caller pl ls st seed secret id) {M} (hM : Short st M)
    (hl : Lucky H.toSession st M id fresh K) : ∃ r bs, Ran st M id fresh 9 r bs ∧ Seeded st M id r bs := by
  obtain ⟨a1, a2⟩ := post (Setup.Proof.setups H caller pl ls hH hL) hF.1
  have ad := a1.1 rfl
  have md := a2 st rfl
  have hs := (Setup.Proof.in_range H _ pl _ st hL ad md).1
  have hn : st.n.val = ls.val.length := by simpa using md.2.1
  have own : ∀ j ∈ M, ∃ l ∈ ls.val[j.val - 1]?, ∃ z ∈ H.lastingPair (key (seed j.val)),
      Setup.Owns H (secret j.val) z (id j.val, l) := fun j hj => by
    obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 (hM.1 hj)
    obtain ⟨l, e1, e2⟩ := hF.2 j.val j1 (j2.trans hn.le)
    obtain ⟨b1, b2⟩ := post ((Setup.Proof.identities H hH).1 _ _) e2
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (b1.1 rfl)
    exact ⟨l, e1, z, hz, b2 _ rfl z hz⟩
  have : Nonempty (ext.SigningKey × List ℕ) := ⟨((id 0).signing, [])⟩
  choose! a ha using hl.2.2
  refine seeded (signer := fun j => (a j).1) (vk := fun j => (a j).2) hH.1 hK hS hs ⟨hM, hL.1, fun j hj => ?_,
    fun j hj => (ha j hj).1, fun j hj c m r s e => ?_, fun j hj => ?_, hl.1, fun k hk j hj => (ha j hj).2 k hk⟩ hl.2.1
  · obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 (hM.1 hj)
    obtain ⟨l, -, z, hz, o⟩ := own j hj
    exact Setup.Proof.readies H _ pl _ st _ _ z (id j.val, l) j.val _ big hL ad md hz o j1 (by rw [List.length_map]; omega)
  · obtain ⟨j1, j2⟩ := (mem_committee hs.2.1).1 (hM.1 hj)
    obtain ⟨l, el, z, hz, o⟩ := own j hj
    obtain ⟨v, hv, g⟩ := hC.1 _ z hz
    obtain ⟨g1, g2⟩ := g c m r s (o.1 ▸ e)
    have k := congrArg (·[j.val - 1]?) md.2.2.2.2.2.2.1
    simp only [List.getElem?_map, show ls.val[j.val - 1]? = some l from el, Option.map_some, o.2.2.2, show H.lastingKey z.2 = some v from hv,
      Option.map_eq_some_iff, Option.some.injEq, exists_eq_right] at k
    rw [Log.signedBy, md.2.2.2.2.2.1, List.length_map, idx_range j1 (hn ▸ j2), Option.bind_some, k]
    exact ⟨g1, g2⟩
  · obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.1 (ha j hj).1
    obtain ⟨v, hv, g⟩ := hC.2 _ b hb
    have l := hL.1.2.2.1 _ b hb
    split_ifs at e
    · rw [← Option.some.inj e, List.take_of_length_le l.le]; exact ⟨v, hv, g⟩
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 e
      rw [← e, List.take_left' l]; exact ⟨v, hv, g⟩

/-- For each size of committee and each plan in range, the strict stand-ins meet Premises and found a session in which
all parties but the last can be the members, and for each such set of members the premises of missing_votes hold
together and the run goes on to its seeds. -/
theorem stand_in_missing (big : 2 ^ 63 ≤ Usize.max) (n : ℕ) (n4 : 4 ≤ n) (n128 : n ≤ 128) (pl : setup.Plan) (hp : PlanOk pl) :
    ∃ X : varve_keys.Ext, @Premises X ∧ ∃ H K, @Setup.CallsAre X.toExt H ∧ Setup.Laws H ∧ Correct H ∧ @KemsAre X.toExt K ∧
      ∃ caller ls st seed secret id fresh, st.n.val = n ∧ @Founded X.toExt caller pl ls st seed secret id ∧
        Short st ((party st).erase n) ∧ ∀ M, Short st M → Lucky H.toSession st M id fresh K ∧
          ∃ r bs, @Ran X.toExt st M id fresh 9 r bs ∧ @Seeded st M id X.toExt r bs := by
  obtain ⟨sk, vk, hh, hk, hs, ha, caller, ls, st, seed, secret, id, hn, hF, sure⟩ := strict_in n n4 n128 pl hp
  letI X := strict sk vk
  let K : Kems := ⟨fun _ => List.replicate 64 0, fun _ => List.replicate 3168 0, fun _ _ => some (key (.repeat 32#usize 0#u8))⟩
  have hK : KemsAre K := ⟨fun _ => (spec_ok _).2 (by simp [K, nats]), fun _ => (spec_ok _).2 (by
    show nats (zeros .U8 3168#usize).val = List.replicate 3168 0
    rw [zeros_val, nats, List.map_replicate]; rfl), fun _ _ => (spec_ok _).2 rfl⟩
  have hH := calls_are hh hk hs
  obtain ⟨a1, a2⟩ := post (Setup.Proof.setups calls caller pl ls hH (laws hk hs)) hF.1
  have ok' := (Setup.Proof.in_range calls _ pl _ st (laws hk hs) (a1.1 rfl) (a2 st rfl)).1
  have mem : (n : F) ∈ party st := (mem_committee ok'.2.1).2 (by rw [val_cast (by omega)]; omega)
  refine ⟨X, premises hh hk hs ha, calls, K, hH, laws hk hs, correct hs, hK, caller, ls, st, seed, secret, id,
    fun _ => .repeat _ 0#u8, hn, hF, ⟨erase_subset .., ?_, fun c => notMem_erase _ _ (c.ge mem)⟩, fun M hM => ?_⟩
  · rw [card_erase_of_mem mem, (sizes ok').1]
    obtain ⟨a, b, c, d, -⟩ := ok'
    omega
  have hl : Lucky calls.toSession st M id (fun _ => .repeat _ 0#u8) K :=
    ⟨fun _ _ _ _ _ => sure.decaps .., fun _ _ _ _ _ => by
      show key (.repeat 32#usize 0#u8) = (calls.encaps _ _).2
      simp only [calls, read_ok (show ext.encapsulate _ _ = ok _ from rfl)]
      rfl, fun _ _ => let ⟨a, ha, hk⟩ := sure.keys _; ⟨a, ha, fun _ _ => sure.reply hk ..⟩⟩
  exact ⟨hl, missing_votes hH (laws hk hs) (correct hs) hK hh.seed big hF hM hl⟩

end Refine.Seed.Witness.Absent
