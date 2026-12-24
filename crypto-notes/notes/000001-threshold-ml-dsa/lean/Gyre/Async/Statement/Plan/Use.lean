import Gyre.Async.Proof.Model.PlanGood
/-! # The plan of the specification: roles, masks and bits

This module proves the field `oneUse` of `Good` for the plan of the specification. It also proves `good_of_fits`,
which derives `Good` from `Fits` and from the fields of `Good` that read no numbering.

The module adds facts that `Good` does not ask for:
- Each bit serves one coordinate of one opening (`bits_once`), and the bits outnumber the coordinates by the spares
(`bitNo_lt`).
- The shape of each DEAL 1 that rule D12 allows passes the plan's test on steps (`allowed_of_counts`).

`maskWire` names the wires of the masks of the proofs of rules K6 and M2. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

def Use1.role : Use1 → Role
  | .attemptNo r => .attemptNo r
  | .head => .secret
  | .coef k g => .coef k g
  | .bits => .bits
  | .nu k i => .nu k i
  | .mask .. => .unread

open Classical in
noncomputable def roleAt (z : Sizes P A) (s : Sid P A) (η : Shape) (w : Wire) : Role :=
  if h : ∃ u, z.Live1 s (z.tau s η) η.proved u ∧ ∃ q ∈ z.places1 s η u, wireAt q = w then h.choose.role else .unread

open Classical in
noncomputable def role (z : Sizes P A) (s : Sid P A) (η : Shape) : Wire → Role
  | .pk _ ps => if h : ∃ ρ, ps ≠ [] ∧ ∀ q ∈ ps, roleAt z s η (wireAt q) = ρ then h.choose else .unread
  | w => roleAt z s η w

variable {c : Ctx K A P} {z : Sizes P A} {W : Ways K A} {base : Circ K A P} {s : Sid P A} {η : Shape}
  {ys : List Shape} {vals : List (Step × List A)}

theorem role_place {u : Use1} (hu : z.Live1 s (z.tau s η) η.proved u) {q : ℕ × ℕ × ℕ} (hq : q ∈ z.places1 s η u) :
    role z s η (wireAt q) = u.role := by
  have h : ∃ u, z.Live1 s (z.tau s η) η.proved u ∧ ∃ q' ∈ z.places1 s η u, wireAt q' = wireAt q := ⟨u, hu, q, hq, rfl⟩
  obtain ⟨h1, q', h2, e⟩ := h.choose_spec
  show roleAt z s η (wireAt q) = _
  rw [roleAt, dif_pos h, places1_apart h1 hu (wireAt_inj e ▸ h2) hq]

theorem role_pack {u : Use1} (hu : z.Live1 s (z.tau s η) η.proved u) (h1 : 1 ≤ z.count1 s u) (k : ℕ) :
    role z s η (.pk k (z.places1 s η u)) = u.role := by
  have hq : placeIn 1 η.eta (z.start1 s (z.tau s η) η.proved u) ∈ z.places1 s η u :=
    mem_inTurn.2 ⟨_, ⟨le_rfl, by omega⟩, rfl⟩
  have h : ∃ ρ, z.places1 s η u ≠ [] ∧ ∀ q ∈ z.places1 s η u, roleAt z s η (wireAt q) = ρ :=
    ⟨u.role, List.ne_nil_of_mem hq, fun _ hq => role_place hu hq⟩
  rw [role, dif_pos h, ← h.choose_spec.2 _ hq]
  exact role_place hu hq

theorem role_onPacks (z : Sizes P A) (s : Sid P A) (η : Shape) : Role.OnPacks (role z s η) := fun k ps hne v hv => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
  rw [role] at hne ⊢
  split_ifs at hne ⊢ with h
  · exact h.choose_spec.2 q hq
  · exact absurd rfl hne

theorem Reads.serves {φ : Form K A Wire} {u : Use1} (h : Reads z s η φ u) (hu : z.Live1 s (z.tau s η) η.proved u) :
    φ.Serves (role z s η) u.role := fun x y hk hw => h x y hk fun _ hq => hw _ (role_place hu hq)

theorem Use1.Own.inCircuit : ∀ {u : Use1}, u.Own → u.role.InCircuit
  | .attemptNo _, _ | .head, _ | .bits, _ => trivial

theorem kept_lt {n : ℕ} {w : A × ℕ} (h : (z.kept s vals)[n]? = some w) : w.2 < z.nbits s := by
  have h1 := List.snd_lt_of_mem_zipIdx (List.mem_filter.1 (List.mem_of_getElem? h)).1
  rw [List.length_take] at h1
  omega

theorem bitsForm_reads (k j : ℕ) : Reads z s η (bitsForm z W s η vals k j) .bits := fun x y _ hq => by
  simp only [bitsForm, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases e : (z.kept s vals)[z.bitNo s k j n]? with
  | none => rfl
  | some w =>
    simp only [Option.map_some, Option.getD_some, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [hq _ (mem_inTurn.2 ⟨_, ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (kept_lt e) _⟩, rfl⟩)]

theorem bits_once {k j y k' j' y' : ℕ} (hk : k < s.chunks') (hk' : k' < s.chunks') (hj : j ∈ s.positions')
    (hj' : j' ∈ s.positions') (hy : y < z.obits) (hy' : y' < z.obits) {w w' : A × ℕ}
    (h : (z.kept s vals)[z.bitNo s k j y]? = some w) (h' : (z.kept s vals)[z.bitNo s k' j' y']? = some w')
    (e : w.2 = w'.2) : k = k' ∧ j = j' ∧ y = y' := by
  have hnd : ((z.kept s vals).map (·.2)).Nodup :=
    (List.filter_sublist.map _).nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range')
  have hn : z.bitNo s k j y = z.bitNo s k' j' y' :=
    (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 h).1) hnd).1 (by simp [h, h', e])
  obtain ⟨e1, e2⟩ := pair_inj hn hy hy'
  obtain ⟨e3, e4⟩ := pair_inj e1 hk hk'
  have := (List.mem_range'_1.1 hj).1
  have := (List.mem_range'_1.1 hj').1
  exact ⟨e4, by omega, e2⟩

theorem bitNo_lt {k j y : ℕ} (hk : k < s.chunks') (hj : j ∈ s.positions') (hy : y < z.obits) :
    z.bitNo s k j y + z.spares < z.nbits s := by
  have := List.mem_range'_1.1 hj
  exact Nat.add_lt_add_right (pair_lt (pair_lt (by omega) hk) hy) _

theorem allowed_of_counts {dealers sts tag : ℕ} (hf : s.f < s.t) (h1 : s.t ≤ dealers ∧ dealers ≤ s.m)
    (h2 : s.t ≤ sts ∧ sts ≤ s.m) : Allowed s ⟨dealers - s.f, decide (sts ≤ 3 * s.f), tag⟩ :=
  ⟨hf, (dealers, sts), Finset.mem_product.2 ⟨Finset.mem_Icc.2 h1, Finset.mem_Icc.2 h2⟩, rfl, rfl⟩

variable (h : Fits c z W base)
include h

theorem oneUse_role (s : Sid P A) (η : Shape) (V : Step → List A) : c.OneUse s η V (role z s η) := by
  refine ⟨fun hs r hr w hw => ?_, fun k hk hr => ?_, fun hs hr k hk => ⟨fun g hg => ?_, fun hg => ?_, fun j _ => ?_⟩,
    role_onPacks z s η⟩
  · rw [h.circ] at hr hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    exact role_place (u := .attemptNo r) ⟨hs, hr⟩ hq
  · have ha := (allowed_of_runs h hr).1
    rw [h.circ] at hk ⊢
    split_ifs with hm
    · refine ⟨fun i hi => ?_, fun p hp => ?_⟩
      · have := List.mem_range'_1.1 hi
        exact role_pack (u := .nu k i) ⟨(h.steps s η k hk hm).1, (h.steps s η k hk hm).2, this.1, by omega⟩
          (h.basis s).1 _
      · obtain ⟨u, h0, hu, h1, h2, h3⟩ := h.prods s η _ k ha hk hm p hp
        exact ⟨u.role, h0.inCircuit, h1.serves hu, h2.serves hu, h3.serves hu⟩
    · intro φ hφ
      obtain ⟨u, h0, hu, h1⟩ := h.forms s η _ k ha hk hm φ hφ
      exact ⟨u.role, h0.inCircuit, h1.serves hu⟩
  · have := List.mem_range'_1.1 hg
    rw [coefWire h]
    exact role_pack (u := .coef k g) ⟨hs, hk, this.1, by omega⟩ (h.units k (hk.trans_le (chunks_le s))).1 _
  · rw [h.circ]
    exact (h.secret s η _ k hg).serves (u := .head) hs
  · rw [h.circ]
    exact (bitsForm_reads k j).serves (u := .bits) hs

theorem oneUse : ∀ s η V, ∃ role, c.OneUse s η V role := fun s η V => ⟨_, oneUse_role h s η V⟩

theorem good_of_fits
    (binds : ∀ r r' : A, r * r = r → r' * r' = r' → c.b1 r = c.b1 r' → r = r')
    (complete : ∀ s i prev N roots x, c.Claims s i prev x →
      (c.forms s i prev N roots (c.masked s i prev N roots x) 0).ev x *
          (c.forms s i prev N roots (c.masked s i prev N roots x) 1).ev x =
        (c.forms s i prev N roots (c.masked s i prev N roots x) 2).ev x)
    (forms_dealt : ∀ s i prev N roots ms k (x y : Val → A), (∀ v ∈ c.layout s prev, x v = y v) →
      (c.forms s i prev N roots ms k).lin x = (c.forms s i prev N roots ms k).lin y)
    (chkComplete : ∀ s η (pub : Pub P A) k j dg x, c.circ.mode s η k = .mul → η.proved = true →
      Ctx.endsMeet (c.chkEnds s η pub (.pre k) j (c.mkCheck s η pub (.pre k) j dg
        (c.chkPoint s η (.pre k) j dg (c.preVals s η pub.vals k x) x) x) x))
    (mulComplete : ∀ s ys (pub : Pub P A) k j x salts, c.circ.mode s (.first ys) k = .mul →
      Ctx.endsMeet (c.endVals s ys pub (.pre k) j (c.mkProof s ys pub (.pre k) j
        (c.mulCols s ys (.pre k) j (c.preVals s (.first ys) pub.vals k x) x) (c.mulMasks s ys (.pre k) j x) x salts) x))
    (reads_lower : ∀ s η st, ∀ r ∈ c.circ.reads s η st,
      r ∈ c.steps s η ∧ r.rank (c.circ.npre s η) < st.rank (c.circ.npre s η) ∧ (r.needs = none ∨ r.needs = st.needs))
    (psi_reads : ∀ s η r, s.hd.kind = .sign → r < c.circ.nattempts s η →
      Step.w r ∈ c.circ.reads s η (.psi r) ∧ Step.psi r ∈ c.circ.reads s η (.lam r) ∧
        Step.w r ∈ c.circ.reads s η (.lam r))
    (attemptSet_size : 1 ≤ c.circ.attemptSet ∧ c.circ.attemptSet ≤ 4)
    (pub_reads : ∀ s η, s.fromBlank = true → Step.rho ∈ c.circ.reads s η .pub)
    (coms_reads : ∀ s η, c.circ.reads s η .coms = c.circ.reads s η .give) : c.Good :=
  { binds, complete, forms_dealt, chkComplete, mulComplete, reads_lower, psi_reads, attemptSet_size := attemptSet_size,
    pub_reads, coms_reads
    mulFresh := mulFresh h
    attemptIn := attemptIn h
    attemptFresh := attemptFresh h
    attemptOnly := attemptOnly h
    coefFresh := coefFresh h
    oneUse := oneUse h
    attempts_max := attempts_max h }

/-- The wire of the mask with indices `k`, `j` and `n` in the proof of run `run`. For `run = 1` the function uses `mask1`
with `.first ys`. For any other run it uses `mask2` with the whole list `ys`. -/
def maskWire (z : Sizes P A) (s : Sid P A) (ys : List Shape) (k run j n : ℕ) : Wire :=
  if run = 1 then mask1 z s (.first ys) k j n else mask2 z s ys k j n

end Gyre.Async.Plan
