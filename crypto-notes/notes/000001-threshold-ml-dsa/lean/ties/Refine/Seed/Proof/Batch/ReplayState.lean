import Refine.Seed.Proof.Batch.ReplayCode
import Refine.Seed.Proof.Batch.Middle

/-! # The replay's statements -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (dealing parts sharing checked trueShare trueId trueDeal entry)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

/-! ## Loops over the active parties -/

theorem members_at {A : Finset F} {l : List U16} (h : nats l = numbers A) {k : ℕ} (hk : k < l.length) :
    ∃ h' : k < (rising A).length, (rising A)[k] = pt l[k] ∧ (rising A).idxOf (pt l[k]) = k := by
  have e : fvs l = rising A := (Is.of_numbers h).eq
  have h' : k < (rising A).length := by rw [← e]; simpa [fvs] using hk
  have a : (rising A)[k] = pt l[k] := by simp only [← e, fvs, List.getElem_map]; rfl
  exact ⟨h', a, by rw [← a]; exact (rising_rises A).nodup.idxOf_getElem k h'⟩

theorem mem_members {A : Finset F} {l : List U16} (h : nats l = numbers A) {i : F} :
    i ∈ A ↔ ∃ k, ∃ hk : k < l.length, pt l[k] = i := by
  rw [← pts_numbers h, pts_mem]
  exact ⟨fun ⟨x, hx, e⟩ => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; exact ⟨k, hk, e⟩,
    fun ⟨k, hk, e⟩ => ⟨_, List.getElem_mem hk, e⟩⟩

/-- A loop over the active parties that adds each to the sets of the replay by three tests. -/
theorem found_loop {σ β : Type} {A : Finset F} (l : List U16) (hl : nats l = numbers A)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (get : σ → varve_keys.blame.Found) (J : σ → Prop)
    (P Q R : F → Prop) (post : β → Prop) (b : Usize) (hb : b.val = l.length) (s : σ) {N S Ab : Finset F}
    (h0 : Rep A (get s) N S Ab) (hJ : J s)
    (hs : ∀ (k : Usize) it it' s' N S Ab (hk : k.val < l.length), nextOf it = ok (some k, it') → J s' → Rep A (get s') N S Ab →
      (get s').absent.val.length ≤ (get s).absent.val.length + k.val → body (it, s') ⦃ r => ∃ s'', r = cont (it', s'') ∧ J s'' ∧
        Rep A (get s'') (addIf (P (pt l[k.val])) (pt l[k.val]) N) (addIf (Q (pt l[k.val])) (pt l[k.val]) S)
          (addIf (R (pt l[k.val])) (pt l[k.val]) Ab) ∧ (get s'').absent.val.length ≤ (get s').absent.val.length + 1 ⦄)
    (hd : ∀ it it' s', nextOf it = ok (none, it') → J s' → Rep A (get s') (N ∪ A.filter P) (S ∪ A.filter Q) (Ab ∪ A.filter R) →
      (get s').absent.val.length ≤ (get s).absent.val.length + l.length → body (it, s') ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  refine index_loop body (fun k s' => J s' ∧ Rep A (get s') (N ∪ (pts (l.take k)).filter P) (S ∪ (pts (l.take k)).filter Q)
    (Ab ∪ (pts (l.take k)).filter R) ∧ (get s').absent.val.length ≤ (get s).absent.val.length + k) _ _ _ _ (by simp)
    ⟨hJ, by simpa [pts_nil] using h0, by simp⟩ ?_ ?_
  · rintro k it it' s' hk e ⟨a1, a2, a3⟩
    refine spec_mono (hs k it it' s' _ _ _ (by omega) e a1 a2 a3) ?_
    rintro _ ⟨s'', rfl, b1, b2, b3⟩
    refine ⟨s'', rfl, b1, ?_, by omega⟩
    rw [pts_take_succ _ (by omega), filter_insert_union, filter_insert_union, filter_insert_union]
    exact b2
  · rintro it it' s' e ⟨a1, a2, a3⟩
    rw [hb, List.take_length, pts_numbers hl] at a2
    exact hd it it' s' e a1 a2 (hb ▸ a3)

/-! ## Statements -/

/-- What a noted statement says on the dealer at place k. -/
theorem said_entry (hI : Inv H st γ π c m t) {j y} (hy : t.first .state j = some y) {i : F} (hi : i ∈ activeOf st m) (d : Dig) :
    let v := saidV #(activeOf st m) y.body ((rising (activeOf st m)).idxOf i) d
    (v = 2 ↔ entry m j i = some (false, d)) ∧ (v ≠ 2 ∧ v ≠ 1 ↔ ∀ b, entry m j i ≠ some (b, d)) := by
  obtain ⟨-, k, e, -⟩ := hI.first .state j y hy
  simp only [entry, e, bodyOf, saidV, hi, true_and]
  generalize y.body.getD (49 * (rising (activeOf st m)).idxOf i) 0 = u
  by_cases c1 : y.body.length = 49 * #(activeOf st m) <;>
    by_cases c2 : digIn y.body (49 * (rising (activeOf st m)).idxOf i + 1) = d <;>
    by_cases c3 : u = 1 <;> by_cases c4 : u = 2 <;> simp_all

variable (H st γ m) in
/-- The code's dealings are those that the seeds sk give, member by member. -/
def Dealings (fr : deal.Frame) (sk : F → Key) (dealt : List varve_keys.blame.True) : Prop :=
  dealt.length = fr.members.val.length ∧ ∀ k (h1 : k < dealt.length) (h3 : k < fr.members.val.length),
    TrueIs H st γ m (pt fr.members.val[k]) (sk (pt fr.members.val[k])) dealt[k]

theorem share_eq {sd : F → Option Key} {sk : F → Key} (hsd : ∀ i ∈ activeOf st m, sd i = some (sk i)) (q T) {i j : F}
    (hi : i ∈ activeOf st m) (hj : j ∈ activeOf st m) : trueShare q T m sd j i =
      if i = j then some fun κ => (sharing q T (frameOf q m) i (sk i) κ i).1 else (parts q T (frameOf q m) i (sk i) j).bind
        (checked q T (frameOf q m) i (dealing q T (frameOf q m) i (sk i)) j (sk j)) := by
  simp only [trueShare, hsd i hi, hsd j hj, Option.bind_some]

variable [varve_keys.Ext]

theorem dk_spec (hH : CallsAre H) (seed : source.Source) {s : Key} {j : ℕ} {n : Dig} (hs : sourceOf seed = (s, j, n)) (hj : j < 256)
    {β : Type} (k : zeroize.Zeroizing (alloc.vec.Vec U8) → Result β) (P : β → Prop)
    (hk : ∀ dk, nats dk.val.val = H.S.kemExpanded (H.S.drawWide s j n 0 0) → k dk ⦃ P ⦄) :
    (do let z ← count.kem_seed seed
        let dk ← ext.kem_expanded z.val
        k dk) ⦃ P ⦄ := by
  have q1 : key seed.seed.val = s := congrArg Prod.fst hs
  have q2 : seed.owner.val = j := congrArg (·.2.1) hs
  have q3 : dig seed.context = n := congrArg (·.2.2) hs
  unfold count.kem_seed
  refine spec_bind (source_wide_spec H.S hH.1 seed 0#u8 0#u16 (by omega)) fun z hz => ?_
  refine spec_bind (CallsAre.kemExpanded_is hH.1 _) fun dk hdk => hk dk ?_
  rw [hdk, hz, q1, q2, q3]; rfl

variable (H st γ m) in
/-- The three tests of the replay on a member's statement. -/
def StateNamed (sd : F → Option Key) (j : F) : Prop := ∃ i ∈ activeOf st m, ∃ y ∈ trueId (planOf H st γ m) (tables H st) m sd i,
  entry m j i = some (false, y) ∧ (trueShare (planOf H st γ m) (tables H st) m sd j i).isSome
variable (H st γ m) in
def StateSilent (sd : F → Option Key) (j : F) : Prop := ∃ i ∈ activeOf st m, ∀ b,
  ∀ y ∈ trueId (planOf H st γ m) (tables H st) m sd i, entry m j i ≠ some (b, y)

section
variable (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame} (h : Framed H st γ m fr) (hI : Inv H st γ π c m t)
  {tw : Finset F} {x : varve_keys.blame.Record} (hR : Rec st t.first tw x) {sd : F → Option Key} {sk : F → Key}
  (hsd : ∀ i ∈ activeOf st m, sd i = some (sk i)) {dealt : Slice varve_keys.blame.True} (hd : Dealings H st γ m fr sk dealt.val)
  {ids : Slice (Std.Array U8 48#usize)} (hl : ids.val.length = fr.members.val.length)
  (hi : ∀ k (h1 : k < ids.val.length) (h3 : k < fr.members.val.length),
    trueId (planOf H st γ m) (tables H st) m sd (pt fr.members.val[k]) = some (dig ids.val[k]))
include hH hr h hI hR hsd hd hl hi

theorem statement_spec {f : varve_keys.blame.Found} {N S Ab : Finset F} (hp : Rep (activeOf st m) f N S Ab) (j : U16)
    (hj : j.val ∈ numbers (activeOf st m)) (seed : source.Source)
    (hs : sourceOf seed = (sk (pt j), j.val, nameOf (planOf H st γ m) m)) (hb : f.absent.val.length < 2 ^ 20) :
    varve_keys.blame.statement fr x j seed dealt ids f ⦃ g =>
      Rep (activeOf st m) g (addIf (StateNamed H st γ m sd (pt j)) (pt j) N) (addIf (StateSilent H st γ m sd (pt j)) (pt j) S)
        (addIf (Absent t.first .state (pt j)) (pt j) Ab) ∧ g.absent.val.length ≤ f.absent.val.length + 1 ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨jA, jv, j1, j2⟩ := party_of h.many a3 hj
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  have hG : count.GOOD.val = 1 := by unfold count.GOOD; rfl
  have hC : count.COMPLAINT.val = 2 := by unfold count.COMPLAINT; rfl
  unfold varve_keys.blame.statement
  refine spec_bind (find_spec a3 (fun s j y hy => h.many.1 (hI.first s j y hy).1) hR .State rfl j (by omega)) fun o ho => ?_
  cases o with
  | none =>
    have sn : m.seen .state (pt j) = none := hI.unseen _ _ ho
    obtain ⟨i, iA⟩ : (activeOf st m).Nonempty := card_pos.1 (by omega)
    refine spec_mono (lack_spec hp j hj hb) fun g ⟨g1, g2⟩ => ⟨?_, g2.le⟩
    rwa [addIf_neg (by simp [StateNamed, entry, sn]), addIf_pos (P := StateSilent H st γ m sd (pt j)) ⟨i, iA, by simp [entry, sn]⟩,
      addIf_pos (P := Absent t.first .state (pt j)) ho]
  | some a =>
    obtain ⟨ha, y, e1, -, -, e4⟩ := ho
    replace e1 : t.first .state (pt j) = some y := e1
    simp only [wraps, bind_tc_ok]
    refine dk_spec hH seed hs (by omega) _ _ fun dk hdk => ?_
    rw [addIf_neg (P := Absent t.first .state (pt j)) (by simp [Absent, e1])]
    let Pn (i : F) : Prop := ∃ y ∈ trueId (planOf H st γ m) (tables H st) m sd i,
      entry m (pt j) i = some (false, y) ∧ (trueShare (planOf H st γ m) (tables H st) m sd (pt j) i).isSome
    let Ps (i : F) : Prop := ∀ b, ∀ y ∈ trueId (planOf H st γ m) (tables H st) m sd i, entry m (pt j) i ≠ some (b, y)
    unfold varve_keys.blame.statement_loop
    refine index_loop _ (fun k (z : varve_keys.blame.Record × varve_keys.blame.Found) => z.1 = x ∧
      Rep (activeOf st m) z.2 (addIf (∃ i ∈ fr.members.val.take k, Pn (pt i)) (pt j) N)
        (addIf (∃ i ∈ fr.members.val.take k, Ps (pt i)) (pt j) S) Ab ∧ z.2.absent = f.absent) _ _ _ _ (by simp)
      ⟨rfl, by rw [addIf_neg (by simp), addIf_neg (by simp)]; exact hp, rfl⟩ ?_ ?_
    · rintro k it it' ⟨x', g⟩ hk e ⟨rfl, b1, b2⟩
      have k1 : k.val < ids.val.length := by simpa using hk
      have k2 : k.val < fr.members.val.length := by omega
      have k3 : k.val < dealt.val.length := by rw [hd.1]; exact k2
      dsimp only at b1 b2
      obtain ⟨-, -, ix⟩ := members_at hm k2
      have iN : fr.members.val[k.val].val ∈ numbers (activeOf st m) := hm ▸ List.mem_map_of_mem (List.getElem_mem k2)
      have iA := pt_mem iN
      have tn : ∀ P : F → Prop, (∃ i ∈ fr.members.val.take (k.val + 1), P (pt i)) ↔
          (∃ i ∈ fr.members.val.take k.val, P (pt i)) ∨ P (pt fr.members.val[k.val]) := fun P => by
        rw [take_succ _ k2]; simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      obtain ⟨s1, s2⟩ := said_entry hI e1 iA (dig ids.val[k.val])
      rw [ix] at s1 s2
      have en : Pn (pt fr.members.val[k.val]) ↔ saidV #(activeOf st m) y.body k.val (dig ids.val[k.val]) = 2 ∧
          (trueShare (planOf H st γ m) (tables H st) m sd (pt j) (pt fr.members.val[k.val])).isSome := by
        simp only [Pn, hi k.val k1 k2, Option.mem_def, Option.some.injEq, exists_eq_left', s1]
      have es : Ps (pt fr.members.val[k.val]) ↔ saidV #(activeOf st m) y.body k.val (dig ids.val[k.val]) ≠ 2 ∧
          saidV #(activeOf st m) y.body k.val (dig ids.val[k.val]) ≠ 1 := by
        simp only [Ps, hi k.val k1 k2, Option.mem_def, Option.some.injEq, forall_eq', s2]
      have fin : ∀ (g' : varve_keys.blame.Found) (u v : Prop), (u ↔ Pn (pt fr.members.val[k.val])) → (v ↔ Ps (pt fr.members.val[k.val])) →
          Rep (activeOf st m) g' (addIf u (pt j) (addIf (∃ i ∈ fr.members.val.take k.val, Pn (pt i)) (pt j) N))
            (addIf v (pt j) (addIf (∃ i ∈ fr.members.val.take k.val, Ps (pt i)) (pt j) S)) Ab → g'.absent = g.absent →
          ∃ s', (cont (it', x', g') : ControlFlow _ varve_keys.blame.Found) = cont (it', s') ∧ s'.1 = x' ∧
            Rep (activeOf st m) s'.2 (addIf (∃ i ∈ fr.members.val.take (k.val + 1), Pn (pt i)) (pt j) N)
              (addIf (∃ i ∈ fr.members.val.take (k.val + 1), Ps (pt i)) (pt j) S) Ab ∧ s'.2.absent = f.absent :=
        fun g' u v hu hv g1 g2 => ⟨_, rfl, rfl, by
          rw [addIf_addIf, addIf_addIf, hu, hv, ← tn Pn, ← tn Ps] at g1; exact g1, g2.trans b2⟩
      unfold varve_keys.blame.statement_loop.body
      simp only [e, wraps, bind_tc_ok]
      step as ⟨z, hz⟩
      step as ⟨d, hd'⟩
      refine spec_bind (verdict_spec fr z.body.slice k d k2 (by simp only [alloc.vec.Vec.length]; omega)) fun v hv => ?_
      rw [slice_val, show nats z.body.val = y.body by rw [hz]; exact e4, hd', show fr.members.length = _ from lm] at hv
      rw [← hv] at en es
      split
      · rename_i c1
        have v2 : v.val = 2 := by rw [c1, hC]
        step as ⟨i, hi'⟩
        split
        · rename_i c2
          refine spec_bind (name_spec b1 j hj) fun g' ⟨g1, g2⟩ => ret (fin g' True False ?_ ?_ ?_ g2)
          · rw [en, share_eq hsd _ _ iA jA, if_pos (by rw [← hi', c2])]; simp [v2]
          · rw [es]; simp [v2]
          · rwa [addIf_true, addIf_false]
        · rename_i c2
          step as ⟨i1, hi1⟩
          step as ⟨tr, htr⟩
          have ne : pt fr.members.val[k.val] ≠ pt j := fun e => c2 (by
            rw [hi']; exact pt_inj (numbers_small iN) (numbers_small hj) e)
          refine spec_bind (receive_true hH hr h i1 j (hi1 ▸ iN) hj (by rw [hi1, ← hi']; exact c2) (sk (pt i1)) (sk (pt j)) tr
            (by rw [htr, hi1]; exact hd.2 k.val k3 k2) dk.val.slice hdk) fun o ho => ?_
          have so : o.isSome = (trueShare (planOf H st γ m) (tables H st) m sd (pt j) (pt fr.members.val[k.val])).isSome := by
            rw [share_eq hsd _ _ iA jA, if_neg ne, ← hi1, ← Option.isSome_map (f := sharesV), ho, Option.isSome_map]
          cases o with
          | some _ =>
            simp only [Option.isSome_some, if_true]
            refine spec_bind (name_spec b1 j hj) fun g' ⟨g1, g2⟩ => ret (fin g' True False ?_ ?_ ?_ g2)
            · rw [en, ← so]; simp [v2]
            · rw [es]; simp [v2]
            · rwa [addIf_true, addIf_false]
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            refine ret (fin g False False ?_ ?_ ?_ rfl)
            · rw [en, ← so]; simp
            · rw [es]; simp [v2]
            · rwa [addIf_false, addIf_false]
      · rename_i c1
        have v2 : v.val ≠ 2 := fun e => c1 (UScalar.eq_of_val_eq (e.trans hC.symm))
        split
        · rename_i c2
          have v1 : v.val ≠ 1 := fun e => by simp [UScalar.eq_of_val_eq (e.trans hG.symm)] at c2
          refine spec_bind (miss_spec b1 j hj) fun g' ⟨g1, g2, _⟩ => ret (fin g' False True ?_ ?_ ?_ g2)
          · rw [en]; simp [v2]
          · rw [es]; simp [v1, v2]
          · rwa [addIf_true, addIf_false]
        · rename_i c2
          have v1 : v.val = 1 := by rw [← hG]; simpa using c2
          refine ret (fin g False False ?_ ?_ ?_ rfl)
          · rw [en]; simp [v2]
          · rw [es]; simp [v1]
          · rwa [addIf_false, addIf_false]
    · rintro it it' ⟨x', g⟩ e ⟨rfl, b1, b2⟩
      unfold varve_keys.blame.statement_loop.body
      simp only [e, bind_tc_ok]
      have all : ∀ P : F → Prop, (∃ i ∈ fr.members.val, P (pt i)) ↔ ∃ i ∈ activeOf st m, P i := fun P => by
        rw [← pts_numbers hm]; simp [pts]
      rw [List.take_of_length_le (by simp; omega), all Pn, all Ps] at b1
      exact ⟨_, rfl, b1, by rw [show g.absent = _ from b2]; omega⟩

/-- The statements of all members. -/
theorem statements_spec {f : varve_keys.blame.Found} {N S Ab : Finset F} (hp : Rep (activeOf st m) f N S Ab)
    (seeds : alloc.vec.Vec source.Source) (hs1 : seeds.val.length = fr.members.val.length)
    (hs2 : ∀ k (h1 : k < seeds.val.length) (h2 : k < fr.members.val.length), sourceOf seeds.val[k] =
      (sk (pt fr.members.val[k]), fr.members.val[k].val, nameOf (planOf H st γ m) m))
    (hb : f.absent.val.length + fr.members.val.length < 2 ^ 20) :
    varve_keys.blame.replay_loop2 { start := 0#usize, «end» := seeds.len } x f seeds fr ⟨dealt⟩ ⟨ids⟩ ⦃ o => o.2 = fr ∧
      Rep (activeOf st m) o.1 (N ∪ (activeOf st m).filter (StateNamed H st γ m sd))
        (S ∪ (activeOf st m).filter (StateSilent H st γ m sd)) (Ab ∪ (activeOf st m).filter (Absent t.first .state)) ∧
      o.1.absent.val.length ≤ f.absent.val.length + fr.members.val.length ⦄ := by
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  unfold varve_keys.blame.replay_loop2
  refine found_loop _ hm _ id (fun _ => True) (StateNamed H st γ m sd) (StateSilent H st γ m sd) (Absent t.first .state) _ _
    (by simp [hs1]) f hp trivial ?_ ?_
  · intro k it it' g N S Ab hk e _ b1 b2
    unfold varve_keys.blame.replay_loop2.body
    simp only [e, wraps, bind_tc_ok, id, true_and] at b1 b2 ⊢
    step as ⟨j, hj⟩
    step as ⟨s, hs⟩
    refine spec_bind (statement_spec hH hr h hI hR hsd hd hl hi b1 j (hm ▸ hj ▸ List.mem_map_of_mem (List.getElem_mem hk)) s
      (by rw [hs, hj]; exact hs2 _ _ hk) (by omega)) fun g' ⟨g1, g2⟩ => ret ⟨g', rfl, hj ▸ g1, g2⟩
  · intro it it' g e _ b1 b2
    unfold varve_keys.blame.replay_loop2.body
    simp only [e, bind_tc_ok]
    exact ret ⟨_, rfl, rfl, b1, b2⟩
end

end Refine.Seed.Batch.Proof
