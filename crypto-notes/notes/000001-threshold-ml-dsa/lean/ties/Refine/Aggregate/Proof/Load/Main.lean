import Refine.Aggregate.Proof.Load.ModEnd
import Refine.Aggregate.Statement.Calls
open Aggregate.Iop.Fidelity Refine.Aggregate.Load aggregate_verify aggregate_verify.header aggregate_verify.pins aggregate_verify.pins.fields aggregate_verify.pins.two_layer aggregate_verify.systems

namespace Refine.Aggregate
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod
open Refine.Aggregate.Load (Made Siblings Turn nextU range_loop)
open Refine.Aggregate.Load.Mod (Pinned FirstStmt first_use)

abbrev There : Type := system.System 4#usize × alloc.vec.Vec (Option Usize)

theorem forall₂_exists {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
    ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons r rs, b, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨a, ha, r'⟩ := forall₂_exists rs b h
      exact ⟨a, List.mem_cons_of_mem _ ha, r'⟩

theorem table_nodup : (table.map Prod.fst).Nodup := by decide

theorem classes_nodup {F : Fixed Nw} {pins : List SystemPin} (h : List.Forall₂ (PinOk F) table pins) :
    (pins.map (·.class.val)).Nodup := by
  have key : ∀ (l₁ : List (ℕ × ℕ × ℕ × ℕ)) (l₂ : List SystemPin), List.Forall₂ (PinOk F) l₁ l₂ →
      l₂.map (·.class.val) = l₁.map Prod.fst := by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons r _ ih => simp only [List.map_cons, ih, r.1]
  rw [key _ _ h]; exact table_nodup

section
variable [X : aggregate_verify.Ext]

def Near (pins : List SystemPin) (j i : ℕ) : Prop :=
  ∃ p ∈ pins[j]?, ∃ q ∈ pins[i]?, p.pin.ln = q.pin.ln ∧ (X.files p.pin.files).2.1 = (X.files q.pin.files).2.1

def NoneBefore (pins : List SystemPin) (l : List (Option There)) (j i : ℕ) : Prop :=
  ∀ k < j, ∀ t, l[k]? = some (some t) → ¬ Near pins k i

theorem near_trans {pins : List SystemPin} {k j i : ℕ} (h1 : Near pins k j) (h2 : Near pins j i) : Near pins k i := by
  obtain ⟨p, hp, q, hq, e1, e2⟩ := h1
  obtain ⟨q', hq', r, hr, e3, e4⟩ := h2
  obtain rfl : q' = q := Option.some.inj (hq'.symm.trans hq)
  exact ⟨p, hp, r, hr, e1.trans e3, e2.trans e4⟩

theorem sibling_spec (pins : Slice SystemPin) (there : Slice (Option There)) (i : Usize)
    (hi : i.val < pins.length) (ht : i.val ≤ there.length) :
    systems.sibling pins there i ⦃ j => j.val ≤ i.val ∧ (j.val < i.val → ∃ t, there.val[j.val]? = some (some t) ∧
      ∃ p ∈ pins.val[j.val]?, ∃ q ∈ pins.val[i.val]?, p.pin.ln = q.pin.ln ∧
        (X.files p.pin.files).2.1 = (X.files q.pin.files).2.1) ∧ NoneBefore pins.val there.val j.val i.val ⦄ := by
  unfold systems.sibling systems.sibling_loop
  refine loop.spec_decr_nat (fun j => i.val - j.val) (fun j => j.val ≤ i.val ∧ NoneBefore pins.val there.val j.val i.val)
    _ _ _ ?_ (by simp [NoneBefore])
  intro j ⟨hj, hn⟩
  unfold systems.sibling_loop.body
  by_cases c : j < i
  · have cj : j.val < i.val := c
    have hjt : j.val < there.length := by omega
    have hjp : j.val < pins.length := by omega
    simp only [c, if_true]
    have hjt' : j.val < there.val.length := hjt
    have hjp' : j.val < pins.val.length := hjp
    have hi' : i.val < pins.val.length := hi
    have gj : pins.val[j.val]? = some pins.val[j.val] := List.getElem?_eq_getElem hjp'
    have gi : pins.val[i.val]? = some pins.val[i.val] := List.getElem?_eq_getElem hi'
    have gt : there.val[j.val]? = some there.val[j.val] := List.getElem?_eq_getElem hjt'
    have more : ¬ (∃ t, there.val[j.val]? = some (some t) ∧ Near pins.val j.val i.val) →
        NoneBefore pins.val there.val (j.val + 1) i.val := fun h k hk t ht' hnear => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact hn k hk t ht' hnear
      · exact h ⟨t, ht', hnear⟩
    step with Slice.index_usize_spec there j hjt as ⟨o, ho⟩
    have eo : there.val[j.val]? = some o := by simp [gt, ho]
    by_cases b : o.isSome
    · simp only [b, if_true]
      step with Slice.index_usize_spec pins j hjp as ⟨pq, hpq⟩
      rw [Pin.ln, bind_tc_ok]
      step with Slice.index_usize_spec pins i hi as ⟨pq1, hpq1⟩
      rw [Pin.ln, bind_tc_ok]
      have epq : pins.val[j.val]? = some pq := by simp [gj, hpq]
      have epq1 : pins.val[i.val]? = some pq1 := by simp [gi, hpq1]
      by_cases e : pq.pin.ln = pq1.pin.ln
      · simp only [e, if_true]
        step with Slice.index_usize_spec pins j hjp as ⟨pq2, hpq2⟩
        rw [Pin.terms, bind_tc_ok]
        step with Slice.index_usize_spec pins i hi as ⟨pq3, hpq3⟩
        rw [Pin.terms, bind_tc_ok]
        rw [Rust.slice_eq]
        simp only [bind_tc_ok]
        by_cases e2 : (X.files pq2.pin.files).2.1.val = (X.files pq3.pin.files).2.1.val
        · simp only [e2, decide_true, if_true, spec_ok]
          obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 b
          refine ⟨hj, fun _ => ⟨t, eo, pq, epq, pq1, epq1, e, ?_⟩, hn⟩
          rw [hpq, hpq1]; rw [hpq2, hpq3] at e2; exact (Slice.eq_iff _ _).2 e2
        · simp only [e2, decide_false, Bool.false_eq_true, ↓reduceIte]
          step as ⟨j1, hj1⟩
          have hnot : ¬ (∃ t, there.val[j.val]? = some (some t) ∧ Near pins.val j.val i.val) := by
            rintro ⟨t, -, p, hp, q, hq, -, e3⟩
            obtain rfl : p = pq := Option.some.inj (hp.symm.trans epq)
            obtain rfl : q = pq1 := Option.some.inj (hq.symm.trans epq1)
            apply e2; have := congrArg (·.val) e3; simpa [hpq, hpq1, hpq2, hpq3] using this
          have hj1' : j1.val = j.val + 1 := by scalar_tac
          have h3 : NoneBefore pins.val there.val j1.val i.val := hj1' ▸ more hnot
          refine ⟨?_, ?_⟩ <;> scalar_tac
      · simp only [e, if_false]
        step as ⟨j1, hj1⟩
        have hnot : ¬ (∃ t, there.val[j.val]? = some (some t) ∧ Near pins.val j.val i.val) := by
          rintro ⟨t, -, p, hp, q, hq, e3, -⟩
          obtain rfl : p = pq := Option.some.inj (hp.symm.trans epq)
          obtain rfl : q = pq1 := Option.some.inj (hq.symm.trans epq1)
          exact e e3
        have hj1' : j1.val = j.val + 1 := by scalar_tac
        have h3 : NoneBefore pins.val there.val j1.val i.val := hj1' ▸ more hnot
        refine ⟨?_, ?_⟩ <;> scalar_tac
    · obtain rfl : o = none := Option.not_isSome_iff_eq_none.1 b
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      step as ⟨j1, hj1⟩
      have hnot : ¬ (∃ t, there.val[j.val]? = some (some t) ∧ Near pins.val j.val i.val) := by
        rintro ⟨t, ht', -⟩; rw [eo] at ht'; cases ht'
      have hj1' : j1.val = j.val + 1 := by scalar_tac
      have h3 : NoneBefore pins.val there.val j1.val i.val := hj1' ▸ more hnot
      refine ⟨?_, ?_⟩ <;> scalar_tac
  · simp only [c, if_false, spec_ok]
    have : j.val = i.val := by scalar_tac
    exact ⟨by omega, fun h => by omega, this ▸ hn⟩

end

section
variable [X : aggregate_verify.Ext] (F : Fixed Nw) (file : ℕ → List UInt8)

def Made' (pins : List SystemPin) (wanted : List U8) (k : ℕ) (l : List (Option There)) : Prop :=
  l.length = k ∧ (∀ j < k, ∀ t, l[j]? = some (some t) → ∃ p ∈ pins[j]?, Load.Made (Pinned F file) p t ∧ p.class ∈ wanted) ∧
    (∀ j < k, ∀ p ∈ pins[j]?, p.class ∈ wanted → Decodes p → ∃ t, l[j]? = some (some t)) ∧
    ∀ j < k, ∀ t, l[j]? = some (some t) → NoneBefore pins l j j → ∃ p ∈ pins[j]?, systems.decode p = .ok (some t)

theorem decode_beside_spec (pins : Slice SystemPin) (there : Slice (Option There)) (i : Usize)
    (hi : i.val < pins.length) (ht : i.val ≤ there.length) (hP : pins.val = TWO_LAYER.val)
    (hp : ∀ p ∈ pins.val[i.val]?, Pinned F file p)
    (hm : ∀ j < i.val, ∀ t, there.val[j]? = some (some t) → ∃ p ∈ pins.val[j]?, Load.Made (Pinned F file) p t)
    (halone : ∀ j < i.val, ∀ t, there.val[j]? = some (some t) → NoneBefore pins.val there.val j j →
      ∃ p ∈ pins.val[j]?, systems.decode p = .ok (some t))
    (hF : ∀ b L, Tie.read (file b.val) = some L → F.Ms b = Tie.mats L) :
    systems.decode_beside pins there i ⦃ r => (∀ t ∈ r, ∃ p ∈ pins.val[i.val]?, Load.Made (Pinned F file) p t) ∧
      (∀ p ∈ pins.val[i.val]?, Decodes p → r.isSome) ∧
      ∀ t ∈ r, NoneBefore pins.val there.val i.val i.val → ∃ p ∈ pins.val[i.val]?, systems.decode p = .ok (some t) ⦄ := by
  have hpi : pins.val[i.val]? = some pins.val[i.val] := List.getElem?_eq_getElem (by simpa using hi)
  have hpin := hp _ hpi
  have first := first_use F file hF
  unfold systems.decode_beside
  step with sibling_spec pins there i hi ht as ⟨j, hj1, hj2, hj3⟩
  have hi' : i.val < pins.val.length := hi
  split
  · rename_i e
    step with Slice.index_usize_spec pins i hi as ⟨pq, hpq⟩
    have epq : pq = pins.val[i.val] := by simp_all
    subst epq
    obtain ⟨r, hr⟩ := (first.2 _ hpin).1
    rw [hr, spec_ok]
    refine ⟨fun t ht' => ⟨_, hpi, .alone hpin (by rw [hr, ht'])⟩, fun p hp' ⟨⟨t, e'⟩, _⟩ => ?_,
      fun t ht' _ => ⟨_, hpi, by rw [hr, ht']⟩⟩
    obtain rfl : p = pins.val[i.val] := Option.some.inj (hp'.symm.trans hpi)
    obtain rfl : r = some t := by simpa using hr.symm.trans e'
    rfl
  · rename_i e
    have hlt : j.val < i.val := by
      have : j.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq h)
      omega
    obtain ⟨t0, ht0, p, hp', q, hq, hln, hterms⟩ := hj2 hlt
    have near : Near pins.val j.val i.val := ⟨p, hp', q, hq, hln, hterms⟩
    have hjt : j.val < there.val.length := by have := ht; simp [Slice.length] at this; omega
    step with Slice.index_usize_spec there j (by simpa using hjt) as ⟨o, ho⟩
    have eo : o = some t0 := by
      rw [List.getElem?_eq_getElem (by simpa using (show j.val < there.length by omega))] at ht0
      simp_all
    subst eo
    step with Slice.index_usize_spec pins i hi as ⟨pq, hpq⟩
    subst hpq
    obtain ⟨p', hp'', hm'⟩ := hm j.val hlt t0 ht0
    obtain ⟨p0, hp0, hdec⟩ := halone j.val hlt t0 ht0 fun k hk t' ht' hnk => hj3 k hk t' ht' (near_trans hnk near)
    rcases t0 with ⟨s1, k1⟩
    obtain rfl : p' = p := Option.some.inj (hp''.symm.trans hp')
    obtain rfl : p0 = p' := Option.some.inj (hp0.symm.trans hp'')
    obtain rfl : q = pins.val[i.val] := Option.some.inj (hq.symm.trans hpi)
    have sib : Siblings pins.val[i.val] p0 := ⟨hterms, hln⟩
    obtain ⟨r, hr⟩ := (first.2 _ hpin).2 p0 (s1, k1) hm' sib
    refine (?_ : systems.decode_sharing _ s1 ⦃ r => (∀ t ∈ r, ∃ p ∈ (pins.val)[i.val]?, Load.Made (Pinned F file) p t) ∧
      (∀ p ∈ pins.val[i.val]?, Decodes p → r.isSome) ∧
      ∀ t ∈ r, NoneBefore pins.val there.val i.val i.val → ∃ p ∈ pins.val[i.val]?, systems.decode p = .ok (some t) ⦄)
    rw [show systems.decode_sharing pins.val[i.val] s1 = ok r from hr, spec_ok]
    refine ⟨fun t ht' => ⟨_, hpi, .shared hpin hm' sib (by rw [hr, ht'])⟩, fun p hp' hd => ?_,
      fun t _ hnb => absurd near (hnb j.val hlt _ ht0)⟩
    obtain rfl : p = pins.val[i.val] := Option.some.inj (hp'.symm.trans hpi)
    have hmem : p0 ∈ TWO_LAYER.val := hP ▸ List.mem_of_getElem? hp0
    obtain ⟨u, hu⟩ := hd.2 p0 hmem hln hterms (s1, k1) hdec
    rw [hu] at hr
    have e : r = some u := by simpa using hr.symm
    rw [e]; rfl

omit X in
theorem pins_of_spec : systems.pins_of .Module ⦃ v => v.val = TWO_LAYER.val ⦄ := by
  unfold systems.pins_of
  simp only [lift, bind_tc_ok]
  refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => ?_
  rw [← show (Array.to_slice TWO_LAYER).val = _ from Array.val_to_slice _, hv]
  rfl

theorem load_spec (wanted : Slice U8) (hp : ∀ p ∈ TWO_LAYER.val, Pinned F file p)
    (hF : ∀ b L, Tie.read (file b.val) = some L → F.Ms b = Tie.mats L) :
    systems.load .Module wanted ⦃ s => s.version = .Module ∧ s.pins.val = TWO_LAYER.val ∧
      Made' F file s.pins.val wanted.val s.pins.val.length s.there.val ⦄ := by
  unfold systems.load systems.load_loop
  refine spec_bind pins_of_spec fun pins hP => ?_
  rw [← hP] at hp
  have hd : (alloc.vec.Vec.deref pins).val = pins.val := by simp [alloc.vec.Vec.deref]
  have hn : (alloc.vec.Vec.len pins).val = pins.val.length := by simp
  refine spec_bind (range_loop _ (fun k (th : alloc.vec.Vec (Option There)) => Made' F file pins.val wanted.val k th.val)
    (fun th => Made' F file pins.val wanted.val pins.val.length th.val) 0#usize (alloc.vec.Vec.len pins) _
    ⟨by simp [alloc.vec.Vec.with_capacity], fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp),
      fun j hj => absurd hj (by simp)⟩ ?_ ?_)
    fun th hth => (spec_ok _).2 ⟨rfl, hP, hth⟩
  · intro it it' th i e _ hi ⟨hl, hm, hc, ha⟩
    have hi' : i.val < pins.val.length := by rw [← hn]; exact hi
    simp only [systems.load_loop.body, e, bind_tc_ok]
    unfold systems.decode_wanted
    have hi2 : i.val < (alloc.vec.Vec.deref pins).length := by simpa [Slice.length, hd] using hi'
    step with Slice.index_usize_spec (alloc.vec.Vec.deref pins) i hi2 as ⟨pq, hpq⟩
    rw [Rust.contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]), bind_tc_ok]
    have hpi : pins.val[i.val]? = some pq := by rw [hpq, List.getElem?_eq_getElem hi']; simp [hd]
    have keep : ∀ (u : Option There), (∀ t ∈ u, ∃ p ∈ pins.val[i.val]?, Load.Made (Pinned F file) p t ∧ p.class ∈ wanted.val) →
        (pq.class ∈ wanted.val → Decodes pq → u.isSome) →
        (∀ t ∈ u, NoneBefore pins.val th.val i.val i.val → ∃ p ∈ pins.val[i.val]?, systems.decode p = .ok (some t)) →
        (alloc.vec.Vec.push th u) ⦃ th1 => Made' F file pins.val wanted.val (i.val + 1) th1.val ⦄ := by
      intro u hu hw hal
      refine spec_mono (alloc.vec.Vec.push_spec th u (by have := pins.property; scalar_tac)) fun th1 e1 => ?_
      have old : ∀ j < i.val, th1.val[j]? = th.val[j]? := fun j c => by rw [e1, List.getElem?_append_left (by omega)]
      have new : th1.val[i.val]? = some u := by rw [e1, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
      have nb : ∀ j ≤ i.val, NoneBefore pins.val th1.val j j → NoneBefore pins.val th.val j j :=
        fun j hj h k hk t' ht' => h k hk t' (by rw [old k (by omega)]; exact ht')
      refine ⟨by rw [e1]; simp [hl], fun j hj t ht => ?_, fun j hj p hp' h1 h2 => ?_, fun j hj t ht hn => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        · exact hm j c t (old j c ▸ ht)
        · exact hu t (Option.some.inj (new.symm.trans ht))
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        · rw [old j c]; exact hc j c p hp' h1 h2
        · obtain rfl : p = pq := Option.some.inj (hp'.symm.trans hpi)
          obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (hw h1 h2)
          exact ⟨t, new⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        · exact ha j c t (old j c ▸ ht) (nb j c.le hn)
        · exact hal t (Option.some.inj (new.symm.trans ht)) (nb _ le_rfl hn)
    split
    · rename_i hw
      refine spec_bind (decode_beside_spec F file _ (alloc.vec.Vec.deref th) i hi2
        (by simp [Slice.length, alloc.vec.Vec.deref, hl]) (by rw [hd, hP]) (fun p hp' => hp p (hd ▸ List.mem_of_getElem? hp'))
        (fun j hj t ht => by
          obtain ⟨p, h1, h2, -⟩ := hm j hj t (by simpa [alloc.vec.Vec.deref] using ht)
          exact ⟨p, hd ▸ h1, h2⟩)
        (fun j hj t ht hn => by
          have := ha j hj t (by simpa [alloc.vec.Vec.deref] using ht) (by simpa [alloc.vec.Vec.deref] using hn)
          simpa [alloc.vec.Vec.deref] using this) hF) fun r ⟨hr, hs, hal⟩ => ?_
      have hd2 : (alloc.vec.Vec.deref th).val = th.val := by simp [alloc.vec.Vec.deref]
      rw [hd] at hr hs hal
      rw [hd2] at hal
      refine spec_bind (keep r (fun t ht => ?_) (fun _ h => hs pq hpi h) hal) fun th1 h1 => (spec_ok _).2 ⟨rfl, h1⟩
      obtain ⟨p, h1, h2⟩ := hr t ht
      obtain rfl : p = pq := Option.some.inj (h1.symm.trans hpi)
      exact ⟨p, h1, h2, by simpa using hw⟩
    · rename_i hw
      rw [bind_tc_ok]
      exact spec_bind (keep none (by simp) (fun h => absurd (by simpa using h) hw) (by simp)) fun th1 h1 => (spec_ok _).2 ⟨rfl, h1⟩
  · intro it th e hI
    simp only [systems.load_loop.body, e, bind_tc_ok]
    simpa [hn] using hI

end

theorem ready_spec (s : Systems) (i : Usize) (hi : i.val < s.there.val.length) :
    Systems.Insts.Aggregate_verifySystemsSource.ready s i ⦃ r => r = s.there.val[i.val] ⦄ := by
  unfold Systems.Insts.Aggregate_verifySystemsSource.ready
  have h : ¬ (i ≥ alloc.vec.Vec.len s.there) := by simp [alloc.vec.Vec.len]; scalar_tac
  rw [if_neg h]
  have hi2 : i.val < s.there.length := by simpa [alloc.vec.Vec.length] using hi
  step as ⟨o, ho⟩
  rcases o with _ | t <;> exact (spec_ok _).2 (by simp_all)

theorem numbers {F : Fixed Nw} (hk : ∀ p ∈ TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F.key (byte p.class))) :
    List.Forall₂ (PinOk F) table TWO_LAYER.val := by
  have h : List.Forall₂ (fun (x : ℕ × ℕ × ℕ × ℕ) (p : SystemPin) => p.class.val = x.1 ∧ p.pin.version.val = 0x7d ∧
      p.pin.lc.val = x.2.1 ∧ p.pin.ln.val = x.2.2.1 ∧
      p.pin.label.val = 0x7d + 2 ^ 8 * x.2.1 + 2 ^ 16 * x.2.2.1 + 2 ^ 24 + 2 ^ 48 * x.1 ∧
      Mod.maxWords.lookup x.1 = some p.pin.max_words.val) table TWO_LAYER.val := by
    unfold TWO_LAYER
    decide +kernel
  generalize TWO_LAYER.val = l at h hk
  generalize table = tb at h
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    obtain ⟨a, b, c, d, e, f⟩ := r
    exact .cons ⟨a, b, c, d, e, hk _ List.mem_cons_self, f⟩ (ih fun p hp => hk p (List.mem_cons_of_mem _ hp))

theorem load_holds [aggregate_verify.Ext] {F : Fixed Nw} {file} (hS : Stored F file) (wanted : Slice U8) :
    systems.load .Module wanted ⦃ s => Holds F (· ∈ bytes wanted.val) s ⦄ := by
  have num := numbers hS.keys
  have hp : ∀ p ∈ TWO_LAYER.val, Pinned F file p := fun p hp =>
    ⟨forall₂_exists num p hp, hS.packed p hp⟩
  refine spec_mono (load_spec F file wanted hp hS.matrices) fun s ⟨hsu, hP, hl, hm, hc, _⟩ => ?_
  have first := first_use F file hS.matrices
  rw [← hP] at num
  have nd := classes_nodup num
  have hd : (alloc.vec.Vec.deref s.pins).val = s.pins.val := by simp [alloc.vec.Vec.deref]
  refine ⟨fun b => ∃ (i : ℕ), ∃ p ∈ s.pins.val[i]?, byte p.class = b ∧ ∃ t, s.there.val[i]? = some (some t),
    ⟨hS.digest, hsu, alloc.vec.Vec.deref s.pins, rfl, hd ▸ num, fun i p hp' => ?_⟩, ?_, fun p hp' hw hdec => ?_⟩
  · rw [hd] at hp'
    have hi : i.val < s.pins.val.length := (List.getElem?_eq_some_iff.1 hp').1
    have hit : i.val < s.there.val.length := by rw [hl]; exact hi
    obtain ⟨r, er, hr⟩ := spec_imp_exists (ready_spec s i hit)
    subst hr
    refine ⟨s.there.val[i.val], er, ⟨fun h => ?_, fun h => ?_⟩, fun t ht => ?_⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
      exact ⟨i.val, p, hp', rfl, t, by rw [List.getElem?_eq_getElem hit, ht]⟩
    · obtain ⟨j, q, hq, hb, t, ht⟩ := h
      have hj : j < s.pins.val.length := (List.getElem?_eq_some_iff.1 hq).1
      have e : j = i.val := by
        have hpi := (List.getElem?_eq_some_iff.1 hp').2
        have hqj := (List.getElem?_eq_some_iff.1 hq).2
        have hc : q.class.val = p.class.val := congrArg Fin.val hb
        exact (List.Nodup.getElem_inj_iff nd (i := j) (j := i.val) (hi := by simpa using hj) (hj := by simpa using hi)).1
          (by simp [hpi, hqj, hc])
      subst e
      rw [List.getElem?_eq_getElem hit] at ht
      simp [Option.some.inj ht]
    · obtain ⟨p', hp'', hmade, -⟩ := hm i.val hi t (by rw [List.getElem?_eq_getElem hit]; exact congrArg some ht)
      obtain rfl : p' = p := Option.some.inj (hp''.symm.trans hp')
      exact first.1 p' t hmade
  · rintro b ⟨i, p, hp', rfl, t, ht⟩
    have hi : i < s.there.val.length := (List.getElem?_eq_some_iff.1 ht).1
    obtain ⟨p', hp'', -, hw⟩ := hm i (by rw [← hl]; exact hi) t ht
    obtain rfl : p' = p := Option.some.inj (hp''.symm.trans hp')
    exact List.mem_map_of_mem hw
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hP ▸ hp' : p ∈ s.pins.val)
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hw
    obtain rfl : x = s.pins.val[i].class := UScalar.eq_of_val_eq (congrArg Fin.val e)
    exact ⟨i, _, List.getElem?_eq_getElem hi, rfl, hc i hi _ (List.getElem?_eq_getElem hi) hx hdec⟩

theorem serves_spec (c : Header) (hc : c.version = .Module) (p : pin.Pin) :
    systems.serves c p = ok (decide (p.version = 125#u8 ∧ p.lc = c.lc ∧ p.ln = c.ln)) := by
  unfold systems.serves
  simp only [Pin.version, Pin.lc, Pin.ln, Header.impl.version,
    Header.impl.lc, Header.impl.ln, hc, Version.byte, bind_tc_ok]
  by_cases a : p.version = 125#u8 <;> by_cases b : p.lc = c.lc <;> simp [a, b]

theorem classes_of_spec (pins : Slice SystemPin) (c : Header) (hc : c.version = .Module) :
    systems.classes_of pins c ⦃ v => ∀ x, x ∈ v.val ↔
      ∃ p ∈ pins.val, p.class = x ∧ p.pin.version = 125#u8 ∧ p.pin.lc = c.lc ∧ p.pin.ln = c.ln ⦄ := by
  unfold systems.classes_of systems.classes_of_loop
  have hn : (Slice.len pins).val = pins.val.length := by simp [Slice.len]
  refine range_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length ≤ k ∧ ∀ x, x ∈ v.val ↔ ∃ p ∈ pins.val.take k,
      p.class = x ∧ p.pin.version = 125#u8 ∧ p.pin.lc = c.lc ∧ p.pin.ln = c.ln) _ 0#usize (Slice.len pins) _ (by simp) ?_ ?_
  · intro it it' v i e _ hi ⟨hl, hv⟩
    have hi' : i.val < pins.val.length := by rw [← hn]; exact hi
    have tk : pins.val.take (i.val + 1) = pins.val.take i.val ++ [pins.val[i.val]] := List.take_succ_eq_append_getElem hi'
    simp only [systems.classes_of_loop.body, e, bind_tc_ok]
    step with Slice.index_usize_spec pins i hi' as ⟨pq, hpq⟩
    rw [serves_spec c hc, bind_tc_ok]
    split
    · rename_i hs
      step with Slice.index_usize_spec pins i hi' as ⟨pq1, hpq1⟩
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by have := pins.property; scalar_tac)) fun v1 e1 => (spec_ok _).2
        ⟨rfl, by rw [e1]; simp; omega, fun x => ?_⟩
      rw [e1, tk, List.mem_append, hv, List.mem_singleton, hpq1]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [hpq] at hs
      exact or_congr_right ⟨fun h => ⟨h.symm, by simpa using hs⟩, fun h => h.1.symm⟩
    · rename_i hs
      refine (spec_ok _).2 ⟨rfl, Nat.le_succ_of_le hl, fun x => ?_⟩
      dsimp only
      rw [tk, hv]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rw [hpq] at hs
      exact (or_iff_left fun h => hs (by simpa using h.2)).symm
  · intro it v e ⟨_, hv⟩
    simp only [systems.classes_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 fun x => ?_
    rw [hv, List.take_of_length_le (by simp [hn])]

theorem loads : Loads := by
  intro X F file hS
  refine ⟨fun wanted => load_holds hS wanted, fun g c com h0 => ?_⟩
  obtain ⟨⟨-, -, n1, n2, -⟩, hsu, -, -, hcl, -⟩ := h0
  have key : ∀ p ∈ TWO_LAYER.val, (Serves (byte p.class) (KeyLists.listSize com) ↔
      p.pin.version = 125#u8 ∧ p.pin.lc = c.lc ∧ p.pin.ln = c.ln) := fun p hp => by
    obtain ⟨x, hx, a1, a2, a3, a4, -⟩ := forall₂_exists (numbers hS.keys) p hp
    have look : table.lookup (byte p.class).val = some x.2 := by
      have : ∀ x ∈ table, table.lookup x.1 = some x.2 := by decide
      exact (congrArg (table.lookup ·) a1).trans (this x hx)
    have su : p.pin.version = 125#u8 := UScalar.eq_of_val_eq a2
    unfold Serves shape
    rw [look, ← hcl]
    simp only [Option.map_some, Option.getD_some, Mod.Indices.Class.mk.injEq, ← a3, ← a4]
    exact ⟨fun h => ⟨su, UScalar.eq_of_val_eq h.2.1.1, UScalar.eq_of_val_eq h.2.1.2⟩,
      fun h => ⟨by simp, ⟨by rw [h.2.1], by rw [h.2.2]⟩, n1, n2⟩⟩
  unfold api.two_layer.load_for systems.load_for
  refine spec_bind pins_of_spec fun v hv => spec_bind (classes_of_spec _ c hsu) fun w hw => ?_
  have hd : (alloc.vec.Vec.deref v).val = TWO_LAYER.val := by simp [alloc.vec.Vec.deref, hv]
  have hd' : (alloc.vec.Vec.deref w).val = w.val := by simp [alloc.vec.Vec.deref]
  rw [hd] at hw
  refine spec_mono (load_holds hS _) fun s ⟨ready, fit, h1, h2⟩ => ⟨ready, fit, fun b hb => ?_, fun p hp hs => h2 p hp ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h1 b hb)
    obtain ⟨p, hp, rfl, h⟩ := (hw x).1 (hd' ▸ hx)
    exact (key p hp).2 h
  · exact List.mem_map_of_mem (hd' ▸ (hw _).2 ⟨p, hp, rfl, (key p hp).1 hs⟩)

end Refine.Aggregate
