import MoulinUnaided.Proof.Box.KeepWaveTurn
open Common Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep MoulinUnaided.Box.KeepWave
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O : Table} {D : Duo G} {s : State G} {c : ℕ} {a : Request G} {u : Run G} {P : Finset (Party G)} {key : StoredShare}

namespace KeepWave
theorem notes_other (n : ℕ → Tn → Note) (r₀ : ℕ) {o : Tn → Option Note} {S : Finset Tn} (h : ∀ i ∉ S, o i = none) (r i)
    (e : ¬ (r = r₀ ∧ i ∈ S)) : update n r₀ (fun i => (o i).getD (n r₀ i)) r i = n r i := by
  by_cases z : r = r₀
  · subst z; rw [update_self, h i fun y => e ⟨rfl, y⟩]; rfl
  · rw [update_of_ne z]
theorem gvOn_congr {K K' : Known} {i x} (row : K'.row = K.row) (s : K'.s = K.s) (h : K'.τ i = { K.τ i with stage := x }) :
    K'.gvOn i a = K.gvOn i a := by simp only [Known.gvOn, Known.gv, row, s, h]
theorem took_le (ha : a ∈ s.requests) (l : s.Leads a.run a.party) (o : a.out2.isSome) : #a.took ≤ s.hidden :=
  (if_pos ⟨l, o⟩).symm.trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map_of_mem (f := fun a : Request G => if s.Leads a.run a.party ∧ a.out2.isSome then #a.took else 0) ha))
theorem unpad_digits {v} (h : a.out2 = some v) (t : s.Tagged u.parties a.run a.start) :
    s.unpad u c a = some (.digits v, s.request c { a with out2 := none }) := by simp only [State.unpad, h, t, if_true]
theorem unpad_values {L v} (o : a.out2 = none) (h : a.out3 = some (L, v)) (t : s.Tagged u.parties a.run L) :
    s.unpad u c a = some (.values v, s.request c { a with out3 := none }) := by simp only [State.unpad, o, h, t, if_true]
theorem unpad_sums {L v} (o : a.out2 = none) (o' : a.out3 = none) (h : a.out4 = some (L, v)) (t : s.Tagged u.parties a.run L) :
    s.unpad u c a = some (.values v, s.request c { a with out4 := none }) := by simp only [State.unpad, o, o', h, t, if_true]
theorem unpad_after (ha : s.requests[c]? = some a) {b : Request G} (e : s.runs[b.run]? = some u) {x b'}
    (h : (s.request c b).unpad u c b = some (x, (s.request c b).request c b')) :
    fixed O (answer (.unpad c) (s.request c b)) = PMF.pure (some x, s.request c b') := by
  have e1 : (s.request c b).requests[c]? = some b := List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  have e2 : (s.request c b).runs[b.run]? = some u := e
  simp only [answer, State.inRequest, State.inRun, e1, e2, Option.elim, fixed_tried, fixed_pure, PMF.pure_map, h, Option.map]
  simp only [State.request, List.set_set]
end KeepWave

variable (F : D.Facts O) (ha : D.1.s.requests[c]? = some a) (e : D.1.s.runs[a.run]? = some (.batch P key))
  (l : lead P = some a.party)
include F ha e l
theorem keeps_digits {v} (hv : a.out2 = some v) (t : D.1.s.Tagged P a.run a.start) :
    All (onBox G O (D.1.aim (.batch P key) c a) D.2) fun r => (∃ v', r.1.s = D.1.s.request c { a with out2 := some v' }) ∧
      (Duo.set r (D.1.s.request c { a with out2 := none })).Facts O := by
  have am := List.mem_of_getElem? ha
  have w := F.waved a am P key e l
  have lt := (F.has e).lt
  have hk := Duo.holder_at lt
  have o : a.out2.isSome := by rw [hv]; rfl
  have took : ({i | (v i).isSome} : Finset Tn) = a.took := by ext i; simpa using (w.out2 v hv i).1
  let K := D.known O 0 a.run (.batch P key)
  let n (i : Tn) : Note := { K.note i with W := a.dw i + (K.note i).mw + K.packed a.A i }
  let N (i : Tn) (τ : Moulin.Proof.Box.Attempt) (x : Moulin.Proof.Box.Stage) : Prop := x = .opened a.mu (Common.image a.A τ.y)
    (O.pick K.row a.A a.mu (unpack (n i).W + shown K.row a.A (K.note i).tie))
  simp only [Sim.aim, hv, onBox_map]
  refine All.map ((onTries_all (fun S l => ∃ t', l = D.2.set key.of { D.holder key.of with tries := t' } ∧
    Moves a.run S N (D.holder key.of).tries t' ∧ t'.mus = List.replicate #S a.mu ++ (D.holder key.of).tries.mus)
    (fun i o => o.map (·.2) = (v i).map fun _ => n i) (fun _ h => by rw [h]; rfl) ?_ ⟨_, (set_again hk).symm, .refl, rfl⟩).mono ?_)
  · rintro S i x _ ni sub hx ⟨t', rfl, mv, mus⟩
    have hi : i ∈ a.took := (w.out2 v hv i).1.1 (by rw [hx]; rfl)
    obtain ⟨τ, hτ, st⟩ := (w.out2 v hv i).2 hi
    have cap : t'.mus.length < G.N := by
      have := card_lt_card (ssubset_iff.2 ⟨i, ni, insert_subset hi fun j hj => (w.out2 v hv j).1.1 (sub j hj)⟩)
      have := took_le am ⟨_, e, l⟩ o
      have := (F.keys _ (holder_mem lt)).2.2.2.2.2.2
      have := F.counts.2.2.2.2.2
      rw [mus, List.length_append, List.length_replicate]; omega
    rw [onBox_map]
    refine All.map ((next1_all (set_at hk { D.holder key.of with tries := t' }) (w.A ▸ (F.has e).live :)
      ((mv.other _ i fun z => ni z.2).trans hτ) st cap _ _ _ _).mono ?_)
    rintro _ rfl
    have y : K.τ i = τ := try_eq hτ
    refine ⟨⟨_, List.set_set .., mv.put ni hτ rfl ?_, ?_⟩, ?_⟩
    · simp only [n, Known.packed, y, ← w.mu, row_eq F e, digits, add_comm (pack _)]
      rfl
    · rw [card_insert_of_notMem ni, List.replicate_succ, List.cons_append, ← mus, w.mu]
    · simp only [hx, Option.map, n, Known.packed, y]
      rfl
  · rintro ⟨o', _⟩ ⟨⟨t', rfl, mv, mus⟩, R⟩
    rw [took] at mv mus
    refine ⟨⟨_, rfl⟩, F.of_wave ha e rfl rfl rfl rfl mv (fun i hi => ⟨l, hi⟩) (notes_other _ _ fun i hi => ?_)
      (List.Subset.refl _) (fun _ => .inl) rfl rfl rfl rfl (F.wavy a am) nofun (.inr ⟨l, o, rfl, t, mus⟩) fun _ => ?_⟩
    · rw [R i, Option.not_isSome_iff_eq_none.1 fun z => hi ((w.out2 v hv i).1.1 z)]; rfl
    refine w.digits (by rfl) (by rfl) o fun i hi => ?_
    obtain ⟨-, x', z, z', z''⟩ := mv.duo lt ((w.out2 v hv i).2 hi)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((w.out2 v hv i).1.2 hi)
    have nt : update D.1.notes a.run (fun i => ((o' i).map (·.2)).getD (D.1.notes a.run i)) a.run i = n i := by
      rw [update_self, R i, hx]; rfl
    exact ⟨congrArg (·.y) z'', nt, (z.resolve_right fun z => z.1 hi).2 ▸ z'⟩
theorem keeps_values (o : a.out2 = none) {L v} (hv : a.out3 = some (L, v)) :
    All (onBox G O (D.1.aim (.batch P key) c a) D.2) fun r => (∃ v', r.1.s = D.1.s.request c { a with out3 := some (L, v') }) ∧
      (Duo.set r (D.1.s.request c { a with out3 := none })).Facts O := by
  have am := List.mem_of_getElem? ha
  have w := F.waved a am P key e l
  have lt := (F.has e).lt
  have hk := Duo.holder_at lt
  let K := D.known O 0 a.run (.batch P key)
  let N (i : Tn) (τ : Moulin.Proof.Box.Attempt) (x : Moulin.Proof.Box.Stage) : Prop := ∀ mu z p, τ.stage = .opened mu z p →
    x = .gated mu z p ((a.picks i).getD 0) (K.gvOn i a)
  unfold Sim.aim
  dsimp only
  split
  · next h => cases o.symm.trans h
  rotate_left
  · next h _ => cases hv.symm.trans h
  · next h _ => cases hv.symm.trans h
  rename_i h
  cases hv.symm.trans h
  rw [onBox_map]
  refine All.map ((onTries_all (fun S l => ∃ t', l = D.2.set key.of { D.holder key.of with tries := t' } ∧
    Moves a.run S N (D.holder key.of).tries t' ∧ t'.mus = (D.holder key.of).tries.mus)
    (fun i o => o.map (·.2) = (v i).map fun _ => { K.note i with gv := K.gvOn i a }) (fun _ h => by rw [h]; rfl) ?_
    ⟨_, (set_again hk).symm, .refl, rfl⟩).mono ?_)
  · rintro S i x _ ni - hx ⟨t', rfl, mv, mus⟩
    have s : (v i).isSome := by rw [hx]; rfl
    obtain ⟨τ, hτ, st⟩ := (w.shown o i ((w.out3 _ hv i).1 s).1).2.1 (.inr ⟨_, hv, s⟩)
    dsimp only
    rw [onBox_map]
    refine All.map ((next2_all (set_at hk { D.holder key.of with tries := t' }) (F.has e).live
      ((mv.other _ i fun z => ni z.2).trans hτ) st _ _).mono ?_)
    rintro _ rfl
    have gv : K.gvOn i a = logRatio (D.holder key.of).cls.row τ.x (D.holder key.of).s ((a.picks i).getD 0) + τ.gn + τ.gr := by
      rw [row_eq F e, ← try_eq hτ]; rfl
    refine ⟨⟨_, List.set_set .., mv.put ni hτ (fun mu z p y => ?_) rfl, mus⟩, ?_⟩
    · cases st.symm.trans y; rw [gv]
    · rw [hx, gv]; rfl
  · rintro ⟨o', _⟩ ⟨⟨t', rfl, mv, mus⟩, R⟩
    refine ⟨⟨_, rfl⟩, F.of_wave ha e rfl rfl rfl rfl mv (fun i hi => ⟨l, ((w.out3 _ hv i).1 (mem_filter.1 hi).2).1⟩)
      (notes_other _ _ fun i hi => ?_) (List.Subset.refl _) (fun _ => .inl) rfl rfl rfl rfl (F.wavy a am) id (.inl mus) fun _ => ?_⟩
    · rw [R i, Option.not_isSome_iff_eq_none.1 fun z => hi (mem_filter.2 ⟨mem_univ i, z⟩)]; rfl
    refine w.values (by rfl) (by rfl) o hv fun i hi => ?_
    obtain ⟨x, hx⟩ := w.boxed i hi
    obtain ⟨-, x', -, z', z''⟩ := mv.duo lt hx
    refine ⟨congrArg (·.y) z'', ?_, ?_, ⟨x', z'⟩, fun mu z p s y => ?_⟩
    · have hs : (Duo.holder (D.1, D.2.set key.of { D.holder key.of with tries := t' }) key.of).s = (D.holder key.of).s := by
        rw [holder_eq (set_at hk _)]
      exact gvOn_congr rfl hs z''
    · show ∃ gv, update D.1.notes a.run _ a.run i = _ ∧ _
      rw [update_self]
      dsimp only
      rw [R i]
      cases v i
      · exact ⟨_, rfl, nofun⟩
      · exact ⟨_, rfl, fun _ => rfl⟩
    · obtain ⟨st, x', z, z', -⟩ := mv.duo lt y
      exact (z.resolve_right fun z => z.1 (mem_filter.2 ⟨mem_univ i, s⟩)).2 _ _ _ st ▸ z'
theorem keeps_sums (o2 : a.out2 = none) (o3 : a.out3 = none) {L v} (hv : a.out4 = some (L, v)) :
    All (onBox G O (D.1.aim (.batch P key) c a) D.2) fun r => (∃ v', r.1.s = D.1.s.request c { a with out4 := some (L, v') }) ∧
      (Duo.set r (D.1.s.request c { a with out4 := none })).Facts O := by
  have am := List.mem_of_getElem? ha
  have w := F.waved a am P key e l
  unfold Sim.aim
  dsimp only
  split
  · next h => cases o2.symm.trans h
  · next h => cases o3.symm.trans h
  swap
  · next h => cases hv.symm.trans h
  rename_i h
  cases hv.symm.trans h
  rw [onBox_map, onBox_sample]
  refine All.map (All.map (All.any fun sm => ⟨⟨_, rfl⟩, F.of_wave ha e (S := {i | (v i).isSome})
    (N := fun _ _ _ => True) rfl rfl rfl (set_again (Duo.holder_at (F.has e).lt)).symm (.stay fun _ _ => trivial)
    (fun i hi => ⟨l, (w.out4 _ hv i).1 (mem_filter.1 hi).2⟩) (notes_other _ _ fun i hi => ?_) (List.Subset.refl _)
    (fun _ => .inl) rfl rfl rfl rfl (F.wavy a am) id (.inl rfl) fun _ => ?_⟩))
  · rw [Option.not_isSome_iff_eq_none.1 fun z => hi (mem_filter.2 ⟨mem_univ i, z⟩)]; rfl
  refine w.sums (by rfl) (by rfl) o2 o3 rfl rfl (fun i _ => ?_) fun _ _ => id
  show ∃ sm, update D.1.notes a.run _ a.run i = _
  rw [update_self]
  dsimp only
  cases v i <;> exact ⟨_, rfl⟩

omit ha e l in
theorem keeps_unpad (c : ℕ) : Keeps O D (.unpad c) := by
  refine keeps_of_all ?_
  cases e : D.1.s.led c with
  | none =>
    rw [both_play O (by simp only [Sim.judged, e])]
    refine All.map (all_inWave (P := fun s => (D.set s).Facts O) F fun u a ha e' => All.pure ?_)
    have put (b : Request G) (h1 h2 h3 h4) (h5 : b.seen = a.seen) (h6) : (D.set (D.1.s.request c b)).Facts O :=
      F.of_turn ha (List.Subset.refl _) (fun _ => .inl) h1 h2 h3 h4 (h5 ▸ F.wavy a (List.mem_of_getElem? ha)) h6
        fun P key e'' l => by cases e.symm.trans (led_iff.2 ⟨ha, e'', l⟩)
    unfold State.unpad
    split
    any_goals split_ifs
    any_goals exact F
    · exact put _ rfl rfl rfl rfl rfl nofun
    · exact put _ rfl rfl rfl rfl rfl id
    · exact put _ rfl rfl rfl rfl rfl id
  | some x =>
    obtain ⟨u, a⟩ := x
    obtain ⟨ha, e2, l⟩ := led_iff.1 e
    obtain ⟨P, key, e'⟩ := F.started a (List.mem_of_getElem? ha)
    cases e2.symm.trans e'
    by_cases h : (D.1.s.unpad (.batch P key) c a).isSome
    swap
    · rw [fixed_both]
      simp only [Sim.judged, e, h]
      exact All.map (All.pure F)
    rw [both_then O (p := D.1.aim (.batch P key) c a) (by simp only [Sim.judged, e, h, if_true])]
    unfold State.unpad at h
    split at h
    · next v hv =>
      have t := by_contra fun n => by rw [if_neg n] at h; cases h
      refine (keeps_digits F ha e2 l hv t).bind fun r ⟨⟨v', hr⟩, f⟩ => ?_
      rw [hr, unpad_after ha (b := { a with out2 := some v' }) e2 (unpad_digits rfl t)]
      exact All.map (All.pure f)
    · next L v o hv =>
      have t := by_contra fun n => by rw [if_neg n] at h; cases h
      refine (keeps_values F ha e2 l o hv).bind fun r ⟨⟨v', hr⟩, f⟩ => ?_
      rw [hr, unpad_after ha (b := { a with out3 := some (L, v') }) e2 (unpad_values o rfl t)]
      exact All.map (All.pure f)
    · next L v o2 o3 hv =>
      have t := by_contra fun n => by rw [if_neg n] at h; cases h
      refine (keeps_sums F ha e2 l o2 o3 hv).bind fun r ⟨⟨v', hr⟩, f⟩ => ?_
      rw [hr, unpad_after ha (b := { a with out4 := some (L, v') }) e2 (unpad_sums o2 o3 rfl t)]
      exact All.map (All.pure f)
    · cases h

omit F ha e l in
theorem keepsWave : KeepsWave := fun _ _ _ _ F => ⟨keeps_reply F, keeps_unpad F⟩
end MoulinUnaided.Box
