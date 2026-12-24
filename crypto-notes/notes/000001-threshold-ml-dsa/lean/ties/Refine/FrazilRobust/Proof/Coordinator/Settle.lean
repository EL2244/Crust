import Refine.FrazilRobust.Proof.Coordinator.Owe
/-! # Events -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

/-! ## The queue -/
theorem eraseP_idx {α : Type} (p : α → Bool) (l : List α) (i : ℕ) (hi : i < l.length) (h : p l[i]) (k : ∀ j (hj : j < i), ¬ p l[j]) :
    l.eraseP p = l.eraseIdx i := by
  rw [List.eraseP_eq_eraseIdx, List.findIdx?_eq_some_iff_getElem.2 ⟨hi, h, k⟩]
/-- One holder leaves. -/
abbrev leave (stays l : List ℕ) : List ℕ := l.eraseP fun i => ∀ k ∈ l, stays[i]! ≤ stays[k]!
theorem leave_length (stays : List ℕ) {l : List ℕ} (h : l ≠ []) : (leave stays l).length = l.length - 1 := by
  obtain ⟨m, hm⟩ : ∃ m, m ∈ l.argmin (stays[·]!) := Option.ne_none_iff_exists'.1 (by simpa using h)
  exact List.length_eraseP_of_mem (List.argmin_mem hm) (by simpa using fun k hk => List.le_of_mem_argmin hk hm)
theorem trim_step (stays : List ℕ) {room : ℕ} {l : List ℕ} (h : room < l.length) : Office.trim stays room l = Office.trim stays room (leave stays l) := by
  unfold Office.trim
  rw [leave_length stays (List.ne_nil_of_length_pos (by omega)), show l.length - room = l.length - 1 - room + 1 by omega, Function.iterate_succ_apply]
theorem trim_done (stays : List ℕ) {room : ℕ} {l : List ℕ} (h : l.length ≤ room) : Office.trim stays room l = l := by
  rw [Office.trim, Nat.sub_eq_zero_of_le h]; rfl
theorem trim_sublist (stays : List ℕ) (room : ℕ) (l : List ℕ) : (Office.trim stays room l).Sublist l := by
  unfold Office.trim
  generalize l.length - room = n
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih => exact (ih _).trans List.eraseP_sublist
theorem trim_length (stays : List ℕ) (room : ℕ) (l : List ℕ) : (Office.trim stays room l).length ≤ room := by
  generalize e : l.length - room = n
  induction n generalizing l with
  | zero => rw [trim_done _ (by omega)]; omega
  | succ n ih =>
    rw [trim_step _ (by omega)]
    exact ih _ (by rw [leave_length _ (List.ne_nil_of_length_pos (by omega))]; omega)
theorem fewest_spec (late : Slice Usize) (stays : Slice U64) (h : ∀ j ∈ nats late.val, j < stays.val.length) (ne : 0 < late.val.length) :
    coordinator.fewest late stays ⦃ i => i.val < late.val.length ∧ leave (nats stays.val) (nats late.val) = (nats late.val).eraseIdx i.val ⦄ := by
  unfold coordinator.fewest coordinator.fewest_loop
  set s : ℕ → ℕ := fun k => (nats stays.val)[(nats late.val)[k]!]! with hs
  have read : ∀ (k : ℕ) (hk : k < late.val.length), ∃ hj : late.val[k].val < stays.val.length, stays.val[late.val[k].val].val = s k := fun k hk => by
    have := h _ (List.mem_map_of_mem (List.getElem_mem hk))
    exact ⟨this, by simp [hs, nats, hk, this]⟩
  refine index_loop _ (fun k (o : Usize) => o.val < late.val.length ∧ o.val ≤ k ∧ (∀ j < k, s o.val ≤ s j) ∧ ∀ j < o.val, s o.val < s j) _ _ _ _ (by simp)
    ⟨ne, by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2, h3, h4⟩
    have hk : k.val < late.val.length := by simpa using hk
    obtain ⟨a1, a2⟩ := read _ hk
    obtain ⟨b1, b2⟩ := read _ h1
    simp only [coordinator.fewest_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    subst hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    subst hi2
    step as ⟨i3, hi3⟩
    rw [← hi1] at a2; rw [← hi3] at b2
    split <;> rw [spec_ok]
    · have : s k.val < s o.val := by scalar_tac
      exact ⟨_, rfl, hk, by omega, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (fun c => by have := h3 j c; omega) fun c => by rw [c],
        fun j hj => by have := h3 j hj; omega⟩
    · have : s o.val ≤ s k.val := by scalar_tac
      exact ⟨_, rfl, h1, by omega, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h3 j) fun c => by rwa [c], h4⟩
  · rintro it it' o e ⟨h1, -, h3, h4⟩
    simp only [coordinator.fewest_loop.body, e, bind_tc_ok, spec_ok]
    have get : ∀ j (hj : j < (nats late.val).length), (nats stays.val)[(nats late.val)[j]]! = s j := fun j hj => by
      rw [← getElem!_pos (nats late.val) j hj]
    refine ⟨_, rfl, h1, eraseP_idx _ _ _ (by simpa using h1) (decide_eq_true fun y m => ?_) fun j hj c => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 m
      rw [get, get]; exact h3 j (by simpa using hj)
    · have := of_decide_eq_true c _ (List.getElem_mem (show o.val < (nats late.val).length by simpa using h1))
      rw [get, get] at this
      have := h4 j hj; omega
theorem trim_spec (late : alloc.vec.Vec Usize) (stays : Slice U64) (room : Usize) (h : ∀ j ∈ nats late.val, j < stays.val.length) :
    coordinator.trim late stays room ⦃ r => nats r.val = Office.trim (nats stays.val) room.val (nats late.val) ⦄ := by
  unfold coordinator.trim coordinator.trim_loop
  refine loop.spec_decr_nat (fun v => v.val.length) (fun v => (∀ j ∈ nats v.val, j < stays.val.length) ∧
    Office.trim (nats stays.val) room.val (nats v.val) = Office.trim (nats stays.val) room.val (nats late.val)) _ _ _ ?_ ⟨h, rfl⟩
  rintro v ⟨h1, h2⟩
  unfold coordinator.trim_loop.body
  dsimp only
  split
  · have c : room.val < v.val.length := by scalar_tac
    step with fewest_spec v.deref stays (by rwa [deref_val]) (by rw [deref_val]; omega) as ⟨i, hi, ei⟩
    rw [deref_val] at hi ei
    step with remove_spec v i hi as ⟨x, w, _, hw⟩
    have e : nats w.val = leave (nats stays.val) (nats v.val) := by rw [ei, hw, nats, nats, List.eraseIdx_map]
    refine ⟨fun j m => h1 j (List.mem_of_mem_eraseP (e ▸ m)), by rw [e, ← trim_step _ (by simpa using c), h2], ?_⟩
    rw [hw, List.length_eraseIdx_of_lt hi]; omega
  · rw [spec_ok]
    dsimp only
    rw [← h2, trim_done _ (by simp; scalar_tac)]
theorem unnamed_spec (late : Slice Usize) (named : U32) (h : ∀ j ∈ nats late.val, j < 32) :
    coordinator.unnamed late named ⦃ r => nats r.val = (nats late.val).filter (¬ named.val.testBit ·) ⦄ := by
  unfold coordinator.unnamed coordinator.unnamed_loop
  have := late.property
  refine over_loop (nats late.val) _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = k.filter (¬ named.val.testBit ·)) _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' o hk e ho
    have hk' : k.val < late.val.length := by simpa using hk
    have lo : o.val.length ≤ k.val := by rw [← nats_length, ho]; exact (List.length_filter_le ..).trans (List.length_take_le ..)
    simp only [coordinator.unnamed_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨j, hj⟩
    have ej : (nats late.val)[k.val] = j.val := by simp [nats, hj]
    step with has_spec named j (h _ (ej ▸ List.getElem_mem _)) as ⟨s, _, hs⟩
    rw [List.filter_append, ← ho, ej]
    split
    · have c := hs.1 ‹_›
      step as ⟨j', hj'⟩
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by simp [ho', hj', ← hj, c, nats]⟩
    · have c := mt hs.2 ‹_›
      exact (spec_ok _).2 ⟨_, rfl, by simpa using c⟩
  · intro it it' o e ho
    simp only [coordinator.unnamed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ho⟩
/-- The queue and the stays after some new holders. -/
abbrev joinAll (room : ℕ) (x : List ℕ × List ℕ) (new : List ℕ) : List ℕ × List ℕ :=
  new.foldl (fun x j => (Office.trim x.2 room x.1 ++ [j], x.2.modify j (· + 1))) x
theorem joinAll_fit (room b : ℕ) (P : ℕ → Prop) (new : List ℕ) (x : List ℕ × List ℕ) (h : (x.1 ++ new).Nodup) (k : ∀ j ∈ x.1 ++ new, P j)
    (s : ∀ c ∈ x.2, c < b) : let y := joinAll room x new; y.1.Nodup ∧ (∀ j ∈ y.1, P j) ∧ y.2.length = x.2.length ∧ ∀ c ∈ y.2, c < b + new.length := by
  induction new generalizing x b with
  | nil => exact ⟨by simpa using h, by simpa using k, rfl, s⟩
  | cons j new ih =>
    have sub : (Office.trim x.2 room x.1 ++ [j] ++ new).Sublist (x.1 ++ j :: new) := by simpa using (trim_sublist x.2 room x.1).append_right (j :: new)
    have := ih (b + 1) (Office.trim x.2 room x.1 ++ [j], x.2.modify j (· + 1)) (h.sublist sub) (fun i m => k i (sub.subset m)) fun c m => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 m
      have := s _ (List.getElem_mem (show i < x.2.length by simpa using hi))
      simp only [List.getElem_modify]; split <;> omega
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem queue_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (U : U32) (hU : U.val < 2 ^ g.profile.n.val ∧ card U.val ≤ g.profile.f.val) (new : Slice Usize)
    (nd : (O.late.filter (¬ U.val.testBit ·) ++ nats new.val).Nodup) (lt : ∀ j ∈ nats new.val, j < g.profile.n.val ∧ ¬ U.val.testBit j) :
    Coordinator.queue { C with named := U } new ⦃ C' => St g t B R (a + 32) β C' ({ O with named := U.val }.queue g (nats new.val)) E ⦄ := by
  have G := h.ground; have := G.sizes; have M := G.max; have f := h.fields; have q := h.inv.queue; have n := h.inv.holders.1
  have all : ∀ j ∈ O.late.filter (¬ U.val.testBit ·) ++ nats new.val, j < g.profile.n.val ∧ ¬ U.val.testBit j := fun j m =>
    (List.mem_append.1 m).elim (fun m => ⟨q.2.2.1 j (List.mem_of_mem_filter m), by simpa using (List.mem_filter.1 m).2⟩) (lt j)
  have short : ∀ {l : List ℕ}, l.Nodup → (∀ j ∈ l, j < g.profile.n.val) → l.length ≤ 32 := fun a b => by
    simpa using ((List.subperm_of_subset a fun j c => List.mem_range.2 (b j c)).length_le.trans (by simp; omega) : _ ≤ 32)
  have ln : new.val.length ≤ 32 := by simpa using short nd.of_append_right fun j m => (lt j m).1
  unfold Coordinator.queue Office.queue
  step with ones_spec as ⟨i, hi, _⟩
  simp only [Std.lift, bind_tc_ok]
  set room := core.num.Usize.saturating_sub C.terms.f (UScalar.cast .Usize i) with hroom
  have er : room.val = g.profile.f.val - card U.val := by
    rw [hroom, h.terms, ← hi]
    have : (UScalar.cast .Usize i).val = i.val := by scalar_tac
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
    rw [show ∀ x, (⟨BitVec.ofNat _ x⟩ : Usize).val = x % 2 ^ System.Platform.numBits from fun _ => rfl, show System.Platform.numBits = 64 from G.words,
      Nat.mod_eq_of_lt (by omega)]
    omega
  step with unnamed_spec C.late.deref U (by rw [deref_val, f.late]; exact fun j m => by have := q.2.2.1 j m; omega) as ⟨v, hv⟩
  rw [deref_val, f.late] at hv
  have pre := fun k => joinAll_fit room.val _ _ ((nats new.val).take k) (O.late.filter (¬ U.val.testBit ·), O.stays)
    (nd.sublist ((List.take_sublist ..).append_left _)) (fun j m => all j (((List.take_sublist ..).append_left _).subset m)) q.2.2.2
  refine spec_bind (Pₘ := fun x => (nats x.1.val, nats x.2.val) = joinAll room.val (O.late.filter (¬ U.val.testBit ·), O.stays) (nats new.val)) ?_
    fun ⟨v1, v2⟩ hx => ?_
  · unfold Coordinator.queue_loop
    refine over_loop (nats new.val) _ (fun k (x : _ × _) => (nats x.1.val, nats x.2.val) = joinAll room.val (O.late.filter (¬ U.val.testBit ·), O.stays) k)
      _ _ _ (by simp) (by rw [hv, f.stays]; rfl) ?_ ?_
    · rintro k it it' ⟨u, s⟩ hk e hx
      have hk' : k.val < new.val.length := by simpa using hk
      obtain ⟨p1, p2, p3, p4⟩ := pre k.val
      simp only [← hx, nats_length] at p1 p2 p3 p4
      simp only [Coordinator.queue_loop.body, e, bind_tc_ok]
      step with trim_spec u s.deref room (by rw [deref_val]; exact fun j m => by have := p2 j m; omega) as ⟨w, hw⟩
      step as ⟨j, hj⟩
      have ej : (nats new.val)[k.val] = j.val := by simp [nats, hj]
      have := (lt _ (ej ▸ List.getElem_mem _)).1
      step as ⟨c, back, hc, hback⟩
      have : c.val < 2 ^ 60 + a + ((nats new.val).take k.val).length := p4 _ (hc ▸ List.mem_map_of_mem (List.getElem_mem _))
      have : ((nats new.val).take k.val).length ≤ 32 := by simp; omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have : w.val.length ≤ 32 := by rw [← nats_length, hw]; exact (trim_sublist ..).length_le.trans (short p1 fun j m => (p2 j m).1)
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      rw [joinAll, List.foldl_concat, ← joinAll, ← hx, ej, hw', nats_append, hw, deref_val, hj', ← hj, hback]
      simp only [nats, alloc.vec.Vec.set_val_eq, List.map_set, hc', hc, List.map_cons, List.map_nil]
      refine Prod.ext rfl (List.ext_getElem (by simp) fun i h1 h2 => ?_)
      simp only [List.getElem_set, List.getElem_modify, List.getElem_map]
      split <;> subst_vars <;> rfl
    · rintro it it' ⟨u, s⟩ e hx
      simp only [Coordinator.queue_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, hx⟩
  obtain ⟨p1, p2, p3, p4⟩ := pre new.val.length
  rw [List.take_of_length_le (by simp)] at p1 p2 p3 p4
  rw [← er]
  simp only [joinAll] at hx p1 p2 p3 p4
  simp only [← hx, nats_length] at p1 p2 p3 p4 ⊢
  step with trim_spec v1 v2.deref room (by rw [deref_val]; exact fun j m => by have := p2 j m; omega) as ⟨w, hw⟩
  rw [deref_val] at hw
  exact h.move { f with late := hw, stays := rfl, named := rfl } { h.inv.mono (Nat.le_add_right ..) with
    holders := ⟨by simpa using p3.trans n, h.inv.holders.2⟩
    queue := ⟨hU.1, p1.sublist (trim_sublist ..), fun j m => (p2 j ((trim_sublist ..).subset m)).1, fun c m => by have := p4 c m; omega⟩
    line := ⟨fun j m => (p2 j ((trim_sublist ..).subset m)).2, by have := trim_length (nats v2.val) room.val (nats v1.val); dsimp only; omega⟩ }

/-! ## Items with too few preparers -/
omit X in
/-- Only batches, free items, owed parts and counts differ. -/
def Framed (O N : Office) : Prop := N = { O with batches := N.batches, free := N.free, owed := N.owed, score := N.score }
omit X in
theorem Framed.trans {N M} (h : Framed O N) (k : Framed N M) : Framed O M := by rw [Framed, k, h]
omit X in
theorem spend_framed (O : Office) (k x) : Framed O (O.spend k x) := by
  unfold Office.spend
  cases Option.bind _ _
  · rfl
  · simp only [Option.elim_some]; split <;> rfl
omit X in
theorem fold_framed {α : Type} (f : Office → α → Office) (hf : ∀ N x, Framed N (f N x)) (l : List α) (O : Office) : Framed O (l.foldl f O) := by
  induction l generalizing O with
  | nil => rfl
  | cons x l ih => exact (hf O x).trans (ih _)
omit X in
theorem sift_framed (g : Group) (O : Office) (k) : Framed O (O.sift g k) :=
  Framed.trans (N := { O with free := O.free.set k [] }) rfl (fold_framed _ (fun N x => by split; exacts [rfl, spend_framed ..]) ..)
theorem keep_spec (kind : Usize) (x : Name) (h : St g t B R a β C O ((kind.val, ident x) :: E)) (ha : a < 2 ^ 59) (hk : kind.val < 3) :
    Coordinator.keep C kind x ⦃ C' => St g t B R (a + 1) β C' (if g.profile.t.val ≤ card (O.left (ident x)) then
      { O with free := O.free.modify kind.val (· ++ [ident x]) } else O.spend kind.val (ident x)) E ⦄ := by
  have G := h.ground; have M := G.max; have f := h.fields
  unfold Coordinator.keep
  step with left_spec h x as ⟨i, hi⟩
  step with ones_spec as ⟨n, hn, _⟩
  simp only [Std.lift, bind_tc_ok]
  rw [h.group, ← hi, ← hn]
  split
  · rw [if_pos (by scalar_tac)]
    step as ⟨v, back, hv, hback⟩
    have : v.val.length < 2 ^ 41 := by
      have := h.inv.few
      have k : (O.free[kind.val]'(h.inv.free ▸ hk)).length ≤ O.free.flatten.length := (List.sublist_flatten_of_mem (List.getElem_mem _)).length_le
      rw [← map_at f.free _ (by simpa), ← hv, ← loose_length h.inv.free] at k
      simp at this k; omega
    step as ⟨w, hw⟩
    refine h.move { f with free := ?_ } ((h.inv.refree (by simpa using h.inv.free) ?_).mono (Nat.le_succ a)) (by rw [h.group])
    · rw [← f.free, hback]
      simp only [freeOf, Array.set_val_eq, List.map_set, hw, hv]
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_set, List.getElem_modify, List.getElem_map]
      split <;> subst_vars <;> simp
    · exact (by simp : (loose O ++ (kind.val, ident x) :: E).Perm (loose O ++ [(kind.val, ident x)] ++ E)).trans
        ((loose_put h.inv.free hk _).symm.append_right _)
  · rw [if_neg (by scalar_tac)]
    exact spend_spec kind x h ha
theorem sift_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 58) (kind : Usize) (hk : kind.val < 3) :
    Coordinator.sift C kind ⦃ C' => St g t B R (a + 2 ^ 41) β C' (O.sift g kind.val) E ⦄ := by
  have f := h.fields
  unfold Coordinator.sift Coordinator.sift_loop Office.sift
  step as ⟨v, back, hv, hback⟩
  simp only [take_eq, bind_tc_ok, uncurry_apply_pair]
  have ev : v.val.map ident = O.free[kind.val]! := hv ▸ map_at! f.free _ (by simpa)
  have few : O.free[kind.val]!.length < 2 ^ 41 := by
    have := h.inv.few
    rw [List.length_append, (loose_take h.inv.free hk).length_eq] at this
    simp only [List.length_append, List.length_map] at this; omega
  have h0 : St g t B R a β { C with free := back (.new Name) } { O with free := O.free.set kind.val [] } (O.free[kind.val]!.map (kind.val, ·) ++ E) :=
    h.move { f with free := by rw [← f.free, hback]; simp [freeOf, List.map_set] }
      (h.inv.refree (by simpa using h.inv.free) (by simpa using (loose_take h.inv.free hk).append_right E))
  refine over_loop O.free[kind.val]! _ (fun k C' => St g t B R (a + k.length) β C' (k.foldl (fun N x => if g.profile.t.val ≤ card (N.left x) then
    { N with free := N.free.modify kind.val (· ++ [x]) } else N.spend kind.val x) { O with free := O.free.set kind.val [] })
    ((O.free[kind.val]!.drop k.length).map (kind.val, ·) ++ E)) _ _ _ (by simp [← ev]) h0 ?_ ?_
  · intro i it it' C' hi e hC
    have hi' : i.val < v.val.length := by simpa [← ev] using hi
    simp only [Coordinator.sift_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : ident x = (O.free[kind.val]!)[i.val] := hx ▸ map_at ev _ hi'
    rw [List.length_take_of_le hi.le, List.drop_eq_getElem_cons hi, ← ex] at hC
    step with keep_spec kind x hC (by omega) hk as ⟨C'', h''⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.foldl_concat, List.length_append, List.length_take_of_le hi.le, ← ex]
    exact h''
  · intro it it' C' e hC
    simp only [Coordinator.sift_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hC.mono (by omega)⟩

omit X in
theorem Light.clear {L} (h : Light a L) (U : ℕ) : Light a (L.mapIdx fun j x => if U.testBit j then [] else x) := fun l m => by
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
  split
  exacts [⟨by show 0 < _; omega, nofun⟩, h _ (List.getElem_mem hj)]
theorem forget_spec (h : St g t B R a β C O E) {U} (e : O.named = U) : Coordinator.forget C ⦃ C' => St g t B R a β C' { O with
    owed := O.owed.mapIdx fun j x => if U.testBit j then [] else x, again := O.again.mapIdx fun j x => if U.testBit j then [] else x } E ⦄ := by
  subst e
  have G := h.ground; have := G.sizes; have f := h.fields; have n := h.inv.holders
  unfold Coordinator.forget Coordinator.forget_loop
  refine spec_bind (Pₘ := fun x => partsOf x.1 = (O.owed.mapIdx fun j x => if O.named.testBit j then [] else x) ∧
      partsOf x.2 = O.again.mapIdx fun j x => if O.named.testBit j then [] else x) ?_ fun ⟨u, v⟩ ⟨hu, hv⟩ =>
    (spec_ok _).2 (h.move { f with owed := hu, again := hv } { h.inv with
      holders := ⟨n.1, by simpa using n.2.1, n.2.2.1, n.2.2.2.1, by simpa using n.2.2.2.2⟩, owed := h.inv.owed.clear _, again := h.inv.again.clear _ })
  have l : C.owed.len.val = O.owed.length := by simp [← f.owed]
  refine index_loop _ (fun k (x : _ × _) => partsOf x.1 = (O.owed.mapIdx fun j x => if j < k then (if O.named.testBit j then [] else x) else x) ∧
    partsOf x.2 = O.again.mapIdx fun j x => if j < k then (if O.named.testBit j then [] else x) else x)
    _ _ _ _ (by simp) ⟨f.owed.trans (mapIdx_none ..).symm, f.again.trans (mapIdx_none ..).symm⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨hu, hv⟩
    obtain ⟨iu, -⟩ := ahead_at hu (l ▸ hi)
    obtain ⟨iv, -⟩ := ahead_at hv (show i.val < _ by omega)
    simp only [Coordinator.forget_loop.body, e, bind_tc_ok, Std.lift, clear_eq]
    step with has_spec C.named i (by omega) as ⟨s, hs, _⟩
    rw [f.named] at hs
    split
    · have c := hs.1 ‹_›
      step as ⟨w, back, _, hback⟩
      step as ⟨w', back', _, hback'⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [← mapIdx_take _ _ (l ▸ hi), ← hu, if_pos c]; simp [partsOf, List.map_set, hback, partsIn]
      · rw [← mapIdx_take _ _ (show i.val < _ by omega), ← hv, if_pos c]; simp [partsOf, List.map_set, hback', partsIn]
    · have c := mt hs.2 ‹_›
      exact (spec_ok _).2 ⟨_, rfl, hu.trans (mapIdx_same _ _ (l ▸ hi) (if_neg c)), hv.trans (mapIdx_same _ _ (by omega) (if_neg c))⟩
  · rintro it it' ⟨u, v⟩ e ⟨hu, hv⟩
    simp only [Coordinator.forget_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hu, l, mapIdx_all], by rw [hv, show C.owed.len.val = O.again.length by omega, mapIdx_all]⟩

end Refine.FrazilRobust.Proof.Bureau
