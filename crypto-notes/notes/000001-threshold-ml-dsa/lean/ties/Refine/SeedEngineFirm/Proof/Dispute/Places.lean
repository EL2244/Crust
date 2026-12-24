import Refine.SeedEngineFirm.Proof.Dispute.Laws
/-! # The lists of masks, places and lines -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)

section Tables
variable {α β γ : Type} {view : β → γ} {tab : List (Option β)} {n : ℕ} {f g : ℕ → Option γ}
/-- The table shows f on the numbers under n. -/
def Tab (view : β → γ) (tab : List (Option β)) (n : ℕ) (f : ℕ → Option γ) : Prop := tab.map (·.map view) = (List.range n).map f
theorem Tab.length (h : Tab view tab n f) : tab.length = n := by simpa using congrArg List.length h
theorem Tab.get (h : Tab view tab n f) {k : ℕ} (hk : k < tab.length) : tab[k].map view = f k := by
  have := List.getElem_of_eq h (i := k) (by simpa using hk)
  simpa using this
theorem Tab.congr (h : Tab view tab n f) (e : ∀ w < n, g w = f w) : Tab view tab n g :=
  h.trans (List.map_congr_left fun w hw => (e w (List.mem_range.1 hw)).symm)
theorem Tab.set (h : Tab view tab n f) (k : ℕ) (x : Option β) (e : ∀ w < n, g w = if k = w then x.map view else f w) :
    Tab view (tab.set k x) n g := by
  have l := h.length
  refine List.ext_getElem (by simp [l]) fun w h1 h2 => ?_
  have hw : w < n := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_set, e w hw]
  split
  · rfl
  · exact h.get _
theorem tab_none (e : ∀ w < n, f w = none) : Tab view (List.replicate n none) n f :=
  List.ext_getElem (by simp) fun w _ h2 => by simpa using (e w (by simpa using h2)).symm
theorem last_snoc (l : List α) (a : α) (p : α → Bool) : ((l ++ [a]).filter p).getLast? = if p a then some a else (l.filter p).getLast? := by
  by_cases h : p a <;> simp [List.filter_append, h]
/-- The last number under k with p. -/
def lastWith (k : ℕ) (p : ℕ → Prop) : Option ℕ := ((List.range k).filter fun i => p i).getLast?
theorem lastWith_succ (k : ℕ) (p : ℕ → Prop) : lastWith (k + 1) p = if p k then some k else lastWith k p := by
  rw [lastWith, List.range_succ, last_snoc]; simp [lastWith]
theorem lastWith_mem {k a : ℕ} {p : ℕ → Prop} (h : lastWith k p = some a) : a < k ∧ p a := by
  simpa using List.mem_of_getLast? h
theorem lend (s : alloc.vec.Vec β) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice β) s i ⦃ _ back => ∀ c, (back c).val = s.val.set i.val c ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec s i h) ?_
  rintro ⟨a, back⟩ ⟨-, e'⟩
  exact fun c => by rw [e']; simp
end Tables

variable {P : Plan}
/-- A mask, its wire and its reply have one ring and one count. -/
theorem masked_facts (h : Framed P) {p} (hp : p < P.steps.val.length) {a} (ha : masked (step P p) = some a) :
    IsWire P a.1 (step P p).ring (step P p).count.val ∧ IsWire P a.2.1 (step P p).ring (step P p).count.val ∧
    IsShown P a.2.2 (step P p).ring (step P p).count.val := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, m, o, u, -⟩ := h.steps p hp
  simp only [masked, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := ha
  exact ⟨(m x hx).1, o y hy, (u z hz).1⟩
theorem step_of_mem {s : Step} (hs : s ∈ P.steps.val) : ∃ p < P.steps.val.length, step P p = s := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  exact ⟨p, hp, getElem!_pos ..⟩
theorem given_facts (h : Framed P) {a} (ha : a ∈ given P) : ∃ ring count, IsWire P a.1 ring count ∧ IsWire P a.2.1 ring count ∧
    IsShown P a.2.2 ring count := by
  simp only [given, List.mem_flatMap, Option.mem_toList, List.mem_cons, List.mem_map] at ha
  obtain ⟨s, hs, b, hb, ha⟩ := ha
  obtain ⟨p, hp, rfl⟩ := step_of_mem hs
  have k := masked_facts h hp hb
  rcases ha with rfl | ⟨c, hc, rfl⟩
  · exact ⟨_, _, k⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, al, -⟩ := h.steps p hp
    obtain ⟨-, -, k1, k2, -⟩ := al.2 c hc
    exact ⟨_, _, k1, k2, k.2.2⟩

/-- The tables of shown wires and of masks after the entries G. -/
def Pairs (n : ℕ) (G : List (ℕ × ℕ × ℕ)) (shown masks : List (Option (Wire × Public))) : Prop :=
  Tab (fun a => (a.1.val, a.2.val)) shown n (fun w => (G.filter (·.2.1 = w)).getLast?.map fun a => (a.1, a.2.2)) ∧
  Tab (fun a => (a.1.val, a.2.val)) masks n fun w => (G.filter (·.1 = w)).getLast?.map (·.2)
theorem Pairs.push {n G shown masks} (h : Pairs n G shown masks) (mask out : Wire) (u : Public) :
    Pairs n (G ++ [(mask.val, out.val, u.val)]) (shown.set out.val (some (mask, u))) (masks.set mask.val (some (out, u))) :=
  ⟨h.1.set _ _ fun w _ => by rw [last_snoc]; split <;> simp_all, h.2.set _ _ fun w _ => by rw [last_snoc]; split <;> simp_all⟩
theorem also_spec {n G} (s : Step) (u : Public) (shown masks : alloc.vec.Vec (Option (Wire × Public))) (h : Pairs n G shown.val masks.val)
    (hs : ∀ a ∈ s.also.val, a.1.val < n ∧ a.2.val < n) :
    sums.also s u shown masks ⦃ a b => Pairs n (G ++ s.also.val.map fun b => (b.1.val, b.2.val, u.val)) a.val b.val ⦄ := by
  unfold sums.also sums.also_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (Option (Wire × Public)) × alloc.vec.Vec (Option (Wire × Public))) =>
    Pairs n (G ++ (s.also.val.take k).map fun b => (b.1.val, b.2.val, u.val)) x.1.val x.2.val) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk e hI
    have hk : k.val < s.also.val.length := by simpa using hk
    simp only [sums.also_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k hk) ?_
    rintro ⟨mask, out⟩ ek
    obtain ⟨h1, h2⟩ := hs _ (ek ▸ List.getElem_mem hk)
    refine spec_bind (lend a out (hI.1.length ▸ h2)) ?_
    rintro ⟨_, back⟩ eb
    refine spec_bind (lend b mask (hI.2.length ▸ h1)) ?_
    rintro ⟨_, back'⟩ eb'
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hk, ← ek, List.map_append, ← List.append_assoc]
    dsimp only at eb eb' ⊢
    rw [eb, eb']
    exact hI.push mask out u
  · rintro it it' ⟨a, b⟩ e hI
    simp only [sums.also_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

/-- The last place under k with this wire, and the last one with no mask and this reply. -/
def byWire (P : Plan) (k w : ℕ) : Option ℕ := lastWith k fun p => ∃ a ∈ masked (step P p), a.2.1 = w
def byPublic (P : Plan) (k u : ℕ) : Option ℕ := lastWith k fun p => masked (step P p) = none ∧ (step P p).public.map (·.val) = some u
def givenTo (P : Plan) (k : ℕ) : List (ℕ × ℕ × ℕ) := (P.steps.val.take k).flatMap fun s => (masked s).toList.flatMap fun a =>
  a :: s.also.val.map fun b => (b.1.val, b.2.val, a.2.2)
theorem placeOf_eq (i : ℕ) : placeOf P i = match (line P i).wire, (line P i).public with
    | some w, _ => byWire P P.steps.val.length w.val
    | none, some u => byPublic P P.steps.val.length u.val
    | none, none => none := by
  unfold placeOf byWire byPublic lastWith
  cases (line P i).wire with
  | some w => exact congrArg _ (List.filter_congr fun p _ => by simp)
  | none => cases (line P i).public with
    | none => simp
    | some u =>
      refine congrArg _ (List.filter_congr fun p _ => ?_)
      cases e : (step P p).public <;> simp [e, UScalar.eq_equiv]
theorem placeOf_lt {i p : ℕ} (h : placeOf P i = some p) : p < P.steps.val.length := by
  rw [placeOf_eq] at h
  split at h
  exacts [(lastWith_mem h).1, (lastWith_mem h).1, by cases h]

theorem steps_loop (h : Framed P) (shown masks : alloc.vec.Vec (Option (Wire × Public))) (wires publics : alloc.vec.Vec (Option Usize))
    (h1 : Pairs P.nodes.val.length [] shown.val masks.val) (h2 : Tab (·.val) wires.val P.nodes.val.length (byWire P 0))
    (h3 : Tab (·.val) publics.val P.publics.val.length (byPublic P 0)) :
    sums.Cache.new_loop0 ⟨0#usize, P.steps.len⟩ P.steps shown masks wires publics ⦃ a b c d =>
      Pairs P.nodes.val.length (given P) a.val b.val ∧ Tab (·.val) c.val P.nodes.val.length (byWire P P.steps.val.length) ∧
      Tab (·.val) d.val P.publics.val.length (byPublic P P.steps.val.length) ⦄ := by
  unfold sums.Cache.new_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (Option (Wire × Public)) × alloc.vec.Vec (Option (Wire × Public)) ×
      alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Option Usize)) => Pairs P.nodes.val.length (givenTo P k) x.1.val x.2.1.val ∧
    Tab (·.val) x.2.2.1.val P.nodes.val.length (byWire P k) ∧ Tab (·.val) x.2.2.2.val P.publics.val.length (byPublic P k))
    _ _ _ _ (by simp) ⟨h1, h2, h3⟩ ?_ ?_
  · rintro k it it' ⟨a, b, c, d⟩ hk e ⟨k1, k2, k3⟩
    have hk : k.val < P.steps.val.length := by simpa using hk
    have next : givenTo P (k.val + 1) = givenTo P k.val ++ (masked (step P k.val)).toList.flatMap fun a =>
        a :: (step P k.val).also.val.map fun b => (b.1.val, b.2.val, a.2.2) := by
      rw [givenTo, List.take_succ_eq_append_getElem hk, List.flatMap_append, step, getElem!_pos P.steps.val _ hk]; simp [givenTo]
    have plain (m : masked (step P k.val) = none) : Pairs P.nodes.val.length (givenTo P (k.val + 1)) a.val b.val ∧
        Tab (·.val) c.val P.nodes.val.length (byWire P (k.val + 1)) :=
      ⟨by simpa [next, m] using k1, k2.congr fun w _ => by simp [byWire, lastWith_succ, m]⟩
    have none' (u : (step P k.val).public = none) : Tab (·.val) d.val P.publics.val.length (byPublic P (k.val + 1)) :=
      k3.congr fun w _ => by simp [byPublic, lastWith_succ, u]
    have some' (m : masked (step P k.val) = none) (u) (hu : (step P k.val).public = some u) : (do
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option Usize)) d u
        ok (cont (it', a, b, c, back (some k)))) ⦃ (r : ControlFlow _ (alloc.vec.Vec (Option (Wire × Public)) ×
          alloc.vec.Vec (Option (Wire × Public)) × alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Option Usize))) =>
        ∃ x, r = cont (it', x) ∧ Pairs P.nodes.val.length (givenTo P (k.val + 1)) x.1.val x.2.1.val ∧
        Tab (·.val) x.2.2.1.val P.nodes.val.length (byWire P (k.val + 1)) ∧
        Tab (·.val) x.2.2.2.val P.publics.val.length (byPublic P (k.val + 1)) ⦄ := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, pub, -⟩ := h.steps _ hk
      refine spec_bind (lend d u (k3.length ▸ (pub u hu).1.1)) ?_
      rintro ⟨_, back⟩ eb
      refine (spec_ok _).2 ⟨_, rfl, (plain m).1, (plain m).2, ?_⟩
      dsimp only at eb ⊢
      rw [eb]
      exact k3.set _ _ fun w _ => by simp [byPublic, lastWith_succ, m, hu]
    simp only [sums.Cache.new_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (step_at k hk) ?_
    rintro _ rfl
    split
    · next m =>
      have m : masked (step P k.val) = none := by simp [masked, m]
      split
      · next u => exact (spec_ok _).2 ⟨_, rfl, (plain m).1, (plain m).2, none' u⟩
      · next u hu => exact some' m u hu
    next mask hm =>
    split
    · next o =>
      have m : masked (step P k.val) = none := by simp [masked, o]
      split
      · next u => exact (spec_ok _).2 ⟨_, rfl, (plain m).1, (plain m).2, none' u⟩
      · next u hu => exact some' m u hu
    next out ho =>
    split
    · next u =>
      have m : masked (step P k.val) = none := by simp [masked, u]
      exact (spec_ok _).2 ⟨_, rfl, (plain m).1, (plain m).2, none' u⟩
    next u hu =>
    have m : masked (step P k.val) = some (mask.val, out.val, u.val) := by simp [masked, hm, ho, hu]
    obtain ⟨w1, w2, -⟩ := masked_facts h hk m
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, al, -⟩ := h.steps _ hk
    refine spec_bind (lend a out (k1.1.length ▸ w2.1)) ?_
    rintro ⟨_, back⟩ eb
    refine spec_bind (lend b mask (k1.2.length ▸ w1.1)) ?_
    rintro ⟨_, back1⟩ eb1
    refine spec_bind (lend c out (k2.length ▸ w2.1)) ?_
    rintro ⟨_, back2⟩ eb2
    refine spec_bind (also_spec _ u _ _ (by rw [eb, eb1]; exact k1.push mask out u) fun x hx => ⟨(al.2 x hx).2.2.1.1, (al.2 x hx).2.2.2.1.1⟩) ?_
    rintro ⟨a', b'⟩ hab
    refine (spec_ok _).2 ⟨_, rfl, by simpa [next, m] using hab, ?_, k3.congr fun w _ => by simp [byPublic, lastWith_succ, m]⟩
    dsimp only
    rw [eb2]
    exact k2.set _ _ fun w _ => by simp [byWire, lastWith_succ, m]
  · rintro it it' ⟨a, b, c, d⟩ e hI
    simp only [sums.Cache.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [givenTo, given] using hI⟩

theorem place_spec {i : ℕ} (wires publics : Slice (Option Usize)) (h2 : Tab (·.val) wires.val P.nodes.val.length (byWire P P.steps.val.length))
    (h3 : Tab (·.val) publics.val P.publics.val.length (byPublic P P.steps.val.length))
    (hl : (∀ a ∈ (line P i).wire, a.val < P.nodes.val.length) ∧ ∀ a ∈ (line P i).public, a.val < P.publics.val.length) :
    sums.place (line P i) wires publics ⦃ r => r.map (·.val) = placeOf P i ⦄ := by
  rw [placeOf_eq]
  unfold sums.place
  split
  · next w =>
    split
    · next u => simp [w, u]
    · next u hu =>
      have := h3.length ▸ hl.2 u hu
      exact spec_mono (Slice.index_usize_spec _ u this) fun r e => by rw [e, h3.get, w, hu]
  · next w hw =>
    have := h2.length ▸ hl.1 w hw
    exact spec_mono (Slice.index_usize_spec _ w this) fun r e => by rw [e, h2.get, hw]

theorem lines_loop (hl : ∀ L ∈ P.lines.val, (∀ a ∈ L.wire, a.val < P.nodes.val.length) ∧ ∀ a ∈ L.public, a.val < P.publics.val.length)
    (wires publics places lines : alloc.vec.Vec (Option Usize)) (h2 : Tab (·.val) wires.val P.nodes.val.length (byWire P P.steps.val.length))
    (h3 : Tab (·.val) publics.val P.publics.val.length (byPublic P P.steps.val.length))
    (h4 : places.val = List.replicate P.lines.val.length none) (h5 : lines.val = List.replicate P.steps.val.length none) :
    sums.Cache.new_loop1 ⟨0#usize, P.lines.len⟩ P.lines wires publics places lines ⦃ a b =>
      Tab (·.val) a.val P.lines.val.length (placeOf P) ∧ Tab (·.val) b.val P.steps.val.length (lineOf P) ⦄ := by
  unfold sums.Cache.new_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Option Usize)) =>
    Tab (·.val) x.1.val P.lines.val.length (fun i => if i < k then placeOf P i else none) ∧
    Tab (·.val) x.2.val P.steps.val.length fun p => lastWith k (placeOf P · = some p)) _ _ _ _ (by simp)
    ⟨h4 ▸ tab_none fun _ _ => by simp, h5 ▸ tab_none fun _ _ => by simp [lastWith]⟩ ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk e ⟨k1, k2⟩
    have hk : k.val < P.lines.val.length := by simpa using hk
    simp only [sums.Cache.new_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (line_at k hk) ?_
    rintro _ rfl
    refine spec_bind (place_spec _ _ (by simpa using h2) (by simpa using h3) (hl _ (by rw [line, getElem!_pos P.lines.val _ hk]; exact List.getElem_mem _)))
      fun o ho => spec_bind (lend a k (k1.length ▸ hk)) ?_
    rintro ⟨_, back⟩ eb
    have k3 : Tab (·.val) (back o).val P.lines.val.length fun i => if i < k.val + 1 then placeOf P i else none := by
      rw [eb]
      refine k1.set _ _ fun w _ => ?_
      split_ifs <;> first | rfl | omega | simp_all
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ k (hk.trans_eq k3.length.symm)) fun o' ho' => ?_
    obtain rfl : o' = o := by simp [ho', eb o]
    split
    · exact (spec_ok _).2 ⟨_, rfl, k3, k2.congr fun p _ => by rw [lastWith_succ, ← ho]; simp⟩
    · next p =>
      have hp : placeOf P k.val = some p.val := ho.symm
      refine spec_bind (lend b p (k2.length ▸ placeOf_lt hp)) ?_
      rintro ⟨_, back'⟩ eb'
      refine (spec_ok _).2 ⟨_, rfl, k3, ?_⟩
      dsimp only at eb' ⊢
      rw [eb']
      exact k2.set _ _ fun w _ => by simp [lastWith_succ, hp]
  · rintro it it' ⟨a, b⟩ e ⟨k1, k2⟩
    simp only [sums.Cache.new_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, k1.congr fun w hw => by simp [hw], k2.congr fun p _ => ?_⟩
    simp only [lineOf, lastWith, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    exact congrArg _ (List.filter_congr fun _ _ => by simp)

theorem cache_new (_ : Words64) (h : Framed P) (hl : ∀ L ∈ P.lines.val, (∀ a ∈ L.wire, a.val < P.nodes.val.length) ∧
    ∀ a ∈ L.public, a.val < P.publics.val.length) : sums.Cache.new P ⦃ c => c.trace = none ∧ ∀ b : Seen, b.P = P → IsCache c b ⦄ := by
  unfold sums.Cache.new
  refine spec_bind (fromElem_spec _ none rfl _) fun shown e1 => spec_bind (fromElem_spec _ none rfl _) fun masks e2 =>
    spec_bind (fromElem_spec _ none rfl _) fun wires e3 => spec_bind (fromElem_spec _ none rfl _) fun publics e4 => ?_
  simp only [vec_len_val] at e1 e2 e3 e4
  refine spec_bind (steps_loop h shown masks wires publics ⟨e1 ▸ tab_none fun _ _ => rfl, e2 ▸ tab_none fun _ _ => rfl⟩
    (e3 ▸ tab_none fun _ _ => rfl) (e4 ▸ tab_none fun _ _ => rfl)) ?_
  rintro ⟨a, b, c, d⟩ ⟨k1, k2, k3⟩
  refine spec_bind (fromElem_spec _ none rfl _) fun places e5 => spec_bind (fromElem_spec _ none rfl _) fun lines e6 => ?_
  refine spec_bind (lines_loop hl c d places lines k2 k3 (by simpa using e5) (by simpa using e6)) ?_
  rintro ⟨x, y⟩ ⟨k4, k5⟩
  refine (spec_ok _).2 ⟨rfl, ?_⟩
  rintro b rfl
  exact ⟨k1.1, k1.2, k4, k5, by simp⟩

end Refine.SeedEngineFirm.Dispute
