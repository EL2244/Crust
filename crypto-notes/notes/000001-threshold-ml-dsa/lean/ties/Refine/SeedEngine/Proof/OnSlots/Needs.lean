import Refine.SeedEngine.Proof.OnSlots.Laws
import Refine.SeedEngine.Proof.Run.SafeReach
/-! # Plans with parts and claims by slot: what the steps need is there -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots.Proof.Stays
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.Safe hiding Core Good Took Along me_lt good_stop good_ends form_at settle_good
variable {x y : Party} {aes : Cipher} {k : keys.Keys} {P : Plan} {me : ℕ} {m m' : Mem} {f : Folds}

/-- What the needs of the check take from the rules on one claim. -/
structure Facts (P : Plan) (f : Folds) : Prop where
  ring : f.ring ≠ .Bit
  lines : ∀ i ∈ Check.order f, i < P.lines.val.length ∧
    ∀ a ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val a.1.val a.2.val
  factor : ∀ w, Check.Factor P f w → (node P w).ring = .Bit →
    f.blocks = (P.folds.val[0]!).blocks ∧ (f.split = true → (P.folds.val[0]!).split = true)
  len : f.levels.val.length = f.blocks.val.length
  levels : ∀ l < f.blocks.val.length, IsPlace P (nats f.levels.val)[l]! .Kept f.ring (2 * Check.blocks f l - 2) ∧
    (step P (nats f.levels.val)[l]!).round.val = P.weighed.val + 1 + l
  none : f.last = none → f.blocks.val = []
  last : ∀ a ∈ f.last, (node P a.1.val).ring = f.ring ∧ IsPlace P a.2.val .Open f.ring 1 ∧
    P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val ∧ StandsBy P a.1.val 0

theorem row_star {T : Type} [CommRing T] {C : Check.Checks T} {i} (L : Check.RowOk C P (line P i)) :
    ∀ a ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val a.1.val a.2.val := by
  unfold Check.RowOk at L
  split at L
  · exact L.2.2.1.1
  · rw [L.2.2.2.1]; simp
theorem row_factor {T : Type} [CommRing T] {C : Check.Checks T} {i} (L : Check.RowOk C P (line P i)) {p} (hp : p ∈ (line P i).form.products.val) {w}
    (hw : w = p.1.val ∨ w = p.2.val) : (node P w).ring = (line P i).ring := by
  unfold Check.RowOk at L
  split at L
  · refine (L.2.2.1.2.2 w ?_).2.1
    exact List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨p, hp, by rcases hw with rfl | rfl <;> simp⟩))
  · rw [L.2.2.1] at hp; cases hp
theorem star_two {L : Line} {n : Usize} (r : L.ring = .Z n) {a : Wire × Wire} (h : ∃ G p, (0 < p ∧ 256 * (p * G) < cap) ∧ L.count.val = 256 * G ∧
    IsWire P a.1.val L.ring (256 * (p * G)) ∧ IsWire P a.2.val L.ring (256 * p)) : StarOk P L.ring L.count.val a.1.val a.2.val := by
  obtain ⟨G, p, -, c, x, s⟩ := h
  exact ⟨p, s, .inl ⟨⟨n, r⟩, c ▸ Dvd.intro _ rfl, by rw [c, Nat.mul_left_comm]; exact x⟩⟩
theorem factor_two {L : Line} (h : ∀ w ∈ formWires L.form, IsWire P w L.ring L.count.val) {p} (hp : p ∈ L.form.products.val) {w}
    (hw : w = p.1.val ∨ w = p.2.val) : (node P w).ring = L.ring :=
  (h w (List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨p, hp, by rcases hw with rfl | rfl <;> simp⟩)))).2.1
/-- The ring K comes first. -/
theorem first_K (R : Regular P) (hf : f ∈ P.folds.val) (r : f.ring = .K) : f = P.folds.val[0]! := by
  obtain ⟨n, -, -, s⟩ := R.rings.2
  revert s hf
  generalize P.folds.val = l
  intro hf s
  cases l with
  | nil => cases hf
  | cons g t =>
    rcases List.mem_cons.1 hf with rfl | ht
    · rfl
    have m : Ring.K ∈ t.map (·.ring) := List.mem_map.2 ⟨f, ht, r⟩
    have := (List.Sublist.tail s).subset m
    simp at this
theorem facts_one (h : Runnable P) (F : FlowOk P) (hf : f ∈ P.folds.val) (one : ¬ BySlot f) : Facts P f := by
  obtain ⟨⟨-, -, c⟩, -, more⟩ := single h hf one
  have key {T : Type} [CommRing T] (C : Check.Checks T) {g} (O : Check.FoldsOk C P { f with further := g }) (e : C.whole = f.ring)
      (nb : f.ring ≠ .Bit) (fa : C.small = .Bit → f.ring = .K) : Facts P f := by
    have we : f.weighed = P.weighed := O.levels.2.1 h.batch.1
    refine ⟨nb, fun i hi => ⟨?_, row_star (O.lines i hi).2.2⟩, fun w ⟨i, hi, p, hp, hw⟩ r => ?_, O.levels.1, fun l hl => ?_, fun n => ?_, fun a ha => ?_⟩
    · rcases List.mem_append.1 hi with hi | hi
      exacts [List.mem_range.1 (List.mem_filter.1 (O.small.subset hi)).1, List.mem_range.1 (List.mem_filter.1 (O.whole.subset hi)).1]
    · have L := O.lines i (List.mem_append.2 (.inl hi))
      have s : (line P i).ring = C.small := by simpa using (List.mem_filter.1 (O.small.subset hi)).2
      rw [← first_K h.plain hf (fa (s ▸ (row_factor L.2.2 hp hw).symm.trans r))]
      exact ⟨rfl, id⟩
    · obtain ⟨⟨a, b, c, d, -⟩, r⟩ := O.levels.2.2 l hl
      exact ⟨⟨a, b, e ▸ c, d⟩, we ▸ r⟩
    · have := O.last
      dsimp only at this
      rwa [n] at this
    · have := O.last
      dsimp only at this
      rw [show f.last = some a from ha] at this
      obtain ⟨-, w, ⟨a', b, c, d, -⟩, r⟩ := this
      exact ⟨e ▸ w.2.1, ⟨a', b, e ▸ c, d⟩, we ▸ r, (F.folds f hf).1 a ha⟩
  rcases h.plain.rings_whole (x := f.ring) (List.mem_map_of_mem hf) with r | r | ⟨n, r, -, n2⟩ | r | r | r <;> rw [r] at c
  · exact (widened c).1.elim fun _ O => key _ O r.symm (by simp [r]) fun _ => r
  · exact (widened c).1.elim fun _ O => key _ O r.symm (by simp [r]) nofun
  · have wh : (Check.Wide.checkL n.val).whole = f.ring := by
      have : zRing n.val = .Z n := Batch.Proof.zRing_self n (by omega)
      rw [r]; exact congrArg program.Ring.L (program.Ring.Z.inj this)
    refine ⟨by simp [r], fun i hi => ?_, fun w ⟨i, hi, p, hp, hw⟩ e => ?_, c.levels.1, fun l hl => ?_, fun e => ?_, fun a ha => ?_⟩
    · rw [Check.order, (more n r).1] at hi
      obtain ⟨a, ⟨z, b, -⟩, -, -, -, -, -, d⟩ := c.ring.lines i (by simpa [nats] using hi)
      exact ⟨a, fun s hs => star_two b (d s hs)⟩
    · obtain ⟨-, ⟨z, b, -⟩, -, -, d, -⟩ := c.ring.lines i hi
      have := factor_two d hp hw
      rw [e, b] at this; cases this
    · obtain ⟨⟨a, b, c, d, -⟩, r⟩ := c.levels.2.2 l hl
      exact ⟨⟨a, b, wh ▸ c, d⟩, r⟩
    · have := c.ring.last; rwa [e] at this
    · obtain ⟨w, ⟨a', b, c, d, -⟩, r⟩ := c.last a ha
      exact ⟨w.2.1, ⟨a', b, wh ▸ c, d⟩, r, (F.folds f hf).1 a ha⟩
  · exact key _ (g := f.further) c.1 r.symm (by simp [r]) nofun
  · exact (widened c).1.elim fun _ O => key _ O r.symm (by simp [r]) nofun
  · exact key _ (g := f.further) c.1 r.symm (by simp [r]) nofun
theorem facts_slot (h : Runnable P) (F : Flows P) (hf : f ∈ P.folds.val) (c : BySlot f) {a : Alone} (ha : a ∈ f.by_slot.val) (b : Bool)
    (hb : b = true → f.split = true) : Facts P { Check.Slots.ofSlot f a with split := b } := by
  obtain ⟨ok, sl⟩ := spread h hf c
  obtain ⟨pl, k⟩ := ok.each a ha
  obtain ⟨f1, f2⟩ := F.slots f hf c
  obtain ⟨o1, o2, o3, -, o5⟩ := sl.opens a ha
  have key : f.ring ≠ .Bit ∧ (∀ i ∈ Check.order (Check.Slots.ofSlot f a),
      ∀ s ∈ (line P i).form.star, StarOk P (line P i).ring (line P i).count.val s.1.val s.2.val) ∧
      ∀ w, Check.Factor P (Check.Slots.ofSlot f a) w → (node P w).ring = .Bit → f.ring = .K := by
    split at k <;> rename_i e
    · exact ⟨by simp [e], fun i hi => row_star (k.2.2.1 i hi).2.2, fun _ _ _ => e⟩
    · refine ⟨by simp [e], fun i hi => row_star (k.2.2.1 i hi).2.2, fun w ⟨i, hi, p, hp, hw⟩ r => ?_⟩
      have := row_factor (k.2.2.1 i (List.mem_append.2 (.inl hi))).2.2 hp hw
      rw [r, k.1 i hi] at this; cases this
    · obtain ⟨-, -, w0, -, k⟩ := k
      refine ⟨by simp [e], fun i hi s hs => ?_, fun w ⟨i, hi, p, hp, hw⟩ r => ?_⟩
      · have hi : i ∈ nats a.small.val ++ nats a.whole.val := hi
        rw [w0] at hi
        obtain ⟨⟨z, b, -⟩, -, -, -, -, d⟩ := k i (by simpa [nats] using hi)
        exact star_two b (d s hs)
      · obtain ⟨⟨z, b, -⟩, -, d, -⟩ := k i hi
        have := factor_two d hp hw
        rw [r, b] at this; cases this
    · exact k.elim
  refine ⟨key.1, fun i hi => ⟨(pl.lines i hi).1, key.2.1 i hi⟩, fun w fa r => ?_, sl.levels.1, fun l hl => ?_, nofun, ?_⟩
  · rw [← first_K h.plain hf (key.2.2 w fa r)]
    exact ⟨rfl, hb⟩
  · obtain ⟨-, -, a1, a2, a3⟩ := sl.levels.2 l hl
    exact ⟨⟨a1, (f1 l hl).1, a2, a3⟩, (f1 l hl).2⟩
  · rintro _ ⟨⟩
    exact ⟨pl.last.1.2.1, ⟨o1, (f2 a ha).1, o2, o3⟩, o5, (f2 a ha).2.1⟩
section
variable {d c e s : ℕ} (h : Mems P me m d c e s) (R : Regular P) (F : FlowOk P) (p : (preparers P).testBit me) (A : Facts P f)
include h R F p A
omit R in
theorem mems_groups {l : ℕ} (t : P.weighed.val < c) (he : e ≤ P.weighed.val + l + 1) (hm : e ≤ Usize.max) : Check.GroupsThere P f m l := by
  intro wa w fa
  obtain ⟨-, a, b, -⟩ := A
  have ⟨i, hi, q, hq, hw⟩ := fa
  have L := line_mem (a i (List.mem_append.2 (.inl hi))).1
  have sb := (F.lines _ L).1 w (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_flatMap.2
    ⟨q, hq, by rcases hw with rfl | rfl <;> simp⟩)))))))
  refine h.points p w (free_of sb) (due_of sb t) ?_
  by_cases r : (node P w).ring = .Bit
  · have := read_product L hq hw
    rw [← (b w fa r).1, if_neg wa.1] at this
    rcases wa.2 with rfl | ⟨rfl, s⟩
    · omega
    · rw [(b w fa r).2 s] at this; simp at this; omega
  · exact hm.trans (read_other sb.1 r)
omit F in
theorem mems_kept {l : ℕ} (hl : l < f.levels.val.length) (t : P.weighed.val + 1 + l ≤ d) (hm : e ≤ Usize.max) : Check.KeptThere P f m l := by
  obtain ⟨r, -, -, n, b, -⟩ := A
  obtain ⟨i, ro⟩ := b l (n ▸ hl)
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S⟩ := R.steps _ i.1
  rw [i.2.1] at S
  obtain ⟨⟨a, o, u, -, ho, -⟩, -⟩ := S
  simpa only [Check.KeptThere, Check.keptAt, ho, Option.elim] using
    h.out R p hm i.1 (i.2.2.1 ▸ r) (ro ▸ t) ho
theorem mems_lines (t : P.weighed.val < c) (t' : P.weighed.val ≤ d) (he : e ≤ P.weighed.val) : Check.RowsThere P f m := by
  obtain ⟨r, a, -, -, -, -, b⟩ := A
  have all (i) (hi) (w) (hw) := h.points p w (free_of ((F.lines _ (line_mem (a i hi).1)).1 w hw))
    (due_of ((F.lines _ (line_mem (a i hi).1)).1 w hw) t) (he.trans (read_form (line_mem (a i hi).1) (a i hi).2 hw))
  have near (i) (hi) (x) (hx : x ∈ Batch.Proof.Safe.beside (line P i)) := all i hi _ (List.mem_append_right _ (List.mem_map_of_mem hx))
  refine ⟨fun i hi => ?_, fun x hx => ?_, fun i hi y hy x hx e => ?_, fun i hi => ⟨fun x hx => near i hi x (by simp [hx]), fun d hd => ?_⟩⟩
  rotate_right
  · have hd : (line P i).dot = some d := hd
    exact ⟨near i hi _ (by simp [hd]), near i hi _ (by simp [hd])⟩
  rotate_right
  · obtain ⟨n, c, ⟨q, s1, s2⟩, -, ey⟩ := h.stars y hy
    obtain ⟨q', t1, t2⟩ := (a i hi).2 x hx
    rw [e] at s1 s2 ey
    dsimp only at s1 s2 ey
    have r : (line P i).ring = .Z n := t1.2.1.symm.trans s1.2.1
    have pos := (R.nodes _ s1.1).2.1
    obtain rfl : q = q' := Nat.eq_of_mul_eq_mul_left (show 0 < 256 by decide) (s1.2.2.symm.trans t1.2.2)
    obtain ⟨-, -, s2⟩ := s2.resolve_right (by simp)
    obtain ⟨-, -, t2⟩ := t2.resolve_right (by simp [r])
    rw [ey, r, Nat.eq_of_mul_eq_mul_left (show 0 < q by have := s1.2.2; omega) (s2.2.2.symm.trans t2.2.2)]
  · have L := line_mem (a i hi).1
    refine ⟨fun w hw => all i hi w (List.mem_append.2 (.inl hw)), fun x hx => near i hi x (by simp [show _ = some x from hx]), fun u hu => ?_⟩
    obtain ⟨s, hs, k, pu, ro⟩ := (F.lines _ L).2 u hu
    obtain ⟨q, hq, rfl⟩ := exists_step hs
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, S⟩ := R.steps _ hq
    rw [k] at S
    exact h.publics q hq (ro.trans t') (fun c => by simp [S.1.1] at c) u pu
  · have sb := (b x hx).2.2.2
    have : P.weighed.val ≤ Usize.max := by scalar_tac
    exact h.points p _ (free_of sb) (due_of sb (by omega)) ((he.trans this).trans (read_other sb.1 ((b x hx).1 ▸ r)))
omit F p in
theorem mems_opened (t : rounds P ≤ d) : P.weighed.val ≤ rounds P → P.weighed.val + f.blocks.val.length ≤ d ∧ Check.OpenThere P f m := by
  obtain ⟨r, -, -, -, -, n, b⟩ := A
  have ro (a) (ha : a ∈ f.last) : (step P a.2.val).round.val ≤ d := (R.steps _ (b a ha).2.1.1).2.2.2.2.1.trans t
  refine fun w => ⟨?_, fun a ha => h.reply R (b a ha).2.1 (by simp) r (ro a ha)⟩
  cases e : f.last with
  | none => rw [n e]; simp; omega
  | some a => have := (b a e).2.2.1; have := ro a e; omega
end

section
variable {d c e s : ℕ} (h : Mems x.plan x.me x.mem d c e s) (R : Runnable x.plan) (F : Flows x.plan) (p : x.Prepares) (hf : f ∈ x.plan.folds.val)
include h R F p hf
theorem groups_there {l : ℕ} (t : x.plan.weighed.val < c) (he : e ≤ x.plan.weighed.val + l + 1) (hm : e ≤ Usize.max) : GroupsThere x f l := by
  unfold GroupsThere
  split <;> rename_i q
  · exact fun a ha => mems_groups h F.toFlowOk p (facts_slot R F hf q ha _ fun b => (Bool.and_eq_true_iff.1 b).1) t he hm
  · exact mems_groups h F.toFlowOk p (facts_one R F.toFlowOk hf q) t he hm
theorem kept_there {l : ℕ} (hl : l < f.levels.val.length) (t : x.plan.weighed.val + 1 + l ≤ d) (hm : e ≤ Usize.max) :
    Check.KeptThere x.plan f x.mem l := by
  by_cases q : BySlot f
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ q
    exact mems_kept h R.plain p (facts_slot R F hf q ha f.split id) hl t hm
  · exact mems_kept h R.plain p (facts_one R F.toFlowOk hf q) hl t hm
theorem rows_there (t : x.plan.weighed.val < c) (t' : x.plan.weighed.val ≤ d) (he : e ≤ x.plan.weighed.val) : RowsThere x f := by
  unfold RowsThere
  split <;> rename_i q
  · exact fun a ha => mems_lines h R.plain F.toFlowOk p (facts_slot R F hf q ha f.split id) t t' he
  · exact mems_lines h R.plain F.toFlowOk p (facts_one R F.toFlowOk hf q) t t' he
end

/-- A place in a part uses its mask up and gives its wire. -/
theorem part_read (R : Runnable P) (F : Flows P) {p : ℕ} (hp : p < P.steps.val.length) (u : (step P p).unseen.val ≠ 0) {b o}
    (hm : ∀ a ∈ spent (step P p), Shape (step P p).ring (m.points a.val)) (e : partTaken P (step P p) me b m = (.ok o, m')) :
    Refine.SeedEngine.Batch.Proof.Safe.Read P m m' (· = p) := by
  have S := R.plain.steps p hp
  obtain ⟨-, ring, -⟩ := R.parts.1 p hp u
  obtain ⟨unread, al⟩ := F.parts _ (step_mem hp) u
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hout, _⟩ := S
  unfold partTaken at e
  split at e
  swap
  · cases e
  rename_i a w ha hw
  have sv : IsK (m.points a.val) := (ring ▸ hm a (mask_spent ha)).bit
  obtain ⟨v, kv, rfl⟩ : ∃ v, IsK v ∧ m' = { m with points := update (update m.points a.val .none) w.val v } := by
    dsimp only at e
    split at e
    · exact ⟨_, sv, (Prod.mk.inj e).2.symm⟩
    split at e
    · exact ⟨_, isK_k _, (Prod.mk.inj e).2.symm⟩
    · cases e
  have sh := (out_facts S hw).2.2.1
  have ne (z : ℕ) (t : Unspent P z) : z ≠ a.val := fun q => (t _ (step_mem hp)).1 (by simp [hw]) (by simp [ha, q])
  refine ⟨fun z t g => there_update kv.there (by rwa [update_of_ne (ne z t)]), fun _ _ g => g, fun _ g => g, fun _ g => g,
    fun q hq nq a' ha' => ⟨?_, rfl⟩, ?_, ?_, fun B => ⟨fun z => ?_, B.values, B.publics⟩, rfl, fun z t g => ?_⟩
  · have n1 : a'.val ≠ a.val := spent_apart F.toFlowOk hq hp nq ha' (mask_spent ha)
    have n2 : a'.val ≠ w.val := fun t => spent_not_shown R.plain hq ha' (t ▸ sh)
    simp [update_of_ne n1, update_of_ne n2]
  · rintro _ rfl o ho
    obtain rfl : o = w := by simpa [gained, hw, al] using ho
    simpa using kv.there
  · rintro _ rfl st
    exact absurd ⟨ring, by simp [ha], unread⟩ st
  · refine isK_update (p := fun u => (node P u).ring = .Bit) (fun _ => kv) fun r t => ?_
    by_cases c : z = a.val
    · subst c; simp [Vec.There] at t
    · rw [update_of_ne c] at t ⊢; exact B.points z r t
  · have := g p rfl w (by simp [gained, hw])
    simp only [update_of_ne this.symm, update_of_ne (ne z t)]
theorem read_places (R : Runnable x.plan) (F : Flows x.plan) (hd : x.done < rounds x.plan) (reply : Bytes)
    (hm : ∀ p ∈ places x.plan (x.done + 1), ∀ a ∈ spent (step x.plan p), Shape (step x.plan p).ring (x.mem.points a.val)) (n : ℕ)
    (hn : n ≤ (places x.plan (x.done + 1)).length) :
    let a := (List.range n).foldl (readAt x reply) ⟨.ok (), x.mem, [], fun _ => []⟩
    a.ok = .ok () → Refine.SeedEngine.Batch.Proof.Safe.Read x.plan x.mem a.mem (· ∈ (places x.plan (x.done + 1)).take n) := by
  have hl p (h : p ∈ places x.plan (x.done + 1)) := ((R.plain.mem_places (by omega) hd).1 h).1
  have nd : (places x.plan (x.done + 1)).Nodup := (R.plain.places_sorted (by omega) hd).imp Nat.ne_of_lt
  induction n with
  | zero => exact fun _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ _ => ⟨rfl, rfl⟩, by simp, by simp, id, rfl,
      fun _ _ _ => rfl⟩
  | succ n ih =>
    have lt : n < (places x.plan (x.done + 1)).length := hn
    have r := ih lt.le
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (readAt x reply) ⟨.ok (), x.mem, [], fun _ => []⟩ = a at r ⊢
    generalize hL : places x.plan (x.done + 1) = l at *
    have mem : l[n]! ∈ l := bang_mem lt
    have new : l[n]! ∉ l.take n := by
      rw [bang lt]
      intro t
      obtain ⟨i, hi, t⟩ := List.getElem_of_mem t
      rw [List.getElem_take] at t
      have : i < n := by simp at hi; omega
      have := (List.Nodup.getElem_inj_iff nd).1 t
      omega
    intro z ok
    have go : a.ok = .ok () := by
      by_contra c
      exact c (by simpa only [z, readAt, if_pos c] using ok)
    replace r := r go
    have sh : ∀ b ∈ spent (step x.plan l[n]!), Shape (step x.plan l[n]!).ring (a.mem.points b.val) := fun b hb => by
      rw [(r.masks _ (hl _ mem) new b hb).1]; exact hm _ mem b hb
    have s : Refine.SeedEngine.Batch.Proof.Safe.Read x.plan a.mem z.mem (· = l[n]!) := by
      simp only [z, readAt, hL, if_neg (not_not.2 go)] at ok ⊢
      split at ok <;> rename_i u
      · rw [if_pos u]
        split at ok <;> rename_i e
        · exact part_read R F (hl _ mem) u sh e
        · cases ok
      · rw [if_neg u]
        split at ok <;> rename_i e
        · exact shows_read R.plain F.toFlowOk (hl _ mem) e sh
        · cases ok
    have := Refine.SeedEngine.Batch.Proof.Safe.Read.snoc R.plain (fun q t => hl q (List.mem_of_mem_take t)) r s
    convert this using 2
    rw [bang lt, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]

end Refine.SeedEngine.Batch.OnSlots.Proof.Stays
