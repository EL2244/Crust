import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkFormed
import Refine.MoulinMajorityFull.Proof.LinkRunning
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.ReshareSums
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
open Common _root_.Rust MoulinMajority
open moulin_majority_full.field.Fp.Insts moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

structure KeygenAt (H : Here G) (ρ n : ℕ) : Prop where
  (task : H.l.task = .keygen ρ) (count : H.l.n = n) (attempts : H.l.attempts = 0) (bare : H.bare = false)
  (party : H.l.party ∈ H.l.task.parties)
  (keys : ∀ j ∈ H.l.task.partyList, j ≠ H.l.party → (H.keys j).length = 64)
  (ok : H.l.task.Ok) (np : NewPoints H.l.task) (small : Small H.l.task)
  (shows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)

omit X in
theorem KeygenAt.zero {H : Here G} {ρ n : ℕ} (h : KeygenAt H ρ n) : H.l.task.slots = 0 := by rw [h.task]; rfl
omit X in
theorem field_new_named {N : Usize} (r : wire.Route) (e : Array wire.Vector N) :
    wire.Field.new r e ⦃ c => c.kind.val = routeKind r ∧ c.name = routeName r ∧ c.entry.val = e.val ∧
      c.other_entry = c.entry ∧ c.from = routeFrom r ∧ c.to = routeTo r ∧ c.named.val = [] ⦄ := by
  unfold wire.Field.new
  refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
  refine spec_mono (field_of_spec _ _) fun c ⟨h1, h2, _, h4, h5, h6, h7⟩ => ⟨h1, h2, ?_, by rw [h4, h5], h6, h7⟩
  rw [h4, hl]
  simp [alloc.vec.Vec.with_capacity]
omit X in
theorem field_new_spec {N : Usize} (r : wire.Route) (e : Array wire.Vector N) :
    wire.Field.new r e ⦃ c => c.kind.val = routeKind r ∧ c.name = routeName r ∧ c.entry.val = e.val ∧
      c.other_entry = c.entry ∧ c.from = routeFrom r ∧ c.to = routeTo r ⦄ :=
  spec_mono (field_new_named r e) fun _ ⟨a, b, c, d, e, f, _⟩ => ⟨a, b, c, d, e, f⟩

omit X in
theorem omega_fields_spec : key.omega_fields ⦃ l => ∃ c, l.val = [c] ∧
    ∀ (t : MoulinMajority.Task G) n kept, t.slots = 0 → FieldIs t n kept c (.echo "omega" t.partyList t.partyList [(false, 12)]) ⦄ := by
  unfold key.omega_fields
  step as ⟨v, hv⟩
  refine spec_bind (field_new_named _ _) fun c hc => ?_
  step*
  refine ⟨c, by subst_vars; rfl, fun t n kept z => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  simp_all [FieldIs, targetParties, VecsAre, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName, nameOf, moved.OMEGA]

omit X in
theorem vecOne_val {T : Type} (a : T) : (vecOne a).val = [a] := rfl

omit X in
theorem find_map_fst {α β : Type} {l : List (α × β)} {p : α × β → Bool} {a : α} (hall : ∀ y ∈ l, y.1 = a)
    (hex : ∃ y ∈ l, p y = true) : (l.find? p).map (·.1) = some a := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
  rw [hy]
  simp [hall y (List.mem_of_find?_eq_some hy)]

theorem echoRound_ok (hok : G.Ok) {ρ n : ℕ} {H : Here G} (hH : KeygenAt H ρ n) (hn0 : H.l.n ≠ 0) (w : String) (hgv : w ≠ "gv") (x : Form)
    (hx : x.size ≤ 2 ^ 20) (hfl : H.l.task.rounds.getD H.l.n [] = [.echo w H.l.task.partyList H.l.task.partyList x])
    {fs : alloc.vec.Vec wire.Field} {c : wire.Field} (hfs : fs.val = [c])
    (hc : ∀ kept, FieldIs H.l.task H.l.n kept c (.echo w H.l.task.partyList H.l.task.partyList x)) (hxl : x.length ≤ 4)
    {v : Vals} (hcut : cut (Form.span x) v = v) {e : alloc.vec.Vec U8} (he : bytes e.val = MoulinMajority.pack x v) :
    LinkRound .committed fs (vecOne e) H { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 } H.l.task.parties
      (decide (H.l.party ∈ H.l.task.parties)) false .other := by
  have hf0 : (H.staged .other).l.fields = H.l.fields := rfl
  have hF : H.l.fields = [.echo w H.l.task.partyList H.l.task.partyList x] := by rw [Coordinator.Again.fields_of hH.attempts, hfl]
  have hS : H.l.party ∈ H.l.task.partyList := (Finset.mem_sort _).2 hH.party
  have hnd : H.l.task.partyList.Nodup := Finset.sort_nodup _ _
  have hent : (Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G).entry H.l.task H.l.party = x := by simp [Field.entry]
  have hone : ∀ {i : ℕ} {f : MoulinMajority.Field G}, [Field.echo w H.l.task.partyList H.l.task.partyList x][i]? = some f →
      i = 0 ∧ f = .echo w H.l.task.partyList H.l.task.partyList x := by
    intro i f h
    rcases i with _ | i
    · simp at h; exact ⟨rfl, h.symm⟩
    · simp at h
  have hy : Yields X.toTables (H.entry { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 }
      (.echo w H.l.task.partyList H.l.task.partyList x)) (MoulinMajority.pack x v) := by
    simp only [Here.entry, hent, if_pos hH.party]
    exact gives_pure (X := X.toTables) _
  have hsent : ∀ i (hi : i < fs.val.length) f, (H.staged .other).l.fields[i]? = some f → H.l.party ∈ f.senders H.l.task →
      Yields X.toTables ((H.staged .other).entry { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 } f)
        (bytes ((vecOne e).val[i]'(by simp [vecOne_val, hfs] at hi ⊢; omega)).val) := by
    intro i hi f hf hs
    rw [hf0, hF] at hf
    obtain ⟨rfl, rfl⟩ := hone hf
    rw [staged_entry]
    simpa [vecOne_val, he] using hy
  have hfacts : EntryFacts H .other := by
    refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> simp [hf0, hF] at h
  refine ⟨?_, ?_, ?_, hH.ok, hH.np, hH.small⟩
  · refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs]; exact .cons (hc false) .nil⟩
      (by simp [vecOne_val, hfs]) hsent hfacts ?_ ?_
      (named_plain (kept := false) (by rw [hf0, hF, hfs]; exact .cons (hc false) .nil) rfl (by rw [hf0, hF]; simp [hgv.symm]))
    · intro i f hf hs _ _
      rw [hf0, hF] at hf
      obtain ⟨rfl, rfl⟩ := hone hf
      refine ⟨hn0, fun j hj => ?_⟩
      simp only [Field.targets] at hj
      obtain ⟨hne, hj⟩ := (hnd.mem_erase_iff).1 hj
      exact hH.keys j hj hne
    · intro cr i hi w' xf hf
      rw [hf0, hF] at hf
      obtain ⟨-, h⟩ := hone hf
      cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold HasReply
      rw [hf0, hF]
      simp [hS]
    · rw [hf0, hF]; simp [List.filter_cons, Tagged]
    · rw [hf0, hF]; simp only [List.filter_cons, List.filter_nil, Listed]; split <;> simp
    · intro f hf _ j hj _
      rw [hf0, hF] at hf
      simp only [List.mem_singleton] at hf
      subst hf
      simpa [Field.senders, Task.partyList] using hj
    · refine listsPass_of X.toTables H _ _ _ _ _ fun _ _ => ⟨.echo w H.l.task.partyList H.l.task.partyList x, ?_, trivial, ?_⟩
      · rw [hf0, hF]
        unfold firstListed
        refine find_map_fst (a := (Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G)) ?_ ?_
        · intro y hy
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at hy
          obtain ⟨z, -, rfl⟩ := hy
          rfl
        · obtain ⟨k, hk, hkS⟩ := List.getElem_of_mem hS
          refine ⟨((Field.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G), some H.l.party), ?_, by simp⟩
          simp only [commonSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map]
          refine ⟨(some H.l.party, (x ++ [], 0)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          refine ⟨k, by simp [Field.common, Field.senders]; omega, ?_⟩
          simp only [Field.common, Field.senders, List.getElem_zip]
          rw [List.getElem_append_left (by simpa using hk)]
          simp [hkS, Field.entry]
      · simp only [hent, if_pos hH.party]
        exact hcut
    · have h0 : H.l.task.attempts = 0 := by rw [hH.task]; rfl
      simp [h0]
  · have hall := allParties_length_le hok hH.ok
    have hlen : ∀ c' ∈ fs.val, c'.entry.val.length = x.length ∧ c'.other_entry.val.length = x.length := by
      intro c' hc'
      rw [hfs, List.mem_singleton] at hc'
      subst hc'
      obtain ⟨-, -, -, -, h1, h2, -⟩ := hc false
      exact ⟨by simpa using h1.length_eq, h2.length_eq⟩
    have hsize : entrySize H.l H.l.party (.echo w H.l.task.partyList H.l.task.partyList x : MoulinMajority.Field G) = x.size := by
      have := entry_length X.toTables H { entry := fun _ => if H.l.party ∈ H.l.task.parties then v else 0 }
        (.echo w H.l.task.partyList H.l.task.partyList x) (by simpa [Field.senders] using hS) (by simp) (by simp) (by simp) (by simp) hy
      rw [← this, Byte.pack_length]
    have htag : tagCount H.l.task H.l.party (.echo w H.l.task.partyList H.l.task.partyList x) ≤ 256 := by
      simp only [tagCount, Field.targets]
      have := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
      have : H.l.task.partyList.length ≤ 256 := le_trans (by simp [allParties]) hall
      omega
    refine ⟨by scalar_tac, fun c' hc' => ?_, by simp [hf0, hF], ?_⟩
    · obtain ⟨h1, h2⟩ := hlen c' hc'
      rw [h1, h2]
      have : (allParties H.l.task).length * (x.length + x.length + 33) ≤ 256 * 41 := Nat.mul_le_mul hall (by omega)
      scalar_tac
    · rw [hf0, hF]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, staged_size]
      rw [if_pos (by simpa [Field.senders] using hS), hsize]
      scalar_tac

omit X in
theorem t_fields_spec {t : MoulinMajority.Task G} {cr : quorum.Quorum} (hcr : QuorumIs cr t) (hf : t.f + 1 ≤ Usize.max) (z : t.slots = 0) :
    key.t_fields cr ⦃ l => ∃ c, l.val = [c] ∧ ∀ n kept,
      FieldIs t n kept c (.echo "T" t.partyList t.partyList [(false, t.groups 1536), (false, 2), (false, 21), (true, 21)]) ⦄ := by
  unfold key.t_fields
  dsimp only
  have hw : (alloc.vec.Vec.with_capacity wire.Vector 4#usize).val = [] := rfl
  refine spec_bind Fips.len_k_spec fun i hi => ?_
  refine spec_bind (open_symbol_form_spec Moulin_majority_fullFieldScalar fpLaws rfl cr i (by rw [hcr.f]; exact hf))
    fun v ⟨hv1, hv2, hv3⟩ => ?_
  step*
  all_goals try (simp only [*, List.length_append, List.length_nil, List.length_singleton]; scalar_tac)
  refine ⟨f, by subst_vars; rfl, fun n kept => ?_⟩
  have hcf := hcr.f
  simp_all [FieldIs, targetParties, VecsAre, VecIs, sideParties, Field.senders, routeKind, routeFrom, routeTo, routeName, nameOf,
    moved.CHECKS, Task.groups, groupsN_eq_per, width, modulus, Bits.bits_p]

omit X in
theorem t_fields_from {t : MoulinMajority.Task G} {cr : quorum.Quorum} (hcr : QuorumIs cr t) (hf : t.f + 1 ≤ Usize.max) :
    key.t_fields cr ⦃ l => ∀ c ∈ l.val, c.from = Side.Old ⦄ := by
  unfold key.t_fields
  dsimp only
  have hw : (alloc.vec.Vec.with_capacity wire.Vector 4#usize).val = [] := rfl
  refine spec_bind Fips.len_k_spec fun i hi => ?_
  refine spec_bind (open_symbol_form_spec Moulin_majority_fullFieldScalar fpLaws rfl cr i (by rw [hcr.f]; exact hf))
    fun v ⟨hv1, hv2, hv3⟩ => ?_
  step*
  all_goals try (simp only [*, List.length_append, List.length_nil, List.length_singleton]; scalar_tac)
  intro c' hc'
  have hv1' := vecOne_val f
  unfold vecOne at hv1'
  subst_vars
  rw [hv1'] at hc'
  rw [List.mem_singleton.1 hc']
  simp_all [routeFrom]

omit X in
theorem cut_cat (d a b : ℕ) (own m : Vals) (h : cut (a, b) m = m) : cut (d + a, b) (cat (d, 0) own m) = cat (d, 0) own m := by
  funext k
  have h1 := congrFun h (k - d)
  have h2 := congrFun h k
  simp only [cut, cat, Prod.mk.injEq, Nat.not_lt_zero, if_false, Nat.sub_zero] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · by_cases hk : k < d + a
    · rw [if_pos hk]
    · rw [if_neg hk, if_neg (by omega)]
      rw [if_neg (by omega)] at h1
      simpa using congrArg Prod.fst h1
  · by_cases hk : k < b
    · rw [if_pos hk]
    · rw [if_neg hk]
      rw [if_neg hk] at h2
      simpa using congrArg Prod.snd h2

omit X in
theorem blockAt_flatMap {α : Type} (w : ℕ) (g : α → Bytes) (hg : ∀ a, (g a).length = w) :
    ∀ (l : List α) (p : ℕ) (hp : p < l.length), blockAt w p (l.flatMap g) = g l[p]
  | a :: l, 0, _ => by
    simp only [blockAt, Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by rw [hg]), List.take_of_length_le (by rw [hg])]
  | a :: l, p + 1, hp => by
    have ih := blockAt_flatMap w g hg l p (by simpa using hp)
    simp only [blockAt, List.flatMap_cons, List.getElem_cons_succ] at ih ⊢
    rw [show w * (p + 1) = (g a).length + w * p by rw [hg]; ring, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    exact ih

end Refine.MoulinMajorityFull
