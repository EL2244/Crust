import Refine.RimeStamped.Proof.BatchLinks
/-! # batch.rs: the tests on lengths, the requests, Begin and Bind -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {S : SignerSet (G φ κ)}

/-- The word failed names the first of the i parties that is not good, or is zero. -/
def First (good : ℕ → Prop) (l : List U16) (i : ℕ) (failed : U16) : Prop :=
  Verdict i good (fun m => .Party l[m]!) (decide (failed.val = 0)) (.Party failed)
theorem First.zero {good l} : First good l 0 0#u16 := by simp [First, Verdict]
theorem First.next {good : ℕ → Prop} {l : List U16} {i : ℕ} {f f' : U16} (h : First good l i f) (hl : (l[i]!).val ≠ 0)
    (e : f' = if f.val = 0 ∧ ¬ good i then l[i]! else f) : First good l (i + 1) f' := by
  unfold First Verdict at *
  by_cases a : f.val = 0
  · rw [if_pos (by simpa using a)] at h
    by_cases b : good i
    · rw [if_neg (by simp [b])] at e
      rw [e, if_pos (by simpa using a)]
      exact fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun c => c ▸ b
    · rw [if_pos ⟨a, b⟩] at e
      rw [e, if_neg (by simpa using hl)]
      exact ⟨i, by omega, b, h, rfl⟩
  · rw [if_neg (by simpa using a)] at h
    obtain ⟨j, hj, h⟩ := h
    rw [if_neg (by simp [a])] at e
    rw [e, if_neg (by simpa using a)]
    exact ⟨j, by omega, h⟩
theorem party_ne {l : List U16} (h : AreParties l (listOf S.1)) {m : ℕ} (hm : m < ρ.t) : (l[m]!).val ≠ 0 := by
  have : (l[m]!).val = _ := party_at h (count S ▸ hm)
  omega
/-- The verdict names nobody if a value is empty. -/
theorem verdict_judging {l : List U16} (hl : AreParties l (listOf S.1)) {fails : Fin ρ.n → Prop} {good : ℕ → Prop}
    (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ¬ fails (listOf S.1)[m]) {fine : Bool} {w : Abort}
    (h : Verdict ρ.t good (fun m => .Party l[m]!) fine w) {v} :
    StampedTie.judging (φ := φ) (κ := κ) (listOf S.1) v fails = if fine then none else some (why (Rime.Tie.Heard.quiet v w)) := by
  rw [StampedTie.judging, verdict_naming hl hg h]
  cases fine
  · simp only [Bool.false_eq_true, if_false, Option.map_some, Rime.Tie.Heard.quiet]; split <;> rfl
  · rfl
/-- With t values, the first party that fails ok is named, and else next holds. -/
theorem onValues {α : Type} {l : List U16} (hl : AreParties l (listOf S.1)) {v : Slice (alloc.vec.Vec U8)} (hv : v.val.length = ρ.t)
    {ok : Fin ρ.n → Bytes → Prop} {good : ℕ → Prop} (hg : ∀ m (hm : m < (listOf S.1).length), good m ↔ ok (listOf S.1)[m] (bytes (v.val[m]!).val))
    {f : U16} (h : First good l ρ.t f) {r : Res α} {next : Prop} (yes : f.val = 0 → (∀ m < ρ.t, good m) → next)
    (no : f.val ≠ 0 → r = .Err (Rime.Tie.Heard.quiet v.val (.Party f))) : OnValues S v r ok next := by
  rw [OnValues, if_neg (not_not.2 hv), verdict_judging hl (fun m hm => by rw [entry_at hv hm, not_not]; exact hg m hm) h]
  by_cases c : f.val = 0
  · rw [if_pos (by simpa using c)]
    exact yes c (by simpa [First, Verdict, c] using h)
  · rw [if_neg (by simpa using c)]; exact ⟨_, no c, rfl⟩
theorem sized_spec (l : Slice U16) (hl : AreParties l.val (listOf S.1)) (v : Slice (alloc.vec.Vec U8)) (len : Usize) :
    batch.sized l v len ⦃ r => if v.val.length ≠ ρ.t then r = .Err .Refused else
      ∃ f, First (fun m => (v.val[m]!).val.length = len.val) l.val ρ.t f ∧ r = if f.val = 0 then .Ok () else .Err (Rime.Tie.Heard.quiet v.val (.Party f)) ⦄ := by
  have ll := parties_len hl
  unfold batch.sized batch.sized_loop
  by_cases c : v.val.length = ρ.t
  swap
  · dsimp only; rw [if_pos (by scalar_tac), spec_ok, if_pos c]
  dsimp only; rw [if_neg (by scalar_tac)]
  simp only [if_neg (not_not.2 c)]
  refine spec_bind (index_loop _ (First (fun m => (v.val[m]!).val.length = len.val) l.val)
    (First (fun m => (v.val[m]!).val.length = len.val) l.val ρ.t) _ _ _ (by simp) First.zero ?_ ?_) fun f hf => ?_
  · intro i it it' s hi e hs
    have hi : i.val < ρ.t := by simpa [c] using hi
    unfold batch.sized_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    split_ifs with a
    · refine spec_bind (slice_index _ i (by omega)) fun x hx => ?_
      split_ifs with b
      · exact spec_bind (slice_index _ i (by omega)) fun j hj => (spec_ok _).2 ⟨_, rfl, hs.next (party_ne hl hi)
          (by rw [if_pos ⟨by scalar_tac, by rw [← hx]; scalar_tac⟩, hj])⟩
      · exact (spec_ok _).2 ⟨_, rfl, hs.next (party_ne hl hi) (if_neg fun c => c.2 (by rw [← hx]; scalar_tac)).symm⟩
    · exact (spec_ok _).2 ⟨_, rfl, hs.next (party_ne hl hi) (if_neg fun c => a (by have := c.1; scalar_tac)).symm⟩
  · intro it it' s e hs
    unfold batch.sized_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [c] using hs⟩
  · split_ifs with a
    · exact (spec_ok _).2 ⟨f, hf, (if_pos (by scalar_tac)).symm⟩
    · rw [Rime.Tie.Heard.excused_eq, bind_tc_ok]; exact (spec_ok _).2 ⟨f, hf, (if_neg (by scalar_tac)).symm⟩
/-- A call that begins with the test on lengths. -/
theorem after_sized {α : Type} (l : Slice U16) (hl : AreParties l.val (listOf S.1)) (v : Slice (alloc.vec.Vec U8)) (len : Usize)
    {ok : Fin ρ.n → Bytes → Prop} (hg : ∀ j b, ok j b ↔ b.length = len.val) {next : Res α → Prop}
    (f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) Unit → Result (Res α))
    (stop : ∀ e, f (.Break (.Err e)) = .ok (.Err e))
    (go : v.val.length = ρ.t → (∀ m < ρ.t, (v.val[m]!).val.length = len.val) → f (.Continue ()) ⦃ next ⦄) :
    (batch.sized l v len >>= fun r => core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ r => OnValues S v r ok (next r) ⦄ := by
  refine spec_bind (sized_spec l hl v len) fun r h => ?_
  split_ifs at h with c
  · subst h
    refine try_err _ _ ?_
    rw [stop, spec_ok, OnValues, if_pos c]; exact ⟨_, rfl, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h
  have c := not_not.1 c
  have hg' m (hm : m < (listOf S.1).length) : (v.val[m]!).val.length = len.val ↔ ok (listOf S.1)[m] (bytes (v.val[m]!).val) := by
    rw [hg, Rust.bytes_length]
  split_ifs with a
  · exact try_ok _ _ (spec_mono (go c (by simpa [First, Verdict, a] using hx)) fun r hr =>
      onValues hl c hg' hx (fun _ _ => hr) fun n => absurd a n)
  · refine try_err _ _ ?_
    rw [stop]; exact (spec_ok _).2 (onValues hl c hg' hx (fun e => absurd e a) fun _ => rfl)
theorem owned_len {v : List (alloc.vec.Vec U8)} {f : Fin ρ.n → Bytes} (h : owned v = (listOf S.1).map f) : v.length = ρ.t := by
  rw [← count S]; simpa [owned] using congrArg List.length h
theorem requests_spec (hs : Slice (alloc.vec.Vec U8)) {hd : Fin ρ.n → Dig} (h : owned hs.val = (listOf S.1).map fun j => (hd j).bytes)
    (tail : Slice U8) (ht : 64 + tail.val.length ≤ Usize.max) :
    batch.requests hs tail ⦃ r => Each r.val (listOf S.1) fun j => (hd j).bytes ++ bytes tail.val ⦄ := by
  have ll := owned_len h
  unfold batch.requests batch.requests_loop
  refine spec_mono (push_loop _ _ (fun j x => x.val = (hs.val[j]!).val ++ tail.val) ?_ ?_) fun r ⟨a, b⟩ => ?_
  · intro i it it' s hi e hl
    have hi : i.val < ρ.t := by simpa [ll] using hi
    have len : (hs.val[i.val]!).val.length = 64 := by
      rw [← Rust.bytes_length, map_at (f := fun x : alloc.vec.Vec U8 => bytes x.val) h (count S ▸ hi), length_B]
    unfold batch.requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (pack_join_spec _ _ (by rw [← ha] at len; simpa [len] using ht)) fun v hv => ?_
    exact spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', by rw [hv, deref_val, ha]⟩
  · intro it it' x e
    unfold batch.requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · have a : r.val.length = ρ.t := by simpa [ll] using a
    refine map_eq (f := fun x : alloc.vec.Vec U8 => bytes x.val) a fun m hm => ?_
    rw [b m (by simpa [ll, count S] using hm), bytes_append, map_at (f := fun x : alloc.vec.Vec U8 => bytes x.val) h hm]
theorem inside_iff (hn : ρ.n ≤ 16) (s : U16) :
    (ones s.val 16 = ρ.t ∧ ones s.val ρ.n = ρ.t) ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1 := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨bitsOf ρ.n s.val, by rw [← ones_card, b]⟩, (setNo_bitsOf (lt_of_ones (u16_lt s) (a.trans b.symm))).symm⟩
  · rintro ⟨S, e⟩
    rw [e, ones_setNo _ hn, ones_setNo _ le_rfl, S.2]; exact ⟨rfl, rfl⟩

variable {y : group.Group} {g : Group (G φ κ)}
theorem begin_spec (hr : IsRow y.row ρ) (hg : dig y.gid = g.gid) (s : U16) (hds : Slice (alloc.vec.Vec U8)) (salts : Slice (Array U8 32#usize)) :
    batch.Batch.begin y s hds salts ⦃ r =>
    ((∀ S : SignerSet (G φ κ), s.val ≠ setNo S.1) → Refuses r .refused) ∧ ∀ S : SignerSet (G φ κ), s.val = setNo S.1 →
      if salts.length ≠ ρ.t then Refuses r .refused else OnValues S hds r (fun _ b => b.length = 64)
        (Gives r fun z => owned z.2.val = List.zipWith (fun h s => bytes h.val ++ bytes s.val ++ le16 (setNo S.1)) hds.val salts.val ∧
          IsBegun g z.1 S fun j => fix 64 (entry hds.val (listOf S.1) j)) ⦄ := by
  obtain ⟨-, -, n5, -, -, -, m24, -⟩ := sizes ρ hr.mem
  have := big; have ht := hr.t; have hn := hr.n
  have no : Refuses (.Err .Refused : Res (batch.Batch × alloc.vec.Vec (alloc.vec.Vec U8))) .refused := ⟨_, rfl, rfl⟩
  unfold batch.Batch.begin
  refine spec_bind (members_spec s) fun l hl => spec_bind (size_spec s) fun n hs => ?_
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ S : SignerSet (G φ κ), s.val = setNo S.1) ?_ fun q hq => ?_
  · rw [← inside_iff (by omega)]
    split_ifs with c
    · step as ⟨i, hi⟩
      step as ⟨p, hp⟩
      simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, UScalar.eq_equiv]
      rw [hp, hi, hn, Nat.add_sub_cancel, ← hs, c, ht]; simp [ht]
    · exact (spec_ok _).2 ⟨nofun, fun h => absurd (by scalar_tac) c⟩
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun b hb => ?_
  obtain rfl : b = false := by
    have : y.row.bases.val.length = ρ.m := by simpa using congrArg List.length hr.bases
    rw [hb, List.isEmpty_eq_false_iff, ← List.length_pos_iff]; omega
  rw [if_neg nofun]
  cases q
  · exact (spec_ok _).2 ⟨fun _ => no, fun S h => nomatch hq.2 ⟨S, h⟩⟩
  obtain ⟨S, hS⟩ := hq.1 rfl
  have hp : AreParties l.val (listOf S.1) := by rw [AreParties, hl, hS, members_nums (show (G φ κ).n ≤ 16 from n5.trans (by omega))]
  have ll := parties_len hp
  refine spec_mono (P₀ := fun r => if salts.length ≠ ρ.t then Refuses r .refused else _) ?_ fun r h =>
    ⟨fun n => absurd hS (n S), fun S' e => by obtain rfl : S = S' := Subtype.ext (setNo_injective (hS.symm.trans e)); exact h⟩
  simp only [if_true]
  by_cases c : salts.length = ρ.t
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_pos c]; exact no
  rw [if_neg (by scalar_tac)]
  simp only [if_neg (not_not.2 c)]
  have c : salts.val.length = ρ.t := c
  refine after_sized _ (by rwa [deref_val]) hds _ (fun _ _ => .rfl) _ (fun e => residual e) fun c1 hv => ?_
  unfold batch.Batch.begin_loop
  refine spec_bind (push_loop _ _ (fun j x => bytes x.val = bytes (hds.val[j]!).val ++ bytes (salts.val[j]!).val ++ le16 (setNo S.1)) ?_ ?_)
    fun out ⟨a, b⟩ => ?_
  · intro i it it' z hi e hz
    have hi : i.val < ρ.t := by simpa [ll] using hi
    have len : (hds.val[i.val]!).val.length = 64 := hv _ hi
    unfold batch.Batch.begin_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (by omega)) fun a ha => spec_bind (slice_index _ i (by omega)) fun w hw =>
      spec_bind (pack_join_spec _ _ (by rw [← ha] at len; simp [len]; omega)) fun v hv =>
      spec_bind (pack_join_spec _ _ (by rw [← ha] at len; simp [hv, len]; omega)) fun u hu => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => (spec_ok _).2 ⟨_, _, rfl, h', ?_⟩
    rw [hu, deref_val, hv, deref_val, ha, hw, bytes_append, bytes_append, to_slice_val, to_slice_val, u16_to_le, le16_eq, hS]
  · intro it it' x e
    unfold batch.Batch.begin_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  have a : out.val.length = ρ.t := by simpa [ll] using a
  refine spec_bind (alloc.slice.Slice.to_vec_spec _ hds fun x _ => vec_clone x) fun v hv' => (spec_ok _).2 ⟨_, rfl, ?_, hg, hS, hp, ?_⟩
  · refine List.ext_getElem (by simp [owned, a, c, c1]) fun j h1 h2 => ?_
    have hj : j < ρ.t := by simpa [owned, a] using h1
    have := b j (by simpa [ll] using hj)
    rw [getElem!_pos out.val j (by omega), getElem!_pos hds.val j (by omega), getElem!_pos salts.val j (by omega)] at this
    simp [owned, this]
  · have e : v.val = hds.val := by rw [hv']; rfl
    refine map_eq (f := fun x : alloc.vec.Vec U8 => bytes x.val) (e ▸ c1) fun m hm => ?_
    rw [entry_at c1 hm, bytes_fix_self _ (by rw [Rust.bytes_length]; exact hv m (count S ▸ hm)), e]
end Rime.Mldsa87.StampedTie.Batch
