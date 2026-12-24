import Refine.Serac.Proof.Coordinator.Resume
import Refine.Serac.Proof.Coordinator.Sums
import Refine.Serac.Proof.Answer.Locks
import Refine.Mldsa.Proof.Hash
/-! # Rounds of signing -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (real)
theorem turns_of {c d : Coordinator} {b : Board} {r c'} (sd : Same c d) (e : board d = b) (h : Turns d ((board d).goOn d) r c') :
    Turns c (b.goOn c) r c' := by
  rw [sd.eqs.2.2.2.2.2.2.1, e] at h
  exact ⟨h.1, sd.trans h.2.1, h.2.2⟩

theorem begin_spec (W : Words64) (c : Coordinator) (ctx M : Slice U8) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.begin c ctx M ⦃ r c' => Turns c ((board c).begin c (bytes ctx.val) (bytes M.val)) r c' ⦄ := by
  unfold Coordinator.begin Board.begin
  have big := usize_big
  obtain ⟨r1, -, r3⟩ := hr
  step with message_spec c.group ctx M as ⟨o, ho, hx⟩
  rcases o with _ | ⟨h, mu⟩
  · have : 255 < (bytes ctx.val).length := by simpa using ho
    simp only [if_pos this]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc, rfl⟩
  have few : ¬ 255 < (bytes ctx.val).length := by simpa using ho
  simp only [if_neg few]
  step with close_flights_spec c hc (by simp only [board, List.length_map] at r1; omega) (by simp only [board, List.length_map] at r1; omega) as ⟨d, hd⟩
  obtain ⟨sd, fd, ed⟩ := hd
  obtain ⟨eh, em⟩ := hx _ rfl
  obtain ⟨_, eo, -, hmu⟩ := spec_imp_exists (Mldsa.mu_spec c.group.tr ctx M)
  cases Result.ok_injective (em.symm.trans eo)
  obtain ⟨l, dr, cl, tl, nm, h1, -, h2, e⟩ := closeFlights_eq (board c)
  have eb : board { d with message := some (h, mu) } = { board d with message := some (bytes h.val, bytes mu.val) } := rfl
  refine spec_mono (go_on_spec W _ { fd with } ?_ ?_) fun x k => turns_of (d := { d with message := some (h, mu) }) sd ?_ k
  · rw [eb, ed, e]; exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · rw [eb, ed, e]; simp
  · rw [eb, ed, eh, hmu mu rfl, bytes_length]; rfl

theorem resume_spec (W : Words64) (c : Coordinator) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.resume c ⦃ r c' => Turns c ((board c).resume c) r c' ⦄ := by
  unfold Coordinator.resume Board.resume
  have big := usize_big
  obtain ⟨r1, r2, r3⟩ := hr
  by_cases w : c.waits = true
  · rw [if_pos w, if_pos (show (board c).waits = true from w)]
    refine spec_bind (close_flights_spec c hc (by simp only [board, List.length_map] at r1; omega) (by simp only [board, List.length_map] at r1; omega))
      fun d ⟨sd, fd, ed⟩ => ?_
    obtain ⟨l, dr, cl, tl, nm, h1, -, h2, e⟩ := closeFlights_eq (board c)
    refine spec_mono (go_on_spec W d fd ?_ ?_) fun x k => turns_of sd ed k
    · rw [ed, e]; exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · rw [ed, e]; simp
  · rw [if_neg w, if_neg (show ¬ (board c).waits = true from w), bind_tc_ok]
    exact go_on_spec W c hc ⟨by omega, by omega, by omega, by omega, by omega⟩ fun x h => by have := r2 x h; omega

theorem sends_le {p : Profile} (h : Row p) (S step j : ℕ) : sends p S step j ≤ 5000 := by
  have := h.sizes
  have := sentBytes_le (S := S) h step j
  unfold sends answerBytes bothBytes
  split_ifs <;> omega

variable [X : serac.Ext]

theorem sent_spec (W : Words64) {p : Profile} {S : ℕ} (L : view.Limits) (parts : Slice (Usize × Usize × U32)) (step j : Usize) (h : Row p)
    (hL : IsLimits L p) (hp : parts.val.map part = blocks p S) (hj : j.val < 32) :
    coordinator.sent L parts step j ⦃ r => r.val = sends p S step.val j.val ⦄ := by
  unfold coordinator.sent sends
  have := h.stages
  have := h.sizes
  have big := usize_big
  rw [hL.profile]
  step as ⟨b, hb⟩
  split <;> rename_i g
  · rw [if_pos (.inl (hb.1 g))]; exact sent_bytes_spec W parts step j h hL hp hj
  split <;> rename_i g1
  · rw [if_pos (.inr (by scalar_tac))]; exact sent_bytes_spec W parts step j h hL hp hj
  rw [if_neg (by rintro (e | e); exacts [g (hb.2 e), g1 (by scalar_tac)])]
  step as ⟨i, hi⟩
  split <;> rename_i g2
  · rw [if_pos (by scalar_tac)]; exact Proof.open_spec
  · rw [if_neg (by scalar_tac)]; exact answer_bytes_spec W _ (show T p ≤ 32 by omega)

theorem lengths_spec (W : Words64) {p : Profile} {S : ℕ} (L : view.Limits) (x : coordinator.Live) (due : Bool) (all : Slice Usize) (h : Row p)
    (hL : IsLimits L p) (hx : FitLive p S x) (hj : ∀ j ∈ all.val, j.val < 32) :
    coordinator.lengths L x due all ⦃ r => r.val.map (fun y => (y.1.val, y.2.val)) =
      (nats all.val).map fun j => (sends p S x.sent.val j, if due then sends p S 0 j else 0) ⦄ := by
  unfold coordinator.lengths coordinator.lengths_loop
  have big := usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec (Usize × Usize)) => v.val.length = k ∧ v.val.map (fun y => (y.1.val, y.2.val)) =
    ((nats all.val).take k).map fun j => (sends p S x.sent.val j, if due then sends p S 0 j else 0)) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · intro i it it' v hi e ⟨hl, hv⟩
    have hi : i.val < all.val.length := by simpa using hi
    have := all.property
    simp only [coordinator.lengths_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, ej⟩
    have lt := hj j (ej ▸ List.getElem_mem hi)
    step with sent_bytes_spec W x.view.parts.deref 0#usize j h hL (by simpa using hx.view.parts) lt as ⟨a, ea⟩
    have ea : a.val = sends p S 0 j.val := by rw [ea, sends, if_pos (.inr (Nat.zero_le _))]
    have := sends_le h S 0 j.val
    have one : (UScalar.cast_fromBool .Usize due).val = if due then 1 else 0 := by cases due <;> simp
    step as ⟨b, eb⟩
    · rw [one, ea]; split <;> scalar_tac
    step as ⟨j', ej'⟩
    step with sent_spec W L x.view.parts.deref x.sent j' h hL (by simpa using hx.view.parts) (by rw [ej', ← ej]; exact lt) as ⟨k, ek⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, hl], ?_⟩
    rw [hw, List.take_add_one, List.map_append, List.map_append, hv]
    cases due <;> simp [nats, hi, ek, eb, one, ea, ej, ej']
  · intro it it' v e ⟨_, hv⟩
    simp only [coordinator.lengths_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩

omit X in
theorem fit_spec (m : Messages) (l : Slice (Usize × Usize)) (h : ∀ y ∈ l.val, y.1.val + y.2.val ≤ Usize.max) :
    coordinator.fit m l ⦃ r => (r = true ↔ (strings m.val).map List.length = l.val.map fun y => y.1.val + y.2.val) ⦄ := by
  unfold coordinator.fit coordinator.fit_loop
  dsimp only
  split <;> rename_i g
  · have : m.val.length ≠ l.val.length := by scalar_tac
    simpa using fun e => this (by simpa [strings] using congrArg List.length e)
  have len : m.val.length = l.val.length := by scalar_tac
  refine spec_mono (all_loop _ (fun i => ∀ x ∈ m.val[i]?, ∀ y ∈ l.val[i]?, x.val.length = y.1.val + y.2.val) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    have hi : i.val < m.val.length := by simpa using hi
    simp only [coordinator.fit_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨a, b, hy⟩
    step as ⟨a', b', hy'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hy.trans hy'.symm)
    have := h _ (hy ▸ List.getElem_mem (len ▸ hi))
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by simp [hi, len ▸ hi, hv, ← hy, UScalar.eq_equiv, hs]⟩
  · intro it it' x e
    simp [coordinator.fit_loop.body, e]
  · intro r h
    rw [h]
    simp only [true_and]
    refine ⟨fun h => List.ext_getElem (by simp [strings, len]) fun j h1 h2 => ?_, fun h j _ _ x hx y hy => ?_⟩
    · have j1 : j < m.val.length := by simpa [strings] using h1
      simpa [strings] using h j (by simp) (by simpa using j1) _ (List.getElem?_eq_getElem j1) _ (List.getElem?_eq_getElem (len ▸ j1))
    · simpa [strings, Option.mem_def.1 hx, Option.mem_def.1 hy] using congrArg (·[j]?) h

omit X in
theorem cut_spec (m : Messages) (l : Slice (Usize × Usize)) (h : (strings m.val).map List.length = l.val.map fun y => y.1.val + y.2.val) :
    coordinator.cut m l ⦃ own more => strings own.val = List.zipWith (fun y a => a.take y.1.val) l.val (strings m.val) ∧
      strings more.val = List.zipWith (fun y a => a.drop y.1.val) l.val (strings m.val) ⦄ := by
  unfold coordinator.cut coordinator.cut_loop
  have len : m.val.length = l.val.length := by simpa [strings] using congrArg List.length h
  refine index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec (alloc.vec.Vec U8)) => v.1.val.length = k ∧ v.2.val.length = k ∧
    strings v.1.val = (List.zipWith (fun y a => a.take y.1.val) l.val (strings m.val)).take k ∧
    strings v.2.val = (List.zipWith (fun y a => a.drop y.1.val) l.val (strings m.val)).take k) _ _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨l1, l2, h1, h2⟩
    dsimp only at l1 l2 h1 h2
    have hi : i.val < m.val.length := by simpa using hi
    have := m.property
    have here : m.val[i.val].val.length = l.val[i.val].1.val + l.val[i.val].2.val := by
      simpa [strings, hi, len ▸ hi] using congrArg (·[i.val]?) h
    simp only [coordinator.cut_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨n, n', hn⟩
    have en : n = l.val[i.val].1 := by rw [← hn]
    have : n.val ≤ a.val.length := by rw [ha, en]; omega
    step as ⟨s, hs, _⟩
    step as ⟨s', hs'⟩
    step as ⟨u', hu⟩
    step as ⟨a2, ha2⟩
    step as ⟨k, k', hk⟩
    have ek : k = l.val[i.val].1 := by rw [← hk]
    have : k.val ≤ a2.val.length := by rw [ha2, ek]; omega
    step as ⟨t, ht, _⟩
    step as ⟨t', ht'⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hu, l1], by simp [hv, l2], ?_, ?_⟩
    · rw [List.take_add_one, ← h1]; simp [strings, hu, hs', hs, hi, len ▸ hi, ha, en, bytes_take]
    · rw [List.take_add_one, ← h2]; simp [strings, hv, ht', ht, hi, len ▸ hi, ha2, ek, bytes_drop]
  · rintro it it' ⟨u, v⟩ e ⟨_, _, h1, h2⟩
    simp only [coordinator.cut_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [strings])], by rw [h2, List.take_of_length_le (by simp [strings])]⟩

omit X in
theorem close_of {x x' : coordinator.Live} (e : x'.of = x.of) (b : Board) : b.close (live x') = b.close (live x) := by
  have : (live x').of = (live x).of := congrArg due e
  unfold Board.close; rw [this]

theorem cut_of {x x' : coordinator.Live} (e : x'.of = x.of) (b : Board) : b.cut (live x') = b.cut (live x) := by
  have : (live x').of = (live x).of := congrArg due e
  unfold Board.cut; rw [close_of e, this]

theorem take_ahead_spec (W : Words64) (c : Coordinator) (answers : Messages) (hc : FitCoordinator c) (hl : c.closing.val.length < 2 ^ 30)
    (hk : c.counts.tried.val < 2 ^ 63) (ha : c.ahead_due = true →
      (strings answers.val).map List.length = (listed c.signers.val).map (sends c.group.profile c.signers.val 0)) :
    Coordinator.take_ahead c answers ⦃ c' => Becomes c c' ((board c).takeAhead c (strings answers.val)) ⦄ := by
  have big := usize_big
  unfold Coordinator.take_ahead Board.takeAhead
  split <;> rename_i due
  swap
  · have : (board c).ahead.filter (fun _ => (board c).due) = none := by simp [board, due]
    rw [this]; exact (spec_ok _).2 ⟨same_refl c, hc, rfl⟩
  rcases e : c.ahead with _ | x
  · have : (board c).ahead.filter (fun _ => (board c).due) = none := by simp [board, e]
    rw [this]; exact (spec_ok _).2 ⟨same_refl c, hc.noAhead, by simp [board, e]⟩
  have : (board c).ahead.filter (fun _ => (board c).due) = some (live x) := by simp [board, e, due]
  rw [this]
  obtain ⟨hx, z⟩ := hc.ahead x e
  simp only [core.option.Option.take]
  refine spec_bind (add_live_spec W _ x answers hc.noAhead hx (by omega) (z ▸ ha due)) fun ⟨r, x'⟩ ⟨e1, e2, e3⟩ => ?_
  have closes : (do let i ← c.counts.tried + 1#u64
                    Coordinator.close { c with ahead := none, counts := { c.counts with tried := i } } x') ⦃ c' =>
      Becomes c c' ({ (board c).tried with ahead := none }.close (live x)) ⦄ := by
    step as ⟨i, hi⟩
    refine spec_mono (close_spec _ x' (hc.noAhead.counted _) (by simp; omega)) fun d ⟨⟨a, b, k⟩, _⟩ => ⟨a, b, ?_⟩
    rw [k, close_of e1]; simp [board, Board.tried, counts, hi]
  dsimp only at e3
  split at e3
  · rename_i s passes e
    obtain ⟨rfl, rfl, fit⟩ := e3
    rcases passes with _ | _
    · simp only [e]; exact closes
    · simp only [e]
      exact (spec_ok _).mpr ⟨same_refl _, { hc with ahead := by rintro _ ⟨⟩; exact ⟨fit, e2 ▸ z⟩ }, rfl⟩
  · rename_i why e
    subst e3
    simp only [e]; exact closes

omit X in
theorem takeAhead_same (c : Coordinator) (b : Board) (answers) : let b' := b.takeAhead c answers
    b'.spent = b.spent ∧ b'.current = b.current ∧ b'.closing.length ≤ b.closing.length + 1 ∧ b'.counts.started = b.counts.started ∧
      b'.counts.kits = b.counts.kits ∧ b'.counts.tried ≤ b.counts.tried + 1 ∧ b'.dropped = b.dropped ∧ b'.told = b.told := by
  unfold Board.takeAhead
  split
  · simp
  · split <;> simp [Board.close, Board.tried]

omit X in
theorem refuse_spec (c : Coordinator) (x : coordinator.Live) (e : Abort) (hc : FitCoordinator c) (hl : c.closing.val.length + c.told.val.length < 2 ^ 31)
    (hx : x.of.names.val.length ≤ 4) (hd : c.dropped.val.length < 2 ^ 31) : Coordinator.refuse c x ⦃ c' => Becomes c c' ((board c).refuse (live x) e).2 ⦄ := by
  have big := usize_big
  unfold Coordinator.refuse Board.refuse
  refine spec_bind (retell_spec c hc (by omega) hd) fun c₁ ⟨⟨s₁, f₁, e₁⟩, l₁, l₂⟩ => ?_
  step with cut_live_spec c₁ x f₁ hx (by omega) (by omega) as ⟨d, hd, ld⟩
  obtain ⟨sd, fd, ed⟩ := hd
  replace sd := s₁.trans sd
  rw [← e₁, ← ed]
  rcases e : d.ahead with _ | a
  · exact (spec_ok _).mpr ⟨sd, fd.noAhead, by simp [board, e, Board.closeIf]⟩
  · refine spec_mono (close_spec _ a fd.noAhead (by simp; omega)) fun _ ⟨⟨s, f, k⟩, _⟩ => ⟨sd.trans s, f, ?_⟩
    rw [k]; simp [board, e, Board.closeIf]

/-- What is left of the room after take. -/
def Left (b : Board) : Prop := b.spent.length < 2 ^ 30 ∧ b.closing.length ≤ 2 ^ 30 ∧ b.counts.started < 2 ^ 62 ∧ b.counts.tried ≤ 2 ^ 62 ∧
  b.counts.kits < 2 ^ 62 ∧ (b.dropped.length < 2 ^ 30 ∧ b.told.length < 2 ^ 30) ∧ b.current = none

omit X in
theorem bool_val (b : Bool) : (UScalar.cast_fromBool .U64 b).val = if b then 1 else 0 := by cases b <;> rfl

omit X in
theorem outcome_of {c d : Coordinator} (h : Same c d) {s b x r} (k : Outcome d s b x r) : Outcome c s b x r := by
  rcases r with ⟨_ | _, _ | _⟩ | _ <;> simp only [Outcome, h.eqs.2.2.2.2.2.2.1, h.1, h.2.2.2.2.1] at k ⊢ <;> exact k

theorem take_live_spec (W : Words64) (c : Coordinator) (x : coordinator.Live) (answers : Messages) (s) (hc : FitCoordinator c)
    (hr : Room (board c)) (hx : FitLive c.group.profile c.signers.val x) (h0 : c.current = none) (hw : c.waits = false)
    (ha : Armed c { board c with current := some (live x) })
    (h : Board.round c { board c with current := some (live x) } (strings answers.val) = some s) :
    Coordinator.take c x answers ⦃ r c' x' => Same c c' ∧ FitCoordinator c' ∧ x'.sent = x.sent ∧ x'.of = x.of ∧ Left (board c') ∧
      Outcome c s (board c') x' r ⦄ := by
  have big := usize_big
  have hp := hc.group.row
  have hb := hp.stages
  obtain ⟨r1, -, r3⟩ := hr
  have h0' : (board c).current = none := by simp [board, h0]
  have left : Left (board c) := ⟨by omega, by omega, by omega, by omega, by omega, ⟨by omega, by omega⟩, h0'⟩
  have eta : { board c with current := none, waits := false } = board c := by rw [← h0', ← show (board c).waits = false from hw]
  simp only [Board.round, eta] at h
  simp only [board, counts, List.length_map] at r1 r3
  unfold Coordinator.take
  step as ⟨v, ev, lv⟩
  step with lengths_spec W c.limits x c.ahead_due v.deref hp hc.limits hx (by simpa using lv) as ⟨l, el⟩
  rw [deref_val, ev] at el
  have sum : l.val.map (fun y => y.1.val + y.2.val) = (listed c.signers.val).map fun j =>
      sends c.group.profile c.signers.val (live x).sent j + if (board c).due then sends c.group.profile c.signers.val 0 j else 0 := by
    have := congrArg (List.map fun y : ℕ × ℕ => y.1 + y.2) el
    rw [List.map_map, List.map_map] at this
    exact this
  step with fit_spec answers l.deref (fun y hy => by
    have : (y.1.val, y.2.val) ∈ l.val.map fun y => (y.1.val, y.2.val) := List.mem_map_of_mem (by simpa using hy)
    obtain ⟨j, -, e⟩ := List.mem_map.1 (el ▸ this)
    have := sends_le hp c.signers.val x.sent.val j
    have := sends_le hp c.signers.val 0 j
    simp only [Prod.mk.injEq] at e
    split at e <;> omega) as ⟨b, eb⟩
  rw [deref_val, sum] at eb
  split <;> rename_i g
  swap
  · rw [if_pos (mt eb.2 g)] at h
    exact (spec_ok _).mpr ⟨same_refl c, hc, rfl, rfl, left, (Option.some.inj h).symm⟩
  have sz := eb.1 g
  rw [if_neg (not_not.2 sz)] at h
  step with cut_spec answers l.deref (by rw [deref_val, sum]; exact sz) as ⟨own, more, e1, e2⟩
  have fst : l.val.map (·.1.val) = (listed c.signers.val).map (sends c.group.profile c.signers.val (live x).sent) := by
    have := congrArg (List.map Prod.fst) el
    rw [List.map_map, List.map_map] at this
    exact this
  have zip (F : ℕ → Bytes → Bytes) : List.zipWith (fun y a => F y.1.val a) l.deref.val (strings answers.val) =
      List.zipWith (fun j a => F (sends c.group.profile c.signers.val (live x).sent j) a) (listed c.signers.val) (strings answers.val) := by
    rw [deref_val, ← List.zipWith_map_left (f := fun y : Usize × Usize => y.1.val), fst, List.zipWith_map_left]
  rw [zip fun n a => a.take n] at e1
  rw [zip fun n a => a.drop n] at e2
  rw [← e1, ← e2] at h
  have len : (strings answers.val).length = (listed c.signers.val).length := by simpa using congrArg List.length sz
  have each (i) (h1 : i < (strings answers.val).length) (h2 : i < (listed c.signers.val).length) := List.getElem_of_eq sz (i := i) (by simpa)
  simp only [List.getElem_map] at each
  have l1 : (strings own.val).map List.length = (listed c.signers.val).map (sends c.group.profile c.signers.val x.sent.val) := by
    rw [e1]; refine List.ext_getElem (by simp [len]) fun i h1 h2 => ?_
    simp only [List.length_map] at h2
    simp [each i (len ▸ h2) h2, live]
  have l2 : c.ahead_due = true → (strings more.val).map List.length = (listed c.signers.val).map (sends c.group.profile c.signers.val 0) := by
    intro due
    rw [e2]; refine List.ext_getElem (by simp [len]) fun i h1 h2 => ?_
    simp only [List.length_map] at h2
    simp [each i (len ▸ h2) h2, board, due]
  split <;> rename_i gt
  · rw [if_pos (show stages c.group.profile < (live x).sent by simp only [live]; scalar_tac)] at h
    step as ⟨i, hi⟩
    simp only [lift, bind_tc_ok]
    step as ⟨k, hk⟩
    · rw [bool_val]; split <;> scalar_tac
    have ek : board { c with counts := { c.counts with nonces := k } } = { board c with current := none, waits := false, counts := { (board c).counts with
        nonces := (board c).counts.nonces + if (live x).sent = stages c.group.profile + 1 then 1 else 0 } } := by
      rw [bool_val] at hk
      simp [board, counts, live, hk, UScalar.eq_equiv, hi, h0, hw, stages]
      congr
    have sk : Same c { c with counts := { c.counts with nonces := k } } := same_refl c
    rw [← ek, ← sk.eqs.2.2.2.2.2.2.2.2.1] at h
    refine spec_mono (release_spec W _ x own.deref s (hc.counted _) hx (by scalar_tac) (by simp only; omega) (by simpa using l1) ha
      (by simpa using h)) fun ⟨r, d, x'⟩ ⟨e3, e4, e6, e5⟩ => ?_
    dsimp only at e3 e4 e5 e6 ⊢
    refine ⟨by rw [e3]; exact same_refl c, by rw [e3]; exact hc.counted _, e4, e6, by rw [e3]; exact left, outcome_of sk e5⟩
  rw [if_neg (show ¬ stages c.group.profile < (live x).sent by simp only [live]; scalar_tac)] at h
  simp only [lift, bind_tc_ok]
  step as ⟨k, hk⟩
  · rw [bool_val]; split <;> scalar_tac
  have ek : board { c with counts := { c.counts with stages := k } } = { board c with current := none, waits := false, counts := { (board c).counts with
      stages := (board c).counts.stages + if 0 < (live x).sent then 1 else 0 } } := by
    rw [bool_val] at hk
    simp [board, counts, live, hk, UScalar.lt_equiv, h0, hw]
    congr
  rw [← ek] at h
  have h := (Option.some.inj h).symm
  refine spec_bind (add_live_spec W _ x own.deref (hc.counted _) hx (by scalar_tac) (by simpa using l1)) fun ⟨r, x'⟩ ⟨a1, a2, a3⟩ => ?_
  rw [deref_val] at a3
  dsimp only at a1 a2 a3
  rcases e' : (live x).add c.group.profile c.signers.val (strings own.val) with why | ⟨y, passes⟩ <;> rw [e'] at a3 h
  · cases a3
    refine spec_bind (Pₘ := fun x => x = .Break (.Err why)) ((spec_ok _).mpr rfl) fun _ e => ?_
    subst e
    refine spec_bind (Pₘ := fun x => x = .Err why) (by
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) fun _ e => ?_
    subst e
    refine (spec_ok _).mpr ⟨same_refl c, hc.counted _, a2, a1, left, ?_⟩
    rw [h]; simp only [Outcome, Board.refuse, cut_of a1]
  obtain ⟨a3, rfl, fit⟩ := a3
  cases a3
  refine spec_bind (Pₘ := fun x => x = .Continue passes) ((spec_ok _).mpr rfl) fun _ e => ?_
  subst e
  refine spec_bind (take_ahead_spec W _ more.deref (hc.counted _) (by simp only; omega) (by simp only; omega) (by simpa using l2))
    fun d ⟨sd, fd, ed⟩ => (spec_ok _).mpr ⟨sd, fd, a2, a1, ?_, ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := takeAhead_same _ (board { c with counts := { c.counts with stages := k } }) (strings more.deref.val)
    rw [← ed] at k1 k2 k3 k4 k5 k6 k7 k8
    simp only [board, counts, List.length_map] at k3 k4 k5 k6
    exact ⟨k1 ▸ left.1, by simp only [board, List.length_map]; omega, by simp only [board, counts]; omega, by simp only [board, counts]; omega,
      by simp only [board, counts]; omega, ⟨k7 ▸ left.2.2.2.2.2.1.1, k8 ▸ left.2.2.2.2.2.1.2⟩, k2 ▸ h0'⟩
  · rw [deref_val] at ed
    rw [(Same.eqs (c := c) (c' := { c with counts := { c.counts with stages := k } }) (same_refl c)).2.2.2.2.2.2.2.1] at ed
    rw [← ed] at h
    rcases passes with _ | _
    exacts [h, ⟨fit, h⟩]

omit X in
theorem heard_spec (W : Words64) (c : Coordinator) (answers : Messages) (hc : FitCoordinator c) (hr : Room (board c)) :
    Coordinator.heard c answers ⦃ r c' => Turns c ((board c).heard c (strings answers.val)) r c' ⦄ := by
  unfold Coordinator.heard Board.heard
  have big := usize_big
  obtain ⟨r1, r2, r3⟩ := hr
  split <;> rename_i w
  swap
  · rw [if_pos (show ¬ (board c).waits = true from w)]
    exact (spec_ok _).mpr ⟨rfl, same_refl c, hc, rfl⟩
  rw [if_neg (show ¬ ¬ (board c).waits = true from not_not.2 w)]
  step as ⟨b, hb⟩
  split <;> rename_i g
  · rw [if_pos (show Sizes _ (T _) 0 from hb.1 g)]
    exact spec_mono (go_on_spec W { c with waits := false } { hc with } ⟨show (board c).spent.length < _ by omega, show (board c).closing.length < _ by omega,
      show (board c).counts.started < _ by omega, show (board c).counts.tried < _ by omega, show (board c).counts.kits < _ by omega⟩
      fun x h => by have := r2 x h; omega) fun _ k => turns_of (d := { c with waits := false }) (same_refl c) rfl k
  · rw [if_neg (show ¬ Sizes _ (T _) 0 from mt hb.2 g)]
    exact spec_bind (close_flights_spec c hc (by simp only [board, List.length_map] at r1; omega) (by simp only [board, List.length_map] at r1; omega))
      fun d k => (spec_ok _).mpr ⟨rfl, k⟩

theorem round_spec (W : Words64) (c : Coordinator) (answers : Messages) (s) (hc : FitCoordinator c) (hr : Room (board c))
    (ha : Armed c (board c)) (h : (board c).round c (strings answers.val) = some s) :
    Coordinator.round c answers ⦃ r c' => Turns c s r c' ⦄ := by
  have big := usize_big
  unfold Coordinator.round
  simp only [core.option.Option.take]
  rcases e : c.current with _ | x
  · have h0 : (board c).current = none := by simp [board, e]
    simp only [Board.round, h0] at h
    cases h
    show Coordinator.heard { c with current := none } answers ⦃ _ ⦄
    rw [show ({ c with current := none } : Coordinator) = c by rw [← e]]
    exact heard_spec W c answers hc hr
  have ec : (board c).current = some (live x) := by simp [board, e]
  have eb : { board { c with current := none, waits := false } with current := some (live x) } = { board c with waits := false } := by simp [board, e]
  have hn : x.sent.val < 2 ^ 30 := hr.2.1 (live x) ec
  have s0 : Same c { c with current := none, waits := false } := same_refl c
  refine spec_bind (take_live_spec W _ x answers s { hc.noCurrent with } ⟨hr.1, by simp [board], hr.2.2⟩ (hc.current x e) rfl rfl (by rw [eb]; exact ha)
    (by rw [eb, s0.eqs.2.2.2.2.2.2.2.2.2, ← h]; simp only [Board.round, ec])) fun ⟨r, d, x'⟩ ⟨sd, fd, sent, of', ⟨s1, s2, s3, s4, s5, s6, cur⟩, out⟩ => ?_
  replace sd := s0.trans sd
  replace out := outcome_of s0 out
  have cl : d.closing.val.length ≤ 2 ^ 30 := by simpa [board] using s2
  rcases r with ⟨b, _ | sig⟩ | why
  · rcases b with _ | _
    · refine spec_bind (close_spec d x' fd (by omega)) fun d' ⟨⟨s', f', e'⟩, _⟩ => ?_
      rw [show s = _ from out]
      refine spec_mono (go_on_spec W d' f' ?_ (by rw [e']; simp [Board.close, cur])) fun _ k => turns_of (sd.trans s') e' k
      rw [e']; exact ⟨by simp only [Board.close]; omega, by simp [Board.close]; omega, by simp only [Board.close]; omega,
        by simp only [Board.close]; omega, by simp only [Board.close]; omega⟩
    · obtain ⟨fit, rfl⟩ := out
      refine spec_mono (go_on_spec W _ { fd with current := by rintro _ ⟨⟩; exact sd.1 ▸ sd.2.2.2.2.1 ▸ fit }
        ⟨show (board d).spent.length < _ by omega, show (board d).closing.length < _ by omega, show (board d).counts.started < _ by omega,
          show (board d).counts.tried < _ by omega, show (board d).counts.kits < _ by omega⟩
        (by rintro _ ⟨⟩; simp only [live, sent]; omega)) fun _ k => turns_of (d := { d with current := some x' }) sd rfl k
  · refine spec_bind (close_spec d x' fd (by omega)) fun d' ⟨⟨s', f', e'⟩, _⟩ => ?_
    have out : s = (.ok (.signed (bytes sig.val)), { (board d).close (live x') with message := none, told := [], lastKit := none }) := by cases b <;> exact out
    rw [out, ← e']
    exact (spec_ok _).mpr ⟨rfl, sd.trans s', { f' with }, rfl⟩
  · rw [show s = _ from out]
    exact spec_bind (refuse_spec d x' why fd (by simp only [board, List.length_map] at s6; omega) (of' ▸ names_le hc (hc.current x e).of) (by simp only [board, List.length_map] at s6; omega)) fun d' ⟨s', f', e'⟩ => (spec_ok _).mpr ⟨rfl, sd.trans s', f', e'⟩

theorem coordinates_holds : Coordinates := fun W c hc hr =>
  ⟨fun ctx M => begin_spec W c ctx M hc hr, resume_spec W c hc hr, fun answers s => round_spec W c answers s hc hr⟩

omit X in
theorem goOn_unsigned (c : Coordinator) (b : Board) (sig : Bytes) : (b.goOn c).1 ≠ .ok (.signed sig) := by
  have ope : ∀ (b : Board) M, (b.opens c M).1 ≠ .signed sig := fun b M => by unfold Board.opens; split_ifs <;> simp
  unfold Board.goOn
  split
  · simp
  · dsimp only
    generalize Board.settle c _ = u
    generalize (if u.1 = true then u else u.2.settle c) = r
    split
    · simp
    · rcases r.2.current with _ | x <;> simp [ope, Board.advance]

omit X in
theorem verified_holds : Verified := by
  intro c b b' answers sig h
  have no (d : Board) : d.goOn c ≠ (.ok (.signed sig), b') := fun e => goOn_unsigned c d sig (congrArg Prod.fst e)
  unfold Board.round at h
  split at h
  · unfold Board.heard at h
    split_ifs at h
    exacts [absurd (Option.some.inj h) (no _), (by cases h), (by cases h)]
  dsimp only at h
  generalize List.map _ (listed _) = n at h
  split at h
  · cases h
  split at h
  swap
  · split at h
    · exact absurd (Option.some.inj h) (no _)
    · cases h
  unfold Board.release at h
  dsimp only at h
  split at h
  · obtain ⟨y, -, h⟩ := Option.map_eq_some_iff.1 h
    split at h
    swap
    · cases h
    unfold Board.finish at h
    dsimp only at h
    split at h
    · rename_i e
      cases h
      obtain ⟨M, hM, e⟩ := Option.bind_eq_some_iff.1 e
      exact ⟨M, hM, by simpa using (Option.mem_filter_iff.mp e).2⟩
    · exact absurd h (no _)
  · have h := Option.some.inj h
    split at h
    · cases h
    · rename_i s _
      rcases e : openReply _ _ _ s.sums _ _ _ with _ | y <;> rw [e] at h
      · cases h
      · exact absurd h (no _)

end Refine.Serac.Proof.Coord
