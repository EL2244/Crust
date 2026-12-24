import Refine.MoulinHelped.Proof.Deposit.Products
import Refine.MoulinHelped.Proof.Sign.Long
import Refine.MoulinHelped.Proof.Task.Places
open Common Refine.Moulin MoulinHelped
/-! # The batch that the deposit leaves -/
noncomputable section
namespace Refine.Helped.Short
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority moulin_helped
open Moulin.Engine (nth)
open Refine.Helped.Sign (AttemptIs Loaded ReadyAs)
open Refine.Helped.Sign (ReadyIn)
variable {G : Setup} {role : Role} {b : sign.Batch} {H : Here G} {keep o : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq} {g : group.Group} {t : MoulinHelped.Task G}

/-- places gives the places of the signers. -/
theorem places_spec (hg : GroupIs g t) {s : Slice U8} {ls : List (Party G)} (hl : ls ⊆ t.partyList) (hn : ls.length ≤ 128) (hs : nats s.val = ls.map G.point) :
    deposit.places g s ⦃ r => nats r.val = placesOf t ls ⦄ := by
  have ln : s.val.length = ls.length := by simpa using congrArg List.length hs
  unfold deposit.places deposit.places_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = placesOf t (ls.take k)) _ _ _ _ (by simp) (by simp [placesOf, nats]) ?_ ?_
  · intro i it it' r hi e J
    replace hi : i.val < ls.length := by simpa [ln] using hi
    have lr : r.val.length ≤ 128 := by have := congrArg List.length J; simp [placesOf] at this; omega
    simp only [deposit.places_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have px : G.point ls[i.val] = x.val := by simpa [nats, ex, hi, ln] using (congrArg (·[i.val]?) hs).symm
    refine spec_bind (place_of_spec hg x) fun u hu => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, nats_append, J, List.take_succ_eq_append_getElem hi, placesOf, placesOf, List.map_append]
    simp [nats, hu.1 _ (mem_olds.1 (hl (List.getElem_mem hi))) px]
  · intro it it' r e J
    simp only [deposit.places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show s.len.val = ls.length by simpa using ln, List.take_length] at J⟩
theorem signers_places (hg : GroupIs g t) {s : Slice U8} (hs : nats s.val = (t.signers.sort (· ≤ ·)).map G.point) :
    deposit.places g s ⦃ r => nats r.val = placesOf t (t.signers.sort (· ≤ ·)) ∧ r.val.length = #t.signers ⦄ :=
  spec_mono (places_spec hg (fun _ a => mem_olds.2 (t.keepers_old ((mem_sort _).1 a))) (by simpa using Task.keepers_le hg.sound.setup hg.sound.task) hs)
    fun _ e => ⟨e, by simpa [placesOf] using congrArg List.length e⟩
theorem keepers_some (h : Loaded role b H keep p) : H.l.task.signers.Nonempty := by
  have sd : Sound H.l.task := h.ch.group.sound
  obtain ⟨S, K, T, e⟩ := h.task
  have ok := sd.task; have lt := f_lt sd.setup ok
  rw [e] at ok lt ⊢
  obtain ⟨x, hx⟩ : T.Nonempty := card_pos.1 (by
    have := ((sd.setup.2 p.key.committee).2.2.resolve_left (ok.2.1.mono ok.1).ne_empty).1
    have : #T = G.threshold p.key.committee := ok.2.2.1.2.1
    omega)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (ok.2.2.1.2.2 hx)
  exact ⟨j, mem_filter.2 ⟨hj, hx⟩⟩
/-- The field of the helpers' terms. -/
def termField (t : MoulinHelped.Task G) : MoulinHelped.Field G := .sum (t.partyList.filter (· ∉ t.signers)) [(false, 512 + 2788 * t.attempts), (true, (8 + 8 * #t.signers) * t.attempts)]
theorem field_spec {l : Link G} (hg : GroupIs b.ch.group l.task) (hn : l.task.receivers = ∅) (hc : b.attempts.val.length = l.task.attempts) (h32 : l.task.attempts ≤ 32)
    {s : Slice U8} (hs : nats s.val = (l.task.signers.sort (· ≤ ·)).map G.point) : deposit.field b s ⦃ c => FieldIs l c (termField l.task) ⦄ := by
  have sd := hg.sound; have mx := sd.max; have kl := Task.keepers_le sd.setup sd.task; have ol := sd.olds_le
  have so : partyList l.task = l.task.partyList := by rw [partyList, Task.receiverList, hn, sort_empty, List.append_nil]
  unfold deposit.field deposit.field_loop
  refine spec_bind (signers_places hg hs) fun ps ⟨hp, lp⟩ => spec_bind hg.size_spec fun n en => ?_
  rw [so] at en
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => nats r.val = placesOf l.task (l.task.partyList.filter (· ∉ l.task.signers)))
    (index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = placesOf l.task ((l.task.partyList.take k).filter (· ∉ l.task.signers))) _ _ _ _ (by simp)
      (by simp [placesOf, nats]) ?_ ?_) fun hs' eh => ?_
  · intro i it it' r hi e J
    replace hi : i.val < l.task.partyList.length := by omega
    have lr : r.val.length ≤ 128 := by
      have := congrArg List.length J; have := List.length_filter_le (fun j => decide (j ∉ l.task.signers)) (l.task.partyList.take i.val)
      simp only [placesOf, nats_length, List.length_map, List.length_take] at *; omega
    have pl : placeOf l.task l.task.partyList[i.val] = i.val := by simpa only [so] using sd.placeOf_at (p := i.val) (so ▸ hi)
    have mem : i.val ∈ nats ps.deref.val ↔ l.task.partyList[i.val] ∈ l.task.signers := by
      rw [deref_val, hp, ← mem_sort (· ≤ ·), ← placeOf_mem (t := l.task) (j := l.task.partyList[i.val]) (by rw [so]; exact List.getElem_mem hi), pl]
    simp only [deposit.field_loop.body, e, bind_tc_ok]
    refine spec_bind (has_spec _ _) fun c hc => ?_
    rw [List.take_succ_eq_append_getElem hi, List.filter_append]
    split <;> rename_i u
    · exact (spec_ok _).2 ⟨_, rfl, by simpa [mem.1 (hc.1 u)] using J⟩
    · step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      rw [er, nats_append, J]; simp [placesOf, nats, pl, mt (fun a => hc.2 (mem.2 a)) u]
  · intro it it' r e J
    simp only [deposit.field_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [en, List.take_length] at J⟩
  simp only [term_eq, gram_eq, bind_tc_ok, Std.lift]
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  refine spec_bind (values_spec i4) fun v hv => ?_
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  have : i7.val * b.attempts.len.val ≤ 1032 * 32 := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨i8, e8⟩
  refine spec_bind (values_q_spec i8) fun w hw => plain_spec hg rfl rfl (by rw [deref_val]; exact eh) fun j _ => shapes_form.2 ?_
  rw [show 512 + 2788 * l.task.attempts = i4.val by scalar_tac, show (8 + 8 * #l.task.signers) * l.task.attempts = i8.val by rw [e8, e7, e6, ← hc, ← lp]; simp]
  exact .cons hv (.cons hw .nil)
/-- The guards are cut by attempt from the shares and the term. -/
theorem guard_at_spec {random term : alloc.vec.Vec U64 × alloc.vec.Vec U32} (mx : Usize.max = 2 ^ 64 - 1) (h32 : t.attempts ≤ 32) (kl : #t.signers ≤ 128)
    (hr : Both random t.macCount (o .macKeys)) (ht : Both term (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts) (o .part)) {w i : Usize}
    (hw : w.val = 8 + 8 * #t.signers) (hi : i.val < t.attempts) (hc : b.attempts.val.length = t.attempts) :
    deposit.guard_at b random term w i ⦃ r => (b.attempts.val[i.val]'(hc ▸ hi)).isSome → ∃ g, r = some g ∧ GuardIs t o i g ⦄ := by
  obtain ⟨x, y⟩ := random; obtain ⟨u, v⟩ := term
  obtain ⟨X, Y⟩ := hr; obtain ⟨U, V⟩ := ht
  simp only [Task.macCount, ← hw] at X Y U V
  have m1 : w.val * (i.val + 1) ≤ w.val * t.attempts := Nat.mul_le_mul_left _ hi
  have m2 : w.val * t.attempts ≤ 1032 * 32 := Nat.mul_le_mul (by omega) h32
  have m3 : w.val * (i.val + 1) = w.val * i.val + w.val := Nat.mul_succ ..
  unfold deposit.guard_at
  step as ⟨a, ea⟩
  split <;> rename_i c
  · exact (spec_ok _).2 fun z => by subst ea; simp only [core.option.Option.is_none, Option.isNone_iff_eq_none] at c; simp [c] at z
  simp only [guard_eq, term_eq, gram_eq, Steer.LEN_K_eq, secret_deref, secret_new, bind_tc_ok]
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  refine spec_bind (vec_range X i3 i7 (k := 1284) (by omega) (by omega)) fun s2 h2 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v1 a1 => ?_
  step as ⟨i8, e8⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  rw [e11] at e12
  step as ⟨i14, e14⟩
  refine spec_bind (vec_range Y i10 i14 (k := w.val) (by omega) (by omega)) fun s3 h3 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v3 a3 => ?_
  step as ⟨i16, e16⟩
  step as ⟨i18, e18⟩
  step as ⟨i19, e19⟩
  step as ⟨i21, e21⟩
  step as ⟨i23, e23⟩
  refine spec_bind (vec_range U i18 i23 (k := 2788) (by omega) (by omega)) fun s6 h6 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v5 a5 => ?_
  step as ⟨i24, e24⟩
  step as ⟨i25, e25⟩
  step as ⟨i26, e26⟩
  rw [e25] at e26
  refine spec_bind (vec_range V i24 i26 (k := w.val) (by omega) (by omega)) fun s7 h7 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v7 a7 => ?_
  exact (spec_ok _).2 fun _ => ⟨_, rfl, ⟨a1 ▸ h2.congr fun k _ => by rw [e3, e2]; rfl, hw ▸ a3 ▸ h3.congr fun k _ => by rw [e10, e8, hw]; rfl⟩,
    ⟨a5 ▸ h6.congr fun k _ => by rw [e18, e16]; rfl, hw ▸ a7 ▸ h7.congr fun k _ => by rw [e24, hw]; rfl⟩⟩
/-- of keeps the batch, and cuts the shares o into keys, products and guards. -/
theorem of_spec (h : ReadyAs role pub b H keep p) {signers : alloc.vec.Vec Usize} (hs : signers.val.length = #H.l.task.signers)
    {random term : alloc.vec.Vec U64 × alloc.vec.Vec U32} (hr : Both random H.l.task.macCount (o .macKeys))
    (ht : Both term (512 + 2788 * H.l.task.attempts, (8 + 8 * #H.l.task.signers) * H.l.task.attempts) (o .part))
    (hx : role = .live → alloc.vec.Vec.val b.extra.1 = [] ∧ alloc.vec.Vec.val b.extra.2 = []) :
    deposit.Ready.of b signers random term ⦃ r => r.batch = b ∧ r.signers = signers ∧ ReadyIn role pub (GuardIs H.l.task o) r H keep p ∧ r.guards.val ≠ [] ∧
      Both r.keys (4, 1536) (o .macKeys) ∧ Tags.Holds fpLaws r.gram.val 512 fun k => (o .part k).1 ⦄ := by
  have sd : Sound H.l.task := h.ch.group.sound
  have mx := sd.max; have h32 := h.toLoaded.plain.2.2.1; have h0 := h.toLoaded.plain.2.2.2.1; have kl := Task.keepers_le sd.setup sd.task; have hc := h.count
  unfold deposit.Ready.of deposit.guards_of deposit.guards_of_loop
  step as ⟨i1, e1⟩
  step as ⟨w, ew⟩
  have hw : w.val = 8 + 8 * #H.l.task.signers := by scalar_tac
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec (Option deposit.Guard) => r.val.length = H.l.task.attempts ∧
      ∀ τ, p.image τ ≠ none → ∃ g, r.val[τ]? = some (some g) ∧ GuardIs H.l.task o τ g)
    (index_loop _ (fun k (r : alloc.vec.Vec (Option deposit.Guard)) => r.val.length = k ∧
      ∀ τ < k, p.image τ ≠ none → ∃ g, r.val[τ]? = some (some g) ∧ GuardIs H.l.task o τ g) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_) fun gs ⟨g1, g2⟩ => ?_
  · rintro i it it' r hi e ⟨j1, j2⟩
    replace hi : i.val < H.l.task.attempts := by simpa [hc] using hi
    simp only [deposit.guards_of_loop.body, e, bind_tc_ok]
    refine spec_bind (guard_at_spec (b := b) mx h32 kl hr ht hw hi hc) fun z hz => ?_
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, j1], fun τ u w => ?_⟩
    rw [er]
    by_cases c : τ = i.val
    · obtain ⟨g, rfl, hg⟩ := hz (by subst c; exact ((h.left _).1 w).2)
      exact ⟨g, by simp [c, ← j1], c ▸ hg⟩
    · rw [List.getElem?_append_left (by omega)]; exact j2 τ (by omega) w
  · rintro it it' r e ⟨j1, j2⟩
    simp only [deposit.guards_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hc] using j1, fun τ w => j2 τ (by simpa using (h.low w).1) w⟩
  obtain ⟨x, y⟩ := random; obtain ⟨u, v⟩ := term
  simp only [secret_deref, secret_new, bind_tc_ok, Steer.LEN_K_eq, gram_eq]
  refine spec_bind (vec_to hr.1 4#usize (by simp [Task.macCount])) fun s2 h2 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v1 a1 => ?_
  refine spec_bind (vec_to hr.2 1536#usize (by simp [Task.macCount])) fun s3 h3 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v3 a3 => ?_
  refine spec_bind (vec_to ht.1 512#usize (by simp)) fun s5 h5 => spec_bind (to_vec' _ (fun _ => rfl) _) fun v5 a5 => (spec_ok _).2 ?_
  exact ⟨rfl, rfl, ⟨h, rfl, .inr ⟨g1, g2⟩, hx⟩, fun e => h0 (by rw [← g1]; exact List.length_eq_zero_iff.2 e), ⟨a1 ▸ h2, a3 ▸ h3⟩, a5 ▸ h5⟩
/-- The names in a task of seven parts or more. -/
theorem named_spec {c : committee.Task} (h : 6 < c.parts.val.length) : moulin_helped.committee.named c ⦃ r =>
    bytes r.1.val = (owned c.parts.val).getD 3 [] ∧ bytes r.2.val = (owned c.parts.val).getD 5 [] ⦄ := by
  unfold moulin_helped.committee.named
  step as ⟨v, hv⟩
  rw [vec_clone, bind_tc_ok]
  step as ⟨u, hu⟩
  rw [vec_clone, bind_tc_ok, spec_ok, hv, hu]
  simp [owned, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 3 < c.parts.val.length by omega), List.getElem?_eq_getElem (show 5 < c.parts.val.length by omega)]
/-- The coordinator's batch holds the sum of the helpers' terms, and zeros for the random values. -/
theorem collected_spec (h : ReadyAs .follower pub b H keep p) (set : Slice U8) {s : Slice U8} {named} (hs : nats s.val = (H.l.task.signers.sort (· ≤ ·)).map G.point)
    {sums : alloc.vec.Vec U64 × alloc.vec.Vec U32} {terms : MoulinMajority.Vals} (ht : Both sums (512 + 2788 * H.l.task.attempts, (8 + 8 * #H.l.task.signers) * H.l.task.attempts) terms) :
    deposit.Ready.collected b set s named sums ⦃ r => let o : OutputShares := Function.update 0 .part terms
      r.batch = b ∧ ReadyIn .follower pub (GuardIs H.l.task o) r H keep p ∧ r.guards.val ≠ [] ∧ Signer .follower r H keep o p ∧ r.set.val = set.val ⦄ := by
  have sd : Sound H.l.task := h.ch.group.sound
  have mx := sd.max; have h32 := h.toLoaded.plain.2.2.1; have kl := Task.keepers_le sd.setup sd.task; have hc := h.count
  have ls : s.val.length = #H.l.task.signers := by simpa using congrArg List.length hs
  unfold deposit.Ready.collected deposit.guard_counts
  simp only [guard_eq, Steer.LEN_K_eq, bind_tc_ok, LawfulMonad.bind_assoc, secret_new]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have : i4.val * b.attempts.len.val ≤ 1032 * 32 := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  refine spec_bind (signers_places h.ch.group hs) fun ps ⟨hp, lp⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨ev, _⟩ => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun w ⟨ew, _⟩ => ?_
  refine spec_bind (of_spec (o := Function.update 0 .part terms) h lp ⟨?_, ?_⟩ (by rwa [Function.update_self]) nofun) fun r ⟨a1, a2, a3, a4, a5, a6⟩ =>
    spec_bind (to_vec_spec set) fun z ez => (spec_ok _).2 ⟨a1, ⟨a3.batch, a3.live, a3.guards, a3.extra⟩, a4,
      ⟨a1 ▸ h.toLoaded, a2 ▸ hp, keepers_some h.toLoaded, .inl rfl, fun x c => by simp [Function.update_of_ne c, weightAs], a5, a6, a3.live⟩, ez⟩
  · rw [show H.l.task.macCount.1 = x.val by simp [Task.macCount, ex, Array.make, e2, e1, hc], Function.update_of_ne (show Output.macKeys ≠ Output.part from nofun)]; exact ev ▸ holds_zero zero_p _
  · rw [show H.l.task.macCount.2 = y.val by simp [Task.macCount, ey, Array.make, e7, e5, e4, e3, hc, ls], Function.update_of_ne (show Output.macKeys ≠ Output.part from nofun)]; exact ew ▸ holds_zero zero_q _
end Refine.Helped.Short
