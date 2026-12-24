import Refine.FrazilLarge.Proof.Coordinator.Starts
import Refine.FrazilLarge.Proof.View.Pick
/-! # Number, Next and the step after a round -/
noncomputable section
namespace Refine.FrazilLarge.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open frazil_large.key (Group)
open frazil_large.coordinator (Coordinator)
open large_engine.relay (Relay)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes)
open Refine.LargeEngine.Proof (bang nats_getD!)
open Refine.LargeEngine.Proof.Gauss (sget vget vput aget aput bang_set bang_replicate)
open View (vat vlend)
variable {c : Coordinator}

/-- A loop that ends with its state. -/
theorem state_loop {σ : Type} (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : ℕ → σ → Prop) (n : Usize) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → I i.val x → body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ I (i.val + 1) y ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) : loop body (⟨0#usize, n⟩, s) ⦃ I n.val ⦄ :=
  index_loop body I _ _ _ s (by simp) h0 hs fun it it' x e h => by rw [hd it it' x e]; exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem sized_spec (c : Coordinator) (m : Messages) (len less : Usize) (h : less.val ≤ len.val) : Coordinator.sized c m len less ⦃ r =>
    r = if Sizes c.group.profile (owned m.val) len.val less.val then .Ok () else .Err .Malformed ⦄ := by
  unfold Coordinator.sized Coordinator.sized_loop
  refine spec_bind (all_loop _ (fun j => (owned m.val)[j]!.length = len.val - if j ≤ c.group.profile.terms.f.val then less.val else 0) _ _ _
    (by simp) ?_ ?_) fun g hg => ?_
  · intro j it it' x _ hj e
    have hj : j.val < m.val.length := by simpa using hj
    simp only [Coordinator.sized_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at m j hj]
    refine spec_bind (Pₘ := fun u => u.val = if j.val ≤ c.group.profile.terms.f.val then less.val else 0) ?_ fun u hu => ?_
    · split <;> rename_i k <;> rw [UScalar.le_equiv] at k <;> simp [k]
    have : u.val ≤ len.val := by split at hu <;> omega
    step as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [owned_at hj, ← hu, ← hz]; simp [UScalar.eq_equiv]⟩
  · intro it it' x e
    simp [Coordinator.sized_loop.body, e]
  · have : g = true ↔ Sizes c.group.profile (owned m.val) len.val less.val := by rw [hg, Sizes]; simp [UScalar.eq_equiv]
    split <;> rename_i k
    · rw [if_pos (this.1 k), spec_ok]
    · rw [if_neg (mt this.2 k), spec_ok]
theorem Sizes.at {p : Profile} {m : Messages} {len less : ℕ} (h : Sizes p (owned m.val) len less) : m.val.length = p.t.val ∧
    ∀ j (hj : j < m.val.length), m.val[j].val.length = len - if j ≤ p.terms.f.val then less else 0 :=
  ⟨by simpa using h.1, fun j hj => by simpa [owned_at hj] using h.2 j (by simpa using hj)⟩
theorem Sizes.all {p : Profile} {m : Messages} {len less : ℕ} (h : Sizes p (owned m.val) len less) : ∀ x ∈ m.val, len - less ≤ x.val.length := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := h.at.2 j hj
  split at this <;> omega

/-- What the end of a list reads of it. -/
def Alike (f : Live) (r : coordinator.Run) : Prop := (live r).coin = f.coin ∧ (live r).positions = f.positions ∧ (live r).opened = f.opened
/-- A step of the code gives what the step of the text gives. -/
def Stepped (k : Profile) (f : Live) (x : Except Abort (Option (List Bytes × Live)))
    (y : core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec U8))) Abort) (r : coordinator.Run) : Prop := match x with
  | .ok (some z) => ∃ out, y = .Ok (some out) ∧ owned out.val = z.1 ∧ live r = z.2 ∧ FitLive k z.2
  | .ok none => y = .Ok none ∧ Alike f r
  | .error e => y = .Err e ∧ Alike f r
/-- The move after a step. -/
def goes (g : Group) (b : Board) (f : Live) : Except Abort (Option (List Bytes × Live)) → Move Next
  | .ok (some z) => (.ok (.step z.1), { b with run := some z.2 })
  | .ok none => (b.ends g f none).resume g
  | .error e => (.error e, b.ends g f none)
theorem go_on_spec [Fact Words64] (h : FitDesk c) (hr : c.run = none) (ht : c.task.isSome) (f : Live) (room : Room { board c with run := some f })
    (fit : f.positions.length ≤ 16 ∧ ∀ x ∈ f.positions, FitKept c.group.profile x.2.1) (x y r) (st : Stepped c.group.profile f x y r) :
    Coordinator.go_on c r y ⦃ Gave next c (goes c.group (board c) f x) ⦄ := by
  have close (a : Alike f r) : Coordinator.abandon { c with run := some r } ⦃ c' => Went c c' ((board c).ends c.group f none) ⦄ := by
    have : ({ c with run := none } : Coordinator) = c := by rw [← hr]
    simp only [Coordinator.abandon, core.option.Option.take, uncurry_apply_pair, this]
    rw [← ends_congr _ _ _ a.1 a.2.1 a.2.2]
    exact end_spec h hr r none { room with } (by rw [← live_length, a.2.1]; exact fit.1) (a.2.1 ▸ fit.2) nofun
  unfold Coordinator.go_on
  rcases x with e | _ | z
  · obtain ⟨rfl, a⟩ := st
    refine spec_bind (close a) fun c' h' => ?_
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, h'.1⟩
  · obtain ⟨rfl, a⟩ := st
    refine spec_bind (close a) fun c' h' => ?_
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [goes, ← h'.1.board, ← h'.1.group]
    exact spec_mono (resume_spec h'.1.1 h'.room) fun _ k => Gave.after h'.1 k
  · obtain ⟨out, rfl, e1, e2, e3⟩ := st
    refine (spec_ok _).2 ⟨congrArg Next.step e1, ⟨h.fixed, { h.fit with run := ?_ }⟩, by rw [goes, ← e2]; rfl, rfl, rfl, rfl, rfl⟩
    rintro _ ⟨⟩
    exact ⟨by simpa [board] using ht, e2 ▸ e3⟩

theorem taken_of {r : view.Picked} {y : Frazil.Chosen} (h : IsChosen r y) : taken r = takenOf y := by
  obtain ⟨h1, ⟨h2, h3, h4, h5, h6⟩, -⟩ := h
  exact congr (congr (congr (congr (congr (congrArg Taken.mk h1) h2) h3) h4) h5) h6
theorem prefix_some {α β : Type} {f : β → α → Option β} {l : List α} {a z : β} (h : l.foldlM f a = some z) (k : ℕ) :
    ∃ y, (l.take k).foldlM f a = some y := by
  rw [← List.take_append_drop k l, List.foldlM_append] at h
  exact (Option.bind_eq_some_iff.1 h).imp fun _ h => h.1
theorem sized_w {k : Profile} {x : coordinator.Kept} (h : FitKept k (held x)) : Sized 1536 (2 ^ 14) x.w.val ∧ Sized 1280 q x.e.val :=
  ⟨⟨by simpa [held] using h.2.1.1, fun y hy => h.2.1.2 _ (List.mem_map_of_mem hy)⟩,
    by simpa [held] using h.1.1, fun y hy => h.1.2 _ (List.mem_map_of_mem hy)⟩
theorem position_at (r : coordinator.Run) {i : ℕ} (h : i < r.positions.val.length) : (live r).positions[i]'(live_length r ▸ h) =
    (ident r.positions.val[i].1, held r.positions.val[i].2.1, ident r.positions.val[i].2.2) := by simp [live]
theorem one_part (s : Slice U8) : joined (Array.make 1#usize [s]).to_slice = bytes s.val := by simp [joined, parts, Array.make]
variable [X : frazil.Ext]
theorem number_spec (hX : Real X) (h : FitDesk c) (r : coordinator.Run) (fit : FitLive c.group.profile (live r)) (h0 : r.asked.val = 0)
    (h1 : r.picks.val = []) (μ : Digest) (m : Messages) (x) (hx : (Board.number c.group (bytes μ.val) (live r) (owned m.val)).run = some x) :
    Coordinator.number c r μ m ⦃ y r' => Stepped c.group.profile (live r) x y r' ⦄ := by
  have big := usize_big
  have l16 : r.positions.val.length ≤ 16 := live_length r ▸ fit.positions.2.1
  unfold Coordinator.number
  refine spec_bind (sized_spec c m _ _ (by simp)) ?_
  rintro _ rfl
  simp only [Board.number, need, UScalar.ofNatCore_val_eq] at hx ⊢
  split <;> rename_i sz
  swap
  · rw [if_neg sz] at hx
    cases hx
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, rfl⟩
  rw [if_pos sz] at hx
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (Sums.xor_spec m _ _ sz.all) fun κ ⟨hκ, lκ⟩ => ?_
  have hκ : bytes κ.val = xorAt (owned m.val) 0 32 := hκ
  rw [← hκ] at hx
  generalize hs : (fun (l : Option (List Taken)) (x : (Ident × Held × Ident) × ℕ) => l.elim (some none) fun l =>
    (pickAt c.group (bytes μ.val) (bytes κ.val) (live r).d x.2 x.1.2.1.w).map (·.map fun y => l ++ [takenOf y])) = pass at hx
  rcases ef : (live r).positions.zipIdx.foldlM pass (some []) with _ | found <;> rw [ef] at hx
  · cases hx
  obtain rfl := Option.some.inj hx
  unfold Coordinator.number_loop
  refine spec_bind (index_loop _ (fun k (s : coordinator.Run × Bool) => s.1 = { r with picks := s.1.picks } ∧ ∃ acc,
      ((live r).positions.zipIdx.take k).foldlM pass (some []) = some acc ∧ s.2 = acc.isSome ∧
      ∀ l ∈ acc, s.1.picks.val.map taken = l ∧ l.length = k ∧ ∀ y ∈ l, y.Fit)
    (fun s => s.1 = { r with picks := s.1.picks } ∧ s.2 = found.isSome ∧
      ∀ l ∈ found, s.1.picks.val.map taken = l ∧ l.length = r.positions.val.length ∧ ∀ y ∈ l, y.Fit) _ _ _ (by simp)
    ⟨rfl, some [], rfl, rfl, by simp [h1]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, g⟩ hi e ⟨k1, acc, k2, rfl, k4⟩
    dsimp only at k1 k4
    have hi : i.val < r.positions.val.length := by simpa using hi
    obtain ⟨acc', e'⟩ := prefix_some ef (i.val + 1)
    have e'' := e'
    rw [take_succ _ (by simpa [live_length] using hi), List.foldlM_append, k2, List.getElem_zipIdx, position_at r hi, ← hs] at e''
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Option.pure_def, Option.bind_fun_some, Nat.zero_add] at e''
    simp only [Coordinator.number_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    cases acc with
    | none => cases e''; exact (spec_ok _).2 ⟨_, rfl, k1, none, e', rfl, nofun⟩
    | some l =>
      obtain ⟨p1, p2, p3⟩ := k4 l rfl
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e''
      have kept := fit.positions.2.2 _ (List.getElem_mem (live_length r ▸ hi))
      rw [position_at r hi] at kept
      rw [k1]
      simp only [Option.isSome_some, if_true, Coordinator.pick, index_eq _ _ hi, bind_tc_ok, unpair, bind_assoc]
      refine spec_bind (View.picked_spec hX _ h.fixed.1 _ μ r.d κ.deref i _ y h.fixed.2.2.1 (by rw [deref_val]; exact (sized_w kept).1)
        (by rw [deref_val, deref_val]; exact hy)) fun o ho => ?_
      cases ho with
      | none => simp only [bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, rfl, none, e', rfl, nofun⟩
      | some ho =>
        rename_i u y
        obtain ⟨w, ew, hw⟩ := push_eq s.picks u (by have := congrArg List.length p1; simp at this; omega)
        simp only [ew, bind_tc_ok, uncurry_apply_pair]
        refine (spec_ok _).2 ⟨_, rfl, rfl, _, e', rfl, ?_⟩
        rintro _ ⟨⟩
        refine ⟨by simp [hw, p1, taken_of ho], by simp [p2], fun z hz => ?_⟩
        rcases List.mem_append.1 hz with hz | hz
        exacts [p3 z hz, ⟨y, List.mem_singleton.1 hz, ho.2.2⟩]
  · rintro it it' ⟨s, g⟩ e ⟨k1, acc, k2, k3, k4⟩
    simp only [Coordinator.number_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [live_length]), ef] at k2
    cases k2
    exact (spec_ok _).2 ⟨_, rfl, k1, k3, by simpa using k4⟩
  rintro ⟨s, g⟩ ⟨k1, rfl, k3⟩
  dsimp only at k1 k3
  cases found with
  | none => exact (spec_ok _).2 ⟨rfl, by rw [k1]; exact ⟨rfl, rfl, rfl⟩⟩
  | some l =>
    obtain ⟨p1, p2, p3⟩ := k3 l rfl
    simp only [uncurry_apply_pair, Option.isSome_some, if_true, lift, bind_tc_ok]
    refine spec_bind (View.number_any _ _ _ hX.words (by have := congrArg List.length p1; simp at this ⊢; omega)) fun d hd => ?_
    refine spec_bind (Sums.entry_spec _ _ _ hX.words (by simp [one_part, lκ])) fun v hv => spec_bind (copies _ _) fun out ho => ?_
    have steps := fit.steps
    rw [if_pos (by exact h0)] at steps
    refine (spec_ok _).2 ⟨out, rfl, ?_, ?_, fit.positions, ⟨.inr (p2.trans (live_length r).symm), p3⟩, by rw [if_pos (by exact h0)]; exact steps⟩
    · rw [k1] at hv
      simp [owned, ho, hv, one_part, view.NUMBER, live]
    · rw [k1] at hd ⊢
      simp only [live, hd, deref_val, ← p1, List.flatMap_map]; rfl
omit X in
theorem next_spec (W : Words64) (c : Coordinator) (r : coordinator.Run) (h1 : r.opened.val ≤ r.positions.val.length) (h16 : r.positions.val.length ≤ 16) :
    Coordinator.impl.next c r ⦃ y r' => let asked := min (board c).schedule.2 ((live r).positions.length - (live r).opened)
      live r' = { live r with asked, d := releaseDigest (live r).d asked [] } ∧ y.map (owned ·.val) =
        if asked = 0 then none else some (List.replicate c.group.profile.t.val (entry 3 (live r).coin (le 1 asked))) ⦄ := by
  simp only [Coordinator.impl.next, unpair, lift, bind_tc_ok]
  step as ⟨a, ha⟩
  refine spec_bind (min_spec _ _) fun n hn => spec_bind (View.release_spec _ _ _) fun d hd => ?_
  have hn : n.val = min (board c).schedule.2 ((live r).positions.length - (live r).opened) := by rw [hn, ha, live_length]; rfl
  have cast : (UScalar.cast .U8 n).val = n.val := by rw [live_length] at hn; scalar_tac
  have e : joined (Array.make 1#usize [(Array.make 1#usize [UScalar.cast .U8 n]).to_slice]).to_slice = le 1 n.val := by
    rw [one_part, ← cast, ← one_byte]; simp [Array.make]
  refine spec_bind (Sums.entry_spec _ _ _ W (by simp [e])) fun v hv => ?_
  have el : live { r with d := d, asked := n } = { live r with asked := n.val, d := releaseDigest (live r).d n.val [] } := by
    simp only [live, hd, no_parts]; rfl
  rw [← hn]
  split <;> rename_i k
  · refine spec_bind (copies _ _) fun out ho => (spec_ok _).2 ⟨el, ?_⟩
    rw [if_neg (by scalar_tac)]
    simp [owned, ho, hv, e, view.NEXT, live]
  · exact (spec_ok _).2 ⟨el, by rw [if_pos (by scalar_tac)]; rfl⟩

end Refine.FrazilLarge.Desk
