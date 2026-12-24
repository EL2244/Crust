import Refine.FrazilRobust.Proof.Party.Begin
/-! # The memory fits after each step -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.ahead (Ahead)
variable {aes : Cipher} {M N : Memory}

theorem went_facts {b v : Bench} (f : FitBench b) (w : Went b v) : (names v.shelf).Nodup ∧ Stays (fun _ => True) (fun _ => True) b.shelf v.shelf ∧
    (∀ y : Ident, y.1.length = 64 → y.1.take 8 ∈ names b.shelf → Wanes b.shelf v.shelf y ∧
      (¬ (Running b.work ∧ y.1 = bytes b.work.digest.val) → b.shelf.attemptMark y = none → v.shelf.attemptMark y = none)) ∧
    (Running v.work → Running b.work ∧ v.work.digest = b.work.digest ∨
      (bytes v.work.digest.val).take 8 ∉ names b.shelf ∧ (bytes v.work.digest.val).take 8 ∈ names v.shelf) := by
  have u : (names b.shelf).Nodup := f.shelf.2.2.1
  rcases w with ⟨a, c, d⟩ | ⟨h, a, c, d⟩ | ⟨⟨r, O, a⟩, c, i, g, d, e, k⟩
  · rw [a]; exact ⟨u, .refl _, fun y _ _ => ⟨.refl _ y, fun _ => id⟩, fun q => .inl ⟨d q, c⟩⟩
  · have new : (bytes h.digest.val).take 8 ∉ names b.shelf := fun q => by
      obtain ⟨z, hz, e⟩ := List.mem_map.1 q
      exact absurd (by simpa using e ▸ List.take_prefix 8 _) (List.findIdx?_eq_none_iff.1 d z hz ▸ Bool.false_ne_true)
    have old (y : Ident) (hy : y.1.length = 64) (q : (b.shelf.held y.1).isSome ∨ y.1.take 8 ∈ names b.shelf) : v.shelf.held y.1 = b.shelf.held y.1 := by
      rw [a, held_append]
      rcases e : b.shelf.held y.1 with _ | z
      · rw [Option.none_or, held_none (by omega)]
        simp only [names, List.map_singleton, List.mem_singleton]
        exact fun z => new (z ▸ q.resolve_left (by simp [e]))
      · rfl
    refine ⟨by simpa [a, names, List.nodup_append_comm] using ⟨by simpa [names] using new, u⟩, fun y hy => ⟨fun _ q => ?_, fun _ k q => ?_⟩, fun y hy q => ?_,
      fun _ => .inr ⟨c ▸ new, by simp [a, names, c]⟩⟩
    · rw [attemptMark_eq] at q ⊢; rwa [old y hy (.inl (Option.isSome_of_isSome_bind (by rw [q]; rfl)))]
    · rw [kitMark_eq] at q ⊢; rwa [old y hy (.inl (Option.isSome_of_isSome_bind (by rw [q]; rfl)))]
    · simp only [Wanes, attemptMark_eq, kitMark_eq, Shelf.FreeCoin, old y hy (.inr q)]
      exact ⟨⟨id, .inl, id⟩, fun _ => id⟩
  · have key (y : Ident) (hy : y.1.length = 64) : v.shelf.kitMark y = b.shelf.kitMark y ∧ (v.shelf.FreeCoin y ↔ b.shelf.FreeCoin y) ∧
        (y.1 ≠ bytes b.work.digest.val → v.shelf.attemptMark y = b.shelf.attemptMark y) := by
      simp only [attemptMark_eq, kitMark_eq, Shelf.FreeCoin, e, held_modify fun h => (k h).1]
      split <;> rename_i q
      · refine ⟨?_, ?_, fun n => absurd (batch_eq q d hy (by simp)) n⟩ <;> cases b.shelf.held y.1 <;> simp [kMark, k]
      · simp
    have s := f.stage
    rw [a] at s
    refine ⟨by rwa [e, names_congr (digests_modify (fun h => (k h).1) ..)], fun y hy => ⟨fun _ q => ?_, fun _ _ => (key y hy).1.trans⟩, fun y hy _ =>
      ⟨⟨(key y hy).2.1.1, fun q => .inl ((key y hy).1.trans q), (key y hy).1.trans⟩, fun n => ((key y hy).2.2 fun z => n ⟨⟨r, O, a⟩, z⟩).trans⟩, (absurd · c)⟩
    refine ((key y hy).2.2 fun z => ?_).trans q
    rw [attemptMark_eq, z] at q
    obtain ⟨h, eh, q⟩ := Option.bind_eq_some_iff.1 q
    obtain ⟨w, ew, -⟩ := Option.map_eq_some_iff.1 q
    cases s.2.2.2.1 h eh _ (Frazil.Proof.Lists.join_some ew).2
/-- The batch in work moves on. -/
theorem Loose.bench (h : Loose M) {b : Bench} (f : FitBench b) (hh : b.holder = { M.holder with signer := b.holder.signer, crew := b.holder.crew })
    (s : Stays (fun _ => True) (fun _ => True) M.shelf b.shelf) : Loose { M with work := some b.work, holder := b.holder, shelf := b.shelf } := by
  have g := h.signer b.holder.signer b.holder.crew
  rw [← hh] at g
  exact ⟨⟨g.holder.1, f.shelf⟩, fun A e => by cases e; exact f, ⟨h.lists.1, fun o ho => ⟨(h.lists.2 o ho).1, fun c =>
    ⟨((g.lists.2 o ho).2 c).1, h.owns s ho c fun _ _ => ⟨trivial, trivial⟩⟩⟩⟩, h.apart⟩
theorem Loose.committed (h : Loose M) {o} (e : o ∈ M.lists) (ho : ¬ o.held) : Committed M.shelf o :=
  fun _ hx => by simp [(Owns.listed ((h.lists.2 o e).2 ho).2 hx).1]

variable [X : Ext]
theorem stepped_stays {b t : Bench} (f : FitBench b) {v r} (e : (stepped aes v).run b = .ok (r, t)) : Stays (fun _ => True) (fun _ => True) b.shelf t.shelf := by
  obtain ⟨w, a, c⟩ := stepped_ends b _ _ e
  obtain ⟨u, s, -⟩ := went_facts f a
  have := still_ended w u
  rcases c with rfl | rfl | rfl
  exacts [s, s.trans this.2.2, (s.trans this.2.2).trans (still_ended _ (this.1.nodup u)).2.2]
omit X in
theorem takes_facts {b t : Bench} (u : (names b.shelf).Nodup) {v r} (e : (takes v).run b = .ok (r, t)) :
    (names t.shelf).Sublist (names b.shelf) ∧ Fades b.shelf t.shelf ∧ Stays (fun _ => True) (fun _ => True) b.shelf t.shelf := by
  rcases takes_ends b _ _ e with rfl | rfl
  · exact ⟨.refl _, .refl _, .refl _⟩
  · obtain ⟨a, c, d⟩ := fades_taking b v
    have := still_ended _ (a ▸ u)
    exact ⟨a ▸ this.1.1, c.trans this.2.1, d.trans this.2.2⟩
theorem Loose.step (h : Loose M) {i o c reply y} (e : M.lists[i]? = some o) (ho : ¬ o.held) (s : o.step aes M.holder M.shelf c reply = some (.ok y)) :
    Loose { M with lists := M.lists.set i y.2.1, shelf := y.2.2 } ∧ FitList M.holder.share.group M.holder.keys.me.val y.2.1 ∧ Fades M.shelf y.2.2 := by
  obtain ⟨⟨-, f⟩, q⟩ := h.lists.2 o (List.mem_of_getElem? e)
  obtain ⟨k1, k2, -, -, -, k3, -⟩ := Lists.keeps aes _ _ o c reply y (q ho).1 ho s
  simp only [Prod.mk.injEq] at k1
  have sub : ((o.positions.drop o.picks.length).take c).Sublist o.positions := (List.take_sublist ..).trans (List.drop_sublist ..)
  obtain ⟨a1, a2, a3, -⟩ := marked_facts _ (fun x hx => f x (sub.subset hx)) M.shelf
  have fit := (Lists.step_fit h.holder.1 (q ho).1 ho s).1
  exact ⟨h.set e ⟨k1.1, k1.2.1, (absurd · ho)⟩ (k3 ▸ a1) (k3 ▸ a2.mono (fun _ _ => trivial) fun _ n z => n.elim ho fun n => n ((sub.map _).subset z))
    fun _ => ⟨fit, k3 ▸ owns_marked (q ho).2 f k1.2.1 k2⟩, fit, k3 ▸ a3⟩

theorem close_fit (h : FitMemory M) (i : ℕ) (keep : Option ℕ) : FitMemory (M.close i keep) :=
  fit_iff.2 ⟨(fit_iff.1 h).1.close i keep, (fit_iff.1 h).2.close i keep⟩
theorem spend_fit (h : FitMemory M) (short : Ident) (kind : ℕ) (_hs : short.1.length = 8) (hk : kind < 4) : FitMemory (M.spend short kind) :=
  spend_ind hk FitMemory (fun _ q => (fit_iff.1 q).1) (fun _ i q => close_fit q i none) (fun _ _ q l _ _ => fit_iff.2 ⟨l, (fit_iff.1 q).2⟩) h
theorem abandon_fit (h : FitMemory M) : FitMemory M.abandon := fit_iff.2 ⟨(fit_iff.1 h).1.abandon, (fit_iff.1 h).2⟩
theorem withdraw_fit (h : FitMemory M) (n : ℕ) : FitMemory (M.withdraw n) :=
  (withdraw_ind n FitMemory (fun _ i q => close_fit q i none) (fun _ _ q => ⟨q.holder, q.work, q.lists, q.apart⟩) h).1
theorem sub_fit (h : FitMemory M) {L} (s : L.Sublist M.lists) : FitMemory { M with lists := L } :=
  fit_iff.2 ⟨(fit_iff.1 h).1.sub s, fun o ho => (fit_iff.1 h).2 o (s.subset ho)⟩
theorem forget_fit (h : FitMemory M) (n : ℕ) : FitMemory (M.forget n) := sub_fit (withdraw_fit h n) (List.dropWhile_sublist _)
theorem discard_fit (h : FitMemory M) : FitMemory M.discard := fit_iff.2 ⟨(fit_iff.1 h).1.discard, fun _ e => nomatch e⟩
theorem erase_fit (h : FitMemory M) (i : ℕ) : FitMemory { M with lists := M.lists.eraseIdx i } := sub_fit h (List.eraseIdx_sublist ..)
theorem holder_fit (h : FitMemory M) (s c) : FitMemory { M with holder := { M.holder with signer := s, crew := c } } :=
  fit_iff.2 ⟨(fit_iff.1 h).1.signer s c, (fit_iff.1 h).2⟩
/-- A list changes in fields that hold no mark. -/
theorem set_fit (h : FitMemory M) {i o o'} (e : M.lists[i]? = some o) (f : FitList M.holder.share.group M.holder.keys.me.val o')
    (same : (o'.coin, o'.positions, o'.held, o'.picks) = (o.coin, o.positions, o.held, o.picks)) : FitMemory { M with lists := M.lists.set i o' } := by
  simp only [Prod.mk.injEq] at same
  obtain ⟨a, b, c, d⟩ := same
  refine fit_iff.2 ⟨(fit_iff.1 h).1.set e ⟨a, b, fun q => c.trans q⟩ (.refl _) (.refl _) fun q => ⟨f, ?_⟩,
    fun z hz => (List.mem_or_eq_of_mem_set hz).elim ((fit_iff.1 h).2 z) fun q => q ▸ f⟩
  simpa only [Owns, b, d] using (h.lists.2 o (List.mem_of_getElem? e)).2.2.2 (c ▸ q)
theorem committed_of (h : FitMemory M) {o} (e : o ∈ M.lists) (ho : ¬ o.held) : Committed M.shelf o := (fit_iff.1 h).1.committed e ho
theorem step_fit (h : FitMemory M) {i o c reply y} (e : M.lists[i]? = some o) (ho : ¬ o.held) (s : o.step aes M.holder M.shelf c reply = some (.ok y)) :
    FitMemory { M with lists := M.lists.set i y.2.1, shelf := y.2.2 } :=
  have q := (fit_iff.1 h).1.step e ho s
  fit_iff.2 ⟨q.1, fun z hz => (List.mem_or_eq_of_mem_set hz).elim ((fit_iff.1 h).2 z) fun c => c ▸ q.2.1⟩
/-- The view of a List that passes its tests. -/
theorem entered_public (h : FitMemory M) {S i d} {coin : Ident} {positions : List (Ident × Ident)} (hS : S < 2 ^ 32 ∧ card S = M.holder.share.group.profile.t.val)
    (hi : M.shelf.batch coin.1 = some i) (hc : M.shelf.FreeCoin coin) (hp : positions.length ≤ 16)
    (free : ∀ x ∈ positions, M.shelf.attemptMark x.1 = some .Free ∧ M.shelf.kitMark x.2 = some .Free) :
    let first := M.shelf[i]?.elim (0, Tale.empty S) fun x => (Tale.empty S).enter x.source
    let y := positions.foldl M.entered ({ first.2 with coin := (first.1, coin.2) }, [])
    (∀ s ∈ y.1.sources, S &&& crew s = S) → ({ y.1 with first := d } : Tale).Public M.holder.share.group 0 ∧ y.1.steps = [] ∧ y.1.signers = S ∧
      y.1.coin.2 = coin.2 ∧ y.1.seats.length = positions.length := public_of h.holder.2 hS hi hc hp free
theorem begins_fit (_hX : Sound aes) (h : FitMemory M) {b x} (e : (begins aes b).run M = .ok (x, N)) : FitMemory N := by
  have := begins_ends b M _ _ e
  cases x with
  | error => exact (this : N = M) ▸ h
  | ok => have q := Began.loose this (fit_iff.1 h).1; exact fit_iff.2 ⟨q.1, q.2 (fit_iff.1 h).2⟩
/-- Steps on the batch in work. -/
theorem work_fit (h : FitMemory M) {A : Ahead} (e : M.work = some A) {b : Bench} (f : FitBench b)
    (hh : b.holder = { M.holder with signer := b.holder.signer, crew := b.holder.crew })
    (s : b.shelf = M.shelf ∨ (∃ v r, (stepped aes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, b)) ∨ ∃ v r, (takes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, b)) :
    FitMemory { M with work := some b.work, holder := b.holder, shelf := b.shelf } := by
  refine fit_iff.2 ⟨(fit_iff.1 h).1.bench f hh ?_, fun o ho => by rw [hh]; exact (fit_iff.1 h).2 o ho⟩
  rcases s with s | ⟨v, r, s⟩ | ⟨v, r, s⟩
  exacts [s ▸ .refl _, stepped_stays (h.work A e) s, (takes_facts (fit_iff.1 h).1.nodup s).2.2]

end Refine.FrazilRobust.Proof.Fits
