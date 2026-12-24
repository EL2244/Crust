import Refine.GraupelReshare.Witness.Setting
/-! # Runs that pass, and the control -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
open Refine.Graupel.Witness (ok_of slice bytes_slice fits)
namespace Witness
def committee (r : line.Place) : graupel_reshare.Committee := ⟨2#u8, ⟨BitVec.ofNat 64 r.val⟩,
  .from ((List.range 3).map fun j => vec (List.ofFn (keyOf (r, .ofNat 128 j)))) (by rw [List.length_map, List.length_range]; exact fits (by decide))⟩
theorem seats (r : line.Place) : Seats keyOf (committee r) r := by
  refine ⟨rfl, by have : r.val < 2 := r.2; show (BitVec.ofNat 64 r.val).toNat = _; rw [BitVec.toNat_ofNat]; omega, ?_⟩
  have e {n : ℕ} (hn : n ≤ 2 ^ 30) (f : ℕ → Fin n → Fin 256) (l : List ℕ) :
      (l.map fun j => vec (List.ofFn (f j))).map (bytes ·.val) = l.map fun j => List.ofFn (f j) := by
    rw [List.map_map]; exact List.map_congr_left fun j _ => are_vec (f j) hn
  rw [committee, alloc.vec.Vec.from_val]
  exact e (by norm_num) _ _
def group : graupel.key.GroupKey :=
  ⟨arr 64#usize 0, 2#u8, 3#u8, arr 1952#usize (fix _ (Hash.keyBytes table.toPublished)), arr 64#usize 0⟩
theorem group_pk : bytes group.public_key.val = table.pk.encode :=
  (bytes_arr 1952#usize _).trans (ofFn_fix _ _ (Hash.pk_length _))
def id' : Digest := runHash (.group table.toPublished 2 3 0)
theorem named : Named setting.X.toExt group id' := fun x hx =>
  spec_mono (setting.key_id group x group_pk rfl hx) fun d hd => hd.trans (by rw [show dig group.handle = 0 from fixed_arr 64#usize _]; rfl)
def request : Request line := ⟨0, id', {0, 1}, 1⟩
theorem admitted : setting.Admitted group id' request := ⟨⟨by decide, by decide, by decide⟩, rfl, rfl, rfl⟩
def task : Slice U8 := slice (taskOf setting.named request) (fits (by
  have := Refine.Graupel.Hash.numbers_le request.signers; simp only [taskOf, List.length_append, List.length_ofFn]; omega))
def store (s : Seat line) : Reshare.Ring setting.M.kem := ⟨seed s, 0, 0, fun _ _ => none, 0⟩
def oldCore : Core setting.E line := cores (kem := setting.M.kem) setting.F setting.ek table 0 (0, 0)
def newCore : Core setting.E line := ⟨(1, 0), table, setting.named, none, fun _ => .idle⟩
def share : graupel.key.KeyShare := ⟨group, 1#u8, ⟨(limbs_of 15360 (by norm_num) (coefficient 0)).choose⟩,
  ⟨vec (List.replicate 96 0)⟩, ⟨arr 32#usize 0⟩, 0#u64, arr 64#usize (setting.named 0), arr 64#usize 0, true⟩
theorem keeps : setting.Keeps oldCore (store (0, 0)) share := by
  have l := (limbs_of 15360 (by norm_num) (coefficient 0)).choose_spec
  have b : bytes share.pair_keys.val.val = List.replicate 96 0 := bytes_vec (by simp)
  refine ⟨_, rfl, ⟨by simp [Sizes, share, group], by simp [share], by simp [share, group], ⟨_, l⟩, by rw [← bytes_length, b]; rfl⟩, named, rfl, l, fun j hj _ => ?_, bytes_arr 32#usize _⟩
  have : j.val < 3 := hj
  rw [Are, bytes_take, bytes_drop, b, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]; rfl
theorem greet_core {C : Setting} (c : Core C.E C.L) (g r q me s) :
    ∃ tid nonce, (C.run c g (greet c r q me) s).1.2 = c.put r (.greeted ⟨q, me, s⟩ tid nonce) := by
  simp only [greet, run_bind, run_seed, run_pure]; exact ⟨_, _, rfl⟩

variable (hP : Participants)
include hP
theorem old_run : ∃ k host old new x₁ seed s₁ x₂ s₂ x₃ m,
    (∃ y g, setting.Keeps (cores (kem := setting.M.kem) setting.F setting.ek setting.table y (0, 0)) g k) ∧ Gives (@graupel_reshare.start_old setting.X k host old new x₁ seed) s₁ ∧
    Gives (@graupel_reshare.OldGreeted.join setting.X s₁.1 x₂) s₂ ∧
    Gives (@graupel_reshare.OldJoined.deal setting.X s₂.1 setting.loaded.ring x₃) m := by
  obtain ⟨out, e1, h1⟩ := ok_of (((hP.1 setting oldCore (store (0, 0)) 0 rfl).1 rfl share (arr 64#usize (seed (0, 0))) (committee 0)
    (committee 1) task (arr 48#usize 0) 1 _ keeps rfl (bytes_arr 64#usize _) (seats 0) (seats 1)).1 id' {0, 1} (bytes_slice ..))
  rcases out with s₁ | e
  swap
  · exact (h1.2 ⟨admitted, if_pos ⟨rfl, by decide, rfl⟩, fixed_arr 64#usize _, rfl, rfl⟩).elim
  obtain ⟨tid, nonce, e⟩ := greet_core (C := setting) oldCore (store (0, 0)) 0 request (oldNo 0) (fixed 48 (arr 48#usize 0).val)
  have g1 := h1.2.2
  erw [e] at g1
  obtain ⟨x₂, u, caps, t, rid, a, b⟩ := greeted_ok (C := setting) (put_runs (c := oldCore) (r := 0) (.greeted ⟨request, oldNo 0, _⟩ tid nonce))
    (old_mem.2 (show (0 : Party) ∈ request.signers by decide))
  obtain ⟨s₂, g₂, e2, h2⟩ := advance_ok ((hP.1 setting _ _ 0 rfl).2.2.1.1 _ x₂ g1) _ ⟨⟨_, _, rfl⟩, a⟩ b (by simp)
  obtain ⟨x₃, y, p, d, a, b⟩ := joined_ok (C := setting) (g := g₂) (put_runs (r := 0) (.joined ⟨request, oldNo 0, _⟩ rid))
    (show (oldNo 0).val < 128 by decide)
  obtain ⟨m, -, e3, -⟩ := advance_ok ((hP.1 setting _ g₂ 0 rfl).2.2.2.1 _ x₃ h2) _ ⟨⟨_, rfl⟩, a⟩ b (by simp)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨_, _, keeps⟩, e1, e2, e3⟩
/-- A new party up to its list. -/
theorem new_run : ∃ host hk i k old new x₁ seed s₁ x₂ s₂ x₄ s₄ x₅ s₅ x₆ s₆,
    Gives (@graupel_reshare.start_new setting.X _ host hk i noNames k setting.loaded old new x₁ seed) s₁ ∧
    (∀ own, Taken own (setting.named 1) 0 →
      @graupel_reshare.start_new setting.X _ host hk i own k setting.loaded old new x₁ seed = .ok (.Err .BadTask)) ∧
    Gives (@graupel_reshare.NewGreeted.join setting.X s₁.1 x₂) s₂ ∧
    Gives (@graupel_reshare.NewJoined.add setting.X s₂.1 setting.loaded.ring x₄) s₄ ∧
    Gives (@graupel_reshare.NewAdded.weigh setting.X s₄.1 x₅) s₅ ∧
    Gives (@graupel_reshare.NewWeighed.list setting.X _ s₅.1 setting.loaded x₆) s₆ ∧
    ∃ c g s rid view p v, setting.NewListed c g 0 s₆.1 ∧ c.runs 0 = .listed ⟨request, newNo 0, s⟩ rid view p v ∧
      c.table = table ∧ c.held = none ∧ c.seat.2 = 0 := by
  have again (own) (t : Taken own (setting.named 1) 0) : @graupel_reshare.start_new setting.X _ (arr 64#usize (seed (1, 0)))
      (arr 32#usize 0) 1#u8 own group setting.loaded (committee 0) (committee 1) task (arr 48#usize 0) = .ok (.Err .BadTask) := by
    obtain ⟨out, e1, h1⟩ := ok_of ((((hP.1 setting { newCore with held := oldCore.held } (store (1, 0)) 0 rfl).2.1 rfl
      (arr 64#usize (seed (1, 0))) (arr 32#usize 0) 1#u8 own group (committee 0) (committee 1) task (arr 48#usize 0) 0 id'
      (bytes_arr 64#usize _) (bytes_arr 32#usize _) named group_pk (iff_of_true t rfl) (seats 0) (seats 1)).2 rfl).1 id' {0, 1} rfl
      (bytes_slice ..))
    rcases out with s₁ | e
    · have := h1.1.2.1
      rw [Core.role, if_neg fun c => absurd (congrArg Fin.val c.1) (show (1 : ℕ) ≠ 0 by decide),
        if_neg fun c => Bool.false_ne_true c.2.2] at this
      cases this
    · exact h1.1 ▸ e1
  obtain ⟨out, e1, h1⟩ := ok_of ((((hP.1 setting newCore (store (1, 0)) 0 rfl).2.1 rfl (arr 64#usize (seed (1, 0))) (arr 32#usize 0) 1#u8
    noNames group (committee 0) (committee 1) task (arr 48#usize 0) 0 id' (bytes_arr 64#usize _) (bytes_arr 32#usize _) named group_pk
    (stands_nil noNames_val rfl) (seats 0) (seats 1)).2 rfl).1 id' {0, 1} rfl (bytes_slice ..))
  rcases out with s₁ | e
  swap
  · exact (h1.2 ⟨admitted, (if_neg fun c => absurd (congrArg Fin.val c.1) (show (1 : ℕ) ≠ 0 by decide)).trans (if_pos ⟨rfl, by decide, rfl⟩), rfl⟩).elim
  obtain ⟨tid, nonce, e⟩ := greet_core (C := setting) newCore (store (1, 0)) 0 request (newNo 0) (fixed 48 (arr 48#usize 0).val)
  have g1 := h1.2.2.1
  erw [e] at g1
  generalize fixed 48 (arr 48#usize 0).val = s at g1
  obtain ⟨x₂, u, caps, t, rid, a, b⟩ := greeted_ok (C := setting) (put_runs (c := newCore) (r := 0) (.greeted ⟨request, newNo 0, s⟩ tid nonce))
    (new_mem.2 (show (0 : Party).val < 3 by decide))
  obtain ⟨s₂, g₂, e2, h2, -⟩ := advance_ok ((hP.1 setting _ _ 0 rfl).2.2.1.2 _ x₂ g1) _ ⟨⟨_, _, rfl⟩, a⟩ b (by simp)
  obtain ⟨x₄, d, b, p, -, a, e⟩ := near_ok (C := setting) (g := g₂) (put_runs (r := 0) (.joined ⟨request, newNo 0, s⟩ rid))
    (show 128 ≤ (newNo 0).val by decide) (show (newNo 0).party ∈ Reshare.low 2 by decide)
  obtain ⟨s₄, g₄, e4, h4, -⟩ := advance_ok ((hP.1 setting _ g₂ 0 rfl).2.2.2.2.1 _ x₄ h2) _ ⟨⟨_, _, rfl⟩, a⟩ e (by simp)
  obtain ⟨x₅, l, t, view, w, a, e⟩ := added_ok (C := setting) (g := g₄) (put_runs (r := 0) (.added ⟨request, newNo 0, s⟩ rid p b))
    (show (newNo 0).party.val < 3 by decide)
  obtain ⟨s₅, g₅, e5, h5, -⟩ := advance_ok ((hP.1 setting _ g₄ 0 rfl).2.2.2.2.2.1 _ x₅ h4) _ ⟨⟨_, rfl⟩, a⟩ e (by simp)
  obtain ⟨x₆, y, v, a, e⟩ := weighed_ok (C := setting) (g := g₅) (put_runs (r := 0) (.weighed ⟨request, newNo 0, s⟩ rid view p w))
    (show 128 ≤ (newNo 0).val by decide)
  obtain ⟨s₆, g₆, e6, h6, -⟩ := advance_ok (((hP.1 setting _ g₅ 0 rfl).2.2.2.2.2.2.1 _ x₆).2 h5) _ ⟨⟨_, rfl⟩, a⟩ e (by simp)
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, again, e2, e4, e5, e6, _, _, _, _, _, _, _, h6, put_runs _, rfl, rfl, rfl⟩
/-- The lists on the line through 0 and the own list pass. -/
theorem stored {c : Core setting.E setting.L} {g s rid view p v st} (h : setting.NewListed c g 0 st)
    (hr : c.runs 0 = .listed ⟨request, newNo 0, s⟩ rid view p v) (ht : c.table = table) (hh : c.held = none)
    (hs : c.seat.2 = 0) : ∃ (x : Slice U8), ∃ l z, setting.Encodes c 0 (bytes x.val) (.lists l) ∧
      Gives (@graupel_reshare.NewListed.store setting.X st setting.loaded.ring noNames x) z ∧
      (z.2.1.handle = z.1.group.handle ∧ z.2.1.party = z.1.party) ∧
      Sizes z.1.group ∧ z.2.1.expected.val.length = 32 * (z.1.group.parties.val - 1) ∧
      dig z.1.committee = setting.named 1 ∧ Names z.1.party 0 ∧ ∀ own, Taken own (setting.named 1) c.seat.2 →
        @graupel_reshare.NewListed.store setting.X st setting.loaded.ring own x = .ok (.Err .BadTask) := by
  have role : ⟨request, newNo 0, s⟩ ∈ setting.role c 0 := by unfold Setting.role; erw [hr]; rfl
  let l : ByParty Values := fun k => if k.val < 3 then some (point k • v) else none
  have en : setting.Encodes c 0 (bytes (slice (listsBytes l) (fits ((Hash.listsBytes_le l).trans (by decide)))).val) (.lists l) :=
    ⟨_, role, on_ite _ _, bytes_slice ..⟩
  obtain ⟨t, c', e, seat⟩ : ∃ t c', (setting.run c g (advance c 0 (.lists l))).1 = (.stored t, c') ∧ c'.seat = c.seat := by
    unfold advance; simp only [hr]
    rw [if_pos ⟨on_ite _ _, (if_pos (by decide)).trans (by simp [point, Lead.party_new]), passes v, by rw [hh]; rfl⟩]
    simp only [run_bind, run_map, run_digest]
    exact ⟨_, _, rfl, rfl⟩
  obtain ⟨z, g', e, hz⟩ := advance_ok ((hP.1 setting c g 0 ht).2.2.2.2.2.2.2 st _ _ _ h (stands_nil noNames_val hh) role) (.lists l)
    ⟨⟨_, rfl⟩, en⟩ e (by simp)
  obtain ⟨⟨_, -, ok, -, num, -⟩, -, n, -, -, -, com, -, -, -, a, -, -, b, -⟩ := hz
  refine ⟨_, l, z, en, e, a, ok.1, n ▸ b, com, by rw [seat, hs] at num; exact num, fun own t => ?_⟩
  have some : oldCore.held.isSome = true := rfl
  obtain ⟨out, e, ho⟩ := ok_of (((hP.1 setting { c with held := oldCore.held } g 0 ht).2.2.2.2.2.2.2 st own _ ⟨request, newNo 0, s⟩ h
    (iff_of_true t some) role).1 (.lists l) ⟨⟨_, rfl⟩, en⟩)
  rcases out with y | k
  · have := ho.1
    unfold advance at this
    simp only [hr] at this
    rw [if_neg fun d => Bool.false_ne_true d.2.2.2, run_pure] at this
    cases this
  · exact e.trans (by rw [ho.2.trans (if_pos some)])
theorem marked (k : graupel.key.KeyShare) (h : Sizes k.group) (n : k.group.parties.val = 3) :
    ∃ x y, KeptOk x ∧ graupel_reshare.NewStored.finish x k y = .ok (.Ok (), { k with mark := true }) ∧ ∀ p ≠ k.party,
      graupel_reshare.NewStored.finish x { k with party := p } y = .ok (.Err .BadTask, { k with party := p }) := by
  let v : alloc.vec.Vec U8 := .from (.replicate 64 1#u8) (by rw [List.length_replicate]; exact fits (by decide))
  have ev : v.val = .replicate 64 1#u8 := alloc.vec.Vec.from_val _ _
  have lv : v.length = 64 := by rw [alloc.vec.Vec.length, ev, List.length_replicate]
  let x : graupel_reshare.NewStored := { handle := k.group.handle, party := k.party, sent := ⟨v⟩, expected := ⟨v⟩ }
  obtain ⟨out, e, h8⟩ := ok_of (hP.2.2.1.2.2.2 x k v.deref h)
  refine ⟨x, v.deref, ⟨2, by decide, by decide, lv, lv⟩, ?_, fun p ne => ?_⟩
  swap
  · obtain ⟨_, e, h8⟩ := ok_of (hP.2.2.1.2.2.2 x { k with party := p } v.deref h)
    rw [if_pos (.inr (.inl ne))] at h8
    exact e.trans (congrArg _ h8)
  have nz : ¬ AllZero (x.expected.val.val.drop (x.expected.val.length - 16)) := fun z => by
    have := z 1#u8 (by show _ ∈ v.val.drop (v.length - 16); rw [lv, ev]; decide)
    simp at this
  rw [if_neg (by show ¬ (_ ≠ _ ∨ _ ≠ _ ∨ v.length ≠ _); rw [lv, n]; simp [x]), if_neg (not_or.2 ⟨by simp [alloc.vec.Vec.deref, x], nz⟩),
    if_neg (by simp [alloc.vec.Vec.deref, x])] at h8
  exact e.trans (congrArg _ h8)
theorem reaches : Reaches := by
  refine ⟨setting, calls, rfl, Hash.exists_prf.choose_spec, fun _ => ⟨rfl, rfl⟩, signHash_standard,
    ⟨_, runHash_standard, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, old_run hP, ?_, marked hP⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, again, e2, e4, e5, e6, c, g, s, rid, view, p, v, h, hr, ht, hh, h0⟩ := new_run hP
  obtain ⟨x, -, z, -, e7, hz, hs, hl, com, num, twice⟩ := stored hP h hr ht hh h0
  obtain ⟨out, e8, h8⟩ := ok_of (hP.2.2.1.2.2.2 z.2.1 z.1 z.2.1.expected.val.deref hs)
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, noNames_val, e1, e2, e4, e5, e6, e7, fun own ⟨n, hn, e⟩ => ?_,
    e8.trans (congrArg _ (h8.trans ?_))⟩
  · have t : Taken own (setting.named 1) 0 := by
      refine ⟨n, hn, ?_, z.1.party, ?_, num⟩
      · rw [e, List.take_left' (by simp)]
        exact (ofFn_fixed 64 _ (by simp)).symm.trans (congrArg List.ofFn com)
      · have := congrArg (·[64]?) e
        simpa using this
    exact ⟨twice own (h0 ▸ t), again own t⟩
  rw [if_neg (by simp [hz.1, hz.2, hl])]
  by_cases c : AllZero (z.2.1.expected.val.val.drop (z.2.1.expected.val.length - 16))
  · rw [if_pos (.inr c), if_pos c]
  · rw [if_neg (not_or.2 ⟨by simp [alloc.vec.Vec.deref], c⟩), if_neg (by simp [alloc.vec.Vec.deref]), if_neg c]
theorem control : Control := fun no => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, c, g, s, rid, view, p, v, h, hr, ht, hh, h0⟩ := new_run hP
  obtain ⟨x, l, z, en, e7, -⟩ := stored hP h hr ht hh h0
  obtain ⟨out, e, ho⟩ := ok_of ((no setting { c with held := oldCore.held } g 0 _ noNames x ht h noNames_val).1 (.lists l) ⟨⟨_, rfl⟩, en⟩)
  obtain rfl : out = .Ok z := Result.ok_injective (e.symm.trans e7)
  have := ho.1
  unfold advance at this
  simp only [hr] at this
  rw [if_neg fun d => Bool.false_ne_true d.2.2.2, run_pure] at this
  cases this
end Witness
end Refine.GraupelReshare
