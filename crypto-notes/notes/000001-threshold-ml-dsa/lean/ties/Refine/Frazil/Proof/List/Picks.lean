import Refine.Frazil.Proof.List.Turns
import Refine.Frazil.Proof.List.Number
/-! # The tests on a Step, Pick and Mask -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext]

theorem told_spec (W : Words64) (l : list.List) (c : Usize) (reply : Slice U8) (hc : c.val < 256)
    (ha : l.accept.val.length ≤ l.picks.val.length) (hp : l.picks.val.length ≤ 16) {x} (e : toldOf (opened l) c.val (bytes reply.val) = some x) :
    list.List.told l c reply ⦃ r => Matches (fun v t => nats v.val = t) r x ⦄ := by
  have := umax W
  simp only [toldOf, opened, List.length_map, bytes_length] at e
  unfold list.List.told
  refine spec_bind (Pₘ := fun n => n.val = if l.steps.val = 0 then 64 else ((l.picks.val.length - l.accept.val.length) * 49 + 7) / 8) ?_
    fun n hn => ?_
  · split <;> rename_i h
    · simp [h]
    · step as ⟨i, hi⟩
      refine spec_mono (Wide.bytes_spec W i 49#usize (by simp at hi; omega) (by simp)) fun r hr => ?_
      rw [if_neg (by scalar_tac), hr, hi]; simp
  have bad {y : Except Abort (List ℕ)} (h : y = .error .Malformed) :
      ok (core.result.Result.Err Abort.Malformed) ⦃ r => Matches (fun (v : alloc.vec.Vec U64) t => nats v.val = t) r y ⦄ := by
    simp [h, Matches]
  dsimp only
  split <;> rename_i c1
  · have c1 : reply.val.length ≠ n.val := by scalar_tac
    refine bad ?_
    split at e
    · exact throw_some.1 e
    rename_i c2
    have c3 : l.steps.val ≠ 0 := fun h => c2 (.inl ⟨h, by rwa [hn, if_pos h] at c1⟩)
    rw [if_neg c3] at e hn
    rw [unpackP, unpack, if_neg (by simp; omega)] at e
    exact (try_inj.1 e).symm
  have c1 : reply.val.length = n.val := by scalar_tac
  step as ⟨i1, h1⟩
  split <;> rename_i c2
  · exact bad (throw_some.1 (by rwa [if_pos (.inr (.inl (by scalar_tac)))] at e))
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  split <;> rename_i c3
  · exact bad (throw_some.1 (by rwa [if_pos (.inr (.inr (by scalar_tac)))] at e))
  rw [if_neg (by rintro (⟨h, h'⟩ | h | h) <;> [(rw [if_pos h] at hn; omega); scalar_tac; scalar_tac])] at e
  split <;> rename_i c4
  · rw [if_pos (by scalar_tac), pure_some] at e
    simp [e, Matches, nats]
  · rw [if_neg (by scalar_tac)] at e
    step as ⟨i5, h5⟩
    refine spec_mono (Large.takeP_spec W reply i5 (by simp at h5; omega)) fun r hr => ?_
    obtain rfl := try_inj.1 e
    simpa [h5] using hr

theorem ofFn_get {n m : ℕ} {l : List ℕ} (h : l.length = n) (hl : ∀ x ∈ l, x < m) : l = List.ofFn fun i : Fin n => ((l[i.val]! : ℕ) : ZMod m).val :=
  List.ext_getElem (by simp [h]) fun i h1 _ => by
    rw [List.getElem_ofFn, ZMod.val_natCast, getElem!_pos l i h1, Nat.mod_eq_of_lt (hl _ (List.getElem_mem h1))]
theorem digits_of {l : List U16} (h : Sized 1536 (2 ^ 14) l) : IsDigits l fun k => ((nats l)[k.val]! : ℕ) :=
  ofFn_get (n := 6 * 256) ((nats_length l).trans h.1) fun _ hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h.2 y hy

/-- After k picks from l₀ on. -/
def Picking (p : Profile) (j : ℕ) (l₀ : list.List) (k : ℕ) (l : list.List) (out : alloc.vec.Vec U8) : Prop :=
  Mid p j l ∧ l = { l₀ with picks := l.picks, numbers := l.numbers } ∧ l.picks.val.length = l₀.picks.val.length + k ∧ out.val.length = 52 * k

theorem pick_at_spec {aes} (hX : Real X aes) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l₀ l : list.List) (i : Usize)
    (out : alloc.vec.Vec U8) (k : ℕ) {x} (hm : FitStock s.share.group.profile st.val) (hc : Committed st.val (opened l₀))
    (h : Picking s.share.group.profile s.share.me.val l₀ k l out) (hi : i.val = l.picks.val.length) (lt : i.val < l.positions.val.length)
    (e : (opened l).pickAt s st.val i.val = some x) : list.List.pick_at l s st i out ⦃ r l' out' =>
      Turn (Picking s.share.group.profile s.share.me.val l₀ (k + 1)) l out x r l' out' ⦄ := by
  have W := hX.words
  obtain ⟨mid, same, len, lo⟩ := h
  have := mid.picks.2.1
  have := mid.numbers.1
  rw [Opened.pickAt, attemptAt_eq l lt, kitAt_eq l lt] at e
  have listed : l.positions.val[i.val] ∈ l₀.positions.val := (show l.positions = l₀.positions by rw [same]) ▸ List.getElem_mem lt
  unfold list.List.pick_at
  simp only [Shelf.index_eq _ i lt]
  generalize l.positions.val[i.val] = names at e listed
  obtain ⟨an, kn⟩ := names
  simp only [bind_tc_ok, uncurry_apply_pair, attempt_eq, kit_eq]
  generalize ea : Store.attempt st.val (ident an) = o at e
  cases o with
  | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
  | some a =>
    obtain ⟨fit, -, -⟩ := attempt_fit hm ea
    have sent : a.1.mark ≠ .Sent := fun h => hc (ident an, ident kn)
      (List.mem_map_of_mem (f := fun x : view.Name × view.Name => (ident x.1, ident x.2)) listed)
      (by simp [Store.attemptMark, ea, h])
    have hw := fit.w
    rw [if_neg sent] at hw
    obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
    obtain ⟨_, e2, -⟩ | ⟨y, e2, e⟩ := bind_some.1 e
    · obtain ⟨_, -, ⟨⟩⟩ := drawn_some.1 e2
    have dig : IsDigits a.1.w.deref.val fun k => ((nats a.1.w.val)[k.val]! : ℕ) := by rw [deref_val]; exact digits_of hw
    obtain ⟨ready, held⟩ := a
    refine spec_bind (Pₘ := fun t => t.val = l.shown.val) ((spec_ok _).2 rfl) fun κ hκ => ?_
    refine spec_bind (picked_spec hX _ hs.share.group s.table l.mu l.first κ i _ _ y hs.table dig (by rw [hκ]; exact drawn_ok.1 e2)) fun r hr => ?_
    change must .Test (chosen _ (bytes l.mu.val) _ y) >>= _ = _ at e
    generalize ec : chosen _ (bytes l.mu.val) _ y = c at e hr
    cases hr with
    | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
    | @some r z hr =>
      obtain ⟨_, e1, -⟩ | ⟨_, e1, e⟩ := bind_some.1 e <;> cases try_inj.1 e1
      have good := chosen_fit ec
      have last (kit : items.Kit) (hk : kit.mask.val < m₀ s.share.group.profile) (ex : x = .ok ({ opened l with
          picks := (opened l).picks ++ [z.taken], numbers := (opened l).numbers ++ [maskedPoint (m₀ s.share.group.profile) z.pick.c
            (nats ready.data.u.val) (nats (if Three s.share.group.profile then (working s).gamma else ready.data.gamma).val) kit.mask.val] },
          challengeBytes z.pick)) : (do
          let number ← list.Signer.number s r.pick ready kit
          let v ← alloc.vec.Vec.push l.numbers number
          let to1 ← view.challenge r.pick out
          let v1 ← alloc.vec.Vec.push l.picks r.pick
          ok (core.result.Result.Ok (), { l with picks := v1, numbers := v }, to1)) ⦃ r l' out' =>
            Turn (Picking s.share.group.profile s.share.me.val l₀ (k + 1)) l out x r l' out' ⦄ := by
        refine spec_bind (number_spec W s hs r.pick z ready kit hr.2 good fit.data hk) fun v ⟨v1, v2⟩ =>
          spec_bind (push_at W _ _ (by omega)) fun ns en => spec_bind (challenge_spec r.pick z out W hr.2 (by omega)) fun o ⟨eo, lo'⟩ =>
          spec_bind (push_at W _ _ (by omega)) fun ps ep => (spec_ok _).2 ⟨⟨rfl, rfl⟩, ?_⟩
        subst ex
        refine ⟨by simp [opened, en, ep, (taken_iff _ _).2 hr.2, nats, v2], eo, ⟨mid.signers, mid.points, ⟨by simp [ep]; omega, mid.picks.2.1,
          fun y hy => ?_⟩, ⟨by simp [en, ep, this], fun y hy => ?_⟩, mid.shown⟩, by rw [same], by simp [ep]; omega, by omega⟩
        · rcases List.mem_append.1 (ep ▸ hy) with h | h
          · exact mid.picks.2.2 y h
          · exact ⟨z, List.mem_singleton.1 h ▸ hr.2, good⟩
        · rcases List.mem_append.1 (en ▸ hy) with h | h
          · exact mid.numbers.2 y h
          · exact List.mem_singleton.1 h ▸ v1
      have hk := fit.kit
      dsimp only at e hk ⊢
      cases ek : ready.kit with
      | some kit =>
        rw [ek] at e hk
        refine last kit ?_ (pure_some.1 e)
        split at hk
        · cases hk
        · obtain ⟨_, ⟨⟩, h⟩ := hk; exact h.mask
      | none =>
        rw [ek] at e
        generalize eo : Store.kit st.val (ident kn) = o at e
        cases o with
        | none => obtain rfl := try_inj.1 e; exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, rfl⟩
        | some b => exact last b.1.1 (kit_fit hm eo).mask (pure_some.1 e)

theorem pick_spec {aes} (hX : Real X aes) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l : list.List) (c : Usize) {x}
    (hm : FitStock s.share.group.profile st.val) (hc : Committed st.val (opened l)) (h : Mid s.share.group.profile s.share.me.val l)
    (le : l.picks.val.length + c.val ≤ l.positions.val.length)
    (e : (opened l).inTurn (Opened.pickAt s st.val) (List.range' l.picks.val.length c.val) = some x) :
    list.List.pick l s st c ⦃ r l' => Same l l' ∧ match r, x with
      | .Ok v, .ok y => opened l' = y.1 ∧ bytes v.val = y.2 ∧ Picking s.share.group.profile s.share.me.val l c.val l' v
      | .Err e, .error e' => e = e'
      | _, _ => False ⦄ := by
  have := umax hX.words
  have := h.picks.2.1
  unfold list.List.pick
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  unfold list.List.pick_loop
  refine spec_bind (turn_loop (List.range' l.picks.val.length c.val) _ (fun r l out => (l, out, r))
    (Picking s.share.group.profile s.share.me.val l) _ b l _ (by simpa using hb) ⟨h, rfl, rfl, by simp⟩ e ?_ ?_ ?_) ?_
  · intro k hk i it it' l' out x hi n j e
    simp only [List.length_range', List.getElem_range', one_mul, alloc.vec.Vec.len_val] at hk hi e
    simp only [list.List.pick_loop.body, n, bind_tc_ok, uncurry_apply_pair, core.result.Result.is_ok, if_true]
    have p : l'.positions = l.positions := by rw [j.2.1]
    refine spec_bind (pick_at_spec hX s hs st l l' i out k hm hc j (by rw [j.2.2.1]; exact hi) (by rw [p]; scalar_tac) (by rwa [hi])) ?_
    rintro ⟨r, l'', out'⟩ t
    exact (spec_ok _).2 ⟨_, _, _, rfl, t⟩
  · intro i it it' l out e n
    simp [list.List.pick_loop.body, n, core.result.Result.is_ok]
  · intro it it' l out r n
    simp [list.List.pick_loop.body, n]
  · rintro _ ⟨r, l', out, rfl, same, t⟩
    revert t
    cases r <;> cases x <;> simp [core.result.Result.Insts.CoreOpsTry.branch, same,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]

theorem masks_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (st : stock.Stock) (l : list.List) (a : Usize) (c : ℕ)
    (out : alloc.vec.Vec U8) {y} (h : Mid s.share.group.profile s.share.me.val l) (h3 : Three s.share.group.profile)
    (hc : l.picks.val.length = a.val + c) (ho : out.val.length < 2 ^ 50) (e : (opened l).masks s a.val c = some y) :
    list.List.masks l s st a out ⦃ st' r => st'.val = (opened l).marked st.val a.val c ∧ bytes r.val = bytes out.val ++ y ∧ y.length ≤ 98 ⦄ := by
  have := h.picks
  have := h.numbers.1
  obtain ⟨all, ea, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨la, get⟩ := mapM_take ea
  rw [List.length_range'] at la
  unfold list.List.masks
  refine spec_bind (Large.lagrangeP_spec _ _ hs.me) fun w hw => ?_
  step as ⟨n, hn⟩
  unfold list.List.masks_loop
  refine spec_bind (index_loop _ (fun k (x : stock.Stock × alloc.vec.Vec U64) => a.val ≤ k ∧ x.1.val = (opened l).marked st.val a.val (k - a.val) ∧
    RedP x.2.val ∧ x.2.val.map resP = all.take (k - a.val)) (fun x => x.1.val = (opened l).marked st.val a.val c ∧
    RedP x.2.val ∧ x.2.val.map resP = all) _ _ _ (by simp; omega) ⟨le_rfl, by simp [Opened.marked], by simp [RedP], by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨m, v⟩ hi e ⟨h0, h1, h2, h4⟩
    have hi : i.val < l.picks.val.length := by simpa using hi
    dsimp only at h1 h2 h4
    obtain ⟨b, hb, eb⟩ := get (i.val - a.val) (by simp; omega)
    rw [List.getElem_range', one_mul, Nat.add_sub_cancel' h0] at hb
    obtain ⟨pad, ep, rfl⟩ := Option.map_eq_some_iff.1 hb
    simp only [list.List.masks_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.index_eq _ i (show i.val < l.positions.val.length by omega),
      Shelf.index_eq _ i (show i.val < l.numbers.val.length by omega)]
    refine spec_bind (mark_kit_spec m _ _) fun m' em => spec_bind (pads_spec W s hs l list.MASK i h.signers) fun pads hp => ?_
    rw [show list.MASK.val = 4 by unfold list.MASK; rfl] at hp
    have small := h.numbers.2 _ (List.getElem_mem (show i.val < l.numbers.val.length by omega))
    rw [m₀, if_pos h3] at small
    refine spec_bind (Large.mulP _ _ hw (Large.isP_self small)) fun t ht => spec_bind (deref_mut_spec pads) fun ⟨u, _⟩ eu => ?_
    refine spec_bind (pad_p_spec t u ht (by rwa [show u.val = pads.val from eu]) ep) fun ⟨z, _⟩ ⟨hz, _⟩ => ?_
    have lv : v.val.length ≤ 16 := by have := congrArg List.length h4; simp at this; omega
    simp only [uncurry_apply_pair, ct.open, bind_tc_ok]
    refine spec_bind (push_at W _ _ (by omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, by omega, ?_, ?_, ?_⟩
    · rw [em, h1, show i.val + 1 - a.val = i.val - a.val + 1 by omega, Opened.marked, Opened.marked,
        List.take_succ_eq_append_getElem (by simp [opened]; omega), List.foldl_append]
      simp [opened, Nat.add_sub_cancel' h0]
    · exact ev ▸ fun x hx => (List.mem_append.1 hx).elim (h2 x) fun hx => List.mem_singleton.1 hx ▸ hz.1
    · rw [ev, List.map_append, h4, show i.val + 1 - a.val = i.val - a.val + 1 by omega, List.take_add_one, eb, List.map_singleton, hz.2]
      simp [Opened.weightP, opened, nats, resP, show i.val < l.numbers.val.length by omega]
  · rintro it it' ⟨m, v⟩ e ⟨-, h1, h2, h4⟩
    simp only [list.List.masks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have : l.picks.len.val - a.val = c := by simp; omega
    rw [this] at h1 h4
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, by rwa [List.take_of_length_le la.le] at h4⟩
  · rintro ⟨m, v⟩ ⟨h1, h2, h4⟩
    have lv : v.val.length = c := by simpa [la] using congrArg List.length h4
    refine spec_bind (Large.putP_spec W out v.deref (by omega) (by simp; omega) (by simpa using h2)) fun r hr => (spec_ok _).2 ⟨h1, ?_, ?_⟩
    · rw [hr, ← h4, Large.pBytes_resP h2, deref_val]
    · rw [pBytes, Large.pack_length', List.length_map]; omega

end Refine.Frazil.Proof.Lists
