import Refine.Frazil.Proof.Party.Answer
/-! # Late approval -/
noncomputable section
namespace Refine.Frazil.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil Refine.SeedEngine Classical Shelf
open frazil.profile (Profile)
open frazil.party (Party)
open frazil.stock (Held Mark)
open seed_engine (Abort)
open Joining (ok_then err_then matches_cases tryBranch tryBack)
variable [X : Ext]

theorem waiting_spec (hW : Waits) (W : Words64) (P : Party) (hP : FitParty P) :
    Party.waiting P ⦃ r => r.val.map waitingNames = ((memory P).lists.filter (·.waits)).map fun o => (o.first, o.mu, o.signers, o.coin) ⦄ := by
  unfold Party.waiting Party.waiting_loop
  have few : P.lists.val.length ≤ 64 := by simpa [memory] using hP.memory.lists.1
  refine index_loop _ (fun k (r : alloc.vec.Vec list.Waiting) => r.val.length ≤ k ∧
    r.val.map waitingNames = (((P.lists.val.map opened).take k).filter (·.waits)).map fun o => (o.first, o.mu, o.signers, o.coin)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < P.lists.val.length := by simpa using hi
    simp only [Party.waiting_loop.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi]
    refine spec_bind (hW W P.signer P.lists.val[i.val]).1 fun o ho => ?_
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.filter_append, List.map_append, ← h2, List.getElem_map]
    cases o with
    | none =>
      have : (opened P.lists.val[i.val]).waits = false := by by_contra c; simp [Bool.not_eq_false .. ▸ c] at ho
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [this]⟩
    | some x =>
      obtain ⟨v, ev, hv⟩ := push_eq r x (by have := usize_big; omega)
      by_cases c : (opened P.lists.val[i.val]).waits = true <;> simp only [c, if_true, Option.map_some, Option.some.injEq] at ho
      · simp only [ev, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simp [hv]; omega, by simp [hv, c, ho]⟩
      · cases ho
  · rintro it it' r e ⟨-, h⟩
    simp only [Party.waiting_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [h, List.take_of_length_le (by simp)]; rfl⟩

theorem approve_spec (hW : Waits) (W : Words64) (P : Party) (hP : FitParty P) (A : party.Approval) (d : Digest) :
    Party.approve P A d ⦃ r P' => Matches (· = ·) r ((memory P).approve P.signer A (bytes d.val)).1 ∧
      With P P' ((memory P).approve P.signer A (bytes d.val)).2 ⦄ := by
  have fit := approve_fit hP.memory P.signer A (bytes d.val)
  have fin {P' : Party} (h : Same P P' ((memory P).approve P.signer A (bytes d.val)).2) := h.fit hP ⟨fit.1, fit.2 ▸ le_rfl⟩
  have hk : Pair.Insts.CoreCmpPartialEqPair.ne (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) A.key (P.signer.share.group.kid, P.signer.share.group.tr) =
      ok (!decide (A.key = (P.signer.share.group.kid, P.signer.share.group.tr))) := by
    rcases A.key with ⟨a, b⟩
    by_cases c : a = P.signer.share.group.kid <;> by_cases c' : b = P.signer.share.group.tr <;>
      simp [Pair.Insts.CoreCmpPartialEqPair.ne, Pair.Insts.CoreCmpPartialEqPair.eq, array_eq, array_ne, c, c']
  unfold Party.approve Party.approve_loop
  rw [hk, bind_tc_ok]
  by_cases key : A.key = (P.signer.share.group.kid, P.signer.share.group.tr)
  swap
  · have e : (memory P).approve P.signer A (bytes d.val) = (.error .Order, memory P) := (approve_eq ..).resolve_right fun c => key c.1
    rw [e] at fin ⊢
    simpa [key, Matches] using fin (.refl P)
  simp only [key, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  let f (o : Opened) := decide (o.Lacks (bytes d.val) A.signers.val (bytes A.mu.val))
  let out (k : Option ℕ) := k.elim (memory P).lists fun i => (memory P).lists.modify i ({ · with waits := false })
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec list.List × Bool) => let g := ((memory P).lists.take k).findIdx? f
    x.2 = g.isSome ∧ x.1.val.map opened = out g) (fun x => let g := (memory P).lists.findIdx? f; x.2 = g.isSome ∧ x.1.val.map opened = out g)
    _ _ _ (by simp) (by simp [out, memory]) ?_ ?_) ?_
  · rintro i it it' ⟨v, taken⟩ hi e ⟨h1, h2⟩
    have hi : i.val < (memory P).lists.length := by simpa [memory] using hi
    simp only [Party.approve_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [findIdx_take _ _ _ hi]
    rcases eg : ((memory P).lists.take i.val).findIdx? f with _ | g <;> rw [eg] at h1 h2 <;> dsimp only at h1 h2 <;> subst h1
    · have lv : i.val < v.val.length := by have := congrArg List.length h2; simp only [out, Option.elim, List.length_map] at this; omega
      have ev : opened v.val[i.val] = (memory P).lists[i.val] := by simp only [out, Option.elim] at h2; simp [← h2]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, index_mut_eq _ _ lv, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (((hW W P.signer v.val[i.val]).2.1 d).2 A.signers A.mu) fun ⟨r, l⟩ ⟨a, b⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ev] at a b
      simp only [out, Option.elim] at h2
      cases r with
      | true =>
        have : f (memory P).lists[i.val] = true := decide_eq_true (a.1 rfl)
        simp [this, out, List.map_set, b, h2, modify_set _ _ hi]
      | false =>
        have : f (memory P).lists[i.val] = false := decide_eq_false fun c => Bool.false_ne_true (a.2 c)
        simp only [Bool.not_false, Bool.and_true] at b
        have b : opened l = (memory P).lists[i.val] := b
        simp [this, out, List.map_set, b, h2]
    · simpa using h2
  · rintro it it' ⟨v, taken⟩ e h
    simp only [Party.approve_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [memory])] at h⟩
  · rintro ⟨v, taken⟩ ⟨h1, h2⟩
    unfold Memory.approve at fin ⊢
    dsimp only at h1 h2
    rcases eg : (memory P).lists.findIdx? f with _ | g <;> rw [eg] at h1 h2 <;> subst h1 <;> simp only [f] at eg <;> simp only [eg, if_pos key] at fin ⊢
    · exact (spec_ok _).2 ⟨rfl, fin ⟨rfl, by simp only [memory] at h2 ⊢; rw [h2]; rfl⟩⟩
    · exact (spec_ok _).2 ⟨trivial, fin ⟨rfl, by simp only [memory] at h2 ⊢; rw [h2]; rfl⟩⟩

theorem find_spec (hW : Waits) (W : Words64) (P : Party) (d : Digest) : Party.find P d ⦃ r => r.val ≤ P.lists.val.length ∧
    (memory P).lists.findIdx? (·.first = bytes d.val) = if r.val < P.lists.val.length then some r.val else none ⦄ := by
  unfold Party.find Party.find_loop
  refine loop.spec_decr_nat (fun a => P.lists.val.length - a.val) (fun a => a.val ≤ P.lists.val.length ∧
    ∀ j (h : j < (memory P).lists.length), j < a.val → (memory P).lists[j].first ≠ bytes d.val) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  have len : (memory P).lists.length = P.lists.val.length := by simp [memory]
  unfold Party.find_loop.body
  dsimp only
  split
  · have ha : a.val < P.lists.val.length := by scalar_tac
    have ev : (memory P).lists[a.val]'(len ▸ ha) = opened P.lists.val[a.val] := by simp [memory]
    rw [index_eq _ _ ha, bind_tc_ok]
    refine spec_bind ((hW W P.signer P.lists.val[a.val]).2.1 d).1 fun b hb => ?_
    split
    · refine (spec_ok _).2 ⟨h1, ?_⟩
      rw [if_pos ha, List.findIdx?_eq_some_iff_getElem]
      exact ⟨len ▸ ha, by simpa [ev] using hb.1 ‹_›, fun j hj => by simpa using h2 j (by omega) hj⟩
    · have := P.lists.property
      step as ⟨c, hc⟩
      refine ⟨by omega, fun j h hj => ?_, by omega⟩
      by_cases z : j = a.val
      · subst z; rw [ev]; exact fun q => ‹¬ _› (hb.2 q)
      · exact h2 j h (by omega)
  · have ha : ¬ a.val < P.lists.val.length := by scalar_tac
    refine (spec_ok _).2 ⟨h1, ?_⟩
    rw [if_neg ha, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simpa using h2 j hj (by omega)

theorem decline_spec (hW : Waits) (W : Words64) (P : Party) (hP : FitParty P) (d : Digest) :
    Party.decline P d ⦃ r P' => r = ((memory P).decline P.signer.share.group.profile (bytes d.val)).1 ∧
      With P P' ((memory P).decline P.signer.share.group.profile (bytes d.val)).2 ⦄ := by
  unfold Party.decline Memory.decline
  refine spec_bind (find_spec hW W P d) fun a ⟨h1, h2⟩ => ?_
  rw [h2]
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]
    exact (spec_ok _).2 ⟨rfl, (Same.refl P).fit hP ⟨hP.memory, le_rfl⟩⟩
  · have ha : a.val < P.lists.val.length := by scalar_tac
    simp only [if_pos ha, Option.bind_some, lists_at P ha, Option.map_some, index_eq _ _ ha, bind_tc_ok]
    step as ⟨e, he⟩
    refine spec_bind (close_spec P a _ ha) fun R hR => (spec_ok _).2 ⟨?_, (most_eq ▸ hR).fit hP (close_fit hP.memory ..)⟩
    rw [Bool.eq_iff_iff, he]; simp [opened]

theorem late_of (hA : Starts) (hS : Frazil.Starts) (hT : Steps) (hW : Waits) (hR : Rests) : Late := by
  refine fun aes hX => ⟨fun g S ctx M => ?_, fun P hP => ⟨waiting_spec hW hX.words P hP, fun A b x m e => ?_,
    fun d => ⟨fun A => approve_spec hW hX.words P hP A d, decline_spec hW hX.words P hP d⟩⟩⟩
  · unfold party.Announcement.new
    obtain ⟨r, e, -⟩ := spec_imp_exists ((hA aes hX).1 g S ctx M)
    rw [e, bind_tc_ok]
    cases r <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  · unfold Party.announce
    unfold Memory.announce at e
    have := respond_spec hS hT hW hR hX P hP _ true b x m e
    cases c : P.signer.share.group.profile.late <;> simp only [c, if_true, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair] at this ⊢ <;>
      simpa only [← c] using this

end Refine.Frazil.Holder
