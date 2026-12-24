import Refine.FrazilLarge.Proof.Party.Entries
import Refine.FrazilLarge.Proof.Party.Listed
import Refine.Mldsa.Proof.Wipe
/-! # Signing -/
noncomputable section
namespace Refine.FrazilLarge.Holder
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat Made)
open frazil_large.list (Signer Position)
open frazil_large.party (Party Approval)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.keys (Salt Request)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Frazil (Ident nameBytes)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq push_eq remove_eq succ_eq vec_ext bytes_eq findIdx_take)

theorem bind_ok {α β : Type} {x : Try α} {f : α → Try β} {y} (e : (x >>= f).run = some (.ok y)) :
    ∃ a, x.run = some (.ok a) ∧ (f a).run = some (.ok y) := by
  rw [ExceptT.run_bind] at e
  rcases hx : x.run with _ | a | a <;> rw [hx] at e
  · cases e
  · cases e
  · exact ⟨a, rfl, e⟩
theorem body_positions {s : Signer} {o : Opened} {y} (e : (o.body s).run = some (.ok y)) : y.1.positions = o.positions := by
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨_, -, e⟩ := bind_ok e
  cases e
  split <;> rfl
theorem bodies_positions {s : Signer} {o : Opened} {c b y} (e : (o.bodies s c b).run = some (.ok y)) : y.1.positions = o.positions := by
  obtain ⟨_, -, e⟩ := bind_ok e
  rw [show o.positions = (({ o with d := releaseDigest o.d c b }, []) : Opened × Bytes).1.positions from rfl]
  generalize (({ o with d := releaseDigest o.d c b }, []) : Opened × Bytes) = a at e ⊢
  generalize List.range c = l at e
  induction l generalizing a with
  | nil => cases e; rfl
  | cons _ l ih =>
    obtain ⟨a', e1, e⟩ := bind_ok e
    obtain ⟨z, e2, e1⟩ := bind_ok e1
    cases e1
    exact (ih _ e).trans (body_positions e2 :)
theorem step_positions {s : Signer} {o : Opened} {b y} (k : ℕ)
    (e : (if k = 1 then o.number s b else if k = 2 then o.release s b else o.next s b).run = some (.ok y)) : y.1.positions = o.positions := by
  split_ifs at e
  · obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e; rfl
  · obtain ⟨_, -, e⟩ := bind_ok e
    split at e <;> obtain ⟨_, -, e⟩ := bind_ok e <;> exact (bodies_positions e :)
  · obtain ⟨_, -, e⟩ := bind_ok e
    exact bodies_positions e
theorem wipe_eq (v : alloc.vec.Vec U8) : ∃ w, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) v = ok w := by
  obtain ⟨m, hm⟩ := Refine.Mldsa.each_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) v.val
  exact ⟨_, by rw [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]⟩

variable [X : frazil.Ext]
theorem sign_spec (hX : Real X) {P : Party} (hP : FitParty P) (A : Option Approval) (b : Slice U8) {x m'}
    (e : (memory P).sign P.signer A (bytes b.val) = some (x, m')) : Party.sign P A b ⦃ r P' => Matches Sent r x ∧ With P P' m' ⦄ := by
  have big := usize_big
  unfold Party.sign
  refine spec_bind (settle_spec hX hP b) ?_
  rintro ⟨r, Q⟩ ⟨hQ, hr⟩
  unfold Memory.sign at e
  rcases hx : (memory P).settle P.signer.share.group.profile 1024 (bytes b.val) with ⟨y, m⟩
  rw [hx] at e hQ hr
  rcases r with i | _
  swap
  · obtain ⟨rfl, rfl⟩ := hr
    cases e
    simpa [tryBranch, tryBack, Matches] using hQ
  obtain ⟨h1, h2, rfl, h4⟩ := hr
  dsimp only at hQ
  obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 11#usize) (by simp; omega))
  have hj : j.val = i.val + 11 := hj
  simp only [uncurry_apply_pair, tryBranch, ej, bind_tc_ok]
  by_cases z : i.val = b.val.length
  · rw [List.drop_of_length_le (by simp [z])] at e
    cases e
    rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
    simpa [ct.open_slice, Matches, Sent] using hQ
  have lt : i.val < b.val.length := by omega
  rw [List.drop_eq_getElem_cons (by simpa using lt)] at e h4
  simp only [List.length_drop, bytes_length] at e
  split
  swap
  · rw [if_pos (by scalar_tac)] at e
    cases e
    rw [if_pos (by scalar_tac)]
    simpa [Matches] using hQ
  have c : i.val + 11 ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega), Option.map_eq_some_iff] at e
  obtain ⟨⟨x', m₁⟩, e, e'⟩ := e
  cases e'
  obtain ⟨k, ek, hk⟩ := succ_eq i lt b.property
  obtain ⟨s, es, hs, ls⟩ := from_eq b k (by omega)
  generalize hkind : b.val[i.val] = kind at *
  have hb : (bytes b.val)[i.val]'(by simpa using lt) = byte kind := by simp [bytes, hkind]
  rw [← hk, ← hs, hb, byte_val, ← hQ.2.1] at e
  simp only [slice_index_eq _ _ lt, hkind, ek, es, bind_tc_ok]
  refine spec_bind (list_spec Q s (by omega)) fun o ho => ?_
  have fit := hQ.2.2
  have sh := hQ.same.share
  have sg : { P.signer with loads := (memory Q).loads } = Q.signer := by rw [hQ.2.1, hQ.same.signer]
  suffices h : _ ⦃ r P' => Matches Sent r x' ∧ With Q P' m₁.sweep ⦄ from spec_mono h fun ⟨_, _⟩ h => ⟨h.1, hQ.after h.2⟩
  simp only [Memory.answer, sg] at e
  rw [← sh] at e
  have k4 : kind.val < 4 := by rwa [hb] at h4
  let c (r : core.result.Result Unit Abort) := r ≠ .Ok () ∨ kind.val = 2 ∧ ¬ Q.signer.share.group.profile.chain
  refine spec_bind (Pₘ := fun y => y.2.2.1 = kind ∧ y.2.2.2.1 = o ∧ Matches (fun _ z => bytes y.2.1.val = z) y.2.2.2.2 x' ∧
    (∀ i ∈ o, i.val < y.1.lists.val.length) ∧ Same Q y.1 (memory y.1) ∧
    m₁ = (o.filter fun _ => c y.2.2.2.2).elim (memory y.1) (fun i => (memory y.1).close i.val) ∧
    Keeps Q.signer.share.group.profile Q.signer.share.me.val (memory Q) m₁) ?_ ?_
  · have same := Same.refl Q
    have keep := Keeps.refl fit.memory
    cases o with
    | none =>
      rw [show Memory.list .. = none from ho] at e
      dsimp only at e ⊢
      split
      · rw [if_neg fun z => z rfl] at e
        cases A with
        | none => cases e; simpa [Matches] using ⟨rfl, same, keep⟩
        | some A =>
          simp only [bind_assoc]
          refine spec_bind (start_spec hX fit A s) ?_
          rintro ⟨r, R, out⟩ h
          simp only [Option.elim, uncurry'_pair] at e h
          rcases hs : (memory Q).start Q.signer A (bytes s.val) with z | z <;> rw [hs] at e h <;> cases e
          · obtain ⟨rfl, rfl⟩ := h
            simpa [Matches] using ⟨rfl, same, keep⟩
          · obtain ⟨rfl, h1, h2, h3⟩ := h
            simpa [Matches] using ⟨rfl, h1, h2.2 ▸ h2, h2.2.symm, h3⟩
      · rename_i k0
        rw [if_pos fun z => k0 (UScalar.eq_of_val_eq (z.trans rfl))] at e
        cases e; simpa [Matches] using ⟨same, keep⟩
    | some n =>
      obtain ⟨hn, ho⟩ := ho
      rw [ho] at e
      dsimp only at e ⊢
      split
      · rw [if_pos (by rfl)] at e
        cases e
        simpa [Matches, c, hn] using ⟨rfl, same, rfl, close_keeps fit.memory _⟩
      rename_i k0
      rw [if_neg fun z => k0 (UScalar.eq_of_val_eq (z.trans rfl)), Option.map_eq_some_iff] at e
      obtain ⟨y, ey, e⟩ := e
      obtain ⟨t, et, ht, -⟩ := from_eq s 10#usize (by simp; omega)
      have mem : opened Q.lists.val[n.val] ∈ (memory Q).lists := List.mem_of_getElem? (lists_at Q hn)
      have fl := fit.memory.lists.2 _ mem
      rw [show (bytes s.val).drop 10 = bytes t.val from ht.symm] at ey
      have tail (call) (h : Answers Q.signer (.new U8) call (if kind.val = 1 then (opened Q.lists.val[n.val]).number Q.signer (bytes t.val) else
          if kind.val = 2 then (opened Q.lists.val[n.val]).release Q.signer (bytes t.val) else (opened Q.lists.val[n.val]).next Q.signer (bytes t.val))) :
          call ⦃ r l out => Matches (fun _ z => bytes out.val = z) r x' ∧
            m₁ = ((some n).filter fun _ => c r).elim (memory { Q with lists := Q.lists.set n l }) (fun i => (memory { Q with lists := Q.lists.set n l }).close i.val) ∧
            Keeps Q.signer.share.group.profile Q.signer.share.me.val (memory Q) m₁ ⦄ := by
        refine spec_mono (h y ey) ?_
        rintro ⟨r, l, out⟩ h
        have shut : (memory { Q with lists := Q.lists.set n l }).close n.val = (memory Q).close n.val := by
          simp [memory, Memory.close, List.map_set, List.eraseIdx_set_eq]
        rcases r with ⟨⟨⟩⟩ | e' <;> rcases y with e'' | y <;> simp only [uncurry'_pair] at h ⊢ <;> cases e
        · obtain ⟨g1, g2, -, g4⟩ := h
          refine ⟨by simpa [Matches] using g2, ?_⟩
          by_cases d : kind.val = 2 ∧ ¬ Q.signer.share.group.profile.chain
          · rw [if_pos d, Option.filter_some, if_pos (decide_eq_true (.inr d))]
            exact ⟨shut.symm, close_keeps fit.memory _⟩
          rw [if_neg d, Option.filter_some, if_neg (by simp only [decide_eq_true_eq, c, ne_eq, not_true, false_or]; exact d)]
          refine ⟨by simp [memory, List.map_set, g1], keeps_of fit.memory rfl fit.memory.store.2 ⟨by simpa using fit.memory.lists.1, fun u hu => ?_⟩ (.refl _)⟩
          rcases List.mem_or_eq_of_mem_set hu with hu | rfl
          · exact (fit.memory.sub (.refl _)).2 u hu
          · exact ⟨g4, step_positions _ ey ▸ fit.memory.lent _ mem⟩
        · rw [Option.filter_some, if_pos (decide_eq_true (.inl nofun))]
          exact ⟨h, shut.symm, close_keeps fit.memory _⟩
      have calls := releases_holds hX Q.signer _ t (.new U8) fit.signer fl (by simp)
      split <;> simp only [index_mut_eq _ _ hn, et, bind_tc_ok, uncurry_apply_pair, bind_assoc]
      · refine spec_bind (tail _ (numbers_holds hX Q.signer _ t (.new U8) fit.signer fl (by simp))) ?_
        rintro ⟨r, l, out⟩ h
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, h.1, by simpa using hn, ⟨rfl, rfl⟩, h.2⟩
      · refine spec_bind (tail _ calls.1) ?_
        rintro ⟨r, l, out⟩ h
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, h.1, by simpa using hn, ⟨rfl, rfl⟩, h.2⟩
      · rename_i k1 k2
        refine spec_bind (tail _ (by
          rw [if_neg fun z => k1 (UScalar.eq_of_val_eq (z.trans rfl)), if_neg fun z => k2 (UScalar.eq_of_val_eq (z.trans rfl))]; exact calls.2.1)) ?_
        rintro ⟨r, l, out⟩ h
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, h.1, by simpa using hn, ⟨rfl, rfl⟩, h.2⟩
  rintro ⟨R, out, k', o', r⟩ ⟨a1, a2, hr, ho, hs, hm, hk⟩
  obtain rfl : kind = k' := a1.symm
  obtain rfl : o = o' := a2.symm
  dsimp only at hr ho hs hm
  clear e
  have e2 : kind = view.RELEASE ↔ kind.val = 2 := by rw [UScalar.eq_equiv, release_val]
  have e : (if kind = view.RELEASE then ok (R, decide (¬ R.signer.share.group.profile.chain)) else ok (R, false)) =
      ok (R, decide (kind.val = 2 ∧ ¬ Q.signer.share.group.profile.chain)) := by
    rw [hs.share]; split <;> rename_i z
    exacts [by simp [e2.1 z], by simp [mt e2.2 z]]
  have e' : (do let b1 ← core.result.Result.is_err r; if b1 then ok true else ok (decide (kind.val = 2 ∧ ¬ Q.signer.share.group.profile.chain))) =
      ok (decide (c r)) := by rcases r with ⟨⟨⟩⟩ | _ <;> simp [core.result.Result.is_err, c]
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  rw [← bind_assoc, e', bind_tc_ok]
  refine spec_bind (Pₘ := fun T => Same Q T m₁) ?_ fun T hT => ?_
  · cases o with
    | none => exact (spec_ok _).2 (hm ▸ hs)
    | some i =>
      obtain ⟨w, ew, hw⟩ := remove_eq Global R.lists i (ho i rfl)
      by_cases d : c r
      · simp only [decide_eq_true d, if_true, ew, bind_tc_ok, uncurry_apply_pair, spec_ok]
        rw [hm, Option.filter_some, if_pos (decide_eq_true d)]
        exact hs.trans ⟨rfl, by simp only [memory, Memory.close, hw, List.eraseIdx_map, Option.elim]⟩
      · simp only [decide_eq_false d, Bool.false_eq_true, if_false, spec_ok]
        rw [hm, Option.filter_some, if_neg (by simpa only [decide_eq_true_eq] using d)]
        exact hs
  refine spec_bind (sweep_fit (hT.2 ▸ hk.fit)) fun U hU => ?_
  rw [hT.2] at hU
  have last := (hT.trans hU).fit fit (hk.trans (sweep_keeps hk.fit))
  obtain ⟨w, ew⟩ := wipe_eq out
  rcases matches_cases hr with ⟨e, rfl, rfl⟩ | ⟨_, y, rfl, rfl, h⟩
  · simpa [core.result.Result.is_err, ew, tryBack, Matches] using last
  · simpa [core.result.Result.is_err, Matches, ct.open_slice, Sent, h] using last

theorem signing : Signing := fun hX P hP => by
  refine ⟨?_, ?_, fun A b x m' => sign_spec hX hP A b⟩
  · have k := keeps_lists hP.memory (List.nil_sublist _)
    simp only [Party.withdraw, alloc.vec.Vec.clear, bind_tc_ok]
    exact spec_mono (sweep_fit (P := { P with lists := .new _ }) k.fit) fun R hR => Same.fit ⟨hR.1, hR.2⟩ hP (k.trans (sweep_keeps k.fit))
  · obtain ⟨s, es, hs⟩ := spec_imp_exists stocks_holds.1
    have fit (l : alloc.vec.Vec Load) (hl : l.val.Sublist P.signer.loads.val) : With { P with work := none, salt := none }
        { P with signer := { P.signer with loads := l }, work := none, salt := none, stock := s, lists := .new _ } ⟨[], [], l⟩ :=
      ⟨rfl, by simp [memory, hs], FitSigner.fewer hP.signer hl, by constructor <;> simp [memory, hs], nofun⟩
    simp only [Party.discard, es, alloc.vec.Vec.clear, bind_tc_ok]
    split
    · exact (spec_ok _).2 (fit _ (List.nil_sublist _))
    · exact (spec_ok _).2 (fit _ (.refl _))

end Refine.FrazilLarge.Holder
