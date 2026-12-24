import MoulinUnaided.Proof.Core.Blocks
/-! # The start of a batch -/
noncomputable section
namespace MoulinUnaided.Core
open Common Moulin Finset Classical Function
open scoped ENNReal
variable {O : Table} {Q : Caps} {J : Joint} {sid old : ℕ} {k : Size} {a : Slot → Vec 5 Fp × Vec 6 Fp} {pub : Slot → Digits}

/-- The public state after the call. -/
def Public.batched (p : Public) (sid old : ℕ) (k : Size) (pub : Slot → Digits) : Public :=
  { p.setBatch sid (old, k, pub, .started) with count := p.count + (0, 1) }
/-- The state after the call, for the signer's draws `β` and the simulator's draws `z`. -/
def Joint.batched (J : Joint) (sid old : ℕ) (k : Size) (a : Slot → Vec 5 Fp × Vec 6 Fp) (pub : Slot → Digits) (β : Fin 8 → Draw)
    (z : Auth × (Slot → Fin 768 → Fp)) : Joint :=
  ⟨J.p.batched sid old k pub, { J.n with ref := update J.n.ref sid z.1, tries := update J.n.tries sid fun j => ⟨z.2 j, 0, 0, 0, True⟩ },
    J.s, addBlocks J.box (List.ofFn fun b => (block sid k b, (β b).made k fun j => a (b, j)))⟩
/-- The core's batch from the draws `β`, the masks and the keys. -/
def batchOf (β : Fin 8 → Draw) (m : Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow)) : Batch :=
  ⟨m.1, m.2.1, fun a => let b := β a.1; ⟨b.1.1.nonce a.2, (b.1.2 a.2).1.E, (b.1.2 a.2).2, b.2 a.2, (m.2.2 a).1, (m.2.2 a).2⟩⟩
def liftedOf (β : Fin 8 → Draw) (k : Size) (a : Slot → Vec 5 Fp × Vec 6 Fp) (j : Slot) : Vec 5 Fq × Vec 6 Fq :=
  (IdealSigner.Attempt.make k ((β j.1).1.1.nonce j.2) 0 0 (a j) ((β j.1).2 j.2)).y
theorem made_y (β : Fin 8 → Draw) (j : Slot) : ((β j.1).made k (fun i => a (j.1, i)) j.2).y = liftedOf β k a j := by
  simp only [Draw.made, liftedOf, IdealSigner.Attempt.make]
theorem mean_real_batch {p : Public} (h : p.Batches Q sid old) (u : Secrets) (G : _ → ℝ≥0∞) :
    mean (real O Q (.batch sid old k a pub) (p, u)) G = mean (each 8 fun _ => Draw.law k) fun β => mean (unif _) fun m =>
      G (some (Field.load.of ((u.keying old).M - m.1) + Field.dw.of fun j =>
          packed (O (.expandA (p.key.getD default).1)) (liftedOf β k a j) - (m.2.2 j).1),
        p.batched sid old k pub,
        { u with batch := update u.batch sid (batchOf β m), y := update u.y sid (liftedOf β k a) }) := by
  simp only [real, answer, if_pos h, fix_bind, fix_sample, fix_call, fix_pure, PMF.pure_bind, mean_bind, mean_pure, Batch.law,
    pmf_bind, pmf_pure, Draw.law, Batch.first_total]
  refine congrArg (mean _) (funext fun β => congrArg (mean _) (funext fun m => ?_))
  refine (congrArg (mean · _) (fix_call O _)).trans ?_
  rw [mean_pure]
  rfl
theorem batch_refused {p : Public} (h : ¬ p.Batches Q sid old) :
    (∀ u, real O Q (.batch sid old k a pub) (p, u) = PMF.pure (none, p, u)) ∧
      ∀ n, simulate Q (.batch sid old k a pub) (p, n) = pure (none, p, n) :=
  ⟨fun u => by simp only [real, answer, if_neg h, fix_pure], fun n => by simp only [simulate, if_neg h]⟩
theorem Joint.Facts.new_block (F : J.Facts O Q) (h : J.p.batch sid = none) (k : Size) (b : Fin 8) :
    J.box.blocks.lookup (block sid k b) = none := by
  rw [List.lookup_eq_none_iff]
  intro x hx
  obtain ⟨i, b', e, c⟩ := F.blocks.2 x hx
  rw [bne_iff_ne]
  rintro e'
  rw [← e'] at e
  have : i = sid := by simp only [block] at e; omega
  rw [this, h] at c; cases c
theorem both_batch (F : J.Facts O Q) (h : J.p.Batches Q sid old) :
    both O Q (.batch sid old k a pub) J = (each 8 fun _ => Draw.law k).bind fun β => (unif _).map fun z =>
      (some (Field.load.of (z.1 - (J.n.keying old).ref) + Field.dw.of z.2), J.batched sid old k a pub β z) := by
  have e : (srv O Q J.s (each 8 fun b => call (IdealSigner.Call.block (block sid k b) fun j => a (b, j))) J.box).map Prod.snd =
      (each 8 fun _ => Draw.law k).map fun β => addBlocks J.box (List.ofFn fun b => (block sid k b, (β b).made k fun j => a (b, j))) :=
    srv_blocks (O := O) (Q := Q) (s := J.s) k (fun b : Fin 8 => 8 * sid + b) (fun b b' c => Fin.ext (by simpa using c))
    (fun b j => a (b, j)) J.box (by rw [F.kept_key h.2.1]; rfl) (F.new_block h.1 k)
    (by rw [F.blocks.1]; have := h.2.2; show _ ≤ 8 * Q.batches; omega)
  rw [both_eq]
  simp only [simulate, if_pos h]
  rw [srv_bind, PMF.map_bind]
  let kf (σ' : IdealSigner.State) := (unif (Auth × (Slot → Fin 768 → Fp))).map fun z =>
    (some (Field.load.of (z.1 - (J.n.keying old).ref) + Field.dw.of z.2), (⟨(J.batched sid old k a pub default z).p,
      (J.batched sid old k a pub default z).n, J.s, σ'⟩ : Joint))
  refine Eq.trans (congrArg _ (funext fun r => (?_ : _ = kf r.2))) ((PMF.bind_map _ Prod.snd kf).symm.trans ?_)
  · rw [srv_bind, srv_sample, PMF.bind_map, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (PMF.bind_pure_comp ..)
    rw [comp_apply, srv_pure, PMF.pure_map]; rfl
  · rw [e, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun β => rfl)

section
variable (F : J.Facts O Q) (h : J.p.Batches Q sid old) (β : Fin 8 → Draw) (z : Auth × (Slot → Fin 768 → Fp))
theorem Joint.batch_batched : (J.batched sid old k a pub β z).p.batch sid = some (old, k, pub, .started) := update_self ..
theorem Joint.batch_other {i : ℕ} (e : i ≠ sid) : (J.batched sid old k a pub β z).p.batch i = J.p.batch i := update_of_ne e ..
theorem Joint.attempt_other {i : ℕ} (e : i ≠ sid) (k' b j) :
    (J.batched sid old k a pub β z).box.attempt (block i k' b) j = J.box.attempt (block i k' b) j := by
  simp only [IdealSigner.State.attempt, Joint.batched, addBlocks, List.lookup_append]
  rw [(lookup_ofFn _ (fun b b' c => (block_inj c).2) _).2 _ fun b' c => e (block_inj c).1, Option.or_none]
theorem Joint.size_other {i : ℕ} (e : i ≠ sid) : (J.batched sid old k a pub β z).size i = J.size i := by
  rw [Joint.size, Joint.batch_other β z e]; rfl
theorem Joint.held_other {i : ℕ} (e : i ≠ sid) : (J.batched sid old k a pub β z).held i = J.held i := by
  funext j; rw [Joint.held, Joint.size_other β z e, Joint.attempt_other β z e]; rfl
theorem Joint.notes_other {i : ℕ} (e : i ≠ sid) : (J.batched sid old k a pub β z).n.tries i = J.n.tries i ∧
    (J.batched sid old k a pub β z).n.ref i = J.n.ref i := ⟨update_of_ne e .., update_of_ne e ..⟩
theorem Joint.batch_same {i : ℕ} (e : i ≠ sid) (χ Δ) : (J.batched sid old k a pub β z).batch O χ i Δ = J.batch O χ i Δ := by
  have c : (J.batched sid old k a pub β z).keys i = J.keys i := by
    funext j K
    have c : (J.batched sid old k a pub β z).Clean i j = J.Clean i j := by
      rw [Joint.Clean, Joint.size_other β z e, Joint.held_other β z e, (Joint.notes_other β z e).1]; rfl
    rw [Joint.keys, c, (Joint.notes_other β z e).1]; rfl
  rw [Joint.batch, c, Joint.held_other β z e, (Joint.notes_other β z e).1, (Joint.notes_other β z e).2]; rfl
include F h
theorem Joint.attempt_batched (j : Slot) :
    (J.batched sid old k a pub β z).box.attempt (block sid k j.1) j.2 = some ((β j.1).made k (fun i => a (j.1, i)) j.2) := by
  simp only [IdealSigner.State.attempt, Joint.batched, addBlocks, List.lookup_append, F.new_block h.1, Option.none_or]
  rw [(lookup_ofFn _ (fun b b' c => (block_inj c).2) _).1]; rfl
theorem Joint.held_batched (j : Slot) : (J.batched sid old k a pub β z).held sid j = (β j.1).made k (fun i => a (j.1, i)) j.2 := by
  rw [Joint.held, Joint.size_of (Joint.batch_batched β z), Joint.attempt_batched F h]; rfl
theorem Joint.Facts.batched :
    (J.batched sid old k a pub β z).Facts O Q ∧ budget Q (J.batched sid old k a pub β z).p + 0 ≤ budget Q J.p := by
  have fresh := F.idle sid (by rw [h.1]; nofun)
  have made : J.p.made = true := by
    by_contra n
    obtain ⟨g, hg⟩ := h.2.1
    rw [(F.blank (by simpa using n)).2.2.2.2.2 old] at hg; cases hg
  have cnt : (J.batched sid old k a pub β z).p.count.2 = J.p.count.2 + 1 := rfl
  refine ⟨{ F with
    caps := ⟨F.caps.1, h.2.2⟩, blank := fun c => absurd (made.symm.trans c) (by simp)
    blocks := ⟨?_, fun y hy => ?_⟩, idle := fun i c j => ?_, batch := fun i old' k' pub' st' c => ?_, log := ⟨F.log.1, ?_⟩ }, ?_⟩
  · simp only [cnt, Joint.batched, addBlocks, List.length_append, List.length_ofFn, F.blocks.1]; rfl
  · rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨i, b, e, c⟩ := F.blocks.2 y hy
      refine ⟨i, b, e, ?_⟩
      by_cases e : i = sid
      · rw [e, Joint.batch_batched]; rfl
      · rwa [Joint.batch_other β z e]
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hy
      exact ⟨sid, b, rfl, by rw [Joint.batch_batched]; rfl⟩
  · by_cases e : i = sid
    · subst e; exact fresh j
    · rw [Joint.batch_other β z e] at c; exact F.idle i c j
  · by_cases e : i = sid
    · subst e
      cases (Joint.batch_batched β z).symm.trans c
      exact ⟨h.2.1, fun j => by rw [Joint.attempt_batched F h]; rfl, fun _ j => by rw [Joint.held_batched F h]; rfl, nofun⟩
    · rw [Joint.batch_other β z e] at c
      obtain ⟨h1, h2, h3, h4⟩ := F.batch _ _ _ _ _ c
      refine ⟨h1, fun j => by rw [Joint.attempt_other β z e]; exact h2 j, by rw [Joint.held_other β z e]; exact h3,
        fun d dw c => ⟨by rw [(Joint.notes_other β z e).2]; exact (h4 d dw c).1, fun j => ?_⟩⟩
      have v : (J.batched sid old k a pub β z).trueV i = J.trueV i := by
        funext j c; rw [Joint.trueV, Joint.size_other β z e, Joint.held_other β z e]; rfl
      rw [Joint.Fits, v, Joint.held_other β z e, (Joint.notes_other β z e).1]
      exact (h4 d dw c).2 j
  · have u : (J.batched sid old k a pub β z).p.unopened + 0 ≤ J.p.unopened + 32 :=
      tsum_le_of_at sid (fun j hj => by rw [Joint.batch_other β z hj]; rfl) (by
        rw [h.1, Joint.batch_batched, add_zero]
        simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false, zero_add]
        exact_mod_cast card_le_univ _)
    rw [cnt, Nat.cast_add_one, mul_add, mul_one]
    exact (add_le_add le_rfl (le_self_add.trans u)).trans ((add_assoc ..).symm.trans_le (add_le_add F.log.2 le_rfl))
  · have u : ∑' j, batchCredit Q (J.batched sid old k a pub β z).p j + 0 ≤ ∑' j, batchCredit Q J.p j + (Q.names + 1) :=
      tsum_le_of_at sid (fun j hj => by rw [batchCredit, Joint.batch_other β z hj]; rfl) (by
        rw [batchCredit, batchCredit, h.1, Joint.batch_batched, add_zero]
        simp only [if_true, zero_add]
        have : (J.batched sid old k a pub β z).p.tries sid = J.p.tries sid := rfl
        simp only [this, fresh, ne_eq, not_true, and_false, filter_false, card_empty, Nat.cast_zero, add_zero, le_refl])
    have e : Q.batches - J.p.count.2 = (Q.batches - (J.p.count.2 + 1)) + 1 := by have := h.2.2; omega
    rw [budget, budget, cnt, e, add_assoc]
    refine (add_le_add le_rfl u).trans (le_of_eq ?_)
    show (if J.p.made then 0 else 2 * Q.names) + (2 * Q.names + 1) * (Q.resharings - J.p.count.1 : ℕ) + _ +
      (Q.attempts - J.p.signed.length : ℕ) + ∑' sid, keyingCredit Q (J.p.keying sid) + _ = _
    push_cast; ring
end

/-- The core's masks, from the simulator's draws and the noise. -/
def masksEquiv (K : Auth) (w : Slot → Fin 768 → Fp) : Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow) ≃
    (Auth × (Slot → Fin 768 → Fp)) × (Fin 982 → F) × (Slot → Keys AttemptRow) where
  toFun m := ((K - m.1, fun j => w j - (m.2.2 j).1), m.2.1, fun j => (m.2.2 j).2)
  invFun x := (K - x.1.1, x.2.1, fun j => (w j - x.1.2 j, x.2.2 j))
  left_inv m := by simp
  right_inv x := by simp
theorem mean_four {α β γ δ ε : Type} (p : PMF α) (p' : PMF β) (r : PMF γ) (r' : PMF δ) (t : PMF ε) (g : α → β → γ → δ → ε → ℝ≥0∞) :
    (mean p fun a => mean p' fun b => mean r fun c => mean r' fun d => mean t fun e => g a b c d e) =
      mean r fun c => mean r' fun d => mean p fun a => mean p' fun b => mean t fun e => g a b c d e := by
  simp only [mean_comm p' r, mean_comm p r, mean_comm p' r', mean_comm p r']

theorem step_batch (sid old k a pub) : Step (.batch sid old k a pub) := fun O Q => by
  refine ⟨fun J F ν G hG => ?_, fun J F => ?_, fun p u u' h G hG => ?_⟩
  · by_cases h : J.p.Batches Q sid old
    · rw [both_batch F h, mean_bind]
      simp only [mean_real_batch h, mean_map]
      refine le_trans ?_ (le_trans (mean_mono _ fun β _ => mean_mono _ fun z _ => le_after O hG ν sid (_, _)) le_self_add)
      rw [mean_unif_prod]
      simp only [mean_unif_prod (α := Moulin.F), mean_unif_prod (α := KeyingKeys)]
      refine le_trans ?_ (mean_four ..).le
      refine mean_mono _ fun χ _ => mean_mono _ fun kk _ => mean_le _ fun B _ => mean_mono _ fun β _ => le_of_eq ?_
      rw [← mean_unif_prod fun x : (Auth × (Slot → Fin 768 → Fp)) × (Fin 982 → Moulin.F) × (Slot → Keys AttemptRow) =>
        G (some (Field.load.of (x.1.1 - (J.n.keying old).ref) + Field.dw.of x.1.2), (J.batched sid old k a pub β x.1).p,
          (J.batched sid old k a pub β x.1).plus O χ (update ν sid (kk, x.2))),
        ← mean_unif_congr (masksEquiv (authOf J.s χ) fun j => packed (J.A O) (liftedOf β k a j))]
      refine congrArg _ (funext fun m => ?_)
      rw [show ((J.plus O χ (update ν (Call.sid (.batch sid old k a pub)) (kk, B))).keying old).M - m.1 =
        authOf J.s χ - m.1 - (J.n.keying old).ref from sub_right_comm ..]
      have fresh := F.idle sid (by rw [h.1]; nofun)
      refine hG.agree _ _ _ _ { s := rfl, wide := fun _ _ _ => rfl, keying := fun i g _ => ?_, batch := fun i g hg => ?_ }
      · have this (B B') : (update ν sid (kk, B) i).1 = (update ν sid (kk, B') i).1 := by
          by_cases e : i = sid
          · subst e; simp only [update_self]
          · simp only [update_of_ne e]
        show (J.keying O χ i (update ν sid (kk, B) i).1).Same g (J.keying O χ i _)
        rw [this]; exact .rfl' ..
      · by_cases e : i = sid
        · subst e
          simp only [Joint.plus, update_self, Joint.batch, Joint.held_batched F h, made_y]
          refine ⟨?_, fun _ => rfl, trivial, fun j => ⟨rfl, rfl, rfl, ?_, ?_⟩⟩
          · simp only [Joint.batched, update_self, masksEquiv, Equiv.coe_fn_mk, sub_sub_cancel]; rfl
          · simp only [Joint.batched, update_self, masksEquiv, Equiv.coe_fn_mk]
            exact (sub_sub_cancel _ _).symm
          · have : ∀ z, (J.batched i old k a pub β z).p.tries i j = .fresh := fun _ => fresh j
            simp only [Joint.keys, this, show (J.p.batched i old k pub).tries i j = .fresh from fresh j]; rfl
        · simp only [Joint.plus, Call.sid, update_of_ne e, Joint.batch_same β _ e, Joint.held_other β _ e]
          exact ⟨trivial, fun _ => trivial, trivial, fun _ => .rfl' ..⟩
    · have hb : both O Q (.batch sid old k a pub) J = PMF.pure (none, J) := by
        rw [both_eq, (batch_refused (O := O) h).2, srv_pure, PMF.pure_map]
      exact couples_of_refused O Q J ν hG none (batch_refused h).1 hb
  · by_cases h : J.p.Batches Q sid old
    · intro r hr
      rw [both_batch F h, PMF.mem_support_bind_iff] at hr
      obtain ⟨β, -, hr⟩ := hr
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact F.batched h β z
    · exact keeps_of_refused F (by rw [both_eq, (batch_refused (O := O) h).2, srv_pure, PMF.pure_map]) rfl
  · by_cases c : p.Batches Q sid old
    · obtain ⟨g, hg⟩ := c.2.1
      have o := h.keying old _ hg
      rw [mean_real_batch c, mean_real_batch c, o.1]
      refine congrArg _ (funext fun β => congrArg _ (funext fun m => hG.agree _ _ _ _
        { h with batch := fun i x hx => ?_, wide := fun i x hx => ?_ }))
      · by_cases e : i = sid
        · subst e; simp only [update_self]; exact ⟨trivial, fun _ => trivial, trivial, fun _ => .rfl' ..⟩
        · simp only [update_of_ne e]; exact h.batch i x ((update_of_ne e ..).symm.trans hx)
      · by_cases e : i = sid
        · subst e; cases (update_self ..).symm.trans hx; exact o.2.2.2.1
        · exact h.wide i x ((update_of_ne e ..).symm.trans hx)
    · rw [(batch_refused c).1, (batch_refused c).1, mean_pure, mean_pure]; exact hG.agree _ _ _ _ h
end MoulinUnaided.Core
