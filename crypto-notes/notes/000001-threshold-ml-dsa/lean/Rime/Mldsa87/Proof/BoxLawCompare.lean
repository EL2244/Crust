import Rime.Mldsa87.Proof.BoxLawInv
import Rime.Proof.Box.RenyiEach
open Common.Hop Common.Hop.Moment
noncomputable section
namespace Rime.Mldsa87.Box.Law
open Classical Finset Function Shared.Games Common
open Rime.Core (Lands Mom xp xp_le_one xp_mono xp_zero moment_xp moment_each_xp moment_bind_le)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  {l l' : Box.Law} {a cw cf cp : ℝ}
structure Charges (ρ : Row) (z : ℕ) (l l' : Box.Law) (a cw cf cp : ℝ) : Prop where
  order : 1 < a
  signs : 0 ≤ cw ∧ 0 ≤ cf ∧ ρ.honest z * cf ≤ cp
  w : ∀ A, Both ρ A → moment a (imageLaw ρ l A) (imageLaw ρ l' A) 1 ≤ xp cw
  flag : ∀ A c N Y, Both ρ A → admissible ρ.filt c → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N → (∃ v, Y v) →
    moment a (flag ρ l A c N Y) (flag ρ l' A c N Y) 1 ≤ xp cf
  plan : ∀ A c (H : Finset (Fin ρ.n)) N Y i, Both ρ A → admissible ρ.filt c → ρ.t - z ≤ #H → #H ≤ ρ.honest z →
    (∀ j ∈ H, keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (N j)) → i ∈ H → (∃ v, Y i v) → (∀ j ∈ H, j ≠ i → ∃ w, Y j = (· = w)) →
    moment a (planLaw l A c H N Y) (planLaw l' A c H N Y) 1 ≤ xp cp
theorem encode_onto (d : Mldsa87.Bound 13) : ∃ v, encode 13 v = d := by
  refine ⟨fun i => (((d i).val * 2 ^ 13 : ℕ) : Fq), funext fun i => Fin.ext ?_⟩
  have h : (d i).val < 1024 := (d i).2
  have e : (d i).val * 2 ^ 13 < q := by unfold q; omega
  simp only [encode, Fin.val_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt e]
  rw [Nat.mul_div_cancel _ (by norm_num)]; exact Nat.mod_eq_of_lt (d i).2
theorem cell_some (x : Img ρ) (A k u) : ∃ v, x.cell O A k u v := by
  cases x with
  | plain _ w => exact ⟨w k, rfl⟩
  | lead _ d => obtain ⟨v, e⟩ := encode_onto (d k); exact ⟨v + mix u (O.gad A), by simp only [Img.cell, add_sub_cancel_right, e]⟩
  | mute => exact ⟨0, trivial⟩
theorem one_le_xp {x : ℝ} (h : 0 ≤ x) : 1 ≤ xp x := xp_zero ▸ xp_mono h
theorem pays {β : Type} {P P' : PMF β} {x : ℝ} (h : moment a P P' 1 ≤ xp x) {w : β → ℝ≥0∞} (hw : ∀ r, w r ≤ xp (-x)) :
    moment a P P' w ≤ 1 := (moment_mono _ _ _ hw).trans (moment_xp h (by linarith))
theorem pre {Z β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (ha : 1 < a) {p : Prog Z V γ} {P : γ → Prop} (hp : Lands ν P p)
    {k k' : γ → Prog Z V β} {w : β → ℝ≥0∞} (h : ∀ b, P b → Mom ν a (k b) (k' b) w 1) : Mom ν a (p >>= k) (p >>= k') w 1 :=
  Mom.bind ha (u := fun b => if P b then 1 else ⊤) (Mom.same ha (hp.mono fun _ e => (if_pos e).le)) fun b => by
    by_cases e : P b
    · simpa only [if_pos e] using h b e
    · exact fun _ => by simp only [if_neg e, le_top]
variable {s : St ρ W} {n tk : Fin W.qC} {mu : Dig} {i : Fin ρ.n} {x : Slot ρ W}
theorem Charges.plus (H : Charges ρ #W.C l l' a cw cf cp) : 0 ≤ cp := (mul_nonneg (Nat.cast_nonneg _) H.signs.2.1).trans H.signs.2.2
theorem tosses_le (H : Charges ρ #W.C l l' a cw cf cp) {α : Type} (p : Fin ρ.K → Option α) (c : α → Challenge) {A N} {Y : Fin ρ.K → Vec 8 Fq → Prop}
    (hA : Both ρ A) (hc : ∀ k y, p k = some y → admissible ρ.filt (c y)) (hN : keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N)
    (hY : ∀ k, ∃ v, Y k v) : moment a (each ρ.K fun k => (p k).elim (pure false) fun y => flag ρ l A (c y) N (Y k))
      (each ρ.K fun k => (p k).elim (pure false) fun y => flag ρ l' A (c y) N (Y k)) 1 ≤ xp (ρ.K * cf) :=
  moment_each_xp H.order fun k => by
    rcases e : p k with _ | y
    exacts [(Core.moment_one H.order _).trans (one_le_xp H.signs.2.1), H.flag _ _ _ _ hA (hc k y e) hN (hY k)]
theorem reply_le (H : Charges ρ #W.C l l' a cw cf cp) (ok : Inv s) (h : s.book.may n tk mu = some (i, x)) (hl : ¬ s.lost) (u y p)
    (hp : ∀ k z, p k = some z → admissible ρ.filt z.c) : moment a (reply O l s n tk mu i x u y p) (reply O l' s n tk mu i x u y p)
      (fun r => xp (total cw cf cp s - total cw cf cp r.2)) ≤ 1 := by
  obtain ⟨-, hs, -, hn, -⟩ := Book.may_iff.1 h
  obtain ⟨ht, hi, -⟩ := ok.book.may_seat h
  have rise := fun s' => total_rise (s := s) (s' := s') H.signs.1 H.signs.2.1 H.plus
  let s₁ (q : Plan ρ) := noted s (s.book.give n x (.inl (tk, mu)) (fun k => (q k).1 i) y) (update s.x.plan (tk, mu) (some q))
  have sub (q) : #(lone s) + 0 ≤ #(lone (s₁ q)) := card_le_card (lone_note ok hn (c := .inl (tk, mu)) (f := fun k => (q k).1 i)
    (b := s.book.give n x (.inl (tk, mu)) (fun k => (q k).1 i) y) rfl rfl _).1
  have more (q) : plans (s₁ q) = insert (tk, mu) (plans s) := by
    ext z; rw [mem_insert, plans, plans, mem_filter, mem_filter]
    by_cases e : z = (tk, mu)
    · exact ⟨fun _ => .inl e, fun _ => ⟨mem_univ _, by rw [e, show (s₁ q).x.plan (tk, mu) = some q from update_self ..]; rfl⟩⟩
    · rw [show (s₁ q).x.plan z = s.x.plan z from update_of_ne e ..]; exact ⟨.inr, (·.resolve_left e)⟩
  by_cases k : (x.full s.x.img tk).isSome
  · rw [reply, reply, if_pos k, if_pos k]
    refine (moment_map H.order ..).trans ?_
    change moment a _ _ (fun q => xp (total cw cf cp s - total cw cf cp (s₁ q))) ≤ 1
    rcases e : s.x.plan (tk, mu) with _ | q
    · have up (q) : #(plans s) + 1 ≤ #(plans (s₁ q)) := by
        rw [more, card_insert_of_notMem fun u => by have := (mem_filter.1 u).2; rw [e] at this; cases this]
      refine pays (x := ρ.K * cp) (moment_each_xp H.order fun k' => ?_) fun q => xp_mono
        ((rise (s₁ q) 0 1 0 le_rfl (up q) (sub q)).trans (by simp))
      rcases e' : p k' with _ | z
      · exact (Core.moment_one H.order _).trans (one_le_xp H.plus)
      obtain ⟨j, hj, hL, hm⟩ := ok.book.slot tk x hs
      refine (moment_map H.order ..).trans (H.plan _ _ _ _ _ j (ok.good hl) (hp k' z e') (Book.card_honest _).1
        (Book.card_honest _).2 (fun m hm => ok.share ht hm) hL.1 (cell_some ..) fun m hm ne => ?_)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 k
      obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true (Option.filter_eq_some_iff.1 hd).2 m hm)
      obtain ⟨R, w, ew⟩ := ok.plain t m x.S (ok.book.mate tk x m t hs et) fun v => ne (v.unique hL)
      exact ⟨w k', by simp only [et, Option.elim, ew]; rfl⟩
    · exact pays (x := 0) ((Core.moment_one H.order _).trans xp_zero.ge) fun q => xp_mono ((rise (s₁ q) 0 0 0 le_rfl
        (card_le_card ((subset_insert ..).trans (more q).ge)) (sub q)).trans (by simp))
  · rw [reply, reply, if_neg k, if_neg k]
    refine (moment_map H.order ..).trans ?_
    change moment a _ _ (fun f => xp (total cw cf cp s - total cw cf cp (noted s (s.book.note n (.inl (tk, mu)) f) s.x.plan))) ≤ 1
    refine pays (tosses_le H p (·.c) (ok.good hl) hp (ok.share ht hi) fun _ => cell_some ..) fun f => xp_mono
      ((rise (noted s (s.book.note n (.inl (tk, mu)) f) s.x.plan) 0 0 1 le_rfl le_rfl
        ((lone_note ok hn (b := s.book.note n (.inl (tk, mu)) f) rfl rfl s.x.plan).2 ?_)).trans (by simp))
    rintro ⟨_, e, v⟩; rw [hs] at e; cases e; exact k v
theorem step_le (H : Charges ρ #W.C l l' a cw cf cp) (c : Call ρ W) (ok : Inv s) : Mom Deep.law a (staging C' O l c s)
    (staging C' O l' c s) (fun r => xp (total cw cf cp s - total cw cf cp r.2)) 1 := by
  have all {β : Type} (p : D ρ W β) := Lands.all (ν := Deep.law) (P := fun _ => True) p fun _ => trivial
  have rise := fun s' => total_rise (s := s) (s' := s') H.signs.1 H.signs.2.1 H.plus
  have same {β : Type} {r : β} {s' : St ρ W} (h : total cw cf cp s - total cw cf cp s' ≤ 0) :
      Mom Deep.law a (pure (r, s') : D ρ W _) (pure (r, s')) (fun r : β × St ρ W => xp (total cw cf cp s - total cw cf cp r.2)) 1 := Mom.same H.order (Lands.pure (xp_le_one h))
  cases c with
  | commit i S =>
    rcases h : s.fresh i S with _ | n <;> simp only [staging, h]
    · exact same (sub_self _).le
    obtain ⟨hf, hl, -⟩ := fresh_some h
    refine pre H.order (all _) fun b _ => ?_
    split_ifs
    · refine same ((rise { s with book := s.book.made n none } 0 0 0 (Nat.le_succ _) le_rfl ?_).trans (by simp))
      have := lone_made ok hf (x := none) (l := s.lost) (y := s.x.img n)
      simp only [made, update_eq_self] at this; exact (congrArg card this).ge
    refine Mom.map H.order (Mom.sample H.order (pays (x := ρ.K * cw) ?_ fun r => xp_mono
      ((rise (made s n _ _ r.2) 1 0 0 le_rfl le_rfl (congrArg card (lone_made ok hf)).ge).trans (by simp))))
    unfold makeLaw; split_ifs
    · exact (Core.moment_one H.order _).trans (one_le_xp (mul_nonneg (Nat.cast_nonneg _) H.signs.1))
    · refine (moment_bind_le H.order (d := xp (ρ.K * cw)) (Core.moment_one H.order _) fun R => ?_).trans (one_mul _).le
      exact (moment_map H.order _ _ _ 1).trans (moment_each_xp H.order fun _ => H.w _ (ok.good hl))
  | ask n tk mu =>
    rcases h : (s.book.may n tk mu).filter (fun _ => ¬ s.lost) with _ | ⟨i, x⟩ <;> simp only [staging, h]
    · exact same (sub_self _).le
    refine pre H.order (all _) fun u _ => ?_
    rcases u with _ | u
    · exact same (sub_self _).le
    refine pre H.order (all _) fun b _ => ?_
    split_ifs
    · exact same (sub_self _).le
    · exact pre H.order (lands_picked _ _ _ _ _) fun p hp => Mom.sample H.order (reply_le O H ok (may_some h).1 (may_some h).2 u _ _ hp)
  | askOff n ct c =>
    rcases h : (s.book.mayOff n ct).filter (fun _ => ¬ s.lost) with _ | ⟨i, S⟩ <;> simp only [staging, h]
    · exact same (sub_self _).le
    obtain ⟨m, hl⟩ := Option.filter_eq_some_iff.1 h
    obtain ⟨ht, -, hn, -⟩ := Book.mayOff_iff.1 m
    refine pre H.order (all _) fun b _ => ?_
    split_ifs
    · exact same (sub_self _).le
    · exact Mom.map H.order (Mom.sample H.order (pays (tosses_le H _ id (ok.good (of_decide_eq_true hl))
        (fun _ _ e => (Option.filter_eq_some_iff.1 e).2) (ok.share ht (ok.book.tok n _ ht).2) fun _ => cell_some ..) fun f => xp_mono
        ((rise (noted s (s.book.note n (.inr ct) f) s.x.plan) 0 0 1 le_rfl le_rfl
          ((lone_note ok hn (b := s.book.note n (.inr ct) f) rfl rfl s.x.plan).2 id)).trans (by simp))))
  | _ => exact Mom.same H.order ((ok.common C' _).mono fun _ h => xp_le_one (by rw [h.2, sub_self]))
theorem compare (T : Tools) (H : Charges ρ #W.C l l' a cw cf cp) (B : Caller ρ W) : (staged C' O l).chance B ≤
    Real.exp (ρ.K * (W.qC * cw + W.qS * cp) / a) * (staged C' O l').chance B ^ (1 - 1 / a) := by
  have all {β : Type} (p : D ρ W β) := Lands.all (ν := Deep.law) (P := fun _ => True) p fun _ => trivial
  have := Core.renyi_on T H.order (ν := Deep.law) (f := opening true (Both ρ) ⟨fun _ => .mute, fun _ => none⟩)
    (fun o s => s.ending (fun y => deep (.f y)) o) (total cw cf cp) Inv 0 _ (Mom.same H.order (Lands.all _ fun _ => xp_zero.ge))
    ((all _).bind fun i _ => (all _).bind fun _ _ => (all _).bind fun _ _ => Lands.pure
      ⟨⟨Book.ok_empty, fun h => by simpa using h, nofun, nofun, nofun, Nat.zero_le _, nofun⟩, by
        have := H.signs.1; have := H.signs.2.1; have := H.plus; unfold total; positivity⟩)
    (fun c _ => keeps C' O l' c) (fun c _ => step_le C' O H c) (fun _ h => total_cap h H.signs.1 H.signs.2.1 H.signs.2.2) B
  rwa [zero_add] at this
end Rime.Mldsa87.Box.Law
