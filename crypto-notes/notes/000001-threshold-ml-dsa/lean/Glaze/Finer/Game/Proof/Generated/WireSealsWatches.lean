import Glaze.Finer.Game.Proof.Generated.WireSealsWatchesCount
-- A copy of `Glaze.Game.Proof.Generated.WireSealsWatches` for cells of 11 bits and more signers.
/-! # A first message seldom repeats or was named before -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
namespace Watching
open Hybrid Hybrid.Count Costing Plant.Order
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr j Q : ℕ} {z z' : Stock π R₀}

/-- The coins whose digests the table holds. -/
def coins (t : Tabs Γ) : Set (Party Γ.ρ × B32) := {p | t.five (.inr (.coin p.1 p.2)) ≠ none}
theorem read_five {t : Tabs Γ} {y r} (h : r ∈ (t.read y).support) : r.2.five = t.five := by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
theorem keyAt_five {t : Tabs Γ} {x s r} (h : r ∈ (t.keyAt C j z x s).support) : r.2.five = t.five := by
  unfold Tabs.keyAt at h
  by_cases c : (j = 2 ∨ j = 3) ∧ Hidden C z x
  · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (r ∈ PMF.support ·) (if_pos c)).mp h); rfl
  · exact read_five (y := point C z x s) ((congrArg (r ∈ PMF.support ·) (if_neg c)).mp h)
theorem low_coins (y t) : ∀ r ∈ (low C j z y t).support, (coins r.2).encard ≤ (coins t).encard + coinChan y := by
  have same {t' : Tabs Γ} (e : t'.five = t.five) : (coins t').encard ≤ (coins t).encard + coinChan y := by rw [coins, e]; exact le_self_add
  intro r h
  cases y with
  | hash y =>
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have e := (mem_ro _ ha).1
    by_cases c : ∃ i x, y = .inr (.coin i x)
    · obtain ⟨i, x, rfl⟩ := c
      refine (Set.encard_le_encard fun p hp => ?_).trans (Set.encard_insert_le _ (i, x))
      by_cases q : p = (i, x)
      · exact .inl q
      · have hp : .inr (.coin p.1 p.2) ∈ Tab.dom a.2 := hp
        rw [e, Tab.dom_update] at hp
        exact .inr (hp.resolve_left fun f => q (by simp only [Sum.inr.injEq, Ora₅.coin.injEq] at f; exact Prod.ext f.1 f.2))
    · refine (Set.encard_le_encard fun p hp => ?_).trans le_self_add
      have hp : .inr (.coin p.1 p.2) ∈ Tab.dom a.2 := hp
      rw [e, Tab.dom_update] at hp
      exact hp.resolve_left fun f => c ⟨p.1, p.2, f.symm⟩
  | pub y => exact same (read_five h)
  | key x s =>
    simp only [low] at h; split at h
    · cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl
    · exact same (keyAt_five h)
  | hid x u =>
    simp only [low] at h; split at h
    · cases (PMF.mem_support_pure_iff ..).1 h; exact same rfl
    · split at h
      · obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
        exact same (by dsimp only; split <;> rfl)
      · obtain ⟨a, ha, h⟩ := (PMF.mem_support_bind_iff ..).1 h
        refine same (Eq.trans ?_ ((keyAt_five ha).trans (by split <;> rfl)))
        cases u <;> exact read_five h
theorem paid_coins {α : Type} {p : OnChan Γ α} {m : ℕ} (hp : Paid coinChan p m) (t) :
    ∀ r ∈ (lawWith (low C j z) p t).support, (coins r.2).encard ≤ (coins t).encard + m := fun r hr => by
  obtain ⟨m', h⟩ := Paid.inv (Inv := fun m' s => (coins s).encard + m' ≤ (coins t).encard + m) (fun x s m' l i r hr => by
    refine le_trans ?_ i
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_sub_cancel_left, Nat.cast_add, ← add_assoc]
    exact add_le_add_left (low_coins x s r hr) _) hp le_rfl r hr
  exact le_self_add.trans h

theorem toss_risk (i : Party Γ.ρ) {t : Tabs Γ} (ht : (coins t).encard ≤ Q) {S : Finset (Party Γ.ρ × Dig)} (hS : #S ≤ Q) :
    mean (Common.unif B32) (fun x => mean (low C j z (.hash (.inr (.coin i x))) t) fun r => ind ((i, r.1) ∈ S)) ≤ (2 * Q : ℕ) / 2 ^ 256 := by
  have c32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; norm_num
  have c64 : (Fintype.card Dig : ℝ≥0∞) = 2 ^ 512 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 ^ 64 = 2 ^ 512 by decide +kernel, Nat.cast_pow, Nat.cast_ofNat]
  have one (x) : mean (low C j z (.hash (.inr (.coin i x))) t) (fun r => ind ((i, r.1) ∈ S)) ≤
      ind (x ∈ {x | (i, x) ∈ coins t}) + Q * (2 ^ 256)⁻¹ := by
    by_cases h : (i, x) ∈ coins t
    · rw [ind_pos (p := x ∈ _) h]; exact (mean_ind_le_one ..).trans le_self_add
    · refine le_trans ?_ le_add_self
      rw [low, mean_map, ro_none _ (not_not.1 h), mean_map]
      refine (mean_ind_mem_le (Common.unif Dig) (ε := (2 ^ 256)⁻¹) (fun _ => ?_) {v | (i, v) ∈ S} Q ?_)
      · rw [unif_apply, c64]; exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
      · refine (Set.encard_le_encard_of_injOn (s := {v | (i, v) ∈ S}) (f := fun v => (i, v)) (t := (S : Set _)) (fun _ h => mem_coe.2 h) fun _ _ _ _ e => (Prod.mk.inj e).2).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hS
  refine (mean_mono _ fun x _ => one x).trans ?_
  rw [mean_add_const, Nat.cast_mul, Nat.cast_ofNat, two_mul, ENNReal.add_div, div_eq_mul_inv]
  refine add_le_add_left (mean_ind_mem_le _ (fun _ => by rw [unif_apply, c32]) _ Q ?_) _
  exact (Set.encard_le_encard_of_injOn (s := {x | (i, x) ∈ coins t}) (t := coins t) (f := fun x => (i, x)) (fun _ h => h) fun _ _ _ _ e => (Prod.mk.inj e).2).trans ht

/-- Step 1 draws a coin, reads its digest and signs. -/
theorem play_keygen (i run c a) (d : Desk π test) : ∃ f : B32 → Dig → Desk π test, play C n Qr 0 z i run (.inl (.keygen c a)) d = (do
    let x ← sample (Common.unif B32); let v ← ask (.hash (.inr (.coin i x)))
    pure (some (.signed (.inl ([], { digest := v, tag := a.2 })), []), f x v)) ∧ ∀ x v, (f x v).seen = d.seen ∧ (f x v).clash = d.clash := by
  refine ⟨fun x v => let b : Body Γ.ρ := { digest := v, tag := a.2 }; { d with game := ⟨d.game.log.add (.step i run (.inl (.keygen c a)) (.signed (.inl ([], b))) []),
    update d.game.state i (update (d.game.state i).1 run (some { trail := [], own := b }, { coin := x }), (d.game.state i).2),
    { d.board with signed := update d.board.signed i (insert (.inl ([], b)) (d.board.signed i)) }⟩ }, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [play, if_pos (by simp), step₅_eq, step_keygen]
  simp only [closing, serve_seq, serve_sample, serve_map, ora₅, ask₅, serve_call, Option.elim_some, bind_map_left, map_bind]
  refine bind_congr fun x => ?_
  simp only [hosting, bind_map_left]
  rfl
theorem keygen_risk (i run c a) (d : Desk π test) {t : Tabs Γ} (ht : (coins t).encard ≤ Q) (hS : #d.seen ≤ Q) :
    mean (lawWith (low C j z') (working C n Qr 0 z i run (.inl (.keygen c a)) d) t) (fun r => ind r.1.2.clash) ≤ ind d.clash + (2 * Q : ℕ) / 2 ^ 256 := by
  simp only [working]
  split
  · rw [mean_lawWith_seq]
    refine mean_le _ fun e he => ?_
    have ht' : (coins e.2).encard ≤ Q := (paid_coins (m := 0) (loop_free fun _ => by
      split; exacts [trivial, by split; exacts [trivial, map (shut _)]]) t e he).trans (by simpa using ht)
    obtain ⟨f, e₁, hf⟩ := play_keygen (C := C) (n := n) (Qr := Qr) (z := z) i run c (a.1, fun x => (e.1 x).1, 0)
      { d with register.fixed := True, count := update d.count i (d.count i + 1) }
    rw [acting, e₁]
    simp only [bind_assoc, pure_bind, mean_lawWith_sample_seq, ask, mean_lawWith_call_seq, Option.getD_some]
    refine le_trans ?_ (add_le_add_right (toss_risk (C := C) (j := j) (z := z') i ht' hS) _)
    rw [← mean_const (Common.unif B32) (ind d.clash), ← mean_add]
    refine mean_mono _ fun x _ => ?_
    rw [← mean_const (low C j z' (.hash (.inr (.coin i x))) e.2) (ind d.clash), ← mean_add]
    refine mean_mono _ fun r _ => ?_
    rw [mean_lawWith_seq]
    refine mean_le _ fun s _ => (mean_lawWith_pure ..).le.trans ?_
    dsimp only
    rw [(hf x r.1).1, (hf x r.1).2]
    exact ind_or_le ..
  · exact (mean_lawWith_pure ..).le.trans le_self_add

/-- The steps of key generation of a party in the log. -/
def started (w : Log (scheme₆ π test)) (i : Party Γ.ρ) : ℕ := (unsigned w).events.countP fun | .step l _ (.inl (.keygen ..)) _ _ => l = i | _ => false
/-- The runs that may still start. -/
def left (R₀ : ℕ) (w : Log (scheme₆ π test)) : ℕ := ∑ i, (R₀ - started w i)
theorem started_le (w : Log (scheme₆ π test)) (e i) : started w i ≤ started (w.add e) i := by
  unfold started unsigned Log.add; simp only [List.map_cons, List.countP_cons]; omega
theorem left_add (w : Log (scheme₆ π test)) (e) : left R₀ (w.add e) ≤ left R₀ w := sum_le_sum fun i _ => Nat.sub_le_sub_left (started_le w e i) _
theorem left_keygen {w : Log (scheme₆ π test)} {i run c a} (h : Admits C test n Qr R₀ w i run (.inl (.keygen c a))) (y notes) :
    left R₀ (w.add (.step i run (.inl (.keygen c a)) y notes)) + 1 ≤ left R₀ w := by
  have lt : started w i < R₀ := by
    have := h.2.1
    simp only [modelOn, model₅, Sum.map_inl, id] at this
    refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) this
    rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
  have e : started (w.add (.step i run (.inl (.keygen c a)) y notes)) i = started w i + 1 := List.countP_cons_of_pos (by simp)
  exact sum_lt_sum (fun l _ => Nat.sub_le_sub_left (started_le w _ l) _) ⟨i, mem_univ _, by omega⟩

theorem served_risk (hN : Γ.ρ.N ≤ 25) {α : Type} {p : Prog (Move (scheme₆ π test)) Move.Reply α} (hp : Paid price p Q) :
    mean (lawWith (low C j z') (p.serve (desk C n Qr 0 z) (start C z)) {}) (fun r => ind r.1.2.clash) ≤ (2 * Γ.ρ.N * R₀ * Q : ℕ) / 2 ^ 256 := by
  rw [mean_lawWith_serve]
  set δ : ℝ≥0∞ := (2 * Q : ℕ) / 2 ^ 256 with hδ
  refine (Paid.potential (Inv := fun m (s : Desk π test × Tabs Γ) => (coins s.2).encard + m ≤ Q ∧ #s.1.seen + m ≤ Q)
    (Ψ := fun _ s => ind s.1.clash + left R₀ s.1.log * δ) (fun x s m l h r hr => ?_) (fun x s m l h => ?_) (fun _ _ _ _ => le_self_add) hp
    ⟨by simp [coins], by simp [start]⟩).trans ?_
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l
    have s₁ := paid_coins (desk_coins hN x s.1) s.2 a ha
    have s₂ := lawWith_leaves (desk_seen x s.1) s.2 a ha
    rw [Nat.add_sub_cancel_left]
    refine ⟨le_trans ?_ h.1, by have := h.2; dsimp only; omega⟩
    rw [Nat.cast_add, ← add_assoc]; exact add_le_add_left s₁ _
  · rw [Common.under, mean_map]
    by_cases st : x matches .step ..
    · rcases x with _ | ⟨i, run, x⟩ | _ | _ <;> simp only [reduceCtorEq, Bool.false_eq_true] at st
      simp only [desk]
      split
      · rw [mean_lawWith_map]
        by_cases kg : x matches .inl (.keygen ..)
        · rcases x with (⟨c, a⟩ | _ | _ | _ | _) | _ <;> simp only [reduceCtorEq, Bool.false_eq_true] at kg
          obtain ⟨L, e⟩ : ∃ L, left R₀ s.1.log = L + 1 := ⟨left R₀ s.1.log - 1, by have := left_keygen ‹_› (.quiet, none) []; omega⟩
          refine (mean_mono (g' := fun r => ind r.1.2.clash + L * δ) _ fun r _ => ?_).trans ?_
          · have := left_keygen ‹_› r.1.1.1 r.1.1.2
            exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (by dsimp only; omega)) _) _
          · rw [mean_add_const, e, Nat.cast_succ, add_mul, one_mul, add_comm _ δ, ← add_assoc]
            exact add_le_add_left (keygen_risk i run c a s.1 (le_self_add.trans h.1) (le_self_add.trans h.2)) _
        · refine mean_le _ fun r hr => ?_
          have := lawWith_leaves (working_still i run x s.1 (by rcases x with (_ | _ | _ | _ | _) | _ <;> simp_all)) s.2 r hr
          dsimp only
          rw [this.2]
          exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (left_add ..)) _) _
      · exact (mean_lawWith_pure ..).le
    · refine mean_le _ fun r hr => ?_
      have := lawWith_leaves (desk_still x s.1 (by cases x <;> simp_all)) s.2 r hr
      rw [this.1, this.2]
  · have l : left R₀ (start C z : Desk π test).log ≤ Γ.ρ.N * R₀ := (sum_le_card_nsmul _ _ R₀ fun _ _ => Nat.sub_le ..).trans (by simp)
    rw [ind_neg (p := (start C z : Desk π test).clash) id, zero_add, hδ, ← mul_div_assoc, ← Nat.cast_mul]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 ((Nat.mul_le_mul_right _ l).trans_eq (by ring))) _

end Watching

theorem watches : Watches := fun Γ π test C n Qr R R₀ A row calls => by
  refine mean_le _ fun z _ => mean_le _ fun u _ => ?_
  refine le_trans ?_ (Watching.served_risk (C := C) (n := n) (Qr := Qr) (j := 0) (z := z) (z' := rekey z u) (Hybrid.Count.rows_le row).1
    (Costing.both 2 _ (calls (given₆ C test z)).1 (calls _).2))
  rw [run, mean_lawWith_seq]
  refine mean_mono _ fun r _ => ?_
  dsimp only
  rw [mean_lawWith_seq]
  exact mean_le _ fun _ _ => (mean_lawWith_pure ..).le
end Glaze.Game.Generated.Seal
