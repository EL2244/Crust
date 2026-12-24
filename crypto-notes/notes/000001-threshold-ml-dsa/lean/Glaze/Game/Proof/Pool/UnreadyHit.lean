import Glaze.Game.Proof.Pool.UnreadyMovesRun
/-! # An opening rarely hits

At an opening without a common view, the shifts that fix all opened shares move the sum of the shares over the whole field. -/
noncomputable section
namespace Glaze.Game.Hybrid.Links
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {C : Finset (Party Γ.ρ)}

/-! ## Shifts that move one share -/
theorem check_bump (x : Coin) (d : Ext) (lam ℓ : Four) (r : Fin 4 → Ext) :
    (triple lam (bump x d)).check ℓ r = (weigh (x.link lam - ℓ) r).mul d := by
  funext k; fin_cases k <;> simp [Triple.check, triple, bump, weigh, Ext.mul, Fin.sum_univ_four, Coin.link] <;> ring
variable {s : St Γ} {g : Ghost Γ} {i l : Party Γ.ρ} {id id' : B32} {p q : Seat Γ} {P : Coins Γ}
theorem drifts_eq (a : Moves Γ) (hs : Seated C s) (hq : s.1.seats l id = some q) (hP : s.2.1.coins id = some P) : drifts C a s g l id =
    (if l = P.last then ∑ n : Fin q.size, (weigh (gap P q n) (g.weights l id n)).mul (a.2 (id, Fin.ofNat _ n)) else 0) +
      signed P.set l fun j => if j ∈ C then 0 else a.1 (id, g.view l id, min l j, max l j) := by
  obtain ⟨P', hP', S⟩ := hs.seat l id q hq
  cases hP.symm.trans hP'
  simp only [drifts, hq, Option.elim, drift, gains, hP, S.set]
  refine congrArg (· + _) ?_
  split_ifs with e
  · exact sum_congr rfl fun n _ => by rw [gain, if_pos ⟨e, S.size ▸ n.2⟩, check_bump]; rfl
  · refine sum_eq_zero fun n _ => ?_
    rw [gain, if_neg fun c => e c.1]; simp [Triple.check, triple, Ext.mul_zero]
theorem pair_eq {k j : Party Γ.ρ} (a : min k j = min i l) (b : max k j = max i l) : k = i ∧ j = l ∨ k = l ∧ j = i := by
  rcases le_total k j with c | c <;> rcases le_total i l with d | d <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, c, d] at a b <;> simp [a, b]
theorem pad_near {S : Finset (Party Γ.ρ)} (ne : i ≠ l) (mem : l ∈ S \ C) (v : Dig) (x : Ext) :
    (signed S i fun j => if j ∈ C then 0 else (Pi.single (id, v, min i l, max i l) x : _ → Ext) (id, v, min i j, max i j)) =
      if i < l then x else -x := by
  rw [signed, sum_eq_single_of_mem l (mem_erase.2 ⟨ne.symm, (mem_sdiff.1 mem).1⟩) fun j _ k => ?_]
  · simp [(mem_sdiff.1 mem).2]
  · rw [Pi.single_eq_of_ne fun e => k ?_]
    · simp
    · simp only [Prod.mk.injEq, true_and] at e; exact (pair_eq e.1 e.2).elim (·.2) fun c => absurd c.1 ne
theorem pad_far {S : Finset (Party Γ.ρ)} {v v' : Dig} {k : Party Γ.ρ} (far : ¬ (id' = id ∧ v' = v ∧ (k = i ∨ k = l))) (x : Ext) :
    (signed S k fun j => if j ∈ C then 0 else (Pi.single (id, v, min i l, max i l) x : _ → Ext) (id', v', min k j, max k j)) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  dsimp only
  rw [Pi.single_eq_of_ne fun e => far ?_]
  · simp
  · simp only [Prod.mk.injEq] at e; exact ⟨e.1, e.2.1, (pair_eq e.2.2.1 e.2.2.2).imp (·.1) (·.1)⟩
/-- The pad between `i` and `l` moves the share of `i`, and that of `l` if it has the same view. -/
theorem move_pad (hs : Seated C s) (hp : s.1.seats i id = some p) (hP : s.2.1.coins id = some P) (ne : i ≠ l) (mem : l ∈ P.set \ C) (y : Ext) :
    ∃ a : Moves Γ, drifts C a s g i id = y ∧ (s.1.seats l id ≠ none → g.view l id = g.view i id → drifts C a s g l id = -y) ∧
      ∀ k id', ¬ (id' = id ∧ g.view k id' = g.view i id ∧ (k = i ∨ k = l)) → drifts C a s g k id' = 0 := by
  obtain ⟨P', hP', S⟩ := hs.seat i id p hp
  cases hP.symm.trans hP'
  refine ⟨(Pi.single (id, g.view i id, min i l, max i l) (if i < l then y else -y), 0), ?_, fun e v => ?_, fun k id' far => ?_⟩
  · rw [drifts_eq _ hs hp hP, pad_near ne mem]; split_ifs <;> simp [Ext.mul_zero]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 e
    rw [drifts_eq _ hs hq hP, v, min_comm i, max_comm i, pad_near ne.symm (mem_sdiff.2 ⟨S.mem, S.honest⟩)]
    rcases ne.lt_or_gt with c | c <;> simp [Ext.mul_zero, c, c.not_gt]
  · rcases hq : s.1.seats k id' with _ | q
    · rw [drifts, hq]; rfl
    obtain ⟨P', hP', -⟩ := hs.seat k id' q hq
    rw [drifts_eq _ hs hq hP', pad_far far]; simp [Ext.mul_zero]
/-- A key that is left in the sum moves the share of the last member. -/
theorem move_key (hs : Seated C s) (hP : s.2.1.coins id = some P) (hq : s.1.seats P.last id = some q) {n : ℕ} (hn : n < q.size)
    (left : weigh (gap P q n) (g.weights P.last id n) ≠ 0) (y : Ext) :
    ∃ a : Moves Γ, drifts C a s g P.last id = y ∧ ∀ k id', ¬ (id' = id ∧ k = P.last) → drifts C a s g k id' = 0 := by
  obtain ⟨d, rfl⟩ := (Ext.mul_bijective left).2 y
  obtain ⟨P', hP', S⟩ := hs.seat _ id q hq
  cases hP.symm.trans hP'
  have small : q.size < 2 ^ 16 := S.size ▸ (hs.coins id P hP).small
  refine ⟨(0, Pi.single (id, Fin.ofNat _ n) d), ?_, fun k id' far => ?_⟩
  · rw [drifts_eq _ hs hq hP, if_pos rfl, sum_eq_single_of_mem ⟨n, hn⟩ (mem_univ _) fun j _ k => ?_]
    · simp [signed]
    · dsimp only
      rw [Pi.single_eq_of_ne fun e => k (Fin.ext ?_), Ext.mul_zero]
      have := congrArg (·.2.val) e
      simp only [Fin.val_ofNat] at this
      rwa [Nat.mod_eq_of_lt (j.2.trans small), Nat.mod_eq_of_lt (hn.trans small)] at this
  · rcases hq : s.1.seats k id' with _ | q
    · rw [drifts, hq]; rfl
    obtain ⟨P₁, hP₁, -⟩ := hs.seat k id' q hq
    rw [drifts_eq _ hs hq hP₁]
    by_cases e : id' = id
    · subst e; cases hP.symm.trans hP₁
      simp [signed, show k ≠ P.last from fun c => far ⟨rfl, c⟩]
    · simp [signed, e, Ext.mul_zero]
theorem move_alone (hs : Seated C s) (hp : s.1.seats i id = some p) (st : p.step = 5) (apart : ¬ Common C s g i id) (y : Ext) :
    ∃ a : Moves Γ, drifts C a s g i id = y ∧
      ∀ k id', ¬ (id' = id ∧ k = i) → ∀ q ∈ s.1.seats k id', 5 ≤ q.step → drifts C a s g k id' = 0 := by
  obtain ⟨P, hP, S⟩ := hs.seat i id p hp
  by_cases same : ∀ l ∈ P.set \ C, ∃ q ∈ s.1.seats l id, 5 ≤ q.step ∧ g.view l id = g.view i id
  · obtain ⟨q, hq, n, hn, left⟩ : ∃ q ∈ s.1.seats P.last id, ∃ n < q.size, weigh (gap P q n) (g.weights P.last id n) ≠ 0 := by
      by_contra c; push Not at c; exact apart ⟨P, hP, same, c⟩
    obtain ⟨a, a₁, a₂⟩ := move_key hs hP hq hn left y
    by_cases e : i = P.last
    · subst e; exact ⟨a, a₁, fun k id' far _ _ _ => a₂ k id' far⟩
    have mem := mem_sdiff.2 ⟨(hs.coins id P hP).last, (hs.coins id P hP).honest⟩
    obtain ⟨b, b₁, b₂, b₃⟩ := move_pad (g := g) hs hp hP e mem y
    refine ⟨a + b, by simp [drifts_add, b₁, a₂ i id fun c => e c.2], fun k id' far _ _ _ => ?_⟩
    by_cases c : id' = id ∧ k = P.last
    · obtain ⟨rfl, rfl⟩ := c
      obtain ⟨_, -, -, v⟩ := same _ mem
      simp [drifts_add, a₁, b₂ (by simp [show _ = _ from hq]) v]
    · simp [drifts_add, a₂ k id' c, b₃ k id' (by tauto)]
  · push Not at same
    obtain ⟨l, mem, other⟩ := same
    obtain ⟨a, a₁, -, a₃⟩ := move_pad (g := g) hs hp hP (l := l) (by rintro rfl; exact other p hp st.ge rfl) mem y
    refine ⟨a, a₁, fun k id' far q hq h => a₃ k id' ?_⟩
    rintro ⟨rfl, v, rfl | rfl⟩
    exacts [far ⟨rfl, rfl⟩, other q hq h v]

/-! ## Hits -/
variable (C) in
/-- The call `x` hits. -/
def Hits (x : Mid Γ) (s : St Γ × Ghost Γ) : Prop := ∃ i tr id id' c, x = .pool i tr id (.pool6 id' c) ∧ ∃ p ∈ s.1.1.seats i id,
  p.step = 5 ∧ c i = p.commit ∧ ¬ Common C s.1 s.2 i id ∧ ∑ l ∈ p.set, value s.1.2.sec (2, id, l) (c l) = 0
theorem common_moved (a : Moves Γ) {s : St Γ × Ghost Γ} (h : Common C s.1 s.2 i id) : Common C (moved C a s).1 s.2 i id := by
  obtain ⟨P, hP, h₁, h₂⟩ := h
  refine ⟨movedCoins a id P, congrArg (Option.map _) hP, fun l hl => (mem_moved _ _).2 (h₁ l hl), fun q' hq' n hn => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hq'
  refine Eq.trans (congrArg (weigh · _) ?_) (h₂ q hq n hn)
  funext j; simp only [gap, Coin.link, total_moved, Pi.sub_apply]; rfl
theorem value_moved (m : Party Γ.ρ → B32 → Ext) (t : SecSt Γ) (d : Dig) : value (movedSec m t) (2, id, l) d =
    value t (2, id, l) d + if (t.made (2, id, l)).map (·.2) = some d then m l id else 0 := by
  rcases e : t.made (2, id, l) with _ | x
  · simp [value, movedSec, e]
  · simp only [value, movedSec, e, Option.map_some, onShare, Option.elim]; split_ifs <;> simp
theorem hits_rare {x : Mid Γ} {s : St Γ × Ghost Γ} (hs : Seated C s.1) :
    mean (orbit (fixing C s (Opened s.1.1))) (fun a => ind (Hits C x (moved C a s))) ≤ (Fintype.card Ext : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ i tr id id' c, x = .pool i tr id (.pool6 id' c) ∧ ∃ p ∈ s.1.1.seats i id, p.step = 5 ∧ c i = p.commit ∧
    ¬ Common C s.1 s.2 i id
  swap
  · refine mean_le _ fun a _ => (ind_neg fun ⟨i, tr, id, id', c, e, k⟩ => h ?_).trans_le zero_le
    obtain ⟨p, hp, h₁, h₂, h₃, -⟩ := (mem_moved _ _).1 k
    exact ⟨i, tr, id, id', c, e, p, hp, h₁, h₂, mt (common_moved a) h₃⟩
  obtain ⟨i, tr, id, id', c, rfl, p, hp, st, own, apart⟩ := h
  refine le_trans (mean_ind_mono _ fun a _ => ?_) (orbit_onto (fun a => ∑ l ∈ p.set,
    if (s.1.2.sec.made (2, id, l)).map (·.2) = some (c l) then drifts C a s.1 s.2 l id else 0) (fun a b => ?_) (fun y => ?_)
      (∑ l ∈ p.set, value s.1.2.sec (2, id, l) (c l))).le
  · rintro ⟨_, _, _, _, _, ⟨⟩, k⟩
    obtain ⟨q, hq, -, -, -, e⟩ := (mem_moved _ _).1 k
    cases hp.symm.trans hq
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun l _ => (value_moved ..).symm).trans e
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [drifts_add]
  · obtain ⟨a, a₁, a₂⟩ := move_alone hs hp st apart y
    obtain ⟨P, -, S⟩ := hs.seat i id p hp
    refine ⟨a, fun k ⟨q, hq, h⟩ => a₂ _ _ ?_ q hq (by omega), ?_⟩
    · rintro ⟨rfl, rfl⟩; cases hp.symm.trans hq; omega
    rw [sum_eq_single_of_mem i (S.set ▸ S.mem) fun l _ ne => ?_, if_pos (by rw [S.made₂, if_pos st.ge, own]; rfl), a₁]
    split_ifs with e
    · rcases hq : s.1.1.seats l id with _ | q
      · rw [drifts, hq]; rfl
      obtain ⟨P, -, S⟩ := hs.seat l id q hq
      refine a₂ l id (fun c => ne c.2) q hq ?_
      by_contra c; rw [S.made₂, if_neg c] at e; cases e
    · rfl

/-! ## The count of openings -/
/-- There are at most `Qr` seats. -/
def Few (Qr : ℕ) (u : Up Γ) : Prop := {k : Party Γ.ρ × B32 | u.seats k.1 k.2 ≠ none}.ncard ≤ u.joins.length ∧ u.joins.length ≤ Qr
theorem Few.after {Qr : ℕ} {x : Mid Γ} {u u' : Up Γ} (h : Few Qr u) (a : After Qr x u u') : Few Qr u' := by
  rcases a.new with ⟨n, e⟩ | ⟨i, id, -, n, e, k⟩
  · rw [Few, e]; exact ⟨le_trans (Set.ncard_le_ncard (fun k => mt (n k.1 k.2)) (Set.toFinite _)) h.1, h.2⟩
  · rw [Few, e]
    refine ⟨le_trans (Set.ncard_le_ncard (fun k hk => ?_) (Set.toFinite _))
      ((Set.ncard_insert_le (i, id) _).trans (Nat.succ_le_succ h.1)), k⟩
    by_cases c : k.2 = id ∧ k.1 = i
    · exact .inl (Prod.ext c.2 c.1)
    · exact .inr (mt (n k.1 k.2 c) hk)
theorem Few.moved {Qr : ℕ} {s : St Γ × Ghost Γ} (h : Few Qr s.1.1) (a : Moves Γ) : Few Qr (moved C a s).1.1 := by
  simpa [Few, Links.moved, movedUp] using h
theorem Few.opened {Qr : ℕ} {u : Up Γ} (h : Few Qr u) : (Opened u).ncard ≤ Qr :=
  le_trans (Set.ncard_le_ncard (fun k ⟨p, hp, _⟩ => by simp [show _ = _ from hp]) (Set.toFinite _)) (h.1.trans h.2)
theorem quiet_falls {Qa Qr : ℕ} (x : Mid Γ) {s : St Γ × Ghost Γ} (hs : Seated C s.1) (few : Few Qr s.1.1) :
    mean (orbit (fixing C s (Opened s.1.1))) (fun a => ind (Hits C x (moved C a s)) + mean (quiet C Qa Qr x (moved C a s)) fun r =>
      (Qr - (Opened r.2.1.1).ncard : ℕ) * (Fintype.card Ext : ℝ≥0∞)⁻¹) ≤ (Qr - (Opened s.1.1).ncard : ℕ) * (Fintype.card Ext : ℝ≥0∞)⁻¹ := by
  have step (a r) (hr : r ∈ (quiet C Qa Qr x (moved C a s)).support) :
      Opened r.2.1.1 = Opened s.1.1 ∪ {k | Opening x s.1.1 k.1 k.2} ∧ (Opened r.2.1.1).ncard ≤ Qr := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨by rw [late_opened (hs.moved a) hy, opened_moved, opening_moved], ((few.moved a).after (late_after (hs.moved a) hy).1).opened⟩
  by_cases h : ∃ i id, Opening x s.1.1 i id
  · obtain ⟨i, id, o⟩ := h
    have new : (i, id) ∉ Opened s.1.1 := fun ⟨q, hq, k⟩ => by obtain ⟨_, _, _, -, p, hp, st, -⟩ := o; cases hp.symm.trans hq; omega
    have more (a r) (hr : r ∈ (quiet C Qa Qr x (moved C a s)).support) :
        Qr - (Opened r.2.1.1).ncard ≤ Qr - (Opened s.1.1).ncard - 1 ∧ 1 ≤ Qr - (Opened s.1.1).ncard := by
      obtain ⟨e, k⟩ := step a r hr
      have : (Opened s.1.1).ncard < (Opened r.2.1.1).ncard :=
        Set.ncard_lt_ncard (e ▸ Set.ssubset_iff_exists.2 ⟨Set.subset_union_left, (i, id), .inr o, new⟩)
      omega
    obtain ⟨r, hr⟩ := (quiet C Qa Qr x (moved C 0 s)).support_nonempty
    rw [mean_add, ← Nat.add_sub_cancel' (more 0 r hr).2, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
    exact add_le_add (hits_rare hs) (mean_le _ fun a _ => mean_le _ fun r hr => mul_le_mul_left (Nat.cast_le.2 (more a r hr).1) _)
  · refine mean_le _ fun a _ => ?_
    rw [ind_neg fun ⟨i, tr, id, id', c, e, p, hp, h₁, h₂, _⟩ => h ⟨i, id, opening_moved a s ▸ ⟨tr, id', c, e, p, hp, h₁, h₂⟩⟩, zero_add]
    exact mean_le _ fun r hr => mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le_sub_left
      (Set.ncard_le_ncard ((step a r hr).1 ▸ Set.subset_union_left) (Set.toFinite _)) _)) _
theorem noted_flagged (Qa Qr : ℕ) (x : Mid Γ) (s : St Γ × Ghost Γ) :
    (noted C Qa Qr x s).map (fun r => (r.1, (r.2.1, clear r.2.2), r.2.2.hit)) =
      flagged (quiet C Qa Qr) (Hits C) x ((s.1, clear s.2), s.2.hit) := by
  simp only [noted, flagged, quiet, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) (propext ?_))) <;> dsimp only [comp] <;> unfold note <;> split
  · cases s.1.1.seats _ _
    · rfl
    · dsimp only [Option.elim]; split <;> rfl
  · rfl
  · rfl
  · refine Iff.trans ?_ (or_iff_left (by rintro ⟨_, _, _, _, _, ⟨⟩, _⟩)).symm
    cases s.1.1.seats _ _
    · rfl
    · dsimp only [Option.elim]; split <;> rfl
  · exact or_congr_right ⟨fun k => ⟨_, _, _, _, _, rfl, k⟩, by rintro ⟨_, _, _, _, _, ⟨⟩, k⟩; exact k⟩
  · rename_i h; exact (or_iff_left fun ⟨_, _, _, _, _, e, _⟩ => h _ _ _ _ _ e).symm

variable (C) in
theorem hit_le (Qa Qr : ℕ) (D : Prog (Mid Γ) Mid.Ans α) (K : Party Γ.ρ → Party Γ.ρ → B32) :
    mean (lawWith (noted C Qa Qr) D (start K, {})) (fun r => ind r.2.2.hit) ≤ Qr / (prime : ℝ≥0∞) ^ 3 := by
  have key := orbit_potential (h := quiet C Qa Qr) (E := Hits C) (act := moved C) (G := fun s => fixing C s (Opened s.1.1))
    (Inv := fun s => Seated C s.1 ∧ Few Qr s.1.1) (Φ := fun s => (Qr - (Opened s.1.1).ncard : ℕ) * (Fintype.card Ext : ℝ≥0∞)⁻¹)
    (fun x s hs r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨hs.1.late hy, hs.2.after (late_after hs.1 hy).1⟩)
    (fun a s hs => ⟨hs.1.moved a, hs.2.moved a⟩) (fun a b s _ => moved_moved C a b s) (fun x s hs => quiet_commutes x hs.1)
    (fun x s hs => quiet_falls x hs.1 hs.2) D (s := (start K, {})) ⟨seated_start C K, by simp [Few, start]⟩ False
  have card : (Fintype.card Ext : ℝ≥0∞) = (prime : ℝ≥0∞) ^ 3 := by simp [Ext]
  rw [show (fun a => mean (lawWith (flagged (quiet C Qa Qr) (Hits C)) D (moved C a (start K, {}), False)) fun r => ind r.2.2) =
    fun _ => mean (lawWith (flagged (quiet C Qa Qr) (Hits C)) D ((start K, {}), False)) fun r => ind r.2.2 from rfl, mean_const,
    ind_false, zero_add, card] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · have := lawWith_abs (fun s => ((s.1, clear s.2), s.2.hit)) (noted_flagged (C := C) Qa Qr) D (start K, {})
    exact ((congrArg (mean · fun r => ind r.2.2) this.symm).trans (mean_map ..)).symm
  · rw [div_eq_mul_inv]; gcongr; exact Nat.sub_le ..

end Glaze.Game.Hybrid.Links
