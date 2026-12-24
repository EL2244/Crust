-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxRare`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxRareStep
open MoulinMajority MoulinHelped.Adaptive.Brief.Hid MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
namespace Brief
namespace Hid
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {l : Trail G} {c : Call G} {t : St G} {F : Option Vals × Box G × Bool → ℝ≥0∞}

def part (no : ℕ) (p : ℕ → Prop) (δ : Noise G) : Noise G := fun i τ => if i.val = no ∧ p τ then δ i τ else 0
theorem at_add (δ ε : Noise G) (no τ e : ℕ) : (δ + ε).at no τ e = δ.at no τ e + ε.at no τ e := by
  simp only [Noise.at, nth_eq]; split_ifs <;> simp
theorem at_part (no' p) (δ : Noise G) (no τ e : ℕ) : (part no' p δ).at no τ e = if no = no' ∧ p τ then δ.at no τ e else 0 := by
  simp only [Noise.at, nth_eq]
  split_ifs with a b d h <;> first | rfl | skip
  · unfold part; rw [if_pos h]
  · unfold part; rw [if_neg h]; rfl
theorem step_commit (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) {y} (e : t.act c.dg = some y) (la : t.b.Last c) :
    Goal t (.inr c) F := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := I.act _ y e
  have st := ((o.2.2.1 _ _ h1).same h2).2
  have k : stage c.step = 2 := st ▸ h3
  have nD : ¬ y.2.2 := fun D => not_whole o (h7 D)
  let p (τ : ℕ) : Prop := τ ∈ y.1.live ∧ t.b.True c τ
  let y' : Call G × (ℕ → Prop) × Prop := (y.1, fun τ => y.2.1 τ ∧ ¬ t.b.True c τ, False)
  let w (ε : Noise G) : Transcript G → Vals := Pi.single c.dg (vec y.1 (fun τ => y.2.1 τ ∧ t.b.True c τ) ε)
  let t₁ (ε : Noise G) : St G := ⟨shift (w ε) 0 t.b, update t.act c.dg (some y'), t.T⟩
  have tr (ε) (x : Call G) (τ) : (t₁ ε).b.True x τ ↔ t.b.True x τ := by
    show Box.True x (shift (w ε) 0 t.b) τ ↔ _
    unfold Box.True; rw [shift_err, Pi.zero_apply, sub_zero]
  have I₁ (ε) : Inv l (t₁ ε) := by
    have su {x τ} (S : Sure l t.b x τ) : Sure l (t₁ ε).b x τ := ⟨(tr ..).2 S.1, S.2⟩
    refine ⟨I.good, fun j d => Iff.trans (by simp [t₁, shift]) (I.marked j d), fun d a ha => ?_, fun x hx kx L => ?_,
      fun x hx kx L τ hτ => su (I.passed x hx kx L τ hτ), I.paid⟩
    · have pads (h : (t.b.pads d).isSome) : ((t₁ ε).b.pads d).isSome := by simpa [t₁, shift] using h
      by_cases ed : d = c.dg
      · subst ed
        obtain rfl : y' = a := by simpa [t₁] using ha
        refine ⟨h1, h2, h3, h4, pads h5, fun τ hτ => ?_, False.elim⟩
        by_cases tc : t.b.True c τ
        · exact .inr (su ⟨(true_same ⟨h2, st⟩).1.2 tc, (true_same (b := t.b) (τ := τ) ⟨h2, st⟩).2.2 ▸ I.whole_first o k la⟩)
        · exact (h6 τ hτ).imp (⟨·, tc⟩) su
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := I.act d a (by simpa [t₁, update_of_ne ed] using ha)
        exact ⟨a1, a2, a3, a4, pads a5, fun τ hτ => (a6 τ hτ).imp_right su, a7⟩
    · by_cases ed : x.dg = c.dg
      · exact ⟨y', by simp [t₁, ed]⟩
      · simpa [t₁, update_of_ne ed] using I.all x hx kx L
  have same (δ) : t.lift δ = (t₁ δ).lift δ := by
    rw [show (t₁ δ).lift δ = _ from lift_update _ _ _ _ _, ← shift_add, zero_add, St.lift]
    congr 1 <;> funext d <;> by_cases ed : d = c.dg
    · subst ed; simp only [w, Pi.add_apply, Pi.single_eq_same, update_self, St.sh, e]; exact vec_split ..
    · simp only [w, Pi.add_apply, Pi.single_eq_of_ne ed, update_of_ne ed, zero_add]
    · subst ed; simp only [update_self, St.ns, e, Entry.n, y', Option.elim, if_neg nD, if_false]
    · rw [update_of_ne ed]
  have off (ε δ : Noise G) (d) (a) (ha : (t₁ ε).act d = some a) (ε' : Noise G) :
      vec a.1 a.2.1 (δ + part y.1.no p ε') = vec a.1 a.2.1 δ := vec_congr fun τ hτ hA n => by
    rw [at_add, at_part, if_neg, add_zero]
    rintro ⟨no, hp⟩
    obtain ⟨a1, a2, a3, a4, -⟩ := (I₁ ε).act d a ha
    have L : Lead c.dg a.1.seat := (lead_congr (by rw [← h2, ← a2]; exact (I.good.batch a1 h1 no).1)).1 a4
    have ey := I.good.once a1 h1 no (L.uniq h4) (a3.trans h3.symm) (live_ts hτ) (live_ts hp.1)
    obtain rfl : d = c.dg := by rw [← a2, ey, h2]
    obtain rfl : y' = a := by simpa [t₁] using ha
    exact hA.2 hp.2
  have fam := mean_resample (N := Noise G) id (fun ε _ => part y.1.no p ε) (fun _ _ _ => rfl)
    (fun ε δ => avg (flagged (.inr c) ((t₁ ε).lift δ, false)) F) fun ε δ => by
      have e1 : t₁ (δ + part y.1.no p ε) = t₁ (δ + ε) := by
        simp only [t₁, w]
        rw [vec_congr (δ' := δ + ε) fun τ hτ hA n => by rw [at_add, at_add, at_part, if_pos ⟨rfl, hτ, hA.2⟩]]
      show avg (flagged _ (St.lift (t₁ (δ + part y.1.no p ε)) (δ + part y.1.no p ε), false)) F = avg (flagged _ (St.lift (t₁ (δ + ε)) δ, false)) F
      rw [e1]
      congr 3
      unfold St.lift
      congr 1 <;> funext d
      · unfold St.sh; rcases ha : (t₁ (δ + ε)).act d with _ | a
        exacts [rfl, off _ δ d a ha ε]
      · unfold St.ns; rcases ha : (t₁ (δ + ε)).act d with _ | a
        exacts [rfl, if_congr Iff.rfl (off _ δ d a ha ε) rfl]
  unfold Goal
  rw [avg_K]
  simp only [same]
  refine fam.trans_le (Up.mean_le _ fun ε _ => ?_)
  have := step_last (I₁ ε) o H (y := y') (by simp [t₁]) (shift_Last.2 la) fun τ h x => h.2 ((tr ..).1 x)
  rwa [Goal, avg_K] at this

theorem guess (no : Fin G.maxRuns) (τ : Fin 32) (v : Fin 8 → Fq) :
    avg (unif (Noise G)) (fun δ => if δ no τ = v then 1 else 0) = (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ := by
  have := Up.mean_unif_onto ((Pi.evalAddMonoidHom (fun _ : Fin 32 => Fin 8 → Fq) τ).comp
    (Pi.evalAddMonoidHom (fun _ : Fin G.maxRuns => Fin 32 → Fin 8 → Fq) no)) (fun x => ⟨fun _ _ => x, rfl⟩) fun x => if x = v then 1 else 0
  rw [Fintype.card_congr MacField.coordsq.toEquiv, ← Up.mean_unif_point v]
  convert this using 3 <;> first | rfl | congr
theorem step_pay (I : Inv l t) (o : Ok l (.inr c)) (one : ∀ r, F r ≤ 1) (H : After l (.inr c) F) (k : stage c.step = 3)
    (L : Lead c.dg c.seat) {y} (e : t.act (back c.dg 1) = some y) (lv : y.1.live = c.live) (no : y.1.no = c.no) {τ} (hτ : τ ∈ c.live)
    (hA : y.2.1 τ) : Goal t (.inr c) F := by
  obtain ⟨h1, h2, h3, h4, -⟩ := I.act _ y e
  have seat : y.1.seat = c.seat := h4.uniq L
  have g : Good ((.inr c, false) :: l) := ⟨o, I.good⟩
  have hn : c.no < G.maxRuns := g.lt List.mem_cons_self
  have h32 : τ < 32 := o.1.ts.2 τ (live_ts hτ)
  have new : (c.no, τ) ∉ t.T := fun h => by
    obtain ⟨-, -, x, r, hx, kx, Lx, nx, tx⟩ := I.paid _ h
    have B := o.2.2.1 x r hx
    exact B.once nx (((lead_congr (B.batch nx).1).1 Lx).uniq L) (by omega) tx (live_ts hτ)
  let t' : St G := ⟨t.b, t.act, insert (c.no, τ) t.T⟩
  have I' : Inv ((.inr c, false) :: l) t' := I.quiet o (fun _ e => by cases e) ⟨rfl, rfl, rfl⟩ fun p hp =>
    (mem_insert.1 hp).symm.imp_right fun ep => by subst ep; exact ⟨hn, h32, c, rfl, k, L, rfl, live_ts hτ⟩
  have room : t'.Φ + (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ ≤ t.Φ := by
    have : #t'.T ≤ G.maxRuns * 32 := by
      have := card_le_card (show t'.T ⊆ range G.maxRuns ×ˢ range 32 from fun p hp =>
        mem_product.2 ⟨mem_range.2 (I'.paid p hp).1, mem_range.2 (I'.paid p hp).2.1⟩)
      simpa using this
    have c1 : #t'.T = #t.T + 1 := card_insert_of_notMem new
    unfold St.Φ
    rw [show G.maxRuns * 32 - #t.T = G.maxRuns * 32 - #t'.T + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((I.marked c.seat (back c.dg 1)).2 ⟨y.1, h1, seat, h2⟩)
  set n := #c.dg.task.signers with hn'
  let i := (c.dg.task.signers.sort (· ≤ ·)).idxOf c.seat
  have hi : i < n := by
    have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 (mem_sdiff.1 o.1.seat.1).1)
    rwa [length_sort] at this
  let β := c.live.idxOf τ
  have hβ : β < c.live.length := List.idxOf_lt_length_of_mem hτ
  let place (a : Fin 8) : ℕ := 8 * n * β + (n * a + i)
  have lt (a : Fin 8) : n * a + i < 8 * n := by have := Nat.mul_le_mul_left n (show a.val ≤ 7 by omega); omega
  have own (a : Fin 8) : c.Own (place a) := ⟨by
      have := Nat.mul_le_mul_left (8 * n) (show β + 1 ≤ c.live.length from hβ)
      have := lt a; show 8 * n * β + _ < 8 * n * _; rw [Nat.mul_succ] at *; omega,
    by show (8 * n * β + (n * a + i)) % n = i
       rw [show 8 * n * β + (n * a + i) = i + n * (8 * β + a) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]⟩
  have ty : y.1.dg.task = c.dg.task := by rw [h2]; rfl
  have pins (δ) (h : c.holds ((t.lift δ).last c)) : δ ⟨c.no, hn⟩ ⟨τ, h32⟩ = fun a =>
      -(((c.dg.past.headD {}).sum (place a)).2 + (m (place a)).2) := funext fun a => by
    rw [o.1.holds, if_neg (by omega)] at h
    have h := h _ (own a)
    have la : (t.lift δ).last c = m + vec y.1 y.2.1 δ := by
      simp only [Box.last, St.lift, shift, hm, Option.map_some, Option.getD_some, atLead, St.sh, e, Option.elim]
      rw [if_pos (show Lead (back c.dg 1) c.seat from L)]
    have tA : tryAt y.1 (place a) = τ := by
      rw [tryAt, lv, ty, ← hn', show place a / (8 * n) = β by
        show (8 * n * β + _) / _ = β
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (lt a), add_zero], List.getD_eq_getElem _ _ hβ, List.getElem_idxOf]
    have oy : y.1.Own (place a) := by have := own a; unfold Call.Own at this ⊢; rwa [ty, lv, seat]
    have vv : (vec y.1 y.2.1 δ (place a)).2 = δ ⟨c.no, hn⟩ ⟨τ, h32⟩ a := by
      simp only [vec, ofQ, tA, oy, hA, and_self, if_true, ty, ← hn', no]
      rw [show place a % (8 * n) / n = a by
        show (8 * n * β + _) % _ / n = a
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt a), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]]
      simp only [Noise.at, nth_eq, dif_pos hn, dif_pos h32, dif_pos a.2]
    rw [la, Pi.add_apply, Prod.snd_add, vv, ← add_assoc] at h
    exact eq_neg_of_add_eq_zero_right h
  have := H none t' (fun e => by omega) I'
  rw [avg_K] at this
  unfold Goal
  rw [avg_K]
  refine le_trans (Up.mean_mono _ fun δ _ => ?_) ((Up.mean_add ..).trans_le ((add_le_add this (guess ⟨c.no, hn⟩ ⟨τ, h32⟩
    fun a => -(((c.dg.past.headD {}).sum (place a)).2 + (m (place a)).2)).le).trans room))
  by_cases h : c.holds ((t.lift δ).last c)
  · rw [if_pos (pins δ h)]; exact (Up.mean_le _ fun r _ => one r).trans le_add_self
  · rw [flag_fail h]; exact le_self_add
theorem step_three (I : Inv l t) (o : Ok l (.inr c)) (H : After l (.inr c) F) (k : stage c.step = 3)
    (same : ∀ δ, (t.lift δ).last c = t.b.last c) (pass : Lead c.dg c.seat → ∀ τ ∈ c.live, Sure l t.b c τ) : Goal t (.inr c) F := by
  by_cases h : c.holds (t.b.last c)
  swap
  · exact step_fail I o H k fun δ => by rwa [same]
  refine step_keep I o H (fun δ => by rwa [same]) (fun δ ⟨_, _, la, τ, hτ, nt⟩ => nt ((I.true o (by omega)).2 ?_))
    (.inl (I.none (k := 0) o (by omega) (by omega))) (by omega) fun _ => pass
  obtain ⟨j, L⟩ := exists_lead o.1.seat.1
  by_cases e : j = c.seat
  · exact (pass (e ▸ L) τ hτ).1
  obtain ⟨x, hx, rfl, ex⟩ := I.marked.last.1 (shift_Last.1 la) j (mem_erase.2 ⟨e, L.mem⟩)
  have st := ((o.2.2.1 x _ hx).same ex).2
  have S := true_same (b := t.b) (τ := τ) ⟨ex, st⟩
  exact S.1.1 (I.passed x hx (st ▸ k) (ex ▸ L) τ (S.2.1 ▸ hτ)).1

theorem step (I : Inv l t) {z} (o : Ok l z) (one : ∀ r, F r ≤ 1) (H : After l z F) : Goal t z F := by
  rcases z with no | c
  · exact step_open I o H
  by_cases k : stage c.step = 3
  · by_cases L : Lead c.dg c.seat
    swap
    · exact step_three I o H k (fun δ => shift_last (.inl L)) fun h => absurd h L
    obtain ⟨x, hx, Fx⟩ := o.2.2.2 (by omega)
    have kx : stage x.step = 2 := by have := Fx.2.2.2.1; omega
    obtain ⟨y, e⟩ := I.all x hx kx (by rw [Fx.1, Fx.2.2.1]; exact L)
    obtain ⟨h1, h2, h3, -, -, h6, -⟩ := I.act _ y e
    have sm := I.good.same h1 hx h2
    have S {τ} := true_same (b := t.b) (τ := τ) ⟨h2, sm.2⟩
    have lv : y.1.live = c.live := (S (τ := 0)).2.1.trans (Fx.2.2.2.2.1 (by omega))
    rw [Fx.2.2.1] at e
    by_cases hid : ∃ τ ∈ c.live, y.2.1 τ
    · obtain ⟨τ, hτ, hA⟩ := hid
      exact step_pay I o one H k L e lv (sm.1.trans Fx.2.1) hτ hA
    refine step_three I o H k (fun δ => shift_last (.inr ?_)) fun _ τ hτ => ?_
    · rw [St.sh, e]
      funext n
      exact Prod.ext rfl (vec_off fun h => hid ⟨_, lv ▸ tryAt_mem h.1, h.2⟩)
    · have Z := (h6 τ (lv ▸ hτ)).resolve_left fun h => hid ⟨τ, hτ, h⟩
      exact ⟨(true_follows Fx (by omega)).1 (S.1.1 Z.1), by rw [← Fx.first, ← (S (τ := τ)).2.2]; exact Z.2⟩
  have low : stage c.step < 3 := by have := o.1.stage.1; omega
  by_cases ld : stage c.step = 2 ∧ Lead c.dg c.seat
  · exact step_lead I o H ld.1 ld.2
  have keep := fun e => step_keep I o H (fun _ => holds_low o low _) (fun _ h => k h.1) e ld fun h => absurd h k
  rcases e : t.act c.dg with _ | y
  · exact keep (.inl e)
  by_cases la : t.b.Last c
  · exact step_commit I o H e la
  obtain ⟨h1, h2, -, h4, -⟩ := I.act _ y e
  exact keep (.inr ⟨la, fun L => o.fresh ⟨y.1, h1, h4.uniq L, h2⟩⟩)
end Hid
open MoulinHelped.Adaptive.Brief.Hid in
theorem rare : Rare := fun G α A R => by
  let t : St G := ⟨{}, fun _ => none, ∅⟩
  have I : Brief.Hid.Inv [] t := ⟨trivial, fun j d => ⟨nofun, fun ⟨_, h, _⟩ => nomatch h⟩, nofun, nofun, nofun, nofun⟩
  have := val_family_pot (h := flagged) (fin := fun (_ : α) z => if z.2 then 1 else 0) St.K Brief.Hid.Inv St.Φ
    (fun _ _ => by split_ifs; exacts [le_rfl, zero_le]) (fun _ _ t _ => by rw [avg_K]; simp)
    (fun l t x F I o one H => step I o one H) A [] t R I
  rw [avg_K] at this
  have e (δ : Noise G) : t.lift δ = {} := shift_zero
  simp only [e, Moulin.Proof.Up.mean_const] at this
  exact this
end Brief
end MoulinHelped.Adaptive
