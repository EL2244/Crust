import MoulinHelped.Adaptive.Proof.LiesBase
/-! # True sums against the sums that the box has noted, and the chance that a MAC misses -/
open MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Liar.Mask
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief
open scoped ENNReal
variable {G : Setup} {l : Trail G} {b : Brief.Box G} {g : Ghost} {t : Truth G} {c : Call G} {τ : ℕ}

/-- On a transcript of round 1 or 2 that has closed, the box has noted the true w or v. -/
def Kept (l : Trail G) (b : Brief.Box G) (t : Truth G) : Prop := ∀ x : Call G, (.inr x, true) ∈ l → Whole l x.dg →
  (stage x.step = 0 → b.notes x.dg = t x.dg) ∧ (stage x.step = 1 → ∀ k, (b.notes x.dg k).1 = (t x.dg k).1)
theorem Kept.opens (K : Kept l b t) {no} (y : ℕ → Vals) : Kept ((.inl no, false) :: l) { b with guards := y } t :=
  fun x hx w => K x ((List.mem_cons.1 hx).resolve_left nofun) (whole_open.1 w)
theorem Kept.still {r} {b' : Brief.Box G} (K : Kept l b t) (m : Marked l b) (o : Ok l (.inr c)) (n : b'.notes = b.notes)
    (h : r = true → ¬ b.Last c) : Kept ((.inr c, r) :: l) b' (learn t (.inr c)) := fun x hx w => by
  have ne (e : r = true) (d : c.dg = x.dg) : False := h e (last_of_whole m (d ▸ w))
  have w' := whole_of_ne w ne
  have e : x.dg ≠ c.dg := fun e => o.shut (e ▸ w')
  rw [n, show learn t (.inr c) x.dg = t x.dg from update_of_ne e ..]
  exact K x ((List.mem_cons.1 hx).resolve_left fun z => by cases z; exact e rfl) w'
theorem Kept.last (K : Kept l b t) (gd : Good l) (o : Ok l (.inr c)) (h : b.Last c) (u v : Vals) :
    Kept ((.inr c, true) :: l) (b.sends c u (ideal c b v)).2 (learn t (.inr c)) := fun x hx w => by
  rw [sends_notes h]
  by_cases e : x.dg = c.dg
  · have st := (Good.same (l := (.inr c, true) :: l) ⟨o, gd⟩ hx List.mem_cons_self e).2
    rw [e, st, update_self, show learn t (.inr c) c.dg = c.true' by simp only [learn, update_self]]
    unfold ideal
    rcases hs : c.step with _ | _ | _ | _ | _ | _ | _ <;> refine ⟨fun k => ?_, fun k n => ?_⟩ <;> try cases k
    · exact add_zero _
    · exact add_zero _
  · rw [update_of_ne e, show learn t (.inr c) x.dg = t x.dg from update_of_ne e ..]
    exact K x ((List.mem_cons.1 hx).resolve_left fun z => by cases z; exact e rfl) (whole_of_ne w fun _ z => e z.symm)

/-- The call of the same signer on an earlier transcript that has closed. -/
theorem earlier (gd : Good l) (o : Ok l (.inr c)) {k} (hk : k ≤ stage c.step) (w : Whole l (back c.dg k)) :
    ∃ x : Call G, (.inr x, true) ∈ l ∧ x.dg = back c.dg k ∧ stage x.step + k = stage c.step := by
  have g' : Good ((.inr c, true) :: l) := ⟨o, gd⟩
  obtain ⟨x, hx, -, e⟩ := w c.seat o.1.seat.1
  obtain ⟨y, r, hy, e', s⟩ := Hid.chain g' List.mem_cons_self k hk
  exact ⟨x, hx, e, by rw [(g'.same (List.mem_cons_of_mem _ hx) hy (e.trans e'.symm)).2]; exact s⟩
theorem whole_down (gd : Good l) (o : Ok l (.inr c)) (w : Whole l (back c.dg 1)) : ∀ k, k + 1 ≤ stage c.step → Whole l (back c.dg (k + 1))
  | 0, _ => w
  | k + 1, hk => by
    have w' := whole_down gd o w k (by omega)
    obtain ⟨x, hx, e, s⟩ := earlier gd o (by omega) w'
    have := gd.whole_back hx (by omega) (e ▸ w')
    rwa [e, back_back] at this
section
variable (gd : Good l) (K : Kept l b t) (o : Ok l (.inr c)) (w : Whole l (back c.dg 1))
include gd K o w
theorem falseW_iff (k : 1 ≤ stage c.step) : FalseW t c τ ↔ ¬ b.True c τ := by
  have w' := whole_down gd o w (stage c.step - 1) (by omega)
  rw [Nat.sub_add_cancel k] at w'
  obtain ⟨x, hx, e, s⟩ := earlier gd o le_rfl w'
  have n := (K x hx (e ▸ w')).1 (by omega)
  rw [e] at n
  simp only [FalseW, Brief.Box.True, Brief.Box.err, Nat.sub_add_cancel k, n, Call.first, Pi.sub_apply, Prod.snd_sub, sub_eq_zero, not_forall,
    exists_prop, ne_eq]
theorem falseV_iff (k : stage c.step = 3) :
    FalseV t c τ ↔ ¬ ((b.err c 1 (c.live.idxOf τ)).1 = 0 ∧ c.acc (Step.gvs c.step) τ = 1) := by
  have w' := whole_down gd o w 1 (by omega)
  obtain ⟨x, hx, e, s⟩ := earlier gd o (by omega) w'
  have n := (K x hx (e ▸ w')).2 (by omega)
  rw [e] at n
  simp only [FalseV, Brief.Box.err, Pi.sub_apply, Prod.fst_sub, n, sub_eq_zero]
end

variable (T : Facts l b g) (o : Ok l (.inr c)) (hτ : τ ∈ c.live)
include T o hτ
theorem gap_fst (ν : Noise G) : (gapAt (veiled b g ν) c τ).1 =
    (g.fix c.no τ 0).1.elim (elt #c.dg.task.signers τ 0 (base ν c.no)).1 (· (keys (base ν c.no))) + (c.got τ).1 := by
  rw [gapAt, show (veiled b g ν).guards c.no = _ from congrFun (T.map o) _, Prod.fst_add, elt_adj1 (Brief.live_lt o.1 hτ) (Nat.zero_le _)]
theorem gap_snd (ν : Noise G) : (gapAt (veiled b g ν) c τ).2 =
    (g.fix c.no τ 0).2.elim (elt #c.dg.task.signers τ 0 (base ν c.no)).2 (· (keys (base ν c.no))) + (c.got τ).2 := by
  rw [gapAt, show (veiled b g ν).guards c.no = _ from congrFun (T.map o) _, Prod.snd_add, elt_adj2 (Brief.live_lt o.1 hτ) (Nat.zero_le _)]
/-- If the round before has closed for this attempt, it has closed on the signer's own transcript. -/
theorem whole_of_opened {k} (s : k + 1 = stage c.step) (h : Opened l c.no τ k) : Whole l (back c.dg 1) := by
  obtain ⟨x, hx, no, w, hxτ, st⟩ := h
  obtain ⟨x', hx', F⟩ := o.2.2.2 (by omega)
  have B := o.2.2.1 x _ hx
  obtain ⟨y, hy, e1, e2⟩ := w c.seat (by have := o.1.seat.1; rwa [honest, ← (B.batch no).1] at this)
  obtain ⟨n, sy⟩ := T.good.same hy hx e2
  have : y = x' := T.good.once hy hx' ((n.trans no).trans F.2.1.symm) (e1.trans F.1.symm) (by have := F.2.2.2.1; rw [sy]; omega)
    (τ := τ) (by rwa [Call.ts, sy, e2]) (F.ts ▸ Brief.live_ts hτ)
  rw [← F.2.2.1, ← this, e2]; exact w
section
variable (w : Whole l (back c.dg 1))
include w
theorem fixed2 (k : stage c.step = 2) : ∃ φ, (g.fix c.no τ 0).2 = some φ ∧ ∀ κ, φ κ + (c.got τ).2 =
    dot κ.2 (b.delta c τ) + (MacField.element (b.err c 0) (c.live.idxOf τ)).2 := by
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have lv := F.2.2.2.2.1 k.ge
  have st : stage x.step = 1 := by have := F.2.2.2.1; omega
  have e := (T.veil x hx (F.2.2.1 ▸ w) τ (lv ▸ hτ)).1 st
  rw [F.2.1] at e
  refine ⟨_, e, fun κ => ?_⟩
  simp only [k, got_eq (b := b), Prod.snd_add, lv, F.2.2.1, Brief.Box.delta, F.ts, st, err_back F]
  ring
theorem fixed3 (k : stage c.step = 3) : ∃ φ, (g.fix c.no τ 0).1 = some φ ∧ ∀ κ, φ κ + (c.got τ).1 =
    κ.1 * c.gap (Step.gvs c.step) (b.err c 1 (c.live.idxOf τ)).1 τ + (MacField.element (b.err c 0) (c.live.idxOf τ)).1 := by
  obtain ⟨x, hx, F⟩ := o.2.2.2 (by omega)
  have lv := F.2.2.2.2.1 (by omega)
  have st : stage x.step = 2 := by have := F.2.2.2.1; omega
  have e := (T.veil x hx (F.2.2.1 ▸ w) τ (lv ▸ hτ)).2 st
  rw [F.2.1] at e
  refine ⟨_, e, fun κ => ?_⟩
  obtain ⟨gv, hs⟩ : ∃ gv, c.step = .release gv := by rcases hs : c.step <;> simp_all [stage]
  have B := (o.2.2.1 x _ hx).batch F.2.1
  have gp (y : Moulin.Fp) : x.gap gv y τ = c.gap gv y τ := by simp only [Call.gap, Call.acc, B.1, B.2]
  simp only [got_eq (b := b), Prod.fst_add, lv, F.2.2.1, err_back F, F.2.2.2.2.2 gv hs]
  simp only [hs, Step.gvs, gp]
  ring
end
theorem hidden (y : Two') (ν : Noise G) : elt #c.dg.task.signers τ 0 (base (ν + lone c.no (put #c.dg.task.signers τ fun _ => y)) c.no) =
    elt #c.dg.task.signers τ 0 (base ν c.no) + y := by
  rw [base_add, base_lone (T.lt o), if_pos rfl, cut_put (Brief.live_lt o.1 hτ) o.1.seat.2, elt_add]
  exact congrArg _ (Prod.ext ((elt_put1 (Nat.zero_le _)).trans (if_pos rfl)) ((elt_put2 (Nat.zero_le _)).trans (if_pos rfl)))
theorem miss2 (K : Kept l b t) (k : stage c.step = 2) (f : FalseW t c τ) :
    avg (unif (Noise G)) (fun ν => if (gapAt (veiled b g ν) c τ).2 = 0 then 1 else 0) ≤ rateQ := by
  simp only [gap_snd T o hτ]
  rcases e : (g.fix c.no τ 0).2 with _ | φ
  · refine le_trans (le_of_eq (Up.mean_congr _ fun ν _ => ite_iff Iff.rfl _ _))
      (hit (fun ν : Noise G => (elt #c.dg.task.signers τ 0 (base ν c.no)).2 + (c.got τ).2)
        (fun δ => lone c.no (put #c.dg.task.signers τ fun _ => (0, δ))) fun δ ν => ?_)
    rw [hidden T o hτ, Prod.snd_add, add_right_comm]
  · have w := whole_of_opened T o hτ (k := 1) k.symm ((T.src c.no τ 0).2 (by simp [e]))
    obtain ⟨φ', e', h⟩ := fixed2 T o hτ w k
    obtain rfl := Option.some.inj (e.symm.trans e')
    have tr := (falseW_iff T.good K o w (by omega)).1 f
    simp only [Option.elim, h]
    exact hit_chi (T.lt o) (fun z => tr fun n hn => by simpa [Brief.Box.delta, skip] using z n hn) _
theorem miss3 (K : Kept l b t) (k : stage c.step = 3) (f : FalseV t c τ) :
    avg (unif (Noise G)) (fun ν => if (gapAt (veiled b g ν) c τ).1 = 0 then 1 else 0) ≤ rateP := by
  simp only [gap_fst T o hτ]
  rcases e : (g.fix c.no τ 0).1 with _ | φ
  · refine le_trans (le_of_eq (Up.mean_congr _ fun ν _ => ite_iff Iff.rfl _ _))
      (hit (fun ν : Noise G => (elt #c.dg.task.signers τ 0 (base ν c.no)).1 + (c.got τ).1)
        (fun δ => lone c.no (put #c.dg.task.signers τ fun _ => (δ, 0))) fun δ ν => ?_)
    rw [hidden T o hτ, Prod.fst_add, add_right_comm]
  · have w := whole_of_opened T o hτ (k := 2) k.symm ((T.src c.no τ 0).1 (by simp [e]))
    obtain ⟨φ', e', h⟩ := fixed3 T o hτ w k
    obtain rfl := Option.some.inj (e.symm.trans e')
    have tr := (falseV_iff T.good K o w k).1 f
    simp only [Option.elim, h]
    exact hit_alpha (T.lt o) (fun z => tr ((gap_zero ..).1 z)) _
omit hτ
/-- The chance over the keys and masks that a MAC misses at this call. -/
theorem slips_rare (K : Kept l b t) : avg (unif (Noise G)) (fun ν => if Slips (veiled b g ν) t c then 1 else 0) ≤ fee c := by
  let bad (ν : Noise G) (τ : ℕ) := stage c.step = 2 ∧ FalseW t c τ ∧ (gapAt (veiled b g ν) c τ).2 = 0 ∨
    stage c.step = 3 ∧ FalseV t c τ ∧ (gapAt (veiled b g ν) c τ).1 = 0
  refine (Up.mean_mono _ (g' := fun ν => ∑ τ ∈ c.live.toFinset, if bad ν τ then 1 else 0) fun ν _ => ?_).trans ?_
  · split_ifs with h
    · obtain ⟨τ, hτ, h⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun τ => if bad ν τ then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (List.mem_toFinset.2 hτ))
      rw [if_pos h]
    · exact zero_le
  rw [Up.mean_sum, fee, ← List.toFinset_card_of_nodup (live_nodup o.1), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun τ h => ?_
  have h := List.mem_toFinset.1 h
  have never (n : ∀ ν, ¬ bad ν τ) {y} : avg (unif (Noise G)) (fun ν => if bad ν τ then 1 else 0) ≤ y :=
    Up.mean_le _ fun ν _ => by rw [if_neg (n _)]; exact zero_le
  split_ifs with k k'
  · by_cases f : FalseW t c τ
    · refine le_trans (Up.mean_mono _ fun ν _ => ?_) (miss2 T o h K k f)
      split_ifs with B e
      exacts [le_rfl, absurd (B.resolve_right fun z => by omega).2.2 e, zero_le, le_rfl]
    · exact never fun ν B => B.elim (fun z => f z.2.1) fun z => by omega
  · by_cases f : FalseV t c τ
    · refine le_trans (Up.mean_mono _ fun ν _ => ?_) (miss3 T o h K k' f)
      split_ifs with B e
      exacts [le_rfl, absurd (B.resolve_left fun z => k z.1).2.2 e, zero_le, le_rfl]
    · exact never fun ν B => B.elim (fun z => k z.1) fun z => f z.2.1
  · exact never fun ν B => B.elim (fun z => k z.1) fun z => k' z.1
end MoulinHelped.Adaptive.Liar.Mask
