import Ml87.Glaze.Centred.Proof.Plants.MasksMid
-- A copy of `Glaze.Centred.Proof.Plants.MasksEarly` at the constants of ML-DSA-87.
/-! # Masks may be read at the first opening -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α : Type}
variable (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (X : Fin R → Full Γ)

/-- The matrix of a name is that of its deal, and the opening of a party that committed reads masks that the table holds. -/
structure Noted (m : Mach π D R) (S : Party Γ.ρ × Dig → Secrets Γ.ρ) (b : Safe π Γ R₀) : Prop where
  seed : ∀ sid s k, m.seed sid = some s → m.number sid = some k → s.2 = (X k).1.1
  made : ∀ sid i, m.echo sid = none → m.made (sid, i) ≠ none → ∃ cm k s, ∃ mask : Party Γ.ρ → Residue, m.owner (sid, i) = some cm ∧ (b.1.sec (i, cm)).sid = some sid ∧
    m.number sid = some k ∧ m.seed sid = some s ∧ (Γ.ρ.α₀ ≠ none → ∀ l ≠ i, Holds C b.1 b.2 i cm s.1 {i, l} (mask l)) ∧
    (S (i, cm)).op.1 = (if Γ.ρ.α₀ = none then 0 else base X k i + signed univ i mask) ∧ (S (i, cm)).op.2.1 = images C U X k i
def Tie (s t : State π D R R₀) : Prop := ∃ S P, s = (put S P t.1, t.2) ∧ Match C P t.1.parts ∧ Noted C U X t.1 S t.2.1
variable {C U X} {test : ℕ → Pair → Prop} {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
variable {m m' : Mach π D R} {S : Party Γ.ρ × Dig → Secrets Γ.ρ} {P : Parts Γ} {b b' : Safe π Γ R₀}
theorem Noted.next (h : Noted C U X m S b) (num : ∀ sid, m.seed sid ≠ none → m.number sid ≠ none) (echo : ∀ sid, m'.echo sid = none → m.echo sid = none)
    (made : ∀ x, m'.made x ≠ none → m.made x ≠ none) (owner : ∀ y c, m.owner y = some c → m'.owner y = some c)
    (number : ∀ y k, m.number y = some k → m'.number y = some k) (seed : ∀ y s, m.seed y = some s → m'.seed y = some s)
    (new : ∀ y s, m'.seed y = some s → m.seed y = some s ∨ ∃ k, m.number y = some k ∧ s.2 = (X k).1.1) (st : Stays b b') : Noted C U X m' S b' := by
  refine ⟨fun sid s k e e' => ?_, fun sid i e e' => ?_⟩
  · obtain c | ⟨k', c, d⟩ := new _ _ e
    · obtain ⟨k', d⟩ := Option.ne_none_iff_exists'.1 (num sid (by simp [c]))
      cases e'.symm.trans (number _ _ d); exact h.seed _ _ _ c d
    · cases e'.symm.trans (number _ _ c); exact d
  · obtain ⟨cm, k, s, mask, a₁, a₂, a₃, a₄, a₅, a₆⟩ := h.made sid i (echo _ e) (made _ e')
    exact ⟨cm, k, s, mask, owner _ _ a₁, (st.2 _ (by simp [a₂])).1.trans a₂, number _ _ a₃, seed _ _ a₄, fun c l d => (a₅ c l d).stays st (by simp [a₂]), a₆⟩
theorem val_stop {σ} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} (F : α × Safe π Γ R₀ × σ → ℝ≥0∞) (s) : val (world C 5 z u H) early₁ (stop false) F s = 0 := by
  rw [stop, val_map, val_call]; exact (mean_pure ..).trans early_false
theorem Match.update (h : Match C P m.parts) (sid) {p p'} (e : ∀ l ∉ C, p l = p' l) : Match C (update P sid (some p)) (update m.parts sid (some p')) := fun sid' => by
  by_cases c : sid' = sid
  · subst c; simp only [update_self, Option.map]; exact congrArg some (funext fun l => by split <;> [rfl; exact e l ‹_›])
  · simp only [update_of_ne c]; exact h sid'
theorem val_peek {σ} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} (F) (b : Safe π Γ R₀) (s) : val (world C 5 z u H) early₁ (safe .peek) F (b, s) = F (shown b.2, b, s) := by
  rw [safe, val_safe]; exact (if_pos trivial).trans (mean_pure ..)

theorem early_step (lt : Γ.ρ.T < Γ.ρ.N) (y) (s t : State π D R R₀) (G G' : y.Ans × State π D R R₀ → ℝ≥0∞) (j : Neat C 5 s) (i : Tie C U X s t)
    (ea : ∀ a m, Early fun b => G' (a, m, b)) (le : ∀ a s' t', Tie C U X s' t' → G (a, s') ≤ G' (a, t')) :
    mean (joint test C U n Qr 3 5 z u X y s) (Sum.elim early₁ G) ≤ mean (atop (under test C n Qr 5 z u X) (mid test C U n Qr z X) y t) (Sum.elim early₁ G') := by
  obtain ⟨m, ⟨b, T⟩, o⟩ := t
  obtain ⟨S, P, rfl, ma, no⟩ := i
  rw [joint, mean_atop, mean_atop]
  by_cases q : Quiet 3 y
  · have q' : Quiet 4 y := by rcases y with _ | _ | _ | ⟨_, _, x⟩ | _ | _ <;> (try cases x) <;> first | exact .inr rfl | exact rfl | exact q.elim
    rw [machine_put q ma, mid_quiet q', val_map]
    refine val_mono_on _ fun r hr => le _ _ _ ⟨S, P, rfl, ?_⟩
    obtain ⟨e, e'⟩ := eff (s := (m, (b, T), o)) (r := (r.1.1, r.1.2, r.2)) q' ((PMF.mem_support_map_iff ..).2 ⟨_, hr, rfl⟩)
    exact ⟨e.parts ▸ ma, no.next j.1.seed (fun _ c => e.echo ▸ c) (e' q) e.owner e.number e.seed e.new (Stays.ends (b := (b, T)) j.2 _ o r hr)⟩
  by_cases al : m.Allows C n Qr y
  swap
  · rw [machine, if_pos ⟨by norm_num, mt (allows_put ma y).1 al⟩, val_stop]; exact zero_le
  have ready {sid l} (h : m.made (sid, l) ≠ none) : ∃ cm, m.owner (sid, l) = some cm ∧ (b.sec (l, cm)).stage = 4 :=
    let ⟨_, cm, e, e'⟩ := j.1.drawn sid l (j.1.passed (j.1.made _ h)); ⟨cm, e, j.1.met _ _ e'⟩
  rcases y with _ | _ | _ | ⟨i, run, x⟩ | _ | _ <;> (try cases x) <;> try exact (q (.inl rfl)).elim
  case commit r =>
    obtain ⟨tw, hi, ⟨own, seed⟩, pass, fresh⟩ := id al
    obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (j.1.seed r.sid (by simp [put, seed]))
    have sid : (b.sec (i, r.cm)).sid = some r.sid := (j.2.owner ..).1 (j.1.owner ▸ own)
    have mat : r.a = (X k).1.1 := no.seed _ _ _ seed num
    rw [mid_quiet (by exact rfl), machine, machine, if_neg fun c => c.2 ((allows_put ma _).2 al), if_neg fun c => c.2 al]
    simp only [answer, acting, Nat.reduceLeDiff, if_false, if_true, le_refl, pure_bind, val_map, val_seq, val_sample, forMembers]
    refine Reads.each (P := fun l v T => Γ.ρ.α₀ ≠ none → l ≠ i → Holds C b T i r.cm r.salt {i, l} v) (fun l => ?_) (fun _ _ _ _ p g c d => (p c d).grows g) _
      (fun st => mean (Common.unif Dig) fun com => G' (com, m.after C (.act i run (.commit r)) com, st))
      (fun y b T s f => (mean_comm ..).trans_le (mean_mono _ fun _ _ => ea _ _ y b T s f)) T fun mask T' g p => mean_mono _ fun com _ => le _ _ _ ⟨_, P, rfl, ma, ?_, ?_⟩
    · split
      · split
        · exact .pure fun _ c => (c ‹_›).elim
        · exact fun G g ea T e => Reads.fetch _ _ _ _ G g ea T fun a T' x y => e a T' x fun _ _ => y
      · next c => exact .pure fun _ _ d => (c (by simp [d])).elim
    · exact no.seed
    · intro sid' l e e'
      by_cases c : (sid', l) = (r.sid, i)
      · cases c
        refine ⟨r.cm, k, _, mask, own, sid, num, seed, fun c l d => p l c d, ?_, ?_⟩ <;> simp only [update_self, keyOf, Nat.reduceLeDiff, if_false, show (put S P m).number r.sid = some k from num, Option.elim]
        · rw [base, sum_congr (f := ((X k).1.2.1.heldBy i).piece) rfl fun V hV => if_neg (Keys.deals_not_mem (mem_filter.1 hV).2)]
        · rw [mat]; exact images_eq k hi
      · obtain ⟨cm, k', s, mask', a₁, a₂, a₃, a₄, a₅, a₆⟩ := no.made sid' l e fun d => e' ((update_of_ne c ..).trans d)
        refine ⟨cm, k', s, mask', a₁, a₂, a₃, a₄, fun c l d => (a₅ c l d).grows g, ?_⟩
        have ne : (l, cm) ≠ (i, r.cm) := fun d => c (by cases d; cases a₂.symm.trans sid; rfl)
        dsimp only; rwa [update_of_ne ne]
  case «open» r =>
    obtain ⟨tw, hi, ⟨own, seed⟩, -, -, -, all⟩ := id al
    have last {P m₁} (ma : Match C P m₁.parts) (no : Noted C U X m₁ S (b, T)) (num : ∀ sid, m₁.seed sid ≠ none → m₁.number sid ≠ none) :
        val (under test C n Qr 5 z u X) early₁ (showing i r (put S P m₁)) (fun x => G (x.1.1, x.1.2.after C (.act i run (.open r)) x.1.1, x.2)) ((b, T), o) ≤
        val (under test C n Qr 5 z u X) early₁ (showing i r m₁) (fun x => G' (x.1.1, x.1.2.after C (.act i run (.open r)) x.1.1, x.2)) ((b, T), o) := by
      rw [showing_put hi ma, val_map]
      refine val_mono_on _ fun x hx => ?_
      obtain rfl : x.1.2 = m₁ := ends_leaves (L := fun y => y.2 = m₁) (lv_seq _ fun _ => lv_map (lv_all _ fun _ => rfl)) hx
      exact le _ _ _ ⟨S, P, rfl, ma, no.next num (fun _ => id) (fun _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => .inl) (Stays.ends (b := (b, T)) j.2 _ o x hx)⟩
    rw [machine_open (by norm_num), mid, if_neg (not_not.2 ((allows_put ma _).2 al)), if_neg (not_not.2 al), val_map, val_map, val_seq, val_seq,
      show (put S P m).echo = m.echo from rfl]
    split
    swap
    · rw [val_pure, val_pure]; exact last ma no j.1.seed
    next first =>
    obtain ⟨k, num⟩ := Option.ne_none_iff_exists'.1 (j.1.seed r.sid (by simp [put, seed]))
    choose cm k' s mask a₁ a₂ a₃ a₄ a₅ a₆ a₇ using fun l : {l // l ∉ C} => no.made r.sid l first (all l l.2)
    obtain rfl : k' = fun _ => k := funext fun l => Option.some.inj ((a₃ l).symm.trans num)
    obtain rfl : s = fun _ => (r.salt, r.a) := funext fun l => Option.some.inj ((a₄ l).symm.trans seed)
    have held (Q : Party Γ.ρ × Party Γ.ρ → Prop) (hQ : ∀ p, Q p → p.1 ∉ C ∧ p.2 ≠ p.1 ∧ Γ.ρ.α₀ ≠ none) (F) : val (under test C n Qr 5 z u X) early₁ (masksOf C Q r m) F ((b, T), o) =
        F (fun p => if h : Q p then mask ⟨p.1, (hQ p h).1⟩ p.2 else 0, (b, T), o) := across_held (fun p F => by
      by_cases h : Q p
      · obtain ⟨c, d, e⟩ := hQ p h
        obtain ⟨cm', e₁, e₂⟩ := ready (all _ c)
        cases e₁.symm.trans (a₁ ⟨_, c⟩)
        rw [if_pos h, dif_pos h, e₁]
        exact fetch_held (a₅ ⟨_, c⟩ e _ d) c e₂ ((a₂ ⟨_, c⟩).trans_ne (by simp)) (by simp) (card_le_two.trans (by rw [Row.m]; omega)) F
      · rw [if_neg h, dif_neg h, val_pure]) F
    rw [fixing_three, val_map, val_peek, show m.number r.sid = some k from num, Option.elim_some, settling, val_seq, val_peek, val_seq,
      held _ fun p h => ⟨h.1, fun e => h.1 (e ▸ h.2.1), h.2.2⟩, val_seq, held _ fun p h => ⟨h.2.1, h.1.ne', h.2.2.2⟩, val_pure]
    refine last (m₁ := fixed C _ r m _) (ma.update r.sid fun l hl => ?_) (no.next j.1.seed (fun sid c => ?_) (fun _ => id) (fun _ _ => id) (fun _ _ => id) (fun _ _ => id)
      (fun _ _ => .inl) ⟨fun _ _ _ => id, fun _ _ => ⟨rfl, rfl⟩⟩) j.1.seed
    swap
    · by_cases d : sid = r.sid
      · exact d ▸ first
      · exact (update_of_ne d ..).symm.trans c
    rw [show (put S P m).owner (r.sid, l) = _ from a₁ ⟨l, hl⟩]
    refine Prod.ext ((a₆ ⟨l, hl⟩).trans (if_ctx_congr .rfl (fun _ => rfl) fun hα => ?_)) (a₇ ⟨l, hl⟩)
    rw [Keys.signed_univ C, add_assoc, pads]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun l' h => ?_) (sum_congr rfl fun l' h => ?_))
    · simp only [dif_pos (show Mixed C (l, l') from ⟨hl, mem_of_mem_erase h, hα⟩)]
    · obtain ⟨ne, hl'⟩ := mem_erase.1 h
      rw [mem_compl] at hl'
      rcases lt_or_gt_of_ne ne with c | c
      · have apart : Disjoint {l, l'} C := by simp [hl, hl']
        have e := (if_pos apart).mp (a₅ ⟨l, hl⟩ hα l' ne)
        have e' := (if_pos (pair_comm l l' ▸ apart)).mp (a₅ ⟨l', hl'⟩ hα l ne.symm)
        rw [a₂ ⟨l', hl'⟩, pair_comm] at e'; rw [a₂ ⟨l, hl⟩, e'] at e
        simp only [min_eq_right c.le, max_eq_left c.le, dif_pos (show Inside C (l', l) from ⟨c, hl', hl, hα⟩), Option.some.inj e]
      · simp only [min_eq_left c.le, max_eq_right c.le, dif_pos (show Inside C (l, l') from ⟨c, hl, hl', hα⟩)]

end Glaze.Game.Generated.Plants.Masking
