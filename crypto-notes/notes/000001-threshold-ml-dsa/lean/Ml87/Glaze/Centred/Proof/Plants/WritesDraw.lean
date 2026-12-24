import Ml87.Glaze.Centred.Proof.Plants.WritesAgree
-- A copy of `Glaze.Centred.Proof.Plants.WritesDraw` at the constants of ML-DSA-87.
/-! # Writing a deal into the oracles: the calls that draw and commit -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β ι σ : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr Q q : ℕ} {μ : Deals' Γ R} {ν : Noises Γ R} {xs : Fin R → Drawn Γ.ρ} {m m₁ m' : Mach π D R} {b b₁ : Notes π Γ.ρ} {T T₁ T' T₁' : Cells π Γ R₀}
  {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X X₀ : Fin R → Full Γ} {i : Party Γ.ρ} {r : Run π Γ.ρ}

theorem rest_empty (un : Unweighted Γ.Δ) {d d' : Deal Γ.ρ} (p : ∀ V, i ∉ V.1 → d'.piece V = d.piece V) (e : ∀ G, i ∈ G → d'.estimate G = d.estimate G) (S) :
    Γ.Δ.rest d' S i = Γ.Δ.rest d S i := by
  have a : (d'.heldBy i).piece = (d.heldBy i).piece := funext fun V => by simp only [Deal.heldBy]; split <;> [rfl; exact p V ‹_›]
  have c : (d'.heldBy i).estimate = update (d.heldBy i).estimate ∅ (d'.estimate ∅) := funext fun G => by
    by_cases g : G = ∅
    · subst g; simp [Deal.heldBy]
    · simp only [Deal.heldBy, update_of_ne g, g, or_false]; split <;> [exact e G ‹_›; rfl]
  simp only [Dealer.rest, Deal.share, a, c, un S i]
theorem clear_congr (un : Unweighted Γ.Δ) {d d' : Deal Γ.ρ} (p : ∀ V, i ∉ V.1 → d'.piece V = d.piece V) (e : ∀ G, i ∈ G → d'.estimate G = d.estimate G) :
    Clear Γ.Δ test d' i = Clear Γ.Δ test d i := by simp only [Clear, rest_empty un p e]
theorem noise_small (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) {G : Finset (Party Γ.ρ)} (h : i ∈ G) (e : Γ.ρ.noise G ≠ none) : #G ≤ Γ.ρ.m := by
  have : #G - 1 < Γ.ρ.groups.length := by simpa [Row.noise, ne_empty_of_mem h] using e
  have := sz.groups lt; omega
section
variable {x : Drawn Γ.ρ} {sid salt cm : Dig} {coins} (L : Laid C x sid salt coins b T) (f : b.Fine C 5) (h : i ∉ C) (e : (b.sec (i, cm)).sid = some sid)
  (st : (b.sec (i, cm)).stage = 4)
include L f h e st
theorem hit_piece (sz : Keys.Sizes Γ.ρ) {V} (hV : i ∉ V.1) : Hit (D := D) test C n Qr z u X b T (fetch C i cm (.piece salt V)) (x.2.1.piece V) := by
  unfold fetch; split
  · next d => exact .of (w := .cell sid (.piece salt V)) (.use (y := .piece salt V) ⟨h, st, mem_compl.2 hV, d, (Keys.card_holders sz V).le⟩ e) (L.piece V d)
  · next d =>
    obtain ⟨l, g, cm', root, k, a, p, -⟩ := L.mixed V.1ᶜ d (Keys.card_holders sz V).le i (mem_compl.2 hV) h
    rw [← f.among (by norm_num) st e k (mem_compl.2 hV) g d] at a
    refine Hit.bind (Hit.of (w := .pub (.root sid _ _)) (.root h e d) a) ?_
    exact Hit.of (w := .pub (.piece salt V root)) (.pub _) (p V rfl)
theorem hit_noise (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) {G} (hG : i ∈ G) (o : Γ.ρ.noise G ≠ none) :
    Hit (D := D) test C n Qr z u X b T (fetch C i cm (.noise salt G)) (noiseOf x.2.1 G) := by
  unfold fetch; split
  · next d => exact .of (w := .cell sid (.noise salt G)) (.use (y := .noise salt G) ⟨h, st, hG, d, noise_small sz lt hG o⟩ e) (L.noise G (ne_empty_of_mem hG) o d)
  · next d =>
    obtain ⟨l, g, cm', root, k, a, -, p⟩ := L.mixed G d (noise_small sz lt hG o) i hG h
    rw [← f.among (by norm_num) st e k hG g d] at a
    refine Hit.bind (Hit.of (w := .pub (.root sid _ _)) (.root h e d) a) ?_
    exact Hit.of (w := .pub (.noise salt G root)) (.pub _) (p o)
end
theorem step_draw (sz : Keys.Sizes Γ.ρ) (lt : Γ.ρ.T < Γ.ρ.N) (un : Unweighted Γ.Δ) (run coins) : Step (D := D) test C U n Qr (.act i run (.draw r coins)) := by
  intro R R₀ z u X₀ Q q F F' m b T s m' T' μ ν xs N I t f _ a
  have a' : m'.Allows C n Qr (.act i run (.draw r coins)) := I.alt ▸ (allows_alt ..).2 a
  obtain ⟨-, h, own, met, num, rfl, new, -⟩ := id a
  obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 num
  obtain ⟨salt, H⟩ := I.fits _ k e
  have sid : (b.sec (i, r.cm)).sid = some r.sid := (f.owner ..).1 (t.owner ▸ own)
  have e' : m'.number r.sid = some k := by rw [I.alt]; exact e
  rw [machine_of a, val_map]
  simp only [answer, acting, Nat.reduceLeDiff, if_true, false_and, or_false]
  rw [val_seq, Hit.of (.pub _) H.laid.toss, val_seq, Hit.of (.pub _) H.laid.matrix, val_seq]
  by_cases g : (salt, (xs k).1.1, (xs k).1.2) = (r.salt, r.a); swap
  · rw [stopIf, if_pos g, val_stop, early_false]; exact zero_le
  obtain ⟨rfl, ea⟩ := Prod.mk.inj g
  rw [stopIf, if_neg (not_not.2 g), val_pure, val_seq,
    Hit.across (v := (held (xs k).2.1 i).piece) fun V => by
      split <;> [(rw [show (held _ i).piece V = 0 from if_pos ‹_›]; exact .pure _); (rw [held_piece ‹_›]; exact hit_piece H.laid f h sid (t.met _ _ met) sz ‹_›)],
    val_seq, Hit.across (v := (held (xs k).2.1 i).estimate) fun G => ?_, val_pure]; swap
  · split
    · next c =>
      have : (held (xs k).2.1 i).estimate G = 0 := by
        by_cases g : i ∈ G
        · rw [held_estimate g, H.laid.zero G (c.resolve_left (not_not.2 g))]
        · by_cases g' : G = ∅ <;> simp [held, Deal.heldBy, g, g']
      rw [this]; exact .pure _
    · next c =>
      push Not at c
      have : (held (xs k).2.1 i).estimate G = ∑ V with Disjoint V.1 G, (held (xs k).2.1 i).piece V + noiseOf (xs k).2.1 G := by
        rw [held_estimate c.1, noiseOf, sum_congr rfl fun V v => held_piece fun w => disjoint_left.1 (mem_filter.1 v).2 w c.1, add_sub_cancel]
      rw [this]; exact (hit_noise H.laid f h sid (t.met _ _ met) sz lt c.1 c.2).map _
  let ok := Clear Γ.Δ test (held (xs k).2.1 i) i
  let m₁ := Mach.after C { m with secrets := update m.secrets (i, r.cm) { m.secrets (i, r.cm) with key := held (xs k).2.1 i } } (.act i run (.draw r (m.coins r.sid))) ok
  have I₁ : Core C μ ν xs m₁ b T (alt m₁ m'.secrets m'.agreed) T' := by
    refine ⟨rfl, fun p => ?_, I.tie, I.empty, I.pin, fun sid' k' w => ?_, I.deals, I.noises⟩
    · by_cases c : p = (i, r.cm) <;> simp [m₁, Mach.after, alt, c, I.op]
    obtain ⟨salt', H'⟩ := I.fits sid' k' w
    by_cases c : sid' = r.sid
    · subst c; obtain rfl := Option.some.inj (e.symm.trans w)
      refine ⟨r.salt, H.laid, fun y w => ?_, fun l d => ?_, H.agree⟩
      · simp only [m₁, Mach.after, update_self, Option.mem_def, Option.some.injEq] at w; rw [← w, ← ea]
      · by_cases c : l = i
        · subst c; exact ⟨r.cm, sid, by simp [m₁, Mach.after]⟩
        · obtain ⟨cm, p, v⟩ := H.key l (d.resolve_left (by simpa using c)); exact ⟨cm, p, by simpa [m₁, Mach.after, c] using v⟩
    · refine ⟨salt', H'.laid, fun y w => H'.seed y (by simpa [m₁, Mach.after, c] using w), fun l d => ?_, H'.agree⟩
      obtain ⟨cm, p, v⟩ := H'.key l (d.resolve_left (by simp [c]))
      have : (l, cm) ≠ (i, r.cm) := fun w => c (Option.some.inj (p.symm.trans (w ▸ sid)))
      exact ⟨cm, p, by simpa [m₁, Mach.after, this] using v⟩
  refine (N.le ok m₁ b T s _ T' μ ν xs I₁).trans (add_le_add (le_of_eq (mean_congr _ fun x hx => mean_congr _ fun ψ _ => ?_)) (left_mono (Nat.le_add_right ..) rfl))
  have px := I.pin x hx k (t.number _ _ e).1
  beta_reduce; symm
  rw [machine_of a', val_map]
  simp only [answer, acting, Nat.reduceLeDiff, if_true, if_false, e', Option.elim_some]
  rw [val_seq, Hit.of (.pub _) ((I.tie _ rfl).symm.trans H.laid.toss), val_seq, Hit.of (.pub _) ((I.tie _ rfl).symm.trans H.laid.matrix), val_seq, stopIf,
    if_neg (fun c => c.elim (· g) fun c => c.2 k rfl (by rw [← ea, ← px]; rfl)), val_pure, val_pure,
    (clear_congr un (d := (xs k).2.1) (fun V _ => by rw [← px]; rfl) fun G c => by rw [← px]; exact update_of_ne (ne_empty_of_mem c) ..).trans
      (clear_congr un (fun V => held_piece) fun G => held_estimate).symm, I.alt]
  rfl

/-- The call that commits, once the noise and the key are fixed. -/
def rest (i : Party Γ.ρ) (r : Run π Γ.ρ) (ψ : Pair) (d : Deal Γ.ρ) : Code π D R (Dig × Opened₅) := do
  let mask ← forMembers (univ.erase i) 0 fun l => if Γ.ρ.α₀ = none then pure 0 else fetch C i r.cm (.mask r.salt {i, l})
  (·, if Γ.ρ.α₀ = none then 0 else modPair (ψ + ∑ V with Deals i V, d.piece V) + signed univ i mask, ∑ V, lagrange V (point i) • image r.a.2 (d.piece V), 0) <$>
    sample (Common.unif Dig)
def setOp (m : Mach π D R) (p : Party Γ.ρ × Dig) (op : Opened₅) : Mach π D R := { m with secrets := update m.secrets p { m.secrets p with op } }
theorem step_commit (run) : Step (D := D) test C U n Qr (.act i run (.commit r)) := by
  intro R R₀ z u X₀ Q q F F' m b T s m' T' μ ν xs N I t f _ a
  have a' : m'.Allows C n Qr (.act i run (.commit r)) := I.alt ▸ (allows_alt ..).2 a
  obtain ⟨-, h, mine, pass, new⟩ := id a
  obtain ⟨k, e, lt, -, key, -⟩ := I.run t f mine (t.passed pass)
  have e' : m'.number r.sid = some k := by rw [I.alt]; exact e
  have anew := I.noises k i fun sid w => (t.number _ _ e).2.2 sid w ▸ new
  have two : answer test C U 2 z X₀ (.act i run (.commit r)) m = sample (ownNoise Γ.ρ) >>= fun ψ =>
      (fun y => (y.1, setOp m (i, r.cm) y.2)) <$> rest (C := C) i r ψ (held (xs k).2.1 i) := by
    simp only [answer, acting, Nat.reduceLeDiff, if_true, if_false, rest, ← key, map_bind, Functor.map_map, pure_bind]; rfl
  have three (x ψ) : answer test C U 3 z (build C x ψ) (.act i run (.commit r)) m' =
      (fun y => (y.1, setOp m' (i, r.cm) y.2)) <$> rest (C := C) i r (ψ (k, i)) (held (x k).2.1 i) := by
    simp only [answer, acting, Nat.reduceLeDiff, if_false, rest, keyOf_three e', e', map_bind, Functor.map_map, pure_bind]; rfl
  have split (G) : both C μ ν G = mean (ownNoise Γ.ρ) fun ψ => both C μ (ν.map (update · (k, i) ψ)) G := by
    simp only [both, mean_map]; rw [mean_comm (ownNoise Γ.ρ)]; exact congrArg _ (funext fun x => anew _)
  rw [split, ← mean_add_const, machine_of a, val_map, two, val_seq, val_sample]
  refine mean_mono _ fun ψ _ => close (c₀ := (fun y => (y.1, (setOp m' (i, r.cm) y.2).after C (.act i run (.commit r)) y.1)) <$> rest (C := C) i r ψ (held (xs k).2.1 i))
    (fun x hx ψ' hψ => ?_) ?_
  · obtain ⟨ψ', -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hψ
    rw [machine_of a', three, update_self, I.pin x hx k lt, Functor.map_map]
  rw [val_map, val_map]
  have calm : (rest (D := D) (R := R) (C := C) i r ψ (held (xs k).2.1 i)).Calls loud 0 :=
    q_bind (q_members fun _ => .ite trivial (q_fetch _ fun _ => rfl)) fun _ => .map (.sample _ _)
  refine quiet calm f I.tie fun y b₁ T₁ T₁' s₁ ti mv st _ => ?_
  have J := I.move (.refl m) ti mv st
  refine (N.le y.1 ((setOp m (i, r.cm) y.2).after C (.act i run (.commit r)) y.1) b₁ T₁ s₁ ((setOp m' (i, r.cm) y.2).after C (.act i run (.commit r)) y.1) T₁' μ
    (ν.map (update · (k, i) ψ)) xs ⟨by rw [I.alt]; rfl, fun p => ?_, ti, J.empty, J.pin, fun sid k' w => ?_, J.deals, fun k' l w => ?_⟩).trans
    (add_le_add_right (left_mono (Nat.le_add_right ..) rfl) _)
  · by_cases c : p = (i, r.cm) <;> simp [Mach.after, setOp, c, I.op]
  · obtain ⟨salt, H⟩ := J.fits sid k' w
    refine ⟨salt, H.laid, H.seed, fun l d => let ⟨cm, p, v⟩ := H.key l d; ⟨cm, p, ?_⟩, H.agree⟩
    by_cases c : (l, cm) = (i, r.cm) <;> [(cases c; simpa [Mach.after, setOp] using v); simpa [Mach.after, setOp, c] using v]
  · have ne : (k', l) ≠ (k, i) := by rintro ⟨⟩; simpa [Mach.after, setOp] using w r.sid e
    refine (I.noises k' l fun sid g => ?_).map ne ψ
    have := w sid g
    by_cases c : (sid, l) = (r.sid, i)
    · cases c; exact new
    · simpa [Mach.after, setOp, c] using this

end Glaze.Game.Generated.Plants.Writing
