import RobustTables.Proof.Batches.Over.Front.Easy

/-! # Moves ahead of the message: the audit of an attempt -/
noncomputable section
namespace RobustTables.Batch.Over.Ahead
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {α β : Type}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F} {ε : ℝ}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}

/-! ## Own points -/
section Points
variable (hR : F.R.Ok ε) {o : Ora Y} {j : p.Party} {m n : Named F.R} {a : Name} (h : Matches C' o V j m n (.attempt a))
include hR h
theorem own₁ (i v) : F.R.pts₁.fill (F.R.slot₁ m.slot) {j} v (m.x₁ i) j = F.R.pts₁.fill (F.R.slot₁ n.slot) C'.1 ((V.nonces a).x.1 i) (n.x₁ i) j :=
  (Points.fill_mem (hR.slots _).2.1 _ _ (mem_singleton_self j)).trans (h.2.1 i)
theorem own₂ (i v) : F.R.pts₂.fill (F.R.slot₂ m.slot) {j} v (m.x₂ i) j = F.R.pts₂.fill (F.R.slot₂ n.slot) C'.1 ((V.nonces a).x.2 i) (n.x₂ i) j :=
  (Points.fill_mem (hR.slots _).2.2 _ _ (mem_singleton_self j)).trans (h.2.2.1 i)
theorem own_zero : m.atZero {j} 0 j = n.atZero C'.1 (V.nonces a).mask j :=
  (funext fun i => Points.fill_mem hR.zero.2.2 _ _ (mem_singleton_self j)).trans h.2.2.2.1
theorem claimed_eq (t : Y.firm.Keys) :
    claimed (X := Y.firm) {j} m a 0 0 t j = claimed (X := Y.firm) C'.1 n a (V.nonces a).x (V.nonces a).mask t j := by
  have e₁ : m.share₁ {j} a (0 : Pair).1 j = n.share₁ C'.1 a (V.nonces a).x.1 j := funext fun i => by
    simp only [Named.share₁]; rw [own₁ hR h, h.1]
  have e₂ : m.share₂ {j} a (0 : Pair).2 j = n.share₂ C'.1 a (V.nonces a).x.2 j := funext fun i => by
    simp only [Named.share₂]; rw [own₂ hR h, h.1]
  simp only [claimed]
  rw [e₁, e₂, own_zero hR h]
theorem sums_eq (y : p.Party → Y.firm.Keys) (t : Y.firm.Keys) (w : Y.firm.Blend) :
    sums (X := Y.firm) {j} m (fun _ => keyPoints C'.1 y a t j) a 0 0 0 w j = sums (X := Y.firm) C'.1 n y a (V.nonces a).x (V.nonces a).mask t w j := by
  have e : keyPoints (X := Y.firm) {j} (fun _ => keyPoints C'.1 y a t j) a 0 j = keyPoints C'.1 y a t j := funext fun u => by
    rw [keyPoints]
    split_ifs with b
    · exact Points.fill_mem hR.zero.1 _ _ (mem_singleton_self j)
    · rw [keyPoints, if_neg b]
  simp only [sums]
  rw [e, own_zero hR h]
  simp only [own₁ hR h, own₂ hR h]
end Points

/-! ## The moves -/
theorem at_of {y n} (h : G.names y = some n) : G.at' y = n := by rw [Front.at', h]; rfl
theorem agree_single (sh : Shared g) (j a) : Agree X N g key c υ ω (.move (.single j a)) := agree_pure trivial fun s e k G W V R => by
  have r : runR N g key (k.moved (.single j a)) (G, W, V) = (fixed g.right (Firm.move C C'.1 N key (.single j a) (G, W, V))).map
      fun r => ((some r.1, k), r.2) := by
    show runR N g key ((fun r => (some r, k.note (.single j a))) <$> relay (.single j a)) _ = _
    rw [runR_map, runR_relay]; rfl
  rw [r, moved, Firm.move]
  by_cases h : s.front.Audits j a
  · obtain ⟨-, -, -, -, n, hn, -⟩ := R.fronts.has j _ (audits_has R h)
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, pts⟩ := R.fronts.named _ n hn
    have pt : G.points a = (s.fixed.getD 0).2 a := pts a rfl
    refine ⟨some (some (keyPoints C'.1 (G.points a) a (g.right.keys a) j)), s, k, (G.tell j (.keys a (keyPoints C'.1 (G.points a) a (g.right.keys a) j)), W, V),
      ?_, ?_, R.linked, R.sim, R.sound, R.twin, R.copied, R.noted, R.stocked, { R.fronts with }, { R.desks with }⟩
    · rw [if_pos h, runL_map, runL_party, fixed_keysOf, PMF.pure_map, PMF.pure_map, keys_eq sh, pt]; rfl
    · rw [if_pos ((audits_iff R j a).2 h), fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_map]
  · refine ⟨some none, s, k, (G, W, V), ?_, ?_, R⟩
    · rw [if_neg h]; rfl
    · rw [if_neg (mt (audits_iff R j a).1 h), fixed_pure, PMF.pure_map]
theorem agree_sums (J : Joined Y E X ε) (sh : Shared g) (j a t) : Agree X N g key c υ ω (.move (.sums j a t)) := agree_pure trivial fun s e k G W V R => by
  have r : runR N g key (k.moved (.sums j a t)) (G, W, V) = (fixed g.right (Firm.move C C'.1 N key (.sums j a t) (G, W, V))).map
      fun r => ((some r.1, k), r.2) := by
    show runR N g key ((fun r => (some r, k.note (.sums j a t))) <$> relay (.sums j a t)) _ = _
    rw [runR_map, runR_relay]; rfl
  have sm : G.summed = s.front.summed := R.fronts.summed
  have ch : G.chosen = s.front.chosen := R.fronts.chosen
  rw [r, moved, Firm.move, sm]
  by_cases h : s.front.Audits j a ∧ (j, a) ∉ s.front.summed
  · obtain ⟨-, -, -, -, n, hn, m, -⟩ := R.fronts.has j _ (audits_has R h.1)
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, pts⟩ := R.fronts.named _ n hn
    have pt : G.points a = (s.fixed.getD 0).2 a := pts a rfl
    let K := (s.front.chosen (Y.batch (.attempt a))).getD ∅
    let y := sums (X := Y.firm) C'.1 n (G.points a) a (V.nonces a).x (V.nonces a).mask (g.right.keys a) (g.right.early (.blend a K t)) j
    refine ⟨some (some y), { s with front := { s.front with summed := insert (j, a) s.front.summed } }, k,
      ({ G.tell j (.sums a K t y) with summed := insert (j, a) s.front.summed }, W, V),
      ?_, ?_, R.linked, R.sim, R.sound, R.twin, { R.copied with }, { R.noted with }, { R.stocked with }, { R.fronts with summed := rfl }, { R.desks with }⟩
    · rw [if_pos h, runL_bind, runL_party, fixed_keysOf, PMF.pure_map, PMF.pure_bind, runL_bind, runL_party, fixed_early, PMF.pure_map, PMF.pure_bind,
        runL_pure, keys_eq sh, show g.left.early (.blend a K t) = g.right.early (.blend a K t) from sh.same _ id]
      have := sums_eq J.fine.ok.rings m (G.points a) (g.right.keys a) (g.right.early (.blend a K t))
      rw [pt] at this
      exact congrArg (fun z => PMF.pure ((some (some z), _), e)) (this.trans (by rw [← pt]))
    · rw [if_pos (h.imp_left (audits_iff R j a).2), fixed_map, trueSums, fixed_bind, fixed_keysOf, PMF.pure_bind, fixed_bind, fixed_early, PMF.pure_bind,
        fixed_pure, PMF.pure_map, PMF.pure_map, at_of hn, ch]
  · refine ⟨some none, s, k, (G, W, V), ?_, ?_, R⟩
    · rw [if_neg h]; rfl
    · rw [if_neg fun u => h (u.imp_left (audits_iff R j a).1), fixed_pure, PMF.pure_map]
/-- A leaf is set on both sides. -/
theorem rel_opens (R : Rel X g key c υ ω (s, e) (k, G, W, V)) (j a) :
    Rel X g key c υ ω (s.opens true j a, e) (k.opens j a (s.front.formed j a), G, W, V) := by
  refine ⟨R.linked, R.sim, R.sound, R.twin, { R.copied with set := ?_, leaves := fun z hz => ?_ }, { R.noted with }, { R.stocked with }, { R.fronts with },
    { R.desks with }⟩
  · simp only [Copy.opens, Home.opens, if_true]
    rw [show k.home.set = s.set from R.copied.set, show k.home.leaf = s.leaf from R.copied.leaf]
  · exact (update_of_ne (hz _ _ _ _) _ _).trans (R.copied.leaves z hz)
theorem runR_each {n : ℕ} (f : Fin n → Relay Y E α) (y : Fin n → α) (w) (h : ∀ i, runR N g key (f i) w = .pure (y i, w)) :
    runR N g key (each n f) w = .pure (y, w) := by
  induction n with
  | zero => exact congrArg (fun z => PMF.pure (z, w)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each, runR_bind, h, PMF.pure_bind, runR_bind, ih _ (fun i => y i.succ) fun i => h _, PMF.pure_bind, runR_pure]
    exact congrArg (fun z => PMF.pure (z, w)) (Fin.cons_self_tail y)
theorem runR_remake (A a j) (y : Y.firm.Claimed) (w) :
    runR N g key (remake (fun z => relay (.ask z)) A a j y) w = .pure (remade g.right j A a y, w) := by
  rw [remake, runR_bind, relay_ask, PMF.pure_bind, runR_bind,
    runR_each _ (fun l => if l ∈ (members a).erase j then g.right.early (.pad a s(j, l) (y.keys l)) else 0) w fun l => by
      split_ifs
      exacts [relay_ask _ w, rfl], PMF.pure_bind]
  rfl
theorem agree_audit (J : Joined Y E X ε) (sh : Shared g) (j a) : Agree X N g key c υ ω (.move (.audit j a)) := agree_pure trivial fun s e k G W V R => by
  rw [moved, Copy.moved, runR_bind, runR_relay, Firm.move]
  by_cases h : s.front.Audits j a ∧ j ∈ members a
  · obtain ⟨-, hk, -, -, n, hn, m, r⟩ := R.fronts.has j _ (audits_has R h.1)
    obtain ⟨f₁, f₂⟩ := (r a rfl).2 h.2
    obtain ⟨pk, hk⟩ := Option.ne_none_iff_exists'.1 hk
    have A : (k.key.map (·.1.2)).getD 0 = key.1.2 := by
      rw [show k.key = _ from R.copied.key.trans hk, R.fronts.dealer.2.2 pk hk]; rfl
    let y := claimed (X := Y.firm) C'.1 n a (V.nonces a).x (V.nonces a).mask (g.right.keys a) j
    have f₁ : s.front.formed j a = G.formed j a := f₁
    have f₂ : (G.formed j a).2 = remade g.right j key.1.2 a y := f₂
    refine ⟨some (some ((s.front.formed j a).1, y)), _, _, _, ?_, ?_, rel_opens R j a⟩
    · rw [if_pos h, runL_map, runL_party, claims, fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_map, PMF.pure_map, keys_eq sh,
        claimed_eq J.fine.ok.rings m]
    · rw [if_pos (h.imp_left (audits_iff R j a).2), fixed_map, truth, fixed_map, fixed_keysOf, PMF.pure_map, PMF.pure_map, PMF.pure_bind, at_of hn]
      dsimp only
      rw [Option.elim_some, runR_map, runR_remake, PMF.pure_map, A, ← f₂, f₁]
  · refine ⟨some none, s, k, (G, W, V), ?_, ?_, R⟩
    · rw [if_neg h]; rfl
    · rw [if_neg fun u => h (u.imp_left (audits_iff R j a).1), fixed_pure, PMF.pure_bind]; rfl

end RobustTables.Batch.Over.Ahead
