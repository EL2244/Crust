import RobustTables.Proof.Batches.Over.Cover.Values

/-! # The run for the product: what it shows is the value in the vault -/
noncomputable section
namespace RobustTables.Batch.Over.Cover
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {ε : ℝ}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}

variable (C') in
/-- The pieces of the mask and the value that shows, from the hidden pieces. -/
def coverOf (hid : Name → Fin 256 → Short) (key : Key) (s : Home Y) (a : Name) : (Sets p.Party p.f → Fin 256 → Short) × (Fin 256 → Short) :=
  let R := s.takers (Y.batch (.attempt a)); let m (l : p.Party) := s.mine l (some (.attempt a))
  let x : Pair := (fun i => (F.R.pr₁ (∑ l ∈ R, F.R.pts₁.weight (F.R.slot₁ (m l).slot) R l * (m l).x₁ i l)).val,
    fun i => (F.R.pr₂ (∑ l ∈ R, F.R.pts₂.weight (F.R.slot₂ (m l).slot) R l * (m l).x₂ i l)).val)
  let r := update ((s.fixed.getD 0).1 a) C' (hid a)
  (r, (fun c => (product x key.2 c : Short)) - ∑ U, r U)
theorem runL_covered (s : Home Y) (a : Name) (e : Eng E) : runL X g (covered (C' := C') key s a) e = .pure (coverOf C' g.hidden key s a, e) := by
  rw [covered, runL_bind, runL_hidden, PMF.pure_bind]; rfl

theorem recorded_one {f : (F.setting C C').Func} {rid o o'} (h : Recorded X f rid o) (h' : Recorded X f rid o') : o = o' := by
  obtain ⟨B, t, a, b, d⟩ := h
  obtain ⟨B', t', a', b', d'⟩ := h'
  obtain rfl := Option.some.inj (a.symm.trans a')
  obtain rfl := Sum.inr.inj (b.symm.trans b')
  exact Option.some.inj (d.symm.trans d')
theorem recorded_fits {f : (F.setting C C').Func} {rid o} (h : Recorded X f rid o) : o.Fits := by
  obtain ⟨B, t, -, -, d⟩ := h
  exact of_decide_eq_true (Option.filter_eq_some_iff.1 d).2
theorem at_attempt {rid S i a} (h : Y.At rid S i (.attempt a)) : a = Y.name rid S i := by
  rcases h with h | h | h <;> cases h
  rfl

variable (J : Joined Y E X ε) (R : Rel X g key c υ ω (s, e) (k, G, W, V))
include R
/-- The nonce of an attempt that a party has. -/
theorem nonce_facts {l a} (h : .attempt a ∈ s.has l) : let n := V.nonces a
    n.known = spread (C' := C') ((s.fixed.getD 0).1 a) ∧ n.hidden = g.hidden a ∧
      n.reply = (fun i => (product n.x key.2 i : Short)) - ∑ U, n.known U - n.hidden ∧ k.replies a = n.reply := by
  obtain ⟨rid, o, rec, i, at', -⟩ := R.noted.has l _ h
  obtain rfl := at_attempt at'
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (R.stocked.recorded rid o rec)
  obtain ⟨-, v, -, -, r⟩ := (R.stocked.values rid o.crew z hz).2 (o.program (X.layout o)) i
  dsimp only at v r ⊢
  refine ⟨?_, ?_, ?_, r⟩ <;> rw [v]
  · rfl
  · exact (R.linked.hidden rid o.crew i).symm
  · rfl
include J
/-- All that have taken the result of a batch have the items that one party has of it. -/
theorem takers_have {j l y} (h : y ∈ s.has j) (hl : l ∈ s.takers (Y.batch y)) : y ∈ s.has l := by
  obtain ⟨rid, o, rec, mk⟩ := R.noted.has j y h
  obtain ⟨rid', o', rec', b, all⟩ := R.noted.takers _ l hl
  obtain ⟨i', at'⟩ := ((J.names.lots rid' o'.crew (recorded_fits rec').2.1).2 y).1 (((J.fine.ok.items _).2 y).2 b)
  obtain ⟨i, at₀, lt⟩ := mk
  have : Y.name rid o.crew i = Y.name rid' o'.crew i' := by
    rcases at₀ with rfl | rfl | rfl <;> rcases at' with u | u | u <;> first | exact Item.attempt.inj u | exact Item.kit.inj u | exact Item.coin.inj u | cases u
  obtain ⟨rfl, -, -⟩ := J.names.names _ _ _ _ _ _ this
  obtain rfl := recorded_one rec rec'
  exact all y ⟨i, at₀, lt⟩
theorem cover_eq {a} (h : s.Covers a) :
    coverOf C' g.hidden key s a = (update ((s.fixed.getD 0).1 a) C' (V.nonces a).hidden, (V.nonces a).reply) := by
  obtain ⟨big, all⟩ := h
  obtain ⟨l₀, h₀⟩ := card_pos.1 (Nat.zero_le _ |>.trans_lt big)
  obtain ⟨kn, hd, re, -⟩ := nonce_facts R (all l₀ h₀)
  obtain ⟨-, -, -, -, n, hn, -⟩ := R.fronts.has l₀ _ (all l₀ h₀)
  have M (l) (hl : l ∈ s.takers (Y.batch (.attempt a))) : Matches C' g.right V l (s.mine l (some (.attempt a))) n (.attempt a) := by
    obtain ⟨-, -, -, -, n', hn', m, -⟩ := R.fronts.has l _ (all l hl)
    obtain rfl := Option.some.inj (hn.symm.trans hn')
    exact m
  have ok : F.R.Ok ε := J.fine.ok.rings
  refine Prod.ext (by rw [hd]; rfl) ?_
  rw [re, kn, hd, sub_sub, ← sum_pieces J.frame fun v => v]
  refine congrArg (· - _) (funext fun i => product_congr _ (fun i => ?_) (fun i => ?_) i)
  · dsimp only
    rw [(sum_congr rfl fun l hl => congrArg₂ (fun u v => F.R.pts₁.weight (F.R.slot₁ u) _ l * v) (M l hl).1 ((M l hl).2.1 i)).trans
      (interpolate_fill (ok.slots _).2.1 big _ _), pr₁_cast ok]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  · dsimp only
    rw [(sum_congr rfl fun l hl => congrArg₂ (fun u v => F.R.pts₂.weight (F.R.slot₂ u) _ l * v) (M l hl).1 ((M l hl).2.2.1 i)).trans
      (interpolate_fill (ok.slots _).2.2 big _ _), pr₂_cast ok]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
omit R in
/-- A look at the value that the run shows. -/
theorem agree_cover (a : Name) : Agree X N g key c υ ω (.cover a) := by
  rintro ⟨s, e⟩ ⟨k, G, W, V⟩ R
  have same : k.home.Covers a ↔ s.Covers a := by
    simp only [Home.Covers, show k.home.takers = s.takers from R.copied.takers, show k.home.has = s.has from R.copied.has]
  have r : ahead X N g key true ω (.cover a) (k, G, W, V) = .pure (if k.home.Covers a then some (k.replies a) else none, k, G, W, V) :=
    PMF.pure_map ..
  rw [r, left, turn]
  by_cases h : s.Covers a
  · rw [if_pos h, if_pos (same.2 h), runL_map, runL_covered, PMF.pure_map, PMF.pure_map, cover_eq J R h]
    obtain ⟨l₀, h₀⟩ := card_pos.1 (Nat.zero_le _ |>.trans_lt h.1)
    exact Coupled.pure (.inr ⟨congrArg some (nonce_facts R (h.2 l₀ h₀)).2.2.2.symm, R⟩)
  · rw [if_neg h, if_neg (mt same.1 h), runL_pure, PMF.pure_map]
    exact Coupled.pure (.inr ⟨rfl, R⟩)

end RobustTables.Batch.Over.Cover
