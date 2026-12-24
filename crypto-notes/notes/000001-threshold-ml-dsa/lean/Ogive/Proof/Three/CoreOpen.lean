import Ogive.Proof.Three.CoreOpenRel
/-! # Open, with the completion of a content -/
noncomputable section
namespace Ogive.Three.Proof.CoreTie
open Classical Common Common.Hop Three.Front
open Function hiding eval
open Finset hiding image
variable {Γ : Setting} {g : Table Γ} {A : Mat} {x : Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T : Lazy Γ} {σ : CoreState Γ}
  {pid : Hash} {b K : ℕ} {P : Pool Γ} {cm : Fin 3 → Hash} {sum : Fin 64 → Γ.ρ.Wrap}

section
variable (g A β w P pid b K cm sum)
def blockLaw (t : Fin 64) : PMF (Fin 3 → Pair) := if t.val < K then each 3 (lawOf A P.S) else pure 0
def blockValues (y : Fin 64 → Fin 3 → Pair) (t : Fin 64) : Fin 3 → Γ.ρ.Value := if t.val < K then valuesOf g A w P.S pid P.toss (b + t) (y t) else 0
def seedsOf (l : Fin 3) : Salt := if P.S l = Γ.u then 0 else eval (view g w) (sdOf (P.S l) pid b K)
def sumsOf (v : Fin 64 → Fin 3 → Γ.ρ.Value) : Fin 64 → Vec 6 Fq := below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l =>
  β.strings P.S pid b K cm l t - if P.S l = Γ.u then 0 else Γ.ρ.part .three (v t) l)
end
theorem quiet_sdOf {i : Γ.Party} : Only Quiet (sdOf i pid b K : Three.Code Γ _) := only_sdOf trivial fun _ => trivial
theorem Le.trans_left {α β : Type} {μ μ' : PMF α} {ν : PMF β} {r} (h : Le μ ν r) (e : μ = μ') : Le μ' ν r := e ▸ h
/-- The completion in the last game. -/
theorem left_complete (s : Seated .three P.S) (new : ∀ z, BlockAt A P pid b K z → T z = none) :
    Le (lsem g A (complete (direct 3) A β P pid b K cm sum) w T) (each 64 (blockLaw A K P)) fun r y =>
      r.1 = (sumsOf β pid b K P cm sum (blockValues g A w pid b K P y), put w (fitted β P pid b K cm (seedsOf g w pid b K P) (blockValues g A w pid b K P y))) ∧
      Off (BlockAt A P pid b K) T r.2 ∧ ∀ t : Fin 64, t.val < K → Filled A P.S pid P.toss (b + t) (y t) r.2 := by
  have e1 := lsem_each A w (fun t : Fin 64 => if t.val < K then each 3 (valueOf (direct 3) A P.S pid P.toss (b + t)) else pure 0)
    (fun t => if t.val < K then each 3 (valueL A w P.S pid P.toss (b + t)) else pure 0) fun t => by
      split_ifs
      exacts [lsem_each A w _ _ serve_valueOf, rfl]
  have seeds (T' : Lazy Γ) : lsem g A (each 3 fun l => if P.S l = Γ.u then pure 0 else run (sdOf (P.S l) pid b K)) w T' = .pure ((seedsOf g w pid b K P, w), T') :=
    lsem_each_pure g A w T' fun l => by
      unfold seedsOf; split_ifs
      exacts [rfl, lsem_run g A w T' quiet_sdOf]
  rw [complete, if_pos (show (direct 3).strings = true from rfl), lsem_bind, lsem, e1, lz_map, PMF.bind_map, lz_each, ← PMF.bind_pure (each 64 _)]
  refine (le_each _ _ (blockLaw A K P) (fun t z => t.val < K ∧ CoinsAt A P.S pid P.toss (b + t) z) (fun _ => True)
    (fun t a y T => a = blockValues g A w pid b K P (fun _ => y) t ∧ (t.val < K → Filled A P.S pid P.toss (b + t) y T))
    (fun t t' z ⟨_, c, a⟩ ⟨_, c', a'⟩ => ?_) (fun _ _ _ _ => trivial) (fun t a y T T' r k => ⟨r.1, fun ht => (r.2 ht).keep fun z hz => k z ⟨ht, hz⟩⟩)
    (fun t T _ n => ?_) T trivial fun t z hz => new z ⟨t, hz⟩).bind fun r y ⟨o, rs⟩ => ?_
  · rw [a] at a'; injection a' with _ a'
    have : b + t.val = b + t'.val := congrArg (·.2.2.2) a'
    exact Fin.ext (by omega)
  · show Le (lz g _ T) _ _
    by_cases ht : t.val < K
    · rw [if_pos ht, blockLaw, if_pos ht]
      exact (le_values s T fun z hz => n z ⟨ht, hz⟩).mono fun r y ⟨o, v, f⟩ => ⟨fun z k => o z fun hz => k ⟨ht, hz⟩, v.trans (if_pos ht).symm, fun _ => f⟩
    · rw [if_neg ht, blockLaw, if_neg ht]
      exact Le.pure ⟨Off.refl _ _, (if_neg ht).symm, fun k => (ht k).elim⟩
  · obtain ⟨r, T'⟩ := r
    obtain rfl : r = blockValues g A w pid b K P y := funext fun t => (rs t).1
    simp only [comp_apply, lsem_bind, seeds, PMF.pure_bind, lsem_pure]
    erw [lsem_write, PMF.pure_bind]
    exact Le.pure ⟨rfl, fun z k => o z fun ⟨t, hz⟩ => k ⟨t, hz⟩, fun t => (rs t).2⟩
/-- The completion on the core. -/
theorem right_complete {s : Seated .three P.S} {kn : Fin 64 → Known Γ} (old : ∀ t : Fin 64, t.val < K → σ.attempts[β.base pid + (b + t)]? = some (⟨P.S, s⟩, kn t, .tossed))
    (kno : ∀ t : Fin 64, t.val < K → ∀ c, ¬ Hidden P.S c →
      (eval (view g w) (drawn A pid P.S P.toss (b + t) c).run).getD 0 = Γ.ρ.value (image A ((Γ.D.nonce A (kn t c).1).getD 0))) :
    ∃ fin : (Fin 64 → Fin 3 → Pair) → CoreState Γ, rsem g A x (Front.complete w A β P pid b K cm sum) σ = (each 64 (blockLaw A K P)).map (fun y =>
      (put w (fitted β P pid b K cm (seedsOf g w pid b K P) (blockValues g A w pid b K P y)), fin y)) ∧ ∀ y, Sets (fun t : Fin 64 => β.base pid + (b + t)) (·.val < K)
        (fun t => (⟨P.S, s⟩, kn t, .complete (y t) (sumsOf β pid b K P cm sum (blockValues g A w pid b K P y) t))) σ (fin y) := by
  have key := fun h => law_sets (hostR g A x) (fun t : Fin 64 => β.base pid + (b + t)) (·.val < K) (fun t t' _ _ k => Fin.ext (by omega))
    (fun t => if t.val < K then do
      let v ← core (.complete (β.base pid + (b + t)) (sum t - Form.three.add fun l => β.strings P.S pid b K cm l t))
      each 3 fun c => if Hidden P.S c then pure (v.getD 0 c) else (·.getD 0) <$> Front.run w (drawn A pid P.S P.toss (b + t) c).run
    else pure 0) (blockLaw A K P) (fun t y => blockValues g A w pid b K P (fun _ => y) t) (fun t => (⟨P.S, s⟩, kn t, .tossed))
    (fun t y => (⟨P.S, s⟩, kn t, .complete y (sumsOf β pid b K P cm sum (blockValues g A w pid b K P fun _ => y) t))) h σ old
  refine (key fun t σ pre => ?_).elim fun fin ⟨law, sets⟩ => ?_
  swap
  · refine ⟨fin, ?_, fun y => by simpa only [sumsOf, below, blockValues] using sets y⟩
    have seeds (σ' : CoreState Γ) : rsem g A x (each 3 fun l => if P.S l = Γ.u then pure 0 else Front.run w (sdOf (P.S l) pid b K)) σ' = .pure (seedsOf g w pid b K P, σ') :=
      rsem_each_pure g A x σ' fun l => by
        unfold seedsOf; split_ifs
        exacts [rfl, rsem_run g A w x σ' quiet_sdOf.noDraw]
    rw [Front.complete, rsem_bind, rsem, law, PMF.bind_map]
    simp only [comp_def, rsem_bind, seeds, PMF.pure_bind, rsem_pure]
    rfl
  · show rsem g A x _ σ = _
    by_cases ht : t.val < K
    · rw [if_pos ht, rsem_bind, rsem_core, blockLaw, if_pos ht]
      simp only [Core.answer, pre ht, fixed_bind, fixed_sample, PMF.bind_bind, if_pos ht]
      refine congrArg₂ PMF.bind rfl (funext fun y => ?_)
      refine (PMF.pure_bind ..).trans ?_
      rw [rsem_each_pure g A x _ (a := valuesOf g A w P.S pid P.toss (b + t) y) fun c => ?_]
      · refine congrArg PMF.pure (Prod.ext (if_pos ht).symm ?_)
        simp only [sumsOf, below, if_pos ht, blockValues]
        rw [← core_sum s (kn t) (sum t) _ y (valuesOf g A w P.S pid P.toss (b + t) y) (fun c h => if_pos h) fun c h => (if_neg h).trans (kno t ht c h)]
        rfl
      · by_cases h : Hidden P.S c
        · rw [if_pos h, valuesOf, if_pos h]
          exact congrArg (fun a => PMF.pure (a, _)) (if_pos (mem_hiddenSet.2 h))
        · rw [if_neg h, valuesOf, if_neg h, rsem_map, rsem_run g A w x _ (quiet_drawn h).noDraw, PMF.pure_map]
    · rw [if_neg ht, blockLaw, if_neg ht]
      simp only [if_neg ht, blockValues]
      exact (PMF.pure_map (fun _ : Fin 3 → Pair => ((0 : Fin 3 → Γ.ρ.Value), σ)) 0).symm
/-- A known group has an honest holder, whose Commit found that the draws do not fail. -/
theorem known_value {i y ct} (tb : TidyBlocks β e) (h : Tied g A x β e w T σ) {P₀ : Pool Γ} (hP : β.pools pid = some P₀) (hs : β.sent (i, pid, b) = some (K, y))
    (all : Books.Complete { β with opens := update β.opens (i, pid, b) (some ⟨K, cm, sum, ct⟩) } P₀.S pid b K cm sum) {t : ℕ} (ht : t < K) {kn : Known Γ}
    (kw : Knows g w P₀.S pid P₀.toss (b + t) kn) (c : Fin 3) (hc : ¬ Hidden P₀.S c) :
    (eval (view g w) (drawn A pid P₀.S P₀.toss (b + t) c).run).getD 0 = Γ.ρ.value (image A ((Γ.D.nonce A (kn c).1).getD 0)) := by
  have inj : Injective P₀.S := StrictMono.injective (tb.pools pid P₀ hP).1
  obtain ⟨q, hq, cq⟩ : ∃ q, P₀.S q ≠ Γ.u ∧ c ≠ q + 1 := by
    by_cases k : P₀.S c = Γ.u
    · exact ⟨c + 1, fun k' => (by decide : ∀ c : Fin 3, c + 1 ≠ c) c (inj (k'.trans k.symm)), (by decide : ∀ c : Fin 3, c ≠ c + 1 + 1) c⟩
    · exact ⟨c, k, (by decide : ∀ c : Fin 3, c ≠ c + 1) c⟩
  obtain ⟨y', sent⟩ : ∃ y', β.sent (P₀.S q, pid, b) = some (K, y') := by
    by_cases k : P₀.S q = i
    · exact ⟨y, k ▸ hs⟩
    · obtain ⟨o, ho, rfl, -⟩ := all q hq
      have ne : (P₀.S q, pid, b) ≠ (i, pid, b) := fun e => k (congrArg (·.1) e)
      simp only [update_of_ne ne] at ho
      obtain ⟨y', -, k, -⟩ := tb.opens _ pid b o ho
      exact ⟨y', k⟩
  have ex : ∃ p, P₀.S p = P₀.S q := ⟨q, rfl⟩
  have seat : β.seat (P₀.S q) pid = some { P₀ with p := q } := by
    simp only [Books.seat, hP, Option.map_some, dif_pos ex, inj ex.choose_spec]
  have := h.sound _ pid b K y' _ sent seat t ht c cq hc
  rw [eval_drawn, eval_nonce, (kw c hc).1] at this ⊢
  cases k : Γ.D.nonce A (kn c).1 with
  | none => rw [k] at this; cases this
  | some n =>
    rw [k] at this
    simp only [Option.bind_some] at this ⊢
    split_ifs at this ⊢
    exacts [(by cases this), rfl]
theorem tie_open (i : Γ.Party) (pid : Hash) (b K : ℕ) (cm : Fin 3 → Hash) (sum : Fin 64 → Γ.ρ.Wrap) : Tie (.open i pid b K cm sum) := by
  intro g a x β e w T σ td h al
  obtain ⟨⟨y₀, hs⟩, no, -⟩ := al.1 (by decide)
  obtain ⟨P₀, hP₀, sits, -, -, room, -⟩ := td.blocks.sent i pid b K y₀ hs
  have hP₀ : β.pools pid = some P₀ := hP₀
  obtain ⟨p, seat⟩ : ∃ p, β.seat i pid = some { P₀ with p := p } := ⟨_, by rw [Books.seat, hP₀]; rfl⟩
  simp only [step, Front.answer, seat, Option.elim_some, Proof.open, Front.open]
  split_ifs with cmOk
  swap
  · exact Le.pure (.inr ⟨rfl, h⟩)
  have notes : lsem g a.2 (discard (each 3 fun l => sec (.note (cm l)))) w T = .pure (((), w), T) := by
    show lsem g a.2 ((fun _ => ()) <$> _) w T = _
    rw [lsem_map, lsem_each_pure g a.2 w T (a := fun _ => ()) fun l => lsem_note .., PMF.pure_map]
  have qc : Only Quiet (H (.content pid P₀.S b K cm sum) : Three.Code Γ _) := only_H trivial
  rw [lsem_bind, notes, PMF.pure_bind, lsem_bind, lsem_run g a.2 w T qc, PMF.pure_bind, rsem_bind, rsem_run g a.2 w x σ qc.noDraw, PMF.pure_bind]
  generalize eval (view g w) (H (.content pid P₀.S b K cm sum)) = ct
  have quiet : Only Quiet (gated i { P₀ with p := p } pid b K ct) := only_gated trivial (fun _ => trivial) fun _ _ => trivial
  have gate : lsem g a.2 (sec (.gated i { P₀ with p := p } pid b K ct)) w T = .pure ((eval (view g w) (gated i { P₀ with p := p } pid b K ct), w), T) := by
    rw [lsem_sec, serveSec, lz_map, lz_low g a.2 w T quiet, PMF.pure_map]
  dsimp only
  split_ifs with agree all
  · rw [lsem_bind, gate, PMF.pure_bind, rsem_bind, rsem_run g a.2 w x σ quiet.noDraw, PMF.pure_bind]
    dsimp only
    rw [rsem_bind]
    obtain ⟨n, fresh⟩ := fresh_block td.blocks hP₀ sits hs no
    have s := (td.blocks.pools pid P₀ hP₀).1
    have at' (t : Fin 64) : ∃ kn : Known Γ, t.val < K → σ.attempts[β.base pid + (b + t)]? = some (⟨P₀.S, s⟩, kn, .tossed) ∧ Knows g w P₀.S pid P₀.toss (b + t) kn := by
      by_cases ht : t.val < K
      · obtain ⟨_, kn, st, a1, a2, a3⟩ := h.tossed pid P₀ (b + t) hP₀ (by omega)
        exact ⟨kn, fun _ => ⟨a3.1 (fresh t ht) ▸ a1, a2⟩⟩
      · exact ⟨fun _ => (Γ.D.coins.support_nonempty.choose, none), fun k => (ht k).elim⟩
    choose kn hk using at'
    obtain ⟨fin, law, sets⟩ := right_complete (g := g) (A := a.2) (x := x) (w := w) (σ := σ) (β := { β with opens := update β.opens (i, pid, b) (some ⟨K, cm, sum, ct⟩) })
      (P := { P₀ with p := p }) (cm := cm) (sum := sum) (s := s) (kn := kn) (fun t ht => (hk t ht).1)
      fun t ht => known_value td.blocks h hP₀ hs all ht (hk t ht).2
    rw [law, lsem_map, PMF.bind_map]
    refine Le.mapLeft (((left_complete (P := { P₀ with p := p }) s fun z ⟨t, ht, c, k⟩ => ?_).bind (f := PMF.pure) fun r y ⟨e1, off, fill⟩ =>
      Le.pure (.inr ⟨?_, ?_⟩)).trans_left (PMF.bind_pure _))
    · by_contra k'; subst k; exact fresh t ht (h.read _ k')
    · rw [e1]
    · rw [e1]
      have h1 := h.rewrite td (put_settled (w := w) (l := fitted { β with opens := update β.opens (i, pid, b) (some ⟨K, cm, sum, ct⟩) } { P₀ with p := p } pid b K cm
        (seedsOf g w pid b K { P₀ with p := p }) (blockValues g a.2 w pid b K { P₀ with p := p } y)) fun z hz => by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hz; exact id)
      exact (h1.completes td.blocks hP₀ room fresh n (fun t ht => (hk t ht).1) (sets y) off fill).same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rw [lsem_bind, gate, PMF.pure_bind, rsem_bind, rsem_run g a.2 w x σ quiet.noDraw, PMF.pure_bind, rsem_bind, rsem_pure, PMF.pure_bind]
    exact Le.pure (.inr ⟨rfl, h.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · exact le_odd
  · exact le_odd
end Ogive.Three.Proof.CoreTie
