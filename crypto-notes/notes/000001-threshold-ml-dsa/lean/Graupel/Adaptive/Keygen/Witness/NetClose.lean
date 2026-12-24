import Graupel.Adaptive.Keygen.Witness.NetCloseRound
import Graupel.Keygen.Whole.Witness.Claims
import Graupel.Adaptive.Whole.Witness.Claims
/-! # The last rounds on the lattice engine: a whole run of the coordinator and the forgery -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure sure_ask)
open Graupel.Keygen.Whole (Held View Reply Message Point Padded honest follows)
open Graupel.Keygen.Whole.Relay (Path Fit Gives Said uploaders mem_uploaders mem_honest moves_pure sum_if)
open Graupel.Release (Entry)
open Moulin.Engine (Crs)
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group Keygen.Whole.Group.read Keygen.Whole.phi
variable {T N : ℕ} {C : Finset Party} {ρ : Path} {h y : Party → Held}

variable (T N C ρ y) in
/-- The views of the static path, where the last one holds the check values of the fallen parties. -/
def views : ℕ → View
  | 31 => { ρ.v30 T N C with commits := fun j => (ρ.v30 T N C).check (y j) }
  | ι => ρ.view T N C ι
variable (T N C ρ h y) in
abbrev walk : Walk := ⟨ρ, h, fun i => ∑ j ∈ C with j.val < T, ρ.x j i, views T N C ρ y⟩

/-! ## Sums -/
theorem total_eq (fit : Fit T N C) (rows : ∑ j ∈ honest N C, h j + ∑ j ∈ C, y j = ρ.d.whole) {ι} {m : Party → Message}
    (e : ∑ j, (m j).padded = ∑ j ∈ honest N C, (walk T N C ρ h y).share T j ι) :
    ∑ j, (m j).padded + (views T N C ρ y ι).share (∑ j ∈ C, y j) 0 (if 0 ∈ C then 1 else 0) ι =
      (views T N C ρ y ι).share ρ.d.whole (ρ.own T N C) 1 ι := by
  have pos : 0 < N := (Nat.zero_le _).trans_lt (fit.few.trans_le fit.room)
  have sum : (∑ j ∈ honest N C, (h j, if j.val < T then (ρ.f j).own else 0, if j = 0 then (1 : Moulin.Fp) else 0) +
      (∑ j ∈ C, y j, 0, if 0 ∈ C then 1 else 0)) = (ρ.d.whole, ρ.own T N C, 1) := by
    simp only [← prod_mk_sum, ← sum_filter (fun j : Party => j.val < T), sum_ite_eq', mem_honest, Prod.mk_add_mk, rows, add_zero]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    by_cases m : 0 ∈ C
    · rw [if_pos m, if_neg fun u => u.2 m]; exact zero_add _
    · rw [if_neg m, if_pos ⟨pos, m⟩]; exact add_zero _
  have := congrArg (Path.shareHom (views T N C ρ y ι) ι) sum
  rw [map_add, map_sum] at this
  rw [e]; exact this
theorem check_sum (fit : Fit T N C) (rows : ∑ j ∈ honest N C, h j + ∑ j ∈ C, y j = ρ.d.whole) (same : ∀ v J, ρ.sums v J = J)
    (coins : ρ.P.coin = ρ.d.coin) : ∑ j with j.val < N, (if j ∈ honest N C then (views T N C ρ y 30).check (h j)
      else (views T N C ρ y 31).commits j) = 0 := by
  have all := Path.check_all fit same coins
  have e₁ : ({j | j.val < N} : Finset Party).filter (· ∈ honest N C) = honest N C := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_honest]; tauto
  have e₂ : ({j | j.val < N} : Finset Party).filter (· ∉ honest N C) = C := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_honest]
    exact ⟨fun u => by tauto, fun u => ⟨fit.inside j u, by tauto⟩⟩
  rw [sum_ite, e₁, e₂]
  have a := map_sum (Path.checkHom (ρ.v31 T N C)) (Keygen.Whole.handed N C 0 ρ.d.whole) (honest N C)
  rw [Path.sum_handed fit, ← rows, map_add, map_sum, map_sum] at a
  exact a.trans (rows ▸ all)

/-! ## The run -/
variable {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {σ : Crs (Base N)} {g : Fixed N}
  {w : World N} {ω : Party → D.Ω} {k : Config (scheme F T N)} {O : Finset Party} {W : Walk}
theorem notes_plain {ι i r} (a : ι ≠ 23) (b : ι ≠ 24) (d : ι ≠ 30) (e : ∀ s : Keygen.Run, s.note T N C i O r = s) : Notes T N C W ι i O r :=
  fun s _ u => by
    rw [e]
    exact ⟨u.given.trans (if_congr (by omega) rfl rfl), fun l => u.extra (by omega), fun l => u.own (by omega)⟩
theorem sure_closing (fit : Fit T N C) (gives : Gives g.views ρ.P) (fell : fallen T N F k = C) {d f x K P}
    (e : ρ = Keygen.Whole.Relay.plain d f x K P 0 fun _ J => J) (coins : ρ.P.coin = ρ.d.coin) (bit : ρ.d.made.bit = 1) (sizes : ρ.Sizes T N C)
    (rows : ∑ j ∈ honest N C, h j + ∑ j ∈ C, y j = ρ.d.whole) :
    Sure g ((closing T N D F C y (walk T N C ρ h y).x).serve (answers T N D F c n σ)
      (w, ω, { Keygen.Run.start ρ.f ρ.x ρ.K with held := h, round := fun _ => 22 }, k, [])) fun z =>
      z.1.table = (ρ.v31 T N C).table ∧ z.2.2.2.1.handle.isSome ∧ z.2.2.2.2.1.log = { k.log with pub := (ρ.v31 T N C).table } ∧
        z.2.2.2.2.2 = [] := by
  have same : ∀ v J, ρ.sums v J = J := fun _ _ => e ▸ rfl
  have zero : ρ.e = 0 := e ▸ rfl
  have flat : ρ.δ = 0 := e ▸ rfl
  have listed : ρ.lists = fun _ y => y := e ▸ rfl
  have round {ι s O x} (low : 22 ≤ ι) (ne : ι ≠ 31) := sure_round (W := walk T N C ρ h y) (g := g) (D := D) (c := c) (n := n) (σ := σ)
    (w := w) (ω := ω) (l := []) (ι := ι) (s := s) (O := O) (x := x) fit.room (fun _ => rfl) zero rfl fell low ne
  have lists {j} (hj : j ∈ honest N C) := Keygen.Whole.Relay.lists_plain fit sizes (Keygen.Whole.Relay.keeps_same same) zero listed hj
  unfold closing
  dsimp only
  refine sure_serve_bind.2 (Sure.mono (round (ι := 22) le_rfl (by decide) ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ =>
      ⟨rfl, fun _ => (if_neg (by omega)).symm, rfl, by omega, by omega, by omega⟩⟩ (fun _ => moves_pure rfl)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl) fun _ _ _ _ _ => trivial) ?_)
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  erw [total_eq fit rows sum]
  rw [show (views T N C ρ y (22 + 1)).share ρ.d.whole (ρ.own T N C) 1 (22 + 1) = (ρ.came T N C, ρ.P.coin 0, 0, 0) from coins ▸ rfl]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 23) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩) (fun i s b u =>
    ⟨(update_self ..).trans ?_, by omega, by omega⟩) fun _ _ _ _ _ b => ?_) ?_)
  · show _ = _
    rw [show g.views (.inl (.expandA ((ρ.P.coin 0).bytes 10))) = _ from gives.a,
      show g.views (.inl (.halvesSk ((ρ.P.coin 0).bytes 12))) = _ from gives.sk,
      show g.views (.inl (.halvesOk ((ρ.P.coin 0).bytes 12))) = _ from gives.ok]
    rfl
  · rw [b.draws, u.given]; rfl
  · show ρ.d.made.bit b - (ρ.own T N C (.bit b) : ℤ) = 1
    rw [bit, Path.own, Finset.sum_apply, sum_eq_zero (f := fun i => (ρ.f i).own (.bit b)) fun _ _ => rfl, Int.cast_zero, sub_zero]; rfl
  rintro _ ⟨s, m₄, rfl, ready, -, said₄⟩
  dsimp only
  have sums := sum_if (uploaders T N C) rfl fun j => (said₄ j).rows
  rw [← Prod.fst_sum, ← Prod.snd_sum, sums]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 24) (by decide) (by decide) ready (fun _ => moves_pure ?_)
    (fun i s _ u => ⟨u.given, fun _ => update_self .., by omega⟩) fun _ _ _ _ _ => trivial) ?_)
  · show _ = some (pure (ρ.v25 T N C))
    rw [Path.v25, flat, add_zero]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  erw [total_eq fit rows sum]
  rw [show ((views T N C ρ y (24 + 1)).share ρ.d.whole (ρ.own T N C) 1 (24 + 1)).2.1 = ρ.P.coin 1 from coins ▸ rfl]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 25) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl)
    fun s mid j hj _ l => mid.draws ▸ sizes.2.1 j (mem_uploaders.2 ⟨hj, l⟩)) ?_)
  · show _ = _
    rw [show g.views (.inr (.projection (ρ.P.coin 1))) = _ from gives.bits]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, said⟩
  dsimp only
  erw [total_eq fit rows sum]
  rw [sum_if (uploaders T N C) rfl fun j => (said j).shown]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 26) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl) fun _ _ _ _ _ => Path.lengths sizes) ?_)
  · show _ = _
    simp only [View.share, one_smul]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  erw [total_eq fit rows sum]
  rw [show ((views T N C ρ y (26 + 1)).share ρ.d.whole (ρ.own T N C) 1 (26 + 1)).2.1 = ρ.P.coin 2 from coins ▸ rfl]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 27) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl) fun _ _ _ _ _ => trivial) ?_)
  · show _ = _
    rw [show g.views (.inr (.claims (ρ.P.coin 2))) = _ from gives.weights]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, -⟩
  dsimp only
  erw [total_eq fit rows sum]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 28) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl) fun _ mid _ _ _ => ⟨mid.echo (by decide),
      Path.k4_true fit sizes same fun _ => sum_eq_zero fun _ _ => by rw [flat]; exact mul_zero _⟩) ?_)
  · show _ = ρ.v29 T N C
    simp only [View.share, one_smul, Path.v29, same]; rfl
  rintro _ ⟨s, m, rfl, ready, sum, said⟩
  dsimp only
  have all : (fun j => if j ∈ C then (views T N C ρ y (28 + 1)).list (∑ i, (m₄ i).points j) else (m j).list) = ρ.listed T N C := by
    funext j
    unfold Path.listed
    dsimp only
    by_cases u : j ∈ C
    · rw [if_pos u, if_pos u, Keygen.Whole.Relay.points_eq fit said₄ u]; rfl
    · rw [if_neg u, if_neg u, (said j).list]
      exact if_congr (by simp only [mem_honest, u, true_and, not_false_iff, and_true]) rfl rfl
  erw [total_eq fit rows sum, all]
  rw [show ((views T N C ρ y (28 + 1)).share ρ.d.whole (ρ.own T N C) 1 (28 + 1)).2.1 = ρ.P.coin 3 from coins ▸ rfl]
  refine sure_serve_bind.2 (Sure.mono (round (ι := 29) (by decide) (by decide) ready (fun _ => ⟨_, rfl, ?_⟩)
    (fun _ => notes_plain (by decide) (by decide) (by decide) fun _ => rfl) fun s mid j hj u => ⟨(lists hj).1.trans ?_, (lists hj).2⟩) ?_)
  · show _ = ρ.v30 T N C
    rw [show g.views (.inr (.forms (ρ.P.coin 3))) = _ from gives.factors, Path.v30, listed]; rfl
  · rw [points_eq fit.room (fun _ => rfl) mid.toSame (fun _ => mid.dealt (by decide)) (u.extra (by decide)), zero, Pi.zero_apply, add_zero]
    rfl
  rintro _ ⟨s, m, rfl, ready, -, -⟩
  dsimp only
  refine sure_serve_bind.2 (Sure.mono (round (ι := 30) (by decide) (by decide) ready (fun _ => moves_pure rfl)
    (fun i s _ u => ⟨u.given, fun _ => u.extra (by decide), fun _ => update_self ..⟩) fun _ mid j hj _ =>
      ⟨mid.echo (by decide), hj, fun i m => by rw [mid.echo (by decide) i m]; rfl⟩) ?_)
  rintro _ ⟨s, m, rfl, ready, -, -⟩
  dsimp only
  refine sure_serve_bind.2 ((sure_store ⟨_, fit.lead_mem⟩ fell ready (check_sum fit rows same coins)).mono fun z u => ?_)
  have e : (views T N C ρ y 31).table = (ρ.v31 T N C).table := rfl
  exact ⟨(congrArg View.table u.1).trans e, u.2.1, u.2.2.1.trans (congrArg (fun t => { k.log with pub := t }) e), u.2.2.2⟩

/-! ## The forgery -/
/-- The answers of the oracles of signing. -/
def Fixed.signing (g : Fixed N) (z : Query) : z.Ans := g (.inl (.inl z))
theorem sure_breaking (pk msg) (u : State T N D F c) : Sure g ((breaking T N D F pk msg).serve (answers T N D F c n σ) u)
    fun r => r.1 = Graupel.Control.forged T N (Adaptive.Control.oraOf g.signing) pk msg ∧ r.2 = u := by
  have one (z : Oracle) {α : Type} (f : z.Ans → Player T N D F α) {P} (h : Sure g ((f (g.signing (.inl z))).serve (answers T N D F c n σ) u) P) :
      Sure g ((move T N D F (.base (.move (.oracle (.inl z)))) >>= f).serve (answers T N D F c n σ) u) P := by
    obtain ⟨w, ω, s, k, l⟩ := u
    exact sure_bind.2 (sure_map.2 (sure_later (Keygen.Whole.Relay.sure_pos trivial h)))
  exact one (.H _) _ (one (.H _) _ (one (.H _) _ (one (.H _) _ ⟨rfl, rfl⟩)))
open Adaptive.Control in
theorem sure_last {s : Keygen.Run} {msg} (few : #C < T) (st : s.handle.isSome) (events : ∀ e, e ∈ k.log.events ↔ ∃ j ∈ C, e = .corrupt j)
    (short : k.log.events.length ≤ 128) (o : ∃ v, Graupel.Control.Opens k.log.pub.pk v) :
    Sure g (later N ((host T N (fun _ => True) D F c).last (Graupel.Control.forged T N (oraOf g.signing) k.log.pub.pk msg) (ω, s, k, []))) id := by
  have shape : Graupel.Control.Shape k.log.pub C 128 (fun _ _ _ => False) (downLog (prfOf g.signing) k.log) := by
    refine ⟨rfl, by simpa [downLog] using short, fun i => ?_, fun i run c ⟨o, m, e⟩ => ?_⟩
    · rw [← (alike (prf := prfOf g.signing)).corrupt, Log.Corrupt, events]; simp
    · simpa using (events _).1 (step_down.1 e)
  have won : Sure g.signing ((model F T N).forged 4 (Unsigned F T N .opened) (Graupel.Control.forged T N (oraOf g.signing) k.log.pub.pk msg) k) id :=
    sure_forged unsigned_down (Graupel.Control.sure_wins (w := down _ k) shape few o (fun _ _ _ _ _ => id) nofun)
  refine sure_later (sure_map.2 (Sure.via (g := g.signing) (fun _ => rfl) (Sure.mono (P := id) ?_ fun _ v => ⟨st, v⟩)))
  cases c
  exacts [won, forged_mono (fun h => Adaptive.Control.later h) won,
    forged_mono (fun h => laterStill (Adaptive.Control.later h) []) won]
theorem closes : Closes := by
  intro T N D E F c n σ g w C ω f x K h y k d P msg _ room most few inside events short hd bit coins sizes gives rows
  have fell : fallen T N F k = C := by ext j; simp [fallen, Log.Corrupt, events]
  refine sure_serve_bind.2 ((sure_closing (ρ := Keygen.Whole.Relay.plain d f x K P 0 fun _ J => J) ⟨room, most, few, inside⟩ gives fell rfl coins bit sizes
    rows).mono ?_)
  rintro ⟨v, w', ω', s', k', l'⟩ ⟨table, st, log, rfl⟩
  refine (sure_breaking _ msg _).mono ?_
  rintro ⟨_, _⟩ ⟨rfl, rfl⟩
  have pub : v.table = k'.log.pub := table.trans (by rw [show k'.log = _ from log])
  dsimp only
  rw [pub]
  exact sure_last few st (by rw [show k'.log = _ from log]; exact events) (by rw [show k'.log = _ from log]; exact short)
    ⟨_, by rw [← pub, table]; exact Keygen.Whole.Relay.opens_at hd sizes⟩
end Graupel.Adaptive.Keygen.Net.Control
