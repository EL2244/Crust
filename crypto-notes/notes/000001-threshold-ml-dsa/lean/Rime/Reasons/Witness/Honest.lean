import Rime.Reasons.Witness.Honest.Fails
import Rime.Reasons.Witness.Honest.Stops
import Rime.Witness.Game.KeyRun
import Rime.Witness.Game.Sess
open Rime.Model Rime.Reasons.Witness.HonestRun Rime.Witness Rime.Witness.Controls Rime.Witness.Honest
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
open Rime.Live hiding p0 e1 e2 e3 e4 sig0 parcel0 in1 in2 in3 in4 m3 st st0 vk0 ev_name ev_step pub0 rec0 group0 held0 keyPlay starts steps recovers
open Rime.Live.Sign.M (F)
open Rime.Witness.Honest (Rite)
open Shared.Games.Roster.Core.Wit (path_iff)
attribute [local irreducible] keyCheck gaussianSample
namespace HonestRun
variable {ρ : Row} {h : Fin ρ.n}
theorem kind {f} : Kind (Wt ∅ h f) :=
  ⟨fun _ _ _ _ => rfl, fun x c m rnd s e => by cases e; exact decide_eq_true rfl, fun _ => rfl, fun _ _ => rfl⟩
theorem passes (hρ : Rowed ρ) : Passes (W0 ∅ h) := ⟨fun _ _ => 0, (hρ.fit ∅ h).piece, fun E i S _ z => by
  have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
    by_cases m : i ∈ D.1
    · simp [m]
    · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
  rw [this]; exact (hρ.fit ∅ h).check i S.1⟩
theorem goes_on (hρ : Rowed ρ) (φ x S) : After (tab Sign.M.sess φ) (answer (reasons (W0 ∅ h)) x) (carrier (p0 ∅ h (F ρ)) S [] [] 0).run
    (st0 ∅ h (F ρ)) (Ended (tab Sign.M.sess φ) (group0 ∅ h (F ρ)) (held0 ∅ h (F ρ)) S (format [] [])) := by
  have fit := hρ.fit ∅ h
  let d : Rite ρ (W0 ∅ h) := ⟨tab Sign.M.sess φ, p0 ∅ h (F ρ), toySeed ρ.n, 0, 0, Rime.Witness.Honest.serves kind _⟩
  refine after_bind (p := Except.ok <$> call (Move.name _)) (after_call fun r s₁ e => ?_)
  obtain rfl : s₁ = { st0 ∅ h (F ρ) with description := p0 ∅ h (F ρ) } := (congrArg Prod.snd (Eq.symm e)).trans
    (if_pos ⟨rfl, by simp [p0], toySeed_inj (fit.few.trans (by decide)), fun j _ => by simp [st0, vk0, p0]⟩)
  refine after_together (starts d rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ rfl) (fun r s v e ⟨b, rs, k⟩ => ?_)
    fun r _ ⟨_, _, k⟩ ⟨i, e⟩ => by rw [(k i).1] at e; cases e
  have one (i) : Rite.e₁ { d with r := rs } i = e1 ∅ h (F ρ) i := by
    have z (j) : Rite.pay { d with r := rs } i j = .replicate (Rime.sent i j).length 0 := List.map_const' ..
    simp [Rite.e₁, z, Rite.coin, d, toyTable, toyH, zeroAns, e1, headD_zero]
  have run (i) : Rite.a₁ { d with r := rs } i = in1 ∅ h (F ρ) i := by rw [Rite.a₁, one]; rfl
  simp only [one, run] at k
  obtain rfl : v = e1 ∅ h (F ρ) := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have v₁ (i) : Live.val d.g (Model.round x d.p (d.seed i) i _ _) = _ := Witness.val_one (C := ∅) (h := h) x i
  refine after_together (delivers d rfl (a := in1 ∅ h (F ρ)) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [v₁] at this; rw [this] at e; cases e
  simp only [v₁] at k
  obtain rfl : v = e2 ∅ h (F ρ) := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have v₂ (i) : Live.val d.g (Model.round x d.p (d.seed i) i _ _) = _ := Witness.val_two (C := ∅) (h := h) x fit i
  refine after_together (delivers d rfl (a := in2 ∅ h (F ρ)) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [v₂] at this; rw [this] at e; cases e
  simp only [v₂] at k
  obtain rfl : v = fun i => (e3 ∅ h (F ρ) i, (above i).map fun j => parcel0 ∅ h (F ρ) j i) :=
    funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  let pc (i j : Party (Gt ∅ h (F ρ))) : Parcel (Gt ∅ h (F ρ)) :=
    ((above j).map fun k => parcel0 ∅ h (F ρ) k j)[(above j).idxOf i]?.getD (0, [])
  have v₃ (i) : Live.val d.g (Model.round x d.p (d.seed i) i (in3 ∅ h (F ρ) i) (.three (e3 ∅ h (F ρ)) (pc i))) =
      some (.four (e4 ∅ h (F ρ) i), some (in4 ∅ h (F ρ) i)) := by
    have same (j) (m : j ∈ Rime.below i) : pc i j = parcel0 ∅ h (F ρ) i j := by
      unfold pc; rw [map_idx (mem_above.2 (mem_below.1 m))]; rfl
    have h₁ : ∀ j, (e3 ∅ h (F ρ) j).tags = .replicate (above j).length 0 := fun _ => rfl
    simp only [d, in3, Model.round, Live.val_bind, val_H, val_test, view', val_mapM', Option.bind_some, ite_bind, val_pure]
    rw [if_pos ⟨trivial, fun j m => by simp [same j m, parcel0], fun j => ⟨by simp [h₁], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩,
      mapM_eq _ _ (fun a => (.replicate (Rime.sent a i).length 0, 0)) fun a ha => by
        simp [same a ha, h₁, toyTable, toyH, parcel0, headD_one, idx' (mem_below.1 ha), hide_ones, sent_le, headD_zero, FirstEntry.deal, e1]]
    simp [toyTable, toyH, zeroAns, in4, e4, comp_def, map_const_getD]
    split <;> rfl
  refine after_together (delivers d rfl (a := in3 ∅ h (F ρ)) (r := fun i => .three (e3 ∅ h (F ρ)) (pc i)) b fun j => (k j).2)
    (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [v₃] at this; rw [this] at e; cases e
  simp only [v₃] at k
  obtain rfl : v = e4 ∅ h (F ρ) := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have v₄ (i) : Live.val d.g (Model.round x d.p (d.seed i) i _ _) = _ := Witness.val_four (C := ∅) (h := h) x fit i
  refine after_together (delivers d rfl (a := in4 ∅ h (F ρ)) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [v₄] at this; rw [this] at e; cases e
  simp only [v₄] at k
  obtain rfl : v = fun i => (0, pub0 ∅ h (F ρ), Witness.cert0 ∅ h (F ρ) i) :=
    funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have back := recovers (x := x) (read := fun b => if b then some () else none) d rfl b fun i => recover' (C := ∅) (h := h) fit i
  exact after_together back (fun r s _ _ ⟨pr, _⟩ => meets rfl (fun _ => rfl) S (by decide) [] 0 pr)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by rw [k i] at e; cases e
theorem nonces (hρ : Rowed ρ) (φ i hd salt j) :
    ((Meet.vals (tab Sign.M.sess φ) (group0 ∅ h (F ρ)) (held0 ∅ h (F ρ) i) hd salt).nonce j).isSome := by
  simp only [Meet.vals, Masked.values, Sign.ev_bind, Sign.ev_pure, Sign.ev_each, Sign.ev_map, Masked.own, Sign.ev_call, Meet.hand,
    held0, Sign.use_nonce, samp_zeroStr _ hρ.width, Option.isSome_some]
theorem goes_ok (hρ : Rowed ρ) (x S) : After (τ0 ∅ h) (answer (reasons (W0 ∅ h)) x) (carrier (p0 ∅ h (F ρ)) S [] [] 0).run
    (st0 ∅ h (F ρ)) fun o _ => o = .ok () := (goes_on hρ _ x S).mono fun o _ u => by
  rcases o with ⟨t, w⟩ | _
  swap; · rfl
  refine ((u.1 t w rfl).2.2.elim (fun c => c.2 (nonces hρ _)) fun c => c.2.1 ⟨hρ.pos, fun y => ?_⟩).elim
  have mu : Meet.muAt Sign.hash (group0 ∅ h (F ρ)).pk (format [] []) = _ :=
    (Meet.ev_mu' (g := Sign.hash) (H := fun y => call y) (fun _ => rfl) ..).symm.trans (Sign.ev_mu _ _ (fun _ => rfl) _ false)
  obtain ⟨_, e⟩ := Sign.ev_pick (V := fun _ => Out) Sign.hash (fun y => call y) (fun _ => rfl) (group0 ∅ h (F ρ)).A
    (group0 ∅ h (F ρ)).key ρ.hidden y (Sign.byte false)
  show (Meet.pickAt Sign.hash _ _ _ (Meet.muAt Sign.hash _ _) y).isSome
  rw [mu, Meet.pickAt, e]; rfl
theorem goes_refused (hρ : Rowed ρ) (x S) : After (tab Sign.M.sess fun _ _ => 255) (answer (reasons (W0 ∅ h)) x)
    (carrier (p0 ∅ h (F ρ)) S [] [] 0).run (st0 ∅ h (F ρ)) fun o _ => o = .error (.sign, fun i => if i ∈ S.1 then some .refused else none) :=
  (goes_on hρ _ x S).mono fun o _ u => by
    rcases o with ⟨t, w⟩ | _
    · obtain c | ⟨rfl, -, c⟩ := (u.1 t w rfl).2.2
      · exact (c.2 (nonces hρ _)).elim
      · rw [c fun _ => no_pick ..]
    · have a := congrArg card (u.2 rfl fun _ => no_pick ..)
      have b := (hρ.fit ∅ h).one
      rw [S.2, card_empty] at a
      exact absurd (a ▸ b : 1 ≤ 0) (by decide)
theorem two_passes {W : World ρ.n} (d : Rite ρ W) (l : d.Listed) (n : d.Drawn) (x i) (a : ∀ j, d.pay i j = [] ∨ d.hidden i j ≠ d.pay i j)
    (b : d.op i ≠ 0 ∧ ∀ k, (d.cover i).2 k ≠ 0) : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₂ i) (.two d.e₂)) =
      some (.three (d.e₃ i) ((above i).map fun j => (d.out i j).1), some (d.a₃ i)) := by
  simp only [Rite.a₂, Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, if_true, val_expand]
  refine step (fun j _ => if_pos (d.round_ok j l ..)) (step (fun j => d.w.valid _) (step (fun j _ => if_pos rfl) ?_))
  rw [val_mapM d.g (dealtBy i) _ d.N fun C hC => by rw [val_bind, val_H]; exact n C i (Rite.lead_led hC), Option.bind_some,
    val_mapM d.g (above i) _ (d.out i) fun j _ => by
      simp only [val_bind, val_H, Option.bind_some, Rite.val_pay, val_test, val_pure]; exact step (fun _ => a j) rfl,
    Option.bind_some, val_mapM d.g _ _ (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) fun _ _ => rfl, Option.bind_some]
  have z : ((above i).zip ((above i).map (d.out i))).map (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) =
      (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]; rfl
  rw [z, Rite.a₃, Rite.e₃]
  by_cases h : dealtBy i = []
  · simp only [if_pos h, val_bind, val_pure, Option.bind_some, val_idAt, List.map_map]; rfl
  · simp only [if_neg h, val_bind, val_H, val_test, val_pure, Option.bind_some, val_idAt, List.map_map]
    exact step (fun _ => b) rfl
theorem goes_check (hρ : ρ ∈ allowed) (u : ρ.dist = .uniform) (φ x S) :
    After (tab Sign.M.sess φ) (answer (reasons (Wt ∅ h fun _ _ _ _ => 0)) x) (carrier (p0 ∅ h _) S [] [] 0).run (st0 ∅ h _)
      fun o _ => o = .error (.four, fun _ => some .keyCheck) := by
  have size := (allowed_sizes ρ hρ).1
  have t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n := by omega
  let d₀ : Rite ρ (Wt ∅ h fun _ _ _ _ => 0) := ⟨tab Sign.M.sess φ, p0 ∅ h _, toySeed ρ.n, 0, fun _ => (0, fours), Rime.Witness.Honest.serves kind _⟩
  refine after_bind (p := Except.ok <$> call (Move.name _)) (after_call fun r s₁ e => ?_)
  obtain rfl : s₁ = { st0 ∅ h (fun _ _ _ _ => 0) with description := p0 ∅ h fun _ _ _ _ => 0 } := (congrArg Prod.snd (Eq.symm e)).trans
    (if_pos (And.intro rfl ⟨by simp [p0], toySeed_inj (size.2.2.trans (by decide)), fun j _ => by simp [st0, vk0, p0]⟩))
  refine after_together (starts d₀ rfl (fun _ _ => rfl) ⟨rfl, rfl, rfl⟩ rfl) (fun r s v e ⟨b, rs, k⟩ => ?_)
    fun r _ ⟨_, _, k⟩ ⟨i, e⟩ => by rw [(k i).1] at e; cases e
  let d : Rite ρ _ := { d₀ with r := rs }
  have n : d.Drawn := fun C j _ => by
    have draw (key lab) : ρ.dist.draw (Prf.use (fun _ _ _ _ => 0) key (.piece lab)) = some fours := u ▸ bounded_zero
    rw [piece, List.finRange_succ]
    simp only [pieceTries, val_bind, val_H, Option.bind_some, draw, val_need]
    rw [if_pos (.inr (by simp [Row.keeps, u]))]; rfl
  have two (i) := two_passes d (fun _ => rfl) n x i (fun j => by
      have z : d.pay i j = .replicate (Rime.sent i j).length 0 := List.map_const' ..
      have y : d.hidden i j = .replicate (Rime.sent i j).length 1 := by rw [Rite.hidden, z]; exact hide_zeros (sent_le ..)
      rw [y, z]
      exact (ones_ne (α := Key) (fun c => by simpa using congrFun c 0) _).imp_left fun c => by rw [c]; rfl)
    ⟨b_one (by decide), fun k => by
      have v : d.vw₂ = 0 := Option.some.inj ((val_viewAt ..).symm.trans ((view' ..).trans (congrArg some (if_neg fun c =>
        c.2.elim fun j e => two_ne.1 ((take_zero ..).symm.trans e)))))
      have o : d.op i ≠ 0 := b_one (by decide)
      show (if d.vw₂ ≠ 0 ∨ k.val = 0 ∧ d.op i = 0 then 0 else 1) ≠ 0
      rw [if_neg (by simp [v, o])]; exact wide_one⟩
  have bad (i) : ¬ Fine d i := fun f => by
    obtain ⟨D, a, -, c⟩ := exists_subsuperset_card_eq (n := ρ.t) (subset_univ {i}) (by simp; omega) (by simp; omega)
    have m : i ∈ D := a (mem_singleton_self i)
    obtain ⟨w, le, e⟩ := share_fours (S := ⟨D, c⟩) m
    have := (congrArg (keyCheck ρ.nb ρ.nom ρ.tilt ρ.off) e).symm.trans (f ⟨D, c⟩ m)
    rw [wide_fails (Int.natCast_nonneg _) le (rows_wide ρ hρ u)] at this
    cases this
  obtain rfl : v = d.e₁ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  refine after_together (delivers d rfl (a := d.a₁) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [d.val_one] at this; rw [this] at e; cases e
  simp only [d.val_one] at k
  obtain rfl : v = d.e₂ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  refine after_together (delivers d rfl (a := d.a₂) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [two] at this; rw [this] at e; cases e
  simp only [two] at k
  obtain rfl : v = fun i => (d.e₃ i, (above i).map fun j => (d.out i j).1) :=
    funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  refine after_together (delivers d rfl (a := d.a₃) (r := fun i => .three d.e₃ (d.parcel i)) b fun j => (k j).2)
    (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [d.val_three] at this; rw [this] at e; cases e
  simp only [d.val_three] at k
  obtain rfl : v = d.e₄ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have no (i) : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun _ q => bad i (four_fine d i t n x q)
  refine after_together (delivers d rfl (a := d.a₄) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ _ => ?_
  · have := e h; rw [(k h).1, no] at this; cases this
  · refine congrArg (fun w => Except.error (Turn.four, w)) (funext fun j => ?_)
    rw [(k j).1, no, if_pos (show Formulas.Shaped j (.four d.e₄) from fun j => by rw [Rite.e₄]; split <;> simp [*]), why_four d j t n, if_neg (bad j)]
    rfl
theorem in_toy (few : ρ.n ≤ 256) {f} (φ) {P} (k : P (Wt ∅ h f) (tab Sign.M.sess φ) (p0 ∅ h f)) : InToy ρ P :=
  ⟨_, _, _, rfl, kind, toyTable_support _ _ _ Sign.M.sess_support, by simp [p0], toySeed_inj few, k⟩
theorem can_end {f φ x S o} (k : After (tab Sign.M.sess φ) (answer (reasons (Wt ∅ h f)) x) (carrier (p0 ∅ h f) S [] [] 0).run (st0 ∅ h f)
    fun o' _ => o' = o) : CanEnd (tab Sign.M.sess φ) x (p0 ∅ h f) S [] [] 0 o := by
  have a := ev_mem (tab Sign.M.sess φ) ((carrier (p0 ∅ h f) S [] [] 0).run.serve (answer (reasons (Wt ∅ h f)) x) (st0 ∅ h f))
  generalize ev _ _ = y at a
  exact ⟨_, _, y.2, path_iff.1 Witness.first_path, fun i => by simp [vk0, p0], k y.1 y.2 (path_iff.2 a) ▸ a⟩
theorem ends : Ends := fun ρ m => by
  have hρ := rowed ρ m
  have size := (allowed_sizes ρ hρ.listed).1
  let h : Fin ρ.n := ⟨0, by omega⟩
  exact ⟨in_toy (h := h) (by omega) _ ⟨passes hρ, fun x S => can_end (goes_ok hρ x S)⟩,
    in_toy (h := h) (by omega) _ ⟨passes hρ, fun x S => can_end (goes_refused hρ x S)⟩,
    fun u => in_toy (h := h) (by omega) 0 fun x S => can_end (goes_check hρ.listed u _ x S)⟩
end HonestRun
theorem honest : Honest := ⟨stops, ends⟩
end Rime.Reasons.Witness
