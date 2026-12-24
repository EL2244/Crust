import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Closes
/-! # Steps 1 and 2 of a pool, and Prove, in the two worlds with the board -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Draws Fixed Only Tied asked bindAs blocks claimAt claimAt_congr coins_merge each_eq_fold eval_claim face_eq filled ideal_prove join_form join_still law_ideal ledgerAt list_form list_still merge number_div only_among proveAs prove_form prove_merge pure_map' reads took track)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Draws
export Glaze.Game.Argument.Host.Draws («at» leaves)
end Glaze.Game.At228.Argument.Host.Draws
namespace Glaze.Game.At228.Argument.Host.Only
export Glaze.Game.Argument.Host.Only (law)
end Glaze.Game.At228.Argument.Host.Only
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both fold maps seq)
end Glaze.Game.At228.Argument.Host.Tied
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Reduce
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest At228.Argument At228.Argument.Host
open _root_.Quantum.Extract (Call lift)
open _root_.Quantum.Extract renaming beside → besides
open Finset hiding image
variable {Γ : Setting} {τ Z : Type} {V : Z → Type} {H : Depth Γ τ} {g : Host.Fixed Γ} {gz : (z : Z) → V z} {C : Finset (Party Γ.ρ)} {k : Public}
  {i : Party Γ.ρ} {run Qa Qs Qr : ℕ}
  {w log : Log (scheme₂ Γ)} {st state : Party Γ.ρ → State₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Bench Γ} {u : τ}
  {os : Party Γ.ρ → Option Opening} {id : B32}

theorem paired_join (hK : 0 < Γ.ρ.K) {S B} (hB : 0 < B) (h : Begins C k i run Qa Qs Qr log st state (.pool1 id S B) z n (deskOf d)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os (.pool1 id S B) z d u b := by
  by_cases m : (state i).1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S
  swap; · exact paired_quiet h (.inl rfl) rfl (fun _ => rfl) rfl (by rw [join_still m]; exact .inr rfl)
  have still (s z') : Closes g k i run w log st state (.pool1 id S B) d ((.inner .refused, s), (z', none), (d, u), b)
      (closing g k i run w log st state (.pool1 id S B) (.inner .refused, s) (none, d, u) (merge z' b)) :=
    ⟨_, .inl rfl, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩
  rw [Paired, show ahead C i (st i) os d (.pool1 id S B) = pure (.pool1 id S B, d) from rfl, pure_bind,
    law_remain h.bad h.honest (h.allows _ (.inl rfl)), join_form m, lawWith_call_seq, lawWith_call_seq, asked,
    coins_merge C (some i) ⟨.take id S B, rfl⟩, unbarred, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Tied.both _ fun ⟨c, z'⟩ hc => ?_
  rcases c with _ | c
  · simp only [Function.comp, Option.elim_none, lawWith_pure, PMF.pure_bind, behindLaw, PMF.pure_map]; exact Coupled.pure (still ..)
  have small := (coins_grow (x := ⟨.take id S B, rfl⟩) hc h.sized).2.small id
  obtain ⟨-, -, rfl⟩ := took hc
  simp only [Function.comp, Option.elim_some, lawWith_sample_seq, PMF.bind_bind]
  refine Tied.both _ fun e _ => ?_
  split
  swap; · simp only [lawWith_pure, PMF.pure_bind, behindLaw, PMF.pure_map]; exact Coupled.pure (still ..)
  have (p : Round Γ) : (fun j => if j < blocks z' id * Γ.ρ.K then some (filled (e.leaves p) j) else none) = e.leaves p := by
    funext j; by_cases hj : j < blocks z' id * Γ.ρ.K <;> simp [filled, Draws.leaves, Draws.at, hj]
  simp only [lawWith_call_seq, lawWith_sample_seq, lawWith_pure, unbarred, asked, ideal₂, Option.elim_some]
  rw [use_commit]
  simp only [this, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, behindLaw, lawWith_pure, if_pos small]
  refine Tied.both _ fun root _ => ?_
  rw [PMF.bind_comm]; refine Tied.both _ fun a _ => ?_
  rw [PMF.bind_comm]; refine Tied.both _ fun a' _ => Tied.both _ fun d' hd => ?_
  obtain ⟨f, e₁, e₂, e₃⟩ := made_mem hB hK hd
  refine Coupled.pure ⟨_, .inl rfl, rfl, rfl, fun id' p q => ?_, fun id' l hl => ?_⟩
  · rw [show (deskOf d'.1).faked = _ from e₁]
    by_cases e' : id' = id
    · subst e'
      obtain rfl := Option.some_inj.1 ((update_self id' _ (st i).2).symm.trans q)
      exact ⟨f, update_self .., e₂, fun j hj => e₃ j (lt_of_mul_lt_mul_right hj (Nat.zero_le _))⟩
    · rw [update_of_ne (by simpa using e')]; exact h.faces id' p ((update_of_ne e' ..).symm.trans q)
  · rw [e₁]; exact update_of_ne (by simp [hl]) ..
theorem deep_ideal (bad : log.Corrupt = (· ∈ C)) (x) : lawWith (groundHost H g gz Qa Qs Qr) (boarded (move₂ (.ideal none x))) (⟨log, state, z⟩, u) =
    (ideal₂ (· ∈ C) none x z).map fun r => (some r.1, ⟨log, state, r.2⟩, u) := by
  rw [law_boarded, law_ideal g Qa Qs Qr bad, if_pos nofun, PMF.map_comp]; rfl
theorem paired_list (hK : 0 < Γ.ρ.K) {lines} (h : Begins C k i run Qa Qs Qr log st state (.pool2 id lines) z n (deskOf d)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os (.pool2 id lines) z d u b := by
  by_cases m : ∃ p, (state i).2 id = some p ∧ p.step = 1 ∧ lines i = p.own
  swap
  · refine paired_quiet h (.inl rfl) ?_ (fun _ => rfl) rfl (by rw [list_still fun p e n => m ⟨p, e, n⟩]; exact .inr rfl)
    simp only [ahead]
    cases e : (st i).2 id; · rfl
    obtain ⟨p, e₁, -, f⟩ := h.shadow.back e
    rw [Option.elim_some, if_neg fun c => m ⟨p, e₁, by simpa [face_eq f] using And.intro c.1 c.2.1⟩]; rfl
  obtain ⟨p, e, m⟩ := m
  obtain ⟨q, e', f⟩ := h.shadow.of e m.1.ge
  have size : q.size / Γ.ρ.K = blocks z id := by rw [(face_eq f).2.1, (h.sound.round id p e).2.1, Nat.mul_div_cancel _ hK]
  have small : q.size < 2 ^ 16 := by rw [(face_eq f).2.1, (h.sound.round id p e).2.1]; exact h.sized.small id
  have go : q.step = 1 ∧ lines i = q.own := by simpa [face_eq f] using m
  rw [Paired, list_form e m, lawWith_map, forMembers, each_eq_fold _ fun _ => ()]
  simp only [ahead, e', Option.elim_some, if_pos (And.intro go.1 (And.intro go.2 small)), bind_map_left, lawWith_seq, (face_eq f).1, size]
  refine Tied.seq (Tied.fold (u := (_, _)) (u' := (_, _)) (I := fun l u u' => u.2.1 = (z, none) ∧
    u' = (u.2.2.1.1, ⟨log, state, merge z u.2.2.2⟩, u.2.2.1.2) ∧
    u.2.2.1.1.faked = d.faked ∧ ∀ j ∉ l, j ∈ p.set → u.2.2.2.bound (id, j, (lines j).1) ≠ none) ?_ _
    ⟨rfl, rfl, rfl, fun j c => (c (List.mem_finRange j)).elim⟩) ?_
  · rintro j l ⟨v, a, d', b'⟩ _ ⟨rfl, rfl, a₁, a₂⟩
    by_cases hj : j ∈ p.set
    · simp only [if_pos hj, lawWith_map, lawWith_call, unbarred, lawWith_seq, law_bench, PMF.bind_map]
      rw [use_accept, lookLaw, seated, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine Tied.both _ fun x hx => ?_
      simp only [Function.comp, deep_ideal h.bad, ideal₂, pure_map']
      refine (congrArg (Tied _ _) (PMF.pure_bind ..)).mpr (Coupled.pure ⟨rfl, rfl,
        (look_mem ((PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩)).trans a₁, fun j' c c' => ?_⟩)
      by_cases e : (id, j', (lines j').1) = (id, j, (lines j).1)
      · simp [bindAs, e]
      · simpa only [bindAs, update_of_ne e] using a₂ j' (fun c'' => (List.mem_cons.1 c'').elim (fun e' => e (by rw [e'])) c) c'
    · simp only [if_neg hj, map_pure, lawWith_pure]
      exact Coupled.pure ⟨rfl, rfl, a₁, fun j' c c' => a₂ j' (fun c'' => (List.mem_cons.1 c'').elim (fun e' => hj (e' ▸ c')) c) c'⟩
  · rintro ⟨v, a, d', b'⟩ _ ⟨rfl, rfl, a₁, a₂⟩
    have := Host.Only.law (H := asked C i) (e := Host.reads (merge z b')) (s := merge z b')
      (only_among (A := fun x => ∃ l ∈ p.set, x = .accept (id, l, (lines l).1))
      (S := p.set) (d := ()) (f := fun l => call (Ask₂.accept (id, l, (lines l).1))) fun l hl => .call ⟨l, hl, rfl⟩) (by
        rintro _ ⟨l, hl, rfl⟩
        obtain ⟨y, hy : b'.bound _ = _⟩ := Option.ne_none_iff_exists'.1 (a₂ l nofun hl)
        simp only [asked, ideal₂, merge, hy, Option.some_or]; rw [← hy, update_eq_self]; rfl)
    rw [law_remain h.bad h.honest (h.allows _ (.inl rfl)), list_form e m, lawWith_map, this]
    simp only [PMF.pure_map, PMF.pure_bind, behindLaw, Function.comp]
    exact Coupled.pure ⟨_, .inl rfl, rfl, rfl, h.faces.keep a₁ nofun, fun _ _ _ => by rw [a₁]⟩
theorem paired_prove {j m xs} (h : Begins C k i run Qa Qs Qr log st state (.prove id j m xs) z n (deskOf d)) :
    Paired H g gz C k i run Qa Qs Qr w log st state os (.prove id j m xs) z d u b := by
  obtain ⟨x, p, ct, c, a⟩ | ⟨s', e, -⟩ := prove_cases (g := g) (run := run) (id := id) h.sound j m xs
  swap; · exact paired_quiet h (.inl rfl) rfl (fun _ => rfl) rfl (by rw [e]; exact .inr rfl)
  obtain ⟨picks, o, stage, -⟩ := a.stage
  obtain ⟨p', e₁, -, e₃, e₄, -, e₆⟩ := h.sound.held id x a.held
  obtain rfl := Option.some_inj.1 (a.round.symm.trans e₁)
  obtain ⟨q, e', f⟩ := h.shadow.of e₁ e₄
  obtain ⟨y, f₁ : d.faked _ = _, f₂, f₃⟩ := h.faces id q e'
  have hb : y.block (number j m / Γ.ρ.K) ≠ none := f₃ _ (by
    rw [number_div, (face_eq f).2.1, (h.sound.round id p e₁).2.1, ← e₃]
    exact Nat.mul_lt_mul_of_pos_right ((e₆ j).1 (by simp [stage])).2 m.pos)
  rw [Paired, show ahead C i (st i) os d (.prove id j m xs) = pure (.prove id j m xs, d) from rfl, pure_bind,
    law_remain h.bad h.honest (h.allows _ (.inl rfl)), prove_form a]
  simp only [lawWith_map, lawWith_call, unbarred]
  rw [use_prove]
  simp only [asked, ideal_prove, prove_merge, f₁, Option.elim_some, f₂, (face_eq f).2.2.1,
    PMF.pure_map, PMF.pure_bind, PMF.map_comp]
  generalize proveAs .. = r
  obtain ⟨_ | _, b'⟩ := r
  · simp only [Bool.false_eq_true, if_false, behindLaw, PMF.pure_map]
    exact Coupled.pure ⟨_, .inl rfl, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩
  · have l (y ℓ) : ledgerAt g k i run (.inr (.prove id j m xs)) (.proved y ℓ) (st i) = (state i).1.2.1.staged id x j (.proved ct m c xs) := by
      rw [h.shadow.ledgerAt, a.code]; rfl
    have cl (y ℓ) := eval_claim (g := g) (t := track g i k run (.inr (.prove id j m xs)) (.proved y ℓ) (st i)) (id := id) (b := j)
      ((update_self id _ (st i).2).trans (by rw [e']; rfl)) ((congrArg (·.pools id) (l y ℓ)).trans (update_self ..)) (update_self ..) i ℓ
    have cc (u) : claimAt g { q with coins := u } = claimAt g p := claimAt_congr (face_eq f).2.2.2.2.1 (face_eq f).2.2.2.2.2.1
    simp only [if_true, behindLaw, cl, Option.elim_some, cc]
    refine Tied.maps _ fun r hr => ?_
    obtain ⟨r₁, r₂⟩ := open_mem (d := (d, u)) f₁ hb hr
    simp only [Function.comp, r₁, if_true]
    exact ⟨_, .inl rfl, rfl, rfl, h.faces.keep r₂ nofun, fun _ _ _ => by rw [r₂]⟩

end Glaze.Game.At228.Quantum.Argument.Reduce
