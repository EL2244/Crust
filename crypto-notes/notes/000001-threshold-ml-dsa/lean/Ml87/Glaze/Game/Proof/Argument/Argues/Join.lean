import Ml87.Glaze.Game.Proof.Argument.Argues.Ends
-- A copy of `Glaze.Game.Proof.Argument.Argues.Join` at the constants of ML-DSA-87.
/-! # Steps 1 and 2 of a pool, and Prove, in the two worlds with the board -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image

section Loops
variable {Q Q' α δ δ' σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem each_eq_fold {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) :
    each n f = (List.finRange n).foldlM (fun v j => update v j <$> f j) v := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    have (l : List (Fin n)) (a : α) (v : Fin n → α) : l.foldlM (fun (v : Fin (n + 1) → α) j => update v j.succ <$> f j.succ) (Fin.cons a v) =
        (Fin.cons a · : _ → Fin (n + 1) → α) <$> l.foldlM (fun v j => update v j <$> f j.succ) v := by
      induction l generalizing v with
      | nil => rfl
      | cons j l ih => simp only [List.foldlM_cons, bind_map_left, _root_.map_bind, ← Fin.cons_update, ih]
    rw [List.finRange_succ, List.foldlM_cons, each_succ, bind_map_left]
    congr 1; funext a
    rw [List.foldlM_map, ← Fin.cons_self_tail v, Fin.update_cons_zero, this, ← ih, bind_pure_comp]
/-- Two loops over one list, with an invariant that reads the part of the list that is left. -/
theorem Tied.fold {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q') → τ → PMF (R' x × τ)} {f : δ → ι → Prog Q R δ} {f' : δ' → ι → Prog Q' R' δ'}
    {I : List ι → δ × σ → δ' × τ → Prop}
    (step : ∀ j l u u', I (j :: l) u u' → Tied (I l) (lawWith H (f u.1 j) u.2) (lawWith H' (f' u'.1 j) u'.2)) (l : List ι) {u u'}
    (h : I l u u') : Tied (I []) (lawWith H (l.foldlM f u.1) u.2) (lawWith H' (l.foldlM f' u'.1) u'.2) := by
  induction l generalizing u u' with
  | nil => exact Coupled.pure h
  | cons j l ih => simp only [List.foldlM_cons, lawWith_seq]; exact (step j l u u' h).seq fun _ _ => ih
end Loops

variable {Γ : Setting} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs Qr : ℕ} {w log : Log (scheme₂ Γ)}
  {st state : Party Γ.ρ → State₂ Γ} {z b : Ideal Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Opening} {id : B32}
theorem Begins.join {S B} (h : Begins C k i run Qa Qs Qr log st state (.pool1 id S B) z n d) :
    Claim g C k i run Qa Qs Qr w log st state os (.pool1 id S B) z d b := by
  by_cases m : (state i).1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S
  swap; · exact h.quiet (.inl rfl) rfl (fun _ => rfl) rfl (by rw [join_still m]; exact .inr rfl)
  have still (s z') : Ends g k i run w log st state (.pool1 id S B) d ((.inner .refused, s), (z', none), d, b)
      (ending g k i run w log st state (.pool1 id S B) (.inner .refused, s) (none, d) (merge z' b)) :=
    ⟨_, .inl rfl, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩
  rw [Claim, show before i (st i) os d (.pool1 id S B) = pure (.pool1 id S B, d) from rfl, pure_bind,
    law_rest h.bad h.honest (h.allows _ (.inl rfl)), join_form m, lawWith_call_seq, lawWith_call_seq, asked,
    coins_merge C (some i) ⟨.take id S B, rfl⟩, loose, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Tied.both _ fun ⟨c, z'⟩ hc => ?_
  rcases c with _ | c
  · simp only [Function.comp, Option.elim_none, lawWith_pure, PMF.pure_bind, afterLaw, PMF.pure_map]; exact Coupled.pure (still ..)
  obtain ⟨-, -, rfl⟩ := took hc
  simp only [Function.comp, Option.elim_some, lawWith_sample_seq, PMF.bind_bind]
  refine Tied.both _ fun e _ => ?_
  split
  swap; · simp only [lawWith_pure, PMF.pure_bind, afterLaw, PMF.pure_map]; exact Coupled.pure (still ..)
  have (p : Round Γ) : (fun j => if j < blocks z' id * Γ.ρ.K then some (filled (e.leaves p) j) else none) = e.leaves p := by
    funext j; by_cases hj : j < blocks z' id * Γ.ρ.K <;> simp [filled, Draws.leaves, Draws.at, hj]
  simp only [lawWith_call_seq, lawWith_sample_seq, lawWith_pure, loose, asked, ideal₂, Option.elim_some]
  rw [board_commit]
  simp only [this, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, afterLaw, lawWith_pure]
  refine Tied.both _ fun root _ => ?_
  rw [PMF.bind_comm]; refine Tied.both _ fun a _ => ?_
  rw [PMF.bind_comm]; refine Tied.both _ fun a' _ => Tied.both _ fun d' hd => ?_
  obtain ⟨f, e₁, e₂, e₃⟩ := mem_made hd
  refine Coupled.pure ⟨_, .inl rfl, rfl, rfl, fun id' p q => ?_, fun id' l hl => ?_⟩ <;> rw [e₁]
  · by_cases e' : id' = id
    · subst e'
      obtain rfl := Option.some_inj.1 ((update_self id' _ (st i).2).symm.trans q)
      exact ⟨f, update_self .., e₂, fun j hj => e₃ j (lt_of_mul_lt_mul_right hj (Nat.zero_le _))⟩
    · rw [update_of_ne (by simpa using e')]; exact h.faces id' p ((update_of_ne e' ..).symm.trans q)
  · exact update_of_ne (by simp [hl]) ..

/-- What the board answers to calls that change nothing. -/
def reads (z : Ideal Γ) : (x : Ask₂ Γ) → x.Ans
  | .verify r s => decide (z.proved (r, s.shown) ≠ none)
  | .make .. | .bind .. | .accept _ => () | .commit .. => 0 | .take .. => none | .prove .. => false
theorem only_among {Q α : Type} {R : Q → Type} {A : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l ∈ S, Only A (f l)) : Only A (forMembers S d f) := Only.each fun l => by split; exacts [h l ‹_›, trivial]
theorem Begins.list (hK : 0 < Γ.ρ.K) {lines} (h : Begins C k i run Qa Qs Qr log st state (.pool2 id lines) z n d) :
    Claim g C k i run Qa Qs Qr w log st state os (.pool2 id lines) z d b := by
  by_cases m : ∃ p, (state i).2 id = some p ∧ p.step = 1 ∧ lines i = p.own
  swap
  · refine h.quiet (.inl rfl) ?_ (fun _ => rfl) rfl (by rw [list_still fun p e n => m ⟨p, e, n⟩]; exact .inr rfl)
    simp only [before]
    cases e : (st i).2 id; · rfl
    obtain ⟨p, e₁, -, f⟩ := h.shadow.back e
    rw [Option.elim_some, if_neg fun c => m ⟨p, e₁, by simpa [face_eq f] using c⟩]; rfl
  obtain ⟨p, e, m⟩ := m
  obtain ⟨q, e', f⟩ := h.shadow.of e m.1.ge
  have size : q.size / Γ.ρ.K = blocks z id := by rw [(face_eq f).2.1, (h.sound.round id p e).2.1, Nat.mul_div_cancel _ hK]
  rw [Claim, list_form e m, lawWith_map, forMembers, each_eq_fold _ fun _ => ()]
  simp only [before, e', Option.elim_some, if_pos (show q.step = 1 ∧ lines i = q.own by simpa [face_eq f] using m), bind_map_left,
    lawWith_seq, (face_eq f).1, size]
  refine Tied.seq (Tied.fold (u := (_, _)) (u' := (_, _)) (I := fun l u u' => u.2.1 = (z, none) ∧ u' = (u.2.2.1, ⟨log, state, merge z u.2.2.2⟩) ∧
    u.2.2.1.faked = d.faked ∧ ∀ j ∉ l, j ∈ p.set → u.2.2.2.bound (id, j, (lines j).1) ≠ none) ?_ _
    ⟨rfl, rfl, rfl, fun j c => (c (List.mem_finRange j)).elim⟩) ?_
  · rintro j l ⟨v, a, d', b'⟩ _ ⟨rfl, rfl, a₁, a₂⟩
    by_cases hj : j ∈ p.set
    · simp only [if_pos hj, lawWith_map, lawWith_call, loose, lawWith_seq, law_look, PMF.bind_map]
      rw [board_accept, PMF.map_comp, PMF.map_comp]
      refine Tied.both _ fun x hx => ?_
      simp only [Function.comp, law_ideal g Qa Qs Qr h.bad, Option.not_mem_none, false_imp_iff, implies_true, if_true, ideal₂, pure_map']
      refine (congrArg (Tied _ _) (PMF.pure_bind ..)).mpr (Coupled.pure ⟨rfl, rfl, (look_faked hx).trans a₁, fun j' c c' => ?_⟩)
      by_cases e : (id, j', (lines j').1) = (id, j, (lines j).1)
      · simp [bindAs, e]
      · simpa only [bindAs, update_of_ne e] using a₂ j' (fun c'' => (List.mem_cons.1 c'').elim (fun e' => e (by rw [e'])) c) c'
    · simp only [if_neg hj, map_pure, lawWith_pure]
      exact Coupled.pure ⟨rfl, rfl, a₁, fun j' c c' => a₂ j' (fun c'' => (List.mem_cons.1 c'').elim (fun e' => hj (e' ▸ c')) c) c'⟩
  · rintro ⟨v, a, d', b'⟩ _ ⟨rfl, rfl, a₁, a₂⟩
    have := Only.law (H := asked C i) (e := reads (merge z b')) (s := merge z b') (only_among (A := fun x => ∃ l ∈ p.set, x = .accept (id, l, (lines l).1))
      (S := p.set) (d := ()) (f := fun l => call (Ask₂.accept (id, l, (lines l).1))) fun l hl => .call ⟨l, hl, rfl⟩) (by
        rintro _ ⟨l, hl, rfl⟩
        obtain ⟨y, hy : b'.bound _ = _⟩ := Option.ne_none_iff_exists'.1 (a₂ l nofun hl)
        simp only [asked, ideal₂, merge, hy, Option.some_or]; rw [← hy, update_eq_self]; rfl)
    rw [law_rest h.bad h.honest (h.allows _ (.inl rfl)), list_form e m, lawWith_map, this]
    simp only [PMF.pure_map, PMF.pure_bind, afterLaw, Function.comp]
    exact Coupled.pure ⟨_, .inl rfl, rfl, rfl, h.faces.keep a₁ nofun, fun _ _ _ => by rw [a₁]⟩
theorem claimAt_congr {p q : Round Γ} (e : q.seed = p.seed) (e' : q.lam = p.lam) (e'' : q.set = p.set) : claimAt g q = claimAt g p := by
  unfold claimAt; rw [e, e', e'']
theorem Begins.prove {j m xs} (h : Begins C k i run Qa Qs Qr log st state (.prove id j m xs) z n d) :
    Claim g C k i run Qa Qs Qr w log st state os (.prove id j m xs) z d b := by
  obtain ⟨x, p, ct, c, a⟩ | ⟨s', e, -⟩ := prove_cases (g := g) (run := run) (id := id) h.sound j m xs
  swap; · exact h.quiet (.inl rfl) rfl (fun _ => rfl) rfl (by rw [e]; exact .inr rfl)
  obtain ⟨picks, o, stage, -⟩ := a.stage
  obtain ⟨p', e₁, -, e₃, e₄, -, e₆⟩ := h.sound.held id x a.held
  obtain rfl := Option.some_inj.1 (a.round.symm.trans e₁)
  obtain ⟨q, e', f⟩ := h.shadow.of e₁ e₄
  obtain ⟨y, f₁, f₂, f₃⟩ := h.faces id q e'
  have hb : y.block (number j m / Γ.ρ.K) ≠ none := f₃ _ (by
    rw [number_div, (face_eq f).2.1, (h.sound.round id p e₁).2.1, ← e₃]
    exact Nat.mul_lt_mul_of_pos_right ((e₆ j).1 (by simp [stage])).2 m.pos)
  rw [Claim, show before i (st i) os d (.prove id j m xs) = pure (.prove id j m xs, d) from rfl, pure_bind,
    law_rest h.bad h.honest (h.allows _ (.inl rfl)), prove_form a]
  simp only [lawWith_map, lawWith_call, loose]
  rw [board_prove]
  simp only [asked, ideal_prove, prove_merge, f₁, Option.elim_some, f₂, (face_eq f).2.2.1,
    PMF.pure_map, PMF.pure_bind, PMF.map_comp]
  generalize proveAs .. = r
  obtain ⟨_ | _, b'⟩ := r
  · simp only [Bool.false_eq_true, if_false, afterLaw, PMF.pure_map]
    exact Coupled.pure ⟨_, .inl rfl, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩
  · have l (y ℓ) : ledgerAt g k i run (.inr (.prove id j m xs)) (.proved y ℓ) (st i) = (state i).1.2.1.staged id x j (.proved ct m c xs) := by
      rw [h.shadow.ledgerAt, a.code]; rfl
    have cl (y ℓ) := eval_claim (g := g) (t := track g i k run (.inr (.prove id j m xs)) (.proved y ℓ) (st i)) (id := id) (b := j)
      ((update_self id _ (st i).2).trans (by rw [e']; rfl)) ((congrArg (·.pools id) (l y ℓ)).trans (update_self ..)) (update_self ..) i ℓ
    have cc (u) : claimAt g { q with coins := u } = claimAt g p := claimAt_congr (face_eq f).2.2.2.2.1 (face_eq f).2.2.2.2.2.1 (face_eq f).1
    simp only [if_true, afterLaw, cl, Option.elim_some, cc]
    refine Tied.maps _ fun r hr => ?_
    obtain ⟨r₁, r₂⟩ := mem_opening f₁ hb hr
    simp only [Function.comp, r₁, if_true]
    exact ⟨_, .inl rfl, rfl, rfl, h.faces.keep r₂ nofun, fun _ _ _ => by rw [r₂]⟩

end Glaze.Game.Argument.Host
