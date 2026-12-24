import SeedEngine.Proof.Game.ToIdealTwin
/-! The message of a round, with the helper and in the simulator. -/
noncomputable section
namespace SeedEngine.Proof.Game.ToIdeal
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {α β : Type}

/-- The entries of `w'` on `D` and those of `w` elsewhere. -/
def cross (D : G.Spot → Prop) (w w' : G.Msg) : G.Msg := fun y => if D y then w' y else w y

/-- The values on a set of places. -/
def within (S : Finset G.Place) (e : G.Replies) : G.Replies := fun p => if p ∈ S then e p else 0

theorem mean_cross (D : G.Spot → Prop) (g : G.Msg → G.Msg → ℝ≥0∞) :
    mean (unif G.Msg) (fun w => mean (unif G.Msg) fun w' => g (cross D w w') (cross D w' w)) =
      mean (unif G.Msg) fun w => mean (unif G.Msg) fun w' => g w w' := by
  have i : Involutive fun w : G.Msg × G.Msg => (cross D w.1 w.2, cross D w.2 w.1) := fun w => by
    refine Prod.ext ?_ ?_ <;> funext y <;> by_cases h : D y <;> simp [cross, h]
  have := mean_unif_equiv i.toPerm fun w => g w.1 w.2
  rwa [mean_unif_prod, mean_unif_prod] at this

theorem Twin.draws (D : G.Spot → Prop) {rid : G.Dg} {S : Finset G.Spot} {v : G.Seen} {z : ℕ → G.K.Λ}
    {ask A₀ A : Finset G.Place} {f : G.Replies → G.Msg → G.Msg → Plays G α} {f' : G.Replies → G.Msg → G.Msg → G.Acts α}
    (e : ∀ a w w', Twin X M (f (within A₀ a) (mixed S ask (within ask a) w) w') (f' (within A a) (cross D w w') (cross D w' w))) :
    Twin X M (Game.adv (.show rid A₀) >>= fun a => help (.reveal rid S v z ask) >>= fun u => sample (unif G.Msg) >>= f a u)
      (call (Adv.show rid A) >>= fun a => sample (unif G.Msg) >>= fun u => sample (unif G.Msg) >>= f' a u) :=
  fun u => ext_mean fun φ => by
    rw [mean_lawWith_seq, law_adv, law_show, mean_pure, mean_lawWith_seq, law_reveal, mean_map, mean_lawWith_call_seq,
      law_show, mean_pure]
    simp only [mean_lawWith_sample_seq]
    refine Eq.trans ?_ (mean_cross D _)
    exact congrArg _ (funext fun w => congrArg _ (funext fun w' => congrArg (mean · φ) (e _ w w' u)))

theorem twin_part (rid : G.Dg) (v : G.Seen) (z : ℕ → G.K.Λ) (j : G.H) {i : ℕ} (hi : i < parts G.deep) :
    Twin X M ((·.part j i) <$> help (.reveal rid {y | ∃ k, y = .part j k ∧ k.val = i} v z ∅))
      (sample (unif (G.K.Λ × G.K.Λ))) := by
  rw [← bind_pure_comp, ← bind_pure (sample _)]
  refine .reveal (fun w => w (.part j ⟨i, hi⟩)) (mean_msg_at (.part j ⟨i, hi⟩)) fun a w => .pure_eq ?_
  simp [Msg.part, hi, mixed]

theorem owner_none {P : G.Program} {y : G.Spot} {j : G.H} (h : j ∈ P.senders y) : P.owner y = none := by
  cases y with
  | prog p =>
    simp only [Program.senders, Program.owner] at h ⊢
    revert h; cases P.role p <;> simp
  | coin | level | opened | bundle => rfl
  | _ => simp [Program.senders] at h

theorem not_ends_part {P : G.Program} {j l : G.H} {i} {s : G.H → Option G.Msg} : ¬ P.Ends (.part l i) j s := by
  rintro (h | ⟨⟨_, ⟨⟩, -⟩, -⟩)
  exact notMem_empty _ h.1

/-- The message before the parts of the tree, from the values `τ` for the record and the uniform values `u`. -/
def body (s : G.Sim) (j : G.H) (L : G.Copy) (T : G.Track) (las : G.H → G.Lass) (b : G.Replies) (τ u : G.Msg) : G.Msg :=
  let P := L.req.prog
  let v := L.view
  let r := v.len + 1
  let ends (y : G.Spot) : Prop := P.when y = r ∧ P.Ends y j (s.sent r v.now)
  let κ := P.offset T (s.table P) las v
  let mine (z : ℕ → G.K.Λ) : G.Msg := fun y =>
    if h : Nonempty G.Priv then P.listed (T.world (s.table P) v.rid 0 j) h.some v.seen 0 z y else 0
  fun y =>
    if P.when y = r ∧ (P.owner y = some j ∨ j ∈ P.senders y) then
      if P.IsSum y ∨ P.Given y then (match y with | .prog p => b p | _ => 0)
      else if P.owner y = some j then (if j ∈ G.plus.1 then mine 0 y else τ y)
      else if y.IsBundle then P.packed T (s.table P) las v (s.sent r v.now)
        (fun p => if P.Recorded (.prog p) ∧ ends (.prog p) then τ (.prog p) else T.value (.prog p)) j u y
      else if ends y then τ y + κ y - ∑ l ∈ (P.senders y \ G.corrupt).erase j, ((s.sent r v.now l).map (· y)).getD 0
      else u y
    else 0

/-- The message and the track at the end of a round. -/
def finish (s : G.Sim) (j : G.H) (L : G.Copy) (T : G.Track) (part : ℕ → G.K.Λ × G.K.Λ) (τ m : G.Msg) : G.Msg × G.Track :=
  let P := L.req.prog
  let v := L.view
  let r := v.len + 1
  let ends (y : G.Spot) : Prop := P.when y = r ∧ P.Ends y j (s.sent r v.now)
  let deals : Prop := r = P.tied + 4 ∧ j ∈ P.dealers
  let m' := if deals then m.fill j part (parts (P.layers j)) else m
  let record : (y : G.Spot) → Option (Spot.V G y) := fun y =>
    if P.Recorded y ∧ ends y then some (τ y) else if P.Recorded y ∧ P.when y = r ∧ P.owner y = some j then some (m' y)
    else T.record y
  (m', { T with record := record })

section
variable {s : G.Sim} {j : G.H} {L : G.Copy} {T : G.Track} {τ τ' u u' : G.Msg}

variable (s j L) in
/-- The message of `j` completes the place. -/
abbrev Completes (y : G.Spot) : Prop := L.req.prog.when y = L.view.len + 1 ∧
  L.req.prog.Ends y j (s.sent (L.view.len + 1) L.view.now)

variable (s j L) in
/-- The round reads the value for the record at this place. -/
def Reads (y : G.Spot) : Prop := L.req.prog.Recorded y ∧
  (Completes s j L y ∨ (L.req.prog.when y = L.view.len + 1 ∧ L.req.prog.owner y = some j)) ∧ ∀ l i, y ≠ .part l i

theorem body_congr (hτ : ∀ y, Reads s j L y → τ y = τ' y) (hu : ∀ y, ¬ Completes s j L y ∨ y.IsBundle → u y = u' y)
    (las : G.H → G.Lass) (b : G.Replies) {y : G.Spot} (hy : ∀ i, y = .part j i → L.req.prog.when y ≠ L.view.len + 1) :
    body s j L T las b τ u y = body s j L T las b τ' u' y := by
  unfold body
  dsimp only
  refine ite_congr rfl (fun h₁ => ite_congr rfl (fun _ => rfl) fun h₂ => ite_congr rfl (fun h₃ => ite_congr rfl (fun _ => rfl)
    fun h₄ => ?_) fun h₃ => ite_congr rfl (fun h₅ => ?_) fun h₅ => ite_congr rfl (fun h₆ => ?_) fun h₆ => hu y (.inl h₆))
    fun _ => rfl
  all_goals push Not at h₂
  · refine hτ y ⟨⟨by omega, h₂.1, h₂.2, fun l hl => ?_, ?_⟩, .inr ⟨h₁.1, h₃⟩, ?_⟩
    · rwa [Option.some.inj (hl.symm.trans h₃)]
    · rintro ⟨c, rfl⟩; cases h₃
    · rintro l i rfl
      obtain rfl : l = j := Option.some.inj h₃
      exact hy i rfl h₁.1
  · obtain ⟨c, rfl⟩ := id h₅
    simp only [Program.packed, hu _ (.inr h₅)]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    congr 3
    funext p
    exact congrArg _ (ite_congr rfl (fun k => hτ _ ⟨k.1, .inl k.2, nofun⟩) fun _ => rfl)
  · rw [hτ y ⟨⟨by omega, h₂.1, h₂.2, fun l hl => (nomatch (owner_none (h₁.2.resolve_left h₃)).symm.trans hl), h₅⟩, .inl h₆, ?_⟩]
    rintro l i rfl
    exact not_ends_part h₆.2

theorem finish_congr (part : ℕ → G.K.Λ × G.K.Λ) {m m' : G.Msg} (hτ : ∀ y, Reads s j L y → τ y = τ' y)
    (hm : ∀ y, (∀ i, y = .part j i → L.req.prog.when y ≠ L.view.len + 1) → m y = m' y) :
    finish s j L T part τ m = finish s j L T part τ' m' := by
  have w (i) (h : L.req.prog.when (.part j i) = L.view.len + 1) :
      (L.view.len + 1 = L.req.prog.tied + 4 ∧ j ∈ L.req.prog.dealers) ∧ i.val < parts (L.req.prog.layers j) := by
    simp only [Program.when] at h
    split_ifs at h with c
    exact ⟨⟨h.symm, c.1⟩, c.2⟩
  have e : (if L.view.len + 1 = L.req.prog.tied + 4 ∧ j ∈ L.req.prog.dealers then m.fill j part (parts (L.req.prog.layers j))
      else m) = if L.view.len + 1 = L.req.prog.tied + 4 ∧ j ∈ L.req.prog.dealers then
        m'.fill j part (parts (L.req.prog.layers j)) else m' := by
    funext y
    split_ifs with c
    · cases y with
      | part l i =>
        simp only [Msg.fill]
        split_ifs with d
        · rfl
        · exact hm _ fun k e h => by cases e; exact d ⟨rfl, (w _ h).2⟩
      | _ => exact hm _ fun k e => by cases e
    · exact hm y fun k e h => by subst e; exact c (w _ h).1
  unfold finish
  dsimp only
  rw [e]
  congr 2
  funext y
  split_ifs with c <;> try rfl
  all_goals
    rw [hτ y ⟨c.1, .inl c.2, ?_⟩]
    rintro l i rfl
    exact not_ends_part c.2.2

theorem round_congr (part : ℕ → G.K.Λ × G.K.Λ) (las : G.H → G.Lass) (b : G.Replies) (hτ : ∀ y, Reads s j L y → τ y = τ' y)
    (hu : ∀ y, ¬ Completes s j L y ∨ y.IsBundle → u y = u' y) :
    finish s j L T part τ (body s j L T las b τ u) = finish s j L T part τ' (body s j L T las b τ' u') :=
  finish_congr part hτ fun _ hy => body_congr hτ hu las b hy
end

theorem Twin.adv_eq {j : G.H} {n : ℕ} {e a a' : G.Replies} (h : a = a') :
    Twin X M (Game.adv (.enter j n e a)) (call (Adv.enter j n e a')) := h ▸ Twin.adv _

theorem matched_of_loose {P : G.Program} {p : G.Place} (h : P.Loose p) : P.Matched p := by
  obtain ⟨S, φ, w, h⟩ := h
  simp only [Program.Matched, h]

theorem matched_of_owner {P : G.Program} {p : G.Place} {j : G.H} (hR : P.Recorded (.prog p)) (h : P.owner (.prog p) = some j)
    (d : Prop) : P.Matched p ∧ ¬ P.Asks d p := by
  have h₁ := hR.2.2.2.1 j h
  have h₂ := hR.2.2.1
  simp only [Program.owner, Program.Matched, Program.Asks, Program.Opens, Program.Loose, Program.Given] at h h₂ ⊢
  rcases e : P.role p with _ | ⟨l, a⟩ | ⟨l, a⟩ | _ | _ | _ | _ <;> simp only [e] at h <;> try cases h
  · simpa using h₁
  · exact absurd ⟨p, rfl, .inl ⟨_, _, e⟩⟩ h₂

theorem parts_mono {a b : ℕ} (h : a ≤ b) : parts a ≤ parts b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

theorem twin_round (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track)
    (hL : j ∈ L.req.prog.dealers → L.req.prog.layers j ≤ G.deep) :
    Twin X M (sendsRound₀ s j n L T) (sendsRound s j n L T) := by
  unfold sendsRound₀ sendsRound
  refine (Twin.adv _).bind fun las => ?_
  refine .draws (fun y => (∃ p, y = .prog p ∧ ¬ L.req.prog.Matched p) ∧ Completes s j L y) fun a w w' => ?_
  have hu (y) (h : ¬ Completes s j L y ∨ y.IsBundle) :
      w' y = cross (fun y => (∃ p, y = .prog p ∧ ¬ L.req.prog.Matched p) ∧ Completes s j L y) w' w y := by
    refine (if_neg fun k => h.elim (· k.2) ?_).symm
    rintro ⟨b, rfl⟩
    obtain ⟨⟨_, ⟨⟩, -⟩, -⟩ := k
  dsimp only
  refine .bind ?_ fun b => .bind (twin_grow _ fun i hi z => ?_) fun g => .pure_eq ?_
  · refine .adv_eq (funext fun p => ?_)
    split_ifs with h
    exacts [rfl, hu _ (.inl h)]
  · refine .ite (fun _ => .pure _) fun _ => twin_part _ _ _ _ ?_
    split_ifs at hi with c
    exacts [hi.trans_le (parts_mono (hL c.2)), absurd hi (Nat.not_lt_zero _)]
  · refine round_congr (s := s) (L := L) (T := T) g.2.2 las b (fun y hy => ?_) hu
    obtain ⟨hR, hE, hp⟩ := hy
    cases y with
    | prog p =>
      have hC : Completes s j L (.prog p) ∨ (L.req.prog.Matched p ∧ ¬ L.req.prog.Asks T.doomed p) :=
        hE.imp id fun h => matched_of_owner hR h.2 _
      rcases hs : T.spoil with _ | W
      · rcases hr : T.record (.prog p) with _ | x
        · by_cases hm : L.req.prog.Matched p <;> by_cases ha : L.req.prog.Asks T.doomed p <;>
            simp only [hm, ha, not_true, not_false_iff, and_false, and_true, false_and, or_false, or_true] at hC <;>
            simp [mixed, within, cross, Wanted, hR, hE, hs, hr, hm, ha, hC]
        · simp only [hr, Option.getD_some]
      · by_cases hl : L.req.prog.Loose p
        · simp [mixed, cross, Wanted, hR, hE, hs, hl, matched_of_loose hl]
        · simp only [hl, if_false]
    | part l i => exact absurd rfl (hp l i)
    | _ =>
      simp only [mixed, cross, reduceCtorEq, false_and, exists_false, if_false]
      exact if_pos (mem_filter.2 ⟨mem_univ _, hR, hE, trivial⟩)

end SeedEngine.Proof.Game.ToIdeal
