import NunatakCores.Entries.Proof.Enter
/-! # Each step of the functionality, with late dithers, beside the step of the reduction -/
noncomputable section
namespace NunatakCores.Entries
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {Q : ℕ} {g : Bytes → Out} {key : Key} {e : Extra Γ} {γ : Type}
variable {N : Notes p Γ} {X : Full p Γ} {c : Name → PMF High} {B : Book p Γ} {W : Side p Γ} {s : Seen p} {V : Vault p} {n : ℕ} {r : Request p Γ}

/-- A step with early dithers. -/
def er (k : Touch Name) (f : High → PMF γ) (U : Name → High) : PMF (γ × (Name → High)) := match k with
  | .idle => (f 0).map (·, U) | .read a => (f (U a)).map (·, U) | .set a => (unif High).bind fun u => (f 0).map (·, update U a u)
/-- A step with late dithers. -/
def lz (k : Touch Name) (f : High → PMF γ) (c : Name → PMF High) : PMF (γ × (Name → PMF High)) := match k with
  | .idle => (f 0).map (·, c) | .read a => (c a).bind fun u => (f u).map (·, update c a (.pure u))
  | .set a => (f 0).map (·, update c a (unif High))
/-- The dither that a step sets or reads. The entry of the hidden signer counts as a reading. -/
def stepKind (n : ℕ) (r : Request p Γ) (N : Notes p Γ) : Step p Γ → Touch Name
  | .start i => .set (n, i)
  | .enter i j .. => if N.Last (n, i) r.crew j ∨ j = Γ.hidden r.crew then .read (n, i) else .idle
  | .showDither i => .read (n, i)
  | _ => .idle
variable (e) in
def ans (A : Mat) (n : ℕ) (r : Request p Γ) (N : Notes p Γ) (x : Step p Γ) (B : Book p Γ) (X : Full p Γ) (u : High) :
    PMF (x.Shows × Book p Γ × Full p Γ) := (answers e A n r N x (B, X, fun _ => u)).map fun o => (o.1, o.2.1, o.2.2.1)
theorem answers_er (A : Mat) (x : Step p Γ) (U : Name → High) :
    (answers e A n r N x (B, X, U)).map (fun o => ((o.1, o.2.1, o.2.2.1), o.2.2.2)) = er (stepKind n r N x) (ans e A n r N x B X) U := by
  refine ext_mean fun φ => ?_
  cases x with
  | enter i j R g' =>
    simp only [stepKind]
    split_ifs with k
    · simp only [er, ans, answers, mean_map, mean_bind', mean_pure']
    · simp only [er, ans, answers, mean_map, mean_bind', mean_pure', if_neg (not_or.1 k).1]
  | _ => simp only [stepKind, er, ans, answers, mean_map, mean_bind, mean_bind', mean_pure', mean_const]

variable (Q g key) in
/-- The relation after a step. -/
def Next (N : Notes p Γ) (n : ℕ) (x : Step p Γ) (o : (x.Shows × Book p Γ × Full p Γ) × (Name → PMF High))
    (o' : (Option x.Shows × Book p Γ × Side p Γ) × Seen p × Vault p) : Prop :=
  some o.1.1 = o'.1.1 ∧ o.1.2.1 = plain o'.1.2.1 ∧ Rel Q g key (N.note n x o.1.1) o.1.2.2 o.2 o'.1.2.1 o'.1.2.2 o'.2.1 o'.2.2
theorem coupled_mean {α β : Type} {R : α → β → Prop} {a : PMF α} {b : PMF β}
    (h : ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ x y, R x y → F x ≤ F' y) → mean a F ≤ mean b F') : Coupled R 1 0 a b :=
  fun F F' _ k => by rw [one_mul, add_zero]; exact h F F' k
theorem mean_run_seq {α β : Type} (c : Adversary p α) (f : α → Adversary p β) (F) : mean (run Q g key (c >>= f) s V) F =
    mean (run Q g key c s V) fun r => mean (run Q g key (f r.1) r.2.1 r.2.2) F := by rw [run_seq, mean_bind]

theorem couple_enter (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) {i j R g'}
    (ad : N.Admits Q (plain B) n r (.enter i j R g')) : Coupled (Next Q g key N n (.enter i j R g')) 1 0
      (lz (stepKind n r N (.enter i j R g')) (ans e key.1.2 n r N (.enter i j R g') (plain B) X) c)
      (run Q g key (mimic e Q n r key.1.2 N (.enter i j R g') (B, W)) s V) := by
  obtain ⟨b1, b2, b3, -⟩ := h.begun hr ad.1
  have nm : r.Names n i (.nonce (r.plan n i).nonce) := ⟨b1, .inl rfl⟩
  have bits := (h.named ok hr b2 nm.has (ad.2.2.2.1 _ nm)).1
  have out := (mem_sdiff.1 ad.2.1).2
  refine coupled_mean fun F F' le => ?_
  by_cases hj : j = Γ.hidden r.crew
  · subst hj
    have un : B.entered (n, i) = none := by_contra fun x => out (h.entered _ r x hr).2.2.1
    have sums := h.before (n, i) fun r' x => by cases hr.unique x; exact out
    have cells (d) : e.cells (p := p) r.crew (Γ.hidden r.crew) d = (p.cells d, none) := by simp [Extra.cells, ok.hidden]
    let T (m : Pair) (u : High) := entry key.1.2 (X.bits (X.plans (n, i)).nonce (Γ.hidden r.crew)) m + hiddenSum key.1.2 (X.draw (n, i) u)
    have term (m u R') : Draw.term ⟨V.items (r.plan n i), m, u⟩ key.1.2 R' = T m u + R' := by
      rw [term_split, ← h.hiddenEq b3]; simp only [T, b3, bits, update_self, Vault.items]
    let one := first key.1.2 r.crew (Γ.hidden r.crew) g'
    let R' (D : Vec 6 Fq) := if N.Last (n, i) r.crew (Γ.hidden r.crew) then W.sums (n, i) + one + N.sixteenth (n, i) + R else -D
    -- The law of the entry on either side, with the state that it leaves.
    obtain ⟨f, e1, e2⟩ : ∃ f : Vec 6 Fq → Pair → High → Book p Γ × Seen p × Vault p,
        (∀ D, run Q g key (hidden Q n r key.1.2 i (R' D) (B, W)) s V = (c (n, i)).bind fun u => Stock.key.map fun m =>
          ((some (p.cells (T m u + R' D)), (f D m u).1), (f D m u).2)) ∧ ∀ D, ∀ u ∈ (c (n, i)).support, ∀ m ∈ Stock.key.support, ∀ w w',
          (¬ N.Last (n, i) r.crew (Γ.hidden r.crew) → w' = w + hiddenSum key.1.2 (X.draw (n, i) u)) →
          plain (f D m u).1 = plain B ∧ Rel Q g key (N.note n (.enter i (Γ.hidden r.crew) R g') (p.cells (T m u + R' D), none))
            { X with masks := update X.masks (n, i) (update (X.masks (n, i)) (Γ.hidden r.crew) m), sums := update X.sums (n, i) w }
            (update c (n, i) (.pure u)) (f D m u).1 { W with sums := update W.sums (n, i) w' } (f D m u).2.1 (f D m u).2.2 := by
      by_cases sp : n ∈ B.spoiled
      · obtain ⟨k1, k2⟩ := ad.2.2.2.2 sp
        have kn := h.shown.2.2 k1
        have items : (W.nonces (r.plan n i).nonce, fun b => W.cores ((r.plan n i).block b)) = V.items (r.plan n i) :=
          Prod.ext (h.nonces _ (h.shown.2.1 (k2 _ nm))) (funext fun b => h.cores _ (h.shown.2.1 (k2 _ ⟨b1, .inr ⟨b, rfl⟩⟩)))
        refine ⟨fun _ _ _ => (B, s, V), fun D => ?_, fun D u hu m _ w w' sum => ⟨rfl, ?_⟩⟩
        · rw [hidden, if_pos sp, run_map, run_sample, (h.known _ kn).1, PMF.pure_bind, PMF.map_comp]
          simp only [items, term, comp_def]
        · rw [(h.known _ kn).1] at hu
          exact h.own (R' := 0) hr ad m u w w' _ h.inv sum (.inl ⟨kn, (PMF.mem_support_pure_iff _ _).1 hu, rfl, rfl, rfl⟩) ok
      · have fr := h.fresh _ ad.1 un fun k => sp (h.known _ k).2.1
        have en (D) := h.inv.enters ok.parties hr b2 sp b1 un (h.room un ad.2.2.1) ad.2.2.2.1 (R' D)
        refine ⟨fun D m u => ({ B with entered := update B.entered (n, i) (some (p.cells (T m u + R' D)).isNone), tries := B.tries + 1 },
          s.note (.enter (n, i) (r.plan n i) (R' D)) (p.cells (T m u + R' D)), V.keep (n, i) ⟨V.items (r.plan n i), m, u⟩),
          fun D => ?_, fun D u hu m hm w w' sum => ⟨rfl, ?_⟩⟩
        · rw [hidden, if_neg sp, act_eq hk hr]
          simp only [Book.act]
          rw [if_pos ⟨b2, sp, b1, un, h.room un ad.2.2.1, ad.2.2.2.1⟩, run_map, run_vault (en D).1, truly, direct_enter, fr]
          refine ext_mean fun φ => ?_
          simp only [trueEntry, onItems, mean_map, mean_map', mean_bind, mean_bind', mean_pure', Seen.setting, term, Option.elim]
          exact mean_comm ..
        · have := (en D).2 (p.cells (T m u + R' D), V.keep (n, i) ⟨V.items (r.plan n i), m, u⟩) (by
            rw [truly, direct_enter, ← term]
            exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_bind_iff _ _ _).2 ⟨m, hm,
              (PMF.mem_support_bind_iff _ _ _).2 ⟨u, by simp, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, rfl⟩)
          exact h.own (R' := R' D) hr ad m u w w' (p.cells (T m u + R' D)) (by simpa only [] using this) sum (.inr ⟨sp, rfl, rfl, rfl⟩) ok
    simp only [mimic, if_true, mean_run_seq, run_sample, mean_map, run_pure, mean_pure]
    simp only [show ∀ D, (if N.Last (n, i) r.crew (Γ.hidden r.crew) then W.sums (n, i) + first key.1.2 r.crew (Γ.hidden r.crew) g' +
      N.sixteenth (n, i) + R else -D) = R' D from fun _ => rfl, e1, mean_bind, mean_map, Option.map_some]
    simp only [stepKind, or_true, if_true, lz, ans, answers, mean_bind, mean_map, mean_bind', mean_pure', cells]
    rw [mean_comm (unif _)]
    refine mean_mono _ fun u hu => ?_
    rw [mean_comm (unif _)]
    refine mean_mono _ fun m hm => ?_
    by_cases last : N.Last (n, i) r.crew (Γ.hidden r.crew)
    · rw [if_pos last, mean_pure']
      refine le_mean _ fun D _ => le _ _ ?_
      obtain ⟨x1, x2⟩ := e2 D u hu m hm _ _ fun k => absurd last k
      have : X.sums (n, i) + (entry key.1.2 (X.bits (X.plans (n, i)).nonce (Γ.hidden r.crew)) m + one) +
          hiddenSum key.1.2 (X.draw (n, i) u) + N.sixteenth (n, i) + R = T m u + R' D := by
        simp only [T, R', if_pos last, sums]; abel
      exact ⟨by rw [← this], x1.symm, by rw [← this] at x2; exact x2⟩
    · rw [if_neg last]
      refine (mean_unif_equiv (Equiv.subLeft (T m u)) _).ge.trans (mean_mono _ fun D _ => le _ _ ?_)
      rw [Equiv.subLeft_apply]
      have : T m u - D = T m u + R' D := by simp only [R', if_neg last, sub_eq_add_neg]
      obtain ⟨x1, x2⟩ := e2 D u hu m hm (X.sums (n, i) + (entry key.1.2 (X.bits (X.plans (n, i)).nonce (Γ.hidden r.crew)) m + one) - (T m u - D))
        (W.sums (n, i) + one + D) fun _ => by simp only [T, sums]; abel
      exact ⟨by rw [← this], x1.symm, by rw [← this] at x2; exact x2⟩
  · have bit : X.bits (X.plans (n, i)).nonce j = W.bits (r.plan n i).nonce j := by rw [b3, bits, update_of_ne hj]
    simp only [mimic, if_false, mean_run_seq, run_sample, mean_map, run_pure, mean_pure, stepKind, hj, or_false]
    by_cases last : N.Last (n, i) r.crew j
    · have hi : Γ.hidden r.crew ∈ N.ins (n, i) := (mem_insert.1 (last ▸ ok.parties.hidden r.crew)).resolve_left (Ne.symm hj)
      obtain ⟨u, hu⟩ : ∃ u, c (n, i) = .pure u :=
        (((h.ins _ _ hi).2 r hr).2 rfl).elim (fun x => ⟨_, (h.entered _ r x hr).1⟩) fun x => ⟨_, (h.known _ x).1⟩
      have sums := h.after _ r u hr hi (fun k => out (k ▸ (mem_sdiff.1 ad.2.1).1)) hu
      simp only [if_pos last, lz, ans, answers, hu, mean_bind, mean_map, mean_bind', mean_pure', mean_pure, bit]
      rw [← hu, update_eq_self]
      refine mean_mono _ fun m _ => le _ _ ?_
      generalize entry key.1.2 (W.bits (r.plan n i).nonce j) m + first key.1.2 r.crew j g' = w
      have : X.sums (n, i) + w + hiddenSum key.1.2 (X.draw (n, i) u) + N.sixteenth (n, i) + R = W.sums (n, i) + w + N.sixteenth (n, i) + R := by
        rw [sums]; abel
      rw [this]
      exact ⟨rfl, rfl, by simpa only [add_sub_assoc] using h.other hr ad hj m _ _⟩
    · simp only [if_neg last, lz, ans, answers, mean_bind, mean_map, mean_bind', mean_pure', bit]
      exact mean_mono _ fun m _ => mean_mono _ fun d _ => le _ _ ⟨rfl, rfl, by simpa only [add_sub_assoc] using h.other hr ad hj m _ _⟩

theorem couple_step (ok : e.Ok) (h : Rel Q g key N X c B W s V) {k} (hk : B.key = some k) (hr : B.At n r) {x : Step p Γ}
    (ad : N.Admits Q (plain B) n r x) : Coupled (Next Q g key N n x) 1 0 (lz (stepKind n r N x) (ans e key.1.2 n r N x (plain B) X) c)
      (run Q g key (mimic e Q n r key.1.2 N x (B, W)) s V) := by
  have noted {y B' W' s'} (x : Rel Q g key N X c B' W' s' V) (z : y ∈ B'.shown) :
      Rel Q g key { N with shown := insert y N.shown } X c B' W' s' V :=
    { x with shown := ⟨x.shown.1, Set.insert_subset z x.shown.2.1, x.shown.2.2⟩ }
  cases x with
  | enter => exact couple_enter ok h hk hr ad
  | start i =>
    refine coupled_mean fun F F' le => ?_
    simp only [mimic, run_map, run_sample, stepKind, lz, ans, answers, mean_map, mean_bind', mean_pure', mean_const]
    exact mean_mono _ fun U _ => le _ _ ⟨rfl, rfl, h.start hr ad U⟩
  | round i ρ v =>
    obtain ⟨x, z⟩ := h.round ok hk hr ad
    refine coupled_mean fun F F' le => ?_
    simp only [mimic, x, run_map, run_pure, stepKind, lz, ans, answers, mean_map, mean_pure, mean_pure']
    exact le _ _ ⟨rfl, rfl, z⟩
  | nonce i v named =>
    refine coupled_mean fun F F' le => ?_
    have al (u : Bits Γ) : s.Allows Q (.nonce (n, i) v (∑ j ∈ (Γ.signers r.crew).erase (Γ.hidden r.crew), u j)) :=
      by_contra fun e => ad.2.2 ((h.inv.linked.made _).2 e)
    simp only [mimic, mean_run_seq, run_sample, run_map, mean_map, act_eq hk hr, Book.act,
      if_pos (show (∀ j ∈ Γ.honest r.crew, B.status j n ≠ .idle) ∧ r.New n (.nonce (n, i)) ∧ .nonce (n, i) ∉ B.made from ad), run_vault (al _),
      truly, direct_nonce, Option.elim, stepKind, lz, ans, answers, mean_bind', mean_pure', newNonce]
    rw [mean_comm (bits e r.crew named)]
    refine mean_mono _ fun ξ hξ => ?_
    rw [mean_comm (bits e r.crew named)]
    refine mean_mono _ fun ω hω => ?_
    rw [bits, mean_each_update _ (Γ.hidden r.crew), if_neg (ok.hidden _), mean_comm (unif _)]
    refine mean_mono _ fun u _ => mean_mono _ fun y hy => le _ _ ?_
    obtain ⟨-, x, z⟩ := h.nonce ok hr ad u (x := ⟨ξ, ω, y⟩) ((PMF.mem_support_bind_iff _ _ _).2 ⟨ξ, hξ,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨ω, hω, (PMF.mem_support_bind_iff _ _ _).2 ⟨y, hy, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩)
    exact ⟨congrArg some x, rfl, z⟩
  | showNonce m =>
    obtain ⟨B', W', s', x1, x2, x3, x4, x5⟩ := h.showNonce ok hk hr ad
    simp only [mimic, x1, run_map, stepKind, lz, ans, answers, PMF.pure_map, pure]
    refine .pure ⟨?_, x2.symm, noted x4 x5⟩
    obtain ⟨y1, y2⟩ := h.named ok hr (h.spoiled hr ad.1).1 ad.2.1 ad.2.2
    simp only [x4.nonces m x5, x3, ← y1, ← y2, ← (h.agree.xi m).1, ← (h.agree.xi m).2]
  | showBlock b =>
    obtain ⟨B', W', s', x1, x2, x3, x4, x5⟩ := h.showBlock ok hk hr ad
    simp only [mimic, x1, run_map, stepKind, lz, ans, answers, PMF.pure_map, pure]
    exact .pure ⟨by simp only [x4.cores b x5, h.agree.cores], x2.symm, noted x4 x5⟩
  | showDither i =>
    have bared {c B' W' s'} (x : Rel Q g key N X c B' W' s' V) (z : (n, i) ∈ W'.known) :
        Rel Q g key { N with bared := insert (n, i) N.bared } X c B' W' s' V :=
      { x with shown := ⟨x.shown.1, x.shown.2.1, Set.insert_subset z x.shown.2.2⟩ }
    have known {code} (f : Fetched Q g key N X c B W s V code fun _ W' => (n, i) ∈ W'.known) : Coupled (Next Q g key N n (.showDither i)) 1 0
        (lz (.read (n, i)) (ans e key.1.2 n r N (.showDither i) (plain B) X) c)
        (run Q g key ((fun s => (some (s.2.dithers (n, i)), s)) <$> code) s V) := by
      obtain ⟨B', W', s', x1, x2, -, x4, x5⟩ := f
      simp only [x1, run_map, lz, ans, answers, PMF.pure_map, pure, (x4.known _ x5).1, PMF.pure_bind]
      rw [← (x4.known _ x5).1, update_eq_self]
      exact .pure ⟨rfl, x2.symm, bared x4 x5⟩
    simp only [mimic, stepKind]
    split_ifs with a b
    · exact known ⟨B, W, s, rfl, rfl, rfl, h, a⟩
    · obtain ⟨B', W', s', x1, x2, x3, x4, x5⟩ := h.bare ok hk hr ad.1 b a
      exact known ⟨B', W', s', x1, x2, x3, x4, x5.1⟩
    · refine coupled_mean fun F F' le => ?_
      simp only [run_map, run_sample, lz, ans, answers, mean_map, mean_bind, mean_pure', h.fresh _ ad.2 (not_not.1 b) a, update_self]
      exact mean_mono _ fun u _ => le _ _ ⟨rfl, rfl, bared (h.dither (a := (n, i)) ad.1 ad.2 (not_not.1 b) a u) (.inl rfl)⟩
end NunatakCores.Entries
