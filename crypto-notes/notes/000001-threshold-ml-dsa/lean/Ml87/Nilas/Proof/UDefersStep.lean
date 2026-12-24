import Ml87.Nilas.Proof.UDefers
-- A copy of `Nilas.Proof.UDefersStep` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step C, one move of the layer -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {s : ℕ}
variable {a : Handle P U}

/-- The code of the game followed by a step on the desk that leaves the box alone. -/
theorem dsim_post {J J' : Set (Handle P U)} (same : ∀ k ≠ a, k ∈ J ↔ k ∈ J') (x : Move P I) (d : Desk P I U)
    (hc : CommitsOk a Set.univ J J' (Steps.boxHost P I U x d.s)) {β : Type} (post : x.Reply × Desk P I U → β × Desk P I U)
    (hpost : ∀ r (d' : Desk P I U) X, post (r, { d' with b := X }) = ((post (r, d')).1, { (post (r, d')).2 with b := X }))
    (hlost : ∀ y : x.Reply × Desk P I U, y.2.flag = .lost → (post y).2.flag = .lost) (hb0 : ∀ y, (post y).2.b = y.2.b)
    (m : Signers P) (F F' : (β × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L}
    (hb : Veiled.Backs Set.univ a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (post <$> plain P I J x { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (post <$> plain P I J' x d) m) F' := by
  simp only [ran_map, mean_map]
  refine dsim_plain same x d hc m (fun y => F (post y.1, y.2)) (fun y => F' (post y.1, y.2)) (fun y l => F0 _ (hlost _ l)) hb
    fun r s' t' m' K' L' hb' => ?_
  dsimp only
  have e : ∀ o, post (r, { d.after s' t' with b := t'.back a o (K' o) (L' o) }) =
      ((post (r, d.after s' t')).1, { (post (r, d.after s' t')).2 with b := t'.back a o (K' o) (L' o) }) :=
    fun o => hpost r (d.after s' t') _
  simp only [e]
  have k := H (post (r, d.after s' t')).1 (post (r, d.after s' t')).2 m' K' L' (by rw [hb0, after_box]; exact hb')
  rw [hb0, after_box] at k
  exact k

theorem mean_congr_on {α : Type} {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ y ∈ p.support, f y = g y) : mean p f = mean p g := by
  unfold mean
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ p.support
  · rw [h y hy]
  · rw [(PMF.apply_eq_zero_iff p y).2 hy, zero_mul, zero_mul]
theorem handle_ne {u ℓ k : ℕ} (ha : a.1.val = u) (ne : ℓ ≠ u) : handle P U ℓ k ≠ some a := fun e => by
  unfold handle at e; split_ifs at e; cases e; exact ne ha
variable (u : ℕ)
/-- What holds of the late world's desk at each move. -/
def InvC (d : Desk P I U) : Prop := d.s.2.Good ∧ d.Ok ∧ GrpOk u d ∧ KeyOk d.s.2 ∧ d.FairOk ∧ d.ClashOk
variable {u}
theorem run_u {d : Desk P I U} (iv : InvC u d) {ℓ : ℕ} (hg : d.InGroup ℓ) {r : Run I.PK P.b} (e : d.s.2.runs ℓ = some r) :
    ∃ ru, d.s.2.runs u = some ru ∧ ru.p = r.p ∧ rank ru.L ru.i = rank r.L r.i := by
  obtain ⟨r', e', hgr⟩ := hg
  rw [e] at e'; obtain rfl := Option.some.inj e'
  have w := iv.2.2.1
  unfold GrpOk who at w
  rw [hgr] at w
  cases eu : d.s.2.runs u with
  | none => rw [eu] at w; cases w
  | some ru =>
    rw [eu] at w
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj w)
    exact ⟨ru, rfl, h1, h2⟩

/-! ## The step -/
variable (ha : a.1.val = u) {J : Set (Handle P U)} (haJ : a ∉ J)
include ha haJ
omit ha haJ in
theorem same_ins : ∀ k ≠ a, k ∈ J ↔ k ∈ insert a J := fun k ne => by simp [Set.mem_insert_iff, ne]
omit ha in
theorem cOk (x : Move P I) (t : Held P I) : CommitsOk a Set.univ J (insert a J) (Steps.boxHost P I U x t) :=
  commitsOk_boxHost x t fun _ _ _ _ => ⟨haJ, Set.mem_insert a J⟩
omit haJ in
theorem cOkU (x : Move P I) (t : Held P I) (h : ∀ ℓ, commitsAt x t ℓ → ℓ ≠ u) :
    CommitsOk a Set.univ Set.univ Set.univ (Steps.boxHost P I U x t) :=
  commitsOk_boxHost x t fun ℓ _ hc he => absurd he (handle_ne ha (h ℓ hc))
theorem step_offer (p : ℕ) (L : Committee I.PK) (i : ℕ) (d : Desk P I U) (m : Signers P)
    (F F' : ((Move.offer p L i : Move P I).Reply × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L'}
    (hb : Veiled.Backs Set.univ a d.b K L')
    (H : ∀ rep (d' : Desk P I U) m' K' L'', Veiled.Backs Set.univ a d'.b K' L'' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L'' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (host P I J u (u + 1) (.offer p L i)
      { d with b := d.b.back a o (K o) (L' o) }) m) F) ≤
      mean (ran U W γ s (host P I (insert a J) u (u + 1) (.offer p L i) d) m) F' := by
  let g' := if d.grp = none ∧ d.s.2.next = u then some (p, rank L i) else d.grp
  let post : (Move.offer p L i : Move P I).Reply × Desk P I U → (Move.offer p L i : Move P I).Reply × Desk P I U :=
    fun r => (r.1, if r.1.isOk then { r.2 with grp := g' } else r.2)
  have post_ok : ∀ r (d' : Desk P I U) (X : Box P U),
      post (r, { d' with b := X }) = ((post (r, d')).1, { (post (r, d')).2 with b := X }) := by
    intro r d' X; simp only [post]; split_ifs <;> rfl
  have lost_ok : ∀ y, y.2.flag = .lost → (post y).2.flag = .lost := by
    intro y l; simp only [post]; split_ifs <;> exact l
  have b_ok : ∀ y, (post y).2.b = y.2.b := by
    intro y; simp only [post]; split_ifs <;> rfl
  by_cases c : u + 1 ≤ d.s.2.next ∧ g' = some (p, rank L i)
  · have e1 : ∀ X : Box P U, host P I J u (u + 1) (.offer p L i) { d with b := X } =
        post <$> plain P I Set.univ (.offer p L i) { d with b := X } := fun X => by
      simp only [host, post, g']; rw [if_pos c]
    have e2 : host P I (insert a J) u (u + 1) (.offer p L i) d = post <$> plain P I Set.univ (.offer p L i) d := by
      simp only [host, post, g']; rw [if_pos c]
    simp only [e1, e2]
    exact dsim_post (fun _ _ => Iff.rfl) _ d (cOkU ha _ _ fun ℓ' e => by
      cases e; exact fun h => by omega) post post_ok lost_ok b_ok m F F' F0 hb H
  · have e1 : ∀ X : Box P U, host P I J u (u + 1) (.offer p L i) { d with b := X } =
        post <$> plain P I J (.offer p L i) { d with b := X } := fun X => by
      simp only [host, post, g']; rw [if_neg c]
    have e2 : host P I (insert a J) u (u + 1) (.offer p L i) d = post <$> plain P I (insert a J) (.offer p L i) d := by
      simp only [host, post, g']; rw [if_neg c]
    simp only [e1, e2]
    exact dsim_post (same_ins) _ d (cOk haJ _ _) post post_ok lost_ok b_ok m F F' F0 hb H
theorem step_open (ℓ : ℕ) (S : List ℕ) (ds : List Dig) (salt : Salt) (sum : Vec 8 Fq) (terms : Terms) (d : Desk P I U)
    (iv : InvC u d) (fair : d.flag = .fair) (m : Signers P)
    (F F' : ((Move.open ℓ S ds salt sum terms : Move P I).Reply × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L}
    (hb : Veiled.Backs Set.univ a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (host P I J u (u + 1) (.open ℓ S ds salt sum terms)
      { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (host P I (insert a J) u (u + 1) (.open ℓ S ds salt sum terms) d) m) F' := by
  have plainId (J₁ J₂ : Set (Handle P U)) (sm : ∀ k ≠ a, k ∈ J₁ ↔ k ∈ J₂)
      (hc : CommitsOk a Set.univ J₁ J₂ (Steps.boxHost P I U (.open ℓ S ds salt sum terms) d.s)) :
      mean (d.b.secret a) (fun o => mean (ran U W γ s (plain P I J₁ (.open ℓ S ds salt sum terms)
        { d with b := d.b.back a o (K o) (L o) }) m) F) ≤ mean (ran U W γ s (plain P I J₂ (.open ℓ S ds salt sum terms) d) m) F' := by
    have := dsim_post (W := W) (γ := γ) (s := s) sm _ d hc id (fun _ _ _ => rfl) (fun _ h => h) (fun _ => rfl) m F F' F0 hb H
    simpa only [id_map] using this
  cases e : d.s.2.runs ℓ with
  | none =>
    have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.open ℓ S ds salt sum terms) { d with b := X } =
        plain P I J₁ (.open ℓ S ds salt sum terms) { d with b := X } := fun J₁ X => by simp only [host, e]
    simp only [e1]
    exact plainId _ _ (same_ins) (cOk haJ _ _)
  | some r =>
    by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt
    · have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.open ℓ S ds salt sum terms) { d with b := X } =
          openTarget P I ℓ S ds salt sum terms r { d with b := X } := fun J₁ X => by
        simp only [host, e]; rw [if_pos (show u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt from c)]
      simp only [e1]
      obtain ⟨ru, eu, gp, gr⟩ := run_u iv c.2.1 e
      have safe : ∀ i', i' ≠ r.i → Label.share r.h i' ∉ runLabels u d := fun i' ne ⟨r', er, k, lk⟩ => by
        rw [eu] at er; obtain rfl := Option.some.inj er
        exact (target_safe iv.2.2.2.1 (iv.2.2.2.2.1 fair) eu e gp gr).1 i' ne k lk
      exact dsim_openTarget d (fun k => handle_ne ha (by omega)) safe m F F' F0 (backs_run ha iv.2.1 hb)
        fun rep d' m' K' L' hb' => H rep d' m' K' L' (Veiled.Backs.mono' (Set.subset_univ _) hb')
    · have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.open ℓ S ds salt sum terms) { d with b := X } =
          plain P I J₁ (.open ℓ S ds salt sum terms) { d with b := X } := fun J₁ X => by
        simp only [host, e]; rw [if_neg (show ¬ (u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) from c)]
      simp only [e1]
      exact plainId _ _ (same_ins) (cOk haJ _ _)
theorem step_reveal (ℓ n : ℕ) (salt : Salt) (ds : List Dig) (sum : Pad P.b) (ctx M : Bytes) (d : Desk P I U)
    (iv : InvC u d) (fair : d.flag = .fair) (m : Signers P)
    (F F' : ((Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L}
    (hb : Veiled.Backs Set.univ a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (host P I J u (u + 1) (.reveal ℓ n salt ds sum ctx M)
      { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (host P I (insert a J) u (u + 1) (.reveal ℓ n salt ds sum ctx M) d) m) F' := by
  cases e : d.s.2.runs ℓ with
  | none =>
    have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.reveal ℓ n salt ds sum ctx M) { d with b := X } =
        plain P I J₁ (.reveal ℓ n salt ds sum ctx M) { d with b := X } := fun J₁ X => by simp only [host, e]
    simp only [e1]
    have := dsim_post (W := W) (γ := γ) (s := s) (same_ins) _ d (cOk haJ _ _) id (fun _ _ _ => rfl) (fun _ h => h)
      (fun _ => rfl) m F F' F0 hb H
    simpa only [id_map] using this
  | some r =>
    let post : (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U →
        (Move.reveal ℓ n salt ds sum ctx M : Move P I).Reply × Desk P I U :=
      fun y => (y.1, if y.1.isOk then y.2.record (u + 1 ≤ ℓ ∧ d.InGroup ℓ) ℓ n r.count else y.2)
    have post_ok : ∀ r' (d' : Desk P I U) (X : Box P U),
        post (r', { d' with b := X }) = ((post (r', d')).1, { (post (r', d')).2 with b := X }) := by
      intro r' d' X; simp only [post]; split_ifs
      · rw [record_withb]
      · rfl
    have lost_ok : ∀ y, y.2.flag = .lost → (post y).2.flag = .lost := by
      intro y l; simp only [post]; split_ifs
      · unfold Desk.record; rw [raise_flag _ _ _ (by exact l ▸ nofun)]; exact l
      · exact l
    have b_ok : ∀ y, (post y).2.b = y.2.b := by
      intro y; simp only [post]; split_ifs
      · exact (record_sb ..).2
      · rfl
    by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.p ∉ d.s.2.corrupt
    · have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.reveal ℓ n salt ds sum ctx M) { d with b := X } =
          post <$> revealTarget P I ℓ n salt ds sum ctx M r { d with b := X } := fun J₁ X => by
        simp only [host, e, post]
        rw [if_pos (show u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt from c)]; rfl
      simp only [e1, ran_map, mean_map]
      obtain ⟨ru, eu, gp, gr⟩ := run_u iv c.2.1 e
      have safe : ∀ o, r.opened = some o → ∀ i', i' ≠ r.i → Label.nonce o.kid i' ∉ runLabels u d :=
        fun o ho i' ne ⟨r', er, k, lk⟩ => by
        rw [eu] at er; obtain rfl := Option.some.inj er
        exact (target_safe iv.2.2.2.1 (iv.2.2.2.2.1 fair) eu e gp gr).2 o ho i' ne k lk
      refine dsim_revealTarget d (fun k => handle_ne ha (by omega)) (iv.1 ℓ r e).2 safe m (fun y => F (post y.1, y.2))
        (fun y => F' (post y.1, y.2)) (fun y l => F0 _ (lost_ok _ l)) (backs_run ha iv.2.1 hb) fun rep d' m' K' L' hb' => ?_
      dsimp only
      have ep : ∀ o, post (rep, { d' with b := d'.b.back a o (K' o) (L' o) }) =
          ((post (rep, d')).1, { (post (rep, d')).2 with b := d'.b.back a o (K' o) (L' o) }) := fun o => post_ok rep d' _
      simp only [ep]
      have k := H (post (rep, d')).1 (post (rep, d')).2 m' K' L' (by rw [b_ok]; exact Veiled.Backs.mono' (Set.subset_univ _) hb')
      rw [b_ok] at k
      exact k
    · have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.reveal ℓ n salt ds sum ctx M) { d with b := X } =
          post <$> plain P I J₁ (.reveal ℓ n salt ds sum ctx M) { d with b := X } := fun J₁ X => by
        simp only [host, e, post]
        rw [if_neg (show ¬ (u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ ∧ r.p ∉ d.s.2.corrupt) from c)]; rfl
      simp only [e1]
      exact dsim_post (same_ins) (.reveal ℓ n salt ds sum ctx M) d (cOk haJ _ _) post post_ok lost_ok b_ok m F F' F0 hb H
variable (P I) in
/-- A request for a signer's answer, with its reply's type written out. -/
def ansCall (ℓ k : ℕ) : Low P I (Option (Vec 7 ℤ)) := many P I (.signer ℓ (.answer k))
theorem step_answer (ℓ n : ℕ) (ops : List Seed) (d : Desk P I U) (m : Signers P)
    (F F' : ((Move.answer ℓ n ops : Move P I).Reply × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L}
    (hb : Veiled.Backs Set.univ a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (host P I J u (u + 1) (.answer ℓ n ops)
      { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (host P I (insert a J) u (u + 1) (.answer ℓ n ops) d) m) F' := by
  let cont : (Move.answer ℓ n ops : Move P I).Reply → Desk P I U → Low P I ((Move.answer ℓ n ops : Move P I).Reply × Desk P I U) :=
    fun r D => if u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧ r.isOk then do
        let z ← ansCall P I ℓ (d.slots ℓ n)
        pure (z.elim (.error .budget) .ok, D)
      else pure (r, D)
  have e1 : ∀ (J₁ : Set (Handle P U)) (X : Box P U), host P I J₁ u (u + 1) (.answer ℓ n ops) { d with b := X } =
      plain P I J₁ (.answer ℓ n ops) { d with b := X } >>= fun y => cont y.1 y.2 := fun J₁ X => rfl
  simp only [e1, ran_bind, mean_bind]
  have keep : ∀ r D, Leaves (fun y => y.2 = D) (cont r D) := fun r D => by
    simp only [cont]; split_ifs
    · exact leaves_seq _ fun _ => rfl
    · rfl
  refine dsim_plain (same_ins) _ d (cOk haJ _ _) m (fun z => mean (ran U W γ s (cont z.1.1 z.1.2) z.2) F)
    (fun z => mean (ran U W γ s (cont z.1.1 z.1.2) z.2) F') (fun z l => ?_) hb fun r s' t' m' K' L' hb' => ?_
  · dsimp only
    rw [mean_congr_on (g := fun _ => 0) fun y hy => by
      have := ran_gives W γ s (keep z.1.1 z.1.2) z.2 y hy
      exact F0 _ (by rw [this]; exact l)]
    simp [mean]
  · dsimp only
    simp only [cont]
    split_ifs with c
    · simp only [ran_bind, mean_bind, ran_pure, mean_pure]
      rw [mean_comm]
      exact mean_mono _ fun w _ => H _ (d.after s' t') w.2 K' L' (by rw [after_box]; exact hb') |>.trans' (by
        rw [after_box])
    · simp only [ran_pure, mean_pure]
      have k := H r (d.after s' t') m' K' L' (by rw [after_box]; exact hb')
      rw [after_box] at k; exact k
/-- **One move with a fair flag.** -/
theorem step_fair (x : Move P I) (d : Desk P I U) (iv : InvC u d) (fair : d.flag = .fair) (m : Signers P)
    (F F' : (x.Reply × Desk P I U) × Signers P → ℝ≥0∞) (F0 : ZeroLost F) {K L} (hb : Veiled.Backs Set.univ a d.b K L)
    (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
      mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
    mean (d.b.secret a) (fun o => mean (ran U W γ s (host P I J u (u + 1) x { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
      mean (ran U W γ s (host P I (insert a J) u (u + 1) x d) m) F' := by
  have same : ∀ k ≠ a, k ∈ J ↔ k ∈ insert a J := same_ins
  have plainId (x : Move P I) (J₁ J₂ : Set (Handle P U)) (sm : ∀ k ≠ a, k ∈ J₁ ↔ k ∈ J₂)
      (hc : CommitsOk a Set.univ J₁ J₂ (Steps.boxHost P I U x d.s)) (F F' : (x.Reply × Desk P I U) × Signers P → ℝ≥0∞)
      (F0 : ZeroLost F) (H : ∀ rep (d' : Desk P I U) m' K' L', Veiled.Backs Set.univ a d'.b K' L' →
        mean (d'.b.secret a) (fun o => F ((rep, { d' with b := d'.b.back a o (K' o) (L' o) }), m')) ≤ F' ((rep, d'), m')) :
      mean (d.b.secret a) (fun o => mean (ran U W γ s (plain P I J₁ x { d with b := d.b.back a o (K o) (L o) }) m) F) ≤
        mean (ran U W γ s (plain P I J₂ x d) m) F' := by
    have := dsim_post (W := W) (γ := γ) (s := s) sm x d hc id (fun _ _ _ => rfl) (fun _ h => h) (fun _ => rfl) m F F' F0 hb H
    simpa only [id_map] using this
  cases x with
  | point x =>
    have e1 : ∀ (D : Desk P I U) (b : Box P U), D.b = b → ∀ (G : (x.Ans × Desk P I U) × Signers P → ℝ≥0∞),
        mean (ran U W γ s ((fun r => (r.1, D)) <$> boxed P I U ∅ (Steps.route P I U x) b) m) G =
          mean (ran U W γ s (boxed P I U ∅ (Steps.route P I U x) b) m) (fun z => G ((z.1.1, { D with b := z.1.2 }), z.2)) := by
      intro D b e G
      rw [ran_map, mean_map]
      refine mean_congr_on fun z hz => ?_
      have := ran_gives W γ s (route_same ∅ x b) m z hz
      rw [this, ← e]
    show mean _ (fun o => mean (ran U W γ s ((fun r => (r.1, { d with b := d.b.back a o (K o) (L o) })) <$>
      boxed P I U ∅ (Steps.route P I U x) (d.b.back a o (K o) (L o))) m) F) ≤
      mean (ran U W γ s ((fun r => (r.1, d)) <$> boxed P I U ∅ (Steps.route P I U x) d.b) m) F'
    simp only [e1 _ _ rfl]
    exact bsim_boxed (fun _ _ => Iff.rfl) (Steps.route P I U x) (quiet_route x).commitsOk d.b K L m _ _ hb
      fun r t' K' L' m' hb' => H r { d with b := t' } m' K' L' hb'
  | offer p L i => exact step_offer ha haJ p L i d m F F' F0 hb H
  | «open» ℓ S ds salt sum terms => exact step_open ha haJ ℓ S ds salt sum terms d iv fair m F F' F0 hb H
  | commit ℓ =>
    simp only [host]
    by_cases c : u + 1 ≤ ℓ ∧ d.InGroup ℓ
    · have c' : ∀ X : Box P U, u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ := fun _ => c
      simp only [c', c]
      exact plainId _ Set.univ Set.univ (fun _ _ => Iff.rfl) (cOkU ha _ _ fun ℓ' e => by
        cases e; exact fun h => by omega) F F' F0 H
    · have c' : ∀ X : Box P U, ¬ (u + 1 ≤ ℓ ∧ ({ d with b := X } : Desk P I U).InGroup ℓ) := fun _ => c
      simp only [c', if_false]
      exact plainId _ J (insert a J) same (cOk haJ _ _) F F' F0 H
  | finish ℓ ops =>
    refine dsim_post same _ d (cOk haJ _ _) (fun r => (r.1, r.2.raise (u + 1 ≤ ℓ ∧ d.InGroup ℓ ∧
      ∃ t, (r.2.s.2.runs ℓ).bind (·.key) = some t ∧ d.keys ℓ ≠ some t) .lost)) (fun r d' X => by simp only [raise_withb])
      (fun y l => by simp only; rw [raise_flag _ _ _ (by rw [l]; exact nofun), l]) (fun y => raise_box ..) m F F' F0 hb H
  | reveal ℓ n salt ds sum ctx M => exact step_reveal ha haJ ℓ n salt ds sum ctx M d iv fair m F F' F0 hb H
  | answer ℓ n ops => exact step_answer ha haJ ℓ n ops d m F F' F0 hb H
  | corrupt p =>
    refine dsim_post same _ d (cOk haJ _ _) (fun r => (r.1, r.2.raise (d.grp.map (·.1) = some p) .lost))
      (fun r d' X => by simp only [raise_withb])
      (fun y l => by simp only; rw [raise_flag _ _ _ (by rw [l]; exact nofun), l]) (fun y => raise_box ..) m F F' F0 hb H
  | other p ctx M => exact plainId _ J (insert a J) same (cOk haJ _ _) F F' F0 H
end Nilas.U
