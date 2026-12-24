import Freshet.Proof.Late.Binding
import ShortLived.Proof.Ahead
/-! # A binding sets its point to a fresh value

The table of `H` in the real game is the table of set points laid over the table of `H` in the game that sets them. The two
games agree while each binding meets a new point. They also keep that only a slot's own input gives its digest, so a
forgery on a message that no answered slot was bound to has a digest that no answered slot has. A potential pays for each
slot that is not yet bound and for each call that is left. -/
noncomputable section
namespace Freshet.Core.Late
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type}

/-! ## New values that miss a set of digests -/
/-- No value that `U'` adds to `U` begins with a string of `D`. -/
def Clean (D : Set Bytes) (U U' : Tb) : Prop := ∀ y v, U' y = some v → U y = none → take 64 v ∉ D
theorem clean_rare {D : Set Bytes} {c : ℕ} (hD : D.encard ≤ c) {p : P α} {m : ℕ} (hp : Law.Calls (fun _ => true) p m) (U : Tb) :
    mean (lawWith roH p U) (fun r => ind (¬ Clean D U r.2)) ≤ m * (c / 2 ^ 512) := by
  have := ro_rare (fun _ : Bytes => unif Out) (W := fun z v => U z = none ∧ take 64 v ∈ D) (ε := c / 2 ^ 512)
    (fun z => le_trans (mean_mono _ fun v _ => ind_mono fun e => by rw [List.append_nil]; exact e.2)
      (mean_take_place [] D c hD)) p hp U
  rw [ind_neg (fun ⟨z, v, e, e', _⟩ => Option.some_ne_none v (e.symm.trans e')), zero_add] at this
  refine le_trans (mean_mono _ fun r _ => ind_mono fun e => ?_) this
  by_contra n
  exact e fun y v e1 e2 e3 => n ⟨y, v, e1, e2, e3⟩
theorem Alone.grow {U U' : Tb} {pk : PK} {m mu : Bytes} (h : Alone U pk m mu) (keep : ∀ y v, U y = some v → U' y = some v)
    (new : ∀ y v, U' y = some v → U y = none → take 64 v ≠ mu) : Alone U' pk m mu := by
  obtain ⟨h0, v, e1, e2, e3, e4⟩ := h
  refine ⟨h0, v, keep _ _ e1, keep _ _ e2, e3, fun y v' e e' => ?_⟩
  rcases c : U y with _ | u
  · exact absurd e' (new y v' e c)
  · exact e4 y v' (c.trans ((keep y u c).symm.trans e)) e'

/-! ## What the real run keeps -/
/-- The binding of slot `k`, if it has one. -/
def bnd (st : State S) (k : ℕ) : Option Binding := (st.slots k).bind (·.bound)
/-- The number of slots that are not bound. -/
def unbound (st : State S) : ℕ := #{k ∈ range S.cap | bnd st k = none}
/-- The digests of the bound slots. -/
def digests (st : State S) : Set Bytes := {m | ∃ k b, bnd st k = some b ∧ b.mu = m}
/-- Shown slots lie below `cap`, only a bound slot's own input gives its digest, and no two slots have one digest. -/
structure Good (a : Rho × Mat) (st : State S) (U : Tb) : Prop where
  below : ∀ k, st.slots k ≠ none → k < S.cap
  alone : ∀ k b, bnd st k = some b → ∃ t, st.t = some t ∧ Alone U (PK.of a t) (formatted b.salt b.msg) b.mu
  apart : ∀ k j b b', bnd st k = some b → bnd st j = some b' → b.mu = b'.mu → k = j
variable {a : Rho × Mat} {st : State S} {U U' : Tb}
theorem Good.digests_le (h : Good a st U) : (digests st).encard ≤ S.cap := by
  refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le (fun k => (bnd st k).elim [] (·.mu)) (range S.cap : Finset ℕ)).trans ?_)
  · rintro m ⟨k, b, e, rfl⟩
    refine ⟨k, mem_coe.2 (mem_range.2 (h.below k fun c => ?_)), by simp [e]⟩
    rw [bnd, c] at e; cases e
  · rw [Set.encard_coe_eq_coe_finsetCard, card_range]
theorem Good.grow (h : Good a st U) (keep : ∀ y v, U y = some v → U' y = some v) (new : Clean (digests st) U U') :
    Good a st U' := ⟨h.below, fun k b e => by
  obtain ⟨t, e1, e2⟩ := h.alone k b e
  exact ⟨t, e1, e2.grow keep fun y v c c' c'' => new y v c c' ⟨k, b, e, c''.symm⟩⟩, h.apart⟩
/-- A run on `H` against the same run through the set points. -/
theorem rce_real {tb : Bytes → Option Out} {T' : Tb} (e : U = atop tb T') (p : P α) {E : α × Tb → Prop} {ε : ℝ≥0∞}
    (hE : mean (lawWith roH p U) (fun r => ind (¬ E r)) ≤ ε) :
    RCe (fun r r' => r.1 = r'.1 ∧ r.2 = atop tb r'.2 ∧ r ∈ (lawWith roH p U).support ∧ E r) ε
      p (p.via (R := fun _ => Out) (look tb)) U T' := by
  have := rce_over (tb := fun _ => none) (T := U) e p hE
  rwa [via_look_empty] at this
/-- The same, where new values miss the digests of the bound slots. -/
theorem rce_good (h : Good a st U) {tb : Bytes → Option Out} {T' : Tb} (e : U = atop tb T') {p : P α} {m : ℕ}
    (hp : Law.Calls (fun _ => true) p m) :
    RCe (fun r r' => r.1 = r'.1 ∧ r.2 = atop tb r'.2 ∧ r ∈ (lawWith roH p U).support ∧ Good a st r.2) (m * (S.cap / 2 ^ 512))
      p (p.via (R := fun _ => Out) (look tb)) U T' :=
  rce_mono (rce_real e p (clean_rare h.digests_le hp U))
    (fun _ _ c => ⟨c.1, c.2.1, c.2.2.1, h.grow (fun _ _ => keeps_run c.2.2.1) c.2.2.2⟩) le_rfl

/-! ## The steps other than a binding -/
theorem calls_step (x : Move S.X S.Off) (hx : ∀ k msg w1, x ≠ .bind k msg w1) (st : State S) :
    Law.Calls (fun _ => true) (step S a x st) x.isHash.toNat := by
  cases x with
  | hash x => exact ⟨le_rfl, fun _ => trivial⟩
  | key r o => trivial
  | answer k => trivial
  | «show» k g =>
    simp only [step]; split
    · split
      · exact fun _ _ => trivial
      · trivial
    · trivial
  | bind k msg w1 => exact (hx _ _ _ rfl).elim
theorem setWith_via (pick) (x : Move S.X S.Off) (hx : ∀ k msg w1, x ≠ .bind k msg w1) (st : State S) (tb) :
    setWith S a pick x ⟨st, tb⟩ =
      (fun r => (r.1, ⟨r.2, tb⟩)) <$> (step S a x st).via (R := fun _ => Out) (look tb) := by
  cases x with
  | hash x => simp only [setWith, step, Sets.via_map, via_look_call, Functor.map_map]
  | key r o => rfl
  | answer k => rfl
  | «show» k g =>
    simp only [setWith, step]; split
    · split <;> rfl
    · rfl
  | bind k msg w1 => exact (hx _ _ _ rfl).elim
theorem leaves_step (x : Move S.X S.Off) (hx : ∀ k msg w1, x ≠ .bind k msg w1) (st : State S) :
    Leaves (fun r => bnd r.2 = bnd st ∧ (∀ t, st.t = some t → r.2.t = some t) ∧
      ∀ k, r.2.slots k ≠ none → st.slots k ≠ none ∨ k < S.cap) (step S a x st) := by
  have same : bnd st = bnd st ∧ (∀ t, st.t = some t → st.t = some t) ∧ ∀ k, st.slots k ≠ none → st.slots k ≠ none ∨ k < S.cap :=
    ⟨rfl, fun _ => id, fun _ => .inl⟩
  cases x with
  | hash x => exact fun _ => same
  | key r o =>
    simp only [step]; split
    · rename_i h; exact ⟨rfl, fun t e => absurd (h.symm.trans e) (by simp), fun _ => .inl⟩
    · exact same
  | «show» k g =>
    simp only [step]; split
    · rename_i h; split
      · rename_i l
        refine fun y => ⟨funext fun j => ?_, fun _ => id, fun j c => ?_⟩
        · by_cases e : j = k
          · subst e; simp only [bnd, update_self, h]; rfl
          · simp only [bnd, update_of_ne e]
        · by_cases e : j = k
          · exact .inr (e ▸ l)
          · exact .inl (by simpa only [update_of_ne e] using c)
      · exact same
    · exact same
  | answer k =>
    simp only [step]; split
    · rename_i e h; split
      · split
        · refine ⟨funext fun j => ?_, fun _ => id, fun j c => .inl ?_⟩
          · by_cases c : j = k
            · subst c; simp only [bnd, update_self, h]; rfl
            · simp only [bnd, update_of_ne c]
          · by_cases c' : j = k
            · rw [c', h]; simp
            · simpa only [update_of_ne c'] using c
        · exact same
      · exact same
    · exact same
  | bind k msg w1 => exact (hx _ _ _ rfl).elim

/-! ## A binding -/
/-- The state after slot `k` is bound. -/
def withBinding (st : State S) (k : ℕ) (y : Pair) (r : ZMod 512) (f : Bool) (b : Binding) : State S :=
  { st with slots := update st.slots k (some ⟨y, r, some b, f⟩) }
theorem bnd_bound (k : ℕ) (y r f b) : bnd (withBinding st k y r f b) = update (bnd st) k (some b) := by
  funext j; by_cases e : j = k
  · subst e; simp only [bnd, withBinding, update_self]; rfl
  · simp only [bnd, withBinding, update_of_ne e]
theorem unbound_bound {k : ℕ} (hk : k < S.cap) (h : bnd st k = none) (y r f b) :
    unbound st = unbound (withBinding st k y r f b) + 1 := by
  have : ({i ∈ range S.cap | bnd (withBinding st k y r f b) i = none} : Finset ℕ) =
      ({i ∈ range S.cap | bnd st i = none} : Finset ℕ).erase k := by
    ext i; by_cases c : i = k
    · subst c; simp [bnd_bound]
    · simp [bnd_bound, c]
  unfold unbound
  rw [this, card_erase_add_one (by simp [hk, h])]
/-- A new digest that only its own input gives joins the bound slots. -/
theorem Good.bind (h : Good a st U) {k : ℕ} (hk : k < S.cap) {t} (ht : st.t = some t) (y r f) {b : Binding}
    (one : Alone U (PK.of a t) (formatted b.salt b.msg) b.mu) (new : b.mu ∉ digests st) : Good a (withBinding st k y r f b) U := by
  refine ⟨fun j c => ?_, fun j b' e => ?_, fun i j b₁ b₂ e₁ e₂ e => ?_⟩
  · by_cases e : j = k
    · exact e ▸ hk
    · exact h.below j (by simpa only [withBinding, update_of_ne e] using c)
  · rw [bnd_bound] at e
    by_cases c : j = k
    · rw [c, update_self] at e; cases e; exact ⟨t, ht, one⟩
    · rw [update_of_ne c] at e; exact h.alone j b' e
  · rw [bnd_bound] at e₁ e₂
    by_cases c₁ : i = k <;> by_cases c₂ : j = k
    · rw [c₁, c₂]
    · rw [c₁, update_self] at e₁; rw [update_of_ne c₂] at e₂; cases e₁; exact (new ⟨j, b₂, e₂, e.symm⟩).elim
    · rw [c₂, update_self] at e₂; rw [update_of_ne c₁] at e₁; cases e₂; exact (new ⟨i, b₁, e₁, e⟩).elim
    · rw [update_of_ne c₁] at e₁; rw [update_of_ne c₂] at e₂; exact h.apart i j b₁ b₂ e₁ e₂ e
/-- The challenge of a binding plays no part. -/
theorem Good.challenge {k : ℕ} {y r f msg w1 salt mu c} (h : Good a (withBinding st k y r f ⟨msg, w1, salt, mu, c⟩) U) (c') :
    Good a (withBinding st k y r f ⟨msg, w1, salt, mu, c'⟩) U := by
  have key : ∀ j b, bnd (withBinding st k y r f ⟨msg, w1, salt, mu, c'⟩) j = some b → ∃ b',
      bnd (withBinding st k y r f ⟨msg, w1, salt, mu, c⟩) j = some b' ∧ b'.mu = b.mu ∧ b'.salt = b.salt ∧ b'.msg = b.msg := fun j b e => by
    rw [bnd_bound] at e ⊢
    by_cases d : j = k
    · rw [d, update_self] at e; cases e; exact ⟨⟨msg, w1, salt, mu, c⟩, by rw [d, update_self], rfl, rfl, rfl⟩
    · rw [update_of_ne d] at e; exact ⟨b, by rw [update_of_ne d, e], rfl, rfl, rfl⟩
  refine ⟨fun j e => h.below j ?_, fun j b e => ?_, fun i j b₁ b₂ e₁ e₂ e => ?_⟩
  · by_cases c : j = k
    · simp [withBinding, c]
    · simpa only [withBinding, update_of_ne c] using e
  · obtain ⟨b', e1, e2, e3, e4⟩ := key j b e
    rw [← e2, ← e3, ← e4]; exact h.alone j b' e1
  · obtain ⟨b₁', e1, e2, -⟩ := key i b₁ e₁
    obtain ⟨b₂', e3, e4, -⟩ := key j b₂ e₂
    exact h.apart i j b₁' b₂' e1 e3 (e2.trans (e.trans e4.symm))
/-- A call at a new point against a fresh draw. -/
theorem rce_point (h : Good a st U) {x : Bytes} (hx : U x = none) (T' : Tb) :
    RCe (fun r r' => r.1 = r'.1 ∧ r.2 = update U x (some r.1) ∧ r'.2 = T' ∧ Good a st r.2) (S.cap / 2 ^ 512)
      (call x) (sample (unif Out)) U T' := by
  unfold RCe
  rw [lawWith_call, lawWith_sample, roH_none hx]
  refine Coupled.of_joint_err ((unif Out).map fun v => ((v, update U x (some v)), (v, T'))) (by rw [PMF.map_comp]; rfl)
    (by rw [PMF.map_comp]; rfl) ?_
  rw [mean_map]
  refine le_trans (mean_mono _ fun v _ => ind_mono fun e => ?_) (mean_take_place [] _ _ h.digests_le)
  rw [List.append_nil]
  by_contra n
  refine e ⟨rfl, rfl, rfl, h.grow (fun y u c => ?_) fun y u c c' => ?_⟩
  · show update U x (some v) y = some u
    rw [update_of_ne fun e => Option.some_ne_none u (c.symm.trans ((congrArg U e).trans hx)), c]
  · change update U x (some v) y = some u at c
    by_cases e : y = x
    · rw [e, update_self] at c; cases c; exact n
    · rw [update_of_ne e, c'] at c; cases c
/-- How the game that sets points picks the value and the challenge. -/
def pickNew (_ : ℕ) : Prg (Out × (Fin 256 → ℤ)) := do
  let out ← sample (unif Out); pure (out, sampleInBall (← call (take 48 out)))
theorem step_bind {k : ℕ} {t y r f} (msg w1) (ht : st.t = some t) (hs : st.slots k = some ⟨y, r, none, f⟩) :
    step S a (.bind k msg w1) st = salted call (PK.of a t) msg >>= fun x =>
      call (x.2 ++ w1Encode w1) >>= fun out => call (take 48 out) >>= fun o =>
        pure (some x.1, withBinding st k y r f ⟨msg, w1, x.1, x.2, sampleInBall o⟩) := by
  simp only [step, ht, hs, salted, challengeOf, LawfulMonad.bind_assoc, pure_bind, withBinding]
theorem setWith_bind {k : ℕ} {t y r f} (msg w1) (tb : Bytes → Option Out) (ht : st.t = some t)
    (hs : st.slots k = some ⟨y, r, none, f⟩) :
    setWith S a pickNew (.bind k msg w1) ⟨st, tb⟩ = salted (look tb) (PK.of a t) msg >>= fun x =>
      sample (unif Out) >>= fun out => call (take 48 out) >>= fun o =>
        pure (some x.1, ⟨withBinding st k y r f ⟨msg, w1, x.1, x.2, sampleInBall o⟩, update tb (x.2 ++ w1Encode w1) (some out)⟩) := by
  simp only [setWith, ht, hs, salted, pickNew, LawfulMonad.bind_assoc, pure_bind, withBinding]
theorem rce_binding {N k : ℕ} {t y r f} (msg w1) {tb : Bytes → Option Out} {T' : Tb} (h : Good a st U) (e : U = atop tb T')
    (long : Plan.Long tb) (size : Tab.size U + 2 ≤ N) (ht : st.t = some t) (hs : st.slots k = some ⟨y, r, none, f⟩) :
    RCe (fun u u' => u.1.1 = u'.1.1 ∧ u'.1.2.st = u.1.2 ∧ u.2 = atop u'.1.2.table u'.2 ∧ Plan.Long u'.1.2.table ∧
        Good a u.1.2 u.2 ∧ Tab.size u.2 ≤ Tab.size U + 4 ∧ unbound st = unbound u.1.2 + 1)
      (N / 2 ^ 384 + 2 * (N / 2 ^ 512) + 4 * (S.cap / 2 ^ 512))
      (step S a (.bind k msg w1) st) (setWith S a pickNew (.bind k msg w1) ⟨st, tb⟩) U T' := by
  have hk : k < S.cap := h.below k (by simp [hs])
  have hb : bnd st k = none := by rw [bnd, hs]; rfl
  rw [step_bind msg w1 ht hs, setWith_bind msg w1 tb ht hs]
  have first := rce_real e (salted call (PK.of a t) msg)
    (E := fun u => New U (PK.of a t) msg w1 u ∧ Clean (digests st) U u.2)
    (le_trans (mean_mono _ fun u _ => ?_) ((mean_add _ _ _).trans_le (add_le_add (binding_rare (PK.of a t) msg w1 size)
      (clean_rare h.digests_le (calls_salted _ _) U))))
  swap
  · by_cases c : New U (PK.of a t) msg w1 u
    · exact (ind_mono fun n c' => n ⟨c, c'⟩).trans le_add_self
    · rw [ind_pos c]; exact (ind_le_one _).trans le_self_add
  rw [via_salted] at first
  refine rce_mono (rce_bind (ε₂ := S.cap / 2 ^ 512 + ((1 : ℕ) * (S.cap / 2 ^ 512) + 0)) first ?_) (fun _ _ => id)
    (le_of_eq (by push_cast; ring))
  rintro ⟨⟨salt, mu⟩, U1⟩ ⟨x', T1⟩ ⟨e0, e1, m1, ⟨pt, old, one⟩, cl⟩
  obtain rfl : (salt, mu) = x' := e0
  dsimp only at e1 pt old one cl ⊢
  have g1 : Good a (withBinding st k y r f ⟨msg, w1, salt, mu, 0⟩) U1 :=
    (h.grow (fun _ _ => keeps_run m1) cl).bind hk ht y r f one fun ⟨j, b, c, c'⟩ => by
      obtain ⟨-, -, h0, v, -, c1, c2, -⟩ := h.alone j b c
      exact old _ v c1 (c2.trans c')
  have len : mu.length = 64 := lawWith_leaves (leaves_salted _ _ _) _ _ m1
  refine rce_bind (rce_point g1 pt T1) ?_
  rintro ⟨out, U2⟩ ⟨out', T2⟩ ⟨e0, e2, e0', g2⟩
  obtain rfl : out = out' := e0
  obtain rfl : T1 = T2 := e0'.symm
  dsimp only at e2 g2 ⊢
  have long' := long.update len w1 (some out)
  have e2' : U2 = atop (update tb (mu ++ w1Encode w1) (some out)) T1 := by rw [over_set, ← e1, e2]
  have third := rce_good g2 e2' (Sets.calls_call (take 48 out))
  rw [via_look_call, long'.look] at third
  refine rce_bind third ?_
  rintro ⟨o, U3⟩ ⟨o', T3⟩ ⟨e0, e3, m3, g3⟩
  obtain rfl : o = o' := e0
  dsimp only at e3 g3 ⊢
  refine rce_of_rc (rc_pure ⟨rfl, rfl, e3, long', g3.challenge _, ?_, unbound_bound hk hb _ _ _ _⟩)
  have s1 := size_run (calls_salted _ _) m1
  have s2 : Tab.size U2 ≤ Tab.size U1 + 1 := by rw [e2, ← Sets.upd]; exact Tab.size_update_le _ _ _
  have s3 := size_run (Sets.calls_call _) m3
  calc Tab.size U3 ≤ Tab.size U + (2 : ℕ) + 1 + (1 : ℕ) := s3.trans (add_le_add (s2.trans (add_le_add s1 le_rfl)) le_rfl)
    _ = _ := by push_cast; ring

/-! ## The end of the run -/
theorem digest_support {pk : PK} {m : Bytes} {r : Bytes × Tb} (hr : r ∈ (lawWith roH (digest call pk m) U).support) :
    ∃ h0 v, r.2 pk.encode = some h0 ∧ r.2 (take 64 h0 ++ m) = some v ∧ take 64 v = r.1 := by
  rw [digest, mem_lawWith_seq] at hr
  obtain ⟨x, hx, hr⟩ := hr
  rw [lawWith_call] at hx
  have k := keeps_run hr (ro_holds _ hx)
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at hy
  rw [mem_lawWith_pure.1 hr] at k ⊢
  exact ⟨x.1, y.1, k, ro_holds _ hy, rfl⟩
theorem last_le {tb : Bytes → Option Out} {T' : Tb} (h : Good a st U) (e : U = atop tb T') (out : Bytes × Salt × Sig) :
    oddsAt (wins consentAnswer a out st) U ≤ oddsAt (testR (look tb) a True out st) T' + 6 * (S.cap / 2 ^ 512) := by
  rcases ht : st.t with _ | t
  · simp only [wins, testR, ht]; exact le_trans (le_of_eq (by simp only [oddsAt, lawWith_pure, mean_pure])) le_self_add
  simp only [wins, testR, ht]
  set pk := PK.of a t
  set m := formatted out.2.1 out.1
  have more : oddsAt (accepts call 55 pk m out.2.2 >>= fun ok => pure (ok ∧ consentAnswer st.slots out.1)) U =
      oddsAt (accepts call 55 pk m out.2.2 >>= fun ok => digest call pk m >>= fun _ =>
        pure (ok ∧ consentAnswer st.slots out.1)) U := by
    rw [oddsAt_seq, oddsAt_seq]
    exact congrArg _ (funext fun r => (oddsAt_unread _ _ _).symm)
  rw [more]
  refine oddsAt_of_rce (rce_mono (rce_bind (ε₁ := (4 : ℕ) * (S.cap / 2 ^ 512)) (ε₂ := (2 : ℕ) * (S.cap / 2 ^ 512) + 0)
    (Sets.via_accepts (look tb) 55 pk m out.2.2 ▸ rce_good h e (Sets.calls_accepts 55 pk m out.2.2)) ?_) (fun _ _ => id)
    (le_of_eq (by push_cast; ring)))
  rintro ⟨ok, U1⟩ ⟨ok', T1⟩ ⟨e0, e1, -, g1⟩
  obtain rfl : ok = ok' := e0
  refine rce_bind (Sets.via_digest (look tb) pk m ▸ rce_good g1 e1 (Sets.calls_digest pk m)) ?_
  rintro ⟨mu, U2⟩ ⟨mu', T2⟩ ⟨e0, -, m2, g2⟩
  obtain rfl : mu = mu' := e0
  refine rce_of_rc (rc_pure fun w => ⟨w.1, trivial, fun k s b hs ha hb c => ?_, fun k j s s' b b' hs hs' hb hb' c _ =>
    h.apart k j b b' (by rw [bnd, hs]; exact hb) (by rw [bnd, hs']; exact hb') c⟩)
  obtain ⟨t', ht', h0, v, c1, -, -, c2⟩ := g2.alone k b (by rw [bnd, hs]; exact hb)
  obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
  obtain ⟨h0', v', d1, d2, d3⟩ := digest_support m2
  obtain rfl : h0 = h0' := Option.some.inj (c1.symm.trans d1)
  exact w.2 k s hs ha b hb (formatted_inj (List.append_cancel_left (c2 _ v' d2 (d3.trans c.symm)))).2.symm

/-! ## The run -/
/-- The two games agree, and the table leaves room for the calls that are left. -/
def Inv (a : Rho × Mat) (N n : ℕ) (st : State S) (U : Tb) (g : Setting S) (T' : Tb) : Prop :=
  g.st = st ∧ U = atop g.table T' ∧ Plan.Long g.table ∧ Good a st U ∧ Tab.size U + (n + 4 * unbound st : ℕ) ≤ N
/-- The potential: a share for each slot that is not bound, and one for each call that is left. -/
def potential (N n : ℕ) (st : State S) : ℝ≥0∞ :=
  unbound st * (N / 2 ^ 384 + 2 * (N / 2 ^ 512)) + (n + 4 * unbound st + 6 : ℕ) * (S.cap / 2 ^ 512)
theorem step_coupled {N : ℕ} (x : Move S.X S.Off) (n : ℕ) (st : State S) (U : Tb) (g : Setting S) (T' : Tb)
    (hn : x.isHash.toNat ≤ n) (h : Inv a N n st U g T') : ∃ ε Φ', ε + Φ' ≤ potential N n st ∧
      RCe (fun r r' => False ∨ (r.1.1 = r'.1.1 ∧ Inv a N (n - x.isHash.toNat) r.1.2 r.2 r'.1.2 r'.2 ∧
        potential N (n - x.isHash.toNat) r.1.2 ≤ Φ')) ε (step S a x st) (setWith S a pickNew x g) U T' := by
  obtain ⟨st', tb⟩ := g
  obtain ⟨e0, e, long, good, size⟩ := h
  obtain rfl : st' = st := e0
  by_cases hx : ∃ k msg w1, x = .bind k msg w1
  · obtain ⟨k, msg, w1, rfl⟩ := hx
    have idle : step S a (.bind k msg w1) st' = pure (none, st') → setWith S a pickNew (.bind k msg w1) ⟨st', tb⟩ =
        pure (none, ⟨st', tb⟩) → ∃ ε Φ', ε + Φ' ≤ potential N n st' ∧
        RCe (fun r r' => False ∨ (r.1.1 = r'.1.1 ∧ Inv a N n r.1.2 r.2 r'.1.2 r'.2 ∧ potential N n r.1.2 ≤ Φ')) ε
          (step S a (.bind k msg w1) st') (setWith S a pickNew (.bind k msg w1) ⟨st', tb⟩) U T' := fun l l' => by
      rw [l, l']
      exact ⟨0, _, (zero_add _).le, rce_of_rc (rc_pure (.inr ⟨rfl, ⟨rfl, e, long, good, size⟩, le_rfl⟩))⟩
    rcases ht : st'.t with _ | t
    · exact idle (by simp only [step, ht]) (by simp only [setWith, ht])
    rcases hs : st'.slots k with _ | ⟨y, r, _ | b, f⟩
    · exact idle (by simp only [step, ht, hs]) (by simp only [setWith, ht, hs])
    swap
    · exact idle (by simp only [step, ht, hs]) (by simp only [setWith, ht, hs])
    have one : unbound st' = unbound (withBinding st' k y r f ⟨msg, w1, 0, [], 0⟩) + 1 :=
      unbound_bound (good.below k (by simp [hs])) (by rw [bnd, hs]; rfl) _ _ _ _
    set u := unbound (withBinding st' k y r f ⟨msg, w1, 0, [], 0⟩)
    have room : Tab.size U + 2 ≤ N := le_trans (add_le_add le_rfl (by rw [one]; norm_cast; omega)) size
    refine ⟨_, u * (N / 2 ^ 384 + 2 * (N / 2 ^ 512)) + (n + 4 * u + 6 : ℕ) * (S.cap / 2 ^ 512), le_of_eq ?_,
      rce_mono (rce_binding msg w1 good e long room ht hs) (fun r r' c => .inr ?_) le_rfl⟩
    · rw [potential, one]; push_cast; ring
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
      have u' : unbound r.1.2 = u := by omega
      refine ⟨c1, ⟨c2, c3, c4, c5, le_trans (add_le_add c6 le_rfl) (le_trans (le_of_eq ?_) size)⟩, by rw [potential, u']; rfl⟩
      rw [u', one]; simp only [Move.isHash, Bool.toNat_false, Nat.sub_zero]; push_cast; ring
  · have hx' : ∀ k msg w1, x ≠ .bind k msg w1 := fun k msg w1 c => hx ⟨k, msg, w1, c⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [setWith_via _ x hx', Nat.add_sub_cancel_left]
    refine ⟨x.isHash.toNat * (S.cap / 2 ^ 512), potential N m st', le_of_eq (by simp only [potential]; push_cast; ring), ?_⟩
    have c := rce_good good e (calls_step (a := a) x hx' st')
    unfold RCe at c ⊢
    rw [lawWith_map, ← PMF.map_id (lawWith roH (step S a x st') U)]
    refine Coupled.map (c.mono (fun r r' d => .inr ?_) le_rfl le_rfl)
    obtain ⟨d1, d2, d3, d4⟩ := d
    obtain ⟨q1, q2, q3⟩ := lawWith_leaves (leaves_step x hx' st') _ r d3
    have u' : unbound r.1.2 = unbound st' := by simp only [unbound, q1]
    refine ⟨congrArg Prod.fst d1, ⟨(congrArg Prod.snd d1).symm, d2, long, ⟨fun k c => (q3 k c).elim (good.below k) id,
      fun k b c => ?_, fun k j b b' => q1 ▸ good.apart k j b b'⟩, ?_⟩, le_of_eq (by simp only [potential, id, u'])⟩
    · obtain ⟨t, c1, c2⟩ := d4.alone k b (q1 ▸ c)
      exact ⟨t, q2 t c1, c2⟩
    · refine le_trans (add_le_add (size_run (calls_step x hx' st') d3) le_rfl) (le_trans (le_of_eq ?_) size)
      simp only [id, u']; push_cast; ring

theorem sets : Sets := fun S 𝒜 q hq => by
  have f0 : 0 ≤ fresh S q := by unfold fresh; positivity
  rw [chance, pr_eq, pr_eq (setGame S 𝒜)]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg f0) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg f0, ENNReal.ofReal_toReal (oddsAt_ne_top _ _)]
  unfold game setGame
  rw [oddsAt_sample, oddsAt_sample, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, oddsAt_sample, ← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  have u : unbound (⟨s, none, 0, fun _ => none⟩ : State S) = S.cap := by simp [unbound, bnd]
  refine (oddsAt_potential (h := step S a) (h' := setWith S a pickNew) (fin := fun r => wins consentAnswer a r.1 r.2)
    (fin' := fun r => testR (look r.2.table) a True r.1 r.2.st) (Inv a (q + 5 * S.cap + 8)) (potential (q + 5 * S.cap + 8))
    (fun _ => False) (fun _ _ c => c.elim) (fun _ _ _ c => c.elim) (fun x n st U g T' hn h _ => step_coupled x n st U g T' hn h)
    (fun out n st U g T' h _ => ?_) (𝒜 a) (hq a) (T := fun _ => none) (t := ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩)
    (T' := fun _ => none)
    ⟨rfl, rfl, fun _ c => (c rfl).elim, ⟨fun _ c => (c rfl).elim, fun _ _ c => (nomatch c), fun _ _ _ _ c => (nomatch c)⟩, ?_⟩).trans
    (add_le_add le_rfl ?_)
  · obtain ⟨e0, e, -, good, -⟩ := h
    rw [e0]
    refine (last_le good e out).trans (add_le_add le_rfl (le_trans ?_ le_add_self))
    exact mul_le_mul_left (by exact_mod_cast Nat.le_add_left 6 _) _
  · rw [u, show Tab.size (fun _ => none : Tb) = 0 by simp [Tab.size, Tab.dom], zero_add]
    exact Nat.cast_le.2 (by omega)
  · have e : ENNReal.ofReal (fresh S q) = S.cap * ((q + 5 * S.cap + 8 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 384 + 3 / 2 ^ 512) := by
      rw [fresh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        show ((q : ℝ) + 5 * S.cap + 8) = ((q + 5 * S.cap + 8 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)]
      simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [e, potential, u]
    have l : ((q + 4 * S.cap + 6 : ℕ) : ℝ≥0∞) ≤ ((q + 5 * S.cap + 8 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (by omega)
    generalize ((q + 5 * S.cap + 8 : ℕ) : ℝ≥0∞) = N at l ⊢
    refine (add_le_add le_rfl (mul_le_mul_left l _)).trans (le_of_eq ?_)
    simp only [div_eq_mul_inv]
    generalize ((2 : ℝ≥0∞) ^ 384)⁻¹ = A; generalize ((2 : ℝ≥0∞) ^ 512)⁻¹ = B
    ring
end Freshet.Core.Late
