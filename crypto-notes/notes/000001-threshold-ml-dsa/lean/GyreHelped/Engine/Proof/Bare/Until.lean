import GyreHelped.Engine.Proof.Bare.KernelRun
import GyreHelped.Engine.Proof.Bare.Path
/-! # The middle run and the joint run agree until a seed meets `toLayer`'s table

The two runs differ only at round 3 of a nonce, where the middle run reads `G` at an honest signer's fresh seed first from
`toLayer`'s own table. Where that table has no value at the seed, the two steps agree; where it has one, both steps end in a
state in which both tables hold a value at one point of a nonce with a number (`Bad`). Neither table loses a value and no
name loses its number, so a bad state stays bad under the joint run. So a test of the middle run's end is at most the same
test of the joint run's end plus the chance that the joint run ends bad (`mid_until_bad`). -/
noncomputable section
namespace GyreHelped.Engine.Bare
open Classical Finset Function Common
open GyreHelped.Layer (LockField KeyShare NonceRec W realHost viewOf putAt putAt_self putAt_ne highOfPacked)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {ν : Type}

/-! ## Identical until bad, on an invariant -/

section General
variable {Q α σ : Type} {R : Q → Type}

/-- **Identical until bad, on an invariant.** As Common's `mean_lawWith_until_bad`, with the hypotheses asked only on
states of an invariant that the second host keeps. -/
theorem mean_lawWith_until_bad_inv {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad Good : σ → Prop}
    (keep : ∀ x s, Good s → ∀ r ∈ (h' x s).support, Good r.2)
    (agree : ∀ x s, Good s → ¬ Bad s → ∀ r, ¬ Bad r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Good s → Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q R α) (s : σ) (hs : Good s)
    {F : α × σ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p s) F + mean (lawWith h' p s) fun r => ind (Bad r.2) := by
  rw [← mean_add]
  have bad_end : ∀ (p : Prog Q R α) s, Good s → Bad s → mean (lawWith h' p s) (fun r => F r + ind (Bad r.2)) ≥ 1 :=
    fun p s hg hb => le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := fun s => Good s ∧ Bad s)
      (fun x s hs r hr => ⟨keep x s hs.1 r hr, stays x s hs.1 hs.2 r hr⟩) p ⟨hg, hb⟩ r hr).2).symm.le.trans le_add_self
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b s hs
  | ask x k ih =>
    by_cases hb : Bad s
    · exact (mean_le_one _ fun r => h1 r).trans (bad_end _ s hs hb)
    simp only [lawWith, mean_bind]
    let G : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) F
    let G' : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h' (k r.1) r.2) fun r => F r + ind (Bad r.2)
    have hsupp : ∀ r ∈ (h x s).support, ¬ Bad r.2 → Good r.2 := fun r hr b => by
      refine keep x s hs r ?_
      rw [PMF.mem_support_iff, ← agree x s hs hb r b]; exact hr
    have hG : ∀ r ∈ (h x s).support, ¬ Bad r.2 → G r ≤ G' r := fun r hr b => ih r.1 r.2 (hsupp r hr b)
    show mean (h x s) G ≤ mean (h' x s) G'
    have e1 : ∀ Φ : R x × σ → ℝ≥0∞, mean (h x s) (fun r => ind (¬ Bad r.2) * Φ r) =
        mean (h' x s) (fun r => ind (¬ Bad r.2) * Φ r) := fun Φ => by
      unfold mean; congr 1; funext r
      by_cases b : Bad r.2
      · simp [ind_neg (not_not.2 b)]
      · rw [agree x s hs hb r b]
    have e2 : mean (h x s) (fun r => ind (Bad r.2)) = mean (h' x s) (fun r => ind (Bad r.2)) := by
      have a := mean_ind_add_not (h x s) fun r => Bad r.2
      have a' := mean_ind_add_not (h' x s) fun r => Bad r.2
      have c := e1 fun _ => 1
      simp only [mul_one] at c
      rw [c, ← a'] at a
      exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
    calc mean (h x s) G ≤ mean (h x s) (fun r => ind (¬ Bad r.2) * G' r + ind (Bad r.2)) := mean_mono _ fun r hr => by
          by_cases b : Bad r.2
          · rw [ind_neg (not_not.2 b), ind_pos b, zero_mul, zero_add]
            exact mean_le_one _ fun r => h1 r
          · rw [ind_pos b, ind_neg b, one_mul, add_zero]; exact hG r hr b
      _ = mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2)) := by
          rw [mean_add, e1, e2]
      _ ≤ mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2) * G' r) := by
          gcongr with r
          refine mean_mono _ fun r hr => ?_
          by_cases b : Bad r.2
          · rw [ind_pos b, one_mul]; exact bad_end _ r.2 (keep x s hs r hr) b
          · simp [ind_neg b]
      _ = mean (h' x s) G' := by
          rw [← mean_add]; congr 1; funext r
          rw [← add_mul, add_comm, ind_add_ind_not, one_mul]

/-- Two hosts that agree on every ask that a program does not mark give it one law. -/
theorem lawWith_congr_calls {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} (e : ∀ x, o x = false → h x = h' x) :
    ∀ (p : Prog Q R α), p.Calls o 0 → ∀ s, lawWith h p s = lawWith h' p s
  | .ret _, _, _ => rfl
  | .draw l k, hp, s => congrArg l.bind (funext fun b => lawWith_congr_calls e (k b) (hp b) s)
  | .ask x k, hp, s => by
    have hx : o x = false := by
      have := hp.1; cases hox : o x
      · rfl
      · rw [hox] at this; exact absurd this (by decide)
    show (h x s).bind _ = (h' x s).bind _
    rw [e x hx]
    congr 1; funext r
    exact lawWith_congr_calls e (k r.1) (by simpa [hx] using hp.2 r.1) r.2

/-- A bind at an outcome that is not bad reads only the branches whose outcomes are not all bad. -/
theorem bind_apply_off {β γ : Type} (p : PMF β) (f f' : β → PMF γ) (B : γ → Prop)
    (h : ∀ b ∈ p.support, f b = f' b ∨ ((∀ c ∈ (f b).support, B c) ∧ ∀ c ∈ (f' b).support, B c)) (c : γ) (hc : ¬ B c) :
    (p.bind f) c = (p.bind f') c := by
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ p.support
  · rcases h b hb with e | ⟨h1, h2⟩
    · rw [e]
    · have z1 : f b c = 0 := by
        by_contra hz; exact hc (h1 c ((PMF.mem_support_iff _ _).2 hz))
      have z2 : f' b c = 0 := by
        by_contra hz; exact hc (h2 c ((PMF.mem_support_iff _ _).2 hz))
      rw [z1, z2]
  · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, zero_mul]
end General

/-! ## The joint run: only round 3 reads the own table -/

section Joint
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- Round 3 of the signing layer, among its asks. -/
def isRound3 : Layer.Ask L N → Bool
  | .round3 .. => true
  | _ => false
/-- Round 3 of the bare layer, among its asks. -/
def Ask.isRound3 : Ask ν L N → Bool
  | .round3 .. => true
  | _ => false

theorem partiesMid_congr (o o' : Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)) (y : (W H expandA).Q ⊕ Layer.Ask L N)
    (hy : Sum.elim (fun _ => false) (isRound3 L) y = false) :
    partiesMid H expandA L T a s C K key o y = partiesMid H expandA L T a s C K key o' y := by
  rcases y with y | y
  · exact y.elim
  cases y with
  | round3 n j psi psi' => exact absurd hy (by simp [isRound3])
  | _ => rfl

/-- Away from round 3 the joint step does not read the own table. -/
theorem joint_irrel (own own' : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (x : (W H expandA).Q ⊕ Ask ν L N) (hx : Sum.elim (fun _ => false) (Ask.isRound3 (ν := ν) (L := L) (N := N)) x = false)
    (u : Joint ν L N) :
    jointHost H expandA L T a s C K key own x u = jointHost H expandA L T a s C K key own' x u := by
  unfold jointHost
  congr 1
  refine lawWith_congr_calls (o := Sum.elim (fun _ => false) (isRound3 L)) (fun y hy => ?_) _ ?_ u.2
  · funext st; rw [partiesMid_congr H expandA L T a s C K key (own u.1) (own' u.1) y hy]
  · have := late_calls H expandA L (a, image a.2 s) C (viewOf C key) (Ask.isRound3 (ν := ν) L) (isRound3 L)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) x u.1
    simpa [hx] using this

theorem readG_none {o tab : Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq)} {k : Layer.D3 × Fin N × L.F}
    (h : o k = none) (v : Fin 640 → Fq) : readG L o tab k v = readG L (fun _ => none) tab k v := by
  simp only [readG, h, Option.none_or]

/-- **The middle step and the joint step agree off the bad event.** -/
theorem mid_agree (x : (W H expandA).Q ⊕ Ask ν L N) (u : Joint ν L N) (hu : Inv T u) (_hb : ¬ Bad u)
    (r : Two (W H expandA).R Ask.Reply x × Joint ν L N) (hr : ¬ Bad r.2) :
    midHost H expandA L T a s C K key x u r = compHost H expandA L T a s C K key x u r := by
  show jointHost H expandA L T a s C K key Late.byNumber x u r = jointHost H expandA L T a s C K key (fun _ _ => none) x u r
  by_cases hx : Sum.elim (fun _ => false) (Ask.isRound3 (ν := ν) (L := L) (N := N)) x = false
  · rw [joint_irrel H expandA L T a s C K key _ _ x hx]
  rcases x with y | x
  · exact y.elim
  cases x with
  | round3 name j psi psi' =>
    cases hi : u.1.idx name with
    | none => rw [joint_round3_none _ _ _ _ _ _ _ _ _ _ _ _ _ hi, joint_round3_none _ _ _ _ _ _ _ _ _ _ _ _ _ hi]
    | some n =>
      obtain ⟨hd, rr, hh, hn, hr'⟩ := hu.recs hi
      obtain ⟨-, -, hm1, he1, -⟩ := hu.same n hd rr hh hr'
      by_cases g : rr.msg1 j = none ∨ rr.e2 j = none ∨ rr.v3 j ≠ none
      · rw [joint_round3_refused _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' g,
          joint_round3_refused _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' g]
      simp only [not_or, not_not] at g
      obtain ⟨hm0, he0, hv⟩ := g
      obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 hm0
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 he0
      have hm' : hd.msg1 j = some msg := hm1 ▸ hm
      have he' : hd.e2 j = some e := he1 ▸ he
      by_cases hp : Passes rr.d (image a.2 s) (chalAt H L a s rr msg e) (highOfPacked rr.d e, psi, psi')
      · rw [joint_round3 _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' hm' he' hm he hv hp,
          joint_round3 _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' hm' he' hm he hv hp]
        refine bind_apply_off _ _ _ (fun c => Bad c.2) (fun g _ => ?_) r hr
        cases hg : Late.byNumber u.1 ((n, msg, e, psi, psi'), j, g) with
        | none =>
          left
          simp only [readG_none L hg]
        | some v₀ =>
          right
          have hown : u.1.table ((name, msg, e, psi, psi'), j, g) ≠ none := by
            have : Late.byNumber u.1 ((n, msg, e, psi, psi'), j, g) = u.1.table ((hd.name, msg, e, psi, psi'), j, g) := by
              simp only [Late.byNumber, hh]
            rw [← hn, ← this, hg]; exact Option.some_ne_none _
          have hf : u.1.find name = some (n, hd) := Late.find_some hi hh
          constructor <;>
          · intro c hc
            simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc
            obtain ⟨v, -, p, -, rfl⟩ := hc
            exact ⟨((name, msg, e, psi, psi'), j, g), (n, hd), hown, hf, by
              simp only [putAt_self]; exact Option.some_ne_none _⟩
      · rw [joint_round3_fail _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' hm he hv hp,
          joint_round3_fail _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr' hm he hv hp]
  | _ => exact absurd rfl hx
end Joint

/-! ## Nothing is lost: a bad state stays bad -/

section Grows
variable {L : LockField} {N : ℕ}
/-- `u'` keeps every value of `G` in both tables and every number of a name that `u` has. -/
structure Grows (u u' : Joint ν L N) : Prop where
  (own : ∀ k, u.1.table k ≠ none → u'.1.table k ≠ none)
  (idx : ∀ name n, u.1.idx name = some n → u'.1.idx name = some n)
  (tab : ∀ k, u.2.table k ≠ none → u'.2.table k ≠ none)

theorem Grows.refl (u : Joint ν L N) : Grows u u := ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem find_idx {lt : Late ν L N} {name : ν} {f : ℕ × Handed ν N} (h : lt.find name = some f) : lt.idx name = some f.1 := by
  rw [Late.find_eq] at h
  cases hi : lt.idx name with
  | none => rw [hi] at h; exact absurd h (by simp)
  | some n =>
    rw [hi] at h
    simp only [Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨hd, -, rfl⟩ := h; rfl

theorem Grows.bad {u u' : Joint ν L N} (hg : Grows u u') (hb : Bad u) : Bad u' := by
  obtain ⟨k, f, h1, h2, h3⟩ := hb
  have hi := hg.idx _ _ (find_idx h2)
  obtain ⟨hd, hh, -⟩ := Late.idx_spec hi
  exact ⟨k, (f.1, hd), hg.own k h1, Late.find_some hi hh, hg.tab _ h3⟩

theorem putAt_keeps {D β : Type} {t : D → Option β} {k : D} {v : β} {d : D} (h : t d ≠ none) : putAt t k v d ≠ none := by
  by_cases e : d = k
  · subst e; rw [putAt_self]; exact Option.some_ne_none _
  · rw [putAt_ne _ e]; exact h
theorem grows_pure {X : Type} {u : Joint ν L N} {c : X × Joint ν L N} {x : X} (hc : c ∈ (PMF.pure (x, u)).support) :
    Grows u c.2 := by
  rw [PMF.support_pure, Set.mem_singleton_iff] at hc; subst hc; exact Grows.refl u
end Grows

section JointGrows
variable (H : Bytes → Out) (expandA : Rho → Mat) (L : LockField) {N : ℕ} (T : ℕ) (a : Rho × Mat) (s : Pair)
  (C : Finset (Fin N)) (K : Fin N → Fin L.ℓ → L.F) (key : Fin N → KeyShare L N)

/-- **A joint step loses nothing.** -/
theorem joint_grows (own : Late ν L N → Layer.D3 × Fin N × L.F → Option (Fin 640 → Fq))
    (x : (W H expandA).Q ⊕ Ask ν L N) {u : Joint ν L N} (hu : Inv T u) :
    ∀ c ∈ (jointHost H expandA L T a s C K key own x u).support, Grows u c.2 := by
  intro c hc
  rcases x with y | x
  · exact y.elim
  cases x with
  | keys Kn =>
    rw [joint_keys] at hc; exact grows_pure hc
  | handoff name d S named coord =>
    cases hi : u.1.idx name with
    | some n => rw [joint_handoff_used _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi] at hc; exact grows_pure hc
    | none =>
      by_cases hS : S.card = T
      · rw [joint_handoff _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hS] at hc
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc
        obtain ⟨_, -, _, -, _, -, share, -, rfl⟩ := hc
        refine ⟨fun _ h => h, fun name' n' h' => ?_, fun _ h => h⟩
        have e := Late.idx_append (lt := u.1) (lt' := { u.1 with handed := u.1.handed ++ [⟨name, d, S, fun _ => none,
          fun _ => none⟩] }) (hd := ⟨name, d, S, fun _ => none, fun _ => none⟩) hi rfl
        rw [e]
        have hne : name' ≠ name := fun eq => by rw [eq, hi] at h'; exact absurd h' (by simp)
        rw [update_of_ne hne]; exact h'
      · rw [joint_handoff_refused _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS] at hc; exact grows_pure hc
  | round1 name j msg =>
    cases hi : u.1.idx name with
    | none => rw [joint_round1_none _ _ _ _ _ _ _ _ _ _ _ _ hi] at hc; exact grows_pure hc
    | some n =>
      obtain ⟨hd, rr, hh, hn, hr⟩ := hu.recs hi
      by_cases g : j ∈ rr.S ∧ j ∉ C ∧ rr.msg1 j = none
      · rw [joint_round1 _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr g] at hc
        simp only [PMF.mem_support_map_iff] at hc
        obtain ⟨p, -, rfl⟩ := hc
        have e := Late.idx_set (lt := u.1) (lt' := { u.1 with handed := u.1.handed.set n { hd with msg1 := update hd.msg1 j (some msg) } })
          (hd' := { hd with msg1 := update hd.msg1 j (some msg) }) hh rfl rfl
        exact ⟨fun _ h => h, fun _ _ h => by rw [e]; exact h, fun _ h => h⟩
      · rw [joint_round1_refused _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr g] at hc; exact grows_pure hc
  | round2 name j e =>
    cases hi : u.1.idx name with
    | none => rw [joint_round2_none _ _ _ _ _ _ _ _ _ _ _ _ hi] at hc; exact grows_pure hc
    | some n =>
      obtain ⟨hd, rr, hh, hn, hr⟩ := hu.recs hi
      obtain ⟨-, -, hm1, -, -⟩ := hu.same n hd rr hh hr
      by_cases g : rr.msg1 j = none ∨ rr.e2 j ≠ none
      · rw [joint_round2_refused _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr g] at hc; exact grows_pure hc
      · simp only [not_or, not_not] at g
        obtain ⟨hm0, he⟩ := g
        obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 hm0
        rw [joint_round2 _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr (hm1 ▸ hm) hm he] at hc
        simp only [PMF.mem_support_map_iff] at hc
        obtain ⟨p, -, rfl⟩ := hc
        have e' := Late.idx_set (lt := u.1) (lt' := { u.1 with handed := u.1.handed.set n { hd with e2 := update hd.e2 j (some e) } })
          (hd' := { hd with e2 := update hd.e2 j (some e) }) hh rfl rfl
        exact ⟨fun _ h => h, fun _ _ h => by rw [e']; exact h, fun _ h => h⟩
  | round3 name j psi psi' =>
    cases hi : u.1.idx name with
    | none => rw [joint_round3_none _ _ _ _ _ _ _ _ _ _ _ _ _ hi] at hc; exact grows_pure hc
    | some n =>
      obtain ⟨hd, rr, hh, hn, hr⟩ := hu.recs hi
      obtain ⟨-, -, hm1, he1, -⟩ := hu.same n hd rr hh hr
      by_cases g : rr.msg1 j = none ∨ rr.e2 j = none ∨ rr.v3 j ≠ none
      · rw [joint_round3_refused _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr g] at hc; exact grows_pure hc
      simp only [not_or, not_not] at g
      obtain ⟨hm0, he0, hv⟩ := g
      obtain ⟨msg, hm⟩ := Option.ne_none_iff_exists'.1 hm0
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 he0
      by_cases hp : Passes rr.d (image a.2 s) (chalAt H L a s rr msg e) (highOfPacked rr.d e, psi, psi')
      · rw [joint_round3 _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr (hm1 ▸ hm) (he1 ▸ he) hm he hv hp] at hc
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hc
        obtain ⟨g, -, v, -, p, -, rfl⟩ := hc
        exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => putAt_keeps h⟩
      · rw [joint_round3_fail _ _ _ _ _ _ _ _ _ _ _ _ _ hi hh hr hm he hv hp] at hc
        rw [PMF.support_pure, Set.mem_singleton_iff] at hc; subst hc
        exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩
  | oracle d j g =>
    obtain ⟨name, b⟩ := d
    cases ho : u.1.table ((name, b), j, g) with
    | some v => rw [joint_oracle_own _ _ _ _ _ _ _ _ _ _ _ _ _ ho] at hc; exact grows_pure hc
    | none =>
      cases hi : u.1.idx name with
      | some n =>
        rw [joint_oracle_num _ _ _ _ _ _ _ _ _ _ _ _ _ ho hi] at hc
        simp only [PMF.mem_support_map_iff] at hc
        obtain ⟨v, -, rfl⟩ := hc
        exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => putAt_keeps h⟩
      | none =>
        rw [joint_oracle_new _ _ _ _ _ _ _ _ _ _ _ _ _ ho hi] at hc
        simp only [PMF.mem_support_map_iff] at hc
        obtain ⟨v, -, rfl⟩ := hc
        exact ⟨fun _ h => putAt_keeps h, fun _ _ h => h, fun _ h => h⟩

/-- **The middle run is at most the joint run plus the chance that the joint run ends bad.** -/
theorem mid_until_bad {α : Type} (p : Prog ((W H expandA).Q ⊕ Ask ν L N) (Two (W H expandA).R Ask.Reply) α)
    {u : Joint ν L N} (hu : Inv T u) (hs : Kept C u) {F : α × Joint ν L N → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) :
    mean (lawWith (midHost H expandA L T a s C K key) p u) F ≤
      mean (lawWith (compHost H expandA L T a s C K key) p u) F +
        mean (lawWith (compHost H expandA L T a s C K key) p u) fun r => ind (Bad r.2) :=
  mean_lawWith_until_bad_inv (Good := fun u => Inv T u ∧ Kept C u)
    (fun x _ h r hr => ⟨inv_joint H expandA L T a s C K key _ x h.1 r hr, kept_joint H expandA L T a s K key _ x h.1 h.2 r hr⟩)
    (fun x u h hb r hr => mid_agree H expandA L T a s C K key x u h.1 hb r hr)
    (fun x _ h hb r hr => (joint_grows H expandA L T a s C K key _ x h.1 r hr).bad hb) p u ⟨hu, hs⟩ h1
end JointGrows
end GyreHelped.Engine.Bare
