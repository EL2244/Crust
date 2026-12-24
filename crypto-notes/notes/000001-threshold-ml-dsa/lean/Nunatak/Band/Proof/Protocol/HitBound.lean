import Nunatak.Band.Proof.Protocol.Hit
/-! # The chance of meeting a hidden string

Over a run with at most `n` questions to `G` and requests to the dealer in all, the ideal parties meet a hidden string with
chance at most `n / 2^384`. They meet it if they settle an attempt whose hidden piece is not `C` while `G` has a value at its point,
or if a request made before the other signer takes a message names that signer's string. The ideal parties do not read the
string of an open attempt, so it may be drawn later, and each early request names it with the chance of one string. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Bound
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- Each step of the lazy parties raises the potential by at most a question's chance, and keeps the invariant. -/
theorem hit_step (x : Empty ⊕ Ask M) (u : State M × Extra M) (hu : HInv c u) :
    mean (lazyHost H E c a s piece (omegaKernel c) x u) (fun r => hitPot c r.2) ≤
        hitPot c u + ((Sum.elim (fun _ => false) Ask.isOffsets : Empty ⊕ Ask M → Bool) x).toNat * δG ∧
      ∀ r ∈ (lazyHost H E c a s piece (omegaKernel c) x u).support, HInv c r.2 := by
  rcases x with y | x
  · exact y.elim
  by_cases hs : ∃ j, Settles c x u.1 j
  · obtain ⟨j, hj⟩ := hs
    obtain ⟨h1, h2⟩ := hit_settle c H E a s piece x u j hj hu
    exact ⟨h1.trans le_self_add, h2⟩
  simp only [not_exists] at hs
  rw [lazyHost_of H E c a s piece _ x u hs]
  cases x with
  | offsets y =>
    obtain ⟨h1, h2⟩ := hit_offsets c H E a s piece y u hu
    simp only [Sum.elim_inr, Ask.isOffsets, Bool.toNat_true, Nat.cast_one, one_mul]
    exact ⟨h1, h2⟩
  | prepare roles X u' own keys tags =>
    have h := hit_prep c H E a s piece roles X u' own keys tags u hu
    exact ⟨(mean_le _ fun r hr => (h r hr).1).trans le_self_add, fun r hr => (h r hr).2⟩
  | _ =>
    have h := hit_plain c H E a s piece _ rfl rfl u hs hu
    exact ⟨(mean_le _ fun r hr => (h r hr).1).trans le_self_add, fun r hr => (h r hr).2⟩

/-! ## Early requests -/

theorem guessOf_spec {x : Ask M} {st : State M} {z : ℕ × Signer × Omega} (h : guessOf c x st = some z) :
    ∃ r t, x = .request r ∧ st.attempts[r.attempt]? = some t ∧ c.At t.roles (roleOf r.signer) ∧
      t.message r.signer.rev = none ∧ z = (r.attempt, r.signer.rev, r.omega) := by
  cases x with
  | request r =>
    simp only [guessOf] at h
    rcases hj : st.attempts[r.attempt]? with _ | t
    · simp [hj] at h
    simp only [hj] at h
    split_ifs at h with hc
    cases h
    exact ⟨r, t, rfl, hj, hc.1, hc.2, rfl⟩
  | _ => simp [guessOf] at h

/-- The piece that a corrupt signer lacks is its partner's. -/
theorem hidden_of_at {t : AttemptRec M} {i : Signer} (h : c.At t.roles (roleOf i)) : t.hidden c = pieceOf i.rev := by
  simp only [AttemptRec.hidden]; rw [h.2]; fin_cases i <;> rfl

/-- Each early request names an attempt that exists. -/
def EarlyIn (u : State M × Extra M) : Prop := ∀ z ∈ u.2.early, z.1 < u.1.attempts.length

/-- Some early request named the true string. -/
def AnyGuessed (u : State M × Extra M) : Prop := ∃ z ∈ u.2.early, Guessed u.1 z

theorem Kept.lt {st st' : State M} (h : Kept st st') {j : ℕ} (hj : j < st.attempts.length) : j < st'.attempts.length := by
  obtain ⟨t', ht', -⟩ := h j _ (List.getElem?_eq_getElem hj)
  exact (List.getElem?_eq_some_iff.1 ht').1

theorem earlyIn_step (x : Ask M) (u : State M × Extra M) (hu : EarlyIn u) :
    ∀ r ∈ (hostIX H E c a s piece (.inr x) u).support, EarlyIn r.2 := by
  intro r hr z hz
  obtain ⟨e1, hk, -⟩ := hostIX_mem H E c a s piece hr
  rw [e1] at hz
  refine hk.lt ?_
  rcases List.mem_append.1 hz with hz | hz
  · obtain ⟨q, t, -, ht, -, -, rfl⟩ := guessOf_spec c (Option.mem_toList.1 hz)
    exact (List.getElem?_eq_some_iff.1 ht).1
  · exact hu z hz

theorem earlyIn_lazy (K : AttemptRec M → PMF (AttemptRec M → AttemptRec M)) (x : Empty ⊕ Ask M) (u : State M × Extra M)
    (hu : EarlyIn u) : ∀ r ∈ (lazyHost H E c a s piece K x u).support, EarlyIn r.2 := by
  rcases x with y | x
  · exact y.elim
  intro r hr
  simp only [lazyHost] at hr
  split at hr
  · split at hr
    · obtain ⟨g, -, hg⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      exact earlyIn_step H E c a s piece x _ (fun z hz => by simpa [mapAt] using hu z hz) r hg
    · exact earlyIn_step H E c a s piece x u hu r hr
  · exact earlyIn_step H E c a s piece x u hu r hr

/-- After a step an early request has named the true string only if one had before, or if this one does. -/
theorem guessed_step (x : Ask M) (u : State M × Extra M) (hu : EarlyIn u) :
    ∀ r ∈ (hostIX H E c a s piece (.inr x) u).support, AnyGuessed r.2 →
      AnyGuessed u ∨ ∃ z, guessOf c x u.1 = some z ∧ Guessed u.1 z := by
  intro r hr ⟨z, hz, t', ht', e⟩
  obtain ⟨e1, hk, -⟩ := hostIX_mem H E c a s piece hr
  rw [e1] at hz
  have back : z.1 < u.1.attempts.length → Guessed u.1 z := fun hl => by
    obtain ⟨t'', ht'', -, ho, -⟩ := hk z.1 _ (List.getElem?_eq_getElem hl)
    rw [Option.mem_def, ht''] at ht'
    cases ht'
    exact ⟨_, List.getElem?_eq_getElem hl, by rw [← ho]; exact e⟩
  rcases List.mem_append.1 hz with hz | hz
  · have hz' := Option.mem_toList.1 hz
    obtain ⟨q, t, -, ht, -, -, e'⟩ := guessOf_spec c hz'
    exact Or.inr ⟨z, hz', back (by rw [e']; exact (List.getElem?_eq_some_iff.1 ht).1)⟩
  · exact Or.inl ⟨z, hz, back (hu z hz)⟩

/-- The ask is a request to the dealer. -/
def Ask.isDealer : Ask M → Bool
  | .request _ => true
  | _ => false

set_option exponentiation.threshold 500 in
/-- **An early request names the redrawn string with the chance of one string.** -/
theorem mean_guess (x : Ask M) (u : State M × Extra M) (hu : SeenInv c u.1) :
    mean (redraw (omegaKernel c) u) (fun v => ind (∃ z, guessOf c x v.1 = some z ∧ Guessed v.1 z)) ≤
      x.isDealer.toNat * δG := by
  cases hx : x.isDealer
  · refine mean_le _ fun v _ => (ind_neg ?_).le.trans zero_le
    rintro ⟨z, hz, -⟩
    obtain ⟨q, -, rfl, -⟩ := guessOf_spec c hz
    cases hx
  obtain ⟨r, rfl⟩ : ∃ r, x = .request r := by cases x <;> simp_all [Ask.isDealer]
  simp only [redraw, mean_map, Bool.toNat_true, Nat.cast_one, one_mul]
  rcases hj : u.1.attempts[r.attempt]? with _ | t
  · refine mean_le _ fun fs _ => (ind_neg ?_).le.trans zero_le
    rintro ⟨z, hz, -⟩
    obtain ⟨q, t', e, ht', -⟩ := guessOf_spec c hz
    cases e
    rw [mapAt_get, hj] at ht'
    cases ht'
  have hlt : r.attempt < u.1.attempts.length := (List.getElem?_eq_some_iff.1 hj).1
  let G : (AttemptRec M → AttemptRec M) → ℝ≥0∞ := fun g => ind (c.At (g t).roles (roleOf r.signer) ∧
    (g t).message r.signer.rev = none ∧ r.omega = ((g t).own r.signer.rev).2)
  refine le_trans (mean_mono _ (g' := fun fs => G (fs.getD r.attempt id)) fun fs _ => ind_mono ?_) ?_
  · rintro ⟨z, hz, t1, ht1, e1⟩
    obtain ⟨q, t', e, ht', h1, h2, rfl⟩ := guessOf_spec c hz
    cases e
    rw [Option.mem_def, ht'] at ht1
    cases ht1
    rw [mapAt_get, hj] at ht'
    cases ht'
    exact ⟨h1, h2, e1⟩
  rw [mean_listDraw_getD (u.1.attempts.map (omegaKernel c)) r.attempt (by simpa using hlt) id G]
  simp only [List.getElem_map]
  rw [show u.1.attempts[r.attempt] = t from (List.getElem?_eq_some_iff.1 hj).2]
  by_cases hP : Open c t ∧ t.hidden c ≠ 2
  · rw [omegaKernel, if_pos hP, mean_map]
    have hS : ({r.omega} : Set Omega).encard ≤ (1 : ℕ) := by simp
    have h1 := mean_unif_set _ _ hS
    rw [card_omega] at h1
    refine le_trans (mean_mono _ fun ω _ => ind_mono fun h => ?_) (h1.trans (le_of_eq ?_))
    · have hJ : t.hidden c = pieceOf r.signer.rev := hidden_of_at c h.1
      have e := h.2.2
      simp only [AttemptRec.hide, omegaHid, hJ, if_true] at e
      exact e.symm
    · rw [Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · rw [omegaKernel, if_neg hP, mean_pure]
    refine (ind_neg fun h => hP ?_).le.trans zero_le
    have hun : ¬ Settled c t := fun hs => (hs _ (honest_rev h.1)).1 h.2.1
    refine ⟨⟨hun, fun k => ?_⟩, ?_⟩
    · by_contra hk; exact hun (hu _ t hj k hk)
    · rw [hidden_of_at c (t := t) h.1]
      generalize r.signer.rev = k
      fin_cases k <;> decide

/-- The chance that an early request has named the true string, once the strings of open attempts are drawn. -/
def guessPot (u : State M × Extra M) : ℝ≥0∞ := mean (redraw (omegaKernel c) u) fun v => ind (AnyGuessed v)

/-- Each step of the lazy parties raises this chance by at most that of one string, and only at a request. -/
theorem guess_step (x : Ask M) (u : State M × Extra M) (hu : SeenInv c u.1) (he : EarlyIn u) :
    mean (lazyHost H E c a s piece (omegaKernel c) (.inr x) u) (fun r => guessPot c r.2) ≤
      guessPot c u + x.isDealer.toNat * δG := by
  have e : mean (lazyHost H E c a s piece (omegaKernel c) (.inr x) u) (fun r => guessPot c r.2) =
      mean ((redraw (omegaKernel c) u).bind (hostIX H E c a s piece (.inr x))) fun r => ind (AnyGuessed r.2) := by
    rw [hide_commute_all H E c a s piece _ (omegaKernel_hide c) (omega_prepInv H E c a s piece), mean_bind]
    refine mean_congr _ fun r _ => ?_
    rw [mean_map]; rfl
  rw [e, mean_bind]
  refine le_trans (mean_mono _ (g' := fun v => ind (AnyGuessed v) +
    ind (∃ z, guessOf c x v.1 = some z ∧ Guessed v.1 z)) fun v hv => mean_le _ fun r hr => ?_) ?_
  · have hv' : EarlyIn v := by
      simp only [redraw, PMF.mem_support_map_iff] at hv
      obtain ⟨fs, -, rfl⟩ := hv
      exact fun z hz => by simpa [mapAt] using he z hz
    exact (ind_mono (guessed_step H E c a s piece x v hv' r hr)).trans (ind_or_le _ _)
  · rw [mean_add]
    exact add_le_add le_rfl (mean_guess c x u hu)

/-- **The chance of meeting a hidden string.** -/
theorem met_le {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (n : ℕ)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isQuery) n) :
    mean (lawWith (hostIX H E c a s piece) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
      (fun r => ind (Met r.2)) ≤ n * δG := by
  rw [hide_defer H E c a s piece (omegaKernel c) (omegaKernel_hide c) (omega_prepInv H E c a s piece) p _ rfl,
    mean_bind]
  have e : ∀ r : α × State M × Extra M, mean ((redraw (omegaKernel c) r.2).map fun v => (r.1, v))
      (fun r => ind (Met r.2)) ≤ hitPot c r.2 + guessPot c r.2 := by
    intro r
    rw [mean_map]
    refine le_trans (mean_mono _ (g' := fun v => ind (AnyGuessed v) + ind (r.2.2.hit = true)) fun v hv => ?_) ?_
    · simp only [redraw, PMF.mem_support_map_iff] at hv
      obtain ⟨fs, -, rfl⟩ := hv
      rw [add_comm]
      exact ind_or_le _ _
    · rw [mean_add_const, add_comm]
      exact add_le_add le_self_add le_rfl
  calc _ ≤ mean (lawWith (lazyHost H E c a s piece (omegaKernel c)) p (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩))
          (fun r => hitPot c r.2 + guessPot c r.2) := mean_mono _ fun r _ => e r
    _ ≤ (hitPot c (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩) +
          guessPot c (⟨fun _ => none, [], []⟩, ⟨[], false, [], []⟩)) + n * δG :=
        mean_lawWith_le_calls (Ψ := fun u => hitPot c u + guessPot c u) (Inv := fun _ u => HInv c u ∧ EarlyIn u)
          (c := fun _ => false)
          (fun x u _ _ hu r hr => ⟨(hit_step H E c a s piece x u hu.1).2 r hr, earlyIn_lazy H E c a s piece _ x u hu.2 r hr⟩)
          (fun x u _ _ hu => by
            rcases x with y | x
            · exact y.elim
            rw [mean_add]
            refine (add_le_add (hit_step H E c a s piece _ u hu.1).1 (guess_step H E c a s piece x u hu.1.1 hu.2)).trans
              (le_of_eq ?_)
            cases x <;> simp [Ask.isOffsets, Ask.isDealer, Ask.isQuery] <;> ring)
          (Prog.Calls.law hp) (n := 0) (Prog.Calls.law (Prog.Calls.none p 0))
          ⟨⟨fun j t h => by simp at h, fun z hz => by simp at hz⟩, fun z hz => by simp at hz⟩
    _ = n * δG := by
        rw [guessPot, redraw_start _ _ _ rfl, mean_pure]
        simp [hitPot, pendCount, ind, AnyGuessed]
end Bound
end Nunatak.Band.Protocol
