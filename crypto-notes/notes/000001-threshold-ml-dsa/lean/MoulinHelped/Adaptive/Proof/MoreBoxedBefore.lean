import MoulinHelped.Adaptive.Proof.MoreBoxedGain
/-! # The state of the attempts before a round closes -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
variable {σ e o : OutputShares}

variable {k : ℕ}

theorem names_mem (h : Names (C.ts d) (stepOf g C d) k) : k ∈ C.ts d := by
  unfold stepOf at h
  dsimp only at h
  split at h
  · exact h
  · by_contra n
    refine h ?_
    simp [chal, Ask.ans, tildes, List.idxOf?_eq_none_iff.2 n]
  · have : k ∈ liveAt g C d := by
      by_contra n
      exact h (by simp [gvOf, List.idxOf?_eq_none_iff.2 n])
    exact (List.mem_filter.1 this).1
  · exact h.elim
theorem head_root (u : C.Under d) (h3 : C.at d = 3) : d.past.headD {} = C.rep d 3 := by
  have : Bad := ⟨fun _ => False⟩
  have := u.length
  simp only [Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  rw [List.getElem?_reverse (by omega)]; congr 2; omega
theorem base_eq (hb : bare l₁ = bare l) : base C l₁ = base C l := by funext k; rw [base, hb, base]
theorem gain_eq (hb : bare l₁ = bare l) : gain g C d l₁ = gain g C d l := by funext σ k; rw [gain, base_eq hb, gain]
theorem gains_eq (hb : bare l₁ = bare l) : gains g C d l₁ = gains g C d l := by funext σ; rw [gains, gain_eq hb, gains]
theorem owed_eq' (hb : bare l₁ = bare l) : owed g Cl C l₁ = owed g Cl C l := by funext σ; simp only [owed, gain_eq hb]
theorem block_div (no : ℕ) (h : k < 32) : (8 * no + k / 4) / 8 = no ∧ 4 * ((8 * no + k / 4) % 8) + (Fin.ofNat 4 k).val = k := by
  simp only [Fin.val_ofNat]; omega
theorem block_mod (b : ℕ) (i : Fin 4) : 4 * (b % 8) + i < 32 ∧ 8 * (b / 8) + (4 * (b % 8) + i) / 4 = b ∧ Fin.ofNat 4 (4 * (b % 8) + i) = i := by
  have := i.2
  exact ⟨by omega, by omega, Fin.ext (by simp only [Fin.val_ofNat]; omega)⟩
theorem Roster.no_inj (ro : Roster w) (hC : C ∈ crowds w) (hC' : C' ∈ crowds w) (e : C'.no = C.no) : C' = C :=
  Option.some.inj ((ro.mem hC').symm.trans (e ▸ ro.mem hC))
section
variable (ro : Roster w) (ch : Chain Sx Sp w Cl) (ch' : Chain Sx Sp w fun e => Cl e ∨ e = d) (new : ¬ Cl d) (hC : C ∈ crowds w) (r : Round C d)
include ro ch ch' new hC r
omit ro ch' r in
theorem not_pre (u : C.Under d) (h3 : 3 ≤ C.at d) (cl : Cl d') : ¬ d.Pre d' := fun p => new (ch.down hC cl p u h3)
omit ro ch' in
theorem top_new : Top (fun e => Cl e ∨ e = d) d := by
  have : Bad := ⟨fun _ => False⟩
  refine ⟨.inr rfl, fun q c => c.elim (fun c => not_pre ch new hC r.under r.three c (d.pre_cons q)) fun e => ?_⟩
  exact absurd (congrArg (·.past.length) e) (by simp)
omit ch' new in
theorem top_other {e : Transcript G} (hC' : C' ∈ crowds w) (u : C'.Under e) (m : k ∈ C'.ts e) (h : ¬ (C' = C ∧ k ∈ C.ts d)) :
    Top (fun e => Cl e ∨ e = d) e ↔ Top Cl e := by
  have : Bad := ⟨fun _ => False⟩
  have ne : e ≠ d := by rintro rfl; obtain rfl := ro.apart C hC C' hC' e r.under u; exact h ⟨rfl, m⟩
  refine ⟨fun t => ⟨t.1.resolve_right ne, fun q c => t.2 q (.inl c)⟩, fun t => ⟨.inl t.1, fun q c => c.elim (t.2 q) fun eq => ?_⟩⟩
  have p := eq ▸ e.pre_cons q
  obtain rfl := ro.apart C hC C' hC' d r.under (u.of_pre p)
  exact h ⟨rfl, Crowd.ts_pre p (ch.round' ro hC t.1 u).three ▸ m⟩
omit new in
theorem owedAt_other (hC' : C' ∈ crowds w) (h : ¬ (C' = C ∧ k ∈ C.ts d)) : owedAt g (fun e => Cl e ∨ e = d) C' l σ k = owedAt g Cl C' l σ k := by
  by_cases e : ∃ e, Top Cl e ∧ C'.Under e ∧ k ∈ C'.ts e
  · obtain ⟨e, top, u, m⟩ := e
    rw [owedAt_top ro ch hC' top u m, owedAt_top ro ch' hC' ((top_other ro ch hC r hC' u m h).2 top) u m]
  · rw [owedAt, owedAt, dif_neg e, dif_neg fun ⟨e', top, u, m⟩ => e ⟨e', (top_other ro ch hC r hC' u m h).1 top, u, m⟩]
omit ro in
theorem none_before (h3 : C.at d = 3) (m : k ∈ C.ts d) (cl : Cl d') (u : C.Under d') : k ∉ C.ts d' := fun m' => by
  obtain ⟨C', -, r'⟩ := ch.round d' cl
  refine not_pre ch new hC r.under r.three cl (ch'.line d d' (.inr rfl) (.inl cl) C hC r.under u k m m' ?_)
  by_contra lt
  have : Bad := ⟨fun _ => False⟩
  have e : C.ts d' = [] := by
    have := u.length
    simp only [Crowd.ts, Crowd.rep, Transcript.reply, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl
  simp [e] at m'
omit ro ch in
theorem top_pred (h3 : 3 < C.at d) : Top Cl (pred d) ∧ C.Under (pred d) ∧ C.at (pred d) + 1 = C.at d ∧ C.ts (pred d) = C.ts d := by
  have : Bad := ⟨fun _ => False⟩
  have len := r.under.length
  have pl := pred_length d
  have u : C.Under (pred d) := r.under.pre_of (pred_before d) (by omega)
  have len' := u.length
  have ts : C.ts (pred d) = C.ts d := Crowd.ts_pre (pred_before d) (by omega)
  refine ⟨⟨(ch'.pred d (.inr rfl) C hC r.under h3).resolve_right fun e => by rw [e] at pl; omega, fun q c => new ?_⟩, u, by omega, ts⟩
  obtain ⟨k, m⟩ := List.exists_mem_of_ne_nil _ r.tries.1
  have a := u.at_cons q
  have p := ch'.line d _ (.inr rfl) (.inl c) C hC r.under (u.cons q) k m
    (Crowd.ts_pre (C := C) ((pred d).pre_cons q) (by omega) ▸ ts ▸ m) (by omega)
  rwa [p.eq (.refl _) (by simp only [List.length_cons]; omega)]
/-- Before d closes, its attempts stand as the rounds before it have left them. -/
theorem Boxed.before (h : Boxed g Sx Sp Cl w n l) (hy : n.moved[C.no]? = some y) (m : k ∈ C.ts d) :
    tryAt l (keyOf C.t).keyNo (8 * C.no + k / 4) (.ofNat 4 k) = (base C l k).map (fun b => (after g C d y.secret k b (C.at d - 3)).2) ∧
    owedAt g Cl C l y.secret k = (base C l k).elim 0 fun b => (after g C d y.secret k b (C.at d - 3)).1 := by
  rcases r.three.eq_or_lt with h3 | h3
  · have no {d'} := none_before (d' := d') ch ch' new hC r h3.symm m
    rw [owedAt_none fun _ => no, ← h3]
    refine ⟨?_, by cases base C l k <;> rfl⟩
    rw [base, tryAt_bare]
    rcases e : tryAt l (keyOf C.t).keyNo (8 * C.no + k / 4) (.ofNat 4 k) with _ | b
    · rfl
    have bd := block_div C.no (r.low ro hC m)
    have made : b.2.2.2.stage = .made := by
      refine (h.fresh _ _ _ b e).resolve_right ?_
      rw [onBlocks, bd.1, bd.2]
      rintro (six | ⟨C', hC', e', -, d', cl, u, m'⟩)
      · exact (ch'.off d (.inr rfl) C hC r.under k m).1 six
      · obtain rfl := ro.no_inj hC hC' e'
        exact no cl u m'
    simp only [Option.map_some, ← made]; rfl
  · obtain ⟨top, u, at', ts⟩ := top_pred ch' new hC r h3
    have e (b) : after g C (pred d) y.secret k b (C.at (pred d) - 2) = after g C d y.secret k b (C.at d - 3) := by
      rw [← after_pre (pred_before d) u le_rfl, show C.at (pred d) - 2 = C.at d - 3 by omega]
    rw [h.stage C hC y hy _ top u k (ts ▸ m), owedAt_top ro ch hC top u (ts ▸ m), gain]
    simp only [e, and_self]
end
end MoulinHelped.Adaptive.More
