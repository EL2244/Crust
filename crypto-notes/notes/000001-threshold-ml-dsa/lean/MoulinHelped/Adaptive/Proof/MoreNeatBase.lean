import MoulinHelped.Adaptive.Proof.MoreTurn
/-! # The shape of the state after the commit point: first facts -/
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
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}

/-- The lemmas on transcripts read no corrupt set. -/
@[reducible] def noBad : Bad := ⟨fun _ => False⟩
attribute [local instance] noBad

theorem short_of_pre (h : C.Short d) (p : d.Pre d') : C.Short d' :=
  ⟨h.1.of_pre p, by rw [← Crowd.rep_pre p h.1.2 (by decide)]; exact h.2⟩
theorem short_back (h : C.Short d') (p : d.Pre d') (w : C.Wave d) : C.Short d :=
  ⟨w, by rw [Crowd.rep_pre p w.2 (by decide)]; exact h.2⟩
theorem under_back (h : C.Under d') (p : d.Pre d') (w : 1 ≤ C.at d) : C.Under d := h.pre_of p (by unfold Crowd.at at w; omega)
theorem pred_pre (d : Transcript G) : (pred d).Pre d := by
  obtain ⟨t, _ | ⟨r, l⟩⟩ := d
  exacts [.refl _, Transcript.pre_cons ⟨t, l⟩ r]
theorem at_pred : C.at (pred d) = C.at d - 1 := by simp only [Crowd.at, pred, List.length_tail]; omega
namespace Shape
variable (h : Shape g F cs s L op)
include h
theorem crowd (hC : C ∈ cs) : cs[C.no]? = some C := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hC
  rw [h.index k C hk, hk]
theorem seated (ha : a ∈ s.runs) (hC : cs[a.own.1]? = some C) : Seated g F C a := by
  obtain ⟨C', h', S⟩ := h.runs a ha
  cases hC.symm.trans h'; exact S
theorem same_place (ha : s.runs[c]? = some a) (hb : s.runs[c']? = some b) (hC : cs[a.own.1]? = some C) (e : a.party = b.party) (e' : a.own.1 = b.own.1)
    (w : C.Wave a.transcript) (w' : C.Wave b.transcript) {k : ℕ} (m : k ∈ C.ts a.transcript) (m' : k ∈ C.ts b.transcript) : c = c' :=
  by_contra fun ne => ((h.apart c c' a b ha hb ne e e').2 C hC).2 w w' m m'
theorem same_run (ha : a ∈ s.runs) (hb : b ∈ s.runs) (hC : cs[a.own.1]? = some C) (e : a.party = b.party) (e' : a.own.1 = b.own.1)
    (w : C.Wave a.transcript) (w' : C.Wave b.transcript) {k : ℕ} (m : k ∈ C.ts a.transcript) (m' : k ∈ C.ts b.transcript) : a = b := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
  obtain rfl := h.same_place hc hc' hC e e' w w' m m'
  exact Option.some.inj (hc.symm.trans hc')
theorem same_own (ha : a ∈ s.runs) (hb : b ∈ s.runs) (e : a.party = b.party) (e' : a.own.1 = b.own.1) : a.own.2 = b.own.2 := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨c', hc'⟩ := List.getElem?_of_mem hb
  by_cases q : c = c'
  · subst q; cases hc.symm.trans hc'; rfl
  · exact (h.apart c c' a b hc hc' q e e').1
theorem shares (ha : a ∈ s.runs) : s.sharesOf a.own.1 a.party = a.own.2 := by
  unfold State.sharesOf
  cases hx : s.runs.find? fun b => b.party = a.party ∧ b.own.1 = a.own.1 with
  | none => exact absurd (decide_eq_true ⟨rfl, rfl⟩) (List.find?_eq_none.1 hx a ha)
  | some x =>
    have := List.find?_some hx
    simp only [decide_eq_true_eq] at this
    exact h.same_own (List.mem_of_find?_eq_some hx) ha this.1 this.2
/-- The run behind a step. -/
theorem stepped (hC : C ∈ cs) (st : Stepped s C i d) : ∃ a ∈ s.runs, a.party = i ∧ a.own.1 = C.no ∧ Seated g F C a ∧ C.Short a.transcript ∧
    d.Pre a.transcript ∧ C.at d - 3 < a.log.length ∧ C.ts d = C.ts a.transcript ∧ Round C d := by
  obtain ⟨a, ha, e, no, sh, p, h3, lt⟩ := st
  have S := h.seated ha (no ▸ h.crowd hC)
  have ts := Crowd.ts_pre (C := C) p h3
  have w : C.Wave d := ⟨sh.1.1, h3⟩
  have := (S.short sh).2.2.2.1
  exact ⟨a, ha, e, no, S, sh, p, lt, ts, under_back S.under.1 p (by omega), short_back sh p w, by omega, ts ▸ S.under.2.2 sh.1⟩
theorem stepped_pred (hC : C ∈ cs) (st : Stepped s C i d) (h3 : 3 < C.at d) : Stepped s C i (pred d) := by
  obtain ⟨a, ha, e, no, sh, p, -, lt⟩ := st
  exact ⟨a, ha, e, no, sh, (pred_pre d).trans p, by rw [at_pred]; omega, by rw [at_pred]; omega⟩
/-- Two steps of one party on one attempt lie on one line. -/
theorem line (hC : C ∈ cs) (st : Stepped s C i d) (st' : Stepped s C i d') {k : ℕ} (m : k ∈ C.ts d) (m' : k ∈ C.ts d') (le : C.at d ≤ C.at d') : d.Pre d' := by
  obtain ⟨a, ha, e, no, -, sh, p, -, ts, r⟩ := h.stepped hC st
  obtain ⟨b, hb, e', no', -, sh', p', -, ts', r'⟩ := h.stepped hC st'
  obtain rfl := h.same_run ha hb (no ▸ h.crowd hC) (e.trans e'.symm) (no.trans no'.symm) sh.1 sh'.1 (ts ▸ m) (ts' ▸ m')
  have l : d.past.length ≤ d'.past.length := by rw [r.under.length, r'.under.length]; omega
  exact ⟨l, p.2.trans (p'.upto l).symm⟩
end Shape
end MoulinHelped.Adaptive.More
