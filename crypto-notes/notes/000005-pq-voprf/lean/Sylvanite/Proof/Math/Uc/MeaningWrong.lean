import Sylvanite.Proof.Math.Uc.MeaningMirror
/-! Accepted outputs are those of one function, and honest delivery gives them. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R}
  {W : World Q R O} {X : Simulator M W Leak} {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α : Type}
  (H : ∀ q : Q ⊕ Point, SumR R (fun _ => O) q)

variable (W) in
/-- The oracle answers as `H`. -/
def Under : ∀ q : W.M.E ⊕ (Q ⊕ Point), SumR W.M.RE (SumR R fun _ => O) q → Prop
  | .inl _, _ => True
  | .inr q, r => r = H q

variable (W) in
/-- No flag, and every recorded value is that of the function of its reference. -/
def Agree (f : Fn) (b : Notes) : Prop := b.wrong = false ∧ ∀ a ∈ b.values,
  f.Used a.1.1 ∧ a.2 = W.bytes (H (.inr (f.index a.1.1 none, a.1.2)))

variable {H}
theorem Agree.stable {f g : Fn} {b} (h : Agree W H f b) (hs : f.Stable g) : Agree W H g b :=
  ⟨h.1, fun a ha => ⟨(hs _ (h.2 a ha).1).1, by
    rw [(h.2 a ha).2, Fn.index, Fn.index, (hs _ (h.2 a ha).1).2]⟩⟩

theorem Agree.record {f : Fn} {b} (h : Agree W H f b) {vs} (hv : ∀ a ∈ vs,
    f.Used a.1.1 ∧ a.2 = W.bytes (H (.inr (f.index a.1.1 none, a.1.2)))) :
    Agree W H f (b.record vs) := by
  have all : ∀ a ∈ vs ++ b.values, _ := fun a ha => (List.mem_append.1 ha).elim (hv a) (h.2 a)
  refine ⟨?_, all⟩
  simp only [Notes.record, h.1, Bool.false_or, List.any_eq_false, List.any_eq_true, not_exists,
    not_and, decide_eq_true_eq, ne_eq, not_not]
  intro a ha c hc e
  rw [(all a ha).2, (all c hc).2, e]

theorem all_read (p : Point) : All (Under W H) (· = H (.inr p)) (read (W := W) p) := fun _ h => h

theorem all_reads (t : Bytes) (l : List (Index × Bytes)) :
    All (Under W H) (· = l.map fun p => W.bytes (H (.inr (p.1, t, p.2))))
      (l.mapM fun p => W.bytes <$> read (W := W) (p.1, t, p.2)) := by
  induction l with
  | nil => exact rfl
  | cons p l ih =>
    rw [List.mapM_cons]
    exact ((all_read _).map (P₂ := (· = W.bytes (H (.inr (p.1, t, p.2))))) fun _ e => e ▸ rfl).bind
      fun _ e => ih.bind fun _ e' => by subst e e'; exact rfl

theorem agree_finish {f : Fn} {b} (h : Agree W H f b) {j s resp ys}
    (hv : (v || s.isOpen && b.f.forced s resp) → ∀ a ∈ (s.inputs.map (s.ref, s.tag, ·)).zip ys,
      f.Used a.1.1 ∧ a.2 = W.bytes (H (.inr (f.index a.1.1 none, a.1.2)))) :
    Agree W H f (noteFinish S v b j s resp (some ys)) := by
  unfold noteFinish
  dsimp only
  split <;> split_ifs with c
  all_goals first | exact h | exact Agree.record (b := { b with f := _ }) h (hv c)

theorem agree_call {b : Notes} {f : Fn} (hm : Mirror b f) (hw : f.Wf) (h : Agree W H f b)
    (q : Call free) (t : X.σ) : All (Under W H) (fun o => Agree W H f (note S v lim b q o.1))
      (functionality S X v lim q (t, f)) := by
  obtain ⟨bf, gi, wo, sh, de, va, ex, wr⟩ := b
  obtain ⟨tk, rfl⟩ : ∃ tk, bf = { f with tickets := tk } := ⟨_, hm⟩
  rcases q with ⟨q, hq⟩ | src | i | i | ⟨i, tag, req⟩ | ⟨i, tag, x⟩ | ⟨i, tag, x, y⟩ |
    ld | ⟨k, tag, xs⟩ | ⟨j, resp⟩
  case value =>
    simp only [functionality, sim_eq]
    split_ifs with c
    · simpa [All, note] using h
    rw [map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, ok⟩, _, tk'⟩ => ?_
    cases ok
    · simpa [All, note] using h
    refine (all_read _).map fun y e => ?_
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 c
    simp only [note, hr]
    refine Agree.record (b := { f := _, given := _, won := wo, shown := sh, debt := de, values := va, excess := ex, wrong := wr }) h ?_
    rintro _ ha
    cases List.mem_singleton.1 ha
    obtain ⟨a, ha, e'⟩ := Option.bind_eq_some_iff.1 hr
    exact ⟨.inr (e' ▸ List.mem_of_getElem? ha), by
      subst e; simp only [Fn.index]; rw [hw.owner i r hr]; rfl⟩
  case cli.finish =>
    simp only [functionality, sim_eq]
    split
    · rename_i c; simpa [All, note, c] using h
    rename_i s c
    by_cases hl : lim ≤ f.rejected
    · rw [if_pos hl]; simpa [All, note, c, hl] using h
    rw [if_neg hl, map_def, bind_assoc']
    refine .bind' fun ⟨⟨l, w⟩, _, tk'⟩ => ?_
    simp only [pure_bind']
    split
    · rename_i hg
      have : ¬ (s.isOpen ∧ f.forced s resp) := fun ⟨a, b⟩ => by
        rw [if_pos a] at hg; exact Fn.settle_forced (by exact b) _ _ _ hg
      simp only [All, pure_def, note, c, hl, if_false, noteFinish]
      refine ⟨?_, h.2⟩
      have h1 : wr = false := h.1
      simpa [h1, Fn.forced, Fn.owner] using this
    · rename_i is g hg
      split_ifs at hg with o
      obtain ⟨ls, rfl, hlen, hn, -⟩ := Fn.settle_spec hg
      refine (all_reads _ _).map fun ys e => ?_
      simp only [note, c, hl, if_false]
      refine agree_finish h fun hv a ha => ?_
      have hn := hn (by simpa [o, Fn.forced, Fn.owner] using hv)
      have : ls = s.inputs.map fun _ => none := by
        rw [List.map_const', ← hlen]; exact List.eq_replicate_iff.2 ⟨rfl, hn⟩
      subst this e
      obtain ⟨a', ha', e⟩ := Option.bind_eq_some_iff.1 c
      simp only [List.map_map, List.zip_map', List.mem_map, ← List.map_prod_right_eq_zip] at ha
      obtain ⟨x, -, rfl⟩ := ha
      exact ⟨.inl (hw.held s (e ▸ List.mem_of_getElem? ha')), rfl⟩
  all_goals refine .of_forall (fun o => ?_) _
  all_goals simp only [note]
  all_goals first | exact h | skip
  · split_ifs <;> exact h
  · cases o.1.2 <;> exact h
  · split_ifs <;> exact h

/-- In the ideal world, whatever the simulator: the values recorded for a reference, tag and input
agree, and no honest response is refused. -/
theorem ideal_wrong {ok} (hW : W.M.Pointwise ok) (Z : Env M free Leak α) :
    Pr (ideal S X v lim (notes S v lim Z)) (·.wrong) = 0 := by
  rw [ideal_eq, notes, sim_map, sim_wrap]
  refine le_zero_iff.1 (hW.pr_le_const fun H _ τ e t => le_of_eq (pr_eq_zero fun a ha => ?_))
  rw [at_run] at ha
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
  have := All.sim (ok := Under W H) (h := wrapStep S X v lim fun q b =>
      (fun r => (r, note S v lim b q r)) <$> call (RG := Call.Ans R Leak) q)
    (I := fun s : Notes × X.σ × Fn => Mirror s.1 s.2.2 ∧ s.2.2.Wf ∧ Agree W H s.2.2 s.1) ?_ Z
    (s := ({}, X.init, {})) ⟨rfl, ⟨by simp, by simp⟩, rfl, by simp⟩
  · have := (All.map (All.map (All.map this (P₂ := fun o => o.1.2.wrong = false) fun _ x => x.2.2.1)
      (P₂ := fun o => o.1.wrong = false) fun _ x => x) (P₂ := fun o : Notes => o.wrong = false)
      fun _ x => x).run (W.M.at H e t).step ?_ t o ho
    · simp [this]
    · rintro (q | q) s o ho
      · trivial
      · exact congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 ho)
  · rintro (q | q) ⟨b, x, f⟩ ⟨hm, hw, h⟩
    · refine (all_sim _ x f).map fun o e => ?_
      dsimp only; rw [e]
      exact ⟨hm, ⟨hw.held, hw.owner⟩, h⟩
    · simp only [wrapStep, sim_map, call, sim_ask, idealStep]
      exact (((mirror_call hm hw q x).and (agree_call hm hw h q x)).map
        (P₂ := fun o => Mirror o.1.2 o.2.2 ∧ o.2.2.Wf ∧ Agree W H o.2.2 o.1.2)
        fun _ y => ⟨y.1.1, y.1.2.1, y.2.stable y.1.2.2⟩).map fun _ y => y

end Sylvanite.Final.Uc
