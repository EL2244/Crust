-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyC`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyA
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U} {w : World G} {s : U.σ}

theorem lookup_isSome_of_mem {l : List (SessionId G × Table G)} {I : SessionId G} (h : I ∈ l.map (·.1)) : (l.lookup I).isSome := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases e : I = a1
    · subst e; simp [List.lookup]
    · simp only [List.map_cons, List.mem_cons, e, false_or] at h
      have : (I == a1) = false := by simpa using e
      simpa [List.lookup, this] using ih h
theorem lookup_of_index {d : Transcript G} {I : SessionId G} {n : ℕ} (hi : w.index d = some n) (hI : d.sid = some I) :
    (w.tables.lookup I).isSome := by
  rw [World.index, hI, Option.bind_some] at hi
  refine lookup_isSome_of_mem ?_
  by_contra hm
  have : (w.tables.reverse.map (·.1)).idxOf? I = none := by
    simp only [List.idxOf?, List.findIdx?_eq_none_iff, List.map_reverse, List.mem_reverse, beq_eq_false_iff_ne]
    exact fun x e e' => hm (e' ▸ e)
  rw [this] at hi; cases hi
theorem rid_cons {a : PrepRun G} (r : Broadcast G) (h : a.transcript.past ≠ []) : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = a.transcript.sid := by
  obtain ⟨x, xs, e⟩ := List.exists_cons_of_ne_nil h
  simp only [Transcript.sid, e, List.getLast?_cons_cons]
theorem drawn_have (μ : Mode G (Laws U)) {d : Transcript G} {I : SessionId G} (hI : d.sid = some I) (h : (w.tables.lookup I).isSome) :
    w.drawn μ d = pure w := by
  unfold World.drawn; rw [hI]; exact if_pos h
theorem put_set {c : ℕ} {b : PrepRun G} (ω : Draw G) (hb : w.putRun k ω b = b) :
    ({ w with runs := w.runs.set c b } : World G).put k ω = { w.put k ω with runs := (w.put k ω).runs.set c b } := by
  show World.mk _ _ _ _ = World.mk _ _ _ _
  congr 1
  refine (put_runs ({ w with runs := w.runs.set c b } : World G) k ω).trans ?_
  show (w.runs.set c b).map (w.putRun k ω) = (w.put k ω).runs.set c b
  rw [List.map_set, hb, put_runs]
theorem put_entryAt {b : PrepRun G} (ω : Draw G) (hn : (w.tables.map (·.1)).Nodup) (hi : w.index b.transcript ≠ some k) (I : SessionId G)
    (κ : PrepResult G) : (w.put k ω).entryAt I b κ = w.entryAt I b κ := by
  have e : (w.put k ω).own b = w.own b := by have := put_own w k ω hn b hi; rwa [putRun_off hi] at this
  simp only [World.entryAt, e, put_passed]
def passBase (f : First U) (W : World G) (I : SessionId G) (b : PrepRun G) (κ : PrepResult G) : Laws U (Response G × World G) :=
  if (W.committed.lookup I).isSome then (·, W) <$> U.enter (W.entryAt I b κ)
  else f W b κ >>= fun v => (·, ({ W with committed := W.committed ++ [(I, v)] } : World G)) <$>
    U.enter (({ W with committed := W.committed ++ [(I, v)] } : World G).entryAt I b κ)
theorem pass_put (f : First U) (lf : f.Local k) (ω : Draw G) {W : World G} {I : SessionId G} {b : PrepRun G} {κ : PrepResult G}
    (hn : (W.tables.map (·.1)).Nodup) (hi : W.index b.transcript ≠ some k) (hI : b.transcript.sid = some I) :
    (W.put k ω).commit ((withFirst ρ f).given k ω) b κ = (fun y => (y.1, y.2.put k ω)) <$> passBase f W I b κ := by
  rw [pass_eq _ _ hI]
  unfold World.firstAt passBase
  rw [put_passed]
  split_ifs with h
  · rw [pure_bind, Functor.map_map, put_entryAt ω hn hi]; rfl
  · have e1 : ((withFirst ρ f).given k ω).firstCommit (W.put k ω) b κ = f W b κ := lf W b κ ω hn hi
    rw [e1, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [Functor.map_map]
    exact congrArg₂ _ rfl (congrArg U.enter (put_entryAt (w := { W with committed := W.committed ++ [(I, v)] }) ω hn hi I κ))
theorem form_reply_pass (hw : w.Tidy ρ) (l₁ : f₁.Local k) (l₂ : f₂.Local k)
    (agree : ∀ w a κ, w.index a.transcript ≠ some k → f₁ w a κ = f₂ w a κ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    {κ : PrepResult G} (hc : w.runs[c]? = some a) (h : w.hears c r p = some (.inr (.done κ))) (hi : w.index a.transcript ≠ some k)
    (h2 : 2 ≤ a.transcript.past.length) : Nonempty (MoveForm ρ U k f₁ f₂ (.reply c r p) w s) := by
  have hp : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨n, hn'⟩ := Option.isSome_iff_exists.1 ((hw.runs c a hc).mate hp).2
  obtain ⟨I, hI⟩ : ∃ I, a.transcript.sid = some I := by
    cases e : a.transcript.sid with
    | none => rw [World.index, e] at hn'; cases hn'
    | some I => exact ⟨I, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : PrepRun G, b = { heard a r p a.own.2 with result := some κ } := ⟨_, rfl⟩
  have hbd : b.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩ := by rw [hb]; rfl
  have hdI : b.transcript.sid = some I := by rw [hbd, rid_cons r hp, hI]
  have hbi : w.index b.transcript ≠ some k := by rwa [hbd, index_rid (rid_cons r hp)]
  have hn : (w.tables.map (·.1)).Nodup := hw.tables
  refine ⟨⟨_, passBase f₁ ({ w with runs := w.runs.set c b } : World G) I b κ s, fun _ ζ => ζ.1.1, fun _ ζ => ζ.1.2,
    fun ζ => ζ.2, fun ω _ => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩⟩
  have hpa : w.putRun k ω a = a := putRun_off hi
  have hc' : (w.put k ω).runs[c]? = some a := by rw [post_put_get, hc, Option.map_some, hpa]
  have hh : (w.put k ω).hears c r p = some (.inr (.done κ)) := by rwa [hears_put]
  have hl : ((w.put k ω).tables.lookup I).isSome :=
    lookup_of_index (d := b.transcript) (by rw [put_index, hbd, index_rid (rid_cons r hp)]; exact hn') hdI
  have hfb : passBase f₂ ({ w with runs := w.runs.set c b } : World G) I b κ =
      passBase f₁ ({ w with runs := w.runs.set c b } : World G) I b κ := by
    unfold passBase; rw [agree ({ w with runs := w.runs.set c b } : World G) b κ hbi]
  have e (f : First U) (lf : f.Local k) : step ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω, s) =
      (passBase f ({ w with runs := w.runs.set c b } : World G) I b κ s).map fun ζ => (ζ.1.1, ζ.1.2.put k ω, ζ.2) := by
    simp only [step, run_eq]
    rw [answer_reply ρ _ _ hc' hh, drawn_have _ (by rw [← hbd]; exact hdI) hl, pure_bind,
      if_neg (fun d => by have := d.1; omega), pure_bind, settle_done, ← hb, ← put_set ω (putRun_off hbi),
      pass_put (W := ({ w with runs := w.runs.set c b } : World G)) f lf ω hn hbi hdI, post_run_map, PMF.map_comp]
    rfl
  exact ⟨by rw [e f₁ l₁], by rw [e f₂ l₂, hfb]⟩
end MoulinMajority.Adaptive
