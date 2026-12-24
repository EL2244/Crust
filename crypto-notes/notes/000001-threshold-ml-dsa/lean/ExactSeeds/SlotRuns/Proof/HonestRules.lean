import ExactSeeds.SlotRuns.Proof.HonestPlay
import ExactSeeds.SlotRuns.Proof.HonestTrail
/-! The rules of a party at the start of a run, at its approval and at true replies. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open ExactSeeds.Proof.Runs (Settles started agreed took took_runs took_quiet givenOf_live)
open Protocol (Local MayStart Started settle)
variable {Y : Trial} {st s : Y.St} {r : RunReq Y.Γ.N} {n : ℕ} {j : Y.G.H} {v zs : List Reply} {x : Reply} {p p₀ : Local Y.Γ.N}

/-- The values behind the parties. -/
abbrev held (Y : Trial) : Values Y.G.Hash Hash.Ans Y.Γ.N Y.ρ (Held Y.ρ) := trueValues Y.Γ.N Y.ρ Y.Γ.σ Y.a.2 Y.s
theorem settle_list (msg : Bytes) : ∀ (l : List Name) (s : Y.St), ∃ s' : Y.St,
    l.foldlM (fun (st : Y.St) a => if st.settled a = none then do
      pure { st with
        settled := update st.settled a (some msg), signed := msg :: st.signed, values := ← Y.held.settle a msg st.values }
      else pure st) s = pure s' ∧ s' = { s with settled := s'.settled, signed := s'.signed } ∧ Settles (E := Y.scene) msg s s' ∧
      ∀ a ∈ l, s'.settled a ≠ none
  | [], s => ⟨s, rfl, rfl, .of_eq rfl rfl, by simp⟩
  | a :: l, s => by
    rw [List.foldlM_cons]
    split_ifs with c
    · obtain ⟨s', e, e', h, h'⟩ := settle_list msg l { s with settled := update s.settled a (some msg), signed := msg :: s.signed }
      have one : Settles (E := Y.scene) msg s { s with settled := update s.settled a (some msg), signed := msg :: s.signed } :=
        ⟨fun b hb => by by_cases i : b = a <;> simp [i, hb], fun m hm => by simpa [or_comm] using hm,
          List.subset_cons_self _ _, fun _ _ _ => by simp⟩
      refine ⟨s', e, by rw [e'], one.trans h, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [h.keeps _ (by simp), h' b hb]
    · obtain ⟨s', e, e', h, h'⟩ := settle_list msg l s
      refine ⟨s', e, e', h, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [h.keeps _ c, h' b hb]
/-- The attempts of a request settle if the test holds. -/
theorem settles_eq (r : RunReq Y.Γ.N) (test : Prop) (s : Y.St) : ∃ s' : Y.St,
    (if test then (Protocol.Answer.done, ·) <$> settle Y.Γ Y.ρ Y.held r s else pure (.done, s)) =
      (pure (.done, s') : Prog Y.G.Hash Hash.Ans (Protocol.Answer Y.ρ × Y.St)) ∧
    s' = { s with settled := s'.settled, signed := s'.signed } ∧ Settles (E := Y.scene) r.msg s s' ∧
      (test → ∀ a ∈ r.attempts, s'.settled a ≠ none) := by
  by_cases c : test
  · obtain ⟨s', e, e1, e2, e3⟩ := settle_list r.msg r.attempts s
    exact ⟨s', by rw [if_pos c, settle, e, map_pure], e1, e2, fun _ => e3⟩
  · exact ⟨s, if_neg c, rfl, .of_eq rfl rfl, fun d => absurd d c⟩
theorem rules_start (hj : j ∉ Y.C) (may : MayStart Y.Γ s j r) :
    let s₁ : Y.St := { s with party := update s.party j (started (E := Y.scene) r (s.party j)) }
    ∃ s' : Y.St, Y.side.rules (.start j r) s = pure (.done, s') ∧ s' = { s₁ with settled := s'.settled, signed := s'.signed } ∧
      Settles (E := Y.scene) r.msg s₁ s' ∧
      (Y.Γ.approval = false → Started Y.Γ Y.C s₁ (if Y.Γ.fixed then r.S else r.O) r → ∀ a ∈ r.attempts, s'.settled a ≠ none) := by
  intro s₁
  obtain ⟨s', e, e1, e2, e3⟩ := settles_eq r (if Y.Γ.approval then r.again ∧ ∃ r' : RunReq Y.Γ.N,
    (r'.msg, r'.O, r'.S) = (r.msg, r.O, r.S) ∧ Started Y.Γ Y.C s₁ r.S r' else Started Y.Γ Y.C s₁ (if Y.Γ.fixed then r.S else r.O) r) s₁
  exact ⟨s', (if_pos ⟨hj, may⟩).trans e, e1, e2, fun c d => e3 (by rwa [if_neg (by simp [c])])⟩
theorem rules_approved (hr : (s.party j).runs[n]? = some ⟨r, false, [], true⟩) :
    let s₁ : Y.St := { s with party := update s.party j (agreed (E := Y.scene) r n (s.party j)) }
    ∃ s' : Y.St, Y.side.rules (.approved j n) s = pure (.done, s') ∧ s' = { s₁ with settled := s'.settled, signed := s'.signed } ∧
      Settles (E := Y.scene) r.msg s₁ s' ∧ (Started Y.Γ Y.C s r.S r → ∀ a ∈ r.attempts, s'.settled a ≠ none) := by
  intro s₁
  obtain ⟨s', e, e1, e2, e3⟩ := settles_eq r (Started Y.Γ Y.C s r.S r) s₁
  refine ⟨s', ?_, e1, e2, e3⟩
  simp only [side, parties, memory, hr]
  exact e
theorem rules_reply (hr : (s.party j).runs[n]? = some ⟨r, true, v, true⟩)
    (all : ∀ i ∈ r.O \ Y.C, i ≠ j → ∃ z ∈ (s.party i).runs, z.req = r) :
    Y.side.rules (.reply j n x) s = pure (.done, { s with
      party := update s.party j (took (E := Y.scene) r n (v ++ [x]) (s.party j))
      given := Y.scene.givenOf r s.values (v ++ [x]) (Y.scene.stepAt r (v ++ [x])) ++ s.given }) := by
  have top : ∀ a, Y.scene.stepAt r (v ++ [x]) = .release a → Protocol.topsIn v = Protocol.topsIn (v ++ [x]) := by
    intro a e
    rcases eq_or_ne v [] with rfl | hv
    · rcases ExactSeeds.Proof.Runs.step_one (E := Y.scene) (r := r) x with e' | e' <;> simp [e'] at e
    · exact (ExactSeeds.Proof.Runs.topsIn_append hv _).symm
  have begun : Started Y.Γ Y.C { s with party := update s.party j (took (E := Y.scene) r n (v ++ [x]) (s.party j)) } r.O r :=
    fun i hi hc => by
      by_cases k : i = j
      · subst k; exact ⟨_, by simpa using List.mem_of_getElem? (took_runs (E := Y.scene) hr), rfl⟩
      · simpa [k] using all i (mem_sdiff.2 ⟨hi, hc⟩) k
  simp only [side, parties, memory, hr]
  rw [ExactSeeds.Proof.Runs.challenges_fixed (E := Y.scene) r (v ++ [x]), pure_bind]
  unfold took at begun ⊢
  rw [show step Y.Γ r (fun a => scale (Y.scene.chal r (v ++ [x]) a).2 (low (image Y.a.2 Y.s))) (v ++ [x]) =
    Y.scene.stepAt r (v ++ [x]) from rfl]
  generalize Y.scene.stepAt r (v ++ [x]) = t at top begun ⊢
  cases t with
  | release a => rw [top a rfl]; simp only [if_pos begun]; rfl
  | _ => rfl

/-- The memory `p` of a party holds the view `v` of its run, before which it was `p₀`. -/
structure Mine (r : RunReq Y.Γ.N) (n : ℕ) (p₀ : Local Y.Γ.N) (v : List Reply) (p : Local Y.Γ.N) : Prop where
  runs : p.runs[n]? = some ⟨r, true, v, liveOf (Y.scene.stepAt r v)⟩
  early : v.length ≤ 2 → p = { p₀ with runs := p₀.runs.set n ⟨r, true, v, true⟩ }
  closed : v.length = 3 → Y.scene.stepAt r v = .stop → p = p₀.closeRun Y.Γ n ⟨r, true, v, true⟩
theorem Mine.first (h : p.runs[n]? = some ⟨r, true, [], true⟩) : Mine r n p [] p :=
  ⟨h, fun _ => by
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
    rw [← e, List.set_getElem_self], nofun⟩
theorem Mine.took {h} (m : Mine r n p₀ v p) (t : Trail Y.scene r h [] (v ++ [x])) :
    Mine r n p₀ (v ++ [x]) (took (E := Y.scene) r n (v ++ [x]) p) := by
  refine ⟨took_runs m.runs, fun l => ?_, fun l e => ?_⟩
  · have e := (t.early l).resolve_left fun c => by simp at c
    rw [took_quiet (side := false) (e.imp_right fun c => ⟨c, rfl⟩), m.early (by simp at l; omega)]
    simp
  · rw [ExactSeeds.Proof.Runs.took, e, m.early (by simp at l; omega)]
    simp [Local.act, Local.closeRun, Local.close]
/-- A party takes true replies in turn. -/
theorem rules_trail {h} (q : Trail Y.scene r h v zs) : ∀ (o : Protocol.Answer Y.ρ) (s : Y.St), s.values = h →
    (∀ i ∈ r.O \ Y.C, i ≠ j → ∃ z ∈ (s.party i).runs, z.req = r) → Trail Y.scene r h [] v → Mine r n p₀ v (s.party j) → ∃ o' p gv,
      zs.foldlM (fun s z => Y.side.rules (.reply j n z) s.2) (o, s) = pure (o', { s with party := update s.party j p, given := gv }) ∧
      Mine r n p₀ (v ++ zs) p ∧
      ∀ y, y ∈ gv ↔ y ∈ s.given ∨ (zs ≠ [] ∧ y ∈ Y.scene.givenOf r h (v ++ zs) (Y.scene.stepAt r (v ++ zs))) := by
  induction q with
  | nil v => exact fun o s _ _ _ m => ⟨o, s.party j, s.given, by simp, by simpa using m, by simp⟩
  | @cons v zs live q ih =>
    intro o s e all t m
    have t' : Trail Y.scene r h [] (v ++ [trueReply Y.scene r h v]) := t.append (.cons live (.nil _))
    rw [List.foldlM_cons, rules_reply (live ▸ m.runs) all, pure_bind]
    obtain ⟨o', p, gv, e1, m', e2⟩ := ih .done { s with
      party := update s.party j (took (E := Y.scene) r n (v ++ [trueReply Y.scene r h v]) (s.party j))
      given := Y.scene.givenOf r s.values (v ++ [trueReply Y.scene r h v])
        (Y.scene.stepAt r (v ++ [trueReply Y.scene r h v])) ++ s.given } e (fun i hi k => by simpa [k] using all i hi k) t'
      (by simpa using m.took t')
    refine ⟨o', p, gv, by rw [e1]; simp, by simpa using m', fun y => ?_⟩
    rw [e2, List.mem_append, e]
    cases q with
    | nil => simp [or_comm]
    | cons live' _ =>
      have := givenOf_live (E := Y.scene) (r := r) (st := s) (v := v ++ [trueReply Y.scene r h v]) live'
      rw [e] at this
      simp [this]
end ExactSeeds.SlotRuns.Proof.Trial
