import MoulinHelped.Proof.Findings.FamilyRest
import MoulinHelped.Proof.Findings.FreshEnd
import MoulinHelped.Proof.Findings.Rare
open Common.Hop Shared.Gauss MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem totalsOf_congr {t : Task G} (hn : t.receivers = ∅) {o o' : Party G → PartyState G} (e : ∀ j ∈ t.parties \ G.corrupt, o j = o' j) :
    totalsOf t o = totalsOf t o' := by
  funext b n
  unfold totalsOf
  split_ifs
  · exact congrArg (fun v : Vals => (v n).1) (through_congr (fun j hj => by rw [e j (core_plain hn hj).2]) 0)
  · have (x : ℕ) : through G.point (core t b) (pointsOf t o b) x = through G.point (core t b) (pointsOf t o' b) x :=
      through_congr (fun j hj => by rw [pointsOf, pointsOf, e j (core_mem hj).2]) x
    simp only [values]
    split_ifs with hb
    · subst hb; rw [this]
    · cases (Bool.not_eq_true b ▸ hb : b = false); rw [this]

def fixedCrew (w : World G) (t : Task G) (c : Party G → ℕ) (v : View G) : SessionView G := ⟨t, Task.plan t, fun j =>
  (w.runs[c j]?).elim (⟨fun _ => none, 0, ∅⟩, 0) fun a => ({ a.own.1 with received := (v.priv j).received }, a.own.2)⟩
theorem fixedTotals_bump {w : World G} {t : Task G} (hn : t.receivers = ∅) {c : Party G → ℕ} {v : View G} {I : SessionId G} {T : Table G}
    (hT : w.tables.lookup I = some T) (hrun : ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ w.runs[c j]?, a.party = j ∧ a.transcript.sid = some I) (D : Table G) :
    fixedTotals (w.bump I D) t c v = totalsOf t ((fixedCrew w t c v).holds (T + D)) := by
  refine totalsOf_congr hn fun j hj => ?_
  obtain ⟨a, ha, hseat, hrid⟩ := hrun j hj
  have ha' : w.runs[c j]? = some a := ha
  have hr : (w.bump I D).runs[c j]? = some a := ha'
  have hl : (w.bump I D).tables.lookup I = some (T + D) := lookup_bump _ I _ T hT
  simp only [fixedOwn, hr, Option.elim, World.own, hrid, Option.bind_some, hl, Option.getD_some, SessionView.holds, fixedCrew, ha', hseat]
theorem fixedCrew_keyed {w : World G} {t : Task G} {c : Party G → ℕ} {v : View G}
    (hkey : ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ w.runs[c j]?, ∀ i ∈ t.parties \ G.corrupt, i ≠ j → a.own.1.named i = none) :
    (fixedCrew w t c v).Keyed t.parties t.parties := by
  intro i hi j hj hij
  simp only [fixedCrew]
  constructor
  · rcases e : w.runs[c i]? with _ | a
    · simp
    · exact hkey i hi a e j hj (Ne.symm hij)
  · rcases e : w.runs[c j]? with _ | a
    · simp
    · exact hkey j hj a e i hi hij

theorem reaches_supp {g : Oracles} {α : Type} : ∀ (P : Prog (Move G) Move.Reply α) (z : St (later G g)),
    ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, Reaches g z r.2 := by
  intro P
  induction P with
  | ret a => intro z r hr; rw [lawWith, PMF.support_pure] at hr; subst hr; exact .refl
  | draw p k ih =>
    intro z r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b z r hr
  | ask x k ih =>
    intro z r hr
    rw [lawWith] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact Relation.ReflTransGen.head ⟨x, y.1, hy⟩ (ih y.1 y.2 r hr)

theorem key_of_sane {w : World G} (hw : w.Sane Task.plan) {t : Task G} (hb : t.Batch) {c : Party G → ℕ} :
    ∀ j ∈ t.parties \ G.corrupt, ∀ a ∈ w.runs[c j]?, a.transcript.task = t → ∀ i ∈ t.parties \ G.corrupt, i ≠ j → a.own.1.named i = none := by
  intro j _ a ha htk i hi _
  have hf := hw.runs (c j) a ha
  by_contra hne
  obtain ⟨-, S, key, K, rfl⟩ := hb
  rcases hf.early.2.2.2 i (Finset.mem_sdiff.1 hi).2 hne with h | h | h <;> simp_all [Task.receivers]

theorem table_of_rid {w : World G} (hw : w.Sane Task.plan) {c' : ℕ} {a : PrepRun G} (ha : w.runs[c']? = some a) {I : SessionId G}
    (hrid : a.transcript.sid = some I) : (w.tables.lookup I).isSome := by
  have hne : a.transcript.past ≠ [] := by intro e; simp [Transcript.sid, e] at hrid
  have hidx := ((hw.runs c' a ha).mate hne).2
  rw [World.index, hrid, Option.bind_some] at hidx
  have hm : I ∈ w.tables.reverse.map (·.1) := by
    by_contra hn
    rw [List.idxOf?_eq_none_iff.2 hn] at hidx
    exact absurd hidx (by simp)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
  rw [List.mem_reverse] at hy
  exact lookup_some_of_mem hy

theorem val_mono_supp' {g : Oracles} {α : Type} {fin fin' : α → St (later G g) → ℝ≥0∞} (P : Prog (Move G) Move.Reply α)
    (z : St (later G g)) (h : ∀ r ∈ (lawWith (step Task.plan (realMode G g)) P z).support, fin r.1 r.2 ≤ fin' r.1 r.2) :
    Hop.val (step Task.plan (realMode G g)) fin P z ≤ Hop.val (step Task.plan (realMode G g)) fin' P z := by
  unfold Hop.val
  exact avg_mono_supp _ h

def RunsOf {g} (t : Task G) (c : Party G → ℕ) (z : St (later G g)) : Prop :=
  z.1.Sane Task.plan ∧ ∀ j ∈ t.parties \ G.corrupt, ∃ a ∈ z.1.runs[c j]?, a.party = j ∧ a.transcript.task = t

theorem runsOf_steady {g : Oracles} (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (keeps : Keeps) (t : Task G)
    (c : Party G → ℕ) : Steady (realMode G g) (RunsOf (g := g) t c) := by
  intro x z hz r hr
  have hm := (keeps G Task.plan hG hρ).2.2 _ _ x z r hr
  refine ⟨(keeps G Task.plan hG hρ).2.1 x z.1 (r.1, r.2.1) hz.1 hm, fun j hj => ?_⟩
  obtain ⟨a, ha, hs, ht⟩ := hz.2 j hj
  obtain ⟨b, hb, hbs, hbt, -⟩ := (grows_move hG hρ hz.1 hm).runs (c j) a ha
  exact ⟨b, hb, hbs.trans hs, hbt.trans ht⟩

theorem shiftBound_of (keeps : Keeps) (planned : Planned) : ShiftBound := by
  intro G g B S i key K m b z F _ _ D bad R hG hz ht hD hR
  have hρ := planned G hG
  set t := batchTask S key K with ht_def
  have hn : t.receivers = ∅ := rfl
  obtain ⟨K0, hK0, hK1⟩ := member_three S.toFinset key K i
  unfold fixedMean
  rw [show (batchTask S key K).plan.party (batchTask S key K) i = .send {} K0 from hK0]
  simp only [earlyTo, RoundLog.bound, RoundLog.further, show ({} : RoundLog G).rounds.length = 0 from rfl, show ¬ ((0 : ℕ) = 2) by decide,
    show ¬ ((0 : ℕ) = 1) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 6) by decide,
    show ¬ (3 ≤ (0 : ℕ)) by decide, if_false, false_and, and_false, or_self, if_true]
  have hhand : RoundLog.hand (batchTask S key K) ({} : RoundLog G) {} 0 = fun j => move (.start j (batchTask S key K)) :=
    funext fun j => by simp [RoundLog.hand]
  rw [hhand, decide_true]
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
  unfold Hop.val
  refine (avg_mono_supp _ fun r hr => ?_).trans (Tool.Hyb.avg_const _ _).le
  have hz' : z.1.Sane Task.plan := reaches_sane keeps planned hG hz
  have hgv := Wp.sound B (Gives.and (freshFirst_of planned G g S key K m z hG hz ht)
    (startStep G _ (realMode G g) (batchTask S key K) m z hG hρ ⟨ht, S.toFinset, key, K, rfl⟩ hz')) b r hr
  dsimp only at hgv ⊢
  split_ifs with hs
  · show avg (PMF.pure _) _ ≤ _
    rw [avg_pure]
    simp
  · simp only [pure_bind]
    set c : Party G → ℕ := fun j => (r.1.1.1.2.2 j).1 with hc_def
    set v₁ := RoundLog.reply (batchTask S key K) ({} : RoundLog G) r.1.1.1.1 (bodies r.1.1.1.2.1)
      { nonces := fun j => if j ∈ (batchTask S key K).parties \ G.corrupt then Sum.inl (c j) else Sum.inr 0 } 0 with hv₁
    set h₁ := ({} : RoundLog G).push (bodies r.1.1.1.2.1) v₁ with hh₁
    set I := batchRid (batchTask S key K) c with hI
    have hfs := hgv.1 hs
    have htied := hgv.2.2.2 hs h₁ v₁ rfl (reply_formed (h₀ := {}) rfl _ _ _ nofun) (by rw [hv₁, reply_r]; rfl)
    have hz1 : Reaches g (.empty, GameState.init.2, false) r.2 := hz.trans (reaches_supp _ z r hr)
    have hz1s : r.2.1.Sane Task.plan := reaches_sane keeps planned hG hz1
    have hpre : RestPre (batchTask S key K) i (K0 v₁.broadcast v₁.broadcast.list) h₁ v₁ c := by
      refine ⟨rfl, ?_, by rw [hv₁, reply_r]; rfl, by rw [hv₁, reply_r]; rfl, rfl⟩
      rw [show (batchTask S key K).plan.party (batchTask S key K) i = .send {} K0 from hK0,
        show h₁.gots = [(v₁.broadcast, v₁.broadcast.list)] from rfl]
      simp [PartySteps.after]
    have hE := endCnd_of planned G g S i key K _ h₁ v₁ c r.1.1.2 r.2 hG hz1 ht hpre hfs htied
    have hP := preWRest_of keeps planned G g S i key K _ h₁ v₁ c r.1.1.2 r.2 hG hz1 ht hpre hfs
    have hRuns : RunsOf (batchTask S key K) c r.2 := ⟨hz1s, fun j hj => by
      obtain ⟨a, ha, hs', ht', -⟩ := hfs.2.2.1 j hj
      exact ⟨a, ha, hs', ht'⟩⟩
    have hJ := Gives.steady (μ := realMode G g) (p := earlyTo (batchTask S key K) key 2 (K0 v₁.broadcast v₁.broadcast.list) h₁ v₁ c)
      (m := r.1.1.2) (runsOf_steady hG hρ keeps (batchTask S key K) c) hRuns (fun _ _ _ h => h)
    let fin' : ((Finding G ⊕ PreCommit G (PrepResult G) × RoundLog G × View G × (Party G → ℕ)) × CoordRuns G) × B.σ → St (later G g) → ℝ≥0∞ :=
      fun y z' => if ∃ p h v, y.1.1 = Sum.inr (p, h, v, c) ∧ RunsOf (batchTask S key K) c z' ∧
        (∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a ∈ z'.1.runs[c j]?, a.party = j ∧ a.transcript.sid = some I) ∧
        bad (fixedTotals z'.1 (batchTask S key K) c v) then 1 else 0
    show Hop.val (step Task.plan (realMode G g)) (fun (y : ((Finding G ⊕ PreCommit G (PrepResult G) × RoundLog G × View G × (Party G → ℕ)) ×
        CoordRuns G) × B.σ) (z' : St (later G g)) => if ∃ p h v c, y.1.1 = Sum.inr (p, h, v, c) ∧
        bad (fixedTotals z'.1 (batchTask S key K) c v) then (1 : ℝ≥0∞) else 0)
      (runsBeside B (earlyTo (batchTask S key K) key 2 (K0 v₁.broadcast v₁.broadcast.list) h₁ v₁ c) r.1.1.2 r.1.2) r.2 ≤ _
    refine (val_mono_supp' (fin' := fin') _ _ fun r' hr' => ?_).trans ?_
    · have hE' := Wp.sound B hE r.1.2 r' hr'
      have hJ' := Wp.sound B hJ r.1.2 r' hr'
      by_cases h1 : ∃ p h v c', r'.1.1.1 = Sum.inr (p, h, v, c') ∧ bad (fixedTotals r'.2.1 (batchTask S key K) c' v)
      · obtain ⟨p, h, v, c', he, hb⟩ := h1
        obtain ⟨hcc, hcnd⟩ := hE' p h v c' he
        rw [hcc] at he hb
        rw [if_pos ⟨p, h, v, c, he, hb⟩]
        simp only [fin']
        rw [if_pos ⟨p, h, v, he, hJ', hcnd, hb⟩]
      · rw [if_neg h1]
        exact zero_le
    · have hnone : ∀ a (z' : St (later G g)), z'.1.tables.lookup I = none → fin' a z' = 0 := by
        intro a z' hl
        simp only [fin']
        rw [if_neg]
        rintro ⟨p, h, v, -, hRz, hcnd, -⟩
        obtain ⟨j, hj⟩ := honest_nonempty hG ht
        obtain ⟨a', ha', -, hrid⟩ := hcnd j hj
        have := table_of_rid hRz.1 ha' hrid
        rw [hl] at this
        exact absurd this (by simp)
      have hfin : ∀ a (z' : St (later G g)), z'.1.Sane Task.plan → (z'.1.tables.lookup I).isSome →
          ∑ x, fin' a (z'.1.bump I (D x), z'.2) ≤ R := by
        intro a z' hz' hl'
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hl'
        by_cases ha : ∃ p h v, a.1.1 = Sum.inr (p, h, v, c) ∧
            (∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a' ∈ z'.1.runs[c j]?, a'.party = j ∧ a'.transcript.sid = some I) ∧
            ∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∃ a' ∈ z'.1.runs[c j]?, a'.party = j ∧ a'.transcript.task = batchTask S key K
        · obtain ⟨p, h, v, hav, hcnd, htk⟩ := ha
          have hkey : ∀ j ∈ (batchTask S key K).parties \ G.corrupt, ∀ a' ∈ z'.1.runs[c j]?, ∀ i ∈ (batchTask S key K).parties \ G.corrupt,
              i ≠ j → a'.own.1.named i = none := by
            intro j hj a' ha' i hi hij
            obtain ⟨a'', ha'', -, htk'⟩ := htk j hj
            have e : a'' = a' := by rw [Option.mem_def] at ha' ha''; rw [ha''] at ha'; exact Option.some.inj ha'
            subst e
            exact key_of_sane hz' ⟨ht, S.toFinset, key, K, rfl⟩ j hj a'' ha'' htk' i hi hij
          calc ∑ x, fin' a (z'.1.bump I (D x), z'.2)
              ≤ ∑ x, (if bad (totalsOf (batchTask S key K) ((fixedCrew z'.1 (batchTask S key K) c v).holds (T + D x)))
                  then (1 : ℝ≥0∞) else 0) :=
                Finset.sum_le_sum fun x _ => by
                  simp only [fin']
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exfalso
                    obtain ⟨p', h', v', hav', -, -, hbad⟩ := h1
                    rw [hav] at hav'
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at hav'
                    obtain ⟨-, -, hv, -⟩ := hav'
                    subst hv
                    exact h2 (fixedTotals_bump hn hT hcnd (D x) ▸ hbad)
                  · exact zero_le
                  · exact le_rfl
            _ = ((univ.filter fun x : F => bad (totalsOf (batchTask S key K)
                  ((fixedCrew z'.1 (batchTask S key K) c v).holds (T + D x)))).card : ℝ≥0∞) := by rw [Finset.sum_boole]
            _ ≤ R := by exact_mod_cast hR _ (fixedCrew_keyed hkey) T
        · refine (Finset.sum_eq_zero fun x _ => ?_).le.trans zero_le
          simp only [fin']
          rw [if_neg]
          rintro ⟨p, h, v, hav, hRz, hcnd, -⟩
          exact ha ⟨p, h, v, hav, hcnd, hRz.2⟩
      exact pre_draw g hρ keeps hG (I := I) ⟨ht, S.toFinset, key, K, rfl⟩ D hD fin' (R : ℝ≥0∞) hfin hnone _ r.2
        hz1s hfs.1 (PreW.sound g hρ keeps hG B _ r.2 r.1.2 hP)

end MoulinHelped.Find
