import Refine.Frazil.Proof.Chained.Counts
import Refine.Frazil.Proof.Joined.Engine
import Refine.Frazil.Proof.Joined.Flows
import Refine.Frazil.Proof.Joined.Key.Makes
import Refine.Frazil.Proof.Joined.Plan
/-! # Runs stay on the plans of the scripts -/
noncomputable section
namespace Refine.Frazil.Joined
open Rust hiding words
open Aeneas Aeneas.Std Aeneas.Std.WP frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.keys (Keys)
open Refine.Frazil.Batch hiding node
variable [X : frazil.Ext]

omit X in
theorem gifts_plan (l : List (Wire × List ℕ)) : ∀ r : Run, (l.foldl give r).plan = r.plan := by
  induction l with
  | nil => intro r; rfl
  | cons a l ih => intro r; exact (ih _).trans rfl
omit X in
theorem gifts_firm (l : List (Wire × List ℕ)) : ∀ r : Run, (l.foldl give r).firm = r.firm := by
  induction l with
  | nil => intro r; rfl
  | cons a l ih => intro r; exact (ih _).trans rfl

theorem on_plan (E : Engine) (aes) (A : Real X aes) (Al : Aligns X.toSeedEngine) (sh k B) (hs : ShareOn Eleven sh) (hk : Either k) (on : MadeOn sh k)
    (h : Reaches aes sh k B) : ∃ body x w, asked sh.group.profile body = .ok x ∧ batch.Layout.new x.1 k.terms B.order w = .ok (.Ok (B.layout, B.run.plan)) := by
  induction h with
  | start s q held o w B out e =>
    rw [Batch.Proof.starts_holds A.words _ _ _ _ _ _ _ hs.group.row] at e
    split at e
    · cases ok_inj e
    rename_i ea
    obtain ⟨⟨L, G⟩ | _, e0, e⟩ := Tables.Proof.bind_inv e
    · dsimp only at e
      split at e
      · obtain ⟨⟨r, m⟩ | _, e1, e⟩ := Tables.Proof.bind_inv e
        · cases ok_inj e
          have := ((Chained.counts_holds k _).1 s q G r _ e1).1
          exact ⟨_, _, w.1, ea, by simpa [this] using e0⟩
        · cases ok_inj e
      · cases ok_inj e
    · cases ok_inj e
  | step B b out B' h wet e ih =>
    obtain ⟨body, y, w, ea, ih⟩ := ih
    obtain ⟨x, i⟩ := reaches_inv E A Al hs hk on (laysOut E) h
    obtain ⟨a, r, e', t⟩ := i.take E A Al hs hk on b wet.1
    have S := Batch.Proof.steps_holds aes A sh k B b a r (loosened hs) hk.seeded' on.1 i.lays.fits.2.1 e' fun _ => i.same_me on e'
    have same := (((Chained.counts_holds k b).2 B.run i.runs.seals.1).1 a r e').1.1
    obtain ⟨⟨⟩⟩ | _ := a
    swap
    · cases ok_inj (e.symm.trans S)
    obtain ⟨x', h', R', e1, e2, e3, T, D, g⟩ := t rfl
    have l : Lays _ B.order B.layout x'.plan := e1 ▸ i.lays
    obtain ⟨d, hd, D', S⟩ := S (R'.fixed.1 ▸ l.laid) T D (grown_le g l.laid.shaped hs.group.row)
    split at S
    · cases ok_inj (e.symm.trans S)
    rename_i no
    rw [e] at S
    have S' : (Run.send (worked sh B d r).run k >>= fun x => Result.ok (x.1, ({ worked sh B d r with run := x.2 } : batch.Batch))) = .ok (.Ok out, B') := S.symm
    obtain ⟨⟨a, r'⟩, hsend, S''⟩ := Tables.Proof.bind_inv S'
    cases ok_inj S''
    have s3 : (worked sh B d r).run.plan = r.plan := by simp only [worked, if_neg no]; exact gifts_plan _ _
    have s4 : (worked sh B d r).run.firm = none := by simp only [worked, if_neg no]; exact (gifts_firm _ _).trans T.loose
    have s2 := (((Chained.counts_holds k b).2 _ s4).2.1 _ _ hsend).1.1
    refine ⟨body, y, w, ea, ?_⟩
    show batch.Layout.new _ _ B.order w = .ok (.Ok (B.layout, r'.plan))
    rw [s2, s3, same]; exact ih

theorem key_plan (E : Engine) (aes) (A : Real X aes) (Al : Aligns X.toSeedEngine) (k K) (hk : Either k) (h : Makes aes k K) :
    (∀ y ∈ K.waiting, Keygen.plannedOn K.profile k.terms = .ok (.Ok (y.2, K.layout))) ∧
    ∀ r ∈ K.run, Keygen.plannedOn K.profile k.terms = .ok (.Ok (r.plan, K.layout)) := by
  induction h with
  | new p kems fresh K out cv e =>
    obtain ⟨a, e', t⟩ := Key.new_opens E larger A hk p fresh cv
    obtain ⟨-, rfl, s, G, wt, rn, ex⟩ := t K out (ok_inj (e'.symm.trans (Keygen.Proof.started_of_new e)))
    exact ⟨fun y hy => by rw [wt] at hy; cases hy; exact ex, fun r hr => by rw [rn] at hr; cases hr⟩
  | firm fresh K out e =>
    obtain ⟨a, e', t⟩ := Key.firm_opens E larger A hk fresh
    obtain ⟨-, -, s, G, wt, rn, ex⟩ := t K out (ok_inj (e'.symm.trans e))
    exact ⟨fun y hy => by rw [wt] at hy; cases hy; exact ex, fun r hr => by rw [rn] at hr; cases hr⟩
  | sealed p k₀ kems fresh K out cv h₀ e =>
    obtain ⟨a, k', e', -, t⟩ := Key.sealed_opens E larger A h₀ p fresh (Keygen.Proof.listed_of_sealed e) cv
    cases ok_inj (e'.symm.trans e)
    obtain ⟨-, rfl, s, G, wt, rn, ex⟩ := t K out rfl
    exact ⟨fun y hy => by rw [wt] at hy; cases hy; exact ex, fun r hr => by rw [rn] at hr; cases hr⟩
  | step K b a K' h wet e ih =>
    have i := Key.makes_inv E A Al hk h
    have sp := (Keygen.Proof.stepping A K k b ⟨i.fixed.1.1.toLoose, i.fixed.1.2⟩ (on := none) (.inr ⟨rfl, hk⟩) hk.seeded').2 i.fixed.2.1 i.fixed.2.2
    have gone {er} (t : keygen.Keygen.step K k b ⦃ r K' => r = .Err er ∧ K' = Keygen.ended K ⦄) :
        (∀ y ∈ K'.waiting, Keygen.plannedOn K'.profile k.terms = .ok (.Ok (y.2, K'.layout))) ∧
        ∀ r ∈ K'.run, Keygen.plannedOn K'.profile k.terms = .ok (.Ok (r.plan, K'.layout)) := by
      obtain ⟨⟨x, y⟩, ex, -, ey⟩ := spec_imp_exists t
      cases ok_inj (ex.symm.trans e)
      subst ey
      exact ⟨fun _ a => (Option.not_mem_none _ a).elim, fun _ a => (Option.not_mem_none _ a).elim⟩
    rcases hw : K.waiting with _ | ⟨s, G⟩
    · have sp := sp.2 hw
      rcases hr : K.run with _ | r₀
      · exact gone (sp.1 hr)
      obtain ⟨x, o⟩ := i.run r₀ hr
      obtain ⟨a', r, et, u⟩ := o.take E larger A Al hk b ((wet r₀ hr).1 x o.reached o.runs)
      have sp := sp.2 r₀ a' r hr et
      obtain ⟨⟨⟩⟩ | _ := a'
      swap
      · exact gone sp
      obtain ⟨-, sv, σ, hh, bf⟩ : True ∧ _ := ⟨trivial, (((Key.makesOn E larger) aes A Al).2.1 k hk).2 K b h |>.2.1 r₀ hr r wet et⟩
      have sp := sp.2 σ hh bf sv
      rcases eb : Keygen.between σ K.profile K.layout r hh with er | ⟨h', r'⟩
      · rw [eb] at sp; exact gone sp
      rw [eb] at sp
      obtain ⟨y, hy, Ry, -⟩ := (((Key.makes_follows E A Al hk h).2.2 r₀ hr).2 b r wet et).2 σ hh _ bf eb
      obtain ⟨a2, r2, _, _, c1, -⟩ := run_send E A.words A.cipher Al hy Ry hk ((wet r₀ hr).2 r σ hh _ y et bf eb hy Ry)
      have sp := sp a2 r2 c1
      obtain out | _ := a2
      swap
      · exact gone sp
      obtain ⟨⟨x, y⟩, ex, -, w, ey, -⟩ := spec_imp_exists sp
      cases ok_inj (ex.symm.trans e)
      subst ey
      refine ⟨fun y hy => (Option.not_mem_none _ (hw ▸ (show y ∈ K.waiting from hy))).elim, ?_⟩
      rintro _ ⟨⟩
      have s1 := (((Chained.counts_holds k b).2 r₀ o.runs.seals.1).1 _ _ et).1.1
      have s2 := (((Chained.counts_holds k b).2 _ Ry.seals.1).2.1 _ _ c1).1.1
      have s3 : r'.plan = r.plan := by
        have gp (l : List (Wire × seed_engine.store.Data)) : ∀ r : Run, (l.foldl Keygen.give r).plan = r.plan := by
          induction l with
          | nil => intro r; rfl
          | cons a l ih => intro r; exact (ih _).trans rfl
        unfold Keygen.between at eb
        rcases ev : Keygen.values σ K.profile K.layout r hh r.done.val with _ | x
        · simp only [ev] at eb; cases eb
        · simp only [ev] at eb; cases eb; exact gp _ _
      show Keygen.plannedOn K.profile k.terms = .ok (.Ok (r2.plan, K.layout))
      rw [s2, s3, s1]; exact ih.2 r₀ hr
    · have sp := sp.1 s G hw
      rcases eq : Keygen.requestOf (bytes b.val) with er | q
      · rw [eq] at sp; exact gone sp
      rw [eq] at sp
      have fq : q.body.val = [] := by
        unfold Keygen.requestOf at eq
        split at eq
        · split at eq
          · cases eq; assumption
          · cases eq
        · cases eq
      obtain ⟨z, ez, -⟩ := spec_imp_exists (E.joins A.words k s q (alloc.vec.Vec.new U8).deref G hk (i.waiting _ hw).1 (by simp [fq]))
      have sp := sp _ z (by simp) ez
      obtain ⟨r, out⟩ | _ := z
      swap
      · exact gone sp
      obtain ⟨⟨x, y⟩, ex, -, ey⟩ := spec_imp_exists sp
      cases ok_inj (ex.symm.trans e)
      subst ey
      refine ⟨fun _ a => (Option.not_mem_none _ a).elim, ?_⟩
      rintro _ ⟨⟩
      have := ((Chained.counts_holds k _).1 s q G r _ ez).1
      show Keygen.plannedOn K.profile k.terms = .ok (.Ok (r.plan, K.layout))
      rw [this]; exact ih.1 _ hw

end Refine.Frazil.Joined
