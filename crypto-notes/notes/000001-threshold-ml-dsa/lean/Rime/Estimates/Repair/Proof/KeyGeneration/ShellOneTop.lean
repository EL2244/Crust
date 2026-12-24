import Rime.Estimates.Repair.Proof.KeyGeneration.ShellCalmUp
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneStar
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' : Kept T} {t : Right T} {m : ℕ} {i : Party G} {q : Past G} {p : Description G} {e : Party G → FirstEntry}
theorem tie_one (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) {σ rs x} (al : alive S.1 m = some (.one σ rs x)) (y : Reply G) :
    ∃ o S', fixed g (left (.step m y) S) = .pure (o, S') ∧
      (Ext S S' → Tie g C' ld r (o, S') (Hop.eval g (right C' ld r (.step m y) t))) := by
  obtain ⟨⟨i, o⟩, hm, h2⟩ := Option.bind_eq_some_iff.1 al
  cases (h2 : o = some _)
  obtain ⟨q, k, qi⟩ := hI.record hm
  obtain ⟨hi, p, hp, -⟩ := hI.past m q k
  rw [qi] at hi
  obtain ⟨s, c⟩ : q.steps = [] ∧ Run.one σ rs x = .one q.sigma q.rs q.one := by
    rcases (hI.chain hp k).alive al with a | ⟨-, _, _, -, a⟩ | ⟨-, _, _, _, _, -, a⟩ | ⟨-, _, _, _, _, _, _, -, a⟩ <;> first | exact a | cases a
  cases c
  have up : t.1.insts[m]? = some (i, some (.one 0 0 q.one)) := hC.insts m i _ hm
  have up' := hC.params.trans hp
  have past (o : ¬ OnRun t.1 m) : m ∉ t.2.past := fun n => ((hC.past m n).resolve_left o) _ al
  have onr (c : ¬ (t.1.run.filter fun R => R.ms i = m).isSome) : ¬ OnRun t.1 m := fun ⟨R, hR, j, hj, e⟩ => by
    obtain ⟨_, _, -, st⟩ := hC.run R hR
    have := st.seat j hj; rw [e, k] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    have ij : i = j := qi.symm.trans this.1; subst ij
    exact c (by rw [Option.mem_def.1 hR]; simp [e])
  have norun (hR : t.1.run = none) : ¬ OnRun t.1 m := fun ⟨R, h, _⟩ => by cases hR.symm.trans h
  have kem : t.2.kem m = none := hC.kem m _ al
  have op : On.Open t.2 := ⟨hC.lost, hC.won⟩
  have has : On.Has g t.2 m q.sigma q.rs := show Made g t.2 m _ _ by simpa [sigmaOf, rsOf, k] using made_of hI hC k
  have dead {S'} (v : Moved S S' m i q none []) (ex : Ext S S')
      (c : (t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m) : Dead g r S' := by
    by_contra nd
    obtain ⟨lt, a⟩ := needed hI hC k qi hi c
    obtain ⟨F, ms, gid, D, G'⟩ := good f nd lt
    have z := a F ms gid (ext_trans ex G'.ext) G'.inv G'.fine lt G'.cert
    have := (whole_at G'.ext G'.whole hi (z ▸ v.here)).1 (z ▸ v.alive)
    simp [s] at this
  have coin (c : t.1.mine ≠ some m) (V : Dig) : run g C' ld (if t.1.mine = some m then Keygen.found i m t.1 V (fun _ => q.one) else
      (·, t.1.run) <$> text i m (H (.dealDraw 0 .coin))).run { t.2 with kem := update t.2.kem m (some V) } =
      (some (at' g (.dealDraw q.rs .coin), t.1.run), { t.2 with kem := update t.2.kem m (some V) }) := by
    rw [if_neg c, run_wmap, wr_run (text_coin (b := { t.2 with kem := update t.2.kem m (some V) }) op has (hC.mine.2 ▸ c) 0)]; rfl
  by_cases n : ∀ e, y ≠ .one e
  · obtain ⟨S', a, v⟩ := left_wrong (g := g) hC.fresh hp hm k n
    refine ⟨_, S', a, fun ex => ?_⟩
    by_cases c : (t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m
    · exact .inl (dead v ex c)
    · rw [right_step up' up (run_wrong n c)]
      exact .inr (.inr ⟨rfl, corr_off f hC ex v qi c (past (onr fun x => c (.inl x))) (fun _ _ => rfl) nofun⟩)
  obtain ⟨e, rfl⟩ : ∃ e, y = .one e := by simpa using n
  have off (c : ¬ ((t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m)) : ∀ R ∈ t.1.run.filter fun R => R.ms i = m, R.e₁ = e :=
    fun R a => (c (.inl (by rw [a]; rfl))).elim
  have coin' (c : t.1.mine ≠ some m) (V : Dig) : run g C' ld (if t.1.mine = some m then Keygen.found i m t.1 V e else
      (·, t.1.run) <$> text i m (H (.dealDraw 0 .coin))).run { t.2 with kem := update t.2.kem m (some V) } = _ :=
    (congrArg (run g C' ld · _) (by rw [if_neg c, if_neg c])).trans (coin c V)
  rcases left_one hI hi hC.fresh hp hm k e with ⟨S', a, v, z⟩ | ⟨S', sg, a, ts, z, v⟩
  · refine ⟨_, S', a, fun ex => ?_⟩
    by_cases c : (t.1.run.filter fun R => R.ms i = m).isSome ∨ t.1.mine = some m
    · exact .inl (dead v ex c)
    by_cases ts : Test₁ (reads g i) p i q.one e
    · have := run_replyOne op has kem ts (coin' (not_or.1 c).2 _) op has
      simp only [show sigOf _ _ _ _ _ = _ from z ts] at this
      rw [right_step up' up (run_step (off c) this (.inr c))]
      exact .inr (.inr ⟨rfl, corr_off f hC ex v qi c (past (onr fun x => c (.inl x))) (fun n k => update_of_ne k ..) nofun⟩)
    · rw [right_step up' up (run_step (off c) (run_fails ts) (.inr c))]
      exact .inr (.inr ⟨rfl, corr_off f hC ex v qi c (past (onr fun x => c (.inl x))) (fun _ _ => rfl) nofun⟩)
  refine ⟨_, S', a, fun ex => ?_⟩
  by_cases nd : Dead g r S'
  · exact .inl nd
  refine .inr (.inr ?_)
  by_cases mine : t.1.mine = some m
  · have hR : t.1.run = none := by
      cases hR : t.1.run with
      | none => rfl
      | some R =>
        obtain ⟨_, _, -, st⟩ := hC.run R hR
        have := st.tossed
        rw [st.one' _ f.honest (by rw [Option.some.inj (st.mine.symm.trans mine)]; simp [nth, steps, k, s])] at this; cases this
    have toss := (((hC.plain hR).2 m mine).1 (by simp [nth, steps, k, s])).1
    have gd : ∀ R ∈ t.1.run.filter fun R => R.ms i = m, R.e₁ = e := by rw [hR]; nofun
    by_cases l : ∀ j, Honest j → (j, e j) ∈ t.1.firsts
    · obtain ⟨R, b', h1, h2, h3, h4, h5⟩ := tie_star f hI hC ex nd hp v s qi ts.1.1.symm hR mine (past (norun hR)) toss l
      have := run_replyOne (u := t.1) op has kem ts ((congrArg (run g C' ld · _) (by rw [if_pos mine])).trans h1) h2 h3
      simp only [show sigOf _ _ _ _ _ = _ from z, Option.map_some, if_pos h4] at this
      rw [right_step up' up (run_step gd this (.inl rfl))]
      exact ⟨rfl, h5⟩
    · have := run_replyOne (u := t.1) op has kem ts ((congrArg (run g C' ld · _) (by rw [if_pos mine])).trans (found_watch (C' := C') (ld := ld)
        (i := i) (V := view₁ (reads g i) p e) (b := { t.2 with kem := update t.2.kem m (some (view₁ (reads g i) p e)) }) op has toss
        (hC.mine.2.trans mine) l)) op has
      simp only [show sigOf _ _ _ _ _ = _ from z, Option.map_some, Option.map_none] at this
      rw [right_step up' up (run_step gd this (.inl rfl))]
      exact ⟨rfl, corr_watch hC ex v s hR mine l (past (norun hR))⟩
  have := run_replyOne op has kem ts (coin' mine _) op has
  simp only [show sigOf _ _ _ _ _ = _ from z, Option.map_some] at this
  by_cases c : (t.1.run.filter fun R => R.ms i = m).isSome
  · obtain ⟨R, x⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨hR, mi⟩ := Option.filter_eq_some_iff.1 x
    have mi : R.ms i = m := by simpa using mi
    have he : R.e₁ = e := by
      obtain ⟨lt, a⟩ := needed hI hC k qi hi (.inl c)
      obtain ⟨F, ms, gid, D, G'⟩ := good f nd lt
      obtain ⟨_, _, -, st⟩ := hC.run R hR
      have ex' := ext_trans ex G'.ext
      have z := a F ms gid ex' G'.inv G'.fine lt G'.cert
      have := (whole_at G'.ext G'.whole hi (z ▸ v.here)).2.1 _ (by simp only [s]; rfl)
      cases this
      exact (st.began F ms gid ex' G'.inv G'.fine lt G'.cert D G'.whole).symm
    rw [right_step up' up (run_step (fun R' a => by cases x.symm.trans a; exact he) this (.inl rfl))]
    simp only [hR, Option.map_some, if_pos mi]
    exact ⟨rfl, corr_on hC ex hp v s qi hR mi he (.inr ⟨R, hR, i, hi, mi⟩)⟩
  · have c' := not_or.2 ⟨c, mine⟩
    rw [right_step up' up (run_step (off c') this (.inl rfl))]
    have : (t.1.run.map fun R => if R.ms i = m then { R with two := update R.two i (some (secondOf (reads g i) q.sigma q.rs
        (view₁ (reads g i) p e))) } else R) = t.1.run := by
      cases hR : t.1.run with
      | none => rfl
      | some R => rw [hR] at c; exact congrArg some (if_neg (by simpa using c))
    simp only [this, Option.map_some]
    exact ⟨rfl, corr_off f hC ex v qi c' (past (onr c)) (fun n k => update_of_ne k ..) fun _ k => by cases k; exact ⟨_, _, _, _, _, rfl, update_self ..⟩⟩
end Rime.Estimates.Repair.Still.Keygen.Shell.One
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Shared.Games Shared.GamesRime Common
theorem steps_one (k : Keeps) : Steps fun x S _ => ∃ m e a, x = .step m e ∧ alive S.1 m = some a ∧ a matches .one .. := by
  rintro G T C' ld w g r _ S t f - ⟨m, y, a, rfl, al, c⟩ hI hC F F' h
  rcases a with ⟨σ, rs, x⟩ | _ | _ | _ <;> first | cases c; done | skip
  obtain ⟨o, S', a, b⟩ := One.tie_one f hI hC al y
  have := (k G T C' ld w g f).2.1 (.step m y) S hI (o, S') (by rw [a]; exact (PMF.mem_support_pure_iff _ _).2 rfl)
  rw [a, fixed_eval g (noDraw_right C' ld r _ t (by simp)), avg_pure, avg_pure]
  exact h _ _ this.1 (b this.2)
end Rime.Estimates.Repair.Still.Keygen.Shell
