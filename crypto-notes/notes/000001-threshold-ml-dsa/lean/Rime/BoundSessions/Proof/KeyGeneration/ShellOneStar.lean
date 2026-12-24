import Rime.BoundSessions.Proof.KeyGeneration.ShellOneCorr
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (On.Open)
end Rime.BoundSessions.Keygen.Shell
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open)
end Rime.BoundSessions.Keygen.Shell.On
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' : Kept T} {t : Right T} {m : ℕ} {i : Party G} {q : Past G} {p : Description G} {e : Party G → FirstEntry}
theorem listed (hC : Corr g C' ld r S t) (k : S.1.2.past[m]? = some q) (qi : q.i = i) (o : q.one = e i) {j} (l : (j, e j) ∈ t.1.firsts) :
    ∃ q' : Past G, S.1.2.past[msOf t.1 i m e j]? = some q' ∧ q'.i = j ∧ q'.one = e j := by
  unfold msOf; split_ifs with n
  · subst n; exact ⟨q, k, qi, o⟩
  · have := List.getElem?_idxOf l
    rw [hC.firsts, List.getElem?_map, ← hC.firsts] at this
    obtain ⟨q', a, b⟩ := Option.map_eq_some_iff.1 this
    exact ⟨q', a, congrArg Prod.fst b, congrArg Prod.snd b⟩
theorem inst_at (hI : Inv g S) (hC : Corr g C' ld r S t) {n q' a} (k : S.1.2.past[n]? = some q') (al : alive S.1 n = some a) :
    S.1.1.runs[n]? = some (q'.i, some a) ∧ ∃ x y, t.1.insts[n]? = some (q'.i, some (blank x y a)) := by
  obtain ⟨⟨j, o⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 al
  cases (h2 : o = some a)
  obtain ⟨q'', a', b⟩ := hI.record h1
  cases k.symm.trans a'; subst b
  exact ⟨h1, _, _, hC.insts n _ _ h1⟩
theorem tie_star (f : Fit T C' ld w) (hI : Inv g S) (hC : Corr g C' ld r S t) (ex : Ext S S') (nd : ¬ Dead g r S') (hp : S.1.1.description = some p)
    {y} (v : Moved S S' m i q (some (.two q.sigma q.rs (view₁ (reads g i) p e) e y)) [(.one q.sigma q.rs q.one, .one e, .two y, 0)])
    (s : q.steps = []) (qi : q.i = i) (o : q.one = e i) (hR : t.1.run = none) (mine : t.1.mine = some m) (past : m ∉ t.2.past)
    (toss : t.2.toss = none) (l : ∀ j, Honest j → (j, e j) ∈ t.1.firsts) : let V := view₁ (reads g i) p e
    ∃ R b', run g C' ld (Keygen.found i m t.1 V e).run { t.2 with kem := update t.2.kem m (some V) } = (some (at' g (.dealDraw q.rs .coin), some R), b') ∧
      On.Open b' ∧ On.Has g b' m q.sigma q.rs ∧ R.ms i = m ∧
      Corr g C' ld r S' (after t m i (some (.two 0 0 V e y)) (some { R with two := update R.two i (some y.1) }) b') := by
  intro V
  have mo := hC.mine.1.symm.trans mine
  have hi : i = G.W.h := qi ▸ mine_party mo v.old
  have mi : msOf t.1 i m e i = m := if_pos rfl
  have fix (F ms gid D) (a : Ext S' F) (b : Fine r F) (c : Cert r F.1 ms gid) (d : Whole F.1 ms D) :
      D.e₁ = e ∧ ∀ j, Honest j → ms j = msOf t.1 i m e j := by
    have k : ms G.W.h = m := Option.some.inj (c.1.symm.trans (mine_ext (ext_trans ex a) mo))
    have x : D.e₁ = e := by
      have := (whole_at a d f.honest (k ▸ v.here)).2.1 _ (by simp only [s]; rfl); cases this; rfl
    refine ⟨x, fun j hj => ?_⟩
    obtain ⟨q', h1, -, h3⟩ := listed hC v.old qi o (l j hj)
    exact whole_is (ext_trans ex a) (fine_cert b (mine_lt hI mo)).1 d hj h1 (x ▸ h3)
  obtain ⟨F, ms, gid, D, G'⟩ := good f nd (mine_lt hI mo)
  obtain ⟨he, hms⟩ := fix F ms gid D G'.ext G'.fine G'.cert G'.whole
  have st (j) (hj : Honest j) : ∃ q' : Past G, S.1.2.past[msOf t.1 i m e j]? = some q' ∧ q'.i = j ∧ q'.one = e j ∧
      ((q'.steps = [] ∧ alive S.1 (msOf t.1 i m e j) = some (.one q'.sigma q'.rs q'.one)) ∨
      (q'.steps.length = 1 ∧ ∃ s₂, At₁ g S p q' e s₂ ∧ alive S.1 (msOf t.1 i m e j) = some (inst₂ g p q' e s₂))) := by
    obtain ⟨q', h1, h2, h3⟩ := listed hC v.old qi o (l j hj)
    have := early f hI hC ex G' v.old s (by rw [he, ← hi]; exact o) hp hj (hms j hj ▸ h1)
    rw [he, hms j hj] at this; exact ⟨q', h1, h2, h3, this⟩
  have ne (j) (hj : Honest j) (n : j ≠ i) : msOf t.1 i m e j ≠ m := fun k => by
    obtain ⟨q', h1, h2, -⟩ := st j hj; rw [k, v.old] at h1; cases h1; exact n (h2.symm.trans qi)
  have has : On.Has g t.2 m q.sigma q.rs := show Made g t.2 m _ _ by simpa [sigmaOf, rsOf, v.old] using made_of hI hC v.old
  have rq : rsOf S.1 m = q.rs := by simp [rsOf, v.old]
  refine ⟨runOf t.1 (msOf t.1 i m e) e, _, found_star (b := { t.2 with kem := update t.2.kem m (some V) }) ⟨hC.lost, hC.won⟩ has toss
    (hC.mine.2.trans mine) l (fun j hj n => ?_) ⟨(hC.plain hR).1.star, by rw [← hi, mi]; exact hC.mine.2.trans mine, fun j hj => ?_⟩
    (sf := fun j => sigmaOf S.1 (msOf t.1 i m e j)) (rf := fun j => rsOf S.1 (msOf t.1 i m e j)) fun j hj n => ?_,
    ⟨hC.lost, hC.won⟩, has, mi, ?_⟩
  · obtain ⟨q', h1, rfl, -, ⟨-, a⟩ | ⟨-, s₂, -, a⟩⟩ := st j hj <;> obtain ⟨-, x, y, b⟩ := inst_at hI hC h1 a
    exacts [⟨_, b, trivial⟩, ⟨_, b, rfl⟩]
  · obtain ⟨q', h1, h2, -, a⟩ := st j hj
    obtain ⟨x, pid, b, -⟩ := hC.made _ q' h1
    refine ⟨fun k => ?_, by rw [show _ = some (q'.i, x) from b, ← h2]; rfl⟩
    rcases a with ⟨-, a⟩ | ⟨-, s₂, -, a⟩ <;> exact hC.past _ k _ a
  · obtain ⟨q', h1, -⟩ := st j hj
    exact ⟨made_of hI hC h1, ne j hj n⟩
  have pid : t.2.pid = some (at' g (.description p)) := by rw [hC.pid, if_neg (by intro n; simpa [n] using v.old), hp]; rfl
  refine corr_move hC ex v rfl rfl rfl (fun n j x k a => ?_) (fun n k => update_of_ne k ..)
    (fun _ k => by cases k; exact ⟨_, _, _, _, _, rfl, update_self ..⟩) past (List.Subset.refl _)
    (fun R' a => by cases hR.symm.trans a) (fun R' a => ?_) nofun fun n => by cases mine.symm.trans n
  · by_cases u : ∃ j, Honest j ∧ msOf t.1 i m e j = n
    · obtain ⟨j', hj, rfl⟩ := u
      have : alive S.1 (msOf t.1 i m e j') = some x := by rw [alive, a]; rfl
      obtain ⟨q', -, -, -, ⟨-, b⟩ | ⟨-, s₂, -, b⟩⟩ := st j' hj <;> cases this.symm.trans b <;> rfl
    · have u' : ∀ j, Honest j → msOf t.1 i m e j ≠ n := by simpa using u
      cases x <;> simp +contextual [blank, OnRun, after, hR, runOf, u']
  cases a
  refine ⟨_, V, pid, star_new v s rfl hi mi (hC.plain hR).1 mine (by rw [eval_view]; rfl) rfl (by rw [rq])
    (fun F ms gid a b c _ k => ⟨?_, fun D x => (fix F ms gid D a c k x).1⟩) (fun j hj => ?_) fun j hj n => ⟨ne j hj n, ?_⟩⟩
  · obtain ⟨D, -, x⟩ := whole_of f b c.1 k; exact (fix F ms gid D a c k x).2
  · obtain ⟨q', h1, h2, h3, -⟩ := st j hj; rw [h1, ← h3, ← h2]; rfl
  · obtain ⟨q', h1, rfl, -, ⟨c, a⟩ | ⟨c, s₂, d, a⟩⟩ := st j hj <;> obtain ⟨-, x, y, b⟩ := inst_at hI hC h1 a <;>
      simp only [nth, steps, h1, Option.map_some, Option.getD_some, runOf, b, a]
    · simp [c, blank]
    · refine ⟨rfl, fun k => List.getElem?_eq_none (by omega), fun k => (by cases d.nth.symm.trans k), fun _ _ _ _ k => ?_⟩
      cases d.nth.symm.trans k
      exact ⟨rfl, rfl, hC.kem _ _ a⟩
end Rime.BoundSessions.Keygen.Shell.One
