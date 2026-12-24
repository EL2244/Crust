import Rime.Estimates.Repair.Proof.KeyGeneration.ShellInvLeft
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellOneFound
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell.One
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen.Shell.Pl
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld : Party G} {r w : ℕ}
  {S S' F : Kept T} {m : ℕ} {i : Party G} {q : Past G} {p : Description G} {σ rs : Dig} {x : FirstEntry}
theorem left_step (f : S.1.2.forged = none) (hp : S.1.1.description = some p) (hm : S.1.1.runs[m]? = some (i, some (.one σ rs x))) (y : Reply G) :
    ∃ L, fixed g (left (.step m y) S) = .pure ((stepped g S.1 m i (.one σ rs x) y (Hop.eval (reads g i) (plan p i (.one σ rs x) y).run)).1,
      (stepped g S.1 m i (.one σ rs x) y (Hop.eval (reads g i) (plan p i (.one σ rs x) y).run)).2, L) := by
  have n : spotted g S.1 (.step m y) = none := by cases y <;> simp only [spotted, brought, hm] <;> rfl
  obtain ⟨a, b, -⟩ := hands_step g hp hm y
  exact ⟨_, by rw [left_hands g (by simp [Call.isOra]) f n, fixed_hands g a, b]⟩
theorem moved_none (f : S.1.2.forged = none) (hm : S.1.1.runs[m]? = some (i, some (.one σ rs x))) (k : S.1.2.past[m]? = some q) (l L) :
    Moved S (({ S.1.1 with runs := S.1.1.runs.set m (i, none) }, { S.1.2 with signed := l }), L) m i q none [] :=
  ⟨k, (List.getElem?_eq_some_iff.1 hm).1, rfl, by simp [show (fun q : Past G => q) = id from rfl], f⟩
theorem left_wrong (f : S.1.2.forged = none) (hp : S.1.1.description = some p) (hm : S.1.1.runs[m]? = some (i, some (.one σ rs x)))
    (k : S.1.2.past[m]? = some q) {y : Reply G} (n : ∀ e, y ≠ .one e) :
    ∃ S', fixed g (left (.step m y) S) = .pure (some (.failed [] 0 []), S') ∧ Moved S S' m i q none [] := by
  obtain ⟨L, a⟩ := left_step (g := g) f hp hm y
  have : Hop.eval (reads g i) (plan (T := T) p i (.one σ rs x) y).run = none := by cases y <;> first | exact (n _ rfl).elim | rfl
  rw [this] at a
  exact ⟨_, a, moved_none f hm k _ L⟩
def sigAt (g : (z : Ora T ⊕ Cell G) → Below T z) (p : Description G) (i : Party G) (σ rs : Dig) (e : Party G → FirstEntry) : Option G.W.identity.Sig :=
  sigOf (reads g i) 0 "round" (flightOf (reads g i) (view₁ (reads g i) p e) i (secondOf (reads g i) σ rs (view₁ (reads g i) p e)))
    (at' g (.draw σ (view₁ (reads g i) p e) .sig))
theorem left_one (hI : Inv g S) (hi : Honest i) (f : S.1.2.forged = none) (hp : S.1.1.description = some p)
    (hm : S.1.1.runs[m]? = some (i, some (.one σ rs x))) (k : S.1.2.past[m]? = some q) (e : Party G → FirstEntry) :
    let V := view₁ (reads g i) p e; let y := secondOf (reads g i) σ rs V
    (∃ S', fixed g (left (.step m (.one e)) S) = .pure (some (.failed [] 0 []), S') ∧ Moved S S' m i q none [] ∧
      (Test₁ (reads g i) p i x e → sigAt g p i σ rs e = none)) ∨
    ∃ S' s, fixed g (left (.step m (.one e)) S) = .pure (some (.two (y, s)), S') ∧ Test₁ (reads g i) p i x e ∧ sigAt g p i σ rs e = some s ∧
      Moved S S' m i q (some (.two σ rs V e (y, s))) [(.one σ rs x, .one e, .two (y, s), 0)] := by
  intro V y
  obtain ⟨L, a⟩ := left_step (g := g) f hp hm (.one e)
  rw [plan_one] at a
  by_cases c : Test₁ (reads g i) p i x e
  swap
  · rw [if_neg c] at a; exact .inl ⟨_, a, moved_none f hm k _ L, fun n => (c n).elim⟩
  rw [if_pos c] at a
  have j : (jobOf g (S.1.1.vk i) i (some (.sign "round" (flightOf (reads g i) V i y) (reads g i (.h (.draw σ V .sig)))
      fun s => (Message.two (y, s), some (Repair.Run.two σ rs V e (y, s)))))).1 =
      (sigAt g p i σ rs e).map fun s => (.two (y, s), some (.two σ rs V e (y, s))) := by
    simp only [jobOf, if_pos hi, hI.vk, sigAt, sigOf, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]
    rfl
  simp only [stepped, Option.map_some] at a
  rw [j] at a
  cases z : sigAt g p i σ rs e <;> rw [z] at a
  · exact .inl ⟨_, a, moved_none f hm k _ L, fun _ => rfl⟩
  · exact .inr ⟨_, _, a, c, rfl, k, (List.getElem?_eq_some_iff.1 hm).1, rfl, rfl, f⟩
theorem star_new {u u' : Up T} {b b' : Box' T} {ms : Party G → ℕ} {e : Party G → FirstEntry} {V : Dig} {y : SecondEntry G × G.W.identity.Sig} {z a c}
    (v : Moved S S' m i q a [(z, .one e, .two y, 0)]) (s : q.steps = []) (al : a.isSome) (hi : i = G.W.h) (mi : ms i = m)
    (pl : Plain b) (mine : u'.mine = some m) (hV : Hop.eval (reads g G.W.h) (view (T := T) (at' g (.description p)) 1 fun j => .one (e j)).run = some V)
    (hb : b' = { b with kem := update b.kem m (some V), star := ms, toss := some (c, V, coinsOf g i fun j => rsOf S.1 (ms j), fun j => (e j).coin) })
    (hc : c = at' g (.dealDraw (rsOf S.1 m) .coin))
    (later : Later g r S' fun F ms' _ => (∀ j, Honest j → ms' j = ms j) ∧ ∀ D, Whole F.1 ms' D → D.e₁ = e)
    (seat : ∀ j, Honest j → S.1.2.past[ms j]?.map (fun q => (q.i, q.one)) = some (j, e j))
    (oth : ∀ j, Honest j → j ≠ i → ms j ≠ m ∧ (alive S.1 (ms j)).isSome ∧ (∀ k, nth S.1 (ms j) (k + 1) = none) ∧
      (nth S.1 (ms j) 0 = none → (runOf u ms e).two j = none) ∧ ∀ y e' x d, nth S.1 (ms j) 0 = some (y, .one e', .two x, d) →
        e' = e ∧ (runOf u ms e).two j = some x.1 ∧ b.kem (ms j) = some V) :
    Star g C' ld r S' { runOf u ms e with two := update (runOf u ms e).two i (some y.1) } u' b' (at' g (.description p)) V := by
  subst hb
  have nt (j) (hj : Honest j) (k) : nth S'.1 (ms j) (k + 1) = none := by
    by_cases n : j = i
    · rw [n, mi, v.nth', s]; rfl
    · rw [v.nth (oth j hj n).1]; exact (oth j hj n).2.2.1 k
  have rs : rsOf S'.1 = rsOf S.1 := funext v.rs
  refine ⟨rfl, mine.trans (congrArg some (hi ▸ mi).symm), fun F a b c d e f k => (later F a b c d e f k).1, fun j a => ?_, hV,
    ⟨_, by rw [rs, ← hi]; exact congrArg (fun c => some (c, _)) (hc.trans (by rw [← mi]; rfl)),
      fun j a n => by rw [rs]; exact coinsOf_eq a (hi ▸ n)⟩, fun j a => ?_, fun j y' e' x' d' a n => ?_, fun j a n => ?_, pl.seen,
    fun _ h => (by cases h),
    fun a y x z ps tr d ha n => (by cases (nt a ha 0).symm.trans n), fun _ => ⟨fun _ => rfl, pl.sent, pl.piece, pl.image⟩,
    fun j => pl.sent j j, by simp [pl.taken], fun a y x z u d ha n => (by cases (nt a ha 1).symm.trans n), fun _ => ⟨nofun, pl.si⟩,
    fun a y x V P z gid ha n => (by cases (nt a ha 2).symm.trans n), fun a _ _ => ⟨rfl, pl.shares a, by simp [pl.closed]⟩,
    fun _ _ c => (by simp [runOf] at c), (by simp [pl.seeds]), nofun,
    ⟨nofun, nofun, nofun, fun _ _ => rfl⟩, by simp [pl.closed], by simp [pl.img], ⟨pl.group, pl.log, pl.links⟩,
    fun F a b c d e f k => (later F a b c d e f k).2, by simp [← hi]⟩
  · have := congrArg (·[ms j]?) (v.map (fun q => (q.i, q.one)) fun _ _ => rfl)
    simp only [List.getElem?_map] at this; exact this ▸ seat j a
  · by_cases n : j = i
    · subst n; exact .inl (by rw [show (runOf u ms e).ms j = m from mi, v.alive]; exact al)
    · exact .inl (by rw [show alive S'.1 ((runOf u ms e).ms j) = _ from v.alive' (oth j a n).1]; exact (oth j a n).2.1)
  · by_cases k : j = i
    · subst k; rw [show (runOf u ms e).ms j = m from mi, v.nth', s] at n; cases n
      exact ⟨rfl, update_self .., by rw [show (runOf u ms e).ms j = m from mi]; exact update_self ..⟩
    · rw [show nth S'.1 ((runOf u ms e).ms j) 0 = _ from v.nth (oth j a k).1 0] at n
      obtain ⟨a1, a2, a3⟩ := (oth j a k).2.2.2.2 y' e' x' d' n
      exact ⟨a1, (update_of_ne k ..).trans a2, (update_of_ne (oth j a k).1 ..).trans a3⟩
  · by_cases k : j = i
    · subst k; rw [show (runOf u ms e).ms j = m from mi, v.nth', s] at n; cases n
    · rw [show nth S'.1 ((runOf u ms e).ms j) 0 = _ from v.nth (oth j a k).1 0] at n
      exact (update_of_ne k ..).trans ((oth j a k).2.2.2.1 n)
end Rime.Estimates.Repair.Still.Keygen.Shell.One
