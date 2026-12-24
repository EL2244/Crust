import Ml87.Glaze.Groups.Proof.Engine.Real
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.RealTop` for keys on small groups.
/-! # The engine with shares kept back: the calls of members, and the tie -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (Mode World Crs Outputs)
variable [Cap]
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {z : Desk Γ C} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ}
  {st : List (Outputs (setup Γ C))} {id : Sid} {i : Party Γ.ρ} {p : Late Γ}

section
variable {S : Session Γ} {bad : Party Γ.ρ → Prop} (x : (deferred S).State)
theorem deferred_sync (y) : (deferred S).net bad (.inr y) x = ((x.2 y).waiting.foldlM (fun s u => (S.own bad y.2 u s).map (·.2)) x.1).map fun s =>
    ((x.2 y).links, s, update x.2 y { x.2 y with waiting := [] }) := rfl
theorem deferred_take (hi : ¬ bad i) (T B) : (deferred S).own bad i (.take id T B) x = (S.own bad i (.take id T B) x.1).map fun r =>
    (r.1.map 0, r.2, update x.2 (id, i) { x.2 (id, i) with took := (x.2 (id, i)).took.or (r.1.map (B.quartets, ·)) }) := if_neg hi
end
theorem plain_real : Plain (Moulin.Engine.real (rules r) s : Mode (bare (setup Γ C))) := fun _ => rfl
/-- The call is Toss, Link or Check under the name, at its place. -/
def InTurn (id : Sid) (n : ℕ) : Run Γ → Prop | .seal id' _ => id' = id ∧ n = 0 | .open id' .. => id' = id ∧ n = 1 | .vouch id' _ => id' = id ∧ n = 2 | _ => False
theorem Tidy.inTurn (h : Tidy p) (id i) (n : ℕ) (x) (e : (OnEngine.spoken p id i)[n]? = some x) : InTurn id n x := by
  rcases h.spoken id i with ⟨q, -⟩ | ⟨_, -, ⟨q, -⟩ | ⟨_, -, ⟨q, -⟩ | ⟨_, -, q⟩⟩⟩ <;> rw [q] at e <;> rcases n with _ | _ | _ | _ <;> cases e <;> exact ⟨rfl, rfl⟩
theorem own_turn (hi : i ∉ C) {c bad x done} {sp : Spoken Γ} (q : z.seat (id, i) = some c) (e : sp (id, i) = some done) (t : InTurn id done.length x) :
    ((engine Γ C r).own bad i x (s, z, sp, w, st)).map (·.2) = (replied (Moulin.Engine.real (rules r) s) c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 w).map
      fun y => (s, z, update sp (id, i) (some (done ++ [x])), y.2, st) := by
  cases x <;> first | exact t.elim | skip
  all_goals
    obtain ⟨rfl, n⟩ := t
    simp only [if_neg hi, q, e, n, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_true, play_eq, feed, acted, PMF.map_comp]
    rfl
theorem own_fold (hi : i ∉ C) {c bad} (q : z.seat (id, i) = some c) (G : ℕ) : ∀ (todo done : List (Run Γ)) (sp : Spoken Γ) kept w, sp (id, i) = some done →
    (∀ n x, todo[n]? = some x → InTurn id (done.length + n) x) → todo.foldlM (fun u x => ((engine Γ C r).own bad i x u).map (·.2)) (s, z, sp, w, st) =
      (feeding (Moulin.Engine.real (rules r) s) c G todo kept w).map fun u => (s, z, update sp (id, i) (some (done ++ todo)), u.2, st)
  | [], done, sp, kept, w, e, _ => sure_map (by rw [List.append_nil, ← e, update_eq_self])
  | x :: todo, done, sp, kept, w, e, t => by
    rw [List.foldlM_cons, own_turn hi q e (t 0 x rfl), feeding, PMF.map_bind]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_))
    refine (own_fold hi q G todo (done ++ [x]) _ (keeping x y.1 G kept) y.2 (update_self ..) fun n x' h => ?_).trans ?_
    · rw [List.length_append, List.length_singleton, add_assoc, add_comm 1]; exact t (n + 1) x' h
    · simp only [update_idem, List.append_assoc, List.singleton_append]
variable (r s) in
/-- The state with shares kept back is a function of the state below the late session. -/
def Mirror (x : (deferred (engine Γ C r)).State) (y : (realBelow r s).σ) : Prop := x.1.1 = s ∧ x.1.2.1 = y.1.1 ∧ x.1.2.2.2.1 = y.2.1.1 ∧
  ∃ tab, Stored r s y.1.1 y.1.2 y.2.1.1 y.2.2 tab x.1.2.2.2.2 ∧ x.1.2.2.1 = saidOf y.2.2 y.1.2 ∧ x.2 = memoOf y.2.2 y.1.2 tab
theorem kept_sync (h : Stored r s z fed w l tab st) (y) : Tied (fun a b => a.1 = b.1 ∧ Mirror r s a.2 b.2)
    ((deferred (engine Γ C r)).net (· ∈ C) (.inr y) ((s, z, saidOf l fed, w, st), memoOf l fed tab)) ((realBelow r s).net (.inr y) ((z, fed), (w, ()), l)) := by
  obtain ⟨id, i⟩ := y
  have idle (m : memoOf l fed tab (id, i) = {}) : (deferred (engine Γ C r)).net (· ∈ C) (.inr (id, i)) ((s, z, saidOf l fed, w, st), memoOf l fed tab) =
      .pure (none, (s, z, saidOf l fed, w, st), memoOf l fed tab) := by
    simp only [m, List.foldlM_nil, pure, PMF.pure_map]
    rw [show ({ took := none, sealed := False, lam := none, vouched := False, waiting := [] } : Memo Γ) = memoOf l fed tab (id, i) from m.symm, update_eq_self, m]; rfl
  have same : Mirror r s ((s, z, saidOf l fed, w, st), memoOf l fed tab) ((z, fed), (w, ()), l) := ⟨rfl, rfl, rfl, tab, h, rfl, rfl⟩
  rcases e : l id with _ | p
  · rw [idle (by simp only [memoOf, e]; rfl)]; simp only [joint, e]; exact .mapR (.pure ⟨rfl, same⟩)
  have tidy := h.seated.tidy e
  rcases q : z.seat (id, i) with _ | c
  · rw [idle (by simp only [memoOf, e, Option.elim_some]; exact memoAt_silent tidy (fun u => (h.seated.admitted e).1.1 (tidy.taken u) q) ..)]
    simp only [joint, e, q]; exact .mapR (.pure ⟨rfl, same⟩)
  obtain ⟨_, a, e', -, -, sat⟩ := h.seated.seat _ c q
  cases e.symm.trans e'
  have hi : i ∉ C := (mem_sdiff.1 ((h.seated.admitted e).2 ((h.seated.admitted e).1.2 (by rw [q]; nofun)))).2
  have after := Seated.feeding (plain_real (r := r) (s := s)) q e _ h.seated (Nat.add_sub_cancel' sat.count)
  have ml : l = update l id (some p) := by rw [← e, update_eq_self]
  have keep {u} (y) (n : (fed y).1 = 3) : (update fed (id, i) ((spoken p id i).length, u) y).1 = 3 ∧ tab y = tab y := by
    refine ⟨?_, rfl⟩
    by_cases m : y = (id, i)
    swap; · rw [update_of_ne m, n]
    subst m
    have := sat.count
    rw [update_self]
    rcases tidy.spoken id i with ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, -, u⟩⟩⟩ <;> rw [u] at this ⊢ <;> simp at this ⊢ <;> omega
  have links {u} (hu : u ∈ (feeding (Moulin.Engine.real (rules r) s) c p.order.quartets ((spoken p id i).drop (fed (id, i)).1) (fed (id, i)).2 w).support) : (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).links = u.1 := by
    obtain ⟨_, _, e', -, -, sat'⟩ := (after u hu).seat _ c q
    cases e.symm.trans e'
    have := sat'.links
    rw [update_self] at this
    refine .trans ?_ this.symm
    rcases tidy.spoken id i with ⟨u, -, o, -⟩ | ⟨_, -, ⟨u, o, -⟩ | ⟨_, o, ⟨u, -⟩ | ⟨_, -, u⟩⟩⟩ <;> simp only [u, Memo.links, memoAt, linksOf, o] <;>
      first | (simp; done) | simp [tidy.sealed (tidy.opened i (by rw [o]; nofun))]
  have memos {u} : update (memoOf l fed tab) (id, i) { memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 with waiting := [] } =
      memoOf l (update fed (id, i) ((spoken p id i).length, u)) tab := funext fun y => by
    by_cases m : y = (id, i)
    · subst m; simp only [update_self, memoOf, e, Option.elim_some, memoAt, List.drop_length]
    · simp only [update_of_ne m, memoOf]
  have told {u} (v) (hv : v = saidAt p (id, i) (spoken p id i).length) : update (saidOf l fed) (id, i) v = saidOf l (update fed (id, i) ((spoken p id i).length, u)) := funext fun y => by
    by_cases m : y = (id, i)
    · subst m; simp only [update_self, saidOf, e, Option.bind_some, hv]
    · simp only [update_of_ne m, saidOf]
  have mm : memoOf l fed tab (id, i) = memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 := by simp only [memoOf, e, Option.elim_some]
  rw [deferred_sync]
  dsimp only
  rw [mm]
  have fin {u} (hu : u ∈ (feeding (Moulin.Engine.real (rules r) s) c p.order.quartets ((spoken p id i).drop (fed (id, i)).1) (fed (id, i)).2 w).support) : Stored r s z (update fed (id, i) ((spoken p id i).length, u.1)) u.2 l tab st :=
    ml ▸ h.update (.inl e) rfl rfl (fun _ _ h => h) keep (ml ▸ after u hu)
  by_cases tk : i ∈ p.taken
  · rw [show (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).waiting = (spoken p id i).drop (fed (id, i)).1 from rfl,
      own_fold (bad := (· ∈ C)) hi q p.order.quartets _ ((spoken p id i).take (fed (id, i)).1) _ (fed (id, i)).2 w (by simp only [saidOf, e, Option.bind_some, saidAt, if_pos tk]) fun n x hx =>
        tidy.inTurn id i _ x (by rw [List.length_take, min_eq_left sat.count, ← List.getElem?_drop, hx]), PMF.map_comp]
    simp only [joint, e, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, PMF.map_comp]
    exact .both _ fun u hu => ⟨links hu, rfl, rfl, rfl, tab, fin hu, told _ (by simp only [saidAt, if_pos tk, List.take_append_drop, List.take_length]), memos⟩
  · have sp := (tidy.silent tk id).1
    have hu : ((fed (id, i)).2, w) ∈ (feeding (Moulin.Engine.real (rules r) s) c p.order.quartets ((spoken p id i).drop (fed (id, i)).1) (fed (id, i)).2 w).support := by
      rw [sp, List.drop_nil]; exact (PMF.mem_support_pure_iff ..).2 rfl
    have a₁ := links hu; have a₂ := fin hu; have a₃ := memos (u := (fed (id, i)).2)
    have a₄ := told (u := (fed (id, i)).2) (saidOf l fed (id, i)) (by simp only [saidOf, e, Option.bind_some, saidAt, if_neg tk])
    rw [update_eq_self] at a₄
    rw [show (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).waiting = (spoken p id i).drop (fed (id, i)).1 from rfl]
    simp only [joint, e, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, PMF.map_comp]
    rw [sp, List.drop_nil] at *
    exact .map (.pure ⟨a₁, rfl, rfl, rfl, tab, a₂, a₄, a₃⟩)
theorem hear_other {j} (n : j ≠ i) (x : Run Γ) (k u) : memoAt (Late.hear i x p) (id, j) k u = memoAt p (id, j) k u ∧ saidAt (Late.hear i x p) (id, j) k = saidAt p (id, j) k := by
  cases x <;> dsimp only [Late.hear] <;> (try split) <;> first | exact ⟨rfl, rfl⟩ | (refine at_congr ?_ ?_ ?_ ?_ ?_ ?_ k u <;> simp [n])
theorem hear_fixed (x : Run Γ) : (Late.hear i x p).shares = p.shares ∧ (Late.hear i x p).set = p.set := by
  cases x <;> dsimp only [Late.hear] <;> (try split) <;> exact ⟨rfl, rfl⟩
/-- After a member's call the memos are those of the new record. -/
theorem kept_hear (h : Stored r s z fed w l tab st) (x : Run Γ) {sp : Spoken Γ} {m : Sid × Party Γ.ρ → Memo Γ}
    (far : ∀ y, y ≠ (Run.sid x, i) → m y = memoOf l fed tab y ∧ sp y = saidOf l fed y)
    (near : m (Run.sid x, i) = ((l (Run.sid x)).map (Late.hear i x)).elim {} (memoAt · (Run.sid x, i) (fed (Run.sid x, i)).1 (tab (Run.sid x, i)).1) ∧
      sp (Run.sid x, i) = ((l (Run.sid x)).map (Late.hear i x)).bind (saidAt · (Run.sid x, i) (fed (Run.sid x, i)).1)) :
    Mirror r s ((s, z, sp, w, st), m) ((z, fed), (w, ()), update l (Run.sid x) ((l (Run.sid x)).map (Late.hear i x))) := by
  have sat := h.seated.follows (Follows.update (id := Run.sid x) fun _ => hear_keeps (i := i) x)
  rcases e : l (Run.sid x) with _ | p <;> rw [e] at near sat
  · rw [Option.map_none, ← e, update_eq_self]
    refine ⟨rfl, rfl, rfl, tab, h, funext fun y => ?_, funext fun y => ?_⟩ <;> by_cases n : y = (Run.sid x, i)
    exacts [by subst n; simp only [saidOf, e]; exact near.2, (far y n).2, by subst n; simp only [memoOf, e]; exact near.1, (far y n).1]
  refine ⟨rfl, rfl, rfl, tab, h.update (.inl e) (hear_fixed x).1 (hear_fixed x).2 (hear_keeps x (h.seated.tidy e)).2.1.vouched (fun _ n => ⟨n, rfl⟩) sat,
    of_update (fun _ _ => ⟨rfl, rfl⟩) (fun y n => far y fun q => n (congrArg Prod.fst q)) fun j => ?_⟩
  by_cases n : j = i
  · subst n; exact near
  · dsimp only
    rw [(hear_other n x _ _).1, (hear_other n x _ 0).2, (far (Run.sid x, j) (by simpa using n)).1, (far (Run.sid x, j) (by simpa using n)).2]
    simp only [memoOf, saidOf, e, Option.elim_some, Option.bind_some, and_self]
theorem Seated.count (h : Seated r s z fed w l tab) (e : l id = some p) : (fed (id, i)).1 ≤ (spoken p id i).length := by
  rcases q : z.seat (id, i) with _ | c
  · rw [h.free _ q]; exact Nat.zero_le _
  · obtain ⟨_, _, e', -, -, sat⟩ := h.seat _ c q; cases e.symm.trans e'; exact sat.count
theorem own_take (h : Seated r s z fed w l tab) (hi : i ∉ C) (bad S B) : (engine Γ C r).own bad i (.take id S B) (s, z, saidOf l fed, w, st) =
    .pure (if Late.say i (.take id S B) (l id) ≠ none then (some (tab (id, i)).1, s, z, update (saidOf l fed) (id, i) (some []), w, st) else (none, s, z, saidOf l fed, w, st)) := by
  simp only [if_neg hi, Late.say]
  refine congrArg PMF.pure ?_
  rcases t : z.task id with _ | t'
  · simp [h.idle id t]
  obtain ⟨p, e, u₁, u₂, -, -, tidy, ad⟩ := h.pools id t' t
  rcases q : z.seat (id, i) with _ | c
  · simp [show l id = some p from e, ad, q]
  obtain ⟨_, a, e', ha, -, sat⟩ := h.seat _ c q
  cases e.symm.trans e'
  have adm : i ∈ p.admitted := (ad i).2 (by rw [q]; nofun)
  have mem := (mem_sdiff.1 ((h.admitted e).2 adm)).1
  simp only [ha, e', Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, saidOf, saidAt, ← u₁, ← u₂, adm, true_and]
  by_cases k : p.set = S ∧ p.order = B ∧ i ∉ p.taken
  · have n := sat.count
    rw [(tidy.silent k.2.2 id).1] at n
    obtain ⟨σ, st, eσ⟩ := sat.shares
    have := sat.waits (by simp at n; omega)
    rw [if_pos ⟨k.1, k.2.1, if_neg k.2.2⟩, if_pos (by rw [if_pos ⟨k.1, k.2.1, k.1 ▸ mem, k.2.2⟩]; nofun), st.shares this.2 (by rw [this.1, Nat.le_zero.1 n]; rfl), eσ]
  · rw [if_neg fun u => k ⟨u.1, u.2.1, fun v => by rw [if_pos v] at u; cases u.2.2⟩, if_neg (by rw [if_neg fun u => k ⟨u.1, u.2.1, u.2.2.2⟩]; exact fun u => u rfl)]
theorem at_said (n : (fed (id, i)).1 ≤ (spoken p id i).length) {p' : Late Γ} {x} (e : spoken p' id i = spoken p id i ++ [x]) (t : p'.taken = p.taken) :
    (spoken p' id i).drop (fed (id, i)).1 = (spoken p id i).drop (fed (id, i)).1 ++ [x] ∧ saidAt p' (id, i) (fed (id, i)).1 = saidAt p (id, i) (fed (id, i)).1 := by
  simp only [saidAt, e, t, List.drop_append_of_le_length n, List.take_append_of_le_length n, and_self]
theorem kept_own (h : Stored r s z fed w l tab st) (i x) : Tied (fun a b => a.1 = b.1 ∧ Mirror r s a.2 b.2)
    ((deferred (engine Γ C r)).own (· ∈ C) i x ((s, z, saidOf l fed, w, st), memoOf l fed tab)) ((realBelow r s).own i x ((z, fed), (w, ()), l)) := by
  by_cases hi : i ∈ C
  · simp only [if_pos hi]; exact .mapL (.pure ⟨rfl, rfl, rfl, rfl, tab, h, rfl, rfl⟩)
  rw [show (realBelow r s).own i x ((z, fed), (w, ()), l) = .pure (Late.say i x (l (Run.sid x)), (z, fed), (w, ()), update l (Run.sid x) ((l (Run.sid x)).map (Late.hear i x))) from
    (if_neg hi).trans ((congrArg _ (late_own ..)).trans (PMF.pure_map ..))]
  have put {id} {c : Prop} [Decidable c] {m} (y) (n : y ≠ (id, i)) : (if c then update (memoOf l fed tab) (id, i) m else memoOf l fed tab) y = memoOf l fed tab y ∧ saidOf l fed y = saidOf l fed y :=
    ⟨by split; exacts [update_of_ne n .., rfl], rfl⟩
  have at' {id} {c : Prop} [Decidable c] {m} : (if c then update (memoOf l fed tab) (id, i) m else memoOf l fed tab) (id, i) = if c then m else memoOf l fed tab (id, i) := by
    split; exacts [update_self .., rfl]
  cases x with
  | take id S B =>
    rw [deferred_take _ hi, own_take h.seated hi]
    by_cases k : Late.say i (.take id S B) (l id) ≠ none
    · rw [if_pos k, PMF.pure_map]
      obtain e | ⟨p, e⟩ := (l id).eq_none_or_eq_some <;> simp only [e, Late.say, Option.bind_none, Option.bind_some, ne_eq, not_true_eq_false, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at k
      obtain ⟨a, b, c, d⟩ := (h.seated.tidy e).silent k.2.2.2.2 id
      have sp : spoken { p with taken := insert i p.taken } id i = [] := a
      refine .pure ⟨by simp only [Late.say, Run.sid, e, Option.bind_some, if_pos k]; rfl, kept_hear h (.take id S B) (fun y n => ⟨update_of_ne n .., update_of_ne n ..⟩) ?_⟩
      simp only [Run.sid, e, Option.map_some, Option.elim_some, Option.bind_some, Late.hear, if_pos k, memoOf, memoAt, saidAt, sp, a, update_self]
      simp [k.2.2.2.2, k.2.1]
    · rw [if_neg k, PMF.pure_map]
      refine .pure ⟨(not_not.1 k).symm, kept_hear h (.take id S B) (fun y n => ⟨update_of_ne n .., rfl⟩) ?_⟩
      rcases e : l id with _ | p
      · simp [Run.sid, e, memoOf, saidOf]
      · simp only [e, Late.say, Option.bind_some, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not] at k
        simp [Run.sid, e, Late.hear, if_neg k, memoOf, saidOf]
  | «seal» id lines =>
    simp only [if_neg hi]
    refine .pure ⟨trivial, kept_hear h (.seal id lines) put ?_⟩
    dsimp only [Run.sid]
    rw [at']
    rcases e : l id with _ | p
    · simp [memoOf, saidOf, e]
    have tidy := h.seated.tidy e
    rw [show memoOf l fed tab (id, i) = memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 by simp only [memoOf, e, Option.elim_some]]
    simp only [saidOf, e, Option.map_some, Option.elim_some, Option.bind_some, Late.hear]
    by_cases k : i ∈ p.taken
    swap; · simp [k, memoAt]
    by_cases k' : i ∈ p.sealed
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 ((tidy.lines i).2 k')
      rw [if_neg fun u => u.2 k', if_pos k]
      refine And.imp Eq.symm Eq.symm (at_congr ?_ ?_ ?_ ?_ ?_ ?_ _ _) <;> simp [k', hx]
    · have n : p.lines i = none := by_contra fun u => k' ((tidy.lines i).1 u)
      have o : p.opened i = none := by_contra fun u => k' (tidy.opened i u)
      have v : p.vouched i = none := by rcases tidy.spoken id i with u | ⟨_, u, -⟩; exacts [u.2.2.2, nomatch n.symm.trans u]
      obtain ⟨a, b⟩ := at_said (i := i) (p' := { p with sealed := insert i p.sealed, lines := update p.lines i ((p.lines i).or (some lines)) }) (x := .seal id lines) (h.seated.count e)
        (by simp [spoken, n, o, v]) rfl
      rw [if_pos ⟨by simp [memoAt, k], k'⟩, if_pos k, b]
      simp only [memoAt, a, mem_insert_self, and_self]
  | «open» id secrets lam =>
    simp only [if_neg hi]
    refine .pure ⟨trivial, kept_hear h (.open id secrets lam) put ?_⟩
    dsimp only [Run.sid]
    rw [at']
    rcases e : l id with _ | p
    · simp [memoOf, saidOf, e]
    have tidy := h.seated.tidy e
    rw [show memoOf l fed tab (id, i) = memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 by simp only [memoOf, e, Option.elim_some]]
    simp only [saidOf, e, Option.map_some, Option.elim_some, Option.bind_some, Late.hear]
    by_cases k : i ∈ p.sealed
    swap; · simp [k, memoAt]
    rcases o : p.opened i with _ | y
    swap
    · rw [if_neg fun u => by simp [memoAt, o] at u, if_pos k]
      refine And.imp Eq.symm Eq.symm (at_congr ?_ ?_ ?_ ?_ ?_ ?_ _ _) <;> simp [o]
    · have v : p.vouched i = none := by rcases c : p.vouched i with _ | v; exacts [rfl, by have := (tidy.vouched i v c).1; rw [o] at this; cases this]
      obtain ⟨a, b⟩ := at_said (i := i) (p' := { p with opened := update p.opened i (Option.none.or (some (secrets, lam))) }) (x := .open id secrets lam) (h.seated.count e) (by simp [spoken, o, v]) rfl
      rw [if_pos ⟨k, by simp [memoAt, o]⟩, if_pos k, b]
      simp only [memoAt, a, update_self, and_true]; rfl
  | vouch id v =>
    simp only [if_neg hi]
    refine .pure ⟨trivial, kept_hear h (.vouch id v) put ?_⟩
    dsimp only [Run.sid]
    rw [at']
    rcases e : l id with _ | p
    · simp [memoOf, saidOf, e]
    have tidy := h.seated.tidy e
    rw [show memoOf l fed tab (id, i) = memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 by simp only [memoOf, e, Option.elim_some]]
    simp only [saidOf, e, Option.map_some, Option.elim_some, Option.bind_some, Late.hear]
    by_cases k : (p.opened i).map (·.2) = some v.lam ∧ v.links.length = p.order.quartets
    swap
    · rw [if_neg k, if_neg fun u => k ⟨u.1, ?_⟩]; · exact ⟨rfl, rfl⟩
      have := u.2.1
      simp only [memoAt] at this
      split at this <;> simp at this
      exact this.symm
    have tk : i ∈ p.taken := tidy.sealed (tidy.opened i fun u => by rw [u] at k; cases k.1)
    rcases o : p.vouched i with _ | y
    swap
    · rw [if_neg fun u => by simp [memoAt, o] at u, if_pos k]
      refine And.imp Eq.symm Eq.symm (at_congr ?_ ?_ ?_ ?_ ?_ ?_ _ _) <;> simp [o]
    · obtain ⟨a, b⟩ := at_said (i := i) (p' := { p with vouched := update p.vouched i (Option.none.or (some v)) }) (x := .vouch id v) (h.seated.count e) (by simp [spoken, o]) rfl
      rw [if_pos ⟨k.1, by simp [memoAt, tk, k.2], by simp [memoAt, o]⟩, if_pos k, b]
      simp only [memoAt, a, update_self, and_true]; simp
  | passed id =>
    simp only [if_neg hi, pure, PMF.pure_map]
    refine .pure ⟨?_, kept_hear h (.passed id) (fun _ _ => ⟨rfl, rfl⟩) (by simp only [Run.sid, memoOf, saidOf]; cases l id <;> exact ⟨rfl, rfl⟩)⟩
    simp only [Late.say, Run.sid, memoOf, saidOf]
    rcases e : l id with _ | p
    · rfl
    have tidy := h.seated.tidy e
    simp only [Option.bind_some, Option.elim_some, saidAt, memoAt]
    have none (k : ∀ x ∈ st, ∀ v, ((spoken p id i).take (fed (id, i)).1)[2]? = some (.vouch id v) → x.told ≠ code (id, v)) :
        st.find? (fun e => ∃ v, ((spoken p id i).take (fed (id, i)).1)[2]? = some (.vouch id v) ∧ e.told = code (id, v)) = none :=
      List.find?_eq_none.2 fun x hx u => let ⟨v, a, b⟩ := of_decide_eq_true u; k x hx v a b
    by_cases tk : i ∈ p.taken
    swap; · simp [tk, (tidy.silent tk id).2.2.2]
    simp only [if_pos tk, Option.bind_eq_bind, Option.bind_some, Option.map_some]
    rcases o : p.vouched i with _ | v
    · rw [none fun x _ v a => ?_]; · rfl
      have := (List.getElem?_eq_some_iff.1 a).1
      rcases tidy.spoken id i with ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, u, -⟩⟩⟩ <;> first | (rw [u, List.length_take] at this; simp only [List.length_cons, List.length_nil] at this; omega) | cases o.symm.trans u
    rcases sh : p.shares with _ | u
    · rw [none fun x hx v _ b => ?_]; · rfl
      obtain ⟨_, _, b', _, e', c⟩ := h.store x hx
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (code_inj (b.symm.trans b'))
      cases e.symm.trans e'; exact c sh
    obtain ⟨v', ⟨x, hx, a⟩, b⟩ := h.shares id p e u sh
    obtain ⟨b₁, b₂, b₃⟩ := b i ((h.seated.admitted e).2 (tidy.taken tk))
    cases o.symm.trans b₁
    have third : ((spoken p id i).take (fed (id, i)).1)[2]? = some (.vouch id v) := by
      rcases tidy.spoken id i with ⟨-, -, -, u⟩ | ⟨_, -, ⟨-, -, u⟩ | ⟨_, -, ⟨-, u⟩ | ⟨_, u, u'⟩⟩⟩ <;> cases o.symm.trans u
      rw [b₂, u']; rfl
    generalize hf : List.find? _ st = f
    rcases f with _ | f
    · exact absurd (decide_eq_true ⟨v, third, a⟩) (List.find?_eq_none.1 hf x hx)
    · exact congrArg some b₃.symm
/-- A call of the network to the engine, as one draw. -/
theorem engine_net (bad) (x : Net Γ C) (sp : Spoken Γ) : (engine Γ C r).net bad x (s, z, sp, w, st) =
    (carried r s (Moulin.Engine.real (rules r) s) (stored r s) (fun _ _ l => l) x z w st).map fun y => (y.1, s, y.2.1, sp, y.2.2) := by
  refine (congrArg (fun h => (lawWith h (x.carry s z) (w, st)).map _) (funext₂ ?_)).trans ((congrArg _ (law_carry ..)).trans (PMF.map_comp ..))
  exact fun | .inl y, u => play_eq .. | .inr _, _ => rfl
attribute [local irreducible] Prog.Same in
theorem real_tie (ok : Γ.OnLines) {τ : Testing} (n : Numbers) (B : Adversary (scheme₂ Γ τ (deferred (engine Γ C r))) (Forgery (types Γ))) : RealTie r n B := by
  refine ((game_itself rfl B).trans (Prog.Same.right _ fun x => ?_)).pr _
  refine (Prog.Same.sample_map ..).trans (.trans ((Prog.Same.sample_map ..).trans (Prog.Same.right _ fun s => ?_)) ((Prog.Same.sample_map ..).trans (Prog.Same.sample_map ..)).symm)
  refine .trans ?_ (Prog.Same.sample_pure ..).symm
  refine Machine.tied τ C n.Qa n.Qs B (I := Mirror r s) (fun y a b h => ?_) (fun i y a b h => ?_) x
    ⟨rfl, rfl, rfl, 0, ⟨seated_start, nofun, nofun⟩, rfl, rfl⟩
  all_goals
    obtain ⟨⟨_, _, _, _, st⟩, _⟩ := a; obtain ⟨⟨z, fed⟩, ⟨w, _⟩, l⟩ := b
    dsimp only [Mirror] at h
    obtain ⟨rfl, rfl, rfl, tab, h, rfl, rfl⟩ := h
  swap; · exact kept_own h i y
  rcases y with y | y
  swap; · exact kept_sync h y
  show Tied _ (PMF.map _ ((engine Γ C r).net (· ∈ C) y (_, _, _, _, st))) _
  rw [engine_net]
  simp only [joint, PMF.map_comp]
  refine .map ((carried_tied plain_real (I := fun z w st (l' : Unit × Pools Γ) => ∃ tab', Stored r _ z fed w l'.2 tab' st ∧ saidOf l fed = saidOf l'.2 fed ∧ memoOf l fed tab = memoOf l'.2 fed tab')
    (fun _ _ _ _ _ _ ⟨t, a, b⟩ k _ _ => ⟨t, ⟨k _ _ _ a.seated, a.shares, a.store⟩, b⟩) (fun _ _ _ _ _ _ ⟨t, a, b⟩ g => (stored_gate a g).mono fun _ _ _ _ u =>
      ⟨u.1, t, u.2.1, b.1.trans u.2.2.1, b.2.trans u.2.2.2⟩) (fun _ _ _ _ _ _ _ ⟨t, a, b⟩ ha q => let u := stored_sit ok a ha q; ⟨_, u.1, b.1.trans u.2.1, b.2.trans u.2.2⟩)
    y ⟨tab, h, rfl, rfl⟩).mono fun _ _ _ _ ⟨e₁, e₂, e₃, t, u⟩ => ⟨e₁, rfl, e₂, e₃, t, e₂ ▸ e₃ ▸ u.1, u.2⟩)

end Glaze.Game.Joined.OnEngine
