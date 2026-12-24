import Ml87.Glaze.Joined.Proof.Wire.Real
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Ideal
-- At the constants of ML-DSA-87.
/-! # On real messages the engine with shares kept back is the engine below the late session, until the alarm

The steps of the same file of the joined form that read the layout, for both families. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Outputs)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ} {c : ℕ} {a : Lane (setup Γ C)}
  {st : List (Outputs (setup Γ C))} {id : Sid} {i : Party Γ.ρ} {p : Late Γ}

theorem stored_closed {z : Desk Γ C} {x} (h : Stored r s z fed w l tab st) (ha : w.runs[c]? = some a) (g : Shut w a) (hx : w.entry (rules r) s a = some x) :
    Tied (fun u u' => Stored r s z fed w u' tab u ∧ saidOf l fed = saidOf u' fed ∧ memoOf l fed tab = memoOf u' fed tab) (.pure (st ++ [x])) (Wire.lodged x l) := by
  rcases hk : a.kept with _ | κ
  · simp [World.entry, hk] at hx
  obtain ⟨id, p, v, -, -, tk, e, -, -, -, -, -, out, -⟩ := h.seated.ended ha hk
  obtain ⟨_, e', set, -⟩ := h.seated.pools id _ tk
  cases e.symm.trans e'
  simp only [World.entry, hk, out, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
  subst hx
  simp only [Wire.lodged, MoulinUnaided.Engine.honestPart, lodge_code _ e]
  have more {x} (hx : x ∈ st) {y} : x ∈ st ++ [y] := List.mem_append_left _ hx
  split
  · next none =>
    simp only [pure, PMF.pure_map]
    refine .pure ⟨⟨h.seated.follows (follows_shares e _), fun id' p₁ e₁ u hu => ?_, fun x hx => ?_⟩, of_update (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) fun j => ?_⟩
    · by_cases n : id' = id
      · subst n
        rw [update_self] at e₁
        cases e₁
        cases hu
        refine ⟨v, ⟨_, List.mem_append_right _ (.head _), rfl⟩, fun i hi => ?_⟩
        obtain ⟨-, a₁, a₂, a₃⟩ := h.seated.closed ha g hk out e (set ▸ hi)
        exact ⟨a₁, a₂, by beta_reduce; rw [a₃, if_pos (set ▸ hi)]; rfl⟩
      · obtain ⟨v, ⟨x, hx, a⟩, b⟩ := h.shares _ p₁ ((update_of_ne n ..).symm.trans e₁) u hu
        exact ⟨v, ⟨x, more hx, a⟩, b⟩
    · obtain hx | hx := List.mem_append.1 hx
      · obtain ⟨id', v', a, p₁, e₁, b⟩ := h.store x hx
        have n : id' ≠ id := by rintro rfl; cases e.symm.trans e₁; exact b none
        exact ⟨id', v', a, p₁, (update_of_ne n ..).trans e₁, b⟩
      · exact ⟨id, v, by rw [List.mem_singleton.1 hx], _, update_self .., nofun⟩
    · simp only [memoOf, saidOf, e, Option.elim_some, Option.bind_some]; exact ⟨rfl, rfl⟩
  · next some =>
    refine .pure ⟨⟨h.seated, fun id' p₁ e₁ u hu => ?_, fun x hx => ?_⟩, rfl, rfl⟩
    · obtain ⟨v, ⟨x, hx, a⟩, b⟩ := h.shares _ p₁ e₁ u hu
      exact ⟨v, ⟨x, more hx, a⟩, b⟩
    · obtain hx | hx := List.mem_append.1 hx
      exacts [h.store x hx, ⟨id, v, by rw [List.mem_singleton.1 hx], p, e, some⟩]
end Glaze.Game.Joined.OnEngine.Squares

namespace Glaze.Game.Joined.OnEngine.Wire.Squares
export OnEngine.Squares (stored_closed)
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (World Crs Outputs)
open MoulinUnaided.EngineWire (Suite)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s : Crs (setup Γ C)} {fed : Feeds Γ} {w : World (setup Γ C)} {l : Pools Γ} {tab : Table Γ} {c : ℕ} {a : Lane (setup Γ C)}
  {st : List (Outputs (setup Γ C))} {id : Sid} {i : Party Γ.ρ} {p : Late Γ}
variable {Φ : Suite (setup Γ C)} {z : Record Φ} {k : Lines Φ}
theorem play_eq (x : Act Φ) : play r s x (packed k st) = (playing r s stores x k st).map fun y => (y.1, packed y.2.1 y.2.2) := by
  simp only [play, playing, PMF.map_comp]
  refine congrArg (fun h => (lawWith h _ _).map _) (funext₂ fun y u => ?_)
  rcases y with y | y
  · refine congrArg (fun h => (lawWith h _ _).map _) (funext₂ fun q v => ?_)
    cases q
    exacts [rfl, rfl, sure_map rfl]
  · rfl
theorem wired_own (hi : i ∉ C) (x : Run Γ) (sp m) : (deferred (wired Φ r)).own (· ∈ C) i x ((s, z, sp, packed k st), m) =
    ((deferred (engine Γ C r)).own (· ∈ C) i x ((s, z.toDesk, sp, sheet k.2.1, st), m)).map fun y => (y.1, (s, z, y.2.1.2.2.1, packed k y.2.1.2.2.2.2), y.2.2) := by
  cases x <;> simp only [if_neg hi, pure, PMF.pure_map, sheet]
  refine congrArg PMF.pure ?_
  rcases z.task _ with _ | t
  · rfl
  rcases z.seat _ with _ | c
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases k.2.1.runs[c]? with _ | a
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  split <;> rfl
variable (r s) in
/-- The lines agree, `Sound` and `Stored` hold, and the memos are those of the late session. -/
def Matched (fed : Feeds Γ) (sp : Spoken Γ) (m : Sid × Party Γ.ρ → Memo Γ) (z : Record Φ) (u : Played Φ) (u' : (Lines Φ × Bool) × Pools Γ) : Prop :=
  u = packed u'.1.1 u.2.1.2 ∧ Sound r s u.1 (sheet u.2.1.1) ∧ ∃ tab, Stored r s z.toDesk fed (sheet u.2.1.1) u'.2 tab u.2.1.2 ∧ sp = saidOf u'.2 fed ∧ m = memoOf u'.2 fed tab
variable (r s) in
def Mirror (x : (deferred (wired Φ r)).State) (y : (realBelow Φ r s).σ) : Prop :=
  x.1.1 = s ∧ x.1.2.1 = y.1.1 ∧ Matched r s y.1.2 x.1.2.2.1 x.2 y.1.1 x.1.2.2.2 y.2 ∧ Tracks y.1.1 x.1.2.2.2.1 (sheet x.1.2.2.2.2.1.1)
theorem mirror_own (i x u u') (h : Mirror r s u u') : Tied (fun a b => a.1 = b.1 ∧ Mirror r s a.2 b.2) ((deferred (wired Φ r)).own (· ∈ C) i x u) ((realBelow Φ r s).own i x u') := by
  obtain ⟨⟨_, _, _, D, ⟨P, st⟩, K⟩, _⟩ := u; obtain ⟨⟨z, fed⟩, ⟨k, b⟩, l⟩ := u'
  dsimp only [Mirror, Matched] at h
  obtain ⟨rfl, rfl, ⟨e, so, tab, h, rfl, rfl⟩, t⟩ := h
  cases e
  by_cases hi : i ∈ C
  · simp only [if_pos hi]; exact .mapL (.pure ⟨rfl, rfl, rfl, ⟨rfl, so, tab, h, rfl, rfl⟩, t⟩)
  have := kept_own h i x
  rw [show (OnEngine.Squares.realBelow r _).own i x _ = _ from (if_neg hi).trans ((congrArg _ (late_own ..)).trans (PMF.pure_map ..))] at this
  rw [wired_own hi, show (realBelow Φ r _).own i x _ = _ from (if_neg hi).trans ((congrArg _ (late_own ..)).trans (PMF.pure_map ..))]
  exact .mapL fun φ φ' q => (this φ (fun _ => φ' _) fun a ha b hb ⟨e, _, _, e₃, tab', v⟩ => q a ha _ (by simp) (by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hb
    exact ⟨e, rfl, rfl, ⟨rfl, so, tab', v⟩, t⟩)).trans_eq ((mean_pure ..).trans (mean_pure ..).symm)
/-- The host of the session. -/
def playHand (r : ℕ) (s : Crs (setup Γ C)) : (x : Act Φ ⊕ Notice Γ C) → Played Φ → PMF (Two Act.Reply (fun _ => Unit) x × Played Φ) := fun | .inl y, u => play r s y u | .inr _, u => pure ((), u)
theorem own_fold (hi : i ∉ C) {bad} (G : ℕ) : ∀ (todo done : List (Run Γ)) (z : Record Φ) (sp : Spoken Γ) kept u, z.seat (id, i) = some c → sp (id, i) = some done →
    (∀ n x, todo[n]? = some x → InTurn id (done.length + n) x) → todo.foldlM (fun u x => ((wired Φ r).own bad i x u).map (·.2)) (s, z, sp, u) =
      (feedAll (play r s) c G todo (kept, z) u).map fun v => (s, v.1.2, update sp (id, i) (some (done ++ todo)), v.2)
  | [], done, z, sp, kept, u, _, e, _ => sure_map (by rw [List.append_nil, ← e, update_eq_self])
  | x :: todo, done, z, sp, kept, u, q, e, t => by
    have turn : ((wired Φ r).own bad i x (s, z, sp, u)).map (·.2) = (play r s (.reply c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 default) u).map
        fun y => (s, z.after c x y.1, update sp (id, i) (some (done ++ [x])), y.2) := by
      have t := t 0 x rfl
      cases x <;> first | exact t.elim | skip
      all_goals
        obtain ⟨rfl, n⟩ := t
        simp only [if_neg hi, q, e, show done.length = _ from n, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, if_true, feed, lawWith_map, lawWith_call, PMF.map_comp]
        rfl
    rw [List.foldlM_cons, turn, feedAll, PMF.map_bind]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun y => ?_))
    refine (own_fold hi G todo (done ++ [x]) _ _ (if isOpen x then y.1.map (linksIn ·.body.vals G) else kept) y.2
      (by rw [show (z.after c x y.1).seat = z.seat from congrArg _ (Record.after_desk ..)]; exact q) (update_self ..) fun n x' h => ?_).trans ?_
    · rw [List.length_append, List.length_singleton, add_assoc, add_comm 1]; exact t (n + 1) x' h
    · simp only [update_idem, List.append_assoc, List.singleton_append]
theorem act_tied (P : Plays r s Φ) (x : Act Φ) (hx : x.Batch) {b} (so : Sound r s k.1 (sheet k.2.1)) (V : List (Outputs (setup Γ C)) → Pools Γ → Prop) (v : V st l)
    (g : ∀ c tags, x = .pass c tags → ∀ a e, k.2.1.runs[c]? = some a → Shut (sheet k.2.1) a → (sheet k.2.1).entry (rules r) s a = some e → Tied V (stores e st) (lodged e l)) :
    Tied (fun y y' => y.1 = y'.1 ∧ y.2 = packed y'.2.1.1 y.2.2.1.2 ∧ Did r s x y.1 k.1 (sheet k.2.1) y.2.1 (sheet y.2.2.1.1) ∧ Sound r s y.2.1 (sheet y.2.2.1.1) ∧
      (V y.2.2.1.2 y'.2.2 ∧ (x.Passes y.1 → x.Passed true y.1 (sheet k.2.1)) ∨ x.Passed false y.1 (sheet k.2.1))) (play r s x (packed k st)) (realHand r s (.inl (.inl x)) ((k, b), l)) := by
  rw [play_eq]
  exact .map ((P stores lodged V x k st l hx so v g).mono fun y _ y' _ ⟨e₁, e₂, q⟩ => ⟨e₁, by rw [e₂], q⟩)
theorem mirror_net (ok : Γ.OnLines) (P : Plays r s Φ) (x u u') (h : Mirror r s u u') :
    Tied (fun a b => a.1 = b.1 ∧ Mirror r s a.2 b.2 ∨ b.2.2.1.2 = true) ((deferred (wired Φ r)).net (· ∈ C) x u) ((realBelow Φ r s).net x u') := by
  obtain ⟨⟨_, _, sp, u⟩, m⟩ := u; obtain ⟨⟨z, fed⟩, u'⟩ := u'
  dsimp only [Mirror] at h
  obtain ⟨rfl, rfl, h, t⟩ := h
  rcases x with x | ⟨id, i⟩
  · show Tied _ (PMF.map _ (PMF.map _ (lawWith (playHand r _) (x.forward _ _) u))) (PMF.map _ _)
    rw [law_carry (fun _ _ => rfl), PMF.map_comp, PMF.map_comp]
    refine .map ((carry_tied (ch := fun u => u.1) (wd := fun u => sheet u.2.1.1) (I := Matched r _ fed sp m) (flag := fun u => u.1.2 = true) (fun _ _ _ q => q.2.1) ?_ ?_
      (fun _ _ _ ⟨_, _, _, q, _⟩ c k => let ⟨a, ha, _, v⟩ := (q.seated.ready c k).1; ⟨a, ha, v⟩) x h t).mono fun a _ b _ q => q.imp_left fun ⟨e, q⟩ => ⟨congrArg (·.1) e, rfl, congrArg (·.2) e, by rw [e] at q; exact q⟩)
    · rintro z ⟨D, ⟨h, st⟩, K⟩ ⟨⟨k, b⟩, l⟩ x hx ⟨e, so, tab, v, e₁, e₂⟩
      cases e
      refine (act_tied P x hx so (fun st' l' => Stored r _ z.toDesk fed (sheet k.2.1) l' tab st' ∧ saidOf l fed = saidOf l' fed ∧ memoOf l fed tab = memoOf l' fed tab) ⟨v, rfl, rfl⟩
        fun c _ _ a e ha g he => stored_closed v ha g he).mono fun y _ y' _ ⟨q₁, q₂, d, so', q⟩ => ⟨q₁, d, q.imp (fun ⟨q, ps⟩ => ⟨fun z' _ _ k₃ =>
          ⟨q₂, so', tab, ⟨k₃ _ _ _ q.1.seated, q.1.shares, q.1.store⟩, e₁.trans q.2.1, e₂.trans q.2.2⟩, ps⟩) fun q => ⟨q, fun v hv => ?_⟩⟩
      rw [(PMF.mem_support_pure_iff ..).1 hv]; exact Bool.or_true _
    · rintro z ⟨D, ⟨h, st⟩, K⟩ ⟨⟨k, b⟩, l⟩ id c a ⟨e, so, tab, v, e₁, e₂⟩ ha q
      have := stored_sit ok v ha q
      exact .pure ⟨rfl, rfl, e, so, _, this.1, e₁.trans this.2.1, e₂.trans this.2.2⟩
  obtain ⟨D, ⟨P', st⟩, K⟩ := u; obtain ⟨⟨k, b⟩, l⟩ := u'
  dsimp only [Matched] at h
  obtain ⟨e, so, tab, h, rfl, rfl⟩ := h
  cases e
  rename_i s z
  show Tied _ _ (PMF.map _ _)
  rw [law_sync fun _ _ => rfl]
  have same : Mirror r s ((s, z, saidOf l fed, packed k st), memoOf l fed tab) ((z, fed), (k, b), l) := ⟨rfl, rfl, ⟨rfl, so, tab, h, rfl, rfl⟩, t⟩
  have idle (m : memoOf l fed tab (id, i) = {}) : (deferred (wired Φ r)).net (· ∈ C) (.inr (id, i)) ((s, z, saidOf l fed, packed k st), memoOf l fed tab) =
      .pure (none, (s, z, saidOf l fed, packed k st), memoOf l fed tab) := by
    rw [deferred_sync]; dsimp only; rw [m]
    simp only [List.foldlM_nil, pure, PMF.pure_map]
    rw [show ({ took := none, sealed := False, lam := none, vouched := False, waiting := [] } : Memo Γ) = memoOf l fed tab (id, i) from m.symm, update_eq_self, m]; rfl
  rcases e : l id with _ | p
  · rw [idle (by simp only [memoOf, e]; rfl)]; simp only [e]; exact .mapR (.pure (.inl ⟨rfl, same⟩))
  have tidy := h.seated.tidy e
  rcases q : z.seat (id, i) with _ | c
  · rw [idle (by simp only [memoOf, e, Option.elim_some]; exact memoAt_silent tidy (fun u => (h.seated.admitted e).1.1 (tidy.taken u) q) ..)]
    simp only [e, q]; exact .mapR (.pure (.inl ⟨rfl, same⟩))
  have hi : i ∉ C := (mem_sdiff.1 ((h.seated.admitted e).2 ((h.seated.admitted e).1.2 (by rw [q]; nofun)))).2
  have count : (fed (id, i)).1 ≤ (spoken p id i).length := h.seated.count e
  have ml : l = update l id (some p) := by rw [← e, update_eq_self]
  have keep {u} (y) (n : (fed y).1 = 3) : (update fed (id, i) ((spoken p id i).length, u) y).1 = 3 ∧ tab y = tab y := by
    refine ⟨?_, rfl⟩
    by_cases m : y = (id, i)
    swap; · rw [update_of_ne m, n]
    subst m
    rw [update_self]
    rcases tidy.spoken id i with ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, -, ⟨u, -⟩ | ⟨_, -, u⟩⟩⟩ <;> rw [u] at count ⊢ <;> simp at count ⊢ <;> omega
  have links {u w'} (st' : Seated r s z.toDesk (update fed (id, i) ((spoken p id i).length, u)) w' l tab) : (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).links = u := by
    obtain ⟨_, _, e', -, -, sat'⟩ := st'.seat _ c q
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
  have fin {u w'} (st' : Seated r s z.toDesk (update fed (id, i) ((spoken p id i).length, u)) w' l tab) : Stored r s z.toDesk (update fed (id, i) ((spoken p id i).length, u)) w' l tab st :=
    ml ▸ h.update (.inl e) rfl rfl (fun _ _ h => h) keep (ml ▸ st')
  have fed' := feed_tied (h := play r s) (h' := fun x => realHand r s (.inl (.inl x))) (ch := fun u => u.1) (wd := fun u => sheet u.2.1.1)
    (V := fun u u' => u = packed u'.1.1 st ∧ Sound r s u.1 (sheet u.2.1.1) ∧ u'.2 = l) (fun _ _ v => v.2.1) (y := (id, i)) (u := packed k st) (u' := ((k, b), l)) (by
      rintro _ ⟨⟨k, b⟩, _⟩ x ⟨rfl, so, rfl⟩
      exact (act_tied P (.reply c x 0 default) trivial so (fun st' l' => st' = st ∧ l' = _) ⟨rfl, rfl⟩ nofun).mono fun y _ y' _ ⟨q₁, q₂, d, so', q⟩ =>
        ⟨q₁, d, (q.resolve_right _root_.id).1.1 ▸ q₂, so', (q.resolve_right _root_.id).1.2⟩) e _ q ⟨rfl, so, rfl⟩ h.seated t (Nat.add_sub_cancel' count)
  rw [deferred_sync]
  dsimp only
  rw [show memoOf l fed tab (id, i) = memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 by simp only [memoOf, e, Option.elim_some],
    show (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).waiting = (spoken p id i).drop (fed (id, i)).1 from rfl]
  have last (sp') (hs : ∀ u, sp' = saidOf l (update fed (id, i) ((spoken p id i).length, u))) (a : (Option (List Four) × Record Φ) × Played Φ)
      (b' : (Option (List Four) × Record Φ) × (Lines Φ × Bool) × Pools Γ) : a.1 = b'.1 ∧ (a.2 = packed b'.2.1.1 st ∧ Sound r s a.2.1 (sheet a.2.2.1.1) ∧ b'.2.2 = l) ∧
      a.1.2.toDesk = z.toDesk ∧ Seated r s z.toDesk (update fed (id, i) ((spoken p id i).length, a.1.1)) (sheet a.2.2.1.1) l tab ∧ Tracks a.1.2 a.2.1 (sheet a.2.2.1.1) →
      (memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1).links = b'.1.1 ∧ Mirror r s ((s, a.1.2, sp', a.2), update (memoOf l fed tab) (id, i) { memoAt p (id, i) (fed (id, i)).1 (tab (id, i)).1 with waiting := [] })
        ((b'.1.2, update fed (id, i) ((spoken p id i).length, b'.1.1)), b'.2) := by
    obtain ⟨⟨a₁, a₂⟩, a₃⟩ := a; obtain ⟨_, ⟨k', b'⟩, _⟩ := b'
    intro v
    dsimp only at v
    obtain ⟨rfl, ⟨rfl, so', rfl⟩, e₂, st', t'⟩ := v
    exact ⟨links st', rfl, rfl, ⟨rfl, so', tab, e₂ ▸ fin st', hs _, memos⟩, t'⟩
  by_cases tk : i ∈ p.taken
  · rw [own_fold (bad := (· ∈ C)) hi p.order.quartets _ ((spoken p id i).take (fed (id, i)).1) _ _ (fed (id, i)).2 _ q (by simp only [saidOf, e, Option.bind_some, saidAt, if_pos tk]) fun n x hx =>
        tidy.inTurn id i _ x (by rw [List.length_take, min_eq_left count, ← List.getElem?_drop, hx]), PMF.map_comp]
    simp only [e, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, PMF.map_comp]
    exact .map (fed'.mono fun a _ b' _ v => .inl (last _ (fun _ => told _ (by simp only [saidAt, if_pos tk, List.take_append_drop, List.take_length])) a b' v))
  · have a₄ {u} := told (u := u) (saidOf l fed (id, i)) (by simp only [saidOf, e, Option.bind_some, saidAt, if_neg tk])
    simp only [update_eq_self] at a₄
    have sp : (spoken p id i).drop (fed (id, i)).1 = [] := by rw [(tidy.silent tk id).1, List.drop_nil]
    rw [sp, show List.foldlM _ _ [] = (feedAll (play r s) c p.order.quartets [] ((fed (id, i)).2, z) (packed k st)).map fun v => (s, v.1.2, saidOf l fed, v.2) from sure_map rfl, PMF.map_comp]
    rw [sp] at fed'
    simp only [sp, e, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, PMF.map_comp]
    exact .map (fed'.mono fun a _ b' _ v => .inl (last _ (fun _ => a₄) a b' v))
theorem flag_stays (u : (realBelow Φ r s).σ) (h : u.2.1.2 = true) : (∀ x, ∀ b ∈ ((realBelow Φ r s).net x u).support, b.2.2.1.2 = true) ∧ ∀ i x, ∀ b ∈ ((realBelow Φ r s).own i x u).support, b.2.2.1.2 = true := by
  refine ⟨fun x b hb => ?_, fun i x b hb => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    refine lawWith_inv (Inv := fun u : (Lines Φ × Bool) × Pools Γ => u.1.2 = true) (fun q u h v hv => ?_) _ h y hy
    rcases q with (q | q) | q
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; exact h
    · rw [(PMF.mem_support_pure_iff ..).1 hv]; simp [h]
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv; exact h
  · dsimp only at hb
    split at hb
    · rw [(PMF.mem_support_pure_iff ..).1 hb]; exact h
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; exact h
attribute [local irreducible] Prog.Same Prog.Below in
theorem real_tie (ok : Γ.OnLines) (P : ∀ s, Plays r s Φ) {τ : Testing} (n : Numbers) (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))) : RealTie r n B := by
  refine Prog.Below.pr ((Prog.Below.of_same (game_itself rfl B)).trans (Prog.Below.right _ fun x => ?_)) _
  refine (Prog.Below.of_same ((Prog.Same.sample_map ..).trans (Prog.Same.sample_map ..))).trans (.trans (Prog.Below.right _ fun s => ?_)
    (Prog.Below.of_same ((Prog.Same.sample_map ..).trans (Prog.Same.sample_map ..)).symm))
  refine .trans ?_ (Prog.Below.of_same (Prog.Same.sample_pure ..).symm)
  refine .trans (Prog.Below.right _ fun y => ?_) (Machine.until B (m := itself _ C) (f := fun _ => False) (I := Mirror r s) (mirror_net ok (P s)) mirror_own (fun _ _ _ q => q) flag_stays x
    ⟨rfl, rfl, ⟨rfl, sound_start, 0, ⟨seated_start, fun _ _ q => (by cases q), fun _ q => (by cases q)⟩, rfl, rfl⟩, tracks_start⟩)
  exact .of_same (.of_eq (by simp only [or_false, id_map']))
end Glaze.Game.Joined.OnEngine.Wire.Squares

