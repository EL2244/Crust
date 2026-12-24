import Glaze.Game.Statement.RimeKeysRuns
import Glaze.Game.Proof.Generated.SignsAfterInside
/-! # Under certified data that all honest parties loaded, a session is the session of the game with a dealt key -/
noncomputable section
namespace Glaze.Game.RimeKeys.After
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map game
open Common.Threshold Common.Threshold.Witness Function Classical JointTest Game.Run
open Finset hiding image pi
open Generated.After (later₃ step₃_later under_step inputs allows_inputs Sent)
variable {Γ : Setting} {tests : ℕ → Pair → Prop} {hides : Prop} {σ α : Type} {runs : Party Γ.ρ → ℕ} {Qa Qs Qr m : ℕ}

theorem step₃_moved (m i x) (s : (scheme₃ Γ).State) :
    (scheme₃ Γ).step i m x () (later₃^[m] s) = (fun r => (r.1, later₃^[m] r.2)) <$> (scheme₃ Γ).step i 0 x () s := by
  induction m with
  | zero => exact (id_map _).symm
  | succ m ih =>
    rw [iterate_succ_apply', step₃_later, ih, Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => by rw [iterate_succ_apply'])

variable (G : Table₄ Γ) {h : (y : _ ⊕ Ora₇ Γ.ρ) → σ → PMF (Hashes₇ Γ y × σ)} (H : ∀ z t, h (.inl z) t = .pure (G z, t)) (y : Data Γ.ρ)
/-- The resources hold the coins of the data `y`. -/
def Holds (z : Board Γ) (z' : Ideal Γ) : Prop := z.coins y = z' ∧ z.Certified y
/-- The run `m` plays the part of the run 0. -/
structure Mirrors (m : ℕ) (c : Config (scheme₇ Γ tests hides)) (c' : Config (scheme₃ Γ)) : Prop where
  state : ∀ i, ¬ c'.log.Corrupt i → (c.state i).2.2 (y, process m) = some (later₃^[m] (c'.state i))
  shared : Holds y c.shared c'.shared
  corrupt : c.log.Corrupt = c'.log.Corrupt
  seen : inputs (under y c.log) = inputs c'.log
  began : ∀ i, (∃ t, c.log.Started i m t) ↔ ∃ t, c'.log.Started i 0 t
variable {y}
theorem coins_cpl (bad c a) {z z'} (e : Holds y z z') (t : σ) : Cpl (fun r r' => r.1.1 = r'.1 ∧ Holds y r.1.2 r'.2)
    (lawWith h (board bad c (.coins y a) z) t) (ideal₂ bad c a.1 z') := by
  rw [board, if_pos e.2, lawWith_map, lawWith_sample, PMF.map_comp, e.1]
  exact Cpl.graph _ _ fun r _ => ⟨rfl, by simp, e.2⟩
include H
theorem session_cpl (bad i) {x x'} (e : ∀ r, control₇ hides i x r = (fun o => (o.elim .quiet .inner, r)) <$> op₇ (.session y x'))
    {s : (scheme₇ Γ tests hides).State} {s'} (hs : s.2.2 (y, process m) = some (later₃^[m] s')) {z z'} (hz : Holds y z z') (t : σ) :
    Cpl (fun r r' => r.1.1 = (.inner r'.1.1.1, []) ∧ r'.1.1.2 = [] ∧ r.1.2.2.2 (y, process m) = some (later₃^[m] r'.1.2) ∧ Holds y r.2.1 r'.2)
      (lawWith (Common.under h ((scheme₇ Γ tests hides).link bad i)) ((scheme₇ Γ tests hides).step i m x () s) (z, t))
      (lawWith (desk G bad i) ((scheme₃ Γ).step i 0 x' () s') z') := by
  have notes : Leaves (·.1.2 = []) ((scheme₃ Γ).step i 0 x' () s') := by
    dsimp only
    split_ifs
    exacts [rfl, leaves_map _ _ (leaves_all _ fun _ => rfl)]
  have later := step₃_moved m i x' s'
  generalize (scheme₃ Γ).step i 0 x' () s' = p at notes later
  change Cpl _ (lawWith _ (_ <$> (control₇ hides i x _).serve _ _) _) _
  rw [e, serve_map, op₇, serve_call, operate₇, hs, Option.elim_some, later, via_map, lawWith_map, lawWith_map, lawWith_map, lawWith_map,
    PMF.map_comp, PMF.map_comp, PMF.map_comp, lawWith_via]
  refine Cpl.map_left (((cpl_run (Rel := fun u z' => Holds y u.1 z') (ok := fun _ => True) ?_ p (only_all p) hz).right
    (lawWith_leaves notes z')).imp ?_)
  · rintro (o | a) ⟨z, t⟩ z' - hz
    · simp only [lawWith_call, Common.under, Scheme.link, lawWith_map, H, PMF.pure_map]
      exact Coupled.pure ⟨rfl, hz⟩
    · simp only [ask₇, lawWith_call, Common.under, Scheme.link, desk, sample, fixed, PMF.bind_pure]
      exact Cpl.map_left (coins_cpl bad (some i) a hz t)
  · rintro ⟨r, u⟩ ⟨_, z'⟩ ⟨⟨rfl, hz⟩, n⟩
    exact ⟨rfl, n, by simp, hz⟩

/-- One step of a session. -/
theorem step_cpl {i x x'} (e : ∀ r, control₇ hides i x r = (fun o => (o.elim .quiet .inner, r)) <$> op₇ (.session y x'))
    (left : x.isLeft = x'.isLeft) (seen : ∀ (w : Log (scheme₇ Γ tests hides)) (w' : Log (scheme₃ Γ)) o, inputs (under y w) = inputs w' →
      inputs (under y (w.add (.step i m x (.inner o) []))) = inputs (w'.add (.step i 0 x' o [])))
    {c : Config (scheme₇ Γ tests hides)} {c'} (mi : Mirrors y m c c')
    (allows : (model₇ Γ tests hides runs Qa Qs Qr).allows c.log i m x ↔ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x') (t : σ) :
    Cpl (fun r r' => (r.1 = none ∧ r'.1 = none ∨ ∃ o, r.1 = some (.inner o, []) ∧ r'.1 = some (o, [])) ∧ Mirrors y m r.2.1 r'.2)
      (Common.under h (model₇ Γ tests hides runs Qa Qs Qr).answer (.step i m x) (c, t)) (game G (model₃ Γ Qa Qs Qr) (.step i 0 x') c') := by
  have same : (¬ c.log.Corrupt i ∧ (model₇ Γ tests hides runs Qa Qs Qr).allows c.log i m x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i m t)) ↔
      ¬ c'.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t) := by
    simp only [mi.corrupt, allows, left, ← not_exists (p := Log.Started _ _ _), mi.began]
  by_cases ok : ¬ c'.log.Corrupt i ∧ (model₃ Γ Qa Qs Qr).allows c'.log i 0 x' ∧ (x'.isLeft → ∀ t, ¬ c'.log.Started i 0 t)
  · rw [under_step _ _ _ _ (same.2 ok), game_step G _ _ ok, turn, mi.corrupt, PMF.map_bind]
    refine Cpl.draw _ fun _ _ => Coupled.map ((session_cpl G H _ i e (mi.state i ok.1) mi.shared t).imp ?_)
    rintro ⟨⟨_, s⟩, z, t⟩ ⟨⟨⟨o, _⟩, s'⟩, z'⟩ ⟨rfl, rfl, hs, hz⟩
    refine ⟨.inr ⟨o, rfl, rfl⟩, fun j good => ?_, hz, ?_, seen _ _ _ mi.seen, fun j => ?_⟩
    · by_cases e : j = i
      · subst e; simpa using hs
      · simpa only [update_apply, if_neg e] using mi.state j fun b => good (List.mem_cons_of_mem _ b)
    · funext j; simpa [Log.Corrupt, Log.add] using congrFun mi.corrupt j
    · have := mi.began j
      simp only [Log.Started, Log.add, List.mem_cons, exists_or, Event.step.injEq] at this ⊢
      refine or_congr ?_ this
      rcases x with x | x <;> rcases x' with x' | x' <;> simp at left ⊢
  · simp only [Common.under, game, Model.answer, if_neg ok, if_neg (mt same.1 ok), lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨.inl ⟨rfl, rfl⟩, mi⟩
theorem inside_cpl {p} (x u c') (hx : Sent x) (mi : Mirrors y (Nat.pair p (0 + 2)) u.1 c') :
    Cpl (fun r r' => r.1 = r'.1 ∧ Mirrors y (Nat.pair p (0 + 2)) r.2.1 r'.2)
      (lawWith (Common.under h (model₇ Γ tests hides runs Qa Qs Qr).answer) (inside p y x) u) (game G (model₃ Γ Qa Qs Qr) x c') := by
  obtain ⟨c, t⟩ := u
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨i, a⟩
  · simp only [inside, lawWith_call, Common.under, Model.answer, lawWith_map, H, PMF.pure_map]
    exact Coupled.pure ⟨rfl, mi⟩
  · obtain ⟨rfl, hx⟩ := hx
    rcases x with x | x
    · obtain ⟨r, rfl⟩ := hx _ rfl
      simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G H (c := c) ?_ ?_ ?_ mi ?_ t).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ => rfl, rfl, fun _ _ _ => id, Iff.rfl, by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
    · simp only [inside, lawWith_map, lawWith_call]
      refine Cpl.map_left ((step_cpl G H (c := c) ?_ ?_ (fun _ _ _ e => ?_) mi ?_ t).imp fun r r' e => ⟨?_, e.2⟩)
      exacts [fun _ => rfl, rfl, by simpa [inputs, under, Log.add] using e, allows_inputs mi.seen i (Nat.pair p (0 + 2)) 0 x,
        by rcases e.1 with ⟨a, b⟩ | ⟨o, a, b⟩ <;> simp only [a, b]]
  · exact hx.elim
  · simp only [inside, lawWith_call, Common.under, Model.answer, game, show c.log.Corrupt = _ from mi.corrupt]
    split_ifs
    · simp only [lawWith_map, fixed_map, PMF.map_comp, sample, fixed, PMF.bind_pure]
      exact Coupled.map ((coins_cpl _ i a mi.shared t).imp fun r r' e => ⟨congrArg some e.1, mi.state, e.2, mi.corrupt, mi.seen, mi.began⟩)
    · simp only [lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, mi⟩
/-- **Each result of the session in the game with a dealt key can come under the certified data.** -/
theorem inside_mem {p} {q : Prog (Move (scheme₃ Γ)) Move.Reply α} (hq : Only Sent q) {u c'} (mi : Mirrors y (Nat.pair p (0 + 2)) u.1 c') {a}
    (ha : a ∈ ((lawWith (game G (model₃ Γ Qa Qs Qr)) q c').map (·.1)).support) :
    ∃ u', (a, u') ∈ (lawWith (Common.under h (model₇ Γ tests hides runs Qa Qs Qr).answer) (q.via (inside p y)) u).support ∧ u'.1.shared.Certified y := by
  have e := Cpl.map_eq (f := fun r => (r.1, r.2.1.shared.Certified y)) (f' := fun r => (r.1, True))
    ((cpl_run (inside_cpl (runs := runs) (Qa := Qa) (Qs := Qs) (Qr := Qr) G H) q hq mi).imp fun _ _ e => Prod.ext e.1 (eq_true e.2.shared.2))
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
  obtain ⟨r', hr', e⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
  exact ⟨r'.2, by rw [lawWith_via, ← show r'.1 = r.1 from e]; exact hr', of_eq_true e'⟩

end Glaze.Game.RimeKeys.After
