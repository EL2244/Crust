import Graupel.Adaptive.Keygen.Proof.Net.Rounds
import Graupel.Keygen.Program.Proof.Fits
/-! # Key generation on the lattice engine under adaptive corruption: starts and replies in rounds 0 to 22 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Crs Echo Coins Body Got lawD Quiet scene)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Program (rules)
open Plays (Lone)
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {t : Answers} {τ : Tosses N}
  (hN : N ≤ 128) {q₀ : Spare N} {w w' : World N} {W : Moulin.Engine.World (Far N h)} (net : Linked h q₀ w τ w' W) {s : Crs (Far N h)} {z : Lone T N F}
  {C : Finset Party}

variable (n C s) in
/-- The moves of the game, and those of the layer. -/
def leftward := engine N n C (fun e d => (call (Sum.inr (e, root d)) : Code N _)) (fun j i w => sample (begin N (string s) j i w))
  fun j i r x a w => sample (goes N j i r x a w)
variable (T F c n C s) in
def rightward := engine N n C (toss T N F c h)
  (fun j i w => if j ≠ h then sample (begin N (string s) j i w) else static T N F c h (.start h (task _)) >>= watch T N F c h i [] w)
  fun j i r x a w => if j ≠ h then sample (goes N j i r x a w) else
    static T N F c h (.reply i (heard h r) x.held 0) >>= watch T N F c h i (r :: a.dg) w
include hN net
theorem far_toss {e d b} (o : Opens e) (m : (h, e, d) ∈ w.tags) : lawWith (far T N F c n h) (toss T N F c h e d) (state n s W b z t) =
    .pure (coins (W.coin e (named N h d)), state n s W b z t) := by
  refine (lawWith_map ..).trans ((congrArg (PMF.map _) ((lawWith_call ..).trans
    (far_coin hN s W b z t (by rcases o with o | o | o <;> simp [o]) d))).trans ((PMF.pure_map ..).trans ?_))
  rw [if_pos (net.tag_iff.2 m)]; rfl
/-- Both sides read the same toss. -/
theorem toss_both {α β : Type} {e : Option Echo} {d b} (m : ∀ e' ∈ e, (h, e', d) ∈ w.tags) (f : Coins (Base N) → Code N (α × World N))
    (g : Coins (Base N) → Caller T N F c h β) :
    let x := (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h d))
    lawWith (ro (tables N)) (touched h ((e.filter Opens).elim (pure (0, 0, 1, 0)) (fun e => call (Sum.inr (e, root d))) >>= f)) (merge t τ) =
      lawWith (ro (tables N)) (touched h (f x)) (merge t τ) ∧
    lawWith (far T N F c n h) ((e.filter Opens).elim (pure (0, 0, 1, 0)) (toss T N F c h · d) >>= g) (state n s W b z t) =
      lawWith (far T N F c n h) (g x) (state n s W b z t) := by
  rcases e with _ | e
  · exact ⟨rfl, rfl⟩
  by_cases o : Opens e
  swap
  · simp only [Option.filter_some, o, decide_false, Bool.false_eq_true, if_false, Option.elim_none, pure_bind, and_self]
  simp only [Option.filter_some, o, decide_true, if_true, Option.elim_some, touched, LawfulMonad.bind_assoc]
  rw [lawWith_seq, lawWith_seq (far T N F c n h), toss_some (net.coin hN o (m _ rfl)), far_toss hN net o (m _ rfl), PMF.pure_bind,
    PMF.pure_bind]
  exact ⟨rfl, rfl⟩
theorem start_own (tr : Transports) (l : (w.runs h).length < n) : Coupled (Went n t q₀ s w.passed z) 1 0
    (lawWith (ro (tables N)) (touched h (sample (begin N (string s) h (w.runs h).length (w.fresh h)))) (merge t τ))
    (lawWith (far T N F c n h) (static T N F c h (.start h (task _)) >>= watch T N F c h (w.runs h).length [] (w'.fresh h))
      (state n s W w.passed z t)) := by
  let μ := (lawD false (Moulin.Engine.drawn (G := Far N h) h)).bind fun x =>
    (ahead ((scene (rules N N (rivals N h) 0 n) s (task _)).party h x).run).map (x, ·)
  have law : μ.map Prod.snd = ahead (code n s h) := by
    rw [code, ahead_quiet_bind (Quiet.drawn (G := Far N h) h), PMF.map_bind]
    exact congrArg _ (funext fun x => (PMF.map_comp ..).trans (PMF.map_id _))
  have new (e) : (h, e, []) ∉ (w.fresh h).tags := fun m => (net.tagged e _ m).1 rfl
  have rise (u) (m : u ∈ μ.support) : Rises (w.fresh h) (w.runs h).length u.2 := by
    obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    refine rises ((MoulinUnaided.EngineWire.shapes _ (rules N N (rivals N h) 0 n) s _ h (fun t _ => Keygen.Program.fits _ t) task_ok).1 x) ?_ y m'
    rintro e ⟨d, tag, r, last, named⟩
    obtain ⟨-, i, a, run, ⟨u, e⟩, -⟩ := net.tagged e d tag
    obtain ⟨_, _, -, -, twin⟩ := net.each i a run
    have := twin.nonce r (by rw [← e, List.getLast?_append, show d.getLast? = some r from last]; rfl)
    exact absurd (List.getElem?_eq_some_iff.1 run).1 (by rw [Sum.inl.inj (this.symm.trans named)]; exact lt_irrefl _)
  have := settle_own (c := c) (n := n) (t := t) (s := s) (z := z) hN (net.fresh_own μ.support_nonempty.some.1) (i := (w.runs h).length)
    (p := do (scene (rules N N ∅ 0 0) (string s) (task _)).party h (← OptionT.lift (Moulin.Engine.drawn (G := Base N) h))) μ Prod.snd
    (fun u => let a := opened (G := Far N h) h (task _) u.1
      let r := settled { W with runs := W.runs ++ [a] } (w.runs h).length a u.2
      lawWith (far T N F c n h) (watch T N F c h (w.runs h).length [] (w'.fresh h) r.1) (state n s r.2 w.passed z t))
    (by rw [law, Moulin.Engine.run_lift_bind]; exact (tr N _ n s h).1.law) fun u m y x e =>
      own_point hN (net.fresh_own u.1) (a := ⟨[], none, none⟩) (by simp [World.fresh]) (.inl rfl) List.suffix_rfl nofun new rfl rfl rfl e
        (fun _ => (tr N _ n s h).2 _ (law ▸ (PMF.mem_support_map_iff ..).2 ⟨u, m, rfl⟩)) (rise u m)
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ?_) this
  refine (lawWith_call_seq (far T N F c n h) ..).trans ((congrArg (PMF.bind · _) (far_start hN s W _ z t (net.len.2 ▸ l))).trans ?_)
  simp only [μ, PMF.bind_bind, PMF.bind_map, net.len.2]
  rfl
omit hN net in
theorem nonce_last {i : ℕ} {d : Digest N} {r : Heard N} (old : ∀ r ∈ d.getLast?, r.nonces h = .inl i) (new : d = [] → r.nonces h = .inl i) :
    ∀ r' ∈ (r :: d).getLast?, r'.nonces h = .inl i := fun r' m => by
  rcases d with _ | ⟨u, l⟩
  · cases m; exact new rfl
  · exact old r' (by rwa [List.getLast?_cons_cons] at m)
theorem replies {e : Option Echo} (opens : ∀ e' ∈ e, Opens e') (d : Digest N) (r : Heard N) (held : Cells) (x) :
    Replies ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h d)), 0, none⟩
      ⟨body r.body, held, 0, W.coin (e.getD .final) (named N h d), 0, x⟩ := by
  refine ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  rcases e with _ | e
  · rw [Option.getD_none, net.coin_final hN]; rfl
  · simp only [Option.filter_some, opens e rfl, decide_true, if_true, Option.elim_some, Option.getD_some]
theorem reply_own {i : ℕ} {a a' : Run N} {b e k} (run : (w.runs h)[i]? = some a) (far' : W.runs[i]? = some b)
    (twin : Triple h w.tags i a a' b) (wait : a.wait = some (e, k)) (r : Heard N) (held : Cells) (nonce : a.dg = [] → r.nonces h = .inl i) :
    Coupled (Went n t q₀ s w.passed z) 1 0 (lawWith (ro (tables N)) (touched h (sample (goes N h i r
        ⟨r.body, held, 0, (e.filter Opens).elim (0, 0, 1, 0) fun e => coins (W.coin e (named N h a.dg)), 0, none⟩ a w))) (merge t τ))
      (lawWith (far T N F c n h) (static T N F c h (.reply i (heard h r) held 0) >>= watch T N F c h i (r :: a.dg) w')
        (state n s W w.passed z t)) := by
  obtain ⟨opens, k', wait', sim⟩ := twin.live e k wait
  have law := (sim _ _ (replies hN net (fun e m => (opens e m).1) a.dg r held (if b.dg.2 = [] then none else b.rest))).law
  have four : e ≠ some .four := fun q => by rcases (opens _ q).1 with o | o | o <;> cases o
  have right := far_reply (T := T) (F := F) (c := c) (n := n) hN s W w.passed z t a.dg r held far' wait' twin.party twin.digest twin.given four
    (fun x m => (net.source x m).choose_spec.2.dealing) nonce fun e' m => net.tag_iff.2 (opens e' m).2
  rw [goes, wait, Option.elim_some]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) ((lawWith_call_seq (far T N F c n h) ..).trans
    ((congrArg (PMF.bind · _) right).trans (PMF.bind_map ..)))) ?_
  obtain ⟨_, _, shape, ranks⟩ := net.order i b e k' far' wait'
  refine settle_own hN net _ id _ (by rwa [PMF.map_id]) fun u m y v e => ?_
  exact own_point hN net run (.inr (by rw [wait]; rfl)) (List.suffix_cons ..) (nonce_last twin.nonce nonce) (net.unused run nonce)
    (b := { b with dg := named N h (r :: a.dg), rest := if b.dg.2 = [] then none else b.rest, given := 0 }) rfl twin.party rfl e
    (fun q => absurd q (List.cons_ne_nil _ _)) (rises (shape _) ranks u m)
/-- **A start or a reply** keeps the relation. -/
theorem engine_went (tr : Transports) (safe : h.party ∉ C) (y) : Coupled (Went n t q₀ s w.passed z) 1 0
    (lawWith (ro (tables N)) (touched h (leftward n s C y w)) (merge t τ))
    (lawWith (far T N F c n h) (rightward T F c n s C y w') (state n s W w.passed z t)) := by
  rcases y with j | ⟨j, i, r, held⟩
  · simp only [leftward, rightward, engine, net.length]
    split_ifs with l q
    · exact settle_other hN (net.fresh_other q) q _ _ _
    · obtain rfl := not_not.1 q
      exact start_own hN net tr l.2
    · exact touched_pure hN net
  simp only [leftward, rightward, engine, net.takes_iff]
  by_cases q : j = h
  swap
  · rw [(net.others j q).1]
    rcases ((w.runs j)[i]?.filter fun _ => j.party ∉ C) with _ | a
    · exact touched_pure hN net
    simp only [Option.elim_some, if_pos q]
    rcases a.wait with _ | ⟨e, k⟩
    · exact touched_pure hN net
    simp only [Option.elim_some]
    split_ifs with l
    · obtain ⟨left, right⟩ := toss_both (c := c) (n := n) (t := t) (s := s) (z := z) (b := w.passed) hN net (fun e' m => l.2 e' m h safe)
        (fun x => sample (goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w)) fun x => sample (goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w')
      rw [left, right]
      exact settle_other hN net q _ _ _
    · exact touched_pure hN (net.put_other q ..)
  subst q
  simp only [safe, not_false_eq_true, decide_true, ne_eq, not_true_eq_false, if_false]
  rcases run : (w.runs j)[i]? with _ | a
  · rw [List.getElem?_eq_none_iff.2 (net.len.1 ▸ List.getElem?_eq_none_iff.1 run)]
    exact touched_pure hN net
  obtain ⟨a', b, run', far', twin⟩ := net.each i a run
  have echo := twin.echo
  simp only [run', Option.filter_some, if_true, Option.elim_some, twin.dg]
  rcases wait : a.wait with _ | ⟨e, k⟩ <;> rcases wait' : a'.wait with _ | ⟨e', k'⟩ <;> rw [wait, wait'] at echo <;> cases echo
  · exact touched_pure hN net
  simp only [Option.elim_some]
  split_ifs with l
  · obtain ⟨left, right⟩ := toss_both (c := c) (n := n) (t := t) (s := s) (z := z) (b := w.passed) hN net (fun e' m => l.2 e' m j safe)
      (fun x => sample (goes N j i r ⟨r.body, held, 0, x, 0, none⟩ a w))
      fun _ => static T N F c j (.reply i (heard j r) held 0) >>= watch T N F c j i (r :: a.dg) w'
    rw [left, right]
    exact reply_own hN net run far' twin wait r held fun e => (l.1 e).1
  · have linked := net.put_own (e := none) (τ₂ := τ) (X := []) (a₂ := ⟨a.dg, none, none⟩) (a₂' := ⟨a.dg, none, none⟩) (b₂ := b) run
      (.inr (by rw [wait]; rfl)) List.suffix_rfl ⟨rfl, twin.digest, twin.party, twin.given, rfl, nofun, twin.nonce, nofun, nofun⟩ nofun
      (fun _ => .inl rfl) (fun x k q => let ⟨m, n, s, l⟩ := net.order i b x k far' q; ⟨m, n, s, fun e u => l e (u.resolve_left nofun)⟩) nofun nofun
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 far'
    rw [List.set_getElem_self] at linked
    exact touched_pure hN linked
end Graupel.Adaptive.Keygen.Net
