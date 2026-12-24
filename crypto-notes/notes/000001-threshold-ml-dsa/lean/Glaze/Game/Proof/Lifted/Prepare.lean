import Glaze.Game.Proof.Lifted.Steps
/-! # The controls over the argument: one pool, from the coins to Commit -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Lift
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Glaze.Game.Run OnePool
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {κ : Duties} {P : Probe Γ} {G : Table₄ Γ} {k : Public} {d : Deal Γ.ρ} {K : Party Γ.ρ → Party Γ.ρ → B32} {id : B32}

theorem run_still {n : ℕ} (f : Fin n → Probe.Net₃ κ Γ α) (q : Fin n → PMF α) (w : Site₃ Γ) (e : ∀ i, run₃ κ P G (f i) w = (q i).map fun a => (some a, w)) :
    run₃ κ P G (each n f) w = (each n q).map fun a => (some a, w) := by
  induction n with
  | zero => exact (PMF.pure_map (fun a => (some a, w)) Fin.elim0).symm
  | succ n ih =>
    change run₃ κ P G (f 0 >>= fun a => each n (fun l => f l.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α)) w = _
    rw [run_seq₃, e, each_succ_pmf, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [Function.comp, Option.elim_some, run_seq₃, ih _ _ fun i => e i.succ, PMF.bind_map, PMF.map_comp]
    rfl
theorem run_map (f : α → β) (m : Probe.Net₃ κ Γ α) (w : Site₃ Γ) : run₃ κ P G (f <$> m) w = (run₃ κ P G m w).map fun r => (r.1.map f, r.2) := by
  rw [← bind_pure_comp, run_seq₃]
  exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)
/-- One of the steps 2 to 6, where the member draws `a`. -/
theorem run_middle {x} (hx : Middle id x) {read : Said₂ Γ → Option α} {f : α → Probe.Net₃ κ Γ β} {s R kp z p} (hp : R id = some p) {A : Type} {l : PMF A}
    {y : A → Said₂ Γ} {p' : A → Round Γ} {v : A → α} (next : lawWith (host κ P G (fun _ => none) P.i) (p.next (trOf G.two s.1) s.2.2.pair P.i x) ((kp, none), z) =
      l.map fun a => (some (y a, p' a), (kp, none), z)) (reads : ∀ a, read (y a) = some (v a)) :
    run₃ κ P G (P.step₃ x read >>= f) (((s, R), kp), z) = l.bind fun a => run₃ κ P G (f (v a)) (((s, update R id (some (p' a))), kp), z) := by
  rw [run_seq₃, run_step₃ x (by rintro _ _ rfl; exact hx), move_eq _ x (by rintro _ _ _ _ rfl; exact hx) (by rintro _ _ _ _ rfl; exact hx),
    move_middle (.inl ⟨rfl, trivial⟩) hx hp]
  erw [next]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def, Run.after, Option.elim_some, reads]
theorem run_sure {x} (hx : Middle id x) {read : Said₂ Γ → Option α} {f : α → Probe.Net₃ κ Γ β} {s R kp z p} (hp : R id = some p)
    {y p' v} (next : lawWith (host κ P G (fun _ => none) P.i) (p.next (trOf G.two s.1) s.2.2.pair P.i x) ((kp, none), z) =
      .pure (some (y, p'), (kp, none), z)) (reads : read y = some v) :
    run₃ κ P G (P.step₃ x read >>= f) (((s, R), kp), z) = run₃ κ P G (f v) (((s, update R id (some p')), kp), z) :=
  (run_middle hx hp (l := .pure ()) (y := fun _ => y) (p' := fun _ => p') (v := fun _ => v) (by rw [next, PMF.pure_map]) fun _ => reads).trans (PMF.pure_bind ..)
theorem cpl_rw {γ : Type} {Rel : α → γ → Prop} {p p' q} (e : p = p') (c : Cpl Rel p' q) : Cpl Rel p q := e ▸ c
/-- Commit, with the seed of the pads. -/
theorem commit_cpl {Z : Type} {g : Table Γ} {J : Job Γ} {Q : Plan Γ} {A : Host Γ Z} {i b s z} (h : Serves g J Q A i z) (hb : b < J.B) (hs : At J Q i b .fresh s) :
    Cpl (fun r y => r.1 = .commit (g.G (.padCommit J.id i b y.1)) (fun n => cells (image Q.k.1.2 (y.2 n).2) + g.G (.cellPad J.id i b y.1 n)) ∧
      At J Q i b (.committed (g.G (.padCommit J.id i b y.1))) r.2.1 ∧ Drew J b y.1 y.2 r.2.1 ∧ r.2.2 = z)
      (step A i (.inr (.commit J.id b)) s z) ((Common.unif B32).bind fun sd => (nonces J Q i b).map (sd, ·)) := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [step, control, e, a, hb, ne_eq, reduceCtorEq, not_false_eq_true, and_self, if_true, op, lawWith_call_seq, under, operate,
    lawWith_sample_seq, PMF.map_bind, PMF.bind_bind]
  refine Cpl.draw _ fun sd _ => Cpl.map_right ?_
  rw [lawWith_seq, call_ora h.hash, PMF.pure_bind, lawWith_seq, lawWith_each_still _ _ (fun n => (committed Γ.ρ Q.k.1.2 (Γ.Δ.rest Q.d J.S i)
    (Q.e i (number b n)) (Q.ω (number b n) i)).map fun d => (some d, cells (image Q.k.1.2 d.2) + g.G (.cellPad J.id i b sd n))) z fun n => ?_]
  · simp only [← Subgaussian.pi_eq_each, Subgaussian.pi_map, PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, lawWith_pure,
      PMF.pure_map, PMF.pure_bind, nonces]
    refine (Cpl.self _).bind_left ?_
    rintro y _ ⟨rfl, -⟩
    refine Coupled.pure ⟨rfl, At.staged hs l rfl rfl rfl, ⟨update_self .., fun n => ?_⟩, rfl⟩
    have ex : ∃ m : Fin Γ.ρ.K, (J.id, number b n) = (J.id, number b m) := ⟨n, rfl⟩
    have : ex.choose = n := Fin.ext (Nat.add_left_cancel (congrArg Prod.snd ex.choose_spec)).symm
    simp only [dif_pos ex, this]
  · obtain ⟨w, hw, wi⟩ := h.twist _ (number_lt hb n)
    rw [lawWith_seq, call_ask, hw, PMF.pure_bind]
    simp only [hs.listed _ (number_lt hb n), wi, hs.key, rest_heldBy, hs.pub, PMF.map_comp]
    rw [lawWith_sample_seq]
    exact congrArg _ (funext fun d => by rw [lawWith_seq, call_ora h.hash, PMF.pure_bind]; rfl)

variable (κ P G k d K id)
/-- The message is approved, and the name is new. -/
def Fresh₃ (w : Site₃ Γ) : Prop := Approved (job P id) k d K P.i w.1.1.1 ∧ w.1.1.1.2.1.pools id = none ∧ w.2.coins id = none
abbrev Mades (Γ : Setting) := Party Γ.ρ → Option Made
/-- The commitments of the cheaters. -/
def madeCode : Run.Code₄ Γ (Mades Γ) :=
  forMembers P.C none fun l => if κ.proofs then some <$> argued (commitPool id l 1 fun _ => (⟨0, 0, 0, 0⟩, 0)) else pure none
def coinAt (x : Fin (1 * Γ.ρ.K) → Coin) (n : ℕ) : Coin := if h : n < 1 * Γ.ρ.K then x ⟨n, h⟩ else 0
/-- The point at which the seed of the toss is read. -/
def listAt (made : Mades Γ) (root : Dig) (s : B32) (cms : Party Γ.ρ → Dig) : Party Γ.ρ → Option (Dig × Dig × B32) :=
  onSet P.S fun l => (if l ∈ P.C then (made l).elim 0 (·.tree.top) else root, cms l, update (0 : Party Γ.ρ → B32) P.i s l)
def seedOf (made : Mades Γ) (root : Dig) (s : B32) : Dig :=
  G.two.G (.toss (trOf G.two k) id (listAt P made root s fun l => G.two.G (.tossCommit id l (update (0 : Party Γ.ρ → B32) P.i s l))))
def plan (seed : Dig) (e : Fin (1 * Γ.ρ.K) → Run.Listed) (x : Fin (1 * Γ.ρ.K) → Coin) : Plan Γ :=
  ⟨k, d, K, seed, fun _ n => (numbered e n).getD (blank, 0), fun n l => G.two.G (.tossOut seed l n), fun n _ => (coinAt x n).1⟩
/-- The pool at the honest member follows the plan. -/
def Pooled (Q : Plan Γ) (made : Mades Γ) (R : Rounds Γ) (kp : Kept) : Prop := (∀ n l, Q.ω n l = G.two.G (.tossOut Q.t l n)) ∧
  ∃ p, R id = some p ∧ p.set = P.S ∧ p.seed = Q.t ∧ p.lam = G.two.G (.link Q.t) ∧ (∀ l ∈ P.C, (p.lines l).1 = (made l).elim 0 (·.tree.top)) ∧
    (∀ n < 1 * Γ.ρ.K, p.links n = (p.coins n).link p.lam ∧ (p.coins n).1 = Q.u n P.i) ∧ Run.Keeps G (job P id) Q P.i p.own.1 p.coins kp
/-- The draws up to Commit, before `F`. -/
def drawLaw (F : Mades Γ → Plan Γ → B32 × Block Γ Drawn → PMF (Option β)) : PMF (Option β) :=
  (fixed G (madeCode κ P id)).bind fun made => (each _ fun _ => Γ.ρ.values).bind fun x =>
    (each _ fun _ => listed (Γ.Δ.shape (Γ.Δ.rest d P.S P.i))).bind fun e => if ∀ n, (e n).1.Fits then
      (fixed G.three (commitPool id P.i 1 (leafAt (J := job P id) (coinAt x) e))).bind fun m => (Common.unif B32).bind fun s =>
        let Q := plan G k d K (seedOf P G k id made m.tree.top s) e x
        ((Common.unif B32).bind fun sd => (nonces (job P id) Q P.i 0).map (sd, ·)).bind (F made Q)
    else .pure none
variable {κ P G k d K id}
theorem Pooled.serves {Q made R kp} (h : Pooled P G id Q made R kp) (os pair sent o z) :
    Serves G.two.low (job P id) Q (mid (host κ P G os P.i) P.i pair sent) P.i (R, (kp, o), z) :=
  let ⟨ω, _, e, _, seed, _, _, c, _⟩ := h
  ⟨mid_hash _, fun n _ => ⟨_, mid_twist e n, by rw [ω, seed]⟩, fun n hn => (c n hn).2 ▸ mid_share e n⟩
theorem pair_eq {st : Captured (κ.scheme₃ Γ)} (hst : ∀ l ∈ P.C, st l = some ((dealt k d K l, fun _ => none), 0, fun _ => none)) {l} (hl : l ∈ P.C) :
    P.pair κ st l = K (min P.i l) (max P.i l) := by
  rw [Probe.pair, hst l hl, min_comm, max_comm]; rfl
theorem prepare_cpl (size : #P.S = Γ.ρ.T) (ls : Γ.Δ.listed P.S) (mem : P.i ∈ P.S) (other : P.j ∈ P.C) (few : 1 * Γ.ρ.K < 2 ^ 16)
    {st : Captured (κ.scheme₃ Γ)} (hst : ∀ l ∈ P.C, st l = some ((dealt k d K l, fun _ => none), 0, fun _ => none))
    {rest : Probe.Prepared Γ → Probe.Net₃ κ Γ β} {F : Mades Γ → Plan Γ → B32 × Block Γ Drawn → PMF (Option β)} (h : ∀ made ∈ (fixed G (madeCode κ P id)).support, ∀ (Q : Plan Γ) (y : B32 × Block Γ Drawn) s R kp z, Q.k = k → Q.d = d → Q.K = K →
      At (job P id) Q P.i 0 (.committed (G.two.low.G (.padCommit id P.i 0 y.1))) s → Drew (job P id) 0 y.1 y.2 s → Pooled P G id Q made R kp →
      Cpl (fun r o => r.1 = o) (run₃ κ P G (rest (made, Q.t, G.two.low.G (.padCommit id P.i 0 y.1),
        fun n => cells (image k.1.2 (y.2 n).2) + G.two.low.G (.cellPad id P.i 0 y.1 n))) (((s, R), kp), z)) (F made Q y))
    {w : Site₃ Γ} (fresh : Fresh₃ P k d K id w) :
    Cpl (fun r o => r.1 = o) (run₃ κ P G (P.prepare₃ κ st (trOf G.two k) id >>= rest) w) (drawLaw κ P G k d K id F) := by
  obtain ⟨⟨⟨⟨k', l₀, v⟩, R⟩, kp⟩, z⟩ := w
  obtain ⟨ap, new, free⟩ := fresh
  obtain rfl : k = k' := ap.pub.symm
  change Approved (job P id) k d K P.i (k, l₀, v) at ap
  change l₀.pools id = none at new
  change z.coins id = none at free
  have out : P.i ∉ P.C := notMem_erase _ _
  have ro (w : Site₃ Γ) := reads_option (solo₃ κ P G) w
  have signs {A : Type} [AddCommGroup A] (f : B32 → Party Γ.ρ → A) :
      signed P.S P.i (fun l => if l ∈ P.C then f (P.pair κ st l) l else 0) = signed P.S P.i fun l => f (v.pair l) l :=
    sum_congr rfl fun l hl => by simp only [if_pos (show l ∈ P.C from hl), pair_eq hst hl, show v.pair = _ from ap.pair]
  rw [Probe.prepare₃, drawLaw]
  simp only [LawfulMonad.bind_assoc]
  rw [run_seq₃, forMembers, run_still _ (fun l => fixed G (if l ∈ P.C then (if κ.proofs then some <$> argued
    (commitPool id l 1 fun _ => (⟨0, 0, 0, 0⟩, 0)) else pure none) else pure none)) _ fun l => ?one, ← fixed_each, PMF.bind_map]
  case one =>
    split_ifs
    · rw [run_map, run_proof, fixed_map, fixed_argued, PMF.map_comp, PMF.map_comp]; rfl
    all_goals exact (PMF.pure_map (fun a => (some a, _)) none).symm
  refine Cpl.draw _ fun made hm => ?_
  rw [Function.comp, Option.elim_some, run_det₃ ((ro _).each fun n => (ro _).members
    (v := fun l => G.two.G (.pads (P.pair κ st l) id (min P.i l) (max P.i l) n)) fun l _ => run_pool _ _)]
  generalize hn : (fun n => (Pi.single P.j (if h : n < 1 * Γ.ρ.K then signed P.S P.i _ else 0) : Party Γ.ρ → Coin)) = named
  have sum (n) (lt : n < 1 * Γ.ρ.K) : ∑ l ∈ P.S, named n l = signed P.S P.i fun l => G.two.G (.pads (v.pair l) id (min P.i l) (max P.i l) n) := by
    rw [← hn]
    dsimp only
    rw [sum_pi_single', if_pos (mem_C.1 other).2, dif_pos lt]
    exact signs fun key l => G.two.G (.pads key id (min P.i l) (max P.i l) n)
  clear hn
  let c : Coins Γ := { set := P.S, blocks := 1, last := P.i, named }
  have make : run₃ κ P G (Probe.move₃ (.ideal none ⟨.make id P.S 1 P.i named, rfl⟩) (·)) ((((k, l₀, v), R), kp), z) =
      .pure (some (), (((k, l₀, v), R), kp), { z with coins := update z.coins id (some c) }) := by
    rw [run_move₃, solo₃]
    simp only [ideal₂, free, size, few, mem, out, not_false_eq_true, and_self, if_true]
    erw [PMF.pure_map, PMF.pure_map]
  rw [run_det₃ make, run_seq₃, run_step₃ _ (by simp), move_eq _ _ (by nofun) (by nofun)]
  erw [move_join (J := job P id) (.inl ⟨rfl, trivial⟩) (L := host κ P G fun _ => none)
    ((low₃_take (os := fun _ => none) ..).trans ((congrArg _ (ideal_take (c := c) (update_self ..) mem (notMem_empty _))).trans (PMF.map_comp ..))) mem ls new ap.key]
  change Cpl _ (PMF.bind (PMF.map _ (PMF.bind (PMF.bind (each _ fun _ => Γ.ρ.values) _) _)) _) _
  simp only [PMF.map_bind, PMF.bind_bind]
  refine Cpl.draw _ fun (x : Fin (1 * Γ.ρ.K) → Coin) hx => ?_
  erw [PMF.pure_bind]
  have coins : padded G.two id P.S (1 * Γ.ρ.K) v.pair P.i
      (fun n => (if h : n < 1 * Γ.ρ.K then update (named n) P.i (x ⟨n, h⟩ - ∑ l ∈ P.S, named n l) else 0) P.i) = coinAt x := funext fun n => by
    rw [padded, coinAt]
    split_ifs with lt
    · rw [update_self, sum n lt, sub_add_cancel]
    · rfl
  refine Cpl.draw _ fun e he => ?_
  erw [coins]
  generalize ({ coins := update (update z.coins id (some c)) _ _, bound := z.bound, proved := z.proved } : Ideal Γ) = z₁
  by_cases fits : ∀ n, (e n).1.Fits
  swap
  · simp only [seated, if_neg fits, PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure rfl
  rw [if_pos fits, if_pos fits]
  rw [show host κ P G (fun _ => none) P.i (.inr (.commit _ _)) _ = _ from low₃_commit (os := fun _ => none) ..]
  simp only [reduceCtorEq, if_false, PMF.map_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def, update_self]
  refine Cpl.draw _ fun m made' => Cpl.draw _ fun sec _ => ?_
  refine Cpl.draw_left _ fun sec' _ => ?_
  simp only [seated, if_pos fits, Function.comp_def, Option.elim_some]
  rw [run_det₃ ((ro _).members (v := fun l => ((made l).elim 0 (·.tree.top), G.two.G (.tossCommit id l 0), G.two.G (.checkCommit id l 0))) fun l _ =>
    (run_det₃ (run_pool _ _)).trans (run_det₃ (run_pool _ _)))]
  generalize hl : (fun l => if l ∈ P.C then ((made l).elim 0 (·.tree.top), G.two.G (.tossCommit id l 0), G.two.G (.checkCommit id l 0))
    else (first G.two (job P id) (coinAt x) P.i (e, m.tree.top, sec, sec')).own) = lines
  have line (l) (h : l ∈ P.S) : lines l = (if l ∈ P.C then (made l).elim 0 (·.tree.top) else m.tree.top,
      G.two.G (.tossCommit id l (update (0 : Party Γ.ρ → B32) P.i sec l)), G.two.G (.checkCommit id l (update (0 : Party Γ.ρ → B32) P.i sec' l))) := by
    rw [← hl]
    by_cases c : l = P.i
    · subst c; simp only [if_neg out]; rw [update_self, update_self]; rfl
    · simp only [if_pos (mem_C.2 ⟨c, h⟩)]; rw [update_of_ne c, update_of_ne c]; rfl
  refine cpl_rw (run_sure (id := id) (by rfl) (update_self ..) (next_two rfl (by rw [← hl]; exact if_neg out) fun _ _ => PMF.pure_map ..) rfl) ?_
  refine cpl_rw (run_sure (id := id) (by rfl) (update_self ..) (next_three rfl fun l h => (congrArg (·.2.1) (line l h)).symm) rfl) ?_
  have seed : G.two.G (.toss (trOf G.two k) id (onSet P.S fun l => ((lines l).1, (lines l).2.1, update (0 : Party Γ.ρ → B32) P.i sec l))) =
      seedOf P G k id made m.tree.top sec := congrArg (fun l => G.two.G (.toss _ _ l)) (funext fun l => by
    by_cases h : l ∈ P.S
    · simp only [listAt, onSet, if_pos h, line l h]
    · simp only [listAt, onSet, if_neg h])
  simp only [tossed₂, first, update_idem]
  rw [seed]
  generalize seedOf P G k id made m.tree.top sec = t at seed
  generalize hlam : G.two.G (.link t) = lam
  generalize hL : (List.range (1 * Γ.ρ.K)).map (fun n => (coinAt x n).link lam) = L
  have link (n) (lt : n < 1 * Γ.ρ.K) : L.getD n 0 = (coinAt x n).link lam := by rw [← hL]; simp [show n < Γ.ρ.K by omega]
  have back : (List.range (1 * Γ.ρ.K)).map (L.getD · 0) = L := (List.map_congr_left fun n hn => link n (List.mem_range.1 hn)).trans hL
  refine cpl_rw (run_sure (id := id) (by rfl) (update_self ..) (by rw [Round.next, if_pos rfl]; rfl) rfl) ?_
  refine cpl_rw (run_middle (id := id) (by rfl) (update_self ..) (next_five rfl fun l h => (congrArg (·.2.2) (line l h)).symm) fun _ => rfl) ?_
  refine Cpl.draw_left _ fun salt _ => ?_
  rw [run_det₃ (run_pool _ _), seed, run_det₃ (run_pool _ _), run_det₃ (run_pool _ _),
    run_det₃ ((ro _).members (v := fun l => G.two.G (.checkPad (P.pair κ st l) id _ (min P.i l) (max P.i l))) fun l _ => run_pool _ _),
    signs fun key l => G.two.G (.checkPad key id _ (min P.i l) (max P.i l)),
    run_det₃ ((ro _).members (v := fun l => G.two.G (.shareCommit id l _ 0)) fun l _ => run_pool _ _)]
  simp only [shareOf, update_idem]
  rw [back, sum_eq_zero (s := univ) fun (n : Fin (1 * Γ.ρ.K)) _ => ?zero, zero_add]
  case zero =>
    have := sum_check {()} (fun _ => coinAt x n) lam
    simp only [sum_singleton] at this
    rw [link n n.2]
    exact this _ (by rw [coinAt, dif_pos n.2]; exact sound_values hx n)
  generalize signed P.S P.i (fun l => G.two.G (.checkPad (v.pair l) id _ (min P.i l) (max P.i l))) = share
  refine cpl_rw (run_sure (id := id) (by rfl) (update_self ..) (by rw [Round.next, if_pos ⟨rfl, if_neg out⟩]; rfl) rfl) ?_
  rw [run_seq₃, run_step₃ _ (by nofun), move_eq _ _ (by nofun) (by nofun),
    move_seven (id := id) (.inl ⟨rfl, trivial⟩) (update_self ..) (update_self ..) (next_seven rfl fun l h => ?opens) (fun _ => if_pos ?sum)
      (by dsimp only; split_ifs <;> simp), PMF.pure_map, PMF.pure_bind]
  case opens =>
    by_cases c : l = P.i
    · subst c; rw [update_self]; exact (if_neg out).symm
    · rw [update_of_ne c]; exact (if_pos (mem_C.2 ⟨c, h⟩)).symm
  case sum =>
    dsimp only
    rw [sum_S mem, update_self, sum_congr rfl fun l h => by rw [update_of_ne (mem_C.1 h).1], sum_pi_single', if_pos other, add_neg_cancel]
  dsimp only [Option.elim_some]
  simp only [update_idem]
  let Q := plan G k d K t e x
  have entry (n) (lt : n < 1 * Γ.ρ.K) : numbered e n = some (Q.e P.i n) := by simp only [Q, plan]; rw [numbered, dif_pos lt]; rfl
  have shape (n) (hn : n < 1 * Γ.ρ.K) : (leafAt (J := job P id) (coinAt x) e n).1.κ = Γ.Δ.shape (Γ.Δ.rest d P.S P.i) := by
    rw [← pi_eq_each, PMF.mem_support_iff, pi_apply, prod_ne_zero_iff] at he
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff ..).2 (he ⟨n, hn⟩ (mem_univ _)))
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    obtain ⟨_, -, he⟩ := (PMF.mem_support_bind_iff ..).1 he
    have he := (PMF.mem_support_pure_iff ..).1 he
    rw [leafAt, leaves, numbered, dif_pos hn]
    exact congrArg (·.1.κ) he
  generalize hR : update R id _ = R'
  have pooled : Pooled P G id Q made R' (update kp.1 id 1, update kp.2 id (some m)) := ⟨fun _ _ => rfl, _, hR ▸ update_self .., rfl, rfl, hlam.symm,
    fun l h => (congrArg (·.1) (line l (mem_C.1 h).2)).trans (if_pos h), fun n lt => ⟨link n lt, rfl⟩, update_self .., _, m, update_self .., made', rfl,
    fun n lt => ⟨by beta_reduce; rw [leaves, entry n lt]; rfl, (shape n lt).trans (shape 0 (lt_of_le_of_lt n.zero_le lt)).symm⟩⟩
  rw [run_seq₃, run_block (x' := .commit id 0) (F := .inner) (sent := fun _ => none) (by nofun) _ _ (by simp only [Duties.step₂, outer, via_map, via_call]),
    PMF.bind_map]
  have c := commit_cpl (b := 0) (serves_trust (κ := kept κ) (pooled.serves (κ := κ) (fun _ => none) v.pair (fun _ => none) none z₁)) one_pos
    (s := (k, { approved := l₀.approved, pools := update l₀.pools id (some { set := P.S, blocks := 1, tag := some t }) },
      { v with listed := fun y => if y.1 = id then numbered e y.2 else v.listed y }))
    ⟨⟨rfl, ap.approved, ap.key, ap.pair, fun n lt => (if_pos rfl).trans (entry n lt)⟩, _, update_self .., rfl, fun _ _ => rfl⟩
  refine Eq.mp (congrArg _ ((PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.bind_map ..)))) (c.bind ?_)
  rintro ⟨_, s', _⟩ y ⟨rfl, a, dr, rfl⟩
  exact h made hm Q y s' _ _ _ rfl rfl rfl a dr pooled

end Glaze.Game.Untested.Proof.Lift
