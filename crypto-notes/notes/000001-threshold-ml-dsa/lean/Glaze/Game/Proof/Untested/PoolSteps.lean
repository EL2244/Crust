import Glaze.Game.Proof.Untested.Plan
/-! # One pool: the steps of the honest member and the moves of the network -/
noncomputable section
namespace Glaze.Game.Untested.Proof.OnePool
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {Z α β σ : Type} (κ : Duties)

/-! ## Steps under the changed rules -/
/-- The host that takes each proof as given if proofs are not checked. -/
def trust (A : Host Γ Z) : Host Γ Z
  | .inr (.check id x), z => if κ.proofs then A (.inr (.check id x)) z else .pure (true, z)
  | y, z => A y z
def NoCheck : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.check ..) => False | _ => True
theorem lawWith_only {Q : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {ok : Q → Prop} (e : ∀ x, ok x → h x = h' x)
    (p : Prog Q R α) (hp : Only ok p) (s : σ) : lawWith h p s = lawWith h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact bind_congr_support _ _ _ fun b hb => ih b (hp b hb) s
  | ask x k ih => simp only [lawWith, e x hp.1, fun r => funext (ih r (hp.2 r))]
theorem only_each' {Q : Type} {R : Q → Type} {ok : Q → Prop} {n} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem under_trust (A : Host Γ Z) (k : Public) (i : Party Γ.ρ) : under A (κ.operate k i) = under (trust κ A) (operate k i) := by
  funext x u
  have e (p : Calls Γ (x.Ans × Vault Γ)) (hp : Only NoCheck p) : lawWith A p u.2 = lawWith (trust κ A) p u.2 :=
    lawWith_only (fun y hy => by rcases y with _ | y; rfl; cases y <;> first | rfl | exact hy.elim) p hp _
  unfold under
  cases x with
  | check id x =>
    simp only [Duties.operate, operate, ask, lawWith_map, lawWith_call, trust]
    split_ifs
    · simp only [lawWith_map, lawWith_call]
    · simp only [lawWith_pure, PMF.pure_map]
  | hash | ora | tag | prove => exact congrArg _ (e _ ⟨trivial, fun _ => trivial⟩)
  | «open» => rfl
  | join =>
    refine congrArg _ (e _ ⟨trivial, fun r => ?_⟩)
    change Only _ (ite _ _ _)
    split_ifs
    · intro d _
      change Only _ (ite _ _ _)
      split_ifs
      exacts [⟨trivial, fun _ => trivial⟩, trivial]
    · trivial
  | commit =>
    refine congrArg _ (e _ fun sd _ => ⟨trivial, fun _ => ?_⟩)
    change Only _ (each Γ.ρ.K _ >>= _)
    refine only_bind (only_each' fun n => ⟨trivial, fun r => ?_⟩) fun _ => trivial
    simp only [Prog.bind]
    split
    · exact fun _ _ => ⟨trivial, fun _ => trivial⟩
    · trivial
  | score =>
    refine congrArg _ (e _ ⟨trivial, fun r => ?_⟩)
    simp only [Prog.bind]
    split
    · exact fun _ _ => trivial
    · trivial
  | respond =>
    refine congrArg _ (e _ (only_bind (only_bind (only_each' fun l => ?_) fun _ => trivial) fun _ => trivial))
    split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial]
/-- One step of party `i` under the changed rules. -/
def kstep (A : Host Γ Z) (i : Party Γ.ρ) (x : In Γ) (s : State Γ) (z : Z) : PMF (Said Γ × State Γ × Z) :=
  (lawWith (under (trust κ A) (operate s.1 i)) (κ.control s.1 i 0 (.inr x) s.2.1) (s.2.2, z)).map fun r => (r.1.1, (s.1, r.1.2, r.2.1), r.2.2)
variable {κ} {g : Table Γ} {J : Job Γ} {Q : Plan Γ} {A : Host Γ Z} {i : Party Γ.ρ} {b : ℕ} {s : State Γ} {z : Z} {sd : B32} {y : Block Γ Drawn}
theorem serves_trust (h : Serves g J Q A i z) : Serves g J Q (trust κ A) i z := ⟨h.hash, h.twist, h.share⟩
/-- Reveal on a committed block, or on a used one if single use is not kept. -/
theorem kstep_reveal {cms sums} (h : Hashing g A z) (hs : At J Q i b (.committed (cms i)) s ∨ ¬ κ.once ∧ At J Q i b .used s)
    (hd : Drew J b sd y s) : ∃ s', kstep κ A i (.reveal J.id b cms sums) s z = .pure (.seed sd, s', z) ∧
      At J Q i b (.bound ⟨J.M, cms, sums⟩ (content g J Q b cms sums)) s' ∧ Drew J b sd y s' := by
  rcases hs with hs | ⟨no, hs, f, e, a, l⟩
  · obtain ⟨s', e', r⟩ := step_reveal (A := trust κ A) (sums := sums) h hs hd
    obtain ⟨-, f, e, a, -⟩ := hs
    refine ⟨s', .trans ?_ e', r⟩
    simp only [kstep, step, Duties.control, e, a, Option.elim_some, reduceCtorEq, and_false, if_false]
  · obtain ⟨s', e', r⟩ := step_reveal (A := trust κ A) (sums := sums) h
      (At.staged (a := .committed (cms i)) hs l rfl rfl rfl) (show Drew J b sd y (_, _, s.2.2) from hd)
    refine ⟨s', .trans ?_ e', r⟩
    simp only [kstep, step, Duties.control, e, a, Option.elim_some, no, not_false_eq_true, and_self, if_true]
/-- Prove, if the window is not tested or the sum lies in it. -/
theorem kstep_prove {ct c o n os p z'} {ok : Bool} (hs : At J Q i b (.scored ct c o) s) (hd : Drew J b sd y s) (hc : c n = some p)
    (own : os i = o n) (win : κ.window → Γ.ρ.InWindow (∑ j ∈ J.S, os j))
    (h : A (.inr (.prove J.id (number b n) ct p (o n) (y n).1.1)) z = .pure (ok, z')) :
    ∃ s', kstep κ A i (.prove J.id b n os) s z = .pure (if ok then .proved ct n (o n) else .refused, s', z') ∧
      At J Q i b (if ok then .proved ct n p os else .used) s' ∧ Drew J b sd y s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl, hd⟩
  simp only [kstep, Duties.control, e, a, hc]
  rw [if_pos ⟨own, win⟩, lawWith_seq, op_ask (β := Unit) rfl, call_ask, hd.2, Option.elim_some]
  rw [show trust κ A (.inr (.prove J.id (number b n) ct p (o n) (y n).1.1)) z = _ from h, PMF.pure_map, PMF.pure_bind]
  cases ok <;> exact PMF.pure_map ..
theorem kstep_miss {ct c o n os p} (hs : At J Q i b (.scored ct c o) s) (hc : c n = some p)
    (win : ¬ (κ.window → Γ.ρ.InWindow (∑ j ∈ J.S, os j))) : ∃ s', kstep κ A i (.prove J.id b n os) s z = .pure (.refused, s', z) := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [kstep, Duties.control, e, a, hc]
  rw [if_neg fun h => win h.2]
  exact ⟨_, PMF.pure_map ..⟩
theorem kstep_ready {id p t} (e : s.2.1.pools id = some p) (new : p.tag = none) (h : A (.inr (.tag id)) z = .pure (some t, z)) :
    kstep κ A i (.ready id) s z =
      .pure (.done, (s.1, { s.2.1 with pools := update s.2.1.pools id (some { p with tag := some t }) }, s.2.2), z) :=
  step_ready (A := trust κ A) e new h
/-- A response at a table. -/
theorem respond_eq (h : Hashing g A z) (k l id S n ct c os) (v : Vault Γ) :
    lawWith A (operate k l (.respond id S n ct c os) v) z = .pure ((modq ((v.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (v.key.share S l) +
      ∑ j ∈ S.erase l, if l < j then g.G (.mask (v.pair j) ct n) else -g.G (.mask (v.pair j) ct n), v), z) := by
  simp only [operate, masks, bind_assoc, pure_bind]
  rw [lawWith_seq, (reads_still A z).members (S := S.erase l) (f := fun j => ora (.mask (v.pair j) ct n))
    (v := fun j => g.G (.mask (v.pair j) ct n)) fun j _ => call_ora h _, PMF.pure_bind, lawWith_pure]
  congr 4
  exact sum_congr rfl fun j hj => by simp only [if_pos hj]
/-- Answer keeps the draws. -/
theorem kstep_answer {ct c n os} (h : Hashing g A z) (hs : At J Q i b (.proved ct n c os) s) (hd : Drew J b sd y s)
    (checks : κ.proofs → ∀ j ∈ J.S.erase i, A (.inr (.check J.id (number b n, j, ct, c, os j))) z = .pure (true, z)) :
    ∃ s', kstep κ A i (.answer J.id b) s z = .pure (.response (response g J Q i (number b n) ct c (y n)), s', z) ∧
      At J Q i b .used s' ∧ Drew J b sd y s' := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  refine ⟨_, ?_, At.staged hs l rfl rfl rfl, hd⟩
  simp only [kstep, Duties.control, control, e, a]
  rw [lawWith_seq, (reads_still (under (trust κ A) (operate s.1 i)) (s.2.2, z)).members (S := J.S.erase i) (v := fun _ => true)
    (f := fun j => op (.check J.id (number b n, j, ct, c, os j))) fun j hj => by
      rw [op_ask (β := Unit) rfl, call_ask, show trust κ A (.inr (.check J.id (number b n, j, ct, c, os j))) z = .pure (true, z) by
        simp only [trust]; split_ifs with p; exacts [checks p j hj, rfl], PMF.pure_map], PMF.pure_bind, if_pos (by simp)]
  simp only [op, lawWith_call_seq, under]
  rw [respond_eq (A := trust κ A) h, response, ← hs.key, show (∑ l ∈ J.S.erase i, if i < l then g.G (.mask (Q.K (min i l) (max i l)) ct (number b n))
    else -g.G (.mask (Q.K (min i l) (max i l)) ct (number b n))) = ∑ l ∈ J.S.erase i, if i < l then g.G (.mask (s.2.2.pair l) ct (number b n))
    else -g.G (.mask (s.2.2.pair l) ct (number b n)) by rw [hs.pair]]
  simp only [PMF.pure_bind, lawWith_pure, PMF.pure_map, hd.2 n, Option.elim_some]
/-- Answer is refused if a proof is checked and missing. -/
theorem kstep_deny {ct c n os} {v : Party Γ.ρ → Bool} (hs : At J Q i b (.proved ct n c os) s) (pr : κ.proofs)
    (checks : ∀ j ∈ J.S.erase i, A (.inr (.check J.id (number b n, j, ct, c, os j))) z = .pure (v j, z)) {j} (hj : j ∈ J.S.erase i) (no : v j = false) :
    ∃ s', kstep κ A i (.answer J.id b) s z = .pure (.refused, s', z) := by
  obtain ⟨hs, f, e, a, l⟩ := hs
  simp only [kstep, Duties.control, control, e, a]
  rw [lawWith_seq, (reads_still (under (trust κ A) (operate s.1 i)) (s.2.2, z)).members (S := J.S.erase i) (v := v)
    (f := fun j => op (.check J.id (number b n, j, ct, c, os j))) fun j hj => by
      rw [op_ask (β := Unit) rfl, call_ask, show trust κ A (.inr (.check J.id (number b n, j, ct, c, os j))) z = .pure (v j, z) by
        simp only [trust, if_pos pr]; exact checks j hj, PMF.pure_map], PMF.pure_bind,
    if_neg fun all => by simpa only [if_pos hj, no, Bool.false_eq_true] using all j]
  exact ⟨_, PMF.pure_map ..⟩

/-! ## Moves -/
/-- The calls of party `l`. -/
abbrev calls (P : Probe Γ) (g : Table Γ) (l : Party Γ.ρ) : Host Γ (Pools Γ) := asks g (· ∈ P.C) l
/-- A program of the network, with its result and the last state. -/
abbrev run (κ : Duties) (P : Probe Γ) (g : Table Γ) (m : Probe.Net κ Γ α) (w : Site Γ) : PMF (Option α × Site Γ) := lawWith (solo κ P g) m.run w
variable {P : Probe Γ}
theorem run_seq (m : Probe.Net κ Γ α) (f : α → Probe.Net κ Γ β) (w : Site Γ) :
    run κ P g (m >>= f) w = (run κ P g m w).bind fun r => r.1.elim (.pure (none, r.2)) fun a => run κ P g (f a) r.2 := by
  rw [run, run_bind, lawWith_seq]
  exact congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)
theorem run_move (x : Move (κ.scheme Γ)) (read : x.Reply → Option α) (w : Site Γ) :
    run κ P g (Probe.move x read) w = (solo κ P g x w).map fun r => (read r.1, r.2) := by
  change lawWith _ (read <$> call x) w = _
  rw [lawWith_map, lawWith_call]
theorem run_step (x : In Γ) (read : Said Γ → Option α) (w : Site Γ) :
    run κ P g (P.step x read) w = (kstep κ (calls P g P.i) P.i x w.1 w.2).map fun r => (read r.1, r.2) := by
  rw [Probe.step, run_move, kstep, ← under_trust]
  simp only [solo, lawWith_map, lawWith_serve', PMF.map_comp]
  rfl
theorem run_desk (l : Option (Party Γ.ρ)) (x : Ask Γ) (w : Site Γ) :
    run κ P g (Probe.desk κ l x) w = (fixed g (check l x w.2)).map fun r => (some r.1, w.1, r.2) := by
  rw [Probe.desk, run_move, solo, PMF.map_comp]; rfl
theorem run_call (l : Party Γ.ρ) (x : Ask Γ) (w : Site Γ) :
    run κ P g (Probe.desk κ l x) w = (calls P g l (.inr x) w.2).map fun r => (some r.1, w.1, r.2) := run_desk ..
theorem run_oracle (x : Ora Γ) (w : Site Γ) : run κ P g (Probe.oracle κ x) w = .pure (some (g.G x), w) := by
  rw [Probe.oracle, run_move, solo, PMF.pure_map]; rfl
theorem run_hash (x : Bytes) (w : Site Γ) :
    run κ P g (Probe.move (κ := κ) (Γ := Γ) (.oracle (.inl x)) some) w = .pure (some (g.H x), w) := by
  rw [run_move, solo, PMF.pure_map]; rfl
theorem run_obey (l : Party Γ.ρ) (p : Calls Γ α) (w : Site Γ) : lawWith (solo κ P g) (Rounds.obey (S := κ.scheme Γ) l p) w =
    (lawWith (calls P g l) p w.2).map fun r => (some r.1, w.1, r.2) := by
  induction p generalizing w with
  | ret a => simp only [Rounds.obey, lawWith, PMF.pure_map]; rfl
  | draw q k ih => simp only [Rounds.obey, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    cases x with
    | inl x =>
      change (PMF.pure (g x, w)).bind _ = ((PMF.pure (g x, w.2)).bind _).map _
      rw [PMF.pure_bind, PMF.pure_bind]
      exact ih _ w
    | inr x =>
      rw [Rounds.obey, lawWith, lawWith, solo, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 (w.1, r.2))
theorem run_det {m : Probe.Net κ Γ α} {f : α → Probe.Net κ Γ β} {w w' a} (e : run κ P g m w = .pure (some a, w')) :
    run κ P g (m >>= f) w = run κ P g (f a) w' := by rw [run_seq, e, PMF.pure_bind]; rfl
theorem run_stop {m : Probe.Net κ Γ α} {f : α → Probe.Net κ Γ β} {w w'} (e : run κ P g m w = .pure (none, w')) :
    run κ P g (m >>= f) w = .pure (none, w') := by rw [run_seq, e, PMF.pure_bind]; rfl
theorem desk_det {l : Option (Party Γ.ρ)} {x : Ask Γ} {s : State Γ} {z z' a} (e : fixed g (check l x z) = .pure (a, z')) :
    run κ P g (Probe.desk κ l x) (s, z) = .pure (some a, s, z') := by rw [run_desk, e, PMF.pure_map]
theorem step_det {x : In Γ} {read : Said Γ → Option α} {s s' : State Γ} {z z' r} (e : kstep κ (calls P g P.i) P.i x s z = .pure (r, s', z')) :
    run κ P g (P.step x read) (s, z) = .pure (read r, s', z') := by rw [run_step, e, PMF.pure_map]
theorem step_then {x : In Γ} {read : Said Γ → Option α} {f : α → Probe.Net κ Γ β} {s s' : State Γ} {z z' r}
    (e : kstep κ (calls P g P.i) P.i x s z = .pure (r, s', z')) : run κ P g (P.step x read >>= f) (s, z) =
      (read r).elim (.pure (none, s', z')) fun a => run κ P g (f a) (s', z') := by rw [run_seq, step_det e, PMF.pure_bind]
/-- A loop of steps with no draw, under an invariant that counts them. -/
theorem run_each {n : ℕ} (f : Fin n → Probe.Net κ Γ α) (I : ℕ → Site Γ → Prop)
    (one : ∀ (l : Fin n) w, I l w → ∃ a w', run κ P g (f l) w = .pure (some a, w') ∧ I (l + 1) w') {w} (h : I 0 w) :
    ∃ v w', run κ P g (each n f) w = .pure (some v, w') ∧ I n w' := by
  induction n generalizing I w with
  | zero => exact ⟨_, _, rfl, h⟩
  | succ n ih =>
    obtain ⟨a, w₁, e, h₁⟩ := one 0 w h
    obtain ⟨v, w₂, e', h₂⟩ := ih (fun l => f l.succ) (fun m => I (m + 1)) (fun l => one l.succ) h₁
    refine ⟨Fin.cons a v, w₂, ?_, h₂⟩
    change run κ P g (f 0 >>= fun a => each n (fun l => f l.succ) >>= fun v => pure (Fin.cons a v : Fin (n + 1) → α)) w = _
    rw [run_seq, e, PMF.pure_bind, Option.elim_some, run_seq, e', PMF.pure_bind]
    rfl
/-- A random change of one pool may be made before a program of the network. -/
theorem run_early {id : B32} {S : Finset (Party Γ.ρ)} (l : PMF β) (f : β → Pool Γ → Pool Γ) (comm : ∀ p c x, p.set = S →
      (served g p c x).bind (fun r => l.map fun a => (r.1, f a r.2)) = l.bind fun a => served g (f a p) c x)
    (m : Probe.Net κ Γ α) (w : Site Γ) (h : (w.2 id).map (·.set) = some S) :
    (run κ P g m w).map (·.1) = l.bind fun a => (run κ P g m (w.1, update w.2 id ((w.2 id).map (f a)))).map (·.1) := by
  let φ (z : Pools Γ) := l.map fun a => update z id ((z id).map (f a))
  have keep (i) (y) (z) (h : (z id).map (·.set) = some S) : ∀ r ∈ (calls P g i y z).support, (r.2 id).map (·.set) = some S := by
    cases y with
    | inl y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | inr y => exact checking_set g (some i, y) z h
  have desk (i) (y) (z) (h : (z id).map (·.set) = some S) :
      (calls P g i y z).bind (fun r => (φ r.2).map (r.1, ·)) = (φ z).bind (calls P g i y) := by
    cases y with
    | inl y => exact PMF.pure_bind ..
    | inr y => exact checking_early g l f comm (some i, y) z h
  have := lawWith_early (h := solo κ P g) (I := fun w => (w.2 id).map (·.set) = some S) (φ := fun w => (φ w.2).map (w.1, ·))
    (fun x w h => ?_) (fun x w h => ?_) m.run h
  · refine ext_mean fun F => ?_
    simpa only [φ, mean_bind, mean_map, mean_const] using congrArg (mean · fun r => F r.1) this
  · cases x with
    | oracle y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | corrupt y => rintro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    | ideal c y => intro r hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact checking_set g (c, _) _ h y hy
    | step i n x => intro r hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lawWith_inv (keep i) _ h y hy
  · cases x with
    | oracle y => exact ext_mean fun F => by simp [solo]
    | corrupt y => exact ext_mean fun F => by simp [solo]
    | ideal c y =>
      refine ext_mean fun F => ?_
      simpa only [φ, solo, checking, mean_bind, mean_map] using
        congrArg (mean · fun r => F (some r.1, w.1, r.2)) (checking_early g l f comm (c, y) w.2 h)
    | step i n x =>
      refine ext_mean fun F => ?_
      have := congrArg (mean · fun r => F (some r.1.1, r.1.2, r.2))
        (lawWith_early (keep i) (desk i) ((κ.scheme Γ).step i n x () w.1) h)
      simpa only [solo, mean_bind, mean_map] using this

end Glaze.Game.Untested.Proof.OnePool
