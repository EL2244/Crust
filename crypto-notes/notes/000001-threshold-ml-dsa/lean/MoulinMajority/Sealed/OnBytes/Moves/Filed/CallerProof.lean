import MoulinMajority.Sealed.OnBytes.Moves.Filed.CallerStatement
import MoulinMajority.Sealed.OnBytes.Moves.Filed.Proof
import MoulinMajority.Sealed.OnBytes.Moves.Tables.Veils
/-! # Behind the caller, a start on another part gives a false file -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {pk : Party G → Bytes} {cx : ℕ → Bytes}
open Vetted (Held plainModel passes_on)

/-! ## The caller at fixed tables -/
theorem avg_sum (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := by unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem leaves_more {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (u : ∀ a, P a → P' a) : Leaves P' p := bind_pure p ▸ Rule.leaves_bind h u
abbrev Table' (G : Setup) := (z : Octet G) → Octet.Ans G z
abbrev Both' (T : Site) (K : MoulinMajority.Kem) (G : Setup) := Notes × Config (onBytes T K G)
variable (g : Table' G) (R : Model (onBytes T K G)) (halts : Bool)
def both (x : Offer T K G) (u : Both' T K G) : Octets G (x.Reply × Both' T K G) := (fun r => (r.1.1, r.1.2, r.2)) <$> (serve halts x u.1).serve R.answer u.2
/-- The mean of F after the program p of the caller. -/
def after' {β : Type} (p : Moving T K G (β × Notes)) (c : Config (onBytes T K G)) (F : β × Both' T K G → ℝ≥0∞) : ℝ≥0∞ := avg (fixed g (p.serve R.answer c)) fun r => F (r.1.1, r.1.2, r.2)
theorem after_pure (y : β × Notes) (c F) : after' g R (pure y) c F = F (y.1, y.2, c) := avg_pure ..
theorem after_asking {γ : Type} {p : Octets G γ} (n : NoDraw p) (k : γ → Moving T K G (β × Notes)) (c F) : after' g R (asking p >>= k) c F = after' g R (k (Hop.eval g p)) c F := by
  induction p with
  | ret => rfl
  | draw => exact n.elim
  | ask z f ih => exact ih (g z) (n _)
theorem after_step (i run x s c F) : after' g R (stepping i run x s) c F =
    avg (fixed g (R.answer (.step i run x) c)) fun r => F (r.1, { s with seen := (r.1.bind fun z => z.1.stored.map (z.1.name, ·)).toList ++ s.seen }, r.2) :=
  (Sessions.mean_bind g (R.answer (.step i run x) c) _ _).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem after_ask (x : Threshold.Move (onBytes T K G)) (s c F) : after' g R (.ask x fun y => .ret (y, s)) c F = avg (fixed g (R.answer x c)) fun r => F (r.1, s, r.2) :=
  (Sessions.mean_bind g (R.answer x c) _ _).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem still_verify (pub k m σ) : NoDraw ((onBytes T K G).verify pub k m σ) := fun _ _ _ _ _ => trivial
abbrev hashAt' (r : Bytes) : Dig := g (.inr (.inl (hashIn "holds" [r])))
abbrev valid (known : KeyInfo) (m : Bytes) (σ : Sig) : Prop := Hop.eval g ((onBytes T K G).verify ([], ()) (known.rho, high known.t) m σ)
/-- The caller on each offer, with the values of its calls. -/
def served : (x : Offer T K G) → Notes → Moving T K G (x.Reply × Notes)
  | .approve i run r report, s => if ¬ (halts ∧ s.bad.isSome) ∧ Brief [report] ∧ r.msg = 255 :: List.ofFn (hashAt' g report) ∧ ∃ z ∈ s.seen, Holds s.cx report z then
      stepping i run (.inl (.sign r)) { s with filed := (r.msg, report) :: s.filed } else pure (none, s)
  | .join i run p task period seed key known report σ, s => let m := 255 :: List.ofFn (hashAt' g report); let name := ((decodeParts task).getD []).getD 5 []
    if ¬ (halts ∧ s.bad.isSome) ∧ valid (T := T) (K := K) g known m σ ∧ Brief [report] ∧ (∃ z ∈ s.seen, z.2 = known) ∧ Holds s.cx report (name, key) then
      starting halts i run (.open p task period seed <| some ·) (name, key) ⟨known, report, (s.filed.lookup m).getD report, hashAt' g report, σ, s.cx⟩ s else pure (none, s)
  | x, s => serve halts x s
theorem both_avg (x u F) : avg (fixed g (both R halts x u)) F = after' g R (served g halts x u.1) u.2 F := by
  refine (Sessions.mean_map ..).trans ?_
  cases x with
  | move => rfl
  | approve => exact after_asking g R (p := fn _) (fun _ => trivial) _ _ F
  | join i run p task period seed key known report σ =>
    refine (after_asking g R (p := fn (hashIn "holds" [report])) (fun _ => trivial) _ _ F).trans ?_
    exact after_asking g R (still_verify ([], ()) (known.rho, high known.t) (255 :: List.ofFn (hashAt' g report)) σ) _ _ F

/-! ## The log grows, and a halted run stands still -/
variable {g R halts}
abbrev seenLog (c : Config (onBytes T K G)) : Log (layered (wire G)) := (RealKem.plain (asRead c)).log
def Fine (c : Config (onBytes T K G)) : Prop := Budget (seenLog c) ∧ Caps (seenLog c)
theorem answer_fine (x c) : Leaves (fun r => Fine r.2 → Fine c) (R.answer x c) := by
  cases x with
  | oracle => exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => id
  | corrupt i => rw [Model.answer]; split_ifs; exacts [fun u => ⟨Core.budget_add (w := seenLog c) u.1, Core.caps_add (w := seenLog c) u.2⟩, id]
  | ideal => rw [Model.answer]; split_ifs; exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => id, id]
  | step i run x =>
    rw [Model.answer]; split_ifs
    exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ u =>
      ⟨Core.budget_add (w := seenLog c) u.1, Core.caps_add (w := seenLog c) u.2⟩, id]
theorem serve_fine (p : Moving T K G β) : ∀ c, Leaves (fun r => Fine r.2 → Fine c) (p.serve R.answer c) := by
  induction p with
  | ret => exact fun _ => id
  | draw q k ih => exact fun c b => ih b c
  | ask x k ih => exact fun c => Rule.leaves_bind (answer_fine x c) fun r u => leaves_more (ih r.1 r.2) fun _ v w => u (v w)
theorem lost {l : α → Both' T K G → ℝ≥0∞} (hl : ∀ a u, ¬ Fine u.2 → l a u = 0) (p : Prog (Offer T K G) Offer.Reply α) :
    ∀ u, ¬ Fine u.2 → val (fun x u => fixed g (both R halts x u)) l p u = 0 := by
  induction p with
  | ret a => exact fun u n => (val_ret ..).trans (hl a u n)
  | draw q k ih => exact fun u n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b u n)).trans (avg_const ..))
  | ask x k ih =>
    intro u n
    rw [val_ask]
    refine le_antisymm ((avg_le_avg fun r m => (ih r.1 r.2 ?_).le).trans_eq (avg_const ..)) zero_le
    rw [both, fixed_map] at m
    obtain ⟨r', m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact fun v => n (leaves_at (serve_fine _ _) r' m' v)
theorem stands {l : α → Both' T K G → ℝ≥0∞} {f} {c : Config (onBytes T K G)} (hl : ∀ a s, s.bad = some f → l a (s, c) = 1) (p : Prog (Offer T K G) Offer.Reply α) :
    ∀ s : Notes, s.bad = some f → val (fun x u => fixed g (both (vetting T K G) true x u)) l p (s, c) = 1 := by
  induction p with
  | ret a => exact fun s n => (val_ret ..).trans (hl a s n)
  | draw q k ih => exact fun s n => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s n)).trans (avg_const ..))
  | ask x k ih =>
    intro s n
    have b : (true : Bool) ∧ s.bad.isSome := ⟨rfl, by rw [n]; rfl⟩
    rw [val_ask, both_avg]
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨a, j⟩) | _ | _
    · exact (after_ask ..).trans ((avg_pure ..).trans (ih _ s n))
    · exact (congrArg (after' g _ · c _) (if_pos (.inl b))).trans ((after_pure ..).trans (ih _ s n))
    · refine (after_ask ..).trans ?_
      rw [Model.answer, if_neg fun u => u.1]; exact (avg_pure ..).trans (ih _ s n)
    · refine (after_ask ..).trans ?_
      rw [Model.answer]; split_ifs <;> exact (avg_pure ..).trans (ih _ s n)
    all_goals exact (congrArg (after' g _ · c _) (if_neg fun u => u.1 b)).trans ((after_pure ..).trans (ih _ s n))

/-! ## Up to the first start on another part -/
variable (g) in
structure Kept (u : Both' T K G) : Prop where
  (held : Held u.2 u.1.seen) (none : u.1.bad = none) (filed : ∀ y ∈ u.1.filed, Brief [y.2] ∧ y.1 = 255 :: List.ofFn (hashAt' g y.2) ∧ ∃ z ∈ u.1.seen, Holds u.1.cx y.2 z)
  approved : ∀ i run r o n, .step i run (.inl (.sign r)) o n ∈ u.2.log.events → r.msg.take 1 = [255] → ∃ y, (r.msg, y) ∈ u.1.filed
theorem answer_events (i run x c) : Leaves (fun r => ∀ e ∈ r.2.log.events, e ∈ c.log.events ∨ ∃ o n, e = .step i run x o n) (R.answer (.step i run x) c) := by
  rw [Model.answer]; split_ifs
  exacts [Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ e m => (List.mem_cons.1 m).symm.imp_right fun u => ⟨_, _, u⟩, fun _ => .inl]
theorem step_le {s c i run x} {F F₁ F₂ : _ × Both' T K G → ℝ≥0∞} (h : Kept g (s, c)) (v : Vetted c.log x) (ap : ∀ r, x = .inl (.sign r) → r.msg.take 1 = [255] → ∃ y, (r.msg, y) ∈ s.filed)
    (le : ∀ r u, Kept g u → F (r, u) ≤ F₁ (r, u) + F₂ (r, u)) :
    after' g (plainModel T K G) (stepping i run x s) c F ≤ after' g (vetting T K G) (stepping i run x s) c F₁ + after' g (vetting T K G) (stepping i run x s) c F₂ := by
  rw [after_step, after_step, after_step, passes_on c i run x v, ← avg_sum]
  refine avg_le_avg fun r m => le _ _ ⟨leaves_at (h.held.step i run x v) r m, h.none, fun y u => ?_, fun j r' q o n u w => ?_⟩
  · obtain ⟨a, b, z, c₁, c₂⟩ := h.filed y u; exact ⟨a, b, z, List.mem_append_right _ c₁, c₂⟩
  · rcases leaves_at (answer_events i run x c) r m _ u with u | ⟨_, _, u⟩
    exacts [h.approved _ _ _ _ _ u w, by cases u; exact ap _ rfl w]
set_option exponentiation.threshold 2100 in
theorem holds_name {report : Bytes} {z z'} (b : Brief [report]) (h : Holds cx report z) (h' : Holds cx report z') : z.1 = z'.1 := by
  obtain ⟨_, _, e⟩ := h; obtain ⟨_, _, e'⟩ := h'
  have := Byte.encode_inj _ _ (e ▸ (b.2 report (.head _)).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))) (e.symm.trans e')
  exact (List.cons.inj (List.cons.inj this).2).1
theorem reports_iff {s} {c : Config (onBytes T K G)} (h : Kept g (s, c)) (report) : Reports s.cx c report ↔ ∃ z ∈ s.seen, Holds s.cx report z :=
  ⟨fun ⟨i, r, x, y, n, m, key, k, u⟩ => ⟨(y.name, key), (h.held.list _).2 ⟨i, r, x, y, n, m, k, rfl⟩, u⟩, fun ⟨z, m, u⟩ =>
    let ⟨i, r, x, y, n, m, k, e⟩ := (h.held.list z).1 m; ⟨i, r, x, y, n, m, z.2, k, e ▸ u⟩⟩
theorem false_at (ok : G.Ok) (pos : ∀ ρ, 0 < G.threshold ρ) {s} {c : Config (onBytes T K G)} (h : Kept g (s, c)) (fine : Fine c) {known report σ} (v : valid (T := T) (K := K) g known (255 :: List.ofFn (hashAt' g report)) σ) (b : Brief [report])
    (kn : ∃ z ∈ s.seen, z.2 = known) (no : ¬ ∃ z ∈ s.seen, Holds s.cx report z) :
    fixed g ((fun b => decide b) <$> falseFile Reports Caps ⟨known, report, (s.filed.lookup (255 :: List.ofFn (hashAt' g report))).getD report, hashAt' g report, σ, s.cx⟩ c) true = 1 := by
  obtain ⟨z, mz, rfl⟩ := kn
  obtain ⟨i, r, x, y, n, m, k, -⟩ := (h.held.list z).1 mz
  have got {o} (e : s.filed.lookup (255 :: List.ofFn (hashAt' g report)) = some o) := h.filed (255 :: List.ofFn (hashAt' g report), o) (by
    obtain ⟨_, _, u, -⟩ := List.lookup_eq_some_iff.1 e; rw [u]; exact List.mem_append_right _ (.head _))
  have e : fixed g (falseFile Reports Caps ⟨z.2, report, (s.filed.lookup (255 :: List.ofFn (hashAt' g report))).getD report, hashAt' g report, σ, s.cx⟩ c) = .pure True := by
    refine (fixed_at ..).trans ((fixed_at ..).trans ((fixed_map g _ ((onBytes T K G).verify ([], ()) (z.2.rho, high z.2.t) _ σ)).trans ?_))
    refine (congrArg (PMF.map _) (fixed_eval g (still_verify ([], ()) (z.2.rho, high z.2.t) (255 :: List.ofFn (hashAt' g report)) σ))).trans ((PMF.pure_map ..).trans ?_)
    refine congrArg PMF.pure (eq_true ⟨v, rfl, ⟨by simp, fun p u => ?_⟩, ⟨i, r, _, y, n, List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, m, rfl⟩, rfl⟩, k⟩, mt (reports_iff h _).1 no,
      fun ⟨key', S, ts, _, _, _, hS, hT, all⟩ => ?_, fine⟩)
    · rcases List.mem_cons.1 u with rfl | u
      · exact b.2 _ (.head _)
      cases List.mem_singleton.1 u
      cases e : s.filed.lookup (255 :: List.ofFn (hashAt' g report))
      exacts [b.2 _ (.head _), (got e).1.2 _ (.head _)]
    · obtain ⟨j, mj⟩ := honest_in ok (pos _) hS hT
      obtain ⟨j', _, run, o, nt, u⟩ := all j mj
      obtain ⟨e₁, u₁, q₁⟩ := List.mem_map.1 u
      obtain ⟨e₂, u₂, rfl⟩ := List.mem_map.1 u₁
      rcases e₂ with ⟨_, _, _ | _, _, _⟩ | _ <;> cases q₁
      obtain ⟨o', mo⟩ := h.approved _ _ _ _ _ u₂ rfl
      cases e : s.filed.lookup (255 :: List.ofFn (hashAt' g report)) with
      | none => exact (List.lookup_eq_none_iff.1 e _ mo |> fun n => by simp [Filing.claim] at n)
      | some o => exact ⟨(reports_iff h _).2 (got e).2.2, (List.ofFn_injective (List.cons.inj (got e).2.1).2).symm⟩
  rw [fixed_map, e, PMF.pure_map]; simp
theorem closing (ok : G.Ok) (pos : ∀ ρ, 0 < G.threshold ρ) {l l₁ l₂ : α → Both' T K G → ℝ≥0∞} (le : ∀ a u, l a u ≤ l₁ a u) (one : ∀ a u, l a u ≤ 1) (zero : ∀ a u, ¬ Fine u.2 → l a u = 0)
    (file : ∀ a s c f, s.bad = some f → l₂ a (s, c) = fixed g ((fun b => decide b) <$> falseFile Reports Caps f c) true) (p : Prog (Offer T K G) Offer.Reply α) :
    ∀ u, Kept g u → val (fun x u => fixed g (both (plainModel T K G) false x u)) l p u ≤
      val (fun x u => fixed g (both (vetting T K G) false x u)) l₁ p u + val (fun x u => fixed g (both (vetting T K G) true x u)) l₂ p u := by
  induction p with
  | ret a => exact fun u _ => by rw [val_ret, val_ret]; exact (le a u).trans le_self_add
  | draw q k ih => exact fun u h => by rw [val_draw, val_draw, val_draw, ← avg_sum]; exact avg_le_avg fun b _ => ih b u h
  | ask x k ih =>
    rintro ⟨s, c⟩ h
    have nb : s.bad.isSome = false := by rw [show s.bad = none from h.none]; rfl
    rw [val_ask, val_ask, val_ask, both_avg, both_avg, both_avg]
    rcases x with (z | ⟨i, run, x⟩ | i | ⟨a, j⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
    · erw [after_ask, after_ask, after_ask, avg_pure, avg_pure, avg_pure]; exact ih _ _ h
    · simp only [served, serve, nb, Bool.false_eq_true, and_false, false_or]
      split_ifs with u
      · rw [after_pure, after_pure, after_pure]; exact ih _ _ h
      · exact step_le (s := s) (c := c) h (fun z m => (u (.inl (Option.isSome_of_mem m))).elim) (fun r e w => (u (.inr ⟨r, e, w⟩)).elim) fun r u => ih r u
    · erw [after_ask, after_ask, after_ask]
      rw [Model.answer, Model.answer, if_neg fun u => u.1, if_neg fun u => u.1]
      erw [avg_pure, avg_pure, avg_pure]; exact ih _ _ h
    · erw [after_ask, after_ask, after_ask]
      rw [Model.answer, Model.answer]
      split_ifs <;> erw [avg_pure, avg_pure, avg_pure] <;> exact ih _ _ h
    · simp only [served, nb, Bool.false_eq_true, and_false, not_false_eq_true, true_and]
      split_ifs with u
      swap; · rw [after_pure, after_pure, after_pure]; exact ih _ _ h
      obtain ⟨v, b, kn, hz⟩ := u
      unfold starting
      split
      · rename_i y e
        refine step_le h (fun z m => ?_) nofun fun r u => ih r u
        cases m
        split_ifs at e with w
        · cases e; exact (h.held.list _).1 w
        · have := (h.held.list y).1 (List.mem_of_find?_eq_some e)
          rwa [holds_name b (by simpa using List.find?_some e) hz] at this
      · rename_i e
        split_ifs at e with w
        have no : ¬ ∃ z ∈ s.seen, Holds s.cx report z := fun ⟨z, m, u⟩ => by simpa [u] using List.find?_eq_none.1 e z m
        simp only [Bool.false_eq_true, if_false, if_true, show s.bad = none from h.none, Option.none_or]
        by_cases fine : Fine c
        · rw [after_pure, stands (fun a s' n => (file a s' c _ n).trans (false_at ok pos h fine v b kn no)) _ _ rfl]
          exact le_add_left ((avg_le_avg fun _ _ => (avg_le_avg fun _ _ => one _ _).trans_eq (avg_const ..)).trans_eq (avg_const ..))
        · rw [after_step]
          exact ((avg_le_avg fun r m => (lost zero _ _ fun w => fine (leaves_at (answer_fine _ c) r m w)).le).trans_eq (avg_const ..)).trans zero_le
    · simp only [served, nb, Bool.false_eq_true, and_false, not_false_eq_true, true_and]
      split_ifs with u
      swap; · rw [after_pure, after_pure, after_pure]; exact ih _ _ h
      refine step_le ⟨h.held, h.none, List.forall_mem_cons.2 ⟨u, h.filed⟩, fun j r' q o n m w => (h.approved j r' q o n m w).imp fun _ => .tail _⟩ nofun
        (fun r' e _ => by cases e; exact ⟨_, .head _⟩) fun r u => ih r u

/-! ## The claims -/
theorem opens (R : Model (onBytes T K G)) (c : Config (onBytes T K G)) : (opening (T := T) (K := K)).serve R.answer c = (fun cx => ({ cx := cx }, c)) <$> T.cohorts c.shared := by
  have keys : ∀ n (f : Fin n → Party G), (each n fun j => (.ask (.ideal none (f j)) fun y => .ret (y.getD []) : Moving T K G Bytes)).serve R.answer c = pure (fun j => c.shared (f j), c) := by
    intro n
    induction n with
    | zero => exact fun f => congrArg (fun v : Fin 0 → Bytes => (Prog.ret (v, c) : Octets G _)) (Subsingleton.elim ..)
    | succ n ih =>
      intro f
      have one : R.answer (.ideal none (f 0)) c = pure (some (c.shared (f 0)), c) := by rw [Model.answer, if_pos nofun]; rfl
      show R.answer (.ideal none (f 0)) c >>= _ = _
      rw [one, pure_bind]
      show Prog.serve R.answer ((each n fun j => (.ask (.ideal none (f j.succ)) fun y => .ret (y.getD []) : Moving T K G Bytes)) >>= fun v => pure (Fin.cons (c.shared (f 0)) v : Fin (n + 1) → Bytes)) c = _
      rw [Common.serve_seq, ih, pure_bind]
      exact congrArg (fun v : Fin (n + 1) → Bytes => (Prog.ret (v, c) : Octets G _)) (funext fun j => by cases j using Fin.cases <;> rfl)
  have ask {γ} (p : Octets G γ) : (asking (T := T) (K := K) p).serve R.answer c = (·, c) <$> p := by
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  rw [opening, Common.serve_seq, keys G.n fun j => j, pure_bind, MoulinMajority.Threshold.serve_map', ask, Functor.map_map]
theorem adv_served {β : Type} (R : Model (onBytes T K G)) (halts) (f : α × Notes → β) (win : Goal (onBytes T K G) β) (B : Client T K G α) :
    R.adv (.random (Octet.law G)) G.corrupt win (fun y => opening >>= fun s => f <$> (B y).serve (serve halts) s) = (lazy (Octet.law G) (Hop.play (begun (onBytes T K G) G.corrupt <$> (onBytes T K G).setup >>=
      fun y => (fun cx => (y.1, { cx := cx }, y.2)) <$> T.cohorts y.2.shared) (both R halts) (fun a u => (fun b => decide b) <$> win (f (a, u.1)) u.2) B) (fun _ => none) true).toReal := by
  rw [Model.adv, Env.Pr, Env.law_random, game_play, ← lazy_decide]
  simp only [Hop.play, _root_.map_bind, bind_map_left, Common.serve_seq, opens, MoulinMajority.Threshold.serve_map', serve_serve_pair, LawfulMonad.bind_assoc]
  rfl
theorem close_of (ok : G.Ok) (pos : ∀ ρ, 0 < G.threshold ρ) (blank) (p : α → Config (layered (wire G)) → Prog (Oracle G) (Oracle.Ans G) β) {P : α → Config (layered (wire G)) → β → Prop} (h : ∀ a c b, P a c b → Budget c.log ∧ Caps c.log) (B : Client T K G α) :
    gain T K (fun a g => do pure (P a g (← p a g))) (behind B) ≤ attain T K (fun a g => do pure (P a g (← p a g))) (behind B) +
      (vetting T K G).adv (.random (Octet.law G)) G.corrupt (falseFile Reports Caps) (halting blank B) := by
  have := countable_octet (G := G)
  unfold gain attain behind halting
  rw [adv_served, adv_served, adv_served, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ((lazy_le (Octet.law G) _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]))
  rw [one_mul, add_zero, Hop.play, Hop.play, Hop.play, fixed_bind g (_ >>= _), fixed_bind g (_ >>= _), fixed_bind g (_ >>= _), bind_true, bind_true, bind_true, ← avg_sum]
  refine avg_le_avg fun y m => ?_
  have run (h : (x : Offer T K G) → Both' T K G → Octets G (x.Reply × Both' T K G)) (F : α × Both' T K G → Octets G Bool) : fixed g ((B y.1).serve h y.2 >>= F) true =
      Hop.val (fun x u => fixed g (h x u)) (fun a u => fixed g (F (a, u)) true) (B y.1) y.2 := fixed_run g h (fun a u => F (a, u)) _ _
  rw [run, run, run]
  refine closing ok pos (fun a u => ?_) (fun _ _ => PMF.coe_le_one _ _) (fun a u n => ?_) (fun a s c f e => by dsimp only; rw [e]; rfl) _ _ ?_
  · simp only [Common.via_bind, Common.via_pure, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl (pure_le (Or.imp_right And.left))
  · simp only [Common.via_bind, Common.via_pure, _root_.map_bind, map_pure, fixed_bind, fixed_pure, PMF.bind_apply]
    exact ENNReal.tsum_eq_zero.2 fun b => by rw [@decide_eq_false _ (_) fun w => w.elim (fun w => n (h _ _ _ w)) fun w => n w.2]; simp
  · rw [fixed_bind, fixed_map] at m
    obtain ⟨_, m₁, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
    rw [fixed_map] at m
    obtain ⟨cx, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    have no {i r x y n} (u : Event.step i r x y n ∈ (begun (onBytes T K G) G.corrupt z).2.log.events) : False := by simp [begun] at u
    exact ⟨⟨fun _ => ⟨fun u => (List.not_mem_nil u).elim, fun ⟨_, _, _, _, _, u, _⟩ => (no u).elim⟩, fun a i r x y n b e => (no (by erw [e]; exact List.mem_append_right _ (.head _))).elim⟩,
      rfl, nofun, fun _ _ _ _ _ u => (no u).elim⟩
theorem closes : Closes := fun G T K blank ok pos =>
  ⟨fun B => ⟨close_of ok pos blank (fun (f : Claim) g => (layered (wire G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) (fun _ _ _ v => v.2.2.2) B,
    close_of ok pos blank (fun (f : Claim) g => (layered (wire G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) (fun _ _ _ v => v.2.2.2) B⟩, close_of ok pos blank found fun _ _ _ v => v.2⟩
theorem union (R : Model (onBytes T K G)) (win : Goal (onBytes T K G) α) (e : Config (onBytes T K G) → Prop) (A) :
    R.adv (.random (Octet.law G)) G.corrupt (fun a g => (· ∨ e g) <$> win a g) A ≤
      R.adv (.random (Octet.law G)) G.corrupt win A + R.adv (.random (Octet.law G)) G.corrupt (fun _ g => pure (e g)) A := by
  have := countable_octet (G := G)
  simp only [Model.adv, Env.Pr, Env.law_random, Model.game]
  rw [← lazy_decide, ← lazy_decide, ← lazy_decide, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ((lazy_le (Octet.law G) _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]))
  rw [one_mul, add_zero]
  simp only [_root_.map_bind, fixed_bind, bind_true, ← avg_sum]
  refine avg_le_avg fun y _ => ?_
  obtain ⟨a, c⟩ := y
  by_cases h : e c
  · refine (PMF.coe_le_one _ _).trans (le_add_left ?_)
    simp [h, fixed_pure]
  · refine le_add_right (le_of_eq ?_)
    simp [h]
theorem parting_le (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) :
    (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt (fun _ g => pure (RealKem.Twice K (wire G) (asRead g) ∨ Split g)) A ≤ reach T K win A := by
  refine adv_mono _ _ _ (fun g a c => ?_) A
  by_cases h : RealKem.Twice K (wire G) (asRead c) ∨ Split c
  · refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
    rw [fixed_map, fixed_map, PMF.map_comp, show ((fun b : Prop => decide b) ∘ fun x : Prop => x ∨ RealKem.Twice K (wire G) (asRead c) ∨ Split c) = Function.const _ true from
      funext fun _ => @decide_eq_true _ (_) (.inr h), PMF.map_const]
    simp
  · simp only [map_pure, fixed_pure]; rw [@decide_eq_false _ (_) h]; simp
theorem parts : Parts := fun G T K α win win' A =>
  ((adv_map _ (fun a g => (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) (fun g b => b ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g)
    (fun g b => (b ∨ (RealKem.Twice K (wire G) (asRead g) ∨ Split g) ∧ Fine g) ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g) (fun _ _ => Or.imp_left .inl) A).trans_eq (by simp only [Functor.map_map])).trans
    ((union _ (fun a g => (· ∨ (RealKem.Twice K (wire G) (asRead g) ∨ Split g) ∧ Fine g) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) _ A).trans (add_le_add le_rfl (parting_le win' A)))

/-! ## Counts -/
theorem served_calls {c : Offer T K G → Bool} {c' : Threshold.Move (onBytes T K G) → Bool} (h : ∀ x s, Law.Calls c' (serve halts x s) (c x).toNat) {p : Prog (Offer T K G) Offer.Reply α} {n}
    (u : Law.Calls c p n) (f : α × Notes → β) (s) : Law.Calls c' (f <$> p.serve (serve halts) s) n := Law.calls_map.2 (serve_counts h p _ n u)
theorem opening_calls {c : Threshold.Move (onBytes T K G) → Bool} (a b : ℕ) (ha : ∀ j, (c (.ideal none j)).toNat ≤ a) (hb : ∀ z, (c (.oracle z)).toNat ≤ b) : Law.Calls c opening (G.n * a + b * (G.n * 1)) :=
  calls_add (Hop.calls_each fun j => by exact ⟨ha j, fun _ => trivial⟩) fun _ => Law.calls_map.2 (calls_via (c := fun _ => true) (Law.calls_map.2 (Hop.calls_each fun _ => by exact ⟨le_rfl, fun _ => trivial⟩))
    fun z => ⟨(hb z).trans (mul_one b).ge, fun _ => trivial⟩)
theorem verify_calls (pub k m σ) : Law.Calls (fun _ => true) ((onBytes T K G).verify pub k m σ) 5 :=
  ⟨(by decide : 1 ≤ 5), fun _ => ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩
theorem serve_le {c : Threshold.Move (onBytes T K G) → Bool} (x : Offer T K G) (s) (w k : ℕ) (hw : ∀ z, (c (.oracle z)).toNat ≤ w) (h : match x with
    | .move y => (c y).toNat ≤ k | .join .. => ∀ i run b, 6 * w + (c (.step i run (.inr b))).toNat ≤ k | .approve .. => ∀ i run r, w + (c (.step i run (.inl r))).toNat ≤ k) :
    Law.Calls c (serve halts x s) k := by
  have ask {β} {p : Octets G β} {n} (u : Law.Calls (fun _ => true) p n) : Law.Calls c (asking p) (w * n) := calls_via u fun z => ⟨(hw z).trans (mul_one w).ge, fun _ => trivial⟩
  have step {i run y s k} (u : (c (.step i run y)).toNat ≤ k) : Law.Calls c (stepping i run y s) k := ⟨u, fun _ => trivial⟩
  rcases x with (z | ⟨i, run, x⟩ | i | ⟨b, j⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
  · exact ⟨h, fun _ => trivial⟩
  · exact calls_ite trivial (step h)
  · exact ⟨h, fun _ => trivial⟩
  · exact ⟨h, fun _ => trivial⟩
  · have st (b) : (c (.step i run (.inr b))).toNat ≤ k - 6 * w := by have := h i run b; omega
    refine calls_le (ask (n := 1) ⟨le_rfl, fun _ => trivial⟩) (fun _ => calls_le (ask (verify_calls ..)) (fun _ => calls_ite (n := k - 6 * w) ?_ trivial) le_rfl)
      (by have := h i run (.copy 0 0); omega)
    unfold starting; split
    exacts [step (st _), calls_ite trivial (step (st _))]
  · exact calls_le (ask (n := 1) ⟨le_rfl, fun _ => trivial⟩) (fun _ => calls_ite (n := k - w) (step (by have := h i run (.sign r); omega)) trivial) (by have := h i run (.sign r); omega)
theorem serve_two (p : Prog (Offer T K G) Offer.Reply α) : ∀ s n m, Law.Calls Offer.isOracle p n → Law.Calls (!Offer.isOracle ·) p m →
    Law.Calls Threshold.Move.isOracle (p.serve (serve halts) s) (n + 6 * m) := by
  induction p with
  | ret => exact fun _ _ _ _ _ => trivial
  | draw q k ih => exact fun s n m u v b w => ih b s n m (u b w) (v b w)
  | ask x k ih =>
    intro s n m u v
    refine calls_le (p := serve halts x s) (serve_le x s 1 (if x.isOracle then 1 else 6) (fun _ => le_rfl) ?_) (fun r => ih r.1 r.2 _ _ (u.2 _) (v.2 _)) ?_
    · rcases x with (_ | _ | _ | _) | _ | _ <;> simp [Offer.isOracle, Threshold.Move.isOracle]
    · have a := u.1; have b := v.1
      cases e : x.isOracle <;> simp [e] at a b ⊢ <;> omega
def layer (halts : Bool) (f : α × Notes → β) : Common.Layer (Start T K G) (Offer.Reply (T := T) (K := K) (G := G)) α (Start T K G) (Threshold.Move.Reply (S := onBytes T K G)) β where
  σ := Notes
  Z := Empty
  V := Nothing
  ν e := e.elim
  first x := (x, ·) <$> opening.via fun z => .ask (.inl z) .ret
  host x s := (serve halts x s).via fun z => .ask (.inl z) .ret
  last a s := pure (f (a, s))
theorem layer_run (f : α × Notes → β) (B : Client T K G α) : (layer halts f).run B = fun y => opening >>= fun s => f <$> (B y).serve (serve halts) s := funext fun i => by
  refine Eq.trans ?_ (show Hop.play ((i, ·) <$> opening) (serve halts) (fun a s => pure (f (a, s))) B = _ from bind_map_left ..)
  rw [← aside_alone (layer (T := T) (K := K) (G := G) halts f).ν (Hop.play ..), alone, via_play, Hop.via_map]; rfl
theorem more_classical (n d h m : ℕ) {I Q : Type} {R : Q → Type} {o} {A : I → Prog Q R α} :
    (((Gains.quantum n d h).under id m).Bounds o A → (Gains.quantum n d (h + m)).Bounds o A) ∧ (((Gains.quantum n d h).under id m).Back o A → (Gains.quantum n d (h + m)).Back o A) := by
  have e (k c : ℕ) : (((c + k * m : ℕ) : ℝ) + k * h) = c + k * ((h + m : ℕ) : ℝ) := by push_cast; ring
  refine ⟨fun u => bounds_mono u (fun k _ => k) (fun _ c => c) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun k c μ l => ?_) fun k c M _ => ?_, fun u k c μ l => ?_⟩
  · simp only [Gains.under, Gains.quantum, id, e, le_refl, true_and, and_self, implies_true, and_true]
    push_cast
    generalize hi : max (2 * (k : ℝ) - 1) 0 = i
    have i0 : 0 ≤ i := hi ▸ le_max_right ..
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = k * m := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = i * d + k * h := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = i * n + k * h := ⟨_, rfl⟩
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have a0 : 0 ≤ a := by rw [ha]; positivity
    have b0 : 0 ≤ b := by rw [hb]; positivity
    rw [show i * d + k * ((h : ℝ) + m) = a + x by rw [ha, hx]; ring, show i * n + k * ((h : ℝ) + m) = b + x by rw [hb, hx]; ring, ← ha, ← hb, ← hx, show b + ((c : ℝ) + x) = b + x + c by ring]
    have s : √(2 * a * b) + x ≤ √(2 * (a + x) * (b + x)) := Real.le_sqrt_of_sq_le (by
      have q := Real.sq_sqrt (show 0 ≤ 2 * a * b by positivity)
      have r : √(2 * a * b) ≤ a + b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      nlinarith [Real.sqrt_nonneg (2 * a * b)])
    have s₀ := Real.sqrt_nonneg (2 * a * b)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
  · simp only [Gains.under, Gains.quantum, id, e, le_refl]
  · simpa only [Gains.under, Gains.quantum, id, e] using u k c μ l
theorem counts : Counts := fun G T K α blank B n d h M S hM hS => by
  intro o v v'
  have all {β} (halts) (f : α × Notes → β) : let A : Threshold.Adversary (onBytes T K G) β := fun y => opening >>= fun s => f <$> (B y).serve (serve halts) s
      Paced A (M + G.n) S ∧ ((∀ y, Law.Calls Offer.isOracle (B y) n) → ∀ y, Law.Calls o (A y) (n + 6 * M + G.n)) ∧ (v.Bounds Offer.isOracle B → v'.Bounds o A) ∧ (v.Back Offer.isOracle B → v'.Back o A) := by
    intro A
    have six (x s) (u : ¬ Offer.isOracle x) : Law.Calls o (serve halts x s) 6 := serve_le x s 1 6 (fun _ => le_rfl) (by
      rcases x with (_ | _ | _ | _) | _ | _ <;> simp [o, Threshold.Move.isOracle])
    have pr : (layer halts f).Profile Offer.isOracle o id := fun x s u => by
      rcases x with (z | _ | _ | _) | _ | _ <;> first | exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩ | cases u
    have own : (layer halts f).Own Offer.isOracle (onBelow o) B (6 * M + G.n) := (owns _ _ _ _ _ _ _ _ _ _ _ B M hM).2.1 (fun _ m => 6 * m) _ ⟨fun _ => Law.spends_of_calls (k := 1 * _)
      (Law.calls_map.2 (calls_via (opening_calls (c := o) 0 1 (fun _ => le_rfl) fun _ => le_rfl) fun _ => ⟨(one_mul _).ge, fun _ => trivial⟩)) (by omega) fun _ _ l => by omega,
      fun x s m u => Law.spends_of_calls (k := 6) (one_mul 6 ▸ calls_via (six x s u) fun _ => ⟨(one_mul _).ge, fun _ => trivial⟩) (by omega) fun _ _ l => by omega, fun _ _ _ => trivial⟩
    refine ⟨⟨fun y => calls_le (opening_calls 1 0 (fun _ => le_rfl) fun _ => le_rfl) (served_calls (c := (!Offer.isOracle ·)) (fun x s => ?_) (hM y) f) (by omega),
      fun y => calls_le (opening_calls 0 0 (fun _ => le_rfl) fun _ => le_rfl) (served_calls (c := Offer.starts) (fun x s => ?_) (hS y) f) (by omega)⟩,
      fun hn y => calls_le (opening_calls 0 1 (fun _ => le_rfl) fun _ => le_rfl) (fun _ => Law.calls_map.2 (serve_two _ _ _ _ (hn y) (hM y))) (by omega),
      fun hv => (more_classical ..).1 (by rw [show A = _ from (layer_run f B).symm]; exact (tools.passes _ _ _ _ _ _ _ _ (layer halts f) _ _ _ pr).1 ⟨{ cx := fun _ => [] }⟩ B v _ own hv),
      fun hb => (more_classical ..).2 (by rw [show A = _ from (layer_run f B).symm]; exact Hop.back.1 _ _ _ _ _ _ _ _ (layer halts f) _ _ _ B v _ pr ⟨{ cx := fun _ => [] }⟩ own hb)⟩
    all_goals exact serve_le x s 0 _ (fun _ => le_rfl) (by
      rcases x with (_ | _ | _ | _) | _ | _ <;> simp [Offer.isOracle, Offer.starts, Threshold.Move.isOracle, keyStart, Bool.toNat_le])
  refine ⟨fun halts x s u => ?_, ⟨(all false _).1, (all true _).1⟩, fun u => ⟨(all false _).2.1 u, (all true _).2.1 u⟩, fun u => ⟨(all false _).2.2.1 u, (all true _).2.2.1 u⟩, fun u => ⟨(all false _).2.2.2 u, (all true _).2.2.2 u⟩⟩
  rcases x with (z | _ | _ | _) | _ | _
  · exact ⟨.ask (.oracle z) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
  all_goals cases u
end MoulinMajority.Sealed.OnBytes.Moves.Making.Filed
