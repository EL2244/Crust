import MoulinHelped.Live.Reach
import MoulinHelped.Live.Proof.PlainReplies
import MoulinHelped.Threshold.Proof.Relay
/-! # A valid outcome of a signed phase opens a signature at the coordinator -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live.Opens
open Classical Shared.Games Moulin.Proof Common Common.Threshold MoulinHelped.Threshold MoulinHelped.Linking.Mch
open Common.Hop (fixed_bind fixed_map fixed_pure bind_true avg_le_avg)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

theorem at_each {β : Type} {n : ℕ} (f : Fin n → X β) : Linking.Mch.At g (fun v => ∀ i, v i ∈ (fixed g (f i)).support) (each n f) := by
  induction n with
  | zero => exact at_pure fun i => i.elim0
  | succ n ih =>
    exact at_bind (P := fun a => a ∈ (fixed g (f 0)).support) (fun _ m => m) fun a m => at_bind (ih fun i => f i.succ) fun v h =>
      at_pure fun i => Fin.cases m h i
theorem at_mapM {α β : Type} {P : β → Prop} {f : α → X β} (h : ∀ a, Linking.Mch.At g P (f a)) (l : List α) : Linking.Mch.At g (fun v => ∀ b ∈ v, P b) (l.mapM f) := by
  induction l with
  | nil => exact at_pure nofun
  | cons a l ih =>
    rw [List.mapM_cons]
    exact at_bind (h a) fun b u => at_bind ih fun v k => at_pure fun c m => (List.mem_cons.1 m).elim (· ▸ u) (k c)
/-- How an outcome was formed. -/
def FormedAt (g : Oracles) (b : Bool) (o : Outcome G) : Prop := let v := o.phase; let A := g (.a v.key.rho)
  v.d.past = { request := (v.attempts, v.msg), fast := b } :: v.d.past.tail ∧ ∃ mu ∈ (fixed g (digest hash (v.key.pk A) v.msg)).support, ∃ wt p, v.digits A v.τ = some wt ∧
    some p ∈ (fixed g (pickOffset v.d.task.row hash A mu wt)).support ∧ o.sig = Correct.assemble (v.key.pk A) wt p o.z ∧
    ∃ ok ∈ (fixed g (KeyOnly.accepts hash 55 (v.key.pk A) v.msg o.sig)).support, o.valid = decide ok
attribute [local irreducible] digest pickOffset KeyOnly.accepts Correct.assemble in
theorem formed (w : SessionRecord G) : Linking.Mch.At g (fun l => ∀ o ∈ l, FormedAt g w.fast o) w.outcomes := by
  unfold SessionRecord.outcomes
  refine at_bind (P := (· = g (.a (w.phase 0).key.rho))) (at_pure (g := g) rfl) fun A e => ?_
  subst e
  refine at_bind (fun _ m => m) fun mu hm => at_bind (at_each _) fun l hl => ?_
  refine at_bind (at_mapM (P := fun y => ∀ o ∈ y, FormedAt g w.fast o) (fun τ => ?_) _) fun outs h => at_pure fun o m => ?_
  swap; · obtain ⟨y, my, e⟩ := List.mem_filterMap.1 m; exact h y my o e
  split
  swap; · exact at_pure nofun
  rename_i p wt hp hw
  refine at_bind (fun _ m => m) fun ok m => at_pure fun o e => ?_
  cases e
  have same : (w.phase τ).key = (w.phase 0).key ∧ (w.phase τ).d = (w.phase 0).d ∧ (w.phase τ).τ = τ ∧ ∀ A, (w.phase τ).digits A = (w.phase 0).digits A := by
    unfold SessionRecord.phase; split_ifs <;> exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  have past : (w.phase τ).d.past = { request := ((w.phase τ).attempts, (w.phase τ).msg), fast := w.fast } :: (w.phase τ).d.past.tail := by
    unfold SessionRecord.phase; cases w.fast <;> rfl
  have msg : (w.phase τ).msg = (w.phase 0).msg := by simp only [Correct.Phase.msg, same.2.1]
  refine ⟨past, ?_⟩
  dsimp only
  rw [same.1, msg, same.2.2.2, same.2.2.1, same.2.1]
  refine ⟨mu, hm, wt, p, hw, ?_, rfl, ok, m, rfl⟩
  dsimp only at hp
  split_ifs at hp with lt
  have := hl ⟨τ, lt⟩
  rwa [hp, hw] at this

theorem pure_of {β : Type} {p : X β} (h : NoDraw p) {a} (m : a ∈ (fixed g p).support) : fixed g p = .pure a := by
  rw [Hop.fixed_eval g h] at m ⊢; rw [(PMF.mem_support_pure_iff ..).1 m]
theorem still_digest (k : PK) (m : Bytes) : NoDraw (digest hash k m : X _) :=
  Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => trivial
theorem still_hash (y : Bytes) : NoDraw (hash y : X _) := Hop.noDraw_call _
theorem still_each {β : Type} {n : ℕ} (f : Common.Out → β) (y : Fin n → Bytes) : NoDraw (each n fun j => f <$> hash (y j) : X _) :=
  Hop.noDraw_each fun _ => Hop.noDraw_map _ (still_hash _)
attribute [local irreducible] NoDraw in
theorem still_pick (r : Row) (A mu wt) : NoDraw (pickOffset r hash A mu wt : X _) := by
  rw [pickOffset]
  exact Hop.noDraw_bind (still_each _ _) fun _ => Hop.noDraw_bind (still_each _ _) fun _ => Hop.noDraw_pure _
theorem still_verify (k : PK) (m σ) : NoDraw (verify hash k m σ : X _) := by
  unfold verify recompute
  refine Hop.noDraw_bind (Hop.noDraw_bind (still_digest _ _) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_pure _) fun _ => ?_
  exact Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_pure _
theorem still_accepts (k : PK) (m σ) : NoDraw (KeyOnly.accepts hash 55 k m σ : X _) := Hop.noDraw_bind (still_verify _ _ _) fun _ => Hop.noDraw_pure _
attribute [local irreducible] digest pickOffset KeyOnly.accepts Correct.assemble in
theorem opens_valid {o : Outcome G} {s : State G} {b} {last : Threshold.Opened G → State G → X Bool} (hl : ∀ q, q.short = b → last q s = opens q s)
    (o₀ : Threshold.Opened G) (F : FormedAt g b o) (valid : o.valid) (sg : s.Signed o.phase.d)
    (task : ∃ S K, o.phase.d.task = .batch S o.phase.key K) (ok : o.phase.d.task.Ok) (ne : o.phase.attempts ≠ []) (sid : o.phase.d.sid.isSome) :
    fixed g (o.values >>= fun x => last ((o.opened x).getD o₀) s) = .pure true := by
  obtain ⟨past, mu, hm, wt, p, hw, hp, hσ, v, hv, e⟩ := F
  obtain ⟨S, K, ht⟩ := task
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 sid
  have yes : v := of_decide_eq_true (e ▸ valid)
  replace hm := pure_of (still_digest _ _) hm
  replace hp := pure_of (still_pick _ _ _ _) hp
  replace hv := pure_of (still_accepts _ _ _) hv
  have vals : fixed g o.values = .pure (wt, o.z - Correct.offset p.k) := by
    show fixed g (digest hash (o.phase.key.pk (g (.a o.phase.key.rho))) o.phase.msg >>= _) = _
    rw [fixed_bind, hm, PMF.pure_bind, hw, Option.getD_some, fixed_bind, hp, PMF.pure_bind]; rfl
  let q : Threshold.Opened G := ⟨S, o.phase.key, K, o.phase.attempts, o.phase.msg, o.phase.d.past.head?.any (·.fast), o.phase.d.past.tail, I, (wt, o.z - Correct.offset p.k)⟩
  have eq : o.opened (wt, o.z - Correct.offset p.k) = some q := by simp only [Outcome.opened, ht, hI, q]
  have kind : o.phase.d.past.head?.any (·.fast) = b := by rw [past]; rfl
  have tr : q.transcript = o.phase.d := by show (⟨_, _⟩ : Transcript G) = _; dsimp only [q]; rw [kind, ← ht, ← past]
  have ver : fixed g ((scheme G).verify () q.request.share.key q.msg o.sig) = .pure v := hv
  have row : o.phase.d.task.row = (G.params o.phase.key.committee).row := by rw [ht]; rfl
  have frm : fixed g ((forming G).form () q.request q.values) = .pure (some o.sig) := by
    show fixed g (digest hash (o.phase.key.pk (g (.a o.phase.key.rho))) o.phase.msg >>= fun mu =>
      pickOffset (G.params o.phase.key.committee).row hash (g (.a o.phase.key.rho)) mu wt >>= fun y => pure (y.map fun y =>
        Correct.assemble (o.phase.key.pk (g (.a o.phase.key.rho))) wt y (o.z - Correct.offset p.k + Correct.offset y.k))) = _
    rw [fixed_bind, hm, PMF.pure_bind, fixed_bind, ← row, hp, PMF.pure_bind, fixed_pure, Option.map_some, sub_add_cancel, ← hσ]
  have fin : fixed g ((forming G).finish () q.request q.values) = .pure (.signature o.sig) := by
    rw [Scheme.Forming.finish, fixed_bind, frm, PMF.pure_bind]
    dsimp only
    rw [fixed_bind]
    erw [ver]
    rw [PMF.pure_bind, fixed_pure, if_pos yes]
  rw [fixed_bind, vals, PMF.pure_bind, eq, Option.getD_some, hl q kind, opens, fixed_bind, fin, PMF.pure_bind]
  dsimp only
  rw [fixed_bind, ver, PMF.pure_bind, fixed_pure, tr, decide_eq_true ⟨yes, ok, ne, hI, sg⟩]
theorem serve_oracles {β : Type} (p : X β) (z : GameState G) :
    (p.via fun y => call (R := Move.Reply) (Move.online (.ora y))).serve Threshold.core z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem plain_eq : (fun x : Move G => decide ¬ Carried x) = fun x => decide ¬ Plain x := by
  funext x; rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
theorem signer_unnamed (D : Driver G) (n o₀) : Law.Calls (fun x => decide ¬ Carried x) (signer D n o₀ ()) 0 := by
  rw [plain_eq]
  refine Hop.calls_add (n := 0) (m := 0) (plain_moves D n) fun y => ?_
  split
  · exact Law.calls_map.2 (calls_via_zero (fun z => Hop.calls_call _ (by simp [Plain])) _)
  · exact Hop.calls_pure _

/-- Done with a valid signature gives the goal, if each outcome comes from a signed phase. -/
theorem opens_of {D : Driver G} {n : ℕ} {E : Output G → Prop} {last : Threshold.Opened G → State G → X Bool}
    (hl : ∀ q s, q.short = D.fast → last q s = opens q s) (o₀ : Threshold.Opened G)
    (S : ∀ g : Oracles, ∀ r ∈ (fixed g ((network D n ()).serve Threshold.core GameState.init)).support, E r.1 → ∀ o ∈ r.1.2.2,
      r.2.2.Signed o.phase.d ∧ (∃ S K, o.phase.d.task = .batch S o.phase.key K) ∧ o.phase.d.task.Ok ∧ o.phase.attempts ≠ [] ∧ o.phase.d.sid.isSome ∧
        ∃ w : SessionRecord G, w.fast = D.fast ∧ ∃ l ∈ (fixed g w.outcomes).support, o ∈ l) :
    (game fun y _ => pure (decide (E y ∧ Signed (y.1, y.2.2)))).chance (network D n) ≤ (game last).chance (signer D n o₀) := by
  rw [game, game, Hop.chance_on, Hop.chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono fun g => ?_)
  rw [Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [signer, serve_seq, LawfulMonad.bind_assoc, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r m => ?_
  by_cases u : E r.1 ∧ Signed (r.1.1, r.1.2.2)
  swap; · rw [decide_eq_false u]; exact (show (PMF.pure false : PMF Bool) true = 0 by simp).trans_le zero_le
  obtain ⟨o', mo', v', -⟩ := u.2
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨o', mo', v'⟩ : (r.1.2.2.find? (·.valid)).isSome)
  obtain ⟨sg, task, ok, ne, sid, w, hw, l, ml, mo⟩ := S g r m u.1 o (List.mem_of_find?_eq_some ho)
  simp only [ho, Common.serve_map]
  rw [serve_oracles]
  simp only [bind_map_left]
  rw [opens_valid (fun q => hl q _) o₀ (hw ▸ formed w l ml o mo) (List.find?_some (p := fun o : Outcome G => o.valid) ho) sg task ok ne sid]
  exact (PMF.coe_le_one _ _).trans_eq (PMF.pure_apply_self _).symm
/-- One minus the chances of two failures is at most the chance that neither happens. -/
theorem neither {α : Type} (A : Adversary G α) (E F : α → Prop) : 1 - ((game fun y _ => pure (decide ¬ E y)).chance A +
    (game fun y _ => pure (decide (E y ∧ ¬ F y))).chance A) ≤ (game fun y _ => pure (decide (E y ∧ F y))).chance A := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have all : (game fun (_ : α) (_ : State G) => pure true).chance A = 1 := by
    rw [game, Hop.chance_on, Hop.play, pure_bind]
    dsimp only
    rw [bind_pure_comp, ← law_lazy, PMF.map_comp, show ((fun _ => true) ∘ Prod.fst) = Function.const _ true from rfl, PMF.map_const, PMF.pure_apply_self]; rfl
  have a := Shared.Gauss.Four.last_le Ora.law (f := pure ((), GameState.init)) (h := Threshold.core) (l := fun (_ : α) _ => pure true)
    (l' := fun y _ => pure (decide ¬ E y)) (l'' := fun y _ => pure (decide (E y))) (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun g y _ _ => by by_cases u : E y <;> simp [fixed_pure, u]) A
  have b := Shared.Gauss.Four.last_le Ora.law (f := pure ((), GameState.init)) (h := Threshold.core) (l := fun (y : α) _ => pure (decide (E y)))
    (l' := fun y _ => pure (decide (E y ∧ ¬ F y))) (l'' := fun y _ => pure (decide (E y ∧ F y))) (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun g y _ _ => by by_cases u : E y <;> by_cases v : F y <;> simp [fixed_pure, u, v]) A
  unfold game at all ⊢
  linarith
end MoulinHelped.Live.Opens
