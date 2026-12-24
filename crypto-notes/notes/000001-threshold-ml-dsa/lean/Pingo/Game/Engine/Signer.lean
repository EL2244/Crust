import Pingo.Game.Engine.Steps
import Pingo.Game.Engine.Local
import Pingo.Statement.EngineRun
/-! The steps of one honest signer at a fixed table of the oracles. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
variable {g : (z : κ.Ora) → κ.Ans z} {z : Tapes Γ × κ.Pages} {L : Layout Γ} {j : Place Γ} {s : Signer κ} {n : ℕ}

theorem Within.mem {Q α σ : Type} {R : Q → Type} {P : Q → Prop} {Z : α → Prop} {p : Prog Q R α} (hp : Within P Z p)
    (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) : ∀ r ∈ (lawWith h p s).support, Z r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; obtain rfl := mem_lawWith_pure.1 hr; exact hp
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) s r hr
  | ask x k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b.1 (hp.2 b.1) b.2 r hr

/-- How the calls of party `i` are answered at the table `g`. -/
def at' (g : (z : κ.Ora) → κ.Ans z) (i : Party Γ) (z : Tapes Γ × κ.Pages) :
    (x : κ.Ora ⊕ Read κ) → Unit → PMF (Two κ.Ans Read.Ans x × Unit)
  | .inl y, _ => .pure (g y, ())
  | .inr x, _ => .pure (x.answer (some i) z, ())
/-- No coin at a level is a node. -/
def Clean (g : (z : κ.Ora) → κ.Ans z) (L : Layout Γ) : Prop :=
  ∀ z : κ.Chain, IsLevel (G := κ.own) (κ.lay L) z.1 → ¬ Pingo.Engine.IsNode κ.node ((g (.inr z)).2 none)
/-- The streams of all groups. -/
abbrev allOf (z : Tapes Γ × κ.Pages) : κ.own.Table := κ.table ∅ z.2 (bitsAt κ z.1)

theorem at_sends (s : Signer κ) (o) (v : κ.own.View) : lawWith (at' g (L.S j) z) (s.sends n o L j v) () =
    .pure (((o, κ.sent (send (κ.lay L) j v (allOf z))), { s with view := update s.view n v }), ()) := by
  obtain ⟨u, e, k⟩ := law_streams (h := at' g (L.S j) z) (u := ()) (z := z) (fun _ => rfl) v
  rw [Signer.sends, lawWith_map, e, PMF.pure_map, k.send]

theorem at_name (h : Opens (L.S j) L) : ∀ r ∈ (lawWith (at' g (L.S j) z) (s.step (L.S j) n (.inl (.other (some L)))) ()).support,
    ∃ ν, r.1 = ((some (.fresh ν), none), { s with state := moved s.state n L j (.named ν) }) := fun r hr => by
  simp only [Signer.step, Signer.old, step_name h, via_map, via_sample, lawWith_map, lawWith_sample, PMF.map_comp] at hr
  obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨ν, by rw [L.S.injective h.1.choose_spec]; rfl⟩

theorem at_coins {list} (e : s.state.desk.pool n = some ⟨L, j, .named (list j)⟩) {pid : Dig} (hp : g (.inl (poolAt (L, list))) = pid) :
    lawWith (at' g (L.S j) z) (s.step (L.S j) n (.inr (.old (.coins list)))) () =
      .pure (((some .done, κ.sent (send (κ.lay L) j ⟨pid, []⟩ (allOf z))),
        ⟨moved s.state n L j (.started pid), update s.view n ⟨pid, []⟩⟩), ()) := by
  have run : Signer.running n ⟨moved s.state n L j (.started pid), s.view⟩ = some (L, j, pid) := by
    simp only [Signer.running, moved, Desk.after, update_self]
  simp only [Signer.step, Signer.old, step_coins e, if_true]
  refine (PMF.pure_bind _ _).trans ?_
  subst hp
  change lawWith _ ((Signer.running n ⟨moved s.state n L j (.started (g (.inl (poolAt (L, list))))), s.view⟩).elim _ _) () = _
  rw [run, Option.elim_some, at_sends]

theorem at_reply {pid} (e : s.state.desk.pool n = some ⟨L, j, .started pid⟩) (lt : (s.view n).len < last (G := κ.own) (κ.lay L))
    {m : κ.Msg} (k : keep (G := κ.own) (κ.lay L) ((s.view n).len + 1) m = m) (no : Clean g L)
    {a : Dig × κ.bare.Coins} (ha : g (.inr ((s.view n).len + 1, (s.view n).now, m)) = a) {v} (hv : (s.view n).snoc m a.2 a.1 = v) :
    lawWith (at' g (L.S j) z) (s.step (L.S j) n (.inr (.reply m))) () =
      .pure (((none, κ.sent (send (κ.lay L) j v (allOf z))), { s with view := update s.view n v }), ()) := by
  have run : s.running n = some (L, j, pid) := by simp only [Signer.running, e]
  have nx : next (G := κ.own) (κ.lay L) (s.view n) m a = some v := by rw [next, if_neg fun c => no (_, _, m) c.1 (ha ▸ c.2), k, hv]
  rw [Signer.step, run, Option.elim_some]
  dsimp only
  rw [if_pos lt, advance_eq, if_pos (by exact k)]
  refine (PMF.pure_bind _ _).trans ?_
  subst ha
  change lawWith _ ((next (G := κ.own) (κ.lay L) (s.view n) m _).elim _ _) () = _
  rw [nx, Option.elim_some, at_sends]

theorem at_verdict {pid} (e : s.state.desk.pool n = some ⟨L, j, .started pid⟩) (lt : ¬ (s.view n).len < last (G := κ.own) (κ.lay L)) :
    lawWith (at' g (L.S j) z) (s.step (L.S j) n (.inr (.verdict (toward (κ.lay L) (s.view n) (allOf z) j j)))) () =
      lawWith (at' g (L.S j) z) ((fun a => ((a.1, none), { s with state := a.2 })) <$>
        (rooting s.state n L j pid (curry (shownCoins (s.view n).seen), (s.view n).now)).via
          (inward (some (curry (shownCoins (s.view n).seen), (s.view n).now)))) () := by
  obtain ⟨u, eu, k⟩ := law_streams (h := at' g (L.S j) z) (u := ()) (z := z) (fun _ => rfl) (s.view n)
  have run : s.running n = some (L, j, pid) := by simp only [Signer.running, e]
  simp only [Signer.step, run, Option.elim_some]
  rw [lawWith_seq, eu, PMF.pure_bind, if_pos ⟨lt, (k.toward j).symm⟩, Signer.old, step_roots e]
  rfl

theorem mem_group {U : Sets Γ.row.T Γ.row.f} (h : j ∉ U.1) : L.S j ∈ L.group U := mem_map_of_mem _ (mem_compl.2 h)

/-- The step Roots sends the roots exactly if each masked `κ` fits. -/
theorem at_roots (x : State Γ) (pid r out) : ∀ a ∈ (lawWith (at' g (L.S j) z) ((rooting x n L j pid r).via (inward out)) ()).support,
    a.1.2.part = x.part ∧ if Unfit L z.1 x.part pid j then a.1.1 = none else
      ∃ b m, a.1.1 = some (.roots m) ∧ a.1.2.desk.pool n = some ⟨L, j, .rooted ⟨pid, r.2, r.1, b⟩ m⟩ := by
  intro a ha
  rw [lawWith_via, rooting, lawWith_map, lawWith_serve, PMF.map_comp, PMF.mem_support_map_iff] at ha
  obtain ⟨a, ha, rfl⟩ := ha
  refine ⟨rfl, ?_⟩
  let h := fun (y : Ora Γ ⊕ Ask Γ) u => lawWith (at' g (L.S j) z) (inward out y) u
  let val := fun (c : Place Γ) t => (x.part (L.team c)).kappa t + value (without j (piecesAt z.1 L (.kappa pid c (L.S j) t)))
  have kap : ∀ c, lawWith (under h (Vault.serve x.pub.key.1.2 x.part L j)) (act (.kappa pid c)) (x.vault n, ()) =
      .pure (val c, x.vault n, ()) := fun c => by
    have : ∀ t, lawWith h (pieces L (.kappa pid c (L.S j) t)) () = .pure (_, ()) := fun t =>
      fixed_map (fixed_every (g := fun U => (Read.cell (L.group U) (.piece (.kappa pid c (L.S j) t))).answer (some (L.S j)) z)
        fun U => (lawWith_call h (.inr (.read _ _)) ()).trans (lawWith_call (at' g (L.S j) z) (.inr (.cell _ _)) ())) _
    refine (lawWith_call _ _ _).trans ?_
    rw [under, Vault.serve, Vault.answer, fixed_map (fixed_every this), PMF.pure_map]
    refine congrArg (fun y => PMF.pure (y, x.vault n, ())) (funext fun t => congrArg (_ + value ·) (funext fun U => ?_))
    simp only [without]
    split_ifs with k
    · rfl
    · simp only [Read.answer]; rw [if_pos ⟨_, rfl, mem_group k⟩]; rfl
  unfold roots at ha
  rw [fixed_seq (fixed_every (g := fun c => if L.Uses c ∧ Γ.Active c j then some (val c) else none) fun c => by
    split_ifs; exacts [fixed_map (kap c) _, rfl])] at ha
  obtain ⟨y, hy, ha⟩ := mem_lawWith_seq.1 ha
  obtain rfl := mem_lawWith_pure.1 ha
  have rt : ∀ b, (y.1 b).1.isSome ↔ b < L.blocks ∧ Γ.Active b j := by
    refine Within.mem (P := fun _ => True) (Z := fun v : Serial → Option Dig × Block Γ => ∀ b, (v b).1.isSome ↔ b < L.blocks ∧ Γ.Active b j)
      (Within.map (Within.each (Y := fun b v => v.1.isSome ↔ Γ.Active b j) fun b => ?_) fun v hv b => ?_) _ _ y hy
    · dsimp only
      split_ifs with k
      · exact (Within.any _).bind fun _ _ => (Within.any _).bind fun _ _ => Within.pure (iff_of_true rfl k)
      · exact Within.pure (iff_of_false nofun k)
    · split_ifs with k
      · exact (hv ⟨b, k⟩).trans (and_iff_right k).symm
      · exact iff_of_false nofun fun c => k c.1
  split_ifs with c k k
  · obtain ⟨m, t, u, a, d⟩ := c
    exact (d ((k.1 m).2 _ (if_pos ⟨u, a⟩) t)).elim
  · rfl
  · exact ⟨_, _, rfl, update_self ..⟩
  · refine (k ⟨fun m => ⟨by dsimp only; split_ifs with d <;> simp [d], fun v hv t => by_contra fun d => c ?_⟩, rt⟩).elim
    dsimp only at hv
    split_ifs at hv with e
    · cases hv; exact ⟨m, t, e.1, e.2, d⟩
    · cases hv
end Pingo.Game.Engine
