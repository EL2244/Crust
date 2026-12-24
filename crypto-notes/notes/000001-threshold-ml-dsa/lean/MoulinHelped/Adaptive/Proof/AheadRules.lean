import MoulinHelped.Adaptive.Proof.AheadGood
import MoulinHelped.Adaptive.Static.Proof.Packed.SumSeats
/-! # Late draws against one draw for each session: the single services -/
open Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open MoulinMajority.Check (back back_lt avg_swap avg_congr_on Post.avg_map')
open scoped ENNReal
variable {G : Setup} {β γ : Type} (g : Oracles)

/-- A condition on the state, on notes, on the distribution of the draws of all sessions and on the numbers of committed sessions. -/
abbrev DrawCond (G : Setup) := State G → Notes G → PMF (AllDraws G) → (ℕ → ℕ) → Prop
/-- The program p on late draws gives at most what p' gives on average. -/
def LateLeads (pre : DrawCond G) (p p' : StateT (State G) (Sims G) β) (post : β → DrawCond G) : Prop :=
  ∀ s n l ν κ, pre s n ν κ → ∀ F F' : ((β × State G) × Notes G) × List KeyState → ℝ≥0∞,
    (∀ b s n l ν κ, post b s n ν κ → F (((b, s), n), l) ≤ avg ν fun c => F' (((b, s), n.recast c κ), l)) →
    avg (onBox G g (p s n) l) F ≤ avg ν fun c => avg (onBox G g (p' s (n.recast c κ)) l) F'
variable [Bad] {g} {pre : DrawCond G} {post : β → DrawCond G}
theorem LateLeads.bind {p p' : StateT (State G) (Sims G) γ} {f f' : γ → StateT (State G) (Sims G) β} {mid : γ → DrawCond G}
    (hp : LateLeads g pre p p' mid) (hf : ∀ b, LateLeads g (mid b) (f b) (f' b) post) : LateLeads g pre (p >>= f) (p' >>= f') post := by
  intro s n l ν κ h F F' H
  have e (p : StateT (State G) (Sims G) γ) (f : γ → StateT (State G) (Sims G) β) (n F) : avg (onBox G g ((p >>= f) s n) l) F =
      avg (onBox G g (p s n) l) fun r => avg (onBox G g (f r.1.1.1 r.1.1.2 r.1.2) r.2) F :=
    (congrArg (avg · F) (ahead_sims_bind g (p s) (fun y => f y.1 y.2) n l)).trans (avg_bind ..)
  simp only [e]
  exact hp s n l ν κ h _ _ fun b s n l ν κ hb => hf b s n l ν κ hb F F' H
theorem LateLeads.pure {b : β} (h : ∀ s n ν κ, pre s n ν κ → post b s n ν κ) : LateLeads g pre (pure b) (pure b) post := by
  intro s n l ν κ e F F' H
  have z (n F) : avg (onBox G g ((Pure.pure b : StateT (State G) (Sims G) β) s n) l) F = F (((b, s), n), l) := avg_pure ..
  simp only [z]
  exact H b s n l ν κ (h s n ν κ e)
theorem LateLeads.map {p p' : StateT (State G) (Sims G) γ} (f : γ → β) (h : LateLeads g pre p p' fun b => post (f b)) :
    LateLeads g pre (f <$> p) (f <$> p') post := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact h.bind fun _ => .pure fun _ _ _ _ => id
theorem LateLeads.weaken {pre' : DrawCond G} {p p' : StateT (State G) (Sims G) β} (h : LateLeads g pre' p p' post) (e : ∀ s n ν κ, pre s n ν κ → pre' s n ν κ) :
    LateLeads g pre p p' post := fun s n l ν κ z => h s n l ν κ (e s n ν κ z)
theorem LateLeads.given {p p' : StateT (State G) (Sims G) β} {P : Prop} (e : ∀ s n ν κ, pre s n ν κ → P) (h : P → LateLeads g pre p p' post) :
    LateLeads g pre p p' post := fun s n l ν κ z => h (e s n ν κ z) s n l ν κ z
theorem LateLeads.par {q : StateT (State G) (Sims G) β} (hq : ∀ s, NotesPar g (q s)) 
    (h : ∀ s n l ν κ, pre s n ν κ → ∀ r ∈ (onBox G g (q s n) l).support, n.Alike r.1.2 → post r.1.1.1 r.1.1.2 r.1.2 ν κ) :
    LateLeads g pre q q post := by
  intro s n l ν κ e F F' H
  simp only [(hq s n l).1, Post.avg_map']
  rw [avg_swap]
  exact avg_le_avg fun r hr => H r.1.1.1 r.1.1.2 r.1.2 r.2 ν κ (h s n l ν κ e r hr ((hq s n l).2 r hr))
omit [Bad] in
theorem PartRedrawn.le {ν : PMF (AllDraws G)} {k : ℕ} {p : DrawPart G} (h : PartRedrawn ν k p) (lt : ∀ c ∈ ν.support, k < c.1.length)
    {Φ : Coins G → ℝ≥0∞} {Ψ : AllDraws G → ℝ≥0∞} (Ψ' : Coins G → AllDraws G → ℝ≥0∞)
    (e : ∀ u, ∀ c ∈ (ν.map (p.put k u)).support, ∀ ω, c.1[k]? = some (p.take u ω) → Ψ' u c = Ψ c)
    (le : ∀ u, Φ u ≤ avg (ν.map (p.put k u)) (Ψ' u)) : avg (coinLaw G) Φ ≤ avg ν Ψ := by
  rw [h Ψ]
  refine avg_le_avg fun u _ => (le u).trans_eq (avg_congr_on fun x hx => ?_)
  obtain ⟨c, hc, rfl⟩ := DrawPart.mem_put hx
  exact e u _ hx (c.1[k]'(lt c hc)) (by simp [DrawPart.put, lt c hc])

variable (F D : Finset (Party G)) {w : World G} {I : SessionId G} {k : ℕ} {γ : Traces G}
theorem late_leads_table (w₀ : World G) : LateLeads g (LateUnread γ w) ((Sim.lateMode F D).table w₀) ((Sim.modeAt F D).table w₀)
    fun T => LateUnread γ { w with tables := (I, T) :: w.tables } := by
  intro s n l ν κ h Φ Φ' H
  have e : avg (onBox G g ((Sim.lateMode F D).table w₀ s n) l) Φ = avg (unif (Table G)) fun T => Φ (((T, s), n), l) := by
    show avg (onBox G g (_ <$> sample _) l) Φ = _
    rw [onBox_map, onBox_sample, Post.avg_map', Post.avg_map']
  have e' (c) : avg (onBox G g ((Sim.modeAt F D).table w₀ s (n.recast c κ)) l) Φ' =
      avg (coinLaw G) fun ω => Φ' (((ω.T, s), n.recast (c.1 ++ [ω], c.2) κ), l) := by
    show avg (onBox G g (_ <$> sample _) l) Φ' = _
    rw [onBox_map, onBox_sample, Post.avg_map', Post.avg_map']; rfl
  simp only [e, e']
  rw [ahead_table, ahead_avg_grown ν fun T c => Φ' (((T, s), n.recast c κ), l)]
  exact avg_le_avg fun u _ => H _ s n l _ κ (h.table u.T u)
theorem late_leads_dither {w' : (ℕ → Pair) → World G} {a : PrepRun G} (ok : a.transcript.task.Ok) (hj : a.party ∈ a.transcript.task.rounders)
    (hI : a.transcript.sid = some I) (hk : back w.tables I = some k) (new : ¬ w.HasRead γ.R I (.dith a.party))
    (go : ∀ v s n ν κ, LateUnread γ w s n ν κ → LateUnread γ (w' v) s n ν κ) (ht : ∀ v, (w' v).tables = w.tables)
    (old : ∀ v, (w' v).HasRead γ.R I (.dith a.party)) :
    LateLeads g (LateUnread γ w) ((Sim.lateMode F D).dither w a) ((Sim.modeAt F D).dither w a) fun v => LateUnread γ (w' v) := by
  intro s n l ν κ h Φ Φ' H
  have e : avg (onBox G g ((Sim.lateMode F D).dither w a s n) l) Φ = avg (coinLaw G) fun u => Φ (((nth (u.dith a.party), s), n), l) := by
    show avg (onBox G g (_ <$> sample _) l) Φ = _
    rw [onBox_map, onBox_sample, Post.avg_map', Post.avg_map', ← narrow_home ok (rounders_old hj)]
    exact ahead_dith a.party _
  have i : w.index a.transcript = some k := by rw [index_eq, hI]; exact hk
  have e' (c) : avg (onBox G g ((Sim.modeAt F D).dither w a s (n.recast c κ)) l) Φ' =
      Φ' (((c.1[k]?.elim 0 fun ω => nth (ω.dith a.party), s), n.recast c κ), l) := by
    refine (avg_pure ..).trans ?_
    rw [i]; rfl
  simp only [e, e']
  refine (h.fresh I k _ hk new).le (fun c hc => h.len c hc ▸ back_lt hk) (fun u c => Φ' (((nth (u.dith a.party), s), n.recast c κ), l))
    (fun u c _ ω z => by simp [z, DrawPart.take]) fun u => H _ s n l _ κ ((go _ s n ν κ h).read (ht _ ▸ hk) (old _) nofun u)
/-- The first commit reads the uniform secrets and the excess alone. -/
theorem ahead_opening (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) {ω u : Coins G} (e : ω.u = u.u) (e' : ω.R = u.R) :
    Sim.opening w a κ k ω = (fun y => { y with k := k }) <$> Sim.opening w a κ 0 u := by
  unfold Sim.opening
  rw [e, e']
  dsimp only
  split
  · split <;> simp only [_root_.map_bind, map_pure]
  · rfl
theorem late_leads_first {a : PrepRun G} (κ₀ : PrepResult G) (hI : a.transcript.sid = some I) (hk : back w.tables I = some k)
    (new : I ∉ w.committed.map (·.1)) (j : Party G) (Q : State G → Prop) :
    LateLeads g (fun s n ν κ => LateUnread γ w s n ν κ ∧ PartRedrawn ν k (.wide j) ∧ Q s) ((Sim.lateMode F D).firstCommit w a κ₀)
      ((Sim.modeAt F D).firstCommit w a κ₀)
      fun v s n ν κ => LateUnread γ { w with committed := w.committed ++ [(I, v)] } s n ν κ ∧ PartRedrawn ν k (.wide j) ∧ Q s := by
  intro s n l ν κ ⟨h, hw, hQ⟩ Φ Φ' H
  let P (u : Coins G) := onBox G g (@Sim.opening G (Bad.of D) (w.frozen F D) a κ₀ 0 u) l
  have e : avg (onBox G g ((Sim.lateMode F D).firstCommit w a κ₀ s n) l) Φ = avg (coinLaw G) fun u => avg (P u) fun r =>
      Φ (((0, s), { n with coins := n.coins ++ [{ u with T := 0, dith := 0, wide := 0, round := 0 }]
                           moved := n.moved ++ [{ r.1 with k := n.coins.length }] }), r.2) := by
    show avg (onBox G g ((sample (lateLaw G) >>= fun ω => @Sim.opening G (Bad.of D) (w.frozen F D) a κ₀ n.coins.length ω >>= fun y =>
      pure ((), ({ n with coins := n.coins ++ [ω], moved := n.moved ++ [y] } : Notes G))) >>= fun r => pure ((0, s), r.2)) l) Φ = _
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [onBox_bind, onBox_sample, PMF.bind_map, lateLaw, PMF.bind_map, ahead_bind]
    refine congrArg _ (funext fun u => ?_)
    simp only [comp]
    rw [@ahead_opening G (Bad.of D) _ _ _ _ { u with T := 0, dith := 0, wide := 0, round := 0 } u rfl rfl, bind_map_left, onBox_bind, ahead_bind]
    exact congrArg _ (funext fun r => avg_pure ..)
  have i : w.index a.transcript = some k := by rw [index_eq, hI]; exact hk
  rw [e]
  refine (h.fresh I k .late hk new).le (fun c hc => h.len c hc ▸ back_lt hk) (fun u c => avg (P u) fun r =>
    Φ' (((0, s), { n.recast c κ with moved := (n.recast c κ).moved ++ [{ r.1 with k := k }] }), r.2)) (fun u c _ ω z => ?_) fun u => ?_
  · have z' : ((w.index a.transcript).bind fun k => (n.recast c κ).coins[k]?.map (k, ·)) = some (k, DrawPart.late.take u ω) := by
      rw [i]; show (c.1[k]?).map _ = _; rw [z]; rfl
    simp only [Sim.modeAt, z', Option.elim]
    rw [@ahead_opening G (Bad.of D) _ _ _ _ (DrawPart.late.take u ω) u rfl rfl, onBox_map, onBox_map, Post.avg_map', Post.avg_map']
  · rw [avg_swap]
    refine avg_le_avg fun r _ => (H _ s _ r.2 _ _ ⟨h.commit hk new 0 u _ rfl, hw.put (p' := .late) (fun z => nomatch z.2) u, hQ⟩).trans_eq
      (congrArg _ (funext fun c => ?_))
    congr 3
    simp only [Notes.recast, List.map_append, List.map_cons, List.map_nil, update_self]
    congr 2
    refine List.map_congr_left fun y hy => ?_
    have : y.k < w.committed.length := List.mem_range.1 (h.ks ▸ List.mem_map_of_mem hy)
    rw [update_of_ne (h.cs ▸ this.ne)]
/-- The wide masks that a party draws as it passes the commit point. -/
def drawnWide (t : Task G) (j : Party G) (u : Coins G) : Vals := if (∃ ρ, t = .keygen ρ) ∧ ¬ t.IsLeader j then wideOf (u.wide j) else 0
theorem ahead_added (y : Moved G) (k : ℕ) {ω ω' u : Coins G} {t : Task G} {j : Party G}
    (ht : (∃ ρ, t = .keygen ρ) ∨ (¬ ∃ ρ, t = .keygen ρ) ∧ (t.receivers ≠ ∅ ∨ t.attempts ≠ 0))
    (e : ω'.π = ω.π) (z : ω.wide = 0) (v : ω'.wide j = u.wide j) :
    Moved.added { y with k := k } ω' t j = Pi.single .wideMask (drawnWide t j u) + y.added ω t j := by
  have w0 : wideOf 0 = 0 := funext fun n => by simp [wideOf, nth]
  unfold Moved.added drawnWide
  rw [e, z, v]
  rcases ht with ⟨ρ, rfl⟩ | ⟨h, h' | h'⟩
  · simp only [Task.receivers, Task.attempts, ne_eq, not_true, if_false]
    by_cases q : (Task.keygen (G := G) ρ).IsLeader j
    · simp [q]
    · simp only [q, if_false, not_false_eq_true, exists_apply_eq_apply', and_self, if_true, Pi.zero_apply, w0, Pi.single_zero, add_zero]
      exact add_comm ..
  · simp [h, h']
  · simp [h, h']
theorem ahead_kind {d : Transcript G} (ok : d.task.Ok) : let t := d.afterCommit.task
    (∃ ρ, t = .keygen ρ) ∨ (¬ ∃ ρ, t = .keygen ρ) ∧ (t.receivers ≠ ∅ ∨ t.attempts ≠ 0) := by
  obtain ⟨t, l⟩ := d
  rcases t with ρ | ⟨S, key, K, _ | m, x⟩ | ⟨S, key, ρ⟩
  · exact .inl ⟨ρ, rfl⟩
  · exact .inr ⟨nofun, .inr (show K ≠ 0 by have := ok.2.2.2.1; omega)⟩
  · exact .inr ⟨nofun, .inr (show K ≠ 0 by have := ok.2.2.2.1; omega)⟩
  · exact .inr ⟨nofun, .inl ok.2.2.2.2.2.ne_empty⟩
theorem ahead_addLate (e : Entry G) (n : Notes G) (l : List KeyState) (Φ : (Entry G × Notes G) × List KeyState → ℝ≥0∞) :
    avg (onBox G g (Sim.addLate e n) l) Φ = avg (coinLaw G) fun u => Φ (({ e with out := (e.out + Pi.single .wideMask (drawnWide e.transcript.task e.party u) +
      (n.moved[e.runNo]?.bind fun y => n.coins[y.k]?.map fun ω => y.added ω e.transcript.task e.party).getD 0) }, n), l) := by
  unfold Sim.addLate drawnWide
  by_cases h : (∃ ρ, e.transcript.task = .keygen ρ) ∧ ¬ e.transcript.task.IsLeader e.party
  · simp only [if_pos h]
    rw [if_pos ⟨by obtain ⟨ρ, z⟩ := h.1; rw [z], h.2⟩, onBox_bind, onBox_boxed, PMF.bind_map,
      show fixed g drawWideMask = (each 1301 fun _ => Moulin.Sampler.wide (13, 0)).map wideOf from rfl, PMF.bind_map, ahead_bind, ahead_wide e.party]
    exact congrArg _ (funext fun u => avg_pure ..)
  · simp only [if_neg h]
    rw [if_neg fun z => h ⟨by have := z.1; revert this; cases e.transcript.task <;> simp, z.2⟩, avg_const]
    exact avg_pure ..
theorem late_leads_enter {e : Entry G} {y₀} (hy : w.committed[e.runNo]? = some (I, y₀)) (hk : back w.tables I = some k) 
    (old : w.HasRead γ.R I (.wide e.party))
    (ht : let t := e.transcript.task; (∃ ρ, t = .keygen ρ) ∨ (¬ ∃ ρ, t = .keygen ρ) ∧ (t.receivers ≠ ∅ ∨ t.attempts ≠ 0))
    (ticket : w.Ticket e.party e.transcript.past e.runNo) (low : ∀ τ, e.revealed τ ≠ none → τ < 32) :
    LateLeads g (fun s n ν κ => LateUnread γ w s n ν κ ∧ PartRedrawn ν k (.wide e.party) ∧ ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo)
      ((Sim.lateMode F D).enter e) ((Sim.modeAt F D).enter e) fun _ => LateUnread γ w := by
  intro s n l ν κ ⟨h, hw, new⟩ Φ Φ' H
  obtain ⟨l1, ω, l2, l3, l4⟩ := h.link _ _ hy
  obtain rfl : k = κ e.runNo := Option.some.inj (hk.symm.trans l1)
  have lt : e.runNo < w.committed.length := (List.getElem?_eq_some_iff.1 hy).1
  obtain ⟨y, y1, y2⟩ : ∃ y, n.moved[e.runNo]? = some y ∧ y.k = e.runNo := by
    have := congrArg (·[e.runNo]?) h.ks
    simpa [lt] using this
  let t := e.transcript.task
  let q (u : Coins G) : StateT (State G) (Sims G) (Response G) := @State.enter (Bad.of F) G _ _ (Sim.hooksAt D)
    { e with out := e.out + Pi.single .wideMask (@drawnWide G (Bad.of D) t e.party u) + @Moved.added G (Bad.of D) y ω t e.party }
  have e1 : avg (onBox G g ((Sim.lateMode F D).enter e s n) l) Φ = avg (coinLaw G) fun u => avg (onBox G g (q u s n) l) Φ := by
    refine (congrArg (avg · Φ) (ahead_sims_bind g (@Sim.addLate G (Bad.of D) e) _ n l)).trans ?_
    rw [ahead_bind, @ahead_addLate G g (Bad.of D)]
    simp only [y1, y2, l2, Option.bind_some, Option.map_some, Option.getD_some, q, t]
  rw [e1]
  refine hw.le (fun c hc => h.len c hc ▸ back_lt hk) (fun u c => avg (onBox G g (q u s (n.recast c κ)) l) Φ') (fun u c hc ω' z => ?_) fun u => ?_
  · obtain ⟨-, ω₁, m2, -, m4⟩ := (h.read hk old nofun u).link _ _ hy
    obtain rfl : ω = ω₁ := Option.some.inj (l2.symm.trans m2)
    obtain ⟨ω₂, m5, m6⟩ := m4 c hc
    obtain rfl : DrawPart.take (.wide e.party) u ω' = ω₂ := Option.some.inj (z.symm.trans m5)
    have y3 : (n.recast c κ).moved[e.runNo]? = some { y with k := κ e.runNo } := by simp [Notes.recast, y1, y2]
    have z' : (n.recast c κ).coins[κ e.runNo]? = some (DrawPart.take (.wide e.party) u ω') := z
    simp only [Sim.modeAt, y3, z', Option.bind_some, Option.map_some, Option.getD_some, q]
    rw [@ahead_added G (Bad.of D) y _ ω _ u _ _ ht m6 l3 (by simp [DrawPart.take]), ← add_assoc]
  · exact LateLeads.par (pre := fun s n ν κ => LateUnread γ w s n ν κ ∧ ∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo)
      (@notesPar_enter G g (Bad.of F) D _)
      (fun s n l _ _ a r hr b => a.1.alike b (@Unspent.enter G _ _ _ g (Bad.of F) D n l a.1.spare _ (by exact ticket) (by exact a.2) (by exact low) r hr))
      s n l _ κ ⟨h.read hk old nofun u, new⟩ Φ Φ' H
end MoulinHelped.Adaptive
