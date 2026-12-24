import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.JoinCalls
import Ml87.Glaze.Joined.Proof.Wire.Track
-- A copy of `Glaze.Joined.Proof.Wire.NetsMove` at the constants of ML-DSA-87.
/-! # The moves of the engine's network under the simulator -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (Setup Mode World Crs Trapdoor Halt Next PartyProg Steps Moves Account Secrets Results advance inTop)
open Moulin.Engine.Redraw (runAfter after_eq runAfter_same)
open Glaze.Game.OnWire (limits)
/-- A program that makes no marked call, beside two hosts that keep a relation on the other calls. -/
theorem Tied.calm {Q σ σ' α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {I : σ → σ' → Prop} {o : Q → Bool}
    (step : ∀ x s s', o x = false → I s s' → Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (h x s) (h' x s')) {p : Prog Q R α} (hp : p.Calls o 0) {s s'} (hs : I s s') :
    Tied (fun a b => a.1 = b.1 ∧ I a.2 b.2) (lawWith h p s) (lawWith h' p s') := by
  induction p generalizing s s' with
  | ret a => exact .pure ⟨rfl, hs⟩
  | draw l k ih => exact .draw l fun b _ => ih b (hp b) hs
  | ask x k ih =>
    have m : o x = false := by have := hp.1; cases e : o x <;> simp_all
    exact (step x s s' m hs).bind fun a _ b _ t => t.1 ▸ ih a.1 (by simpa [m] using hp.2 a.1) t.2
theorem seen_alive {G : Setup} {μ : Mode (bare G)} {w : World G} {c a z} (hk : a.kept = none) :
    (w.after μ c a z).1 ≠ none ↔ (runAfter μ a z).wait ≠ none ∨ (runAfter μ a z).kept ≠ none := by
  rcases z with (_ | κ) | ⟨m, f⟩
  · simp [World.after, runAfter, hk]
  · simp only [World.after, runAfter]; split <;> simp [hk]
  · simp [World.after, runAfter]
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {r : ℕ} {s s' : Crs (setup Γ C)} {w w' : World (setup Γ C)} {μ : Mode (bare (setup Γ C))}
theorem Stands.congr {σ a} (e : s'.a = s.a) (h : Stands (rules r) s σ a) : Stands (rules r) s' σ a := by
  have f : freshOf (rules r) s' a = freshOf (rules r) s a := funext fun v => by
    unfold freshOf; rw [phase_congr (D := Moulin.Engine.scene (rules r) s a.dg.1) (D' := Moulin.Engine.scene (rules r) s' a.dg.1) e]
  exact ⟨h.toHolding, h.long, by rw [f]; exact h.fresh⟩
theorem shift_of_moves {x c} (hμ : Plain μ) (e : s'.a = s.a) (o : Orderly (rules r) s w) (hm : Moves (rules r) s' μ x w w') (hx : ∀ j t, x = .start j t → t.to = none)
    (hc : ∀ c', x.Touches c' → c = some c') (timed : ∀ a ∈ w'.runs, Timed a) (new : ∀ (c' : ℕ) b, w'.runs[c']? = some b → w.runs[c']? = none → b.dg.2 = []) : Shift r s c w w' := by
  refine ⟨((o.congr e).moves (show (rules r).Ok from fits Γ C) hμ hm hx).congr e.symm, timed, fun c' a ha => ?_, new⟩
  obtain ⟨b, hb, la⟩ := hm.grows.runs c' a ha
  refine ⟨b, hb, la, fun σ q => ((q.congr e).moves o.sane hm ha hb).congr e.symm, fun n => Option.some.inj (hb.symm.trans (hm.other (fun t => n (hc c' t)) ha)), ?_⟩
  by_cases t : x.Touches c'
  swap; · rw [Option.some.inj (hb.symm.trans (hm.other t ha))]; omega
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  clear la timed new
  cases hm with
  | stay => rw [Option.some.inj (hb.symm.trans ha)]; omega
  | start | four | pass => exact t.elim
  | reply h1 _ _ h4 =>
    obtain rfl := t; obtain rfl := Option.some.inj (ha.symm.trans h1)
    rw [after_eq, List.getElem?_set_self ((Moulin.Engine.fourth_if h4).1 ▸ lt)] at hb
    rw [← Option.some.inj hb, (runAfter_same ..).2.1]
    exact past_cons.le
  | refuse h1 | audit h1 =>
    obtain rfl := t; obtain rfl := Option.some.inj (ha.symm.trans h1)
    rw [World.drop, List.getElem?_set_self lt] at hb
    rw [← Option.some.inj hb]; exact (lt_add_one _).le
theorem timed_set (h : ∀ a ∈ w.runs, Timed a) {c b} (hb : Timed b) : ∀ a ∈ w.runs.set c b, Timed a := fun a q => (List.mem_or_eq_of_mem_set q).elim (h a) fun e => e ▸ hb
theorem Orderly.still {q} (h : Orderly (rules r) s w) : Orderly (rules r) s { w with fours := q } := ⟨{ h.sane with }, h.batch, h.stage, h.mute, h.final⟩

namespace Wire
variable (r) (S : Crs (Names Γ C)) (π : Trapdoor (Names Γ C)) (f f' : Account (setup Γ C) → Secrets → Results → Pools Γ → PMF (Pools Γ))
/-- The simulator's mode, with nothing above it. -/
abbrev mode (F : Moulin.Engine.Face (setup Γ C)) : Mode F :=
  MoulinUnaided.Engine.Shared.hybrid (rules r) ((MoulinUnaided.EngineWire.naming limits _).str S) ((MoulinUnaided.EngineWire.naming limits _).keys π) r
theorem plain_mode : Plain (mode r S π (bare _)) := fun _ => rfl
theorem law_advance {α : Type} (e : Bool) (p : PartyProg (setup Γ C) α) (u) : lawWith (tops f) (ofCoins (advance e p)) u = (upTo e p).map (·, u) := by
  induction p with
  | ret a => exact sure_map rfl
  | coin n k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => cases x with
    | draw l => exact (PMF.bind_map ..).trans ((congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm)
    | send m => exact sure_map rfl
theorem law_settle (w : World (setup Γ C)) (c a p u) : lawWith (tops f) (ofCoins (w.settle (mode r S π (boxed _)) c a p)) u = (settled (mode r S π (bare _)) w c a p).map (·, u) := by
  rw [Moulin.Engine.settle_eq, ofCoins_map, lawWith_map, law_advance, settled, PMF.map_comp, PMF.map_comp]; rfl
theorem law_box (x u) : lawWith (tops f) (ofCoins (inTop (boxed (setup Γ C)) (Coin.call x))) u = tops f (.base x) u := lawWith_call (tops f) (.base x) u
theorem moving_look (u) : moving r S π f .look u = .pure (u.1.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1)), u) := PMF.pure_map ..
theorem tied_four (μ : Mode (boxed (setup Γ C))) (d) (w : World (setup Γ C)) (T l l') : Tied (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = l ∧ b.2.2 = l' ∧ ∃ q, a.1.2 = { w with fours := q })
    (lawWith (tops f) (ofCoins (w.four μ d)) (T, l)) (lawWith (tops f') (ofCoins (w.four μ d)) (T, l')) := by
  unfold World.four
  cases w.fours.lookup d.near
  · simp only [ofCoins_map, lawWith_map]
    refine .map ?_
    rw [law_box, law_box]
    simp only [tops]
    split
    · exact .both _ fun _ _ => ⟨rfl, rfl, rfl, rfl, _, rfl⟩
    · exact .pure ⟨rfl, rfl, rfl, rfl, _, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, _, rfl⟩
theorem moving_coin (e d w T l l') : Tied (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = l ∧ b.2.2.2 = l' ∧ ∃ q, a.2.1 = { w with fours := q })
    (moving r S π f (.coin e d) (w, T, l)) (moving r S π f' (.coin e d) (w, T, l')) := by
  simp only [moving, MoulinUnaided.Engine.Shared.answer, Moulin.Engine.answer]
  refine .map ?_
  split_ifs
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩
  · simp only [ofCoins_map, lawWith_map]
    exact .map ((tied_four f f' _ d w T l l').mono fun _ _ _ _ t => ⟨by rw [t.1], by rw [t.1], t.2⟩)
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩
  · exact .pure ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩
theorem moving_start (j t w T l) : moving r S π f (.start j t) (w, T, l) =
    (acted (rules r) ((MoulinUnaided.EngineWire.naming limits _).str S t) (mode r S π (bare _)) (fun _ _ u => .pure (none, u)) (.start j t) w ()).map fun y => (y.1, y.2.1, T, l) := by
  simp only [moving, MoulinUnaided.Engine.Shared.answer, acted]
  by_cases hs : w.Starts (rules r) j t
  swap; · rw [Moulin.Engine.answer_start_not _ _ _ hs, if_neg hs, PMF.pure_map]; exact PMF.pure_map ..
  rw [Moulin.Engine.answer_start _ _ _ hs, if_pos hs, MoulinUnaided.Joined.ofCoins_bind', lawWith_seq, law_advance, upTo_quiet (Moulin.Engine.Quiet.drawn j), PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun x => (congrArg _ (law_settle ..)).trans (by simp only [PMF.map_comp]; rfl))
theorem moving_idle {c w} (x held off T l) (h : ∀ a ∈ w.runs[c]?, a.wait = none) : moving r S π f (.reply c x held off) (w, T, l) = .pure (none, w, T, l) := by
  simp only [moving, MoulinUnaided.Engine.Shared.answer]
  rw [Moulin.Engine.answer_reply_idle _ _ _ _ _ _ h]; exact PMF.pure_map ..
theorem moving_reply {c : ℕ} {w : World (setup Γ C)} {a e k} (x held off T l) (ha : w.runs[c]? = some a) (hw : a.wait = some (e, k)) (he : e ≠ some .four) :
    moving r S π f (.reply c x held off) (w, T, l) = (if w.Admits c a e x then settled (mode r S π (bare _)) w c (w.heard (mode r S π (bare _)) a e x off)
      (k (w.got (mode r S π (bare _)) a e x held off 0)) else .pure (none, w.drop c a)).map fun y => (y.1, y.2, T, l) := by
  simp only [moving, MoulinUnaided.Engine.Shared.answer]
  rw [Moulin.Engine.answer_reply _ _ _ _ _ _ ha hw]
  split
  swap; · rw [PMF.pure_map]; exact PMF.pure_map ..
  rw [World.fourFor, if_neg he]
  exact (congrArg _ (law_settle ..)).trans (PMF.map_comp ..)
attribute [local irreducible] Moulin.Engine.cen Moulin.Engine.cell in
theorem past_str (w : World (setup Γ C)) (a κ t) : w.past (rules r) ((MoulinUnaided.EngineWire.naming limits _).str S t) a κ = w.past (rules r) (shown S) a κ ∧
    a.hid (rules r) ((MoulinUnaided.EngineWire.naming limits _).str S t) κ = a.hid (rules r) (shown S) κ := ⟨rfl, rfl⟩
theorem moving_pass {V : Pools Γ → Pools Γ → Prop} {c w T l l'} (hV : V l l') (gate : ∀ a κ out, Gate w c a → a.kept = some κ → κ.out = some out →
      Tied V (f (w.past (rules r) (shown S) a κ) (a.hid (rules r) (shown S) κ) out l) (f' (w.past (rules r) (shown S) a κ) (a.hid (rules r) (shown S) κ) out l')) :
    Tied (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ V a.2.2.2 b.2.2.2 ∧ Moves (rules r) (shown S) (mode r S π (bare _)) (.pass c ()) w a.2.1 ∧ a.2.1.runs = w.runs ∧ (Option.isSome a.1 → ∃ y, Gate w c y))
      (moving r S π f (.pass c ()) (w, T, l)) (moving r S π f' (.pass c ()) (w, T, l')) := by
  simp only [moving, MoulinUnaided.Engine.Shared.answer, Moulin.Engine.answer]
  refine .map ?_
  rcases ha : w.runs[c]? with _ | a
  · exact .pure ⟨rfl, rfl, rfl, hV, .stay .., rfl, nofun⟩
  dsimp only
  split
  swap; · exact .pure ⟨rfl, rfl, rfl, hV, .stay .., rfl, nofun⟩
  next ok =>
  have g : Gate w c a := ⟨ha, ok⟩
  simp only [ofCoins_map, lawWith_map]
  refine .map (Tied.mono (r := fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ V a.2.2 b.2.2) ?_ fun a _ b _ t => ⟨t.1, by rw [t.1], t.2.1, t.2.2, by dsimp only; split; exacts [.pass ha ok.1 ok.2.1 ok.2.2.1 ok.2.2.2, .stay ..],
    by dsimp only; split <;> rfl, fun _ => ⟨_, g⟩⟩)
  show Tied _ (lawWith _ (ofCoins ((if _ then _ else _ : Unit → _) ())) _) (lawWith _ (ofCoins ((if _ then _ else _ : Unit → _) ())) _)
  split
  · unfold World.finalCall
    rcases hk : a.kept with _ | κ
    · exact .pure ⟨rfl, rfl, hV⟩
    rcases ho : κ.out with _ | out
    · simp only [ho]; exact .pure ⟨rfl, rfl, hV⟩
    simp only [ho]
    erw [law_box, law_box]
    simp only [tops, (past_str r S w a κ _).1, (past_str r S w a κ _).2]
    split
    · exact .map ((gate a κ out g hk ho).mono fun _ _ _ _ t => ⟨rfl, rfl, t⟩)
    · exact .pure ⟨rfl, rfl, hV⟩
  · simp only [MoulinUnaided.Engine.Shared.real, Moulin.Engine.real]
    cases w.entry (rules r) MoulinUnaided.Engine.Shared.noStr a
    · exact .pure ⟨rfl, rfl, hV⟩
    · exact (lawWith_call (tops f) (.enter ..) _).symm ▸ (lawWith_call (tops f') (.enter ..) _).symm ▸ .pure ⟨rfl, rfl, hV⟩

end Wire
end Glaze.Game.Joined.OnEngine
