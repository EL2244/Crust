import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Base
import Refine.MoulinSealedBound.Moves.Witness.Main
import MoulinMajority.Adaptive.Witness.Thief
import MoulinMajority.Proof.AlgFit
/-! # The controls on the code -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {α β : Type} {T : Site} {X : Tables} {e : (x : Spot G ⊕ More G) → Two Spot.Ans More.Ans x}

theorem mem_then {p : Calls G α} {f : α → Calls G β} {w z} : z ∈ outcomes T X e (p >>= f) w ↔ ∃ y ∈ outcomes T X e p w, z ∈ outcomes T X e (f y.1) y.2 := by
  have : (p >>= f).serve (World.move T X) w = p.serve (World.move T X) w >>= fun r => (f r.1).serve (World.move T X) r.2 := Law.serve_bind ..
  rw [outcomes, this, Hop.fixed_bind, PMF.mem_support_bind_iff]; rfl
theorem mem_pure {a : α} {w z} : z ∈ outcomes T X e (pure a) w ↔ z = (a, w) := PMF.mem_support_pure_iff ..
theorem mem_fall {i : Party G} {w : World X.K G} (u : ¬ w.log.Corrupt i) {z} (m : z ∈ outcomes T X e (.ask (.fall i) .ret) w) :
    z.1.map (·.2) = some (kept (w.bench i)) ∧ z.2 = { w with log := w.log.add (.corrupt i) } := by
  have m : z ∈ (fixed e (World.move T X (.fall i) w >>= fun r => pure (r.1, r.2))).support := m
  rw [World.move, if_neg u, Hop.fixed_bind, Hop.fixed_map, PMF.mem_support_bind_iff] at m
  obtain ⟨_, a, m⟩ := m
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 a
  cases (PMF.mem_support_pure_iff ..).1 m
  exact ⟨rfl, rfl⟩
/-- The machines of C fall one after the other, and each shows what its code has stored. -/
theorem mem_falls (C : Finset (Party G)) {n : ℕ} (ι : Fin n → Party G) (inj : Injective ι) (w : World X.K G) (u : ∀ j, ¬ w.log.Corrupt (ι j)) :
    ∀ z ∈ outcomes T X e (each n fun j => if ι j ∈ C then (.ask (.fall (ι j)) .ret : Calls G (Option ((Store G × Desk G) × List (Bytes × KeyInfo × Vals)))) else pure none) w,
      (∀ j, ι j ∈ C → (z.1 j).map (·.2) = some (kept (w.bench (ι j)))) ∧ z.2.broke = w.broke ∧ ∀ x, x ∈ z.2.log.events ↔ x ∈ w.log.events ∨ ∃ j, ι j ∈ C ∧ x = .corrupt (ι j) := by
  induction n generalizing w with
  | zero => intro z m; cases mem_pure.1 m; exact ⟨nofun, rfl, by simp⟩
  | succ n ih =>
    intro z m
    have ne (j : Fin n) : ι j.succ ≠ ι 0 := fun u => Fin.succ_ne_zero j (inj u)
    obtain ⟨y, my, m⟩ := mem_then.1 m
    obtain ⟨v, mv, m⟩ := mem_then.1 m
    cases mem_pure.1 m
    dsimp only at my
    by_cases c : ι 0 ∈ C
    · rw [if_pos c] at my
      obtain ⟨a, b⟩ := mem_fall (u 0) my
      rw [b] at mv
      obtain ⟨p, q, r⟩ := ih (fun j => ι j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) { w with log := w.log.add (.corrupt (ι 0)) }
        (fun j m => (List.mem_cons.1 m).elim (fun m => ne j (by injection m)) (u _)) v mv
      exact ⟨fun j => Fin.cases (fun _ => a) p j, q, fun x => by rw [r, Fin.exists_fin_succ]; simp only [Log.add, List.mem_cons, c, true_and]; tauto⟩
    · rw [if_neg c] at my
      cases mem_pure.1 my
      obtain ⟨p, q, r⟩ := ih (fun j => ι j.succ) (fun _ _ u => Fin.succ_injective _ (inj u)) w (fun j => u _) v mv
      exact ⟨fun j => Fin.cases (fun h => (c h).elim) p j, q, fun x => by rw [r, Fin.exists_fin_succ]; simp [c]⟩
theorem point_back (fit : G.Fit) {C : Finset (Party G)} {ρ} (sub : C ⊆ G.members ρ) {f : ℕ} (many : f + 1 ≤ #C) {r} {s : Pair} (rng : InRange s) {c : ℕ → Vals}
    (zero : c 0 = MoulinMajority.Adaptive.keyAndGram r s) {v : Party G → Vals} (h : ∀ j ∈ C, v j = MoulinMajority.curve f c (G.point j)) :
    (MoulinMajority.both fun k => (MoulinMajority.through G.point C v 0 k).1.valMinAbs) = s := by
  have e : MoulinMajority.through G.point C v 0 = c 0 := by
    rw [show MoulinMajority.through G.point C v 0 = MoulinMajority.through G.point C (fun j => MoulinMajority.curve f c (G.point j)) 0 from sum_congr rfl fun j m => by rw [h j m],
      MoulinMajority.through_curve (x := G.point) (s := C) ((fit.2 ρ).1.injOn.mono sub) (fun a _ => (fit.1 a).2) many]
    simp [MoulinMajority.curve, sum_range_succ']
  rw [e, zero]; exact MoulinMajority.Adaptive.Witness.key_back r rng
theorem pastBound_holds : PastBound := fun G hG T X e h x y s key key' title title' c c' w w' made moved ρ hρ C sub hC => by
  refine ⟨PMF.support_nonempty _, fun z m => ?_⟩
  have up (i) : ¬ w'.log.Corrupt i := by simp [(moved.fell i).1]
  have none' (i) : i ∉ w'.fallen := fun m => up i (mem_filter.1 m).2
  obtain ⟨v, mv, m⟩ := mem_then.1 m
  cases mem_pure.1 m
  obtain ⟨p, q, r⟩ := mem_falls C id injective_id w' up v mv
  have fl : v.2.fallen = C := by ext j; simpa [World.fallen, Log.Corrupt, r] using fun m => (up j m).elim
  have got : (MoulinMajority.both fun k => (MoulinMajority.through G.point C (fun i => ((v.1 i).bind (·.2.head?)).elim 0 (·.2.2)) 0 k).1.valMinAbs) = s := by
    have read (j) (m : j ∈ C) {t k u} (b : kept (w'.bench j) = [(t, k, u)]) : ((v.1 j).bind (·.2.head?)).elim 0 (·.2.2) = u := by
      have := p j m
      rw [show kept (w'.bench (id j)) = _ from b] at this
      obtain ⟨a, ea, eb⟩ := Option.map_eq_some_iff.1 this
      rw [ea, Option.bind_some, eb]; rfl
    interval_cases ρ
    · exact point_back hG.1 sub hC.ge made.secret.2.1.1 made.secret.2.2 fun j m => read j m (moved.old j (mem_sdiff.2 ⟨sub m, none' j⟩))
    · exact point_back hG.1 sub hC.ge made.secret.2.1.1 (moved.same.2.2.trans made.secret.2.2) fun j m => read j m (moved.new j (mem_sdiff.2 ⟨sub m, none' j⟩)).1
  refine ⟨got, fl, q.trans moved.within.1.1, fun b => ?_, ?_, ?_⟩
  · have : #(G.members ρ ∩ v.2.fallen) ≤ G.f ρ := b.1 ρ
    rw [fl, inter_eq_right.2 sub] at this
    omega
  · obtain ⟨i, run, y, u, n, m, a⟩ := moved.within.2.2.2.2.1
    exact ⟨i, run, y, u, n, (r _).2 (.inl m), a⟩
  · have := moved.same.2.1
    simp only [Prod.mk.injEq] at this
    rw [this.2.1, this.2.2]
    exact got ▸ made.secret.2.1
theorem refuses_holds : Refuses := fun G T X S h x key i task period u hT sh n => by
  obtain ⟨d, a, b⟩ := Moves.refuses (G.static ∅) (old T) X x (h i) key i task period u hT.old sh n
  exact ⟨d, congrArg (Option.map _) a, b⟩
/-- No first call of the code names a session. -/
theorem opens_unmarked {S : MoulinMajority.Setup} {T X pk i seed hedge d p task period u joins} : ∀ w ∈ Moves.opens (G := S) T X pk i seed hedge d p task period u joins, w.1.mark = none := by
  let P (o : Option (MoulinMajority.Sealed.OnBytes.Moves.Said S × Moves.Bench S)) : Prop := ∀ w ∈ o, w.1.mark = none
  have af {γ : Type} (r : Aeneas.Std.Result γ) (f) (h : ∀ x, P (f x)) : P (after r f) := by unfold after; split; exacts [h _, nofun]
  have rd (ρ o f) (h₀ : P o) (h : ∀ x, P (f x)) : P (Moves.reading T pk ρ o f) := af _ _ fun x => by
    cases x
    · dsimp only; split; exacts [nofun, h₀]
    · exact h _
  have sh (n c k f) (h : ∀ x, P (f x)) : P (Moves.sharing X n c k f) := af _ _ fun _ => af _ _ fun _ => h _
  have no : P (some ({}, d)) := fun _ e => by cases e; rfl
  have yes (y : MoulinMajority.Sealed.OnBytes.Moves.Said S) (b) (h : y.mark = none) : P (some (y, b)) := fun _ e => by cases e; exact h
  have el {γ : Type} (o : Option γ) (a f) (h₀ : P a) (h : ∀ x, P (f x)) : P (o.elim a f) := by cases o; exacts [h₀, h _]
  have nn : P none := nofun
  show P _
  unfold Moves.opens
  dsimp only
  repeat' first | exact no | exact nn | exact yes _ _ rfl | refine rd _ _ _ no fun _ => ?_ | refine sh _ _ _ _ fun _ => ?_ | refine el _ _ _ no fun _ => ?_ | refine af _ _ fun _ => ?_ | split
theorem untrusted_holds : Untrusted := fun G T X e S h x O key ρ title i period u hT => by
  intro cx t ok inj apart hl hi
  obtain ⟨y, b, s, st, n, a, wd, tr, pr⟩ := (Moves.starts (G.static ∅) (old T) X x (h i) O key ρ title i period u hT.old ok inj apart hl).1 hi
  obtain ⟨sl, dc⟩ := Moves.Start.short (M := Moves.Start.machine (old T) X x i (h i)) hT.old.laid.ok ok hl fun ρ => X.hashOf "cohort" [T.bytes (keysOf X.K x) ρ]
  let z : Given G := .inr (.open 0 (MoulinMajority.encode (MoulinMajority.Sealed.OnBytes.Moves.Making.written cx title (Refine.Moulin.keyHashAt X key) t)) period u (some key))
  have sh : Short z := ⟨sl, fun _ => by rw [Refine.Moulin.part]; erw [dc]; exact hl⟩
  have cd : coded T X i ((opening X.K S h x).store i) ((opening X.K S h x).bench i) z = some (y.up, b) := congrArg (Option.map _) a
  have mk : y.mark = none := by rw [Moves.step] at a; exact opens_unmarked (y, b) a
  let w := opening X.K S h x
  let w' : World X.K G := { w with log := w.log.add (.step i 0 ((upBidden z).map id fun _ => .copy 0 0) y.up []), bench := update w.bench i b, taken := update w.taken i (z :: w.taken i) }
  have mv : World.move T X (.step i 0 z) w = pure (some y.up, w') := by
    rw [World.move, if_pos ⟨sh, by simp [w, opening, Log.Corrupt], by simp [z]⟩, cd]
  have ev : w'.log.events = [.step i 0 (.inr (.copy 0 0)) y.up []] := rfl
  have nr (t rid) : ¬ Ran w'.log t rid := fun ⟨j, run, x', y', k, l, m, v⟩ => by
    rw [ev, List.mem_singleton] at m
    cases m
    simp [MoulinMajority.Sealed.OnBytes.Moves.Said.up, mk] at v
  refine ⟨y.up, n, w', ?_, congrArg MoulinMajority.Sealed.OnBytes.Word.up wd, rfl, ⟨_, by simp only [w', update_self]; exact pr, rfl, by simp [label]⟩, ⟨fun ρ => ?_, fun t rid v => (nr t rid v).elim⟩, ?_, fun v => ?_⟩
  · show _ ∈ (fixed e (World.move T X (.step i 0 z) w >>= fun r => pure (r.1, r.2))).support
    rw [mv]; exact (PMF.mem_support_pure_iff ..).2 rfl
  · simp [Log.Corrupt, ev]
  · simp [Caps, nr]
  · obtain ⟨j, run, x', y', l, m, -⟩ := v [] i 0 _ _ _ [] ev (title, key.up) (by simp [MoulinMajority.Sealed.OnBytes.Moves.Said.up, tr])
    cases m
end Refine.MoulinSealedBound.AdaptiveMoves
