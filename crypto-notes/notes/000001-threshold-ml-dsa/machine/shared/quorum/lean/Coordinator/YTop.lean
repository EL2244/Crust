import Coordinator.YWalk
import Coordinator.JFin
import Coordinator.FFin
/-! A scheme for the play on one line serves the play with clones. -/
namespace Threshold.Moulin.Out.Y
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang Orc
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {R : Coordinator} {ask : Lang.Proc} {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops}
  {c : Docket} {w : World Store} {G : Nat → Option SP} {α β δ τ : Type}

def Asked (c : Docket) (u : Bytes) : Prop := IsBytes u ∧ (u.head? = some 7 ∨ u.take 2 ∈ [[8, phNo c.I], [11, phNo c.I]])
theorem serve_at {m} {x y : PartySlots} {k u a z b} (e : y k = x k) (g : Gives O (c.serve m x k u) (a, upd x k z, b)) :
    Gives O (c.serve m y k u) (a, upd y k z, b) := by
  have t : ∀ {v : PartySlots}, upd x k z = v → z = v k := fun h => by rw [← h]; simp [upd]
  unfold Docket.serve at g ⊢
  rw [e]
  split at g
  · next h =>
    obtain ⟨rfl, g0, rfl⟩ : a = [] ∧ upd x k z = x ∧ b = false := by simpa [Gives] using g
    rw [t g0, ← e, upd_self]; exact rfl
  · obtain ⟨l, g1, g2⟩ := Gives.bind_iff.1 g
    obtain ⟨rfl, g3⟩ := Prod.mk.inj g2
    obtain ⟨g4, rfl⟩ := Prod.mk.inj g3
    have g5 := t g4
    simp only [upd, if_true] at g5
    rw [g5]
    exact g1.map _
theorem ground (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hO : Tied O o) : let U := setup W hW
    Ground O (fun _ => codeMachine code) R W c (fun st => (∃ s t, Called c s ∧ Link (Rep W U o) (Rep' o) o U s st t) ∨ Rest (Rep W U o) (Rep' o) o U c G st)
      (Asked c) fun z => ∃ x, Sat (Rep W U o) o U x z := by
  refine ⟨fun st x f => ?_, fun st f k u m => ?_, fun k z u h ⟨x, a⟩ b => ?_⟩
  · rcases f with ⟨s, t, F, a⟩ | a
    · obtain ⟨r, g, -, b⟩ := one_move hR hL hS hO F [] a x
      exact ⟨r, by rw [mv, F.len]; exact g, .inl ⟨s, _, F, b nofun⟩⟩
    · exact let ⟨r, g, b⟩ := rest_move hR hL hS hO (Nat.min_le_right ..) a x; ⟨r, g, .inr b⟩
  · rcases f with ⟨s, t, F, a⟩ | a
    · rw [Asked, ← F.eq.2]; exact (a.queue.2 _).2 u (a.queue.1 k ▸ m)
    · rcases (a.2.2.2 k).2.1 with e | e <;> rw [e] at m
      · cases m
      · rw [List.mem_singleton.1 m]
        exact ⟨fun x m => (List.mem_cons.1 m).elim (fun e => by omega) (st_isBytes_nat _ x), .inl rfl⟩
  · have lt : (c.who k).2 < 256 := Nat.lt_of_lt_of_le h.1 (Nat.le_trans (hW _).2.2.2.1 (by decide))
    obtain ⟨y, g, -, d⟩ := serve_gives (c := c) (s := sheetOf c ⟨0, []⟩) (i := ⟨_, lt⟩) (x := fun _ => z) (n := k) hR hL hO a rfl rfl b.1 b.2
    exact ⟨_, y, fun v e => serve_at e g, _, d⟩
theorem linked_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') {E Ω pad σ t b gs fs u} (hE : envLaw.Supp E)
    (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u) (B : Player Pools) :
    Always (oracleOf Ω E pad) (fun r => ∃ B', Gives (oracleOf Ω E pad) (c.play code R W w B') r) (c.linked (fun _ => codeMachine code) R W w B) := by
  have hO := tied Ω hE hp
  obtain ⟨G, g, -⟩ := cast_of hL h c
  have v : Gives (oracleOf Ω E pad) (c.opening R W w (c.partySlots w)) _ := (events_gives ..).map _
  refine linked_le (ground (G := G) hR hL hS hO) v ?_ (fun k => ⟨_, g.sat k⟩) (fun k P m e => ?_) B
  · by_cases hs : ∃ s, c.Has s
    · obtain ⟨s, hs⟩ := hs
      obtain ⟨k, k1, -⟩ := key_of hL g hs
      obtain ⟨_, -, -, a⟩ := always_at v (walk hR hL hS hO k1 g.sat h.flag (.ret []))
      exact .inl ⟨_, _, fits_of k1, a⟩
    · obtain ⟨a1, a2, a3, -⟩ := always_at v (idle hR hL hS hO hs g.sat h.flag (.ret []))
      refine .inr ⟨a1, a2, a3, fun n => ⟨.inl (g.sat n), ?_, fun x y => ?_⟩⟩
      · dsimp only
        split
        · exact .inr rfl
        · exact .inl rfl
      · dsimp only at y
        rw [if_pos (List.mem_range.1 (List.mem_filter.1 x).1)] at y
        cases y
  · obtain ⟨j, y⟩ := List.getElem?_of_mem m
    obtain ⟨G', g', -⟩ := cast_of hL h { c with hs := .replicate (k + 1) j }
    have a := g'.sat k
    rw [Docket.partySlots, List.getElem?_replicate, if_pos (Nat.lt_succ_self k), Option.bind_some, y, Option.filter_some, if_pos (by exact decide_eq_true e)] at a
    exact ⟨_, a⟩

/-- All results have the property p, whatever the oracle answers. -/
def Ever {X A : Type} (p : α → Prop) : Prog X A α → Prop
  | .ret a => p a
  | .ask _ k => ∀ y, Ever p (k y)
  | .coin _ k => ∀ y, Ever p (k y)
theorem Ever.bind {X A : Type} {p : α → Prop} {q : β → Prop} {T : Prog X A α} {f : α → Prog X A β} (h : Ever p T) (k : ∀ a, p a → Ever q (f a)) :
    Ever q (T.bind f) := by
  induction T with
  | ret a => exact k a h
  | ask x g ih => exact fun y => ih y (h y)
  | coin d g ih => exact fun y => ih y (h y)
theorem Ever.triv {X A : Type} (T : Prog X A α) : Ever (fun _ => True) T := by
  induction T with
  | ret a => trivial
  | ask x g ih => exact ih
  | coin d g ih => exact ih
theorem Ever.budget {p : α → Prop} {T : Orc α} {f : α → Orc β} {n x : Nat} (h : Ever p T) (a : T.Budget (fun _ => 1) n)
    (k : ∀ r, p r → (f r).Budget (fun _ => 1) x) : (T.bind f).Budget (fun _ => 1) (n + x) := by
  induction T generalizing n with
  | ret r => exact (k r h).mono (Nat.le_add_left ..)
  | ask y g ih => exact ⟨Nat.le_trans a.1 (Nat.le_add_right ..), fun z => (ih z (h z) (a.2 z)).mono (by have := a.1; omega)⟩
  | coin d g ih => exact fun z m => ih z (h z) (a z m)
abbrev Few (s : Stage τ) : Prop := s.good.length ≤ 128
theorem few_run {s : Stage τ} (h : Few s) (p a b c d) : Ever (fun r => Few r.2) (s.run p a b c d) := (Ever.triv _).bind fun _ _ => h
theorem few_move {sv n hon} {s : Stage τ} (h : Few s) (x : Move) : Ever (fun r => Few r.2) (move R sv n hon s x) := by
  have f : ∀ p, (s.good.filter p).length ≤ 128 := fun p => Nat.le_trans (List.length_filter_le ..) h
  have t : ∀ {s : Stage τ} a b, Few s → Ever Few ((s.run R.take a b).map (·.2)) := fun a b h => (few_run h ..).bind fun _ y => y
  have r : ∀ y (l : List Nat) (s : Stage τ), Few s → Ever Few (l.foldlM (ringS R y) s) := fun y l => by
    induction l with
    | nil => exact fun _ h => h
    | cons k l ih => exact fun s h => Ever.bind (p := Few) (T := ringS R y s k) ((few_run h ..).bind fun _ y => y) ih
  cases x with
  | xof p => exact fun _ => h
  | drop k => exact f _
  | next y => exact ((Ever.triv _).bind fun _ _ => r y _ _ (f _)).bind fun _ y => y
  | hand k a =>
    refine Ever.bind (p := Few) ?_ fun _ y => y
    dsimp only
    split
    · exact t _ _ h
    · exact h
  | skip k =>
    refine Ever.bind (p := Few) ?_ fun _ y => y
    dsimp only
    split
    · exact t _ _ (f _)
    · exact h
  | take k =>
    refine Ever.bind (p := Few) ?_ fun _ y => y
    dsimp only
    split
    · split
      · exact (Ever.triv _).bind fun _ _ => t _ _ (f _)
      · exact h
    · exact h
theorem few_relink {m} {s : Stage Pools} (h : Few s) (x : Move) : Ever (fun r => Few r.2) (c.relink m R W s x) := by
  cases x with
  | take k => exact h
  | skip k => exact h
  | xof y => exact fun _ => h
  | drop k => exact Nat.le_trans (List.length_filter_le ..) h
  | next y => simp only [Docket.relink]; exact few_move h _
  | hand k a =>
    simp only [Docket.relink]
    split
    · exact few_move h _
    cases (s.side k).1[num a.nat.tail]? with
    | none => exact h
    | some e =>
      simp only [Option.elim_some]
      split
      · exact (Ever.triv _).bind fun _ _ => h
      · exact h
      · split
        · exact few_move (by exact h) _
        · exact h
      · exact h
theorem few_linked {m} (B : Player Pools) : Ever (fun r => Few r.2) (c.linked m R W w B) := by
  have v : ∀ (B : Player Pools) s, Few s → Ever (fun r => Few r.2) (B.via (c.relink m R W) s) := fun B => by
    induction B with
    | ret a => exact fun _ h => h
    | ask x k ih => exact fun s h => (few_relink h x).bind fun r y => ih _ _ y
    | coin d k ih => exact fun s h y => ih y s h
  exact (few_run (Nat.le_trans (List.length_filter_le ..) (by rw [List.length_range]; omega)) ..).bind fun r h => (v B _ h).bind fun _ y => y
theorem scheme_copy (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') {π : α → Docket} {tail} {fin : Setup → Env → β → _} {m lost}
    {look : (Num → Com) → α → World Store → List Nat × Stage PartySlots → Orc δ} {bad ghost}
    {test : (Num → Com) → α → World Store → List Nat × Stage PartySlots → Orc Bool}
    (h : Scheme Rep tail fin m lost (fun W a w B => ((π a).play code R W w B).bind (look W a w)) bad ghost)
    (e : ∀ W a w r, test W a w r = (look W a w r).map (bad W a w))
    (k : ∀ W a w r, (∀ d, (W d).Fit) → Few r.2 → (look W a w r).Budget (fun _ => 1) (2 ^ 33 * 127)) :
    Scheme Rep tail fin m (fun W a w B => ((π a).linked (fun _ => codeMachine code) R W w B).bind (test W a w))
      (fun W a w B => ((π a).linked (fun _ => codeMachine code) R W w B).bind (look W a w)) bad ghost := by
  refine ⟨fun W a w B => by rw [funext (e W a w), bind_map'], fun W a w B q n hW h1 h2 => ?_, h.few, h.short, h.mild, h.rare,
    fun W hW E pad Ω L hE hp a w σ t b gs fs u r => ?_⟩
  · exact ((few_linked B).budget ((run_budget (hS.cost _ List.mem_cons_self) ..).bind fun _ => budget_map (Prog.Budget.via (relink_budget
      (fun p m => hS.cost p (List.mem_cons_of_mem _ (List.mem_append_left [ask] m))) (serve_budget hR)) (h1.add (h2.scale _)) _) _)
      fun r => k W a w r hW).mono (by omega)
  · obtain ⟨y, t', b', v, b'', g1, g2, g3, g4, g5⟩ := h.claim W hW E pad Ω L hE hp a w σ t b gs fs u r
    exact ⟨y, t', b', v, b'', g1, g2, g3, g4, fun B => Always.bind ((linked_of hR hL hS hE hp r B).mono fun _ ⟨B', g⟩ => always_at g (g5 B'))⟩
attribute [local irreducible] Docket.linked Docket.play amiss lookF lacking F.look in
theorem copied_of (hR : Refines code room Rep) (hL : Laid code Rep) (hS : Serves R ask Rep') (hF : F.Firsts Rep') (H : Holds) (H' : Holds2) (S : Signs)
    (H'' : F.Found) : Copied code R ask (reduceF code room) (F.reduceD code room) :=
  ⟨bounded_by hR (scheme_copy hR hL hS (π := fun c => c) (look := fun _ c w r => lookF c w r.2) (test := fun W c w r => amiss W c w r.2)
    (scheme_of hR hL hS H H' S) (fun _ _ _ _ => amiss_eq _) fun _ _ _ _ _ _ => (look_budget _).mono (by decide)),
  bounded_by hR (scheme_copy hR hL hS (π := fun c => c.1) (look := F.look code ask) (test := fun W c w r => lacking code ask W c w r)
    (F.scheme_of hR hL hS hF H'') (fun _ _ _ => F.lacking_eq) fun _ _ _ _ _ => F.look_cost hR hS)⟩
end Threshold.Moulin.Out.Y
