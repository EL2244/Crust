import MoulinUnaided.Proof.Joined.Told
import MoulinUnaided.Proof.EngineWitness.PathEnter
/-! # The replies of a batch that passes tell the public values that enter the later game -/
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Enter
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {U : Upper F} {ρ : Rules G} {s : Crs G} {t : Moulin.Engine.Task G} {o : ℕ}

/-- The code only draws, and each of its ends meets `E`. -/
def Still (E : α → Prop) : Mid F α → Prop
  | .ret a => E a
  | .coin _ k => ∀ i, Still E (k i)
  | .ask (.draw ..) k => ∀ z, Still E (k z)
  | .ask _ _ => False
variable {E : α → Prop} {E' : β → Prop}
theorem Still.bind {p : Mid F α} {f : α → Mid F β} (h : Still E p) (h' : ∀ a, E a → Still E' (f a)) : Still E' (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => cases x with
    | draw => exact fun z => ih z (h z)
    | _ => exact h.elim
theorem mid_split {p : Mid F α} {f : α → Mid F β} {z r} (h : r ∈ (mid H U (p >>= f) z).support) :
    ∃ a z', (a, z') ∈ (mid H U p z).support ∧ r ∈ (mid H U (f a) z').support := by
  unfold mid at h
  rw [serve_bind, lawM_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨x, h, h'⟩ := h
  exact ⟨x.1, x.2, h, h'⟩
theorem Still.mem {p : Mid F α} (h : Still E p) {z r} (m : r ∈ (mid H U p z).support) : E r.1 ∧ r.2 = z := by
  induction p generalizing r with
  | ret a => obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨h, rfl⟩
  | coin n k ih => obtain ⟨i, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih i (h i) m
  | ask x k ih => cases x with
    | draw exact l =>
      obtain ⟨x, hx, m⟩ := (PMF.mem_support_bind_iff ..).1 ((congrArg (r ∈ PMF.support ·)
        (lawM_bind H (around U (.draw exact l) z) fun x => (k x.1).serve (around U) x.2)).mp m)
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((congrArg (x ∈ PMF.support ·) (lawM_map ..)).mp hx)
      exact ih y (h y) m
    | _ => exact h.elim
theorem still_advance (exact : Bool) (p : PartyProg G α) : Still (fun _ => True) (advance (F := F) exact p) := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => cases x with
    | draw l => exact ih
    | send m => trivial
theorem Heeds.still {P bs} (exact : Bool) {p : PartyProg G (Option α)} (hp : Heeds P bs p) : Still (Stop.Heeds P bs) (Moulin.Engine.advance (F := F) exact p) := by
  induction p with
  | ret a => exact hp
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => cases x with
    | draw l => exact fun z => ih z (hp z)
    | send m => exact hp

abbrev heard (a : Run G) : List (Body G) := a.dg.2.reverse.map (·.body)
variable (ρ t) in
/-- A run on the task, whose outputs are those that its replies tell. -/
structure Good (a : Run G) : Prop where
  task : a.dg.1 = t
  kept : ∀ k ∈ a.kept, Says (ρ.lay t) (heard a) k
  wait : ∀ y ∈ a.wait, y.1 ≠ some .four ∧ ∀ x : Got G, x.g = 0 → Tells (ρ.lay t) (heard a ++ [x.body]) (y.2 x).run
variable (ρ t o) in
def Inv (w : World G) : Prop := ∀ c a, o ≤ c → w.runs[c]? = some a → Good ρ t a
theorem Inv.set {w w' : World G} (I : Inv ρ t o w) {c b} (e' : w'.runs = w.runs.set c b) (g : Good ρ t b) : Inv ρ t o w' := fun c' a hc e => by
  rw [e', List.getElem?_set] at e
  split_ifs at e
  exacts [Option.some.inj e ▸ g, I c' a hc e]
theorem still_settle {w : World G} (I : Inv ρ t o w) (c) {a : Run G} (ha : a.dg.1 = t) (hk : ∀ k ∈ a.kept, Says (ρ.lay t) (heard a) k)
    {p : Steps G (Kept G)} (hp : Tells (ρ.lay t) (heard a) p.run) : Still (fun r => Inv ρ t o r.2) (w.settle (real (F := F) ρ s) c a p) := by
  refine (hp.still _).bind fun r hr => ?_
  rcases r with (_ | k) | ⟨m, k⟩
  · exact I.set rfl ⟨ha, hk, fun _ e => nomatch e⟩
  · show Inv ρ t o (ite _ _ _ : Seen G × World G).2
    split_ifs
    exacts [I.set rfl ⟨ha, hk, fun _ e => nomatch e⟩, I.set rfl ⟨ha, hr, fun _ e => nomatch e⟩]
  · exact I.set rfl ⟨ha, hk, fun y e => Option.some.inj e ▸ hr⟩
variable (ρ s t o) in
/-- The moves only draw, and they keep the runs good. -/
def Tends (p : Relay F α) : Prop := ∀ w, Inv ρ t o w → Still (fun r => Inv ρ t o r.2) (p.serve (answer ρ s (real ρ s)) w)
theorem Tends.bind {p : Relay F α} {f : α → Relay F β} (h : Tends ρ s t o p) (h' : ∀ a, Tends ρ s t o (f a)) : Tends ρ s t o (p >>= f) :=
  fun w I => by rw [serve_bind]; exact (h w I).bind fun r I => h' r.1 r.2 I
theorem tends_call {x : Move F} (h : ∀ w, Inv ρ t o w → Still (fun r => Inv ρ t o r.2) (answer ρ s (real ρ s) x w)) : Tends ρ s t o (Coin.call x) :=
  fun w I => (h w I).bind fun _ I => I
theorem tends_roll (l d) {f : ℕ → Party G → Relay F β} (h : ∀ c j, Tends ρ s t o (f c j)) : Tends ρ s t o (roll l d f) := by
  refine Tends.bind (p := List.mapM _ _) ?_ fun _ _ I => I
  induction l.zipIdx with
  | nil => exact fun _ I => I
  | cons x l ih => rw [List.mapM_cons]; exact (h x.2 x.1).bind fun _ => ih.bind (f := fun _ => pure _) fun _ _ I => I
theorem tends_start (hL : (ρ.lay t).Fits t) (ht : t.to = none) (j) : Tends ρ s t o (Coin.call (Move.start (F := F) j t)) := tends_call fun w I => by
  rw [answer]
  dsimp only
  refine iteInduction (motive := Still _) (fun q => (still_advance _ _).bind fun r _ => ?_) fun _ => I
  rcases r with x | _
  swap; · exact I
  have hj : j ∈ t.old := by simpa [Moulin.Engine.Task.new, ht] using (mem_sdiff.1 q.2.1).1
  have I' : Inv ρ t o { w with runs := w.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩] } := fun c a hc e => by
    rw [List.getElem?_append] at e
    split_ifs at e
    · exact I c a hc e
    · obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e); exact ⟨rfl, nofun, nofun⟩
  refine still_settle I' _ rfl (fun _ e => by cases e) ?_
  rw [if_pos hj]
  show Tells _ _ (OptionT.run (ite _ ((scene ρ s t).party j x) _))
  rw [ite_self]
  exact tells_party (scene ρ s t) hL ht j x
theorem tends_reply {c} (hc : o ≤ c) (r held off) : Tends ρ s t o (Coin.call (Move.reply (F := F) c r held off)) := tends_call fun w I => by
  rw [answer]
  rcases e : w.runs[c]? with _ | a
  · exact I
  have g := I c a hc e
  rcases e' : a.wait with _ | ⟨n, k⟩
  · simp only [e']; exact I
  obtain ⟨four, go⟩ := g.wait _ e'
  simp only [e', if_neg four, pure_bind]
  refine iteInduction (motive := Still _) (fun _ => still_settle I _ (by exact g.task) (fun k hk => ?_) ?_) fun _ =>
    I.set rfl ⟨by exact g.task, by exact g.kept, fun _ e => nomatch e⟩
  · rw [heard, bodies_cons]; exact (g.kept k hk).append _
  · rw [heard, bodies_cons]; exact go ⟨r.body, _, _, _, 0, _⟩ rfl
theorem told_pass {w₁ w : World G} (I : Inv ρ t o w₁) {v y z z'} (h : ((some y, w), z') ∈ (mid H U (answer ρ s (real ρ s) (.pass o v) w₁) z).support) :
    ∃ a e, w.runs[o]? = some a ∧ e.t = t ∧ toldBy (ρ.lay t) a.dg.2 = some e.told ∧ (some y, z') ∈ (distM H (U.enter v e z)).support := by
  have no {w'} (m : ((some y, w), z') ∈ (mid H U (pure (none, w')) z).support) : False := by cases (PMF.mem_support_pure_iff ..).1 m
  rw [answer] at h
  rcases e : w₁.runs[o]? with _ | a <;> simp only [e] at h
  · exact (no h).elim
  split_ifs at h
  swap; · exact (no h).elim
  obtain ⟨r, z₃, m, h'⟩ := mid_split (p := (real ρ s).pass w₁ o a v) h
  clear h
  obtain ⟨q, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 h')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
  have g := I o a le_rfl e
  rcases e₁ : w₁.entry ρ s a with _ | en <;> simp only [real, e₁, Option.elim] at m
  · cases (PMF.mem_support_pure_iff ..).1 m
  refine ⟨a, en, e, ?_⟩
  obtain ⟨k, hk, e₁⟩ := Option.bind_eq_some_iff.1 e₁
  obtain ⟨out, ho, e₁⟩ := Option.bind_eq_some_iff.1 e₁
  obtain rfl := Option.some.inj e₁
  exact ⟨g.task, g.kept k hk out ho, (congrArg (fun p => _ ∈ (distM H p).support) (bind_pure (U.enter v _ z))).mp m⟩
/-- **A batch that the relay passes enters outputs whose public values are told by the digest of its first run.** -/
theorem told_entered (hL : (ρ.lay t).Fits t) (ht : t.to = none) {w₀ w : World G} {L n v y z z'} (h : ((some y, w), z') ∈ (distM H
    (((relaysAt w₀.runs.length t L n v).serve (answer ρ s (real ρ s)) w₀).serve (around U) z)).support) : ∃ a e, w.runs[w₀.runs.length]? = some a ∧
      e.t = t ∧ toldBy (ρ.lay t) a.dg.2 = some e.told ∧ (some y, z') ∈ (distM H (U.enter v e z)).support := by
  generalize ho : w₀.runs.length = o at h ⊢
  have I₀ : Inv ρ t o w₀ := fun c a hc e => absurd (List.getElem?_eq_some_iff.1 e).1 (by omega)
  have loop (l : List ℕ) (x) : Tends ρ s t o (l.foldlM (At.flight F o t L) x) := by
    induction l generalizing x with
    | nil => exact fun _ I => I
    | cons i l ih => rw [List.foldlM_cons]; exact Tends.bind (tends_roll _ _ fun c j => tends_reply (Nat.le_add_right o c) _ _ _) ih
  have front : Tends ρ s t o (roll (seats t) none (fun _ j => Coin.call (Move.start (F := F) j t)) >>= (List.range n).foldlM (At.flight F o t L)) :=
    (tends_roll _ _ fun _ j => tends_start hL ht j).bind (loop _)
  rw [At.relays_eq, ← LawfulMonad.bind_assoc] at h
  generalize roll (seats t) none (fun _ j => Coin.call (Move.start (F := F) j t)) >>= (List.range n).foldlM (At.flight F o t L) = p at h front
  rw [serve_bind] at h
  obtain ⟨⟨x, w₁⟩, z₁, h₁, h₂⟩ := mid_split (p := p.serve (answer ρ s (real ρ s)) w₀) h
  obtain ⟨I, rfl⟩ := (front w₀ I₀).mem h₁
  refine told_pass (s := s) I ((congrArg (fun p => _ ∈ (mid H U p z₁).support) ?_).mp h₂)
  exact bind_pure (answer ρ s (real ρ s) (.pass o v) w₁)
end MoulinUnaided.Engine.Witness.Enter
