import RobustTables.Proof.Luck.FramesWalk

/-! # What players leave: honest requests and the calls of the cheaters -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Frame
variable {p : Profile} {X : Firm p} (C : Finset p.Party) (key : Key) {Z : X.Cheats}
/-- What stays while points in `n` are named, sets in `c` are chosen, and the coordinator forms leaves and roots in `e`. -/
structure Close (n : Option Item → Prop) (c : Name → Finset Name → Prop) (e : X.Early → Prop) (σ σ' : St Z) : Prop where
  sane : Sane C key σ'.2.1
  later : Later σ.2.1 σ'.2.1
  grown : Grown σ.2.2 σ'.2.2
  front : Leaves' n c σ.2.1.1 σ'.2.1.1
  heard : ∀ z, σ.1.asked z ≠ none → σ'.1.asked z ≠ none
  holds : Holds C σ.1.asked σ.2.2 → Holds C σ'.1.asked σ'.2.2
  known : ∀ z, Mine C z → ¬ e z → σ'.2.2 (fore z) ≠ none → σ.2.2 (fore z) ≠ none ∨ σ'.1.asked z ≠ none
  roots : σ'.1.roots = σ.1.roots
variable {C key} {n : Option Item → Prop} {c : Name → Finset Name → Prop} {e : X.Early → Prop} {σ σ' σ'' : St Z}
theorem holds_grown {A : X.Asked} {T T' : Tabs X} (h : Holds C A T) (g : Grown T T') : Holds C A T' := fun z v m a => g _ _ (h z v m a)
theorem Leaves'.trans {F F' F'' : X.Front} (h : Leaves' n c F F') (h' : Leaves' n c F' F'') : Leaves' n c F F'' :=
  ⟨fun y e => (h'.1 y e).trans (h.1 y e), fun b => (h'.2 b).elim (fun e => by rw [e]; exact h.2 b) .inr⟩
theorem Close.trans (h : Close C key n c e σ σ') (h' : Close C key n c e σ' σ'') : Close C key n c e σ σ'' where
  sane := h'.sane
  later := later_trans h.later h'.later
  grown := h.grown.trans h'.grown
  front := h.front.trans h'.front
  heard z a := h'.heard z (h.heard z a)
  holds a := h'.holds (h.holds a)
  known z m a t := (h'.known z m a t).elim (fun t => (h.known z m a t).imp_right (h'.heard z)) .inr
  roots := h'.roots.trans h.roots
theorem Close.still {N N' : X.Net Z.σ} {u : X.State × Tabs X} (s : Sane C key u.1) (a : N'.asked = N.asked) (r : N'.roots = N.roots) :
    Close C key n c e (N, u) (N', u) :=
  ⟨s, later_refl _, .refl _, same rfl rfl, fun _ h => by rwa [a], fun h => by rwa [a], fun _ _ _ h => .inl h, r⟩

variable (C key n c e) (C' : Finset p.Party) (Q : ℕ) (h : Host X)
/-- Each run of the player from the record `N` leaves what must stay, where `f` reads the record at its end. -/
def Goes {α : Type} (A : X.Player α) (N : X.Net Z.σ) (f : α → X.Net Z.σ) : Prop := ∀ u : X.State × Tabs X, Sane C key u.1 →
  ∀ r ∈ (lawWith (onMove C C' Q key h) A u).support, Close C key n c e (N, u) (f r.1, r.2)
variable {C key n c e C' Q h} {α β : Type} {N : X.Net Z.σ}
theorem Goes.pure {a : α} {f : α → X.Net Z.σ} (x : (f a).asked = N.asked) (y : (f a).roots = N.roots) : Goes C key n c e C' Q h (pure a) N f := by
  intro u s r hr; rw [mem_lawWith_pure.1 hr]; exact .still s x y
theorem Goes.bind {A : X.Player α} {k : α → X.Player β} {f : α → X.Net Z.σ} {f' : β → X.Net Z.σ} (a : Goes C key n c e C' Q h A N f)
    (b : ∀ x, Goes C key n c e C' Q h (k x) (f x) f') : Goes C key n c e C' Q h (A >>= k) N f' := by
  intro u s r hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  exact (a u s y hy).trans (b y.1 y.2 (a u s y hy).sane r hr)
theorem Goes.map {A : X.Player α} {k : α → β} {f' : β → X.Net Z.σ} (a : Goes C key n c e C' Q h A N fun x => f' (k x)) :
    Goes C key n c e C' Q h (k <$> A) N f' := by
  intro u s r hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  exact a u s y hy
theorem Goes.serve {Y σ : Type} {R : Y → Type} {k : (x : Y) → σ → X.Player (R x × σ)} {f : σ → X.Net Z.σ}
    (hk : ∀ x t, Goes C key n c e C' Q h (k x t) (f t) fun r => f r.2) (A : Prog Y R α) (t : σ) :
    Goes C key n c e C' Q h (A.serve k t) (f t) fun r => f r.2 := by
  induction A generalizing t with
  | ret a => exact .pure rfl rfl
  | draw l A ih => intro u s r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b t u s r hb
  | ask x A ih => exact (hk x t).bind fun y => ih y.1 y.2

variable {ε : ℝ} {g : X.Fixed} {H : Bytes → Out} {ν : Shares → PMF Pair}
theorem close_move (hk : Sound.Keeps) (fine : X.Fine C C' ε) {x : Bytes ⊕ X.Move} (ok : Allowed C n c e x) {u : X.State × Tabs X} (s : Sane C key u.1) :
    ∀ r ∈ (onMove C C' Q key (ahead H ν g) x u).support, Close C key n c e (N, u) (N, r.2) := by
  intro r hr
  obtain ⟨t, T⟩ := u
  have m := (hk p X C C' Q ε key _ fine).2 _ _ _ _ (moves_of_mem C C' Q key hr (.refl _)) s
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have w := walks_move C' Q key x t ok
  have gr := grown_mixed hy
  refine ⟨m.1, m.2, gr, w.ends T y hy, fun _ a => a, fun a => holds_grown a gr, fun z mz ez a => .inl ?_, rfl⟩
  rwa [← new_mixed w.calls hy (fore z) ⟨z, rfl, mz, ez⟩]
/-- A player whose moves are allowed. -/
theorem goes_walks (hk : Sound.Keeps) (fine : X.Fine C C' ε) {A : X.Player α} (w : Walks (Allowed C n c e) (fun _ => True) A) :
    Goes C key n c e C' Q (ahead H ν g) A N fun _ => N := by
  induction A with
  | ret a => exact .pure rfl rfl
  | draw l A ih => intro u s r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (w b) u s r hb
  | ask x A ih =>
    intro u s r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have a := close_move (N := N) hk fine w.1 s y hy
    exact a.trans (ih y.1 (w.2 _) y.2 a.sane r hb)
theorem walks_play {x : X.Move} (ok : Allowed C n c e (.inr x)) : Walks (Allowed C n c e) (fun _ => True) (play x) :=
  .call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (x := .inr x) ok
theorem walks_late (x : X.Step) : Walks (Allowed C n c e) (fun _ => True) (play (.late x)) := walks_play trivial
theorem mine_drawn {z : X.Early} (m : Mine C z) : ¬ Firmly (fore z) := by cases z <;> first | exact m.elim | exact id
/-- A call of an oracle ahead of the message leaves its value in the table. -/
theorem ask_value {z : X.Early} (m : ¬ Firmly (fore z)) {u : X.State × Tabs X} {r} (hr : r ∈ (lawWith (onMove C C' Q key (ahead H ν g)) (play (.ask z)) u).support) :
    r.2.2 (fore z) = some r.1 := by
  rw [play, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  have hw' : w ∈ (ahead H ν g (fore z) u.2).support := by rw [← lawWith_call (ahead H ν g)]; exact hw
  exact ((mem_mixed hw').resolve_left fun a => m a.1).2.1
theorem goes_peep (hk : Sound.Keeps) (fine : X.Fine C C' ε) (fixed : Set Item) (x : Bytes ⊕ X.Peep) (T : X.Asked) :
    Goes C key n c e C' Q (ahead H ν g) (peep fixed x T) { N with asked := T } fun r => { N with asked := r.2 } := by
  have still {γ : Type} {A : X.Player γ} (w : Walks (Allowed C n c e) (fun _ => True) A) :
      Goes C key n c e C' Q (ahead H ν g) A { N with asked := T } fun _ => { N with asked := T } := goes_walks hk fine w
  rcases x with z | x
  · exact .map (still (.call (R := Two (fun _ => Out) (Firm.Move.Reply (X := X))) (x := .inl z) trivial))
  cases x with
  | early z =>
    refine .map fun u s r hr => ?_
    have a := goes_walks (n := n) (c := c) (e := fun y => y = z) (N := { N with asked := T }) hk fine (walks_play (x := .ask z) fun _ => rfl) u s r hr
    refine ⟨a.sane, a.later, a.grown, a.front, fun y hy => ?_, fun hT y v m hy => ?_, fun y m _ t => ?_, rfl⟩
    · by_cases q : y = z
      · subst q; simp
      · simpa [update_of_ne q] using hy
    · by_cases q : y = z
      · subst q
        simp only [update_self, Option.some.injEq] at hy
        rw [← hy]; exact ask_value (mine_drawn m) hr
      · simp only [update_of_ne q] at hy; exact a.holds hT y v m hy
    · by_cases q : y = z
      · subst q; exact .inr (by simp)
      · refine (a.known y m q t).imp_right fun b => ?_
        simpa [update_of_ne q] using b
  | keys a => exact .map (still (.ite (fun _ => walks_play trivial) fun _ => .pure trivial))
  | shown y => exact .map (still (walks_play trivial))
  | late z =>
    cases z with
    | tag v i j k => exact .map (still (.ite (fun _ => walks_late _) fun _ => .pure trivial))
    | weights d => exact .map (still (.ite (fun _ => walks_late _) fun _ => .pure trivial))
    | _ => exact .map (still (walks_late _))
  | _ => exact .map (still (walks_late _))
theorem goes_tell (hk : Sound.Keeps) (fine : X.Fine C C' ε) (w : X.Word) (N : X.Net Z.σ) :
    Goes C key n c e C' Q (ahead H ν g) (tell Z w N) N (·.2) := by
  refine .map fun u s r hr => ?_
  have a := Goes.serve (f := fun T => { N with asked := T }) (fun x T => goes_peep (n := n) (c := c) (e := e) hk fine N.fixed x T) (Z.act w N.own) N.asked u s r hr
  exact ⟨a.sane, a.later, a.grown, a.front, a.heard, a.holds, a.known, a.roots⟩
end Frame

end RobustTables.Luck
