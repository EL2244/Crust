import Graupel.Keygen.Links.Proof.Sim.Hosts
/-! # The parts of one step of a party, on the last store and at the simulator -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole
open Whole.Order (Takes)
open Graupel.Release (Entry)
variable {Λ : Tools} (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (v : Early)

/-- What the passed tests of the channel say about the reply p to party i. -/
structure World.Heard (W : World Λ) (i : Party) (p : Part) : Prop where
  digits : ∀ J, p = .digits J → ∀ k ∈ honest N C, W.log k 28 = some (W.a i).hist ∧ (k ≠ i → W.m.t.names k i = W.m.t.names i k)
  vows : ∀ c, p = .vows c → (∀ k ∈ honest N C, W.log k 30 = some (W.a i).hist ∧ c k = (W.a k).vow) ∧
    ∀ x ∈ C, x.val < N → (W.m.t.pads (Λ.sid (W.a i).hist.1, x, (c x).1)).isSome
  openings : ∀ r, p = .openings r → (∀ k ∈ honest N C, W.log k 31 = some (W.a i).hist ∧ r k = (W.a k).opening) ∧
    (∀ c ∈ C, c.val < N → W.m.t.prints (Λ.sid (W.a i).hist.1, c, r c) = some ((W.a i).vows c).1) ∧
    ∑ j ∈ honest N C, (W.s.pads j 31).2.2.2 + ∑ c ∈ C with c.val < N, (W.s.view i).commits c = 0
/-- A call of G keeps the relation, or two fingerprints meet. -/
def Hashing : Prop := ∀ (Λ : Tools) T N C v (W : World Λ) x, W.Core T N C v →
  ∀ r ∈ (Mid.answer N C v (.G x) W.m).support, r.2.lost ∨ World.Core T N C v { W with m := r.2 }
/-- The tests of the channel keep the relation, and they say Heard if they pass. -/
def Hears : Prop := ∀ (Λ : Tools) T N C v (W : World Λ) i tags (p : Part), W.Core T N C v → i ∈ honest N C →
  ((W.a i).view.take (W.a i).round (p.reply 0 0 0 0 0)).isSome → ((W.a i).hear N tags p).Calls isOther 0 ∧
  ∀ r ∈ (lawWith (lower N C v) ((W.a i).hear N tags p) (W.o, W.m)).support, r.2.2.lost ∨
    r.2.1 = W.o ∧ World.Core T N C v { W with m := r.2.2 } ∧ (r.1 → World.Heard N C { W with m := r.2.2 } i p)
/-- After the echo of round 28, a party gathers the points of the ideal run. -/
def Gathers : Prop := ∀ (Λ : Tools) T N C v (W : World Λ) i J, T ≤ N → W.Core T N C v → i ∈ honest N C → (W.a i).round = 28 →
  W.Heard N C i (.digits J) → lawWith (lower N C v) ((W.a i).gather T N) (W.o, W.m) = .pure (W.s.points T N C i, W.o, W.m)
/-- The ideal run takes the reply that the simulator names, its tests agree with those of the party, and the party is ready to send. -/
def Readies : Prop := ∀ (Λ : Tools) T N C loads v (W : World Λ) i (p : Part) sealed w b, W.Core T N C v → i ∈ honest N C →
  W.Heard N C i p → Takes W.o (W.a i).view (W.a i).round (p.reply 0 0 0 0 0) w →
  let ι := (W.a i).round
  let a : Seat Λ := { W.a i with points := if ι = 28 then W.s.points T N C i else (W.a i).points }
  let a' := a.after p sealed w
  let x := W.m.t.bare.told T N C b a'.face p
  ∃ w', Takes W.o (W.s.view i) (W.s.round i) x w' ∧ (W.s.Passes T N C loads i (W.s.view i) w' ι ↔ a.Passes T N loads w ι) ∧
    (ι ≠ 31 → W.s.note i x = W.noted T N C i (ι + 1) a' ∧ W.Ready T N C v i (ι + 1) a' w') ∧
    (ι = 31 → w' = W.s.view i ∧ w = (W.a i).view ∧ ∃ r, p = .openings r)
/-- Both sides have sent one message, and the relation holds. -/
def Said (W : World Λ) (i : Party) (n : Bool) (g : Config (scheme F T N)) (l : List Entry)
    (r : (Message × Seat Λ) × Answers × Mid Λ) (r' : (Message × Seat Λ × Tables Λ) × Played T N F × Answers) : Prop :=
  r.1.1 = r'.1.1 ∧ r'.1.2 = (r.1.2.face, r.2.2.t.bare) ∧ r.2.1 = W.o ∧
    ∃ s log, r'.2 = ((n, s, g, l), W.o) ∧ World.Core T N C v ⟨W.o, update W.a i r.1.2, r.2.2, s, log⟩
/-- The message of round κ. In round 23 the party has read its masks. -/
def Speaks (κ : ℕ) : Prop := ∀ (Λ : Tools) T N C loads E (F : Primitives E) v (W : World Λ) i a w m n g l, T ≤ N → W.Core T N C v →
  W.Ready T N C v i κ a w → Mid.Drew i κ W.m m → (κ ≠ 23 → m = W.m) →
  Exact (Said T N C F v W i n g l) (lawWith (lower N C v) (a.speak T N κ) (W.o, m)) ((unif Padded).bind fun u =>
    lawWith (game T N C loads F) (dress T N C F a.face κ ((W.noted T N C i κ a).send T N C i κ w u).1 W.m.t.bare)
      ((n, ((W.noted T N C i κ a).send T N C i κ w u).2, g, l), W.o))
/-- The secrets with no key at a place outside the committee. -/
def cutKeys (p : Secrets) : Secrets := { p with keys := fun j => if j.val < N then p.keys j else 0 }
/-- The store. -/
def Storing : Prop := ∀ (Λ : Tools) T N C loads E (F : Primitives E) v (W : World Λ) i r sealed b u, W.Core T N C v → i ∈ honest N C →
  (W.a i).round = 31 → W.Heard N C i (.openings r) → (∀ k : Party, N ≤ k.val → r k = 0) → Faces W.a b →
  let a := (W.a i).after (.openings r) sealed (W.a i).view
  let s := W.s.note i (W.m.t.bare.told T N C b a.face (.openings r))
  Exact (fun y y' => y.1.1 = { tags := y'.1.1 } ∧ y'.1.2 = y.2.2.t.bare ∧ y'.2 = u ∧ y.2.1 = W.o ∧
      y.1.2 = cutKeys N (s.secrets T N C i (W.s.view i)) ∧
      World.Core T N C v ⟨W.o, update W.a i { a with round := 32 }, y.2.2, { s with round := update s.round i 32 }, W.log⟩)
    (lawWith (lower N C v) (a.store T N) (W.o, W.m))
    (lawWith (game T N C loads F) (running T N C F (a.face.tagsTo N (.stored a.face.group)) W.m.t.bare) u)

variable {T N C loads F v}
theorem among_calls {Q β : Type} {R : Q → Type} [Zero β] {o : Q → Bool} {p : Party → Prop} {f : Party → Prog Q R β}
    (h : ∀ j, (f j).Calls o 0) : (among p f).Calls o 0 :=
  Prog.Calls.each (a := 0) fun j => .ite (h j) trivial
/-- Tags on what the party has sent keep the relation, and both sides make the same tags. -/
theorem tags_tied {W : World Λ} (c : W.Core T N C v) (a : Seat Λ) (e : Echoed) (made : W.Made a.me a.hist e) (u : Played T N F × Answers) :
    Exact (fun r r' => r' = ((r.1, r.2.2.t.bare), u) ∧ r.2.1 = W.o ∧ World.Core T N C v { W with m := r.2.2 })
      (lawWith (lower N C v) (a.tagsTo N e) (W.o, W.m)) (lawWith (game T N C loads F) (running T N C F (a.tagsTo N e) W.m.t.bare) u) := by
  rw [running_chan (v := v) (p := a.tagsTo N e) (among_calls fun _ => ⟨le_rfl, fun _ => trivial⟩) W.o]
  refine .of_fun fun r hr => ⟨rfl, ?_⟩
  unfold Seat.tagsTo among at hr
  let Inv (s : Answers × Mid Λ) := s.1 = W.o ∧ World.Core T N C v { W with m := s.2 }
  refine (each_post (Le := fun s s' => Inv s → Inv s') (Pre := fun _ _ => True) (Post := fun _ _ _ => True) (fun _ => id)
    (fun a b => b ∘ a) (fun _ _ _ _ _ => id) (fun j s _ r hr => ⟨fun i => ?_, trivial, fun _ _ => id⟩) (fun _ => trivial) r hr).1
    (show Inv (W.o, W.m) from ⟨rfl, c⟩)
  split_ifs at hr
  swap
  · rwa [mem_lawWith_pure.1 hr]
  rw [show s = (s.1, s.2) from rfl, lower_prim, Mid.answer, Mid.tables_eq, Tables.law_tag, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split_ifs at hy
  · rw [(PMF.mem_support_pure_iff ..).1 hy]; exact i
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  refine ⟨i.1, i.2.grow (.refl _) ⟨rfl, (Order.ro_keeps _ hz).1, .refl _, .refl _, .refl _⟩ (fun x hx => ?_) i.2.prints i.2.fine⟩
  by_cases q : x = s.2.t.at a.me j (a.me, j, .tag e a.hist)
  · exact .inr ⟨_, _, _, _, q, made⟩
  · exact .inl (ro_other hz q ▸ hx)
end Graupel.Keygen.Links
