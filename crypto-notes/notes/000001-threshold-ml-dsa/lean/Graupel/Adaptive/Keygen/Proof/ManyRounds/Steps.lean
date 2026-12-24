import Graupel.Adaptive.Keygen.Proof.ManyRounds.Towers
/-! # Many key generations on real messages: the relation on whole states, and the steps of runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold
open MoulinUnaided.EngineWire (Tosses.opening)
open Moulin.Engine (Crs Echo Coins Body)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Net (Seat Base Far World Linked Opens Next Ends Steps Ended named settled string aheadWith advance advance_law settle_eq)
open Rounds (Joint Line Nonces Message Pot Fronts Other Stepped Tidy echo emit tags own_law reveal_step opening_step tossed)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n Q : ℕ} {h : Seat N}

variable (K : List ℕ → Prop)
variable (loads c n Q) in
def Held (s : Crs (Far N h)) (u u' : Rounds.Front J) (x : Left T J F h) (x' : Right T J loads F c Q h) : Prop :=
  ∃ τ W ps b z, Fronts h u u' τ W b z ∧ K ps ∧ Link loads c n Q s { W with passed := ps } b z x x'
variable (loads c n Q) in
abbrev After (s : Crs (Far N h)) {α : Type} (r r' : α × Rounds.Front J) (x : Left T J F h) (x' : Right T J loads F c Q h) : Prop :=
  r.1 = r'.1 ∧ Held loads c n Q K s r.2 r'.2 x x'
variable {K} {s : Crs (Far N h)} {u u' : Rounds.Front J} {τ τ₂ : Net.Tosses N} {W W₂ : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h}

/-! ## Steps of other parties -/
theorem settle_other {w w'} (net : Linked h (fun _ => none) w τ w' W) {j : Seat N} (q : j ≠ h) (i d p)
    {P : Left T J F h → Right T J loads F c Q h → Prop} : Both loads c n Q P (fun r r' x x' => Other w w' τ W r r' ∧ P x x') (sample (w.settle j i d p))
      (sample (w'.settle j i d p)) := fun x x' e => by
  rw [lawWith_sample, lawWith_sample, settle_eq, settle_eq, (net.others j q).2, PMF.map_comp, PMF.map_comp]
  refine map_same _ fun y _ => ⟨?_, e⟩
  obtain ⟨(_ | k) | ⟨⟨_, _ | _, _, _⟩, k⟩, l⟩ := y <;> exact ⟨rfl, (net.tape_other j l).put_other q .., update_of_ne q.symm .., update_of_ne q.symm ..,
    fun _ _ => by simp [World.after, World.put, q.symm]⟩
theorem emit_other (e : Fronts h u u' τ W b z) (new : K ps) {j : Seat N} (q : j ≠ h) {r r'}
    (o : Other u.world u'.world τ W r r') (i l ns d) : Both loads c n Q (Link loads c n Q s { W with passed := ps } b z) (After loads c n Q K s)
      (emit (own T J F (string s)) u j i l ns d r) (emit (far T J loads F c Q h (string s)) u' j i l ns d r') := by
  simp only [emit, (o.2.1.others j q).1, o.1]
  generalize Option.bind _ _ = x
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n Q s { W with passed := ps } b z x x') ?_ fun _ _ => .cases ?_
  · generalize Option.filter _ x = o
    rcases o with _ | x
    · exact .pure fun _ _ k => ⟨rfl, k⟩
    · refine .map ((both_toss (s := s) (.reveal (ns, x) j d) fun s' j' d' y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
      rintro _ _ _ _ ⟨rfl, z', m, k⟩
      exact ⟨rfl, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
  rintro rfl
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n Q s { W with passed := ps } b z x x') ?_ fun _ _ => .cases ?_
  · rcases x with _ | x
    exacts [.pure fun _ _ k => ⟨rfl, k⟩, keeps_tags _ _ _ _ _]
  rintro rfl
  exact .pure fun _ _ k => ⟨rfl, _, _, _, _, _, e.other q o .., new, k⟩

/-! ## Steps of h -/
variable (loads c Q) in
/-- The opening that goes with the echo e of h, where x is the value for a new toss. -/
def opens (s : Crs (Base N)) (ns : Nonces N) (d : Net.Digest N) (e : Option Echo) (y : Left T J F h) (x : Coins (Base N)) :
    PMF (List ℕ × Left T J F h) := (e.filter Opens).elim (.pure ([], y)) fun e => match y.2.2.vowed ((ns, e), h) with
  | some (a, none) => (Tosses.opening (P := J.plan {h}) (ns, e) h d a x () y.2.2).map fun o => ([o.1.val], y.1, y.2.1, o.2)
  | _ => lawWith (lower T J loads F c Q h) (([ZMod.val ·]) <$> (own T J F s).toss (.reveal (ns, e) h d)) y
theorem opens_eq (s ns d) (e : Option Echo) (y : Left T J F h) : lawWith (lower T J loads F c Q h)
    ((e.filter Opens).elim (pure []) fun e => ([ZMod.val ·]) <$> (own T J F s).toss (.reveal (ns, e) h d)) y =
      (unif (Coins (Base N))).bind (opens loads c Q s ns d e y) := by
  unfold opens
  generalize Option.filter _ e = o
  rcases o with _ | e
  · exact (PMF.bind_const ..).symm
  simp only [Option.elim_some]
  split
  · rename_i a q
    simp only [own, lawWith_map, lawWith_call, under, within, Keygen.Links.both, tossed, MoulinUnaided.EngineWire.Tosses.host, q, PMF.map_comp,
      PMF.map_bind, PMF.pure_bind]
    rfl
  · exact (PMF.bind_const ..).symm
theorem emit_own (hN : N ≤ 128) (e : Fronts h u u' τ W b z) (new : K ps) {i : ℕ} {a a₂ a₂' r x y y' ns} {l : Line J}
    (run : (u.world.runs h)[i]? = some a) (step : Stepped u.world u'.world τ i (r :: a.dg) x y y' τ₂ W₂ a₂ a₂')
    (q : (u.lines h i).nonces = some ns) (q' : l.nonces = some ns) (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (u.lines h i).listed) (v t g) :
    let k := (y.2.runs h)[i]?.bind echo
    Coupled (fun r r' => After loads c n Q K s r.1 r'.1 r.2 r'.2) 1 0
      ((opens loads c Q (string s) ns (r :: a.dg) k (v, Keygen.Whole.Start.merge t g, z) x).bind fun o => lawWith (lower T J loads F c Q h) (do
        let t ← k.elim (pure 0) fun e => tags (own T J F (string s)).tag l h e (r :: a.dg) o.1
        pure (y.1.map (⟨·, o.1, t⟩), u.put y.2 h i { l with listed := o.1 })) o.2)
      (lawWith (upper T J loads F c n Q h) (emit (far T J loads F c Q h (string s)) u' h i l ns (r :: a.dg) y')
        (z, g, state loads c n Q s { W₂ with passed := ps } b v t)) := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have left : (y.2.runs h)[i]?.bind echo = echo a₂ := by rw [step.runs.1, List.getElem?_set_self lt]; rfl
  have right : ((y'.2.runs h)[i]?.bind fun b => if b.kept.isSome then some .final else b.wait.bind (·.1)) = echo a₂ := by
    rw [step.runs.2, List.getElem?_set_self (e.net.len.1 ▸ lt)]; exact step.echoes
  have sent (e' d) (m : (h, e', d) ∈ u.world.tags) (r') (k : r' ∈ d.getLast?) : ∃ i, u.world.Sent h e' i ∧ r'.nonces h = .inl i := by
    obtain ⟨-, i, a, run, ⟨p, f⟩, -⟩ := e.net.tagged e' d m
    obtain ⟨_, _, -, -, twin⟩ := e.net.each i a run
    have := twin.nonce r' (by rw [← f, List.getLast?_append, show d.getLast? = some r' from k]; rfl)
    exact ⟨i, ⟨d, m, r', k, this⟩, this⟩
  have tail (x₁) {z'} (tidy : Tidy h y.2 (update (u.lines h) i { l with listed := x₁ }) τ₂ z') : Both loads c n Q
      (Link loads c n Q s { W₂ with passed := ps } b z') (After loads c n Q K s) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (own T J F (string s)).tag l h e (r :: a.dg) x₁
        pure (y.1.map (⟨·, x₁, t⟩), u.put y.2 h i { l with listed := x₁ })) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (far T J loads F c Q h (string s)).tag l h e (r :: a.dg) x₁
        pure (y'.1.map (⟨·, x₁, t⟩ : _ → Message N), u'.put y'.2 h i { l with listed := x₁ })) := by
    refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n Q s { W₂ with passed := ps } b z' x x') ?_ fun _ _ => .cases ?_
    · rcases echo a₂ with _ | x
      exacts [.pure fun _ _ k => ⟨rfl, k⟩, keeps_tags _ _ _ _ _]
    rintro rfl
    exact .pure fun _ _ k => ⟨by rw [step.same], _, _, _, _, _, e.own rfl (fun _ _ _ p p' _ => ⟨p, p'⟩) step _ tidy, new, k⟩
  simp only [emit, left, right, opens]
  rcases f : (echo a₂).filter Opens with _ | k
  · simp only [f, Option.elim_none, PMF.pure_bind, pure_bind]
    refine tail [] (e.tidy.step (x := x) (l := { l with listed := [] }) run step.runs.1 step.tags step.dg q first step.old q' sent (.inl ⟨fun k m o => ?_, rfl⟩)) _ _ ⟨v, t, g, rfl, rfl⟩
    simp [show echo a₂ = some k from m, o] at f
  obtain ⟨m, o⟩ : k ∈ echo a₂ ∧ Opens k := by simpa using Option.mem_filter_iff.1 f
  obtain ⟨unsent, value⟩ := step.fresh k m o
  obtain ⟨_, vowed, late⟩ := e.tidy.vowed i a ns k run q o
  cases late unsent
  have tag : (h, k, r :: a.dg) ∈ y.2.tags := by rw [step.tags, show echo a₂ = some k from m]; exact List.mem_cons_self
  have coin : Net.coins (W₂.coin k (named N h (r :: a.dg))) = x := Option.some.inj ((step.net.coin hN o tag).symm.trans value)
  have listed : (J.plan {h}).list (ns, k) (r :: a.dg) h = Rounds.entry J (a.dg.getLast?.elim (u.lines h i).listed (·.aux h)) k := by
    rcases g : a.dg with _ | ⟨p, d⟩
    · exact congrArg (Rounds.entry J · k) (first g).2
    · show Rounds.entry J (((r :: p :: d).getLast?).elim [] _) k = _
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil p d)]; rfl
  have far' : lawWith (upper T J loads F c n Q h) ((far T J loads F c Q h (string s)).toss (.reveal (ns, k) h (r :: a.dg)))
      (z, g, state loads c n Q s { W₂ with passed := ps } b v t) = (Tosses.opening (P := J.plan {h}) (ns, k) h (r :: a.dg)
        (Rounds.entry J (a.dg.getLast?.elim (u.lines h i).listed (·.aux h)) k) x () z).map
        fun o => (o.1, o.2, g, state loads c n Q s { W₂ with passed := ps } b v t) := by
    have look := remote_coin (loads := loads) (c := c) (n := n) (Q := Q) hN s { W₂ with passed := ps } b v t (e := k)
      (by rcases o with o | o | o <;> simp [o]) (r :: a.dg)
    rw [if_pos (by exact step.net.tag_iff.2 tag)] at look
    simp only [far, lawWith_call, under, tossing, vowed]
    rw [lawWith_call_seq]
    simp only [under, keeps, lawWith_map, lawWith_call]
    simp only [remote, under] at look
    erw [look]
    simp only [PMF.pure_map, PMF.pure_bind, Option.elim_some, lawWith_sample, PMF.map_comp]
    exact congrArg (PMF.map _ <| Tosses.opening (P := J.plan {h}) (ns, k) h (r :: a.dg) _ · () z) coin
  simp only [f, Option.elim_some, vowed, PMF.bind_map]
  rw [lawWith_seq, lawWith_map, far', PMF.map_comp, PMF.bind_map]
  refine bind_same _ fun p mem => ?_
  obtain ⟨v₁, v₂, d₁, d₂⟩ := opening_step (P := J.plan {h}) rfl listed mem
  exact tail _ (e.tidy.step (l := { l with listed := [ZMod.val p.1] }) run step.runs.1 step.tags step.dg q first step.old q' sent
    (.inr ⟨k, m, o, unsent, value, ⟨_, _, vowed, v₁⟩, v₂, d₁, d₂⟩)) _ _ ⟨v, t, g, rfl, rfl⟩
end Graupel.Adaptive.Keygen.ManyRounds
