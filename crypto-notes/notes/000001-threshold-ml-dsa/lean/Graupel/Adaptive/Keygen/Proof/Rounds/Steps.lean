import Graupel.Adaptive.Keygen.Proof.Rounds.Tidy
/-! # All rounds on real messages: the relation on whole states, and the steps of runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold
open MoulinUnaided.EngineWire (Tosses.opening)
open Moulin.Engine (Crs Echo Coins Body)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Net (Seat Base Far World Linked Opens Next Ends Steps Ended named settled string aheadWith advance advance_law settle_eq)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}

variable (h) in
/-- The fronts of the game and of the layer, the tosses τ, the static world W, whether h has gone on, and the ideal tosses z. -/
structure Fronts (u u' : Front J) (τ : Net.Tosses N) (W : Moulin.Engine.World (Far N h)) (b : Bool) (z : Pot J h) : Prop where
  lines : u'.lines = u.lines
  went : u'.went = u.went
  net : Linked h (fun _ => none) u.world τ u'.world W
  kept : ∀ (i : ℕ) a a', (u.world.runs h)[i]? = some a → (u'.world.runs h)[i]? = some a' →
    a'.kept.isSome = a.kept.isSome ∧ (a.kept.isSome → (h, .final, a.dg) ∈ u.world.tags)
  tidy : Tidy h u.world (u.lines h) τ z
  gone : b = (u.went h.party).isSome
variable (loads c n) in
def Held (s : Crs (Far N h)) (u u' : Front J) (x : Left T J F h) (x' : Right T J loads F c h) : Prop :=
  ∃ τ W ps b z, Fronts h u u' τ W b z ∧ (b = false → ps = []) ∧ Link loads c n s { W with passed := ps } b z x x'
variable (loads c n) in
abbrev After (s : Crs (Far N h)) {α : Type} (r r' : α × Front J) (x : Left T J F h) (x' : Right T J loads F c h) : Prop :=
  r.1 = r'.1 ∧ Held loads c n s r.2 r'.2 x x'
variable {s : Crs (Far N h)} {u u' : Front J} {τ τ₂ : Net.Tosses N} {W W₂ : Moulin.Engine.World (Far N h)} {ps : List ℕ} {b : Bool} {z z' : Pot J h}

/-! ## Steps of other parties -/
/-- The results of a step of another party. -/
def Other (w w' : World N) (τ : Net.Tosses N) (W : Moulin.Engine.World (Far N h)) (r r' : Option (Body (Base N)) × World N) : Prop := r.1 = r'.1 ∧ Linked h (fun _ => none) r.2 τ r'.2 W ∧
  r.2.runs h = w.runs h ∧ r'.2.runs h = w'.runs h ∧ ∀ e d, (h, e, d) ∈ r.2.tags ↔ (h, e, d) ∈ w.tags
theorem settle_other {w w'} (net : Linked h (fun _ => none) w τ w' W) {j : Seat N} (q : j ≠ h) (i d p)
    {P : Left T J F h → Right T J loads F c h → Prop} : Both loads c n P (fun r r' x x' => Other w w' τ W r r' ∧ P x x') (sample (w.settle j i d p))
      (sample (w'.settle j i d p)) := fun x x' e => by
  rw [lawWith_sample, lawWith_sample, settle_eq, settle_eq, (net.others j q).2, PMF.map_comp, PMF.map_comp]
  refine map_same _ fun y _ => ⟨?_, e⟩
  obtain ⟨(_ | k) | ⟨⟨_, _ | _, _, _⟩, k⟩, l⟩ := y <;> exact ⟨rfl, (net.tape_other j l).put_other q .., update_of_ne q.symm .., update_of_ne q.symm ..,
    fun _ _ => by simp [World.after, World.put, q.symm]⟩
theorem Fronts.other (e : Fronts h u u' τ W b z) {j : Seat N} (q : j ≠ h) {r r'} (o : Other u.world u'.world τ W r r') (i l) :
    Fronts h (u.put r.2 j i l) (u'.put r'.2 j i l) τ W b z := by
  obtain ⟨-, net, a, a', t⟩ := o
  refine ⟨by simp only [Front.put, e.lines], e.went, net, ?_, ?_, e.gone⟩ <;> simp only [Front.put, a, a', t, update_of_ne q.symm]
  exacts [e.kept, e.tidy.world a t]
theorem emit_other (e : Fronts h u u' τ W b z) (new : b = false → ps = []) {j : Seat N} (q : j ≠ h) {r r'}
    (o : Other u.world u'.world τ W r r') (i l ns d) : Both loads c n (Link loads c n s { W with passed := ps } b z) (After loads c n s)
      (emit (own T J F (string s)) u j i l ns d r) (emit (far T J loads F c h (string s)) u' j i l ns d r') := by
  simp only [emit, (o.2.1.others j q).1, o.1]
  generalize Option.bind _ _ = x
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n s { W with passed := ps } b z x x') ?_ fun _ _ => .cases ?_
  · generalize Option.filter _ x = o
    rcases o with _ | x
    · exact .pure fun _ _ k => ⟨rfl, k⟩
    · refine .map ((both_toss (s := s) (.reveal (ns, x) j d) fun s' j' d' y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
      rintro _ _ _ _ ⟨rfl, z', m, k⟩
      exact ⟨rfl, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
  rintro rfl
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n s { W with passed := ps } b z x x') ?_ fun _ _ => .cases ?_
  · rcases x with _ | x
    exacts [.pure fun _ _ k => ⟨rfl, k⟩, keeps_tags _ _ _ _ _]
  rintro rfl
  exact .pure fun _ _ k => ⟨rfl, _, _, _, _, _, e.other q o .., new, k⟩

/-! ## Steps of h -/
theorem settled_passed (i a y) : settled { W with passed := ps } i a y = ((settled W i a y).1, { (settled W i a y).2 with passed := ps }) := by
  rcases y with (_ | _) | _ <;> rfl
/-- The static game draws the next state of h with its toss. -/
theorem own_law {α β X : Type} {Rel : α → β → Prop} (p : Moulin.Engine.PartyProg (Base N) (Option (Ends N))) (t : List ℕ) (μ : PMF X)
    (next : X → Next (Far N h) (Option (Moulin.Engine.Kept (Far N h)))) (left : _ → Coins (Base N) → PMF α) (right : X → PMF β)
    (law : Coupled (Steps Ended) 1 0 (aheadWith p) (μ.map next))
    (point : ∀ u ∈ μ.support, ∀ y x, Steps Ended (Prod.fst y, x) (next u) → Coupled Rel 1 0 (left y x) (right u)) :
    Coupled Rel 1 0 ((advance p t).bind fun y => (unif (Coins (Base N))).bind (left y)) (μ.bind right) := by
  have joint : ((advance p t).bind fun y => (unif (Coins (Base N))).map (y, ·)).map (fun u => (u.1.1, u.2)) = aheadWith p := by
    rw [aheadWith, ← advance_law _ t, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => PMF.map_comp ..)
  have first : Coupled (fun u v => v ∈ μ.support ∧ Steps Ended (u.1.1, u.2) (next v)) 1 0
      ((advance p t).bind fun y => (unif (Coins (Base N))).map (y, ·)) μ := fun G G' le rel => by
    have := (joint ▸ law).of_map G (fun v => if v ∈ μ.support then G' v else 1) le fun u v e => by
      split_ifs with q; exacts [rel u v ⟨q, e⟩, le u]
    rwa [mean_congr μ fun v q => if_pos q] at this
  simpa only [PMF.bind_bind, PMF.bind_map, one_mul, add_zero, comp_def] using
    first.bind (f := fun u => left u.1 u.2) (f' := right) fun u v e => point v e.1 u.1 u.2 e.2
theorem Fronts.own (e : Fronts h u u' τ W b z) {w w' : World N} {i d x r r' a a'} (sub : w.tags = u.world.tags)
    (old : ∀ (k : ℕ) y y', (w.runs h)[k]? = some y → (w'.runs h)[k]? = some y' → k ≠ i →
      (u.world.runs h)[k]? = some y ∧ (u'.world.runs h)[k]? = some y')
    (step : Stepped w w' τ i d x r r' τ₂ W₂ a a') (l) (tidy : Tidy h r.2 (update (u.lines h) i l) τ₂ z') :
    Fronts h (u.put r.2 h i l) (u'.put r'.2 h i l) τ₂ W₂ b z' := by
  refine ⟨by simp only [Front.put, e.lines], e.went, step.net, fun k y y' run run' => ?_, by simpa only [Front.put, update_self] using tidy, e.gone⟩
  simp only [Front.put, step.runs.1, step.runs.2, step.tags] at run run' ⊢
  by_cases q : i = k
  · subst q
    cases (List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run).1)).symm.trans run
    cases (List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run').1)).symm.trans run'
    exact ⟨step.kept, fun k => by simp [echo, k, step.dg]⟩
  · rw [List.getElem?_set_ne q] at run run'
    obtain ⟨p, p'⟩ := old k y y' run run' (Ne.symm q)
    exact (e.kept k y y' p p').imp_right fun f k => List.mem_append_right _ (sub ▸ f k)
variable (loads c) in
/-- The opening that goes with the echo e of h, where x is the value for a new toss. -/
def opens (s : Crs (Base N)) (ns : Nonces N) (d : Net.Digest N) (e : Option Echo) (y : Left T J F h) (x : Coins (Base N)) :
    PMF (List ℕ × Left T J F h) := (e.filter Opens).elim (.pure ([], y)) fun e => match y.2.2.vowed ((ns, e), h) with
  | some (a, none) => (Tosses.opening (P := J.plan {h}) (ns, e) h d a x () y.2.2).map fun o => ([o.1.val], y.1, y.2.1, o.2)
  | _ => lawWith (lower T J loads F c h) (([ZMod.val ·]) <$> (own T J F s).toss (.reveal (ns, e) h d)) y
theorem opens_eq (s ns d) (e : Option Echo) (y : Left T J F h) : lawWith (lower T J loads F c h)
    ((e.filter Opens).elim (pure []) fun e => ([ZMod.val ·]) <$> (own T J F s).toss (.reveal (ns, e) h d)) y =
      (unif (Coins (Base N))).bind (opens loads c s ns d e y) := by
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
theorem emit_own (hN : N ≤ 128) (e : Fronts h u u' τ W b z) (new : b = false → ps = []) {i : ℕ} {a a₂ a₂' r x y y' ns} {l : Line J}
    (run : (u.world.runs h)[i]? = some a) (step : Stepped u.world u'.world τ i (r :: a.dg) x y y' τ₂ W₂ a₂ a₂')
    (q : (u.lines h i).nonces = some ns) (q' : l.nonces = some ns) (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (u.lines h i).listed) (v t g) :
    let k := (y.2.runs h)[i]?.bind echo
    Coupled (fun r r' => After loads c n s r.1 r'.1 r.2 r'.2) 1 0
      ((opens loads c (string s) ns (r :: a.dg) k (v, Keygen.Whole.Start.merge t g, z) x).bind fun o => lawWith (lower T J loads F c h) (do
        let t ← k.elim (pure 0) fun e => tags (own T J F (string s)).tag l h e (r :: a.dg) o.1
        pure (y.1.map (⟨·, o.1, t⟩), u.put y.2 h i { l with listed := o.1 })) o.2)
      (lawWith (upper T J loads F c n h) (emit (far T J loads F c h (string s)) u' h i l ns (r :: a.dg) y')
        (z, g, state loads c n s { W₂ with passed := ps } b v t)) := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have left : (y.2.runs h)[i]?.bind echo = echo a₂ := by rw [step.runs.1, List.getElem?_set_self lt]; rfl
  have right : ((y'.2.runs h)[i]?.bind fun b => if b.kept.isSome then some .final else b.wait.bind (·.1)) = echo a₂ := by
    rw [step.runs.2, List.getElem?_set_self (e.net.len.1 ▸ lt)]; exact step.echoes
  have sent (e' d) (m : (h, e', d) ∈ u.world.tags) (r') (k : r' ∈ d.getLast?) : ∃ i, u.world.Sent h e' i ∧ r'.nonces h = .inl i := by
    obtain ⟨-, i, a, run, ⟨p, f⟩, -⟩ := e.net.tagged e' d m
    obtain ⟨_, _, -, -, twin⟩ := e.net.each i a run
    have := twin.nonce r' (by rw [← f, List.getLast?_append, show d.getLast? = some r' from k]; rfl)
    exact ⟨i, ⟨d, m, r', k, this⟩, this⟩
  have tail (x₁) {z'} (tidy : Tidy h y.2 (update (u.lines h) i { l with listed := x₁ }) τ₂ z') : Both loads c n
      (Link loads c n s { W₂ with passed := ps } b z') (After loads c n s) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (own T J F (string s)).tag l h e (r :: a.dg) x₁
        pure (y.1.map (⟨·, x₁, t⟩), u.put y.2 h i { l with listed := x₁ })) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (far T J loads F c h (string s)).tag l h e (r :: a.dg) x₁
        pure (y'.1.map (⟨·, x₁, t⟩ : _ → Message N), u'.put y'.2 h i { l with listed := x₁ })) := by
    refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link loads c n s { W₂ with passed := ps } b z' x x') ?_ fun _ _ => .cases ?_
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
  have listed : (J.plan {h}).list (ns, k) (r :: a.dg) h = entry J (a.dg.getLast?.elim (u.lines h i).listed (·.aux h)) k := by
    rcases g : a.dg with _ | ⟨p, d⟩
    · exact congrArg (entry J · k) (first g).2
    · show entry J (((r :: p :: d).getLast?).elim [] _) k = _
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil p d)]; rfl
  have far' : lawWith (upper T J loads F c n h) ((far T J loads F c h (string s)).toss (.reveal (ns, k) h (r :: a.dg)))
      (z, g, state loads c n s { W₂ with passed := ps } b v t) = (Tosses.opening (P := J.plan {h}) (ns, k) h (r :: a.dg)
        (entry J (a.dg.getLast?.elim (u.lines h i).listed (·.aux h)) k) x () z).map
        fun o => (o.1, o.2, g, state loads c n s { W₂ with passed := ps } b v t) := by
    have look := remote_coin (loads := loads) (c := c) (n := n) hN s { W₂ with passed := ps } b v t (e := k)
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
end Graupel.Adaptive.Keygen.Rounds
