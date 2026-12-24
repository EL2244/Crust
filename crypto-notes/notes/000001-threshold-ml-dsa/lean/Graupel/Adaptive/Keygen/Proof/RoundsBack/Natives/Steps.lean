import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.Towers
/-! # Part (b) on real messages: the relation on whole states, and the steps of runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open MoulinUnaided.EngineWire (Tosses.opening)
open Moulin.Engine (Crs Trapdoor Echo Coins Body FirstDraws)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Net (Seat Base Far World Opens Next Ends Ended Rises named settled string root coins body)
open Net.Exact (Linked Steps Noted aheadWith state)
open NetBack (settle_eq Long)
open Rounds (Line Message Nonces Pot Tidy emit tags tossed tossing watched echo of_pure tossed_keeps reveal_step opening_step)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {h : Seat N} {σ : Type}
  {lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ} {C : Finset Party}

/-! ## One step of a run of h -/
/-- A host that is never called. -/
def idle (F : Primitives E) : (x : Solo.Call 0 N F ⊕ Keygen.Whole.Names) → Unit → PMF (Tamper.Named (Solo.Call.Ans 0 N F) Keygen.Whole.Names x × Unit)
  | .inl (.move x), u => .pure (refusal 0 N F x, u) | .inl (.stream z), u => z.dist.map (·, u)
  | .inl (.reply _), u | .inl (.list _), u | .inl (.point _), u => .pure (none, u) | .inl (.change _), u | .inr _, u => .pure ((), u)
/-- The results of a step of run i of h, on the digest d, where x is the fresh value for a toss. -/
structure Stepped (w w' : World N) (τ : Net.Tosses N) (i : ℕ) (d : Net.Digest N) (x : Coins (Base N)) (r r' : Option (Body (Base N)) × World N)
    (τ₂ : Net.Tosses N) (W₂ : Moulin.Engine.World (Far N h)) (a a' : Net.Run N) : Prop where
  same : r.1 = r'.1
  net : Linked h (fun _ => none) r.2 τ₂ r'.2 W₂
  runs : r.2.runs h = (w.runs h).set i a ∧ r'.2.runs h = (w'.runs h).set i a'
  tags : r.2.tags = (echo a).toList.map (h, ·, d) ++ w.tags
  dg : a.dg = d
  echoes : echo a' = echo a
  kept : a'.kept.isSome = a.kept.isSome
  fresh : ∀ e ∈ echo a, Opens e → ¬ w.Sent h e i ∧ τ₂ (e, root d) = some x
  old : ∀ z v, τ z = some v → τ₂ z = some v
theorem own_step (hN : N ≤ 128) {w w' τ W} (net : Linked h (fun _ => none) w τ w' W) {i : ℕ} {a : Net.Run N} {d} (run : (w.runs h)[i]? = some a)
    (unfinished : a.kept = none ∨ a.wait.isSome) (suffix : a.dg <:+ d) (nonce : ∀ r ∈ d.getLast?, r.nonces h = .inl i)
    (new : ∀ e, (h, e, d) ∉ w.tags) {b : Moulin.Engine.Run (Far N h)} (dg : b.dg = named N h d) (party : b.party = h) (given : b.given = 0)
    {y x y'} (step : Steps Ended (Prod.fst y, x) y') (first : d = [] → ∃ m k, y' = .inr (m, k) ∧ m.echo = none) (rise : Rises w i y')
    (F : Primitives E) (s : Crs (Far N h)) (π : Trapdoor (Far N h)) : ∃ a₂ a₂', Stepped w w' τ i d x (w.after h i d y)
      (watched h w' i d (settled W i b y').1 (settled W i b y').2) (Net.tossed τ d y.1 x) (settled W i b y').2 a₂ a₂' := by
  have point := Net.Exact.own_point (T := 0) (F := F) (c := .opened) (n := 0) (lo := idle F) (m₀ := ()) (s := s) (π := π) (z := ())
    hN net run unfinished suffix nonce new dg party given step first rise
  rw [Net.Exact.law_watch hN] at point
  obtain ⟨same, -, τ₂, W₂, e₁, e₂, linked⟩ := of_pure point
  obtain rfl : Net.tossed τ d y.1 x = τ₂ := congrArg Prod.fst e₁
  obtain rfl : (settled W i b y').2 = W₂ := congrArg (·.1.2) e₂
  have lt : i < W.runs.length := net.len.2 ▸ (List.getElem?_eq_some_iff.1 run).1
  obtain ⟨(_ | k) | ⟨m, k⟩, l⟩ := y <;> rcases y' with (_ | k') | ⟨m', k'⟩ <;> try exact step.elim
  · exact ⟨⟨d, none, none⟩, ⟨d, none, none⟩, same, linked, ⟨update_self .., update_self ..⟩, rfl, rfl, rfl, rfl, nofun, fun _ _ => tossed_keeps⟩
  · have tag := linked.tag_iff.2 (List.mem_cons_self (a := (h, Echo.final, d)))
    exact ⟨⟨d, none, some k⟩, ⟨d, none, some ⟨0, 0, none, ⟨0, 0, []⟩, 0, [], 0⟩⟩, same, linked,
      ⟨update_self .., (congrArg (fun x : World N => x.runs h) (if_pos tag)).trans (update_self ..)⟩, rfl, rfl, rfl, rfl,
      fun e q o => by (cases q; rcases o with o | o | o <;> cases o), fun _ _ => tossed_keeps⟩
  obtain ⟨heads, -⟩ := step
  have tag : ¬ _ := fun q => (List.mem_append.1 (linked.tag_iff (e := .final) (d := d).1 q)).elim (fun q => by
    obtain ⟨e, q, f⟩ := List.mem_map.1 q
    cases f
    rcases heads.opens _ (Option.mem_toList.1 q) with o | o | o <;> cases o) (new _)
  have wait : ((settled W i b (.inr (m', k'))).2.runs[i]?.bind fun a => a.wait.bind (·.1)) = m.echo := by
    simp only [settled, List.getElem?_set_self lt, Option.bind_some, heads.echo]
  refine ⟨⟨d, some (m.echo, k), none⟩, ⟨d, some (m.echo, fun _ => failure), none⟩, same, linked,
    ⟨update_self .., (congrArg (fun x : World N => x.runs h) (if_neg tag)).trans ?_⟩, rfl, rfl, rfl, rfl, fun e q o => ?_, fun _ _ => tossed_keeps⟩
  · rw [wait]; exact update_self ..
  have q : m.echo = some e := q
  have unsent := (rise m' k' rfl).1 e (heads.echo ▸ q)
  have ne : d ≠ [] := fun l => by
    obtain ⟨_, _, q', none⟩ := first l
    cases q'
    rw [heads.echo, q] at none; cases none
  have blank : τ (e, root d) = none := by_contra fun u =>
    have last := List.getLast?_eq_some_getLast ne
    unsent (net.fresh _ u _ (Option.mem_toList.2 last) i (nonce _ last))
  refine ⟨unsent, ?_⟩
  simp only [Net.tossed, Sum.getRight?_inr, Option.bind_some, q, Option.filter_some, o, decide_true, if_true, Option.elim_some, blank,
    update_self]


/-! ## The relation -/
section
variable (s : Crs (Far N h)) (π : Trapdoor (Far N h))
/-- The fronts of the two sides, the tosses τ, the world W of the simulator, whether h has gone on, the ideal tosses z, and the first
draws f of h. -/
structure Fronts (u u' : Rounds.Front J) (τ : Net.Tosses N) (W : Moulin.Engine.World (Far N h)) (b : Bool) (z : Pot J h)
    (f : List (Option (FirstDraws (Base N)))) : Prop where
  lines : u'.lines = u.lines
  went : u'.went = u.went
  net : Linked h (fun _ => none) u.world τ u'.world W
  kept : ∀ (i : ℕ) a a', (u.world.runs h)[i]? = some a → (u'.world.runs h)[i]? = some a' →
    a'.kept.isSome = a.kept.isSome ∧ (a.kept.isSome → (h, .final, a.dg) ∈ u.world.tags)
  tidy : Tidy h u.world (u.lines h) τ z
  gone : b = (u.went h.party).isSome
  one : (u.world.runs h).length ≤ 1
  noted : Noted s π f W
  ended : b → ∃ d, (h, Echo.final, d) ∈ u.world.tags
def Held (b : Bool) (u u' : Rounds.Front J) (x : Left J h σ) (x' : Right J h σ) : Prop :=
  ∃ τ W ps z f, Fronts s π u u' τ W b z (f h) ∧ (b = false → ps = []) ∧ Link s π { W with passed := ps } z f x x'
variable (h) in
/-- The one run of h has stopped, so h never goes on. -/
def Dead (u : Rounds.Front J) : Prop := u.went h.party = none ∧ 1 ≤ (u.world.runs h).length ∧ ∀ a ∈ u.world.runs h, a.wait = none ∧ a.kept = none
abbrev After (b : Bool) {α : Type} (r r' : α × Rounds.Front J) (x : Left J h σ) (x' : Right J h σ) : Prop :=
  Dead h r'.2 ∨ r.1 = r'.1 ∧ Held s π b r.2 r'.2 x x'
end
variable {s : Crs (Far N h)} {π : Trapdoor (Far N h)} {u u' : Rounds.Front J} {τ τ₂ : Net.Tosses N} {W W₂ : Moulin.Engine.World (Far N h)} {ps : List ℕ}
  {b : Bool} {z z' : Pot J h} {w₀ : World N}
section
variable {f : List (Option (FirstDraws (Base N)))}

/-! ## Steps of other parties -/
/-- The results of a step of another party. -/
def Other (w w' : World N) (τ : Net.Tosses N) (W : Moulin.Engine.World (Far N h)) (r r' : Option (Body (Base N)) × World N) : Prop := r.1 = r'.1 ∧ Linked h (fun _ => none) r.2 τ r'.2 W ∧
  r.2.runs h = w.runs h ∧ r'.2.runs h = w'.runs h ∧ ∀ e d, (h, e, d) ∈ r.2.tags ↔ (h, e, d) ∈ w.tags
theorem settle_other {w w'} (net : Linked h (fun _ => none) w τ w' W) {j : Seat N} (q : j ≠ h) (i d p)
    {P : Left J h σ → Right J h σ → Prop} : Both loads c lo s π C P (fun r r' x x' => Other w w' τ W r r' ∧ P x x') (sample (NetBack.settle w j i d p))
      (sample (NetBack.settle w' j i d p)) := fun x x' e => by
  rw [lawWith_sample, lawWith_sample, settle_eq, settle_eq, (net.others j q).2, PMF.map_comp, PMF.map_comp]
  refine map_same _ fun y _ => ⟨?_, e⟩
  obtain ⟨(_ | k) | ⟨⟨_, _ | _, _, _⟩, k⟩, l⟩ := y <;> exact ⟨rfl, (net.tape_other j l).put_other q .., update_of_ne q.symm .., update_of_ne q.symm ..,
    fun _ _ => by simp [World.after, World.put, q.symm]⟩
theorem Fronts.other (e : Fronts s π u u' τ W b z f) {j : Seat N} (q : j ≠ h) {r r'} (o : Other u.world u'.world τ W r r') (i l) :
    Fronts s π (u.put r.2 j i l) (u'.put r'.2 j i l) τ W b z f := by
  obtain ⟨-, net, a, a', t⟩ := o
  refine ⟨by simp only [Rounds.Front.put, e.lines], e.went, net, ?_, ?_, e.gone, ?_, e.noted, ?_⟩ <;> simp only [Rounds.Front.put, a, a', t, update_of_ne q.symm]
  exacts [e.kept, e.tidy.world a t, e.one, e.ended]
theorem emit_other (e : Fronts s π u u' τ W b z f) (new : b = false → ps = []) {j : Seat N} (q : j ≠ h) {r r'}
    (o : Other u.world u'.world τ W r r') {g : Firsts N} (same : g h = f) (i l ns d) : Both loads c lo s π C (Link s π { W with passed := ps } z g) (After s π b)
      (emit (near T F J (string s) w₀) u j i l ns d r) (emit (far T loads F c J h (string s)) u' j i l ns d r') := by
  simp only [emit, (o.2.1.others j q).1, o.1]
  generalize Option.bind _ _ = x
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link s π { W with passed := ps } z g x x') ?_ fun _ _ => .cases ?_
  · generalize Option.filter _ x = o
    rcases o with _ | x
    · exact .pure fun _ _ k => ⟨rfl, k⟩
    · refine .map ((both_toss (.reveal (ns, x) j d) fun s' j' d' y f => by cases f; exact e.tidy.others _ _ y q).mono (fun _ _ => id) ?_)
      rintro _ _ _ _ ⟨rfl, z', m, k⟩
      exact ⟨rfl, (show z' = z from reveal_step (P := J.plan {h}) (fun y => e.tidy.others _ _ y q) m) ▸ k⟩
  rintro rfl
  refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link s π { W with passed := ps } z g x x') ?_ fun _ _ => .cases ?_
  · rcases x with _ | x
    exacts [.pure fun _ _ k => ⟨rfl, k⟩, keeps_tags _ _ _ _ _]
  rintro rfl
  exact .pure fun _ _ k => .inr ⟨rfl, _, _, _, _, _, same ▸ e.other q o .., new, k⟩

/-! ## Steps of h -/
theorem settled_passed (i a y) : settled { W with passed := ps } i a y = ((settled W i a y).1, { (settled W i a y).2 with passed := ps }) := by
  rcases y with (_ | _) | _ <;> rfl
/-- The static game draws the next state of h with its toss. -/
theorem own_law {α β X : Type} {Rel : α → β → Prop} (p : Moulin.Engine.PartyProg (Base N) (Option (Ends N))) (t : List ℕ) (μ : PMF X)
    (next : X → Next (Far N h) (Option (Moulin.Engine.Kept (Far N h)))) (left : _ → Coins (Base N) → PMF α) (right : X → PMF β)
    (law : Coupled (Steps Ended) 1 0 (aheadWith p) (μ.map next))
    (point : ∀ u ∈ μ.support, ∀ y x, Steps Ended (Prod.fst y, x) (next u) → Coupled Rel 1 0 (left y x) (right u)) :
    Coupled Rel 1 0 ((NetBack.advance p t).bind fun y => (unif (Coins (Base N))).bind (left y)) (μ.bind right) := by
  have joint : ((NetBack.advance p t).bind fun y => (unif (Coins (Base N))).map (y, ·)).map (fun u => (u.1.1, u.2)) = aheadWith p := by
    rw [aheadWith, ← Net.Exact.exact_law _ t, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => PMF.map_comp ..)
  have first : Coupled (fun u v => v ∈ μ.support ∧ Steps Ended (u.1.1, u.2) (next v)) 1 0
      ((NetBack.advance p t).bind fun y => (unif (Coins (Base N))).map (y, ·)) μ := fun G G' le rel => by
    have := (joint ▸ law).of_map G (fun v => if v ∈ μ.support then G' v else 1) le fun u v e => by
      split_ifs with q; exacts [rel u v ⟨q, e⟩, le u]
    rwa [mean_congr μ fun v q => if_pos q] at this
  simpa only [PMF.bind_bind, PMF.bind_map, one_mul, add_zero, comp_def] using
    first.bind (f := fun u => left u.1 u.2) (f' := right) fun u v e => point v e.1 u.1 u.2 e.2
theorem Fronts.own (e : Fronts s π u u' τ W b z f) {w w' : World N} {i d x r r' a a'} (sub : w.tags = u.world.tags)
    (old : ∀ (k : ℕ) y y', (w.runs h)[k]? = some y → (w'.runs h)[k]? = some y' → k ≠ i →
      (u.world.runs h)[k]? = some y ∧ (u'.world.runs h)[k]? = some y')
    (step : Stepped w w' τ i d x r r' τ₂ W₂ a a') (l) (tidy : Tidy h r.2 (update (u.lines h) i l) τ₂ z')
    (one : (w.runs h).length ≤ 1) {f'} (noted : Noted s π f' W₂) : Fronts s π (u.put r.2 h i l) (u'.put r'.2 h i l) τ₂ W₂ b z' f' := by
  refine ⟨by simp only [Rounds.Front.put, e.lines], e.went, step.net, fun k y y' run run' => ?_, by simpa only [Rounds.Front.put, update_self] using tidy, e.gone,
    by simpa only [Rounds.Front.put, step.runs.1, List.length_set] using one, noted,
    fun q => (e.ended q).imp fun _ m => step.tags ▸ List.mem_append_right _ (sub ▸ m)⟩
  simp only [Rounds.Front.put, step.runs.1, step.runs.2, step.tags] at run run' ⊢
  by_cases q : i = k
  · subst q
    cases (List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run).1)).symm.trans run
    cases (List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 run').1)).symm.trans run'
    exact ⟨step.kept, fun k => by simp [echo, k, step.dg]⟩
  · rw [List.getElem?_set_ne q] at run run'
    obtain ⟨p, p'⟩ := old k y y' run run' (Ne.symm q)
    exact (e.kept k y y' p p').imp_right fun f k => List.mem_append_right _ (sub ▸ f k)
end
variable {f : Firsts N}
variable (lo C s π) in
/-- The opening that goes with the echo e of h, where x is the value for a new toss. -/
def opens (w₀ : World N) (ns : Nonces N) (d : Net.Digest N) (e : Option Echo) (y : Left J h σ) (x : Coins (Base N)) :
    PMF (List ℕ × Left J h σ) := (e.filter Opens).elim (.pure ([], y)) fun e => match y.1.1.vowed ((ns, e), h) with
  | some (a, none) => (Tosses.opening (P := J.plan {h}) (ns, e) h d a x () y.1.1).map fun o => ([o.1.val], (o.2, y.1.2), y.2)
  | _ => lawWith (lower lo s π C) (([ZMod.val ·]) <$> (near T F J (string s) w₀).toss (.reveal (ns, e) h d)) y
theorem opens_eq (ns d) (e : Option Echo) (y : Left J h σ) : lawWith (lower lo s π C)
    ((e.filter Opens).elim (pure []) fun e => ([ZMod.val ·]) <$> (near T F J (string s) w₀).toss (.reveal (ns, e) h d)) y =
      (unif (Coins (Base N))).bind (opens lo C s π w₀ ns d e y) := by
  obtain ⟨⟨z, y⟩, t⟩ := y
  unfold opens
  generalize Option.filter _ e = o
  rcases o with _ | e
  · exact (PMF.bind_const ..).symm
  simp only [Option.elim_some]
  split
  · rename_i a q
    simp only [near, lawWith_map, lawWith_call, under, porch, lawWith_sample, tossed, MoulinUnaided.EngineWire.Tosses.host, show z.vowed _ = _ from q,
      PMF.map_comp, PMF.map_bind, PMF.pure_bind]
    rfl
  · exact (PMF.bind_const ..).symm
theorem emit_own (hN : N ≤ 128) (e : Fronts s π u u' τ W b z (f h)) (new : b = false → ps = []) {i : ℕ} {a a₂ a₂' r x y y' ns} {l : Line J}
    (run : (u.world.runs h)[i]? = some a) (step : Stepped u.world u'.world τ i (r :: a.dg) x y y' τ₂ W₂ a₂ a₂')
    (q : (u.lines h i).nonces = some ns) (q' : l.nonces = some ns) (first : a.dg = [] → r.nonces = ns ∧ r.aux h = (u.lines h i).listed)
    (noted : Noted s π (f h) W₂) (g v t) :
    let k := (y.2.runs h)[i]?.bind echo
    Coupled (fun r r' => After s π b r.1 r'.1 r.2 r'.2) 1 0
      ((opens lo C s π w₀ ns (r :: a.dg) k ((z, g, f, v), t) x).bind fun o => lawWith (lower lo s π C) (do
        let t ← k.elim (pure 0) fun e => tags (near T F J (string s) w₀).tag l h e (r :: a.dg) o.1
        pure (y.1.map (⟨·, o.1, t⟩), u.put y.2 h i { l with listed := o.1 })) o.2)
      (lawWith (upper loads c h lo) (emit (far T loads F c J h (string s)) u' h i l ns (r :: a.dg) y')
        (z, g, state s π { W₂ with passed := ps } t)) := by
  have lt := (List.getElem?_eq_some_iff.1 run).1
  have left : (y.2.runs h)[i]?.bind echo = echo a₂ := by rw [step.runs.1, List.getElem?_set_self lt]; rfl
  have right : ((y'.2.runs h)[i]?.bind fun b => if b.kept.isSome then some .final else b.wait.bind (·.1)) = echo a₂ := by
    rw [step.runs.2, List.getElem?_set_self (e.net.len.1 ▸ lt)]; exact step.echoes
  have sent (e' d) (m : (h, e', d) ∈ u.world.tags) (r') (k : r' ∈ d.getLast?) : ∃ i, u.world.Sent h e' i ∧ r'.nonces h = .inl i := by
    obtain ⟨-, i, a, run, ⟨p, f⟩, -⟩ := e.net.tagged e' d m
    obtain ⟨_, _, -, -, twin⟩ := e.net.each i a run
    have := twin.nonce r' (by rw [← f, List.getLast?_append, show d.getLast? = some r' from k]; rfl)
    exact ⟨i, ⟨d, m, r', k, this⟩, this⟩
  have tail (x₁) {z'} (tidy : Tidy h y.2 (update (u.lines h) i { l with listed := x₁ }) τ₂ z') : Both loads c lo s π C
      (Link s π { W₂ with passed := ps } z' f) (After s π b) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (near T F J (string s) w₀).tag l h e (r :: a.dg) x₁
        pure (y.1.map (⟨·, x₁, t⟩), u.put y.2 h i { l with listed := x₁ })) (do
        let t ← (echo a₂).elim (pure 0) fun e => tags (far T loads F c J h (string s)).tag l h e (r :: a.dg) x₁
        pure (y'.1.map (⟨·, x₁, t⟩ : _ → Message N), u'.put y'.2 h i { l with listed := x₁ })) := by
    refine Both.bind (P' := fun a a' x x' => a = a' ∧ Link s π { W₂ with passed := ps } z' f x x') ?_ fun _ _ => .cases ?_
    · rcases echo a₂ with _ | x
      exacts [.pure fun _ _ k => ⟨rfl, k⟩, keeps_tags _ _ _ _ _]
    rintro rfl
    exact .pure fun _ _ k => .inr ⟨by rw [step.same], _, _, _, _, _, e.own rfl (fun _ _ _ p p' _ => ⟨p, p'⟩) step _ tidy e.one noted, new, k⟩
  simp only [emit, left, right, opens]
  rcases p₀ : (echo a₂).filter Opens with _ | k
  · simp only [p₀, Option.elim_none, PMF.pure_bind, pure_bind]
    refine tail [] (e.tidy.step (x := x) (l := { l with listed := [] }) run step.runs.1 step.tags step.dg q first step.old q' sent (.inl ⟨fun k m o => ?_, rfl⟩)) _ _ ⟨g, v, t, rfl, rfl⟩
    simp [show echo a₂ = some k from m, o] at p₀
  obtain ⟨m, o⟩ : k ∈ echo a₂ ∧ Opens k := by simpa using Option.mem_filter_iff.1 p₀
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
  have far' : lawWith (upper loads c h lo) ((far T loads F c J h (string s)).toss (.reveal (ns, k) h (r :: a.dg)))
      (z, g, state s π { W₂ with passed := ps } t) = (Tosses.opening (P := J.plan {h}) (ns, k) h (r :: a.dg)
        (Rounds.entry J (a.dg.getLast?.elim (u.lines h i).listed (·.aux h)) k) x () z).map
        fun o => (o.1, o.2, g, state s π { W₂ with passed := ps } t) := by
    have look := far_coin (loads := loads) (c := c) (n := 1) (lo := lo) hN s π { W₂ with passed := ps } t (e := k)
      (by rcases o with o | o | o <;> simp [o]) (r :: a.dg)
    rw [if_pos (by exact step.net.tag_iff.2 tag)] at look
    simp only [far, Rounds.far, lawWith_call, under, tossing, vowed]
    rw [lawWith_call_seq]
    simp only [under, keeps, lawWith_map, lawWith_call]
    erw [look]
    simp only [PMF.pure_map, PMF.pure_bind, Option.elim_some, lawWith_sample, PMF.map_comp]
    exact congrArg (PMF.map _ <| Tosses.opening (P := J.plan {h}) (ns, k) h (r :: a.dg) _ · () z) coin
  simp only [p₀, Option.elim_some, vowed, PMF.bind_map]
  rw [lawWith_seq, lawWith_map, far', PMF.map_comp, PMF.bind_map]
  refine bind_same _ fun p mem => ?_
  obtain ⟨v₁, v₂, d₁, d₂⟩ := opening_step (P := J.plan {h}) rfl listed mem
  exact tail _ (e.tidy.step (l := { l with listed := [ZMod.val p.1] }) run step.runs.1 step.tags step.dg q first step.old q' sent
    (.inr ⟨k, m, o, unsent, value, ⟨_, _, vowed, v₁⟩, v₂, d₁, d₂⟩)) _ _ ⟨g, v, t, rfl, rfl⟩
end Graupel.Adaptive.Keygen.RoundsBack.Native
