import MoulinCores.Statement.Engine.Specified
import MoulinCores.Proof.Engine.Specified.Primed
import MoulinCores.Proof.Engine.Runs.Joined

/-! # The code between the calls of the specified engine and the functionality -/
noncomputable section
namespace MoulinCores.Run.Stack
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open SeedEngine.Specified (Streaming Hashing inward onward intake goal)
open SeedEngine.Setup.Setting (Look Draw Gate)
open Frame.Supply Enters

section General
variable {Q Q₁ Q₂ σ τ α : Type} {A : Q → Type} {A₁ : Q₁ → Type} {A₂ : Q₂ → Type}
theorem serve_stacked (k : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)) (h : (c : Q₁) → τ → Prog Q₂ A₂ (A₁ c × τ)) (x : Prog Q A α) (s : σ) (t : τ) :
    (x.serve k s).serve h t = (fun r => ((r.1, r.2.1), r.2.2)) <$> x.serve (stacked k h) (s, t) := serve_serve_pair k h x s t
theorem fst_stacked (k : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)) (h : (c : Q₁) → τ → Prog Q₂ A₂ (A₁ c × τ)) (x : Prog Q A α) (s : σ) (t : τ) :
    Prod.fst <$> (Prod.fst <$> x.serve k s).serve h t = Prod.fst <$> x.serve (stacked k h) (s, t) := by
  rw [serve_map, serve_stacked, Functor.map_map, Functor.map_map]
theorem serve_one {h : (c : Q₁) → τ → Prog Q₂ A₂ (A₁ c × τ)} {o : Q₁ → Bool} {o' : Q₂ → Bool} (hh : ∀ c t, (h c t).Calls o' (o c).toNat)
    {x : Prog Q₁ A₁ α} {n} (hx : x.Calls o n) (t : τ) : (x.serve h t).Calls o' n :=
  (Calls.serve (k := 1) (fun c t => (hh c t).mono (Nat.one_mul _).ge) hx t).mono (Nat.one_mul n).le
theorem via_one {g : (c : Q₁) → Prog Q₂ A₂ (A₁ c)} {o : Q₁ → Bool} {o' : Q₂ → Bool} (hg : ∀ c, (g c).Calls o' (o c).toNat)
    {x : Prog Q₁ A₁ α} {n} (hx : x.Calls o n) : (x.via g).Calls o' n :=
  (Calls.via (k := 1) (fun c => (hg c).mono (Nat.one_mul _).ge) hx).mono (Nat.one_mul n).le
theorem via_none {g : (c : Q₁) → Prog Q₂ A₂ (A₁ c)} {o' : Q₂ → Bool} (hg : ∀ c, (g c).Calls o' 0) (x : Prog Q₁ A₁ α) (n) : (x.via g).Calls o' n :=
  via_one (o := fun _ => false) hg (Calls.none x n)
theorem calls_stacked {k : (c : Q) → σ → Prog Q₁ A₁ (A c × σ)} {h : (c : Q₁) → τ → Prog Q₂ A₂ (A₁ c × τ)} {o : Q₁ → Bool} {o' : Q₂ → Bool}
    (hh : ∀ c t, (h c t).Calls o' (o c).toNat) {c s n} (hk : (k c (Prod.fst s)).Calls o n) : (stacked k h c s).Calls o' n :=
  Calls.map (serve_one hh hk _)
theorem calls_keeps {V : Q₁ → Type} (ν : (z : Q₁) → PMF (V z)) (o : Q → Bool) (c : Q ⊕ Q₁) (T) :
    (keeps (V := A) ν c T).Calls o (Sum.elim o (fun _ => false) c).toNat := by
  rcases c with z | z
  · exact (Calls.call z).map
  · simp only [keeps]; split
    exacts [trivial, (Calls.sample _ _).map]
/-- Two ways to answer calls that differ on calls which are never made. -/
theorem via_congr {o : Q → Bool} {g g' : (c : Q) → Prog Q₁ A₁ (A c)} (e : ∀ c, o c = false → g c = g' c) {x : Prog Q A α} (h : x.Calls o 0) :
    x.via g = x.via g' := by
  induction x with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask c k ih =>
    rw [ask_eq, via_bind, via_bind, via_call, via_call, e c (by simpa using h.1)]
    exact congrArg _ (funext fun r => ih r (by simpa using h.2 r))
end General

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
/-- The levels above the engine. -/
def upper := stacked (stacked (stacked K.salting (Specified.gate K.serves)) (K.ideally opens Z)) (keeps (Draw.law K.setup))
/-- The simulator of the engine, with the answers of `H'`. -/
def deep := stacked (Specified.simulator X.profile K.intake (F.hidden C C') (Classical.arbitrary _) X.matching w.2.1 w.2.2)
  (keeps fun w : K.hash.Other => unif w.Ans)
theorem stack_eq (c s) : K.stack X opens Z w c s =
    (fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)) <$> (upper K opens Z c s.1.1).serve (deep K X Z w) (s.1.2, s.2) := by
  show _ <$> Prog.serve _ (_ <$> (upper K opens Z c s.1.1).serve _ s.1.2) s.2 = _
  rw [serve_map, serve_stacked, Functor.map_map, Functor.map_map]; rfl

/-- **The ideal world is the functionality below the stack.** -/
theorem goal_eq (G : Prog (K.Port B) (Port.Ans RB) Prop) :
    goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint G) =
      (func X.profile X.matching).Pr (sample (K.lots Z) >>= fun w => Prod.fst <$> G.serve (K.stack X opens Z w) (K.first Z w)) := by
  have e (τ g) : Specified.simulated X.profile K.intake (F.hidden C C') (Classical.arbitrary _) X.matching τ g
      (Specified.beneath K.serves K.form.fn opens Z (K.joint G)) =
      sample Z.first >>= fun z => Prod.fst <$> G.serve (K.stack X opens Z (z, τ, g)) (K.first Z (z, τ, g)) := by
    have b : Specified.beneath K.serves K.form.fn opens Z (K.joint G) = sample Z.first >>= fun z =>
        Prod.fst <$> G.serve (upper K opens Z) (K.first Z (z, τ, g)).1.1 := by
      refine congrArg _ (funext fun z => ?_)
      refine Eq.trans (b := aside (Draw.law K.setup) (Prod.fst <$> (Specified.gated K.serves (K.joint G)).serve (K.ideally opens Z) (z, Specified.blank _))) ?_ ?_
      · congr; funext c s; rcases c with _ | _ | _ | _ | _ | _ <;> rfl
      · rw [aside, Specified.gated, Frame.Supply.joint, fst_stacked K.salting, fst_stacked (stacked K.salting _), fst_stacked]; rfl
    rw [b, Specified.simulated, aside]
    simp only [serve_seq, serve_sample, bind_map_left, map_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [fst_stacked (upper K opens Z), fst_stacked]; rfl
  rw [goal, Specified.ideal, Env.Pr, Env.law_sample_seq]
  simp only [e, Env.law_sample_seq]
  congr 2
  simp only [lots, Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm Z.first]
  exact congrArg _ (funext fun τ => PMF.bind_comm ..)

/-! ## The calls of the functionality -/
section Calls
/-- Calls of honest parties, but for values that are handed in. -/
def isUser : (F.setting C C').Both → Bool | .inl (.give ..) | .inr _ => false | .inl _ => true
variable {o : (F.setting C C').Both → Bool} (hash : ∀ z, o (.inr (.hash z)) = false)
include hash in
theorem calls_onward (τ z) : (onward (Y := K.hash) τ z).Calls (Sum.elim o fun _ => false) 0 := by
  rcases z with x | (_ | _ | _ | _ | _ | _)
  exacts [⟨(congrArg Bool.toNat (hash (.name x))).le, fun _ => trivial⟩, Calls.call_zero rfl 0, Calls.call_zero rfl 0, Calls.call_zero rfl 0, Calls.call_zero rfl 0, trivial, Calls.call_zero rfl 0]
/-- The way of the simulator's calls. -/
def route (τ : K.hash.Book) : (c : (F.setting C C').Both) → Specified.Acting K.hash (Both.Ans _ c)
  | .inr (.hash z) => (K.hash.expand z).via (onward τ)
  | c => call (R := Two (Both.Ans _) Hashing.Other.Ans) (.inl c)
theorem inward_eq (τ : K.hash.Book) (c s) : inward X.profile K.intake X.matching τ c s =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X.profile K.intake c s.1).serve (front X.profile X.matching) s.2).via (route K τ) := by
  unfold inward; congr; funext c; rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
theorem route_cases (τ c) : (∃ z, c = .inr (.hash z)) ∨ route K τ c = call (R := Two (Both.Ans _) Hashing.Other.Ans) (.inl c) := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | exact .inr rfl | exact .inl ⟨_, rfl⟩
include hash in
theorem calls_route (τ c) : (route K τ c).Calls (Sum.elim o fun _ => false) (o c).toNat := by
  rcases route_cases K τ c with ⟨z, rfl⟩ | e
  · exact via_none (calls_onward K hash τ) _ _
  · rw [e]; exact Calls.call _
include hash in
theorem calls_inward {o' : (F.setting C C').Call → Bool} (h : ∀ c s, (front X.profile X.matching c s).Calls o (o' c).toNat)
    (aside : ∀ i n y v, o' (.aside i n y v) = false) (reply : ∀ i n e e' y, o' (.reply i n e y) = o' (.reply i n e' y)) (τ : K.hash.Book) (c s) :
    (inward X.profile K.intake X.matching τ c s).Calls (Sum.elim o fun _ => false) (o' c).toNat := by
  rw [inward_eq]
  refine Calls.map (via_one (calls_route K hash τ) (serve_one h ?_ _))
  cases c
  case reply i n e y =>
    exact Calls.bind_le (b := (o' (.reply i n e y)).toNat) (Swap.calls_forM (k := 0) (fun _ => Calls.call_zero (aside ..) 0) _)
      (fun _ => ((Calls.call _).mono (by rw [reply])).map) (by simp)
  all_goals exact (Calls.call _).map
/-- A call for time on a stream that stands makes no call. -/
theorem clocked_pure {Q : Type} {A : Q → Type} (o i u a) : (Specified.clocked K.streams o i u (pure a) : Prog Q A _) =
    pure (o.bind fun t => if t.Due i u then some (K.streams.shown t.prog u a) else none) := by
  cases o
  · rfl
  · simp only [Specified.clocked, Option.bind]; split <;> rfl
/-- A class of calls of the engine, among the calls of an environment that names keys. -/
def onAct (o : (F.setting C C').Call → Bool) : K.streams.Act → Bool | .run c => o c | .draw i _ => o (.draw i) | _ => false
include hash in
theorem calls_deep {o' : (F.setting C C').Call → Bool} (h : ∀ c s, (front X.profile X.matching c s).Calls o (o' c).toNat)
    (aside : ∀ i n y v, o' (.aside i n y v) = false) (reply : ∀ i n e e' y, o' (.reply i n e y) = o' (.reply i n e' y)) (fix : ∀ t, o' (.fix t) = false)
    (c s) : (deep K X Z w c s).Calls o (onAct K o' c).toNat := by
  refine Calls.map (serve_one (calls_keeps _ o) ?_ _)
  have i := calls_inward K X hash h aside reply w.2.1
  rcases c with c | _ | _ | _ | _ | _
  · cases c <;> first | exact (i _ _).map | trivial
  · exact (i _ _).map
  · exact ((i _ _).mono (by rw [fix]; rfl)).map
  · trivial
  · exact (calls_onward K hash _ _).map
  · simp only [Specified.simulator, clocked_pure]; trivial
/-- The call of the engine behind a call of the adversary, if there is one. -/
def onPost (o : (F.setting C C').Call → Bool) : K.Post B → Bool
  | .join j n y => o (.join j n y fun _ => ()) | .reply j n e => o (.reply j n e ()) | .verdict j n y => o (.verdict j n y) | _ => false
theorem calls_upper (o : (F.setting C C').Call → Bool) (z : K.Post B) (s) : (upper K opens Z z.port s).Calls (onAct K o) (onPost K o z).toNat := by
  let o₁ : (B ⊕ K.setup.Look) ⊕ Specified.Down K.streams K.setup → Bool := fun | .inr (.run c _) => o c | .inr (.draw i _) => o (.draw i) | _ => false
  let o₀ : (B ⊕ K.setup.Look) ⊕ Specified.Top K.streams K.setup → Bool := fun | .inr (.run c) => o c | .inr (.draw i _) => o (.draw i) | _ => false
  refine calls_stacked (calls_keeps _ _) (calls_stacked (o := o₁) ?_ (calls_stacked (o := o₀) ?_ ?_))
  · rintro (c | _ | _ | _ | _ | _ | _) t
    · exact Calls.map (via_none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _ _)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
  · have low (c) : (Prog.ask (.inl c) .ret : Specified.Between K.streams K.setup B RB _).Calls o₁ 0 := ⟨le_rfl, fun _ => trivial⟩
    rintro ((c | c | c) | c | ⟨i, z⟩ | ⟨i, m⟩ | ⟨i, a, x⟩ | z | _) t <;> simp only [Specified.gate, Setup.Setting.gate]
    · exact (low _).map
    · exact (low _).map
    · refine Calls.ite (Calls.bind_le (b := 0) (low _) (fun a => ?_) le_rfl) (low _).map
      split
      exacts [Calls.ite trivial (low _).map, trivial]
    · exact Calls.map ⟨le_rfl, fun _ => trivial⟩
    · exact Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial
    · refine Calls.bind_le (b := 0) (low _) (fun a => ?_) le_rfl
      split
      exacts [Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial, trivial]
    · split
      exacts [Calls.ite (Calls.map ⟨le_rfl, fun _ => trivial⟩) trivial, trivial]
    all_goals exact Calls.map ⟨le_rfl, fun _ => trivial⟩
  · cases z <;> first | exact (Calls.call _).map | trivial
include hash in
theorem calls_stack {o' : (F.setting C C').Call → Bool} (h : ∀ c s, (front X.profile X.matching c s).Calls o (o' c).toNat)
    (aside : ∀ i n y v, o' (.aside i n y v) = false) (reply : ∀ i n e e' y, o' (.reply i n e y) = o' (.reply i n e' y)) (fix : ∀ t, o' (.fix t) = false)
    (z : K.Post B) (s) : (K.stack X opens Z w z.port s).Calls o (onPost K o' z).toNat := by
  rw [stack_eq]
  exact Calls.map (serve_one (calls_deep K X Z w hash h aside reply fix) (calls_upper K opens Z o' z _) _)
/-- **A call of the adversary brings no call of an honest party.** -/
theorem post_user (z : K.Post B) (s) : (K.stack X opens Z w z.port s).Calls isUser 0 := by
  refine (calls_stack K X opens Z w (o' := fun | .store .. | .draw _ | .start .. | .result .. | .peek .. => true | _ => false) (fun _ => rfl) ?_
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) z s).mono (by cases z <;> rfl)
  have a {γ : Type} (x : (F.setting C C').Acts γ) : (acts x).Calls isUser 0 := calls_acts (o := fun _ => false) (fun _ => rfl) (Calls.none x 0)
  intro c s
  cases c with
  | hash | store | draw | result | peek => exact (Calls.call _).map
  | fix | aside | verdict => exact a _
  | join | reply => exact Calls.bind_le (a := 0) (Calls.call_zero rfl 0) (fun _ => a _) le_rfl
  | start =>
    refine Calls.bind_le (a := 1) (b := 0) (Calls.call _) (fun y => ?_) le_rfl
    obtain _ | ⟨_, _⟩ := y
    exacts [trivial, (a _).map]
/-- An entry at the functionality. -/
def enters : (F.setting C C').Both → Bool := Sum.elim (fun _ => false) isEnter
/-- **It brings at most one entry, and only if it is a step of a batch.** -/
theorem post_enters (z : K.Post B) (s) : (K.stack X opens Z w z.port s).Calls enters z.steps.toNat := by
  refine (calls_stack K X opens Z w (o' := fun | .join .. | .reply .. => true | _ => false) (fun _ => rfl) ?_
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ => rfl) z s).mono (by cases z <;> first | rfl | exact Nat.zero_le _)
  have a {γ : Type} {x : (F.setting C C').Acts γ} {k} (h : x.Calls isEnter k) : (acts x).Calls enters k := calls_acts (fun _ => rfl) h
  intro c s
  cases c with
  | hash | store | draw | result | peek => exact (Calls.call _).map
  | fix => exact a (fix_calls only_enter ..)
  | aside => exact a (aside_calls only_enter ..)
  | verdict => exact a (verdict_calls only_enter ..)
  | join => exact Calls.bind_le (a := 0) (Calls.call_zero rfl 0) (fun _ => a (join_calls only_enter (k := 1) (fun _ _ => le_rfl) ..)) le_rfl
  | reply => exact Calls.bind_le (a := 0) (Calls.call_zero rfl 0) (fun _ => a (reply_calls only_enter (k := 1) (fun _ _ => le_rfl) ..)) le_rfl
  | start =>
    refine Calls.bind_le (a := 0) (b := 0) (Calls.call _) (fun y => ?_) le_rfl
    obtain _ | ⟨_, _⟩ := y
    exacts [trivial, (a (started_calls ..)).map]
end Calls

/-! ## Entries -/
theorem primed_deep (c s) : Primed (deep K X Z w c s) none := by
  have q {γ : Type} {x : Specified.Acting K.hash γ} (h : x.Calls (Sum.elim touches fun _ => false) 0) (T) :
      (x.serve (keeps fun w : K.hash.Other => unif w.Ans) T).Calls touches 0 :=
    serve_one (calls_keeps _ touches) h T
  have i (c s T) : Primed ((inward X.profile K.intake X.matching w.2.1 c s).serve (keeps fun w : K.hash.Other => unif w.Ans) T) none := by
    rw [inward_eq, serve_map, serve_via]
    refine .map _ (.below (fun c T h => ?_) (fun c T h => q ((calls_route K (fun _ => rfl) _ c).mono (by rw [h]; rfl)) T)
      (.serve (primed_front _ _) _ _) T)
    rcases route_cases K w.2.1 c with ⟨z, rfl⟩ | e
    exacts [(nomatch h), by rw [e]; rfl]
  refine .map _ ?_
  rcases c with c | _ | _ | _ | _ | _
  · cases c <;> first | exact serve_map .. ▸ (i _ _ _).map _ | trivial
  · exact serve_map .. ▸ (i _ _ _).map _
  · exact serve_map .. ▸ (i _ _ _).map _
  · trivial
  · exact .quiet (q (calls_onward K (fun _ => rfl) _ _).map _) _
  · simp only [Specified.simulator, clocked_pure]; trivial
theorem primed_stack (c s) : Primed (K.stack X opens Z w c s) none := by
  rw [stack_eq]; exact .map _ (.serve (primed_deep K X Z w) _ _)
/-- The stack, with no value handed in. -/
def bare (c : K.Port B) (s : K.Memory Z) := (K.stack X opens Z w c s).via drop
/-- **The ideal world, with each value handed in at its entry.** -/
theorem goal_bare (G : Prog (K.Port B) (Port.Ans RB) Prop) :
    goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint G) = (func X.profile X.matching).Pr
      (sample (K.lots Z) >>= fun w => (Prod.fst <$> G.serve (bare K X opens Z w) (K.first Z w)).via (passing fun _ => ())) := by
  have : Subsingleton ((F.setting C C').Read → (F.setting C C').Entry) := inferInstanceAs (Subsingleton (_ → Unit))
  rw [goal_eq, Env.Pr, Env.Pr, Env.law_sample_seq, Env.law_sample_seq]
  congr 3; funext w
  rw [primed_law _ _ (fun _ => ()) (.map _ (.serve (primed_stack K X opens Z w) _ _)), via_map, via_serve]; rfl

/-! ## The calls of honest parties -/
theorem bare_store (k l v y s) : bare K X opens Z w (.top (.inr (.run (.store k l v y)))) s =
    (·, s) <$> call (R := Both.Ans _) (.inl (.store k l v y)) := rfl
theorem bare_result (j n s) : bare K X opens Z w (.top (.inr (.run (.result j n)))) s = (·, s) <$> call (R := Both.Ans _) (.inl (.result j n)) := rfl
/-- The memory after a draw. -/
def drawn (j : p.Party) (a : Option F.Dg) (s : K.Memory Z) : K.Memory Z :=
  ((s.1.1, (if a.isSome then { s.1.2.1.1 with count := update s.1.2.1.1.count j (s.1.2.1.1.count j + 1) } else s.1.2.1.1, s.1.2.1.2), s.1.2.2), s.2)
theorem stack_draw (j s) : K.stack X opens Z w (.draw j) s = if (s.1.1.1.1.2.runs j).isSome then
    (fun a => (a, drawn K Z j a s)) <$> call (R := Both.Ans _) (.inl (.draw j)) else pure (none, s) := by
  rw [stack_eq]
  simp only [upper, stacked, salting, serve_map, serve_call, Specified.gate]
  split <;> rfl
/-- What follows a start that the functionality takes. -/
def started (j : p.Party) (x : F.Order ⊕ Bytes) (y : F.Dg × ℕ) (s : K.Memory Z) :
    Prog (F.setting C C').Both (Both.Ans _) ((F.Dg × (p.Party → F.Mac)) × K.Memory Z) :=
  (fun o => ((y.1, o.1.1), (s.1.1, ({ s.1.2.1.1 with
      runs := put s.1.2.1.1.runs j (s.1.2.1.1.count j) ((X.profile.parse x).map fun r => (r.prog, 0, 0)) }, o.1.2), s.1.2.2), o.2)) <$>
    ((acts (simulator X.profile X.matching (.started j y.2 x y.1) s.1.2.1.2)).via (route K w.2.1)).serve (keeps fun w : K.hash.Other => unif w.Ans) s.2
theorem stack_start (j x v s) : K.stack X opens Z w (.top (.inr (.run (.start j x v)))) s = call (R := Both.Ans _) (.inl (.start j x v)) >>= fun a =>
    Option.elim a (pure (none, s)) fun y => (fun o => (some o.1, o.2)) <$> started K X Z w j x y s := by
  have e : K.stack X opens Z w (.top (.inr (.run (.start j x v)))) s = (fun r => (r.1.1, (s.1.1, r.1.2, s.1.2.2), r.2)) <$>
      (inward X.profile K.intake X.matching w.2.1 (.start j x v) s.1.2.1).serve (keeps fun w : K.hash.Other => unif w.Ans) s.2 := by
    rw [stack_eq]
    show _ <$> (deep K X Z w (.run (.start j x v)) (s.1.2, s.2) >>= _) = _
    simp only [deep, stacked, Specified.simulator, serve_map, map_bind, bind_map_left]
    exact bind_pure_comp ..
  rw [e, inward_eq]
  simp only [Specified.intake, desk, serve_map, serve_call, front, via_map, via_bind, via_call, serve_seq, map_bind, Functor.map_map]
  refine congrArg (Prog.ask _) (funext fun a => ?_)
  obtain _ | ⟨rid, n⟩ := a
  · rfl
  · show _ <$> Prog.serve _ (Prog.via _ (_ <$> _)) s.2 = _ <$> started K X Z w j x (rid, n) s
    simp only [started, via_map, serve_map, Functor.map_map]
    rfl
theorem started_quiet {o : (F.setting C C').Both → Bool} (h : ∀ z, isEnter z = false → o (.inr z) = false) (j x y s) :
    (started K X Z w j x y s).Calls o 0 :=
  Calls.map (serve_one (calls_keeps _ o) (via_one (calls_route K (fun _ => h _ rfl) _)
    (calls_acts (o := fun z => o (.inr z)) (fun _ => rfl) (started_calls ..))) _)
theorem bare_start (j x v s) : bare K X opens Z w (.top (.inr (.run (.start j x v)))) s = call (R := Both.Ans _) (.inl (.start j x v)) >>= fun a =>
    Option.elim a (pure (none, s)) fun y => (fun o => (some o.1, o.2)) <$> (started K X Z w j x y s).via drop := by
  rw [bare, stack_start, via_bind, via_call]
  refine congrArg _ (funext fun a => ?_)
  cases a
  exacts [rfl, via_map ..]
theorem bare_draw (j s) : bare K X opens Z w (.draw j) s = if (s.1.1.1.1.2.runs j).isSome then
    (fun a => (a, drawn K Z j a s)) <$> call (R := Both.Ans _) (.inl (.draw j)) else pure (none, s) := by
  rw [bare, stack_draw]; split <;> rfl

/-! ## The stack on the side of an adversary -/
section Moves
variable {Q Q' η : Type} {A : Q → Type} {A' : Q' → Type} {draw : p.Party → Prog Q A (Option F.Dg)}
  {start : p.Party → F.Order ⊕ Bytes → Prog Q A (Option (F.Dg × ℕ))} {act : (c : (F.setting C C').Adv) → Prog Q A (Adv.Ans _ c)}
/-- Code with no call of an honest party runs alike as moves of the adversary and below the ports. -/
theorem serve_moves {H : (c : Q) → η → Prog Q' A' (A c × η)} {e : (c : (F.setting C C').Both) → Prog Q' A' (Both.Ans _ c)}
    (hact : ∀ c h, (act c).serve H h = (·, h) <$> e (.inr c)) {x : Prog (F.setting C C').Both (Both.Ans _) α} (hx : x.Calls isUser 0) (h : η) :
    (x.via (moves draw start act)).serve H h = (·, h) <$> (x.via drop).via e := by
  induction x with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hx b))
  | ask c k ih =>
    have : (moves draw start act c).serve H h = (·, h) <$> (drop c).via e := by
      rcases c with (_ | _ | _ | _ | _ | _) | c <;> first | exact absurd hx.1 (Nat.not_succ_le_zero 0) | rfl | exact (hact c h).trans (congrArg _ (via_call ..).symm)
    simp only [ask_eq, via_bind, via_call, serve_seq, this, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih r (by simpa using hx.2 r))
/-- The weight of such code is that of its entries. -/
theorem costs_moves {c : Q → ℕ} {v : ℕ} (hact : ∀ z, Costs c (act z) (v * (isEnter z).toNat)) {x : Prog (F.setting C C').Both (Both.Ans _) α}
    (hx : x.Calls isUser 0) {k} (hk : x.Calls enters k) : Costs c (x.via (moves draw start act)) (v * k) := by
  rw [via_congr (o := isUser) (g' := moves (fun _ => pure none) (fun _ _ => pure none) act)
    (by rintro ((_ | _ | _ | _ | _ | _) | _) h <;> first | rfl | cases h) hx]
  refine Costs.via (fun z => ?_) ((Costs.of_calls hk).times v)
  rcases z with (_ | _ | _ | _ | _ | _) | z <;> first | trivial | exact hact z
end Moves

end MoulinCores.Run.Stack
