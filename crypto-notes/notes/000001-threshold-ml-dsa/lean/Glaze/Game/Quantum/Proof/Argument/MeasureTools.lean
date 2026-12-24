import Glaze.Game.Quantum.Databases.Proof.Follows
import Quantum.Extract.Main
/-! # Fixed tables for the other calls of a front, and fronts that note their extractions -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Argument.Measure
open Classical Common Function _root_.Quantum _root_.Quantum.Extract
open Databases.Proof (played played_after played_act played_layer)
variable {P Q G C T Y N B α β γ σ τ : Type} {RP : P → Type} {R : Q → Type} {RG : G → Type} {S : Regs}

/-! ## Tables that the oracles can give -/
theorem lawWith_still {host : (x : Q) → σ → PMF (R x × σ)} {s} {a : (x : Q) → R x} (e : ∀ x, host x s = .pure (a x, s)) (p : Prog Q R α) :
    lawWith host p s = (fixed a p).map (·, s) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, s) b).symm
  | draw l k ih => simp only [lawWith, fixed, ih, PMF.map_bind]
  | ask x k ih => rw [lawWith, e, PMF.pure_bind]; exact ih _
theorem pr_prop (p : PMF Prop) : Textbook.pr p id = (p True).toReal := by
  rw [Textbook.pr_eq, ← mean_ind_true]; rfl
/-- A bound in root form at each table in the support holds for random oracles. -/
theorem root_of_tables (ν : (x : Q) → PMF (R x)) {p p' : Prog Q R Prop} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ a : (z : Q) → R z, (∀ z, a z ∈ (ν z).support) → √((fixed a p True).toReal) ≤ √((fixed a p' True).toReal) + x) :
    √((Env.random ν).Pr p) ≤ √((Env.random ν).Pr p') + x := by
  let clip (z : Q) (v : R z) : R z := if v ∈ (ν z).support then v else (ν z).support_nonempty.some
  have keep (p : Prog Q R Prop) : (Env.random ν).Pr p = Textbook.pr ((Env.random ν).law (p.via fun z => clip z <$> call z)) id := by
    rw [pr_prop, Env.Pr, Env.law_random, Env.law_random]
    refine congrArg (fun l : PMF Prop => (l True).toReal) (Hop.tables.1 _ _ _ _ _ ν ν id clip p injective_id fun z => ?_).symm
    exact (bind_congr_support _ fun v hv => congrArg PMF.pure (if_pos hv)).trans (PMF.bind_pure _)
  rw [keep, keep]
  refine (mix_root (Lifting.tabled_random ν fun _ => true) hx fun σ host s still => ?_).trans_eq (by rw [add_zero])
  choose a e using fun z => still z s rfl
  have one (p : Prog Q R Prop) : chance host s (fun r => id r.1) (p.via fun z => clip z <$> call z) = (fixed (fun z => clip z (a z)) p True).toReal := by
    rw [chance, lawWith_still e, Textbook.fixed_via (v := fun z => clip z (a z)) fun _ => rfl, ← pr_prop, Textbook.pr_eq, Textbook.pr_eq,
      Textbook.avg_map]; rfl
  rw [one, one, add_zero]
  refine h _ fun z => ?_
  dsimp only [clip]; split_ifs with c
  exacts [c, (ν z).support_nonempty.some_mem]

/-! ## A front over a table -/
/-- A served tree may be read through a map of states that commutes with the host. -/
theorem tree_abs (abs : σ → τ) {h : (x : P) → σ → Prog Q R (RP x × σ)} {h' : (x : P) → τ → Prog Q R (RP x × τ)}
    {fin : α → σ → Prog Q R β} {fin' : α → τ → Prog Q R β} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (e' : ∀ a s, fin a s = fin' a (abs s)) (t : Tree S P RP α) (s : σ) : t.serve h fin s = t.serve h' fin' (abs s) := by
  induction t generalizing s with
  | ret a => rw [Tree.serve, Tree.serve, e']
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    rw [Tree.serve, Tree.serve, ← e, Prog.map_eq, after_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun i => ih i s)
  | layer l f k ih =>
    refine congrArg₂ (Tree.layer l) (funext fun x => ?_) (ih s)
    rw [← serve_abs abs e, Functor.map_map]
/-- The other calls are answered from the table. -/
def tabled (a : (x : Q) → R x) : (x : Call C T Q) → Code C T Y Nothing (x.Reply Y R)
  | .hash c => call (R := Call.Reply Y Nothing) (.hash c) | .extract t => call (R := Call.Reply Y Nothing) (.extract t) | .other x => pure (a x)
def atTable (F : Front RP α C T Y R β) (a : (x : Q) → R x) : Front RP α C T Y Nothing β :=
  ⟨F.σ, F.start, fun x s => (F.host x s).via (tabled a), fun r s => (F.last r s).via (tabled a)⟩
theorem beside_tabled (a : (x : Q) → R x) (p : Code C T Y R α) :
    p.serve (Extract.beside fun x (u : Unit) => (pure (a x, u) : Closed _)) () = (·, ()) <$> p.via (tabled a) := by
  rw [← serve_still]
  exact congrArg (p.serve · ()) (funext fun x => funext fun _ => by cases x <;> rfl)
theorem slot_tabled {o : Q → Bool} {k} (a : (x : Q) → R x) {f : Code C T Y R α} (h : Slot o k f) : Slot (fun _ => true) (k * 0) (f.via (tabled a)) := by
  have := slot_served (o' := fun _ => true) (k := 0) (w := fun x (u : Unit) => (pure (a x, u) : Closed _)) (fun x _ _ => ⟨pure (a x), trivial, rfl⟩) h ()
  rwa [beside_tabled, Functor.map_map, id_map'] at this
theorem answers_over {F : Front RP α C T Y R β} {m o k} (h : F.Answers m o k) (a : (x : Q) → R x) : (atTable F a).Answers m (fun _ => true) 1 :=
  fun x s hx => let ⟨f, hf, e⟩ := h x s hx
    ⟨_, (slot_tabled a hf).mono (by omega), (congrArg (Prog.via (tabled a)) e).trans (via_map ..)⟩
/-- A true oracle for the cells, and nothing for an extraction. -/
def flat : (x : Call C T Q) → Prog (Q ⊕ C) (Two R fun _ => Y) (x.Reply Y R)
  | .hash c => call (R := Two R fun _ => Y) (.inr c) | .extract _ => pure none | .other x => call (R := Two R fun _ => Y) (.inl x)
theorem fixed_flat (a : (x : Q) → R x) (ν : C → PMF Y) (p : Code C T Y R α) (D) :
    fixed a ((p.via flat).serve (keeps ν) D) = fixed (fun _ => ()) (((p.via (tabled a)).via flat).serve (keeps ν) D) := by
  induction p generalizing D with
  | ret b => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b D)
  | ask x k ih =>
    cases x with
    | hash c =>
      refine (Hop.fixed_bind a (keeps ν (.inr c) D) _).trans (.trans ?_ (Hop.fixed_bind _ (keeps ν (.inr c) D) _).symm)
      refine congrArg₂ PMF.bind ?_ (funext fun r => ih r.1 r.2)
      simp only [keeps]; cases D c <;> rfl
    | extract t => exact ih none D
    | other x => exact ih (a x) D
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
theorem real_eq (t : Player S C T Y R α) (ψ) : real t ψ = aside (fun _ : C => unif Y) ((t.shadow ψ).via flat) :=
  congrArg (fun h => aside _ (Prog.via h _)) (funext fun x => by cases x <;> rfl)
variable {F : Front RP α C T Y R β} {A : Attacker Unit P RP α} {m : P → Bool} {q d h n : ℕ}
theorem real_over (caps : A.Caps m 1 q d h) {o k} (ans : F.Answers m o k) (a : (x : Q) → R x) :
    fixed a (aside (fun _ : C => unif Y) ((F.run (A.shadow ())).via flat)) = fixed (fun _ => ()) (real ((atTable F a).player A ()) A.start) := by
  have u : Alike ((atTable F a).run (A.shadow ())) (((atTable F a).player A ()).shadow A.start) :=
    shadow_serve _ (caps.2 ()) (fun f hf => stays_of_eq fun s => let ⟨g, _, e⟩ := served_one (answers_over ans a) hf s; ⟨g, e⟩) _ _
  have e : (atTable F a).run (A.shadow ()) = (F.run (A.shadow ())).via (tabled a) := by
    simp only [Front.run, atTable, via_bind, via_serve]
  have v (p : Code C T Y Nothing β) : p.via flat = Prod.fst <$> p.serve (fun x (s : Unit) => (·, s) <$> flat x) () := by
    rw [serve_still, Functor.map_map, id_map']
  rw [real_eq, v, ← (((u.serve_left _ _).fmap _).aside _).fixed_eq, ← v, e, aside, aside, Hop.fixed_map, Hop.fixed_map, fixed_flat]
theorem simulated_over (caps : A.Caps m 1 q d h) (sends : Law.Calls (!m ·) (A.tree ()).skel n) (ans : F.Answers m (fun _ => true) 1)
    (a : (x : Q) → R x) : fixed a (simulated mark (F.player A ()) A.start) = fixed (fun _ => ()) (simulated mark ((atTable F a).player A ()) A.start) := by
  have u := (((fronts Unit P Q C T Y α β RP R (fun _ => mark) F A m _ 1 q d h n caps (fun _ => sends) ans).2.2.2.2 Empty Unit β Nothing
    (fun x u => pure (a x, u)) () (fun b _ => pure b) (fun _ => true) 0 fun x _ _ => ⟨pure (a x), trivial, rfl⟩).2 ()).fixed_eq fun _ => ()
  have e : (F.above (RG := Nothing) (fun x (u : Unit) => pure (a x, u)) () fun b _ => pure b).player A () = (atTable F a).player A () := by
    refine tree_abs Prod.fst (fun x ⟨s, ()⟩ => ?_) (fun r ⟨s, ()⟩ => ?_) _ _
    · simp only [Front.above, atTable]
      rw [beside_tabled, Functor.map_map, Functor.map_map]; exact id_map' _
    · simp only [Front.above, atTable]
      rw [beside_tabled, bind_map_left]; exact bind_pure _
  refine .trans ?_ (u.trans (congrArg (fun t => fixed _ (simulated mark t A.start)) e))
  rw [show (fun x (u : Unit) => (pure (a x, u) : Closed _)) = fun x u => (·, u) <$> pure (a x) from rfl, serve_still, bind_map_left, bind_pure]
  exact (Textbook.fixed_via (fun _ => rfl) _).symm

/-! ## Notes -/
/-- Code that may note a plan of extractions. -/
abbrev Noting (C T Y N : Type) (R : Q → Type) := Prog (Call C T Q ⊕ N) (Two (Call.Reply Y R) fun _ => Unit)
def hashes (y : Call C T Q ⊕ N) : Bool := y matches .inl (.hash _)
def extracts (y : Call C T Q ⊕ N) : Bool := y matches .inl (.extract _)
def quiet (p : Code C T Y R γ) : Noting C T Y N R γ := p.via fun x => call (R := Two (Call.Reply Y R) fun _ : N => Unit) (.inl x)
def up (B : Type) : (y : Call C T Q ⊕ N) → Prog (Step C T Q N) (Step.Reply Y B R) (Two (Call.Reply Y R) (fun _ => Unit) y)
  | .inl x => call (R := Step.Reply Y B R) (.call x) | .inr i => call (R := Step.Reply Y B R) (.note i)
/-- A noted plan runs, and its result is dropped, or it does not run. -/
def ran (plan : N → Plan C T B) (soon : Bool) : (y : Call C T Q ⊕ N) → Code C T Y R (Two (Call.Reply Y R) (fun _ => Unit) y)
  | .inl x => call x | .inr i => if soon then (fun _ => ()) <$> (plan i).code else pure ()
theorem quiet_ran (plan : N → Plan C T B) (soon) (p : Code C T Y R γ) : (quiet p).via (ran plan soon) = p := by
  rw [quiet, via_via]; simp only [via_call, ran]; exact via_self p
/-- The served tree, with a second host for layers. -/
def twice (h h₀ : (x : P) → σ → Prog Q R (RP x × σ)) : Tree S P RP α → σ → Tree S Q R α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => twice h h₀ (k b) s
  | .ask x k, s => after (h x s) fun r => twice h h₀ (k r.1) r.2
  | .act m op k, s => .act m op fun o => twice h h₀ (k o) s
  | .layer l f k, s => .layer l (fun x => Prod.fst <$> (f x).serve h₀ s) (twice h h₀ k s)
theorem twice_self (h : (x : P) → σ → Prog Q R (RP x × σ)) (t : Tree S P RP α) (s) : twice h h t s = t.serve h (fun a _ => pure a) s := by
  induction t generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s)
  | ask x k ih => exact congrArg (after (h x s)) (funext fun r => ih r.1 r.2)
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun i => ih i s)
  | layer l f k ih => exact congrArg (Tree.layer l _) (ih s)
variable [Inhabited B] (plan : N → Plan C T B) (H : (x : P) → σ → Noting C T Y N R (RP x × σ))
theorem placed_after (soon) (p : Noting C T Y N R γ) {k : γ → Schedule S C T Y N B R α} {k'} (e : ∀ b M, placed plan soon (k b) M = k' b) (M) :
    placed plan soon (after (p.via (up B)) k) M = after (p.via (ran plan soon)) k' := by
  induction p generalizing M with
  | ret b => exact e b M
  | draw l f ih => exact congrArg (Tree.draw l) (funext fun b => ih b M)
  | ask y f ih =>
    rcases y with x | i
    · exact congrArg (Tree.ask x) (funext fun r => ih r M)
    · cases soon
      · exact ih () M
      · refine .trans (congrArg (after (plan i).code) (funext fun b => ih () _)) ?_
        simp only [Prog.via, ran, if_true, Prog.map_eq, after_bind]; rfl
theorem down_served (f : Prog P RP γ) (s) : down (Prod.fst <$> f.serve (fun x s => (H x s).via (up B)) s) =
    Prod.fst <$> f.serve (fun x s => (H x s).via (ran plan false)) s := by
  rw [Extract.down, via_map, via_serve]
  simp only [via_via]
  congr; funext x s; congr; funext y; cases y <;> rfl
theorem placed_serve (soon) (t : Tree S P RP α) (s M) : placed plan soon (t.serve (fun x s => (H x s).via (up B)) (fun a _ => pure a) s) M =
    twice (fun x s => (H x s).via (ran plan soon)) (fun x s => (H x s).via (ran plan false)) t s := by
  induction t generalizing s M with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b s M)
  | ask x k ih => exact placed_after plan soon _ (fun r M => ih r.1 r.2 M) M
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun i => ih i s M)
  | layer l f k ih => exact congrArg₂ (Tree.layer l) (funext fun x => down_served plan H _ s) (ih s M)
/-- The front whose plans run, or do not run. -/
def noting (s₀ : σ) (soon : Bool) : Front RP α C T Y R α := ⟨σ, s₀, fun x s => (H x s).via (ran plan soon), fun a _ => pure a⟩
variable {H} {o : Q → Bool} (ans : ∀ x s, m x → ∃ f, Slot o 1 f ∧ H x s = (·, s) <$> quiet f)
include ans
theorem answers_noting (s₀ soon) : (noting (α := α) plan H s₀ soon).Answers m o 1 := fun x s hx =>
  let ⟨f, hf, e⟩ := ans x s hx
  ⟨f, hf, by simp only [noting, e, via_map, quiet_ran]⟩
theorem played_twice (host : (x : Q) → τ → PMF (R x × τ)) (t : Tree S P RP α) {q d h} (c : t.Caps m (Law.Plain m · 1) q d h) (s u) :
    played mark host (twice (fun x s => (H x s).via (ran plan true)) (fun x s => (H x s).via (ran plan false)) t s) u =
      played mark host (t.serve (fun x s => (H x s).via (ran plan true)) (fun a _ => pure a) s) u := by
  induction t generalizing q d h s u with
  | ret a => rfl
  | draw p k ih => exact bind_congr_support p fun b hb => ih b (c b hb) s u
  | ask x k ih =>
    rw [twice, Tree.serve, played_after, played_after]
    exact congrArg _ (funext fun r => ih _ (c.2 _) _ _)
  | act j op k ih =>
    obtain ⟨μ, e⟩ := played_act mark host j op u
    rw [twice, Tree.serve, e, e]
    exact congrArg _ (funext fun r => ih _ (c.2 _) _ _)
  | layer l f k ih =>
    have e' : (fun x => Prod.fst <$> (f x).serve (fun x s => (H x s).via (ran plan true)) s) =
        fun x => Prod.fst <$> (f x).serve (fun x s => (H x s).via (ran plan false)) s := funext fun x => by
      obtain ⟨g, e₁, e₂⟩ := Databases.Proof.served_eq (answers_noting (α := α) plan ans s true) (answers_noting (α := α) plan ans s false)
        (s := s) (s' := s) (fun y hy => by obtain ⟨f, -, e⟩ := ans y s hy; simp only [noting, e, via_map, quiet_ran]) (c.1 x)
      exact congrArg _ (e₁.trans e₂.symm)
    obtain ⟨μ, e⟩ := played_layer mark host l (fun x => Prod.fst <$> (f x).serve (fun x s => (H x s).via (ran plan false)) s) u
    rw [twice, Tree.serve, e', e, e]
    exact congrArg _ (funext fun r => ih c.2.2.2 _ _)
/-- Plans whose results are dropped disturb little. -/
theorem noted_root (s₀ : σ) {A : Attacker Unit P RP α} (caps : A.Caps m 1 q d h) {n w h₁ : ℕ} {γ : ℝ}
    (notes : Law.Calls Sum.isRight ((A.tree ()).skel.serve H s₀) n) (reads : Law.Calls hashes ((A.tree ()).skel.serve H s₀) h₁)
    (none : Law.Calls extracts ((A.tree ()).skel.serve H s₀) 0) (short : ∀ i, Law.Plain (fun _ => true) (plan i) w)
    (rare : Rare mark γ) {host : (x : Q) → τ → PMF (R x × τ)} (still : Still o host) (s E) :
    √(chance host s E (real ((noting plan H s₀ false).player A ()) A.start)) ≤
      √(chance host s E (simulated mark ((noting plan H s₀ true).player A ()) A.start)) + 8 * (q + h₁) * √(n * w * γ) := by
  let t : Schedule A.S C T Y N B R α := (A.tree ()).serve (fun x s => (H x s).via (up B)) (fun a _ => pure a) s₀
  have c0 : t.Caps (fun _ => false) (fun f => Slot o 1 (down f)) q d 0 := caps_serve _ (caps.2 ()) (fun f s hf => by
    rw [down_served plan]; exact slot_front (answers_noting (α := α) plan ans s false) hf s) _
  have count {G : Type} {RG : G → Type} {c c' j} (r : (y : Call C T Q ⊕ N) → Prog G RG _) (u : Law.Calls c ((A.tree ()).skel.serve H s₀) j)
      (v : ∀ y, Law.Calls c' (r y) (1 * (c y).toNat)) :
      Law.Calls c' ((A.tree ()).serve (fun x s => (H x s).via r) (fun a _ => pure a) s₀).skel j := by
    rw [skel_served, ← via_serve]
    exact Law.calls_map.2 (by simpa using Hop.calls_via u v)
  have late : placed plan false t (fun _ => Option.none) = (noting plan H s₀ false).player A () := (placed_serve ..).trans (twice_self ..)
  have := (Defer.defers C T Q Y N B α τ R A.S mark plan t A.start o 1 q d n w q h₁ γ host s E caps.1
    (caps_of_skel c0 (count _ notes fun y => by rcases y with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩))
    (whole _ _ _ _ _ _ _ t q d h₁ (caps_of_skel c0 (count _ reads fun y => by rcases y with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)))
    short rare still).2 (by
      beta_reduce; rw [late]
      exact caps_of_skel (caps_serve _ (caps.2 ()) (fun f s hf => slot_front (answers_noting (α := α) plan ans s false) hf s) _)
        (count _ none fun y => by rcases y with (_ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial))
  beta_reduce at this
  rw [late, placed_serve] at this
  have soon := played_twice mark plan ans host (A.tree ()) (caps.2 ()) s₀ (empty A.start, ∅, s)
  have := this.2.1
  rw [add_zero] at this
  exact this.trans_eq (congrArg (fun p => √(Textbook.pr p E) + _) soon)
end Glaze.Game.Quantum.Argument.Measure
