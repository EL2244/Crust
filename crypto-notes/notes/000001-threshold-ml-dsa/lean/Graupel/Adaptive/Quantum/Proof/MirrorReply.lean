import Graupel.Adaptive.Quantum.Proof.Plan
/-! # The answers below the layer front at fixed tables, with oracle calls that keep the state -/
noncomputable section
namespace Graupel.Falls.Mirror.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory Dealt pair plain keyedTools)
open Graupel.Falls.Wide.Steady (Cache gather message serve points serve_message)
variable {E : Evaluator} {Q α β σ : Type} {R : Q → Type}

/-! ## Requests that show no key -/
/-- The request is no oracle call and does not end a corruption. -/
def Mid (x : Wide.Call E) : Prop := ¬ x.isOra ∧ x ≠ .finish
/-- The program draws nothing and makes such requests alone. -/
def Mild : Lower E α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask (.inl x) k => Mid x ∧ ∀ r, Mild (k r)
  | .ask (.inr e) _ => e.elim
theorem mild_bind {p : Lower E α} {f : α → Lower E β} (h : Mild p) (h' : ∀ a, Mild (f a)) : Mild (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw d k ih => exact h.elim
  | ask y k ih => rcases y with x | e; exacts [⟨h.1, fun r => ih r (h.2 r)⟩, e.elim]
theorem mild_map (f : α → β) {p : Lower E α} (h : Mild p) : Mild (f <$> p) := mild_bind h fun _ => trivial
theorem mild_wide (x : Wide.Call E) (h : Mid x := by exact ⟨nofun, nofun⟩) : Mild (wide x) := ⟨h, fun _ => trivial⟩
theorem mild_each : ∀ {n : ℕ} {f : Fin n → Lower E α}, (∀ i, Mild (f i)) → Mild (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => mild_bind (h 0) fun _ => mild_bind (mild_each fun i => h i.succ) fun _ => trivial
theorem mild_forM {ι : Type} {f : ι → Lower E Unit} (h : ∀ x, Mild (f x)) : ∀ l : List ι, Mild (l.forM f)
  | [] => trivial
  | x :: l => mild_bind (p := f x) (h x) fun _ => mild_forM h l
theorem mild_tidy (W : Wide.Content E) : Mild (tidy W) :=
  mild_bind (mild_forM (fun _ => mild_wide _) _) fun _ => mild_forM (fun _ => mild_forM (fun _ => mild_wide _) _) _
theorem mild_thin (P : Setting E) (s : State E) (g r x z) : Mild (thin P s g r x z) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Lower E α} (h : Mild a) (h' : Mild b) : Mild (ite c a b) := by
    split_ifs <;> assumption
  have all {β γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (h : ∀ a v, Mild (f a v)) : Mild (along L f) :=
    mild_each fun a => by cases L a; exacts [trivial, h a _]
  have elim {β γ : Type} {o : Option β} {a : Lower E γ} {f : β → Lower E γ} (h : Mild a) (h' : ∀ b, Mild (f b)) : Mild (o.elim a f) := by
    cases o; exacts [h, h' _]
  unfold thin
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine elim ?_ fun _ => ?_
    | with_reducible exact mild_tidy _
    | with_reducible refine mild_bind ?_ fun _ => ?_
    | with_reducible refine mild_map _ ?_
    | with_reducible refine all fun _ _ => ?_
    | ((with_reducible refine mild_wide _ ?_); exact ⟨nofun, nofun⟩)
    | split
    | exact trivial
/-- Such a request keeps the keys. -/
theorem serve_keys (P : Setting E) (c : Wide.Code R E σ) {x : Wide.Call E} (h : Mid x) (m : Memory E) (s : σ) :
    Leaves (fun r => r.2.1.keys = m.keys) (c.serve P x (m, s)) := by
  have note (m' : Memory E) (B a H μ l') : (c.note m' B a H μ l').keys = m'.keys := congrArg Prod.fst (Wide.view_note ..)
  cases x
  case ora => exact absurd rfl h.1
  case finish => exact absurd rfl h.2
  case bind j t =>
    show (Option.elim _ m _).keys = _
    cases (m.slot j t).bind (·.B)
    · rfl
    · simp only [Option.elim]; split_ifs <;> rfl
  all_goals simp only [Wide.Code.serve]
  all_goals repeat' first
    | exact rfl
    | exact note ..
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split

/-! ## The answers -/
/-- The state below the layer front. -/
abbrev Floor (E : Evaluator) := Memory E × Gate.Record × Cache
section
variable (F : Primitives E) (T N : ℕ) (rel : Bool) (D : Data) (κ : Dealt)
/-- The answer below to one request. -/
def reply : (x : Wide.Call E ⊕ Empty) → Floor E → Two Wide.Call.Reply Nothing x × Floor E
  | .inl x, s => let r := eval D.low ((Wide.Steady.keyed F T N rel).host x (κ, s)); (r.1, r.2.2)
  | .inr e, _ => e.elim
theorem quiet (P : Setting E) : (plain P κ tools).Quiet :=
  Wide.quiet_plain _ _ (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _) (fun _ => noDraw_call _)
    (fun _ _ => noDraw_call _) (fun _ => noDraw_call _)
    (by intro x s; dsimp only [tools]; exact Wide.noDraw_gate (by exact fun _ _ => trivial) (by exact fun _ _ => trivial) x s)
theorem noDraw_gather {c : Wide.Code R E σ} (h : c.Quiet) (m : Memory E) : ∀ l s, NoDraw (gather c m l s)
  | [], _ => trivial
  | _ :: l, _ => noDraw_bind (Wide.noDraw_ite (noDraw_map _ (h.value ..)) trivial) fun _ => noDraw_gather h m l _
theorem noDraw_keyed (x : Wide.Call E) (s) : NoDraw ((Wide.Steady.keyed F T N rel).host x s) := by
  refine noDraw_map _ ?_
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    rename_i z
    refine noDraw_map _ ?_
    rcases z with z | ⟨k, x⟩
    · cases z <;> exact fun _ => trivial
    refine Wide.noDraw_ite ?_ (noDraw_call _)
    rcases x with _ | _ | ⟨i, t, u, x⟩
    · exact noDraw_call _
    · trivial
    · cases u <;> first | exact noDraw_call _ | exact Wide.noDraw_elim (noDraw_call _) fun _ => trivial
  rw [serve_message _ _ _ hx]
  exact noDraw_bind (noDraw_pure _) fun _ => noDraw_bind ((quiet s.1 _).serve _ x _) fun _ => noDraw_bind (noDraw_pure _) fun _ =>
    noDraw_map _ (Wide.noDraw_ite (noDraw_gather (quiet s.1 _) _ _ _) (noDraw_pure _))
end

variable {G : World E} {l : List (HashInput E)} {A : Set (Digest × Attempt)} {m : Memory E} {γ : Gate.Record} {v : Cache}
variable (G) in
/-- The answers below front. -/
abbrev below := reply G.F G.T G.N G.rel G.D G.κ
theorem go_message {x : Wide.Call E} (h : ¬ x.isOra) : below G (.inl x) (m, γ, v) = let r := G.ask m γ x
    (r.1, r.2.1, if x = .finish then eval G.D.low (gather (plain G.P G.κ tools) r.2.1 points (r.2.2, v)) else (r.2.2, v)) := by
  have e : eval G.D.low ((Wide.Steady.keyed G.F G.T G.N G.rel).host x (G.κ, m, γ, v)) = let r := G.ask m γ x
      (r.1, G.κ, r.2.1, if x = .finish then eval G.D.low (gather (plain G.P G.κ tools) r.2.1 points (r.2.2, v)) else (r.2.2, v)) := by
    refine (eval_map ..).trans ?_
    rw [serve_message _ _ _ h, message]
    simp only [eval_bind, eval_map, eval_ite, eval_pure]
    rfl
  exact congrArg (fun r => (r.1, r.2.2)) e
theorem go_mild {p : Lower E α} (h : Mild p) : ∀ {m γ a t}, go G.below p (m, γ) = (a, t) →
    go (below G) p (m, γ, v) = (a, t.1, t.2, v) ∧ t.1.keys = m.keys := by
  induction p with
  | ret a => rintro m γ _ _ ⟨⟩; exact ⟨rfl, rfl⟩
  | draw d k ih => exact h.elim
  | ask y k ih =>
    rcases y with x | e
    swap; · exact e.elim
    intro m γ a t e
    have old : G.below (.inl x) (m, γ) = G.ask m γ x := reply_eq ..
    have new := go_message (G := G) (m := m) (γ := γ) (v := v) h.1.1
    simp only [if_neg h.1.2] at new
    rw [go, old] at e
    obtain ⟨a1, a2⟩ := ih _ (h.2 _) (m := (G.ask m γ x).2.1) (γ := (G.ask m γ x).2.2) e
    refine ⟨by rw [go, new]; exact a1, a2.trans ?_⟩
    exact leaves_fixed G.D.low (serve_keys G.P _ h.1 m γ) _ (by
      rw [fixed_eval _ ((quiet G.κ G.P).serve _ x _)]; exact (PMF.mem_support_pure_iff ..).2 rfl)
variable (G) in
/-- The cache holds the gate values of all pairs with a shown key. -/
def Cached (m : Memory E) (v : Cache) : Prop := ∀ e, (m.keys e.1).isSome → v e = G.D.value e
/-- An oracle call gets the value of the real game's table. -/
theorem go_ora (low : G.Low l A m γ) (c : Cached G m v) (z : Query) : below G (.inl (.ora z)) (m, γ, v) = (G.D.query z, m, γ, v) := by
  rw [← (low.ora z).1]
  refine (congrArg (fun r : z.Ans × Dealt × Floor E => (r.1, r.2.2)) ((eval_map ..).trans (congrArg _ (eval_map ..)))).trans
    (congrArg (·, m, γ, v) ?_)
  rcases z with z | ⟨k, x⟩
  · cases z <;> rfl
  simp only [World.ask, ans, Wide.Code.serve, Wide.Code.oracle, Wide.Steady.Reads.oracle]
  split_ifs with e
  swap; · rfl
  obtain rfl := low.keys _ k e
  rcases x with _ | ⟨i, j, d, t⟩ | ⟨i, t, u, x⟩
  · rfl
  · exact c ((i, j), d, t) (Option.isSome_of_mem e)
  · cases u <;> first | rfl | (simp only [Wide.Code.shown, eval_map]; cases m.owner G.P _ <;> rfl)
theorem ora_run (low : G.Low l A m γ) (c : Cached G m v) {p : Prog Query Query.Ans α} (n : NoDraw p) :
    go (below G) (p.via fun z => wide (.ora z)) (m, γ, v) = (eval G.D.query p, m, γ, v) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact n.elim
  | ask z k ih =>
    refine (go_bind _ (wide (.ora z)) _ _).trans ?_
    rw [show go (below G) (wide (.ora z)) (m, γ, v) = _ from go_ora low c z]
    exact ih _ (n _)
/-- The gate values of pairs with a shown key may all be read. -/
theorem gather_run (ap : Apart G.F l) (f : m.falling = none) (t : World.Tidy m) : ∀ (L : List Gate.Edge) {γ v}, G.Low l A m γ →
    let r := eval G.D.low (gather (plain G.P G.κ tools) m L (γ, v))
    G.Low l A m r.1 ∧ ∀ e, (m.keys e.1).isSome → e ∈ L ∨ v e = G.D.value e → r.2 e = G.D.value e
  | [], _, _, low => ⟨low, fun _ _ u => u.resolve_left nofun⟩
  | e :: L, γ, v, low => by
    rw [gather, eval_bind, eval_ite]
    split_ifs with s
    · obtain ⟨a, b⟩ := gather_run ap f t L (v := update v e (G.D.value e)) (low.show ap f t ((low.good.seals.keys _ s).imp id .inl))
      refine ⟨a, fun e' s' u => b e' s' ?_⟩
      by_cases q : e' = e
      · exact .inr (q ▸ update_self ..)
      · rw [update_of_ne q]; exact u.imp_left fun u => (List.mem_cons.1 u).resolve_left q
    · obtain ⟨a, b⟩ := gather_run ap f t L (v := v) low
      exact ⟨a, fun e' s' u => b e' s' (u.imp_left fun u => (List.mem_cons.1 u).resolve_left fun q => s (by rw [← q]; exact s'))⟩
theorem mem_points (e : Gate.Edge) : e ∈ points := by
  have all {ι : Type} [Fintype ι] (i : ι) : i ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ i)
  unfold points; exact all e
end Graupel.Falls.Mirror.Steady
