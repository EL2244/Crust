import SeedEngine.Setup.Proof.Promise
/-! # Controls for the set-up: variants of the code, and tools

A *variant* is the code of honest parties with one rule dropped. An environment *wins* against a variant if its event is sure
there and never comes in the ideal world, whatever simulator stands over the ideal step, on a setting that meets the premise
of the theorem and on which the bound is under one half. -/
noncomputable section
namespace SeedEngine.Setup.Witness
open Finset Classical Common Common.Hop Setting Proof
open Function hiding eval
open SeedEngine.Keyed (fetch)
open scoped ENNReal
variable {G : Setting} {L O α β : Type}

variable (G) in
/-- Code for the honest parties. -/
abbrev Parties (L : Type) := (c : G.Call L) → G.State L → G.Code L (c.Ans × G.State L)

/-- The real world with other code for the honest parties. -/
def realWith (V : Parties G (G.Link O)) : Env (G.Call (G.Link O)) Call.Ans :=
  (Env.random fun y : G.Keyed O => unif y.Ans).served (fun c s => (V c s).via hashed) fun _ => .unused

theorem realWith_honest : realWith honest = G.real O := rfl

/-- The claim of the theorem for a variant. -/
def RealizesWith (V : (G : Setting) → (L : Type) → Parties G L) : Prop :=
  ∀ (G : Setting), G.Ok → ∀ (O : Type) [Fintype O] (α : Type) (A : Prog (G.Call (G.Link O)) Call.Ans α),
    statDist ((realWith (V G _)).law A) ((G.ideal O).law A) ≤ bound A

/-- For the true code it is the claim of the theorem. -/
theorem realizesWith_honest : RealizesWith (fun _ _ => honest) ↔ Realizes := Iff.rfl

/-- The environment `A` wins against the code `V`. -/
structure Wins (V : Parties G (G.Link O)) (A : Prog (G.Call (G.Link O)) Call.Ans Prop) : Prop where
  setting : G.Ok
  small : bound A < 1 / 2
  real : (realWith V).law A True = 1
  ideal : ∀ S : G.Simulator (G.Step (G.Link O)) Step.Ans, (idealWith Step.opens S).law A True = 0

/-- A win shows that the theorem fails for the variant. -/
theorem Wins.not_realizes [Fintype O] {V : (G : Setting) → (L : Type) → Parties G L} {A : Prog (G.Call (G.Link O)) Call.Ans Prop}
    (h : Wins (V G _) A) : ¬ RealizesWith V := fun k => by
  have c := abs_apply_sub_le ((realWith (V G _)).law A) ((G.ideal O).law A) True
  rw [h.real, Setting.ideal, h.ideal] at c
  have := (c.trans (k G h.setting O _ A)).trans_lt h.small
  norm_num at this

/-! ## The variants -/

/-- **No echo test.** A run stores on any MACs. -/
def noEcho (G : Setting) (L : Type) : Parties G L
  | .inl (.finish m macs), s =>
    match s m with
    | .echoed r => pure (True, update s m (.stored r))
    | _ => honest (.inl (.finish m macs)) s
  | c, s => honest c s

/-- **No test of the own salt.** A run takes a list whatever salt stands at its place. -/
def noSalt (G : Setting) (L : Type) : Parties G L
  | .inl (.name m salts), s =>
    match s m with
    | .salted i τ _ => honest (.inl (.name m salts)) (update s m (.salted i τ (salts i)))
    | _ => honest (.inl (.name m salts)) s
  | c, s => honest c s

/-- An echo names the lesser party first, whoever sends it. -/
def unordered : (y : L × G.Plain) → G.Code L y.2.Ans
  | (a, x, p, .inl (.echo j l k)) => .ask (a, x, p, .inl (.echo (min j l) (max j l) k)) .ret
  | y => call y

/-- **No order of the ends.** The label of an echo does not tell sender from receiver. -/
def noOrder (G : Setting) (L : Type) : Parties G L := fun c s => (honest c s).via unordered

/-! ## Runs on a fixed table of answers -/
section Fixed
variable {Z Z' Q σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

theorem fixed_bind (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p.bind k) = (fixed g p).bind fun a => fixed g (k a) := by
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_via (g : (z : Z) → V z) {k : (z : Z') → Prog Z V (V' z)} (hk : ∀ z, NoDraw (k z)) (p : Prog Z' V' α) :
    fixed g (p.via k) = fixed (fun z => eval g (k z)) p := by
  induction p with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.via, fixed, ih]
  | ask c f ih => rw [Prog.via, fixed_bind, fixed_eval g (hk c), PMF.pure_bind, ih]; rfl
theorem fixed_serve (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw μ f ih => simp only [Prog.serve, fixed, lawWith, ih]
  | ask c f ih => simp only [Prog.serve, fixed_bind, lawWith, ih]
/-- Each result over a random function is a result on any function that fits the last table. -/
theorem mem_fixed (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) p T).support) {g}
    (hg : Fits g r.2) : r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => obtain rfl := mem_lawWith_pure.1 hr; simp [fixed]
  | draw μ f ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b h⟩
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have gx : g x = y.1 := hg _ _ (run_grows ν _ _ r hb x y.1 (by rw [(mem_ro ν hy).1, update_self]))
    rw [fixed, gx]; exact ih y.1 hb

/-- Each run ends with a result and a state that meet `P`. -/
def Runs (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (s : σ) (P : α → σ → Prop) : Prop :=
  ∀ r ∈ (lawWith h p s).support, P r.1 r.2
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ}
theorem runs_pure {a : α} {P} (k : P a s) : Runs h (pure a) s P := fun _ hr => by rw [mem_lawWith_pure.1 hr]; exact k
theorem runs_bind {p : Prog Q R α} {f : α → Prog Q R β} {P P'} (a : Runs h p s P') (b : ∀ x t, P' x t → Runs h (f x) t P) :
    Runs h (p >>= f) s P := fun r hr => let ⟨x, hx, k⟩ := mem_lawWith_seq.1 hr; b _ _ (a x hx) r k
theorem runs_ask {x : Q} {k : R x → Prog Q R α} {P} (b : ∀ r ∈ (h x s).support, Runs h (k r.1) r.2 P) : Runs h (.ask x k) s P :=
  fun r hr => let ⟨y, hy, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; b y hy r e
theorem runs_sure {x : Q} {k : R x → Prog Q R α} {P a t} (e : h x s = .pure (a, t)) (b : Runs h (k a) t P) :
    Runs h (.ask x k) s P := runs_ask fun r hr => by rw [e, PMF.mem_support_pure_iff] at hr; rw [hr]; exact b
theorem Runs.mono {p : Prog Q R α} {P P' : α → σ → Prop} (a : Runs h p s P) (i : ∀ x t, P x t → P' x t) : Runs h p s P' :=
  fun r hr => i _ _ (a r hr)
end Fixed

/-- The code on the answers `g`. -/
def answers (V : Parties G L) (g : Fn G L) : (c : G.Call L) → G.State L → PMF (c.Ans × G.State L) := fun c s => fixed g (V c s)

theorem on_move {g : Fn G L} {c s r} (hr : r ∈ (answers honest g c s).support) : ∃ W, Move g s c r.1 r.2 W := by
  rcases honest_move s c with ⟨m, i, τ, rfl, a, b, d⟩ | ⟨n, k⟩
  · rw [answers, honest_start a b d] at hr
    obtain ⟨x, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [(PMF.mem_support_pure_iff _ _).1 hx]
    exact ⟨_, .start m i τ x a b d⟩
  · rw [answers, fixed_eval g n, PMF.mem_support_pure_iff] at hr
    rw [hr]; exact ⟨_, k g⟩
theorem pure_of_mem {p : PMF α} {a : α} (h : ∀ b ∈ p.support, b = a) : p = .pure a := by
  refine ext_mean fun φ => ?_
  rw [mean_pure, mean_congr p (g' := fun _ => φ a) fun b hb => by rw [h b hb], mean_const]

section Steps
variable {g : Fn G L} {s : G.State L} {m : G.Id}
theorem on_start {i τ} (e : s m = .unused) (a : i ∉ G.corrupt) (b : i ∈ G.holders τ) :
    ∀ r ∈ (answers honest g (.inl (.start m i τ)) s).support, ∃ a, r = (some a, update s m (.salted i τ a)) := by
  rintro ⟨x, t⟩ hr
  obtain ⟨W, k⟩ := on_move hr
  cases k with
  | idle _ n => exact (n ⟨e, a, b⟩).elim
  | start => exact ⟨_, rfl⟩
theorem on_name {salts i τ} (e : s m = .salted i τ (salts i)) : answers honest g (.inl (.name m salts)) s =
    .pure (some ⟨i, τ, G.hashName (naming τ salts)⟩, update s m (.named i (naming τ salts))) := pure_of_mem <| by
  rintro ⟨x, t⟩ hr
  obtain ⟨W, k⟩ := on_move hr
  cases k with
  | idle _ n => exact (n ⟨_, _, e⟩).elim
  | name _ _ _ _ d => rw [e] at d; cases d; rfl
theorem on_deal {links i x} (e : s m = .named i x) : answers honest g (.inl (.deal m links)) s =
    .pure (some (padded g (derived g ⟨i, x, links, 0⟩)), update s m (.dealt (derived g ⟨i, x, links, 0⟩))) := pure_of_mem <| by
  rintro ⟨x, t⟩ hr
  obtain ⟨W, k⟩ := on_move hr
  cases k with
  | idle _ n => exact (n ⟨_, _, e⟩).elim
  | deal _ _ _ _ _ d d' => rw [e] at d; cases d; subst d'; rfl
theorem on_echo {got u} (e : s m = .dealt u) : answers honest g (.inl (.echo m got)) s =
    .pure (some (tags g (taken g u got)), update s m (.echoed (taken g u got))) := pure_of_mem <| by
  rintro ⟨x, t⟩ hr
  obtain ⟨W, k⟩ := on_move hr
  cases k with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | echo _ _ _ _ d d' => rw [e] at d; cases d; subst d'; rfl
theorem on_finish {macs r} (e : s m = .echoed r) (p : Passes g r macs) : answers honest g (.inl (.finish m macs)) s =
    .pure (True, update s m (.stored r)) := pure_of_mem <| by
  rintro ⟨x, t⟩ hr
  obtain ⟨W, k⟩ := on_move hr
  cases k with
  | idle _ n => exact (n ⟨_, e⟩).elim
  | finish _ _ _ d => rw [e] at d; cases d; exact Prod.ext (eq_true p) (congrArg (update s m) (if_pos p))
theorem on_result {r} (e : s m = .stored r) : answers honest g (.inr (.result m)) s = .pure (some r.result, s) := by
  simp only [answers, honest, looks, e]; rfl
end Steps

/-- Toward a corrupt end the answers are those of the link. -/
def Respects (g : Fn G (G.Link O)) : Prop := ∀ y, ¬ Quiet y.2.2.1 → g y = y.1.2 y.2.label

/-- The answers that links give, on a function of origin, pair and label. -/
def byLabel (g : (y : G.Keyed O) → y.Ans) : Fn G (G.Link O) := fun y => eval g (hashed y)
theorem respects_byLabel (g : (y : G.Keyed O) → y.Ans) : Respects (byLabel g) := fun y h => by
  unfold byLabel hashed reach; rw [if_neg h]; rfl
theorem noDraw_hashed (y : G.Link O × G.Plain) : NoDraw (hashed y) := noDraw_ite (noDraw_call _) trivial

theorem fixed_real (V : Parties G (G.Link O)) (A : Prog (G.Call (G.Link O)) Call.Ans α) (g : (y : G.Keyed O) → y.Ans) :
    fixed g (A.serve (fun c s => (V c s).via hashed) fun _ => .unused) = lawWith (answers V (byLabel g)) A fun _ => .unused := by
  rw [fixed_serve]; simp only [fixed_via g noDraw_hashed]; rfl
theorem law_real (V : Parties G (G.Link O)) (A : Prog (G.Call (G.Link O)) Call.Ans Prop) : (realWith V).law A True =
    mean (lawWith (ro fun y : G.Keyed O => unif y.Ans) (A.serve (fun c s => (V c s).via hashed) fun _ => .unused) fun _ => none)
      fun r => ind r.1.1 := by
  rw [realWith, ← Env.law_serve, Env.law_true]
  simp only [Env.random, mean_pure, mean_lawWith_map]; rfl

/-- An event that comes on all answers is sure. -/
theorem sure {V : Parties G (G.Link O)} {A : Prog (G.Call (G.Link O)) Call.Ans Prop}
    (h : ∀ g, Respects g → Runs (answers V g) A (fun _ => .unused) fun a _ => a) : (realWith V).law A True = 1 := by
  rw [law_real]
  refine (mean_congr _ fun r hr => ind_pos ?_).trans (mean_const _ 1)
  obtain ⟨g, hg⟩ := exists_fits r.2
  have := mem_fixed _ _ hr hg
  rw [fixed_real] at this
  exact h _ (respects_byLabel g) _ this

/-- A finder whose inputs never collide prints no collision. -/
theorem finds_zero {Z : Type} [Nonempty Z] {h : Z → G.Dg} {W : G.State (G.Link O) → Set (Z × Z)} {A : Prog (G.Call (G.Link O)) Call.Ans α}
    (k : ∀ g, Runs (answers honest g) A (fun _ => .unused) fun _ s => ¬ Collide h (W s)) : finds h W A = 0 := by
  rw [finds, collision, Env.pr_eq_mean, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm (mean_le _ fun e _ => le_of_eq ((mean_ind_eq_zero _ _).2 fun r hr => ?_)) zero_le)
  simp only [bind_map_left, pure_bind, mem_lawWith_seq, mem_lawWith_pure] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  rw [onTable, lawWith_serve, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have e := lawWith_abs (h := under Env.closed.answer (fetch fun y : O × G.Plain => unif y.2.Ans)) Prod.fst
    (h' := ro fun y : O × G.Plain => unif y.2.Ans) (fun z u => by
      simp only [under, lawWith_fetch, PMF.map_comp]; exact PMF.map_id _) ((play A).via plain) (fun _ => none, e)
  have m : (y.1, y.2.1) ∈ (lawWith (ro fun y : O × G.Plain => unif y.2.Ans) ((play A).via plain) fun _ => none).support :=
    e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy, rfl⟩
  obtain ⟨g, hg⟩ := exists_fits y.2.1
  have := mem_fixed _ _ m hg
  have nd (y : G.Link O × G.Plain) : NoDraw (plain y) := noDraw_ite (noDraw_call _) trivial
  rw [fixed_via g nd, Setting.play, fixed_serve] at this
  have n := k _ _ this
  have q : clash h (W y.1.2) = (Classical.arbitrary Z, Classical.arbitrary Z) := dif_neg n
  exact fun c => c.1 (by rw [q])

/-- All names that runs form read the salts `a`. -/
def OneList (a : G.H → G.Dg) (s : G.State L) : Prop := ∀ m i x, (s m).input = some (i, x) → x = naming x.1 a

theorem oneList {g : Fn G L} (a : G.H → G.Dg) {A : Prog (G.Call L) Call.Ans α}
    (hA : A.Calls (fun c => decide (∃ m b, c = .inl (.name m b) ∧ b ≠ a)) 0) {s : G.State L} (hs : OneList a s) :
    Runs (answers honest g) A s fun _ => OneList a := fun r hr => by
  obtain ⟨_, h⟩ := lawWith_inv_calls (Inv := fun n (u : G.State L) => n = 0 ∧ OneList a u) (fun c u n b i r hr => by
    obtain ⟨rfl, i⟩ := i
    refine ⟨by simp, fun m j x e => ?_⟩
    obtain ⟨y, t⟩ := r
    obtain ⟨W, k⟩ := on_move hr
    dsimp only at k e
    cases k with
    | idle | result | read => exact i m j x e
    | start n | name n | deal n _ _ _ _ d d' | echo n _ _ _ d d' | finish n _ _ d =>
      by_cases c : m = n
      · subst c
        rw [update_self] at e
        first
          | (simp [Run.input] at e; done)
          | (cases e; simp at b; rw [b]; rfl)
          | (subst d'; exact i m j x (by rw [d]; exact e))
          | (exact i m j x (by rw [d]; split_ifs at e <;> exact e))
      · rw [update_of_ne c] at e; exact i m j x e) hA.law ⟨rfl, hs⟩ r hr
  exact h.2

/-! ## The ideal world under any simulator -/
section Ideal
open Promise
variable {B : Type} {RB : B → Type} (opens : B → Option (G.Id × G.H × G.Terms)) (S : G.Simulator B RB)

theorem never {A : Prog (B ⊕ G.Look) (Two RB Look.Ans) Prop}
    (h : ∀ s, ∀ r ∈ (lawWith host (A.serve (front opens S) s) (first G)).support, ¬ r.1.1) : (idealWith opens S).law A True = 0 := by
  rw [Env.law_true]
  simp only [idealWith, func, Env.served, Env.random, mean_bind, mean_map, mean_pure]
  refine le_antisymm (mean_le _ fun s _ => le_of_eq ?_) zero_le
  exact (mean_lawWith_serve host (front opens S) A s (first G) fun r => ind r.1.1).symm.trans ((mean_ind_eq_zero _ _).2 (h s))

/-- A look at a result. -/
abbrev result (m : G.Id) : Prog (B ⊕ G.Look) (Two RB Look.Ans) (Option G.Result) := .ask (.inr (.result m)) .ret
theorem mem_result {m : G.Id} {s : S.σ} {u r} (h : r ∈ (lawWith host ((result m).serve (front opens S) s) u).support) :
    (r.1.1, r.2) ∈ (lawWith host (look (.result m)) u).support := by
  obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 (show r ∈ (lawWith host ((·, s) <$> look (.result m)) u).support from h)
  exact hx

/-- Two results under one name hold different bytes of a key. -/
def Differ (a b : Option G.Result) : Prop := ∃ x ∈ a, ∃ y ∈ b, x.name = y.name ∧ ∃ U, ∃ k ∈ x.keys U, ∃ k' ∈ y.keys U, k ≠ k'
/-- After `p`, two results are read and compared. -/
def compare (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) Unit) (m m' : G.Id) : Prog (B ⊕ G.Look) (Two RB Look.Ans) Prop := do
  p
  let a ← result m
  let b ← result m'
  pure (Differ a b)

theorem never_differ (p m m') : (idealWith opens S).law (compare p m m') True = 0 := never opens S fun s r h => by
  have I := run_inv _ inv_first _ h
  simp only [compare, serve_seq, serve_pure] at h
  obtain ⟨x, -, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  have l := run_le _ _ _ h
  obtain ⟨w, hw, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  rintro ⟨a, ha, b, hb, e, U, k, hk, k', hk', n⟩
  exact n ((((holds_of_result (mem_result opens S hy) a ha).mono l).agree I (holds_of_result (mem_result opens S hw) b hb) e).2.2 U k hk k' hk')

/-- After `p`, the run has stored on the terms. -/
def storesOn (p : Prog (B ⊕ G.Look) (Two RB Look.Ans) Unit) (m : G.Id) (τ : G.Terms) : Prog (B ⊕ G.Look) (Two RB Look.Ans) Prop := do
  p
  let a ← result m
  pure (∃ x ∈ a, x.terms = τ)

theorem never_alone {j τ} (hj : j ∈ G.holders τ) (hc : j ∉ G.corrupt) {p : Prog (B ⊕ G.Look) (Two RB Look.Ans) Unit}
    (hp : p.Calls (fun c => decide (∃ b m, c = .inl b ∧ opens b = some (m, j, τ))) 0) (m) :
    (idealWith opens S).law (storesOn p m τ) True = 0 := never opens S fun s r h => by
  have I := run_inv _ inv_first _ h
  simp only [storesOn, serve_seq, serve_pure] at h
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 h
  obtain ⟨y, hy, h⟩ := mem_lawWith_seq.1 h
  cases mem_lawWith_pure.1 h
  have c : (p.serve (front opens S) s).Calls (fun c => decide (∃ m, c = .inl (.start m j τ))) (1 * 0) :=
    Prog.Calls.serve (k := 1) (fun c t => by
      rcases c with b | c
      · have v (t) : ((S.act b t).via fun a => (.ask (.inr a) .ret : G.Uses Unit)).Calls
            (fun c => decide (∃ m, c = .inl (.start m j τ))) (0 * 0) :=
          Prog.Calls.via (k := 0) (o := fun _ => false) (fun a => by simp [Prog.Calls]) (Prog.Calls.none _ 0)
        simp only [front]
        split
        · rename_i m i τ' e
          refine ⟨?_, fun _ => (v t).mono (by simp)⟩
          by_cases k : i = j ∧ τ' = τ
          · simp [e, k.1, k.2]
          · simp [k]
        · exact (v t).mono (by simp)
      · exact ⟨by simp, fun _ => trivial⟩) hp s
  have n := unopened _ c (s := first G) (fun _ h => nomatch h) _ hx
  rintro ⟨a, ha, e⟩
  replace hy := mem_result opens S hy
  obtain ⟨_, _, _, k, -⟩ := holds_of_result hy a ha
  rw [kept_iff] at k
  obtain ⟨m', k'⟩ := I.all m _ _ k.2.2.2 k.1 j (e ▸ hj) hc
  rw [lawWith_look] at hy
  have q : y.2.1 = x.2.1 := (mem_host hy).1
  exact n m' (q ▸ e ▸ k')
end Ideal

end SeedEngine.Setup.Witness
