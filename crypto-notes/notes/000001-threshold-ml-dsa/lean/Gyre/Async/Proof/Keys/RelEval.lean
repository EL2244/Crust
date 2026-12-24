import Gyre.Async.Proof.Keys.Run
open Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Coupling.Tell
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω : Ω I} {m : Rec L} {g : ISt}

def _root_.Gyre.Async.Coupling.ISt.put (g : ISt) (κ i : ℕ) (z : Attempt × ℕ) : ISt :=
  { g with attempts := Function.update g.attempts κ (Function.update (g.attempts κ) i z) }
theorem _root_.Gyre.Async.Coupling.ISt.put_put (g : ISt) (κ i : ℕ) (z z' : Attempt × ℕ) : (g.put κ i z).put κ i z' = g.put κ i z' := by
  simp [ISt.put]
theorem _root_.Gyre.Async.Coupling.ISt.put_self (g : ISt) (κ i : ℕ) (z : Attempt × ℕ) : (g.put κ i z).attempts κ i = z := by simp [ISt.put]
theorem _root_.Gyre.Async.Coupling.ISt.put_ne (g : ISt) {κ i κ' i' : ℕ} (z : Attempt × ℕ) (h : i' ≠ i) : (g.put κ i z).attempts κ' i' = g.attempts κ' i' := by
  by_cases e : κ' = κ
  · subst e; simp [ISt.put, Function.update_of_ne h]
  · simp [ISt.put, Function.update_of_ne e]
theorem plain_steps (κ i : ℕ) : ∀ n, Plain (steps κ i n)
  | 0 => trivial
  | n + 1 => plain_bind (eval_call _) fun _ => plain_bind (plain_steps κ i n) fun _ => trivial
theorem evalQ_steps (κ i : ℕ) (d : List (List Fq)) : ∀ n (g : ISt), evalQ (plain E ω) d (steps κ i n) g =
      ((stepsOn ω.H (ω.t κ i) n (g.attempts κ i)).1, g.put κ i (stepsOn ω.H (ω.t κ i) n (g.attempts κ i)).2)
  | 0, g => by simp [steps, stepsOn, ISt.put]; rfl
  | n + 1, g => by
    show evalQ (plain E ω) d (Coin.Prog.bind (steps κ i n) fun vs => Coin.Prog.ret ((nextOn ω.H (ω.t κ i) (g.attempts κ i).1 (g.attempts κ i).2).1 :: vs))
      (g.put κ i (nextOn ω.H (ω.t κ i) (g.attempts κ i).1 (g.attempts κ i).2).2) = _
    rw [evalQ_bind _ (plain_steps κ i n) _ _ [], evalQ_steps κ i [] n, ISt.put_put, ISt.put_self, evalQ_ret]
    rfl

attribute [local irreducible] steps stepsOn

def joinStep (κ i : ℕ) (m : Rec L) : Game.Sim (Rec L) :=
  if m.pre i = [] then (steps κ i 28).bind fun v => .ret { m with pre := Function.update m.pre i v } else .ret m
theorem plain_joinStep (κ i : ℕ) (m : Rec L) : Plain (joinStep κ i m) := by
  unfold joinStep
  split
  · exact plain_bind (plain_steps κ i 28) fun _ => trivial
  · trivial
theorem plain_fold {α γ Qu : Type} {Re : Qu → Type} {f : α → γ → Coin.Prog Qu Re α} (hf : ∀ a x, Plain (f a x)) :
    ∀ (l : List γ) (a : α), Plain (l.foldlM f a)
  | [], _ => trivial
  | x :: l, a => by
    rw [List.foldlM_cons, bind_eq]
    exact plain_bind (hf a x) fun a' => plain_fold hf l a'
theorem joins_eval (κ : ℕ) (num : ℕ → ℕ) (d : Rec L) : ∀ (l : List ℕ) (m : Rec L) (g : ISt), ∃ pre atts,
    evalQ (plain E ω) d (l.foldlM (fun m r => joinStep κ (num r) m) m) g = ({ m with pre }, { g with attempts := atts }) ∧
    ∀ i, if m.pre i = [] ∧ i ∈ l.map num then pre i = (stepsOn ω.H (ω.t κ i) 28 (g.attempts κ i)).1 ∧
        atts κ i = (stepsOn ω.H (ω.t κ i) 28 (g.attempts κ i)).2
      else pre i = m.pre i ∧ ∀ κ', atts κ' i = g.attempts κ' i
  | [], m, g => ⟨m.pre, g.attempts, rfl, fun i => by simp⟩
  | x :: l, m, g => by
    rw [List.foldlM_cons, bind_eq, evalQ_bind _ (plain_joinStep _ _ m) _ _ d]
    unfold joinStep
    by_cases h0 : m.pre (num x) = []
    · rw [if_pos h0, evalQ_bind _ (plain_steps _ _ 28) _ _ [], evalQ_steps, evalQ_ret]
      obtain ⟨pre, atts, e, h⟩ := joins_eval κ num d l
        { m with pre := Function.update m.pre (num x) (stepsOn ω.H (ω.t κ (num x)) 28 (g.attempts κ (num x))).1 }
        (g.put κ (num x) (stepsOn ω.H (ω.t κ (num x)) 28 (g.attempts κ (num x))).2)
      refine ⟨pre, atts, e, fun i => ?_⟩
      have hi := h i
      by_cases ei : i = num x
      · subst ei
        have hne : (stepsOn ω.H (ω.t κ (num x)) 28 (g.attempts κ (num x))).1 ≠ [] := fun e => by
          have := stepsOn_length ω.H (ω.t κ (num x)) 28 (g.attempts κ (num x))
          rw [e] at this
          cases this
        rw [if_neg (by simp [hne])] at hi
        rw [if_pos ⟨h0, by simp⟩]
        exact ⟨hi.1.trans (Function.update_self ..), (hi.2 κ).trans (g.put_self ..)⟩
      · simp only [Function.update_of_ne ei, g.put_ne _ ei] at hi
        simpa only [List.map_cons, List.mem_cons, ei, false_or] using hi
    · rw [if_neg h0, evalQ_ret]
      obtain ⟨pre, atts, e, h⟩ := joins_eval κ num d l m g
      refine ⟨pre, atts, e, fun i => ?_⟩
      have hi := h i
      by_cases ei : i = num x
      · subst ei
        rw [if_neg fun k => h0 k.1] at hi ⊢
        exact hi
      · simpa only [List.map_cons, List.mem_cons, ei, false_or] using hi

def finStep (κ i : ℕ) (msg : Bytes) (mu : List Fq) (m : Rec L) : Game.Sim (Rec L) :=
  (Coin.call (Ask.message κ i msg) : Game.Sim (List Fq)).bind fun e => (steps κ i 3).bind fun w =>
    .ret { m with fin := Function.update m.fin i (e :: w ++ [mu]), sent := m.sent + 1 }
theorem plain_finStep (κ i : ℕ) (msg : Bytes) (mu : List Fq) (m : Rec L) : Plain (finStep κ i msg mu m) :=
  plain_bind (eval_call _) fun _ => plain_bind (plain_steps κ i 3) fun _ => trivial
theorem finStep_eval {κ i : ℕ} {rd : Ready Fq} (hκ : κ ∈ g.order)
    (hg : g.attempts κ i = (preOf ω.H (keyOf E ω κ) (ω.t κ i)).2)
    (hr : (preOf ω.H (keyOf E ω κ) (ω.t κ i)).2.1 = .ret (some rd)) (msg : Bytes) (mu : List Fq) (d : Rec L) :
    ∃ z, evalQ (plain E ω) d (finStep κ i msg mu m) g =
      ({ m with fin := Function.update m.fin i (finOf ω.H (keyOf E ω κ) (ω.β κ).s1 (ω.t κ i) msg ++ [mu])
                sent := m.sent + 1 },
        { g.put κ i z with msgs := Function.update g.msgs κ (msg :: g.msgs κ) }) := by
  set v := finOf ω.H (keyOf E ω κ) (ω.β κ).s1 (ω.t κ i) msg with hv
  have hf : v = (nextOn ω.H (ω.t κ i) (finish (keyOf E ω κ).A (keyOf E ω κ).t (ω.β κ).s1 rd (muOf ω.H (keyOf E ω κ) msg)) (g.attempts κ i).2).1 ::
      (stepsOn ω.H (ω.t κ i) 3 (nextOn ω.H (ω.t κ i) (finish (keyOf E ω κ).A (keyOf E ω κ).t (ω.β κ).s1 rd
        (muOf ω.H (keyOf E ω κ) msg)) (g.attempts κ i).2).2).1 := by
    rw [hv, finOf_ret hr, ← hg]
    exact stepsOn_succ _ 3 _
  have hm : plain E ω (.message κ i msg) g = ((nextOn ω.H (ω.t κ i) (finish (keyOf E ω κ).A (keyOf E ω κ).t (ω.β κ).s1 rd
      (muOf ω.H (keyOf E ω κ) msg)) (g.attempts κ i).2).1,
      { g.put κ i (nextOn ω.H (ω.t κ i) (finish (keyOf E ω κ).A (keyOf E ω κ).t (ω.β κ).s1 rd
        (muOf ω.H (keyOf E ω κ) msg)) (g.attempts κ i).2).2 with msgs := Function.update g.msgs κ (msg :: g.msgs κ) }) := by
    have : (g.attempts κ i).1 = .ret (some rd) := by rw [hg, hr]
    simp only [plain, this, if_pos hκ]
    rfl
  generalize nextOn ω.H (ω.t κ i) (finish (keyOf E ω κ).A (keyOf E ω κ).t (ω.β κ).s1 rd
    (muOf ω.H (keyOf E ω κ) msg)) (g.attempts κ i).2 = y at hf hm
  unfold finStep
  have hc : evalQ (plain E ω) ([] : List Fq) (Coin.call (Ask.message κ i msg) : Game.Sim (List Fq)) g = _ := hm
  rw [evalQ_bind _ (eval_call _) _ _ [], hc, evalQ_bind _ (plain_steps κ i 3) _ _ [], evalQ_steps]
  have e1 : ({ g.put κ i y.2 with msgs := Function.update g.msgs κ (msg :: g.msgs κ) } : ISt).attempts κ i = y.2 := g.put_self ..
  dsimp only
  rw [e1, ← hf, evalQ_ret]
  refine ⟨(stepsOn ω.H (ω.t κ i) 3 y.2).2, ?_⟩
  simp only [ISt.put, Function.update_self, Function.update_idem]

def comStep (s : Sd L) (N : ℕ) (κ : ℕ) (l : ℕ × ℕ → Fq) (x : ℕ × ℕ → Vec 5 Fq) (m : Rec L) (z : ℕ × ℕ) : Game.Sim (Rec L) :=
  if m.com s z = none ∧ m.made < N then (Coin.call (Ask.commit κ z.2 (l z) (x z)) : Game.Sim (Vec 6 Fq)).bind fun w =>
    .ret { m with com := Function.update m.com s (Function.update (m.com s) z w), made := m.made + 1 } else .ret m
theorem plain_comStep (s : Sd L) (N κ l x) (m : Rec L) (z) : Plain (comStep s N κ l x m z) := by
  unfold comStep
  split
  · exact plain_bind (eval_call _) fun _ => trivial
  · trivial
theorem coms_old (s : Sd L) (N κ l x) (d : Rec L) : ∀ (zs : List (ℕ × ℕ)), (∀ z ∈ zs, (m.com s z).isSome) →
    evalQ (plain E ω) d (zs.foldlM (comStep s N κ l x) m) g = (m, g)
  | [], _ => rfl
  | z :: zs, h => by
    rw [List.foldlM_cons, bind_eq, comStep, if_neg fun k => by simpa [k.1] using h z List.mem_cons_self]
    exact coms_old s N κ l x d zs fun y hy => h y (List.mem_cons_of_mem _ hy)
theorem coms_new (s : Sd L) (N κ l x) (d : Rec L) : ∀ (zs : List (ℕ × ℕ)) (m : Rec L) (g : ISt), zs.Nodup →
    (∀ z ∈ zs, m.com s z = none) → m.made + zs.length ≤ N → ∃ com,
    evalQ (plain E ω) d (zs.foldlM (comStep s N κ l x) m) g =
      ({ m with com, made := m.made + zs.length }, { g with count := g.count + zs.length }) ∧
    (∀ s' z, s' ≠ s ∨ z ∉ zs → com s' z = m.com s' z) ∧
    ∀ n z, zs[n]? = some z → com s z = some (plain E ω (.commit κ z.2 (l z) (x z)) { g with count := g.count + n }).1
  | [], m, g, _, _, _ => ⟨m.com, rfl, fun _ _ _ => rfl, fun _ _ e => nomatch e⟩
  | z :: zs, m, g, hn, h, hl => by
    rw [List.foldlM_cons, bind_eq, evalQ_bind _ (plain_comStep ..) _ _ d, comStep,
      if_pos ⟨h z List.mem_cons_self, by simp at hl; omega⟩, evalQ_bind _ (eval_call _) _ _ 0, evalQ_call, evalQ_ret]
    have hz := (List.nodup_cons.1 hn).1
    obtain ⟨com, e, h1, h2⟩ := coms_new s N κ l x d zs
      { m with com := Function.update m.com s (Function.update (m.com s) z (plain E ω (.commit κ z.2 (l z) (x z)) g).1)
               made := m.made + 1 } { g with count := g.count + 1 } (List.nodup_cons.1 hn).2
      (fun y hy => by
        have : y ≠ z := fun e => hz (e ▸ hy)
        simpa [Function.update_of_ne this] using h y (List.mem_cons_of_mem _ hy))
      (by simp at hl ⊢; omega)
    refine ⟨com, e.trans (by simp [Nat.add_assoc, Nat.add_comm 1]), fun s' y hy => ?_, fun n y hy => ?_⟩
    · rw [h1 s' y (hy.imp id fun k j => k (List.mem_cons_of_mem _ j))]
      by_cases es : s' = s
      · subst es
        have : y ≠ z := by rintro rfl; simp at hy
        simp [Function.update_of_ne this]
      · simp [Function.update_of_ne es]
    · cases n with
      | zero =>
        cases hy
        rw [h1 s z (.inr hz)]
        simp
      | succ n =>
        rw [h2 n y hy]
        simp only [Nat.add_assoc, Nat.add_comm 1]

def keyStep (κ : ℕ) (m : Rec L) : Game.Sim (Rec L) :=
  (Coin.call (Ask.omega κ) : Game.Sim Omega).bind fun w => (Coin.call (Ask.tee κ) : Game.Sim (Vec 6 Fq)).bind fun t =>
    .ret { m with ω := Function.update m.ω κ w, t := Function.update m.t κ t, keys := κ :: m.keys }
theorem plain_keyStep (κ : ℕ) (m : Rec L) : Plain (keyStep κ m) :=
  plain_bind (eval_call _) fun _ => plain_bind (eval_call _) fun _ => trivial
theorem keyStep_eval {κ : ℕ} (h : κ ∉ g.order) (d : Rec L) : evalQ (plain E ω) d (keyStep κ m) g =
    ({ m with ω := Function.update m.ω κ (ω.β κ).ω, t := Function.update m.t κ (keyOf E ω κ).t, keys := κ :: m.keys },
      { g with order := g.order ++ [κ], attempts := Function.update g.attempts κ fun _ => (prepare (keyOf E ω κ).A, 0)
               msgs := Function.update g.msgs κ [] }) := by
  unfold keyStep
  rw [evalQ_bind _ (eval_call _) _ _ 0, evalQ_call, evalQ_bind _ (eval_call _) _ _ 0, evalQ_call, evalQ_ret]
  simp [plain, h]
end Gyre.Async.Coupling.Tell
