import WiderHalves.Gate.Witness.Statement
import WiderHalves.Gate.Proof.Counts
/-! # The ideal signer behind the gate: an honest run and the controls -/
noncomputable section
namespace WiderHalves.Gate.Witness
open Classical Finset Function Common
open scoped ENNReal
variable {α : Type} {G : Approvers} (ρ : Rules) (k : Link ideal G → Key)

theorem ideal_claim : Ideal := by
  refine ⟨fun _ _ _ _ _ _ _ => id, fun _ _ _ _ _ _ le h => ⟨h.1, fun m => h.2 (le m)⟩, fun B => ?_⟩
  rw [Signer.chance, pr_random, odds, (mean_ind_eq_zero _ _).2, ENNReal.toReal_zero]
  let I (g : ideal.Config) := (∀ y ∈ g.state, (0, y) ∈ g.approved) ∧ 1 ∈ g.fallen ∧ ∀ w ∈ g.waiting, w.1 = 0 ∧ ∀ y ∈ w.2.2, y = w.2.1
  change Post _ ((B ()).serve ideal.answer (ideal.first []) >>= _) _ fun a _ => ¬ a
  refine Post.bind (P := fun (r : _ × ideal.Config) _ => I r.2) (lawWith_serve_inv (Inv := fun g _ => I g) (fun x g T h => ?_) _ (by simp [I, Signer.first]))
    fun r T h => .map (.pure fun c => c.2 (h.1 _ c.1))
  change Post _ _ _ fun (r : _ × ideal.Config) _ => I r.2
  rcases x with z | x | ⟨a, r⟩ | b | a
  · exact .map fun _ _ => h
  · exact x.elim
  · rw [Signer.answer]; split_ifs with c
    · refine .pure ⟨h.1, h.2.1, fun w m => ?_⟩
      cases m
      refine ⟨?_, fun _ m => by cases m; rfl⟩
      exact (by decide : ∀ a : Fin 2, a ≠ 1 → a = 0) a fun e => c.2 (e ▸ h.2.1)
    · exact .pure h
  · obtain ⟨s, w, ap, fa⟩ := g
    rcases w with _ | ⟨a, r, y⟩
    · exact .pure h
    obtain ⟨e, h₃⟩ : a = 0 ∧ ∀ y' ∈ y, y' = r := h.2.2 _ rfl
    subst e
    refine .pure ⟨fun z m => ?_, h.2.1, nofun⟩
    rcases hy : y.filter fun _ => b with _ | y'
    · simp only [hy] at m ⊢; exact h.1 z m
    · obtain rfl : y' = r := h₃ y' (Option.filter_eq_some_iff.1 hy).1
      simp only [hy, Option.isSome_some, if_true] at m ⊢
      exact (List.mem_cons.1 m).elim (fun e => e ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (h.1 z m)
  · simp only [Signer.answer, false_and, if_false]; exact .pure h

theorem unchanged : Unchanged := fun G α goal A => by
  have e (pk : PK) : answerBy (G := G) ⟨true, true, true⟩ pk = answer pk := funext fun x => funext fun w => by
    rcases x with z | x | ⟨i, x, sid⟩ | ⟨a, r, S, t⟩ | a | i <;> try rfl
    simp only [answerBy, answer, forall_const]
    refine congrArg _ (funext fun y => congrArg₂ _ rfl (funext fun v => ?_))
    rw [show decide (y.isSome ∧ (true → #S = G.T) ∧ ∀ i ∈ S, v i) = decide (y.isSome ∧ #S = G.T ∧ ∀ i ∈ S, v i) by simp]
  simp only [chanceBy, e]; rfl

/-- The table gives u as the input of the tag under these rules. -/
def EvBy (T : Table ideal G) (y : Msg × Dig) (e : Link ideal G) (u : Input) : Prop := ∃ mu d, Mu ⟨0, 0, 0⟩ T y.1 mu ∧
  T (.inr (if ρ.mu then mu else [], if ρ.sid then y.2 else 0, e)) = some d ∧ u = (e.2.val + 1, d)
/-- The state of Π stays and the table grows. -/
def Still (s t : St ideal G) : Prop := t.1 = s.1 ∧ Grown s.2.2 t.2.2
theorem Still.trans {s t u : St ideal G} (a : Still s t) (b : Still t u) : Still s u := ⟨b.1.trans a.1, a.2.trans b.2⟩
theorem mu_by (x : Msg) (s : St ideal G) : Post (mid bare k) (muOf ⟨0, 0, 0⟩ x) s fun mu t => Still s t ∧ Mu ⟨0, 0, 0⟩ t.2.2 x mu :=
  (post_mu bare k ⟨[], [], []⟩ x s).mono fun _ _ h => ⟨⟨h.1.1, h.1.2.1.1⟩, h.2⟩
theorem input_by {y : Msg × Dig} {mu} (e) {s : St ideal G} (h : Mu ⟨0, 0, 0⟩ s.2.2 y.1 mu) :
    Post (mid bare k) (inputBy ρ mu y.2 e) s fun u t => Still s t ∧ EvBy ρ t.2.2 y e u :=
  .map ((mid_hash bare k _ s.1 s.2.1 s.2.2).mono fun d _ ⟨a, _, c, e⟩ => ⟨⟨a, c⟩, mu, d, h.grow c, e, rfl⟩)
variable {ρ} in
theorem EvBy.grow {T T' : Table ideal G} {y e u} (h : EvBy ρ T y e u) (l : Grown T T') : EvBy ρ T' y e u :=
  let ⟨mu, d, a, b, c⟩ := h; ⟨mu, d, a.grow l, l _ _ b, c⟩
variable {ρ} in
theorem EvBy.same {T : Table ideal G} {y y' e u u'} (h : EvBy ρ T y e u) (h' : EvBy ρ T y' e u') (a : ρ.mu → y.1 = y'.1)
    (b : ρ.sid → y.2 = y'.2) : u = u' := by
  obtain ⟨mu, d, ⟨o, o₁, a₁, a₂, rfl⟩, f, rfl⟩ := h
  obtain ⟨mu', d', ⟨o', o₂, b₁, b₂, rfl⟩, f', rfl⟩ := h'
  obtain rfl : o = o' := Option.some.inj (a₁.symm.trans b₁)
  have e₁ : (if ρ.mu then take 64 o₁ else []) = if ρ.mu then take 64 o₂ else [] := by
    split_ifs with c
    · rw [a c] at a₂; rw [Option.some.inj (a₂.symm.trans b₂)]
    · rfl
  have e₂ : (if ρ.sid then y.2 else 0) = if ρ.sid then y'.2 else 0 := by split_ifs with c; exacts [b c, rfl]
  rw [e₁, e₂] at f
  rw [Option.some.inj (f.symm.trans f')]
/-- What a request does, from the verdicts on its tags. -/
theorem request_by (S : Finset (Fin G.N)) (t) (y : Msg × Dig) (w : Log ideal G) (s : St ideal G) (hs : s.1 = ideal.first []) (hS : ρ.size → #S = G.T)
    {U : Fin G.N → Bool → Prop} (ht : ∀ i ∈ S, ∀ T u, Grown s.2.2 T → EvBy ρ T y (0, i) u → U i (decide (G.F (k (0, i)) u = t i))) :
    Post (mid bare k) (answerBy ρ ⟨0, 0, 0⟩ (.request 0 y S t) w) s fun r u => r.2.tagged = w.tagged ∧ r.2.fallen = w.fallen ∧
      ∃ v : Fin G.N → Bool, (∀ i ∈ S, U i (v i)) ∧ u.1.state = if ∀ i ∈ S, v i then [y] else [] := by
  refine (mid_signer bare k (.ask 0 y) s.1 s.2.1 s.2.2 (W := fun o => o.1 = some y ∧ o.2.waiting = some (0, y, some y) ∧ o.2.state = []) ?_).bind
    fun o s₁ ⟨⟨a₁, a₂, a₅⟩, _, g₁⟩ => Post.bind (P := fun (v : Fin G.N → Bool) u => (∀ i ∈ S, U i (v i)) ∧ u.1 = s₁.1) ?_ fun v s₂ ⟨a₃, a₄⟩ =>
      .map ((mid_signer bare k (.decide _) s₂.1 s₂.2.1 s₂.2.2 (W := fun o => o.2.state = if ∀ i ∈ S, v i then [y] else []) ?_).mono
        fun _ _ h => ⟨rfl, rfl, v, a₃, h.1⟩)
  · rw [hs, Signer.answer, if_pos (by simp [Signer.first])]; exact ⟨rfl, rfl, rfl⟩
  · obtain rfl : o = some y := a₁
    rw [Option.elim, if_pos hS]
    refine (mu_by k y.1 s₁).bind fun mu s₂ ⟨l, m⟩ => ((Post.each (Le := Still) (U := fun i (v : Bool) _ => i ∈ S → U i v) (fun _ => ⟨rfl, .refl _⟩)
      Still.trans (fun _ _ _ _ h _ => h) fun i s₃ l' => ?_).mono fun v u h => ⟨h.2, (l.trans h.1).1⟩)
    split_ifs with c
    swap
    · exact .pure ⟨⟨rfl, .refl _⟩, fun m => (c m).elim⟩
    refine (input_by ρ k (0, i) (m.grow l'.2)).bind fun u s₄ ⟨l'', ev⟩ => (mid_test bare k _ _ _ s₄.1 s₄.2.1 s₄.2.2).mono
      fun v s₅ ⟨hv, h⟩ => ⟨?_, fun _ => hv ▸ ht i c _ u (g₁.trans ((l.trans l').trans l'').2) ev⟩
    rcases h with rfl | ⟨_, rfl⟩ <;> exact l''
  · obtain rfl : o = some y := a₁
    rw [Signer.answer, a₄, a₂, a₅]
    by_cases c : ∀ i ∈ S, v i
    · rw [decide_eq_true (show (some y).isSome ∧ _ ∧ _ from ⟨rfl, hS, c⟩), if_pos c]; exact rfl
    · rw [decide_eq_false fun h => c h.2.2, if_neg c]; exact rfl
/-- A request whose tags are the right ones is released. -/
theorem request_true (S : Finset (Fin G.N)) (t) (y : Msg × Dig) (w : Log ideal G) (s : St ideal G) (hs : s.1 = ideal.first []) (hS : ρ.size → #S = G.T)
    (ht : ∀ i ∈ S, ∀ T u, Grown s.2.2 T → EvBy ρ T y (0, i) u → G.F (k (0, i)) u = t i) :
    Post (mid bare k) (answerBy ρ ⟨0, 0, 0⟩ (.request 0 y S t) w) s fun r u => y ∈ u.1.state ∧ r.2.tagged = w.tagged ∧ r.2.fallen = w.fallen :=
  (request_by ρ k S t y w s hs hS (U := fun _ b => b) fun i m T u g e => decide_eq_true (ht i m T u g e)).mono
    fun _ _ ⟨a, b, v, c, d⟩ => ⟨by rw [d, if_pos c]; exact List.mem_cons_self, a, b⟩
/-- What holds in each run of the adversary behind the gate holds in the game. -/
theorem post_game {goal : ideal.Goal α} {A : Adversary ideal G α} {E : α → List (Msg × Dig) → Set ideal.Session → Prop} {U : Prop → Prop}
    (hg : ∀ a s l, goal () a s l = pure (E a s)) (h : ∀ i b T, (∀ a j, (a, j) ∈ known ideal G → i.2 a j = some (k (a, j))) →
      Post (mid bare k) ((A i).serve (answerBy ρ ⟨0, 0, 0⟩) ⟨[], [], G.corrupt.toList⟩) (ideal.first [], b, T)
        fun r u => U (E r.1 u.1.state r.2.backed)) : Post (ro (laws ideal G bare)) (Prog.serve (trueHost G.F k) (do
      let (pub, s) ← up ideal.setup
      let ((o, w), g) ← (do
        let k ← each _ fun a => each _ fun i => if (a, i) ∈ known ideal G then some <$> call (Ask.tags (.shown (a, i))) else pure none
        (A (pub, k)).serve (answerBy ρ (ideal.pk pub)) ⟨[], [], G.corrupt.toList⟩ : Acts ideal G _).serve servers (ideal.first s)
      (· w.backed) <$> up (goal pub o g.state g.fallen)) ⟨[], [], []⟩) (fun _ => none) fun r _ => U r.1 := by
  refine Post.serve (U := fun a _ => U a.1) (Post.bind (P := fun y _ => y = ((), [])) (.pure rfl) fun y u e => e ▸
    Post.bind (P := fun r _ => U (E r.1.1 r.2.state r.1.2.backed)) (.serve (Post.bind
      (P := fun (v : Fin 2 → Fin G.N → Option Key) u => u.1 = ideal.first [] ∧ ∀ a j, (a, j) ∈ known ideal G → v a j = some (k (a, j))) ?_
      fun i ⟨_, u⟩ ⟨e, e'⟩ => by cases e; exact h _ u.1 u.2 e')) fun ⟨⟨o, w⟩, g⟩ u e => by dsimp only; rw [hg]; exact .pure e)
  refine (Post.each (Le := fun s t : St ideal G => t.1 = s.1)
    (U := fun a (v : Fin G.N → Option Key) _ => ∀ j, (a, j) ∈ known ideal G → v j = some (k (a, j))) (fun _ => rfl) (fun a b => b.trans a)
    (fun _ _ _ _ h _ => h) fun a t _ => (Post.each (Le := fun s t : St ideal G => t.1 = s.1)
      (U := fun j (v : Option Key) _ => (a, j) ∈ known ideal G → v = some (k (a, j))) (fun _ => rfl) (fun a b => b.trans a)
      (fun _ _ _ _ h _ => h) fun i t' _ => ?_).mono fun _ _ l => ⟨l.1, l.2⟩).mono fun _ _ l => ⟨l.1, l.2⟩
  split_ifs with c
  exacts [.map ((mid_shown bare k _ t'.1 t'.2.1 t'.2.2).mono fun _ _ h => ⟨h.2 ▸ rfl, fun _ => congrArg some h.1⟩), .pure ⟨rfl, fun m => (c m).elim⟩]
theorem sure {goal : ideal.Goal α} {A : Adversary ideal G α} {E : α → List (Msg × Dig) → Set ideal.Session → Prop}
    (hg : ∀ a s l, goal () a s l = pure (E a s)) (h : ∀ k i b T, (∀ a j, (a, j) ∈ known ideal G → i.2 a j = some (k (a, j))) →
      Post (mid bare k) ((A i).serve (answerBy ρ ⟨0, 0, 0⟩) ⟨[], [], G.corrupt.toList⟩) (ideal.first [], b, T)
        fun r u => E r.1 u.1.state r.2.backed) : chanceBy ρ goal A = 1 := by
  rw [chanceBy, world_eq, pr_random, odds_keyed, ← ENNReal.toReal_one]
  refine congrArg _ ((mean_congr _ fun k _ => ?_).trans (mean_const ..))
  rw [odds, mean_lawWith_map]
  exact (mean_congr _ fun r hr => ind_pos (post_game ρ k (U := id) hg (h k) r hr)).trans (mean_const ..)
theorem replay_by (S : Finset (Fin G.N)) (y₀ y₁ : Msg × Dig) (hS : ρ.size → #S = G.T) (a : ρ.mu → y₀.1 = y₁.1) (b : ρ.sid → y₀.2 = y₁.2) (i c T) :
    Post (mid bare k) ((replay S y₀ y₁ i).serve (answerBy ρ ⟨0, 0, 0⟩) ⟨[], [], G.corrupt.toList⟩) (ideal.first [], c, T) fun r u =>
      r.1 = y₁ ∧ y₁ ∈ u.1.state ∧ (∀ z ∈ r.2.tagged, z.1 ∈ S ∧ z.2 = y₀) ∧ r.2.fallen = G.corrupt.toList := by
  refine .serve ((Post.each (Le := fun s t : Log ideal G × St ideal G => Still s.2 t.2 ∧ t.1.fallen = s.1.fallen ∧
      ∀ z ∈ t.1.tagged, z ∈ s.1.tagged ∨ z.1 ∈ S ∧ z.2 = y₀)
    (U := fun i v t => i ∈ S → ∃ u, EvBy ρ t.2.2.2 y₀ (0, i) u ∧ v = G.F (k (0, i)) u) (fun _ => ⟨⟨rfl, .refl _⟩, rfl, fun _ => .inl⟩)
    (fun a b => ⟨a.1.trans b.1, b.2.1.trans a.2.1, fun z m => (b.2.2 z m).elim (a.2.2 z) .inr⟩)
    (fun i v t t' h l m => let ⟨u, e, f⟩ := h m; ⟨u, e.grow l.1.2, f⟩) fun i s _ => ?_).bind fun t s ⟨l, h⟩ =>
      Post.bind (.under (request_true ρ k S t y₁ s.1 s.2 l.1.1 hS fun i m T u g e => ?_) : Post _ _ (s.1, s.2) fun _ u =>
        y₁ ∈ u.2.1.state ∧ u.1.tagged = s.1.tagged ∧ u.1.fallen = s.1.fallen)
      fun _ u ⟨e₁, e₂, e₃⟩ => .pure ⟨rfl, e₁, fun z m => (l.2.2 z (e₂ ▸ m)).resolve_left nofun, e₃.trans l.2.1⟩)
  · split_ifs with mS
    swap
    · exact .pure ⟨⟨⟨rfl, .refl _⟩, rfl, fun _ => .inl⟩, fun h => (mS h).elim⟩
    refine .map (.under (s := s.1) (t := s.2) ((mu_by k y₀.1 s.2).bind fun mu s₁ ⟨l, e⟩ => .map ((Post.each (Le := Still)
      (U := fun a v t => ∃ u, EvBy ρ t.2.2 y₀ (a, i) u ∧ v = G.F (k (a, i)) u) (fun _ => ⟨rfl, .refl _⟩) Still.trans
      (fun _ _ _ _ ⟨u, e, f⟩ l => ⟨u, e.grow l.2, f⟩) fun a s₂ l' => ?_).mono fun v s₃ h =>
        ⟨⟨l.trans h.1, rfl, fun z m => (List.mem_cons.1 m).elim (fun e => .inr (by rw [e]; exact ⟨mS, rfl⟩)) .inl⟩, fun _ => h.2 0⟩)))
    exact (input_by ρ k (a, i) (e.grow l'.2)).bind fun u s₃ ⟨l'', ev⟩ => (mid_give bare k _ _ s₃.1 s₃.2.1 s₃.2.2).mono
      fun v s₄ ⟨hv, h⟩ => h ▸ ⟨l'', u, ev, hv⟩
  · obtain ⟨u', e', f⟩ := h i m
    rw [f, (e'.grow g).same e a b]
theorem blind_by (S : Finset (Fin G.N)) (y : Msg × Dig) (hS : ρ.size → #S = G.T) (hF : G.F = 0) (i c T) :
    Post (mid bare k) ((blind S y i).serve (answerBy ρ ⟨0, 0, 0⟩) ⟨[], [], G.corrupt.toList⟩) (ideal.first [], c, T) fun r u =>
      r.1 = y ∧ y ∈ u.1.state ∧ r.2.tagged = [] ∧ r.2.fallen = G.corrupt.toList :=
  .serve (Post.bind (.under (request_true ρ k S 0 y _ _ rfl hS fun i m _ _ _ _ => by rw [hF]; rfl) : Post _ _ (_, _) fun _ u =>
    y ∈ u.2.1.state ∧ u.1.tagged = [] ∧ u.1.fallen = G.corrupt.toList) fun _ _ h => .pure ⟨rfl, h⟩)
theorem forge_by (S : Finset (Fin G.N)) (y : Msg × Dig) (hS : #S = G.T) (κ : Fin G.N → Key) (hk : ∀ j ∈ S, κ j = k (0, j))
    (s : Log ideal G × St ideal G) (hs : s.2.1 = ideal.first []) :
    Post (under (mid bare k) (answerBy ⟨true, true, true⟩ ⟨0, 0, 0⟩)) (forge S y κ) s fun r u => r = y ∧ y ∈ u.2.1.state := by
  refine Post.bind (P := fun mu (u : Log ideal G × St ideal G) => u.2.1 = ideal.first [] ∧ Mu ⟨0, 0, 0⟩ u.2.2.2 y.1 mu)
    (Post.bind (P := fun o (u : Log ideal G × St ideal G) => u.2.1 = ideal.first [] ∧ u.2.2.2 (.inl (.inl (PK.encode ⟨0, 0, 0⟩))) = some o)
      (.under (s := s.1) (t := s.2) (.map ((mid_oracle bare k _ s.2.1 s.2.2.1 s.2.2.2).mono fun _ _ h => ⟨h.1.trans hs, h.2.2.2⟩)))
      fun o s ⟨a₁, a₂⟩ => Post.bind (P := fun o' (u : Log ideal G × St ideal G) => u.2.1 = ideal.first [] ∧ Mu ⟨0, 0, 0⟩ u.2.2.2 y.1 (take 64 o'))
        (.under (s := s.1) (t := s.2) (.map ((mid_oracle bare k _ s.2.1 s.2.2.1 s.2.2.2).mono
          fun o' _ h => ⟨h.1.trans a₁, o, o', h.2.2.1 _ _ a₂, h.2.2.2, rfl⟩))) fun _ _ h => .pure h)
    fun mu s' ⟨b₁, b₂⟩ => (Post.each (Le := fun s t : Log ideal G × St ideal G => Still s.2 t.2)
      (U := fun j v t => ∃ u, EvBy ⟨true, true, true⟩ t.2.2.2 y (0, j) u ∧ v = G.F (κ j) u) (fun _ => ⟨rfl, .refl _⟩)
      (fun a b => a.trans b) (fun j v t t' ⟨u, e, f⟩ l => ⟨u, e.grow l.2, f⟩) fun j t l => ?_).bind fun t s ⟨l, h⟩ =>
      Post.bind (.under (request_true ⟨true, true, true⟩ k S t y s.1 s.2 (l.1.trans b₁) (fun _ => hS) fun j m T u g e => ?_) :
        Post _ _ (s.1, s.2) fun _ u => y ∈ u.2.1.state ∧ u.1.tagged = s.1.tagged ∧ u.1.fallen = s.1.fallen)
      fun _ u ⟨e₁, _, _⟩ => .pure ⟨rfl, e₁⟩
  · exact .map (.under (s := t.1) (t := t.2) (.map ((mid_hash bare k _ t.2.1 t.2.2.1 t.2.2.2).mono fun d _ h =>
      ⟨⟨h.1, h.2.2.1⟩, _, ⟨_, d, (b₂.grow l.2).grow h.2.2.1, h.2.2.2, rfl⟩, rfl⟩)))
  · obtain ⟨u', e', f⟩ := h j
    rw [f, (e'.grow g).same e (fun _ => rfl) (fun _ => rfl), hk j m]
theorem honest : Honest := fun G S y hS => by
  rw [← unchanged]
  exact sure _ (fun _ _ _ => rfl) fun k i b T _ => (replay_by _ k S y y (fun _ => hS) (fun _ => rfl) (fun _ => rfl) i b T).mono
    fun _ _ h => h.1 ▸ h.2.1
theorem threshold : Threshold := fun G S y hS => by
  rw [← unchanged, ← unchanged, ← unchanged]
  refine ⟨fun hc => sure _ (fun _ _ _ => rfl) fun k i b T hk => .serve ((forge_by k S y hS _ (fun j m => ?_) _ rfl).mono
    fun _ _ h => h.1 ▸ h.2), fun hl => sure _ (fun _ _ _ => rfl) fun k i b T _ => .serve ((Post.each
      (Le := fun s t : Log ideal G × St ideal G => t.2.1 = s.2.1) (U := fun j (v : Key) _ => j ∈ S → v = k (0, j)) (fun _ => rfl)
      (fun a b => b.trans a) (fun _ _ _ _ h _ => h) fun j s _ => ?_).bind fun κ s h => (forge_by k S y hS κ h.2 s h.1).mono
        fun _ _ h => h.1 ▸ h.2), fun hT hF => ?_⟩
  · rw [hk 0 j (by simp [known, hc m])]; rfl
  · split_ifs with c
    swap
    · exact .pure ⟨rfl, fun m => (c m).elim⟩
    refine .map (.under (s := s.1) (t := s.2) ?_)
    rw [answerBy, answer, if_pos hl]
    · exact .map ((Post.each (Le := fun s t : St ideal G => t.1 = s.1) (U := fun a v _ => v = k (a, j)) (fun _ => rfl) (fun a b => b.trans a)
        (fun _ _ _ _ e _ => e) fun a t _ => (mid_shown bare k (a, j) t.1 t.2.1 t.2.2).mono fun _ _ e => ⟨e.2 ▸ rfl, e.1⟩).mono
          fun v _ e => ⟨e.1, fun _ => e.2 0⟩)
    all_goals nofun
  obtain ⟨i₀, hi⟩ := card_pos.1 (hS ▸ hT : 0 < #S)
  rw [chanceBy, world_eq, pr_random, odds_keyed]
  refine (ENNReal.toReal_mono (by simp) (le_trans (mean_mono _ (g' := fun k => ind (k (0, i₀) = 0)) fun k _ => ?_)
    (le_trans (le_of_eq ?_) (key_rare 0)))).trans (by simp)
  · by_cases b : k (0, i₀) = 0
    · rw [ind_pos b]; exact mean_ind_le_one ..
    rw [ind_neg b, odds, mean_lawWith_map, (mean_ind_eq_zero _ _).2]
    refine post_game _ k (U := Not) (E := fun y s _ => y ∈ s) (fun _ _ _ => rfl) fun i c T _ => .serve (Post.bind (.under
      ((request_by _ k S 0 y _ _ rfl (fun _ => hS) (U := fun i v => i = i₀ → v = false) fun i _ _ u _ _ e => decide_eq_false
        (by rw [hF, e]; exact b)).mono fun _ _ ⟨_, _, v, a, d⟩ => d.trans (if_neg fun h => by simpa [h i₀ hi] using a i₀ hi rfl)) :
          Post _ _ (_, _) fun _ u => u.2.1.state = []) fun _ _ h => .pure (by rw [h]; exact List.not_mem_nil))
  · simpa only [update_self, mean_const] using mean_unif_update (ι := Link ideal G) (0, i₀) fun k => ind (k (0, i₀) = 0)
theorem not_backed {w : Log ideal G} {S : Finset (Fin G.N)} (h : #(S ∪ G.corrupt) < G.T) {y} (a : ∀ z ∈ w.tagged, z.2 = y → z.1 ∈ S)
    (b : w.fallen = G.corrupt.toList) : (0, y) ∉ w.backed := fun m => by
  refine absurd (m.2.trans (card_le_card fun j hj => ?_)) (not_le.2 h)
  rcases (mem_filter.1 hj).2 with c | c
  · rw [b] at c; exact mem_union_right _ (mem_toList.1 c)
  · exact mem_union_left _ (a _ c rfl)
theorem controls : Controls := fun G hc S x x' s s' => by
  have hc' : #(∅ ∪ G.corrupt) < G.T := by rwa [empty_union]
  refine ⟨fun hS => ⟨fun hF => ?_, fun ne => ?_, fun ne => ?_⟩, fun h => ?_⟩
  · rw [← unchanged]
    exact sure _ (fun _ _ _ => rfl) fun k i b T _ => (blind_by _ k S _ (fun _ => hS) hF i b T).mono fun _ _ h =>
      h.1 ▸ ⟨h.2.1, not_backed hc' (h.2.2.1 ▸ nofun) h.2.2.2⟩
  · exact sure _ (fun _ _ _ => rfl) fun k i b T _ => (replay_by ⟨false, true, true⟩ k S (x, s) (x', s) (fun _ => hS) nofun (fun _ => rfl) i b T).mono
      fun _ _ h => h.1 ▸ ⟨h.2.1, not_backed hc' (fun z m e => (ne (congrArg Prod.fst ((h.2.2.1 z m).2.symm.trans e))).elim) h.2.2.2⟩
  · exact sure _ (fun _ _ _ => rfl) fun k i b T _ => (replay_by ⟨true, false, true⟩ k S (x, s) (x, s') (fun _ => hS) (fun _ => rfl) nofun i b T).mono
      fun _ _ h => h.1 ▸ ⟨h.2.1, not_backed hc' (fun z m e => (ne (congrArg Prod.snd ((h.2.2.1 z m).2.symm.trans e))).elim) h.2.2.2⟩
  · exact sure _ (fun _ _ _ => rfl) fun k i b T _ => (replay_by ⟨true, true, false⟩ k S (x, s) (x, s) nofun (fun _ => rfl) (fun _ => rfl) i b T).mono
      fun _ _ g => g.1 ▸ ⟨g.2.1, not_backed h (fun z m _ => (g.2.2.1 z m).1) g.2.2.2⟩
end WiderHalves.Gate.Witness
