import Graupel.Outside.Proof.TrueRun
/-! Untrue bytes need a collision or a false voucher -/
noncomputable section
namespace Graupel.Outside.Truth
open Classical Finset Function Common Common.Threshold Common.Hop Form
open scoped ENNReal
variable {Λ : Form} {D : Finset Member} {C : Finset Party} {α : Type}

instance : (z : Oracle ⊕ G) → Countable (Ans z)
  | .inl z => by cases z <;> infer_instance
  | .inr z => by cases z <;> infer_instance
theorem keyGen_loaded (g : (z : Oracle) → z.Ans) : ∀ κ ∈ (fixed g keyGen).support, eval g (load κ.table.toPublished) = κ.table := by
  intro κ h
  have s {β γ : Type} (l : PMF β) (f : β → Prog Oracle Oracle.Ans γ) : fixed g (sample l >>= f) = l.bind fun a => fixed g (f a) := rfl
  have c {γ : Type} (z : Oracle) (f : z.Ans → Prog Oracle Oracle.Ans γ) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  simp only [keyGen, s, c, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := h
  rfl
theorem deal_facts {E : Evaluator} (F : Primitives E) (T N : ℕ) (g : (z : Oracle) → z.Ans) :
    ∀ d ∈ (fixed g (deal F T N)).support, eval g (load d.1.toPublished) = d.1 ∧ ∀ i, (d.2 i).secrets.id = i ∧
      (d.2 i).secrets.table = d.1 ∧ (d.2 i).secrets.handle = F.hash (.sharing d.1.toPublished T N) ∧
      (d.2 i).run = (fun _ => .idle) ∧ (d.2 i).batch = fun _ => none := by
  intro d h
  have s {β γ : Type} (l : PMF β) (f : β → Prog Oracle Oracle.Ans γ) : fixed g (sample l >>= f) = l.bind fun a => fixed g (f a) := rfl
  rw [deal, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨κ, hκ, h⟩ := h
  simp only [s, fixed_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, -, _, -, rfl⟩ := h
  exact ⟨keyGen_loaded g κ hκ, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
variable (D C) in
def start (k : Λ.W.Dealt) (d : Table × (Party → Graupel.State Λ.E)) : Inner Λ D × Λ.W.Book :=
  ((⟨d.1, C.toList.map .corrupt⟩, fun i => State.first Λ k.1 (d.2 i), []), [], [])
variable (C) in
def given (k : Λ.W.Dealt) (d : Table × (Party → Graupel.State Λ.E)) : Table × (Party → Option Λ.State) :=
  (d.1, fun i => if i ∈ C then some (State.first Λ k.1 (d.2 i)) else none)
variable (C) in
/-- The game with the book. -/
def whole (A : Λ.Adversary D) : Prog (Oracle ⊕ G) Ans (Λ.W.Dealt × Forgery types × Inner Λ D × Λ.W.Book) :=
  (Λ.W.deal.via fun z => call (R := Ans) (Sum.inr z)) >>= fun k =>
    ((deal (Λ.named k.1) Λ.T Λ.N).via fun z => call (R := Ans) (Sum.inl z)) >>= fun d =>
      (k, ·) <$> (A (given C k d)).serve (joint Λ D C k) (start D C k d)
theorem forged_eq (A : Λ.Adversary D) : Λ.W.forged D C (Λ.toVouchers D C A) =
    (Env.random dist).Pr ((fun y => y.2.2.2.False D C) <$> whole C A) := by
  unfold Vouchers.forged Env.Pr
  rw [Env.law_random, Env.law_random]
  refine congrArg (fun l : PMF Prop => (l True).toReal) ?_
  simp only [toVouchers, serve_aside, bind_pure_comp, aside_map]
  rw [aside_bind, lazy_aside_swap G.dist Oracle.dist dist (fun _ => rfl) fun _ => rfl]
  refine congrArg (lazy dist · _) ?_
  rw [Common.via_bind, via_via, whole, _root_.map_bind]
  refine congrArg₂ bind (congrArg (Prog.via · _) (funext fun _ => via_call _ _)) (funext fun k => ?_)
  rw [Common.via_map, Common.via_serve, serve_seq]
  refine (congrArg (fun p => _ <$> (p >>= _)) (below_ora k _ _)).trans ?_
  rw [bind_map_left, _root_.map_bind, _root_.map_bind]
  refine congrArg (bind _) (funext fun d => ?_)
  rw [serve_map, serve_serve_pair]
  simp only [Functor.map_map]
  rfl
theorem inv_start {g : (z : Oracle ⊕ G) → Ans z} {k : Λ.W.Dealt} {d} (h : d ∈ (fixed (left g) (deal (Λ.named k.1) Λ.T Λ.N)).support) :
    Inv C g k (fun i => (d.2 i).secrets) (start D C k d) := by
  have facts := (deal_facts _ _ _ _ d h).2
  refine ⟨fun i => ?_, nofun, fun _ => rfl, fun i _ => ⟨rfl, fun r t s tid o => ?_, fun rid e => ?_, nofun⟩, fun _ _ => rfl⟩
  · refine List.mem_map.trans ⟨fun ⟨j, a, e⟩ => ?_, fun a => ⟨i, mem_toList.2 a, rfl⟩⟩
    cases e; exact mem_toList.1 a
  · have : (d.2 i).run r = .idle := congrFun (facts i).2.2.2.1 r
    exact ⟨fun _ e => (nomatch this.symm.trans e), fun _ e => (nomatch this.symm.trans e)⟩
  · exact absurd (congrFun (facts i).2.2.2.2 rid) e
theorem mean_play (few : Few D Λ) (g : (z : Oracle ⊕ G) → Ans z) (A : Λ.Adversary D) (φ : Config (Λ.scheme D) → ℝ≥0∞) :
    mean (fixed g (Λ.play D C A)) (fun r => φ r.2.1) = mean (fixed g (whole C A)) fun y => φ (config Λ D y.1 y.2.2) := by
  have e : Λ.play D C A = (Λ.W.deal.via fun z => call (R := Ans) (Sum.inr z)) >>= fun k =>
      ((deal (Λ.named k.1) Λ.T Λ.N).via fun z => call (R := Ans) (Sum.inl z)) >>= fun d => (A (given C k d)).serve
        (fun x u => (fun r => (r.1, r.2, Λ.entries D u.1 x r.1 ++ u.2)) <$> (Λ.model D).answer x u.1) (config Λ D k (start D C k d), []) := by
    refine (LawfulMonad.bind_assoc _ _ _).trans (congrArg (bind _) (funext fun k => ?_))
    exact LawfulMonad.bind_assoc _ _ _
  rw [e, whole]
  simp only [fixed_bind, mean_bind, fixed_map, mean_map, fixed_left]
  refine congrArg _ (funext fun k => mean_congr _ fun d hd => ?_)
  rw [fixed_serve', fixed_serve']
  have a := lawWith_abs_inv (h := fun x u => fixed g ((fun r => (r.1, r.2, Λ.entries D u.1 x r.1 ++ u.2)) <$> (Λ.model D).answer x u.1))
    (h' := fun x u => fixed g ((Λ.model D).answer x u)) (Prod.fst : Config (Λ.scheme D) × List Release.Entry → _) (Inv := fun _ => True)
    (fun x s _ => by rw [fixed_map, PMF.map_comp]; exact PMF.map_id _) (fun _ _ _ _ _ => trivial) (A (given C k d))
    (s := (config Λ D k (start D C k d), [])) trivial
  have b := lawWith_abs_inv (h' := fun x u => fixed g ((Λ.model D).answer x u)) (config Λ D k) (fun x u (h : Inv C g k (fun i => (d.2 i).secrets) u) => joint_abs g k x u h.corrupt)
    (inv_step few fun i => ((deal_facts _ _ _ _ d hd).2 i).1) (A (given C k d)) (inv_start hd)
  exact (mean_map _ _ fun r => φ r.2).symm.trans ((congrArg (mean · _) (a.trans b.symm)).trans (mean_map _ _ _))
theorem whole_inv (few : Few D Λ) (g : (z : Oracle ⊕ G) → Ans z) (A : Λ.Adversary D) : ∀ y ∈ (fixed g (whole C A)).support,
    ∃ d ∈ (fixed (left g) (deal (Λ.named y.1.1) Λ.T Λ.N)).support, Inv C g y.1 (fun i => (d.2 i).secrets) y.2.2 := fun y hy => by
  rw [whole, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨k, -, hy⟩ := hy
  rw [fixed_bind, fixed_left, PMF.mem_support_bind_iff] at hy
  obtain ⟨d, hd, hy⟩ := hy
  rw [fixed_map, PMF.mem_support_map_iff] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  rw [fixed_serve'] at hr
  exact ⟨d, hd, lawWith_inv (inv_step few fun i => ((deal_facts _ _ _ _ d hd).2 i).1) _ (inv_start hd) r hr⟩
variable (Λ) in
def Found (o : Option Λ.Pair) : Prop := ∃ x ∈ o, x.1 ≠ x.2 ∧ Λ.hash x.1 = Λ.hash x.2
theorem free_of {l : List (In Λ)} (h : ¬ Found Λ (Λ.search l)) : ∀ a ∈ l, ∀ b ∈ l, Λ.hash a = Λ.hash b → a = b := fun a ha b hb e => by
  by_contra ne
  rcases s : Λ.search l with _ | x
  · exact List.find?_eq_none.1 s (a, b) (List.pair_mem_product.2 ⟨ha, hb⟩) (by simpa using ⟨ne, e⟩)
  · exact h ⟨x, s, by simpa using List.find?_some s⟩
theorem clash_some {l : List (In Λ)} {x} (s : Λ.clash l = some x) : x.1.Apart x.2 ∧ Λ.hash x.1 = Λ.hash x.2 := by simpa using List.find?_some s
theorem free_of_clash {l : List (In Λ)} (h : ¬ Found Λ (Λ.clash l)) : Free l := fun a ha b hb e apart => by
  rcases s : Λ.clash l with _ | x
  · exact List.find?_eq_none.1 s (a, b) (List.pair_mem_product.2 ⟨ha, hb⟩) (by simpa using ⟨apart, e⟩)
  · exact h ⟨x, s, ne_of_apart (clash_some s).1, (clash_some s).2⟩
/-- The last steps of the search for a collision. -/
def finder (s : Party → Λ.State) (l : List (In Λ)) : Prog (Oracle ⊕ G) Ans (Option Λ.Pair) :=
  (fun own => Λ.clash (l ++ (List.ofFn own).flatten.flatten)) <$> each 128 fun i =>
    (s i).took.mapM fun x => (·.1 ++ Λ.parts (x.2.map (·.block) id)) <$>
      (Λ.evaluate ⟨(s i).base.secrets.table.toPublished, Λ.T, Λ.N, Λ.lists, (s i).entries⟩ x.1).via fun z => call (R := Ans) (Sum.inl z)
theorem odds_eq (A : Λ.Adversary D) (P : Option Λ.Pair → Prop) [DecidablePred P] : odds ((fun o => decide (P o)) <$> Λ.toCollision D C A) =
    (Env.random dist).Pr (Λ.play D C A >>= fun r => P <$> finder r.2.1.state r.2.1.shared.2) := by
  unfold odds Form.toCollision Env.Pr
  rw [fixed_map, fixed_aside, raise_lower, Env.law_random, ← mean_ind_true, ← _root_.map_bind, lazy_map, mean_map, ← mean_ind_eq, mean_map]
  refine congrArg ENNReal.toReal (congrArg₂ mean (congrArg (lazy dist · _) (congrArg (bind _) (funext fun r => ?_)))
    (funext fun o => ind_congr (by simp)))
  exact bind_pure_comp _ _
theorem collision_eq (A : Λ.Adversary D) : Λ.collision (Λ.toCollision D C A) =
    (Env.random dist).Pr (Λ.play D C A >>= fun r => Found Λ <$> finder r.2.1.state r.2.1.shared.2) :=
  odds_eq A fun o => ∃ x ∈ o, x.1 ≠ x.2 ∧ Λ.hash x.1 = Λ.hash x.2
variable (g : (z : Oracle ⊕ G) → Ans z)
theorem eval_left (p : Prog Oracle Oracle.Ans α) : eval g (p.via fun z => call (R := Ans) (Sum.inl z)) = eval (left g) p := eval_via g _ p
theorem fixed_finder (s : Party → Λ.State) (l : List (In Λ)) : fixed g (finder s l) = PMF.pure (Λ.clash (l ++ (List.ofFn fun i =>
    (s i).took.map fun x => (eval (left g) (Λ.evaluate ⟨(s i).base.secrets.table.toPublished, Λ.T, Λ.N, Λ.lists, (s i).entries⟩ x.1)).1 ++
      Λ.parts (x.2.map (·.block) id)).flatten.flatten)) := by
  rw [fixed_eval g (p := finder s l) (noDraw_map _ (noDraw_each fun i => noDraw_mapM (fun x => noDraw_map _
    (noDraw_via (r := fun z => call (R := Ans) (Sum.inl z)) (noDraw_evaluate _ _) fun _ => noDraw_call _)) _))]
  simp only [finder, eval_map, eval_each, eval_mapM, eval_left]
theorem fixed_untrue (s : Party → Λ.State) : fixed g ((Λ.Untrue s).via fun z => call (R := Ans) (Sum.inl z)) =
    PMF.pure (∃ i, ∃ x ∈ (s i).took, ¬ Λ.Matches i x.1.t x.2 (outOf (left g) (s i).base.secrets.table x.1)) := by
  have n (table q) : NoDraw (Λ.blocks table q >>= fun l => Λ.output table l q.step) :=
    noDraw_bind (noDraw_map _ (noDraw_each fun _ _ _ => trivial)) fun _ => by
      cases q.step <;> first | trivial | exact fun _ => trivial
  rw [fixed_left, fixed_eval _ (p := Λ.Untrue s) (noDraw_map _ (noDraw_each fun i => noDraw_mapM (fun x => noDraw_map _ (n _ _)) _))]
  simp only [Untrue, eval_map, eval_each, eval_mapM, outOf, List.mem_map, exists_exists_and_eq_and]
theorem ending (blind : Λ.V.Blind) {k : Λ.W.Dealt} {d} (hd : d ∈ (fixed (left g) (deal (Λ.named k.1) Λ.T Λ.N)).support) {u : Inner Λ D × Λ.W.Book}
    (h : Inv C g k (fun i => (d.2 i).secrets) u) :
    mean (fixed g ((Λ.Untrue u.1.2.1).via fun z => call (R := Ans) (Sum.inl z))) ind ≤
      mean (fixed g (Found Λ <$> finder u.1.2.1 u.1.2.2)) ind + ind (u.2.False D C) := by
  rw [fixed_untrue, fixed_map, fixed_finder, PMF.pure_map, mean_pure, mean_pure]
  refine le_trans (ind_mono fun ⟨i, x, hx, bad⟩ => ?_) (ind_or_le _ _)
  by_contra no
  obtain ⟨free, true⟩ := not_or.1 no
  obtain ⟨loaded, facts⟩ := deal_facts _ _ _ _ d hd
  have some : ¬ (i ∉ Λ.light ∨ i ∈ C) := fun c => by rw [h.none i c] at hx; exact nomatch hx
  obtain ⟨l, c⟩ := not_or.1 some
  have good := h.light i (not_not.1 l)
  obtain ⟨id', table, handle, -⟩ := facts i
  refine bad ?_
  rw [good.secrets]
  refine (congrArg (Λ.Matches · x.1.t x.2 _) id').mp <| all_true (free_of_clash free) blind (γ := ⟨d.1.toPublished, Λ.T, Λ.N, Λ.lists, k.1⟩) (x := k.1) (fun _ => rfl) handle
    (loaded.trans table.symm) (fun s ⟨e, he, w, hw⟩ => ?_) good.took (fun τ hτ => ?_) x hx
  swap
  · have : (e, s) ∈ u.2.1 := by_contra fun n => true ⟨_, hw, he, by rw [id']; exact c, n⟩
    obtain ⟨γ, q, out, a, b⟩ := h.asked _ this
    exact ⟨γ, q, out, a, List.Subset.trans b (List.subset_append_left _ _)⟩
  · have sub : ∀ y ∈ (eval (left g) (Λ.evaluate ⟨d.1.toPublished, Λ.T, Λ.N, Λ.lists, k.1⟩ τ.1)).1 ++ Λ.parts (τ.2.map (·.block) id),
        y ∈ u.1.2.2 ++ (List.ofFn fun i => (u.1.2.1 i).took.map fun x => (eval (left g) (Λ.evaluate
          ⟨(u.1.2.1 i).base.secrets.table.toPublished, Λ.T, Λ.N, Λ.lists, (u.1.2.1 i).entries⟩ x.1)).1 ++
          Λ.parts (x.2.map (·.block) id)).flatten.flatten :=
      fun y hy => List.mem_append_right u.1.2.2 (List.mem_flatten.2 ⟨_, List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩,
        List.mem_map.2 ⟨τ, hτ, rfl⟩⟩, by rw [good.secrets, table, h.entries i]; exact hy⟩)
    exact ⟨fun y hy => sub y (List.mem_append_left _ hy), fun y hy => sub y (List.mem_append_right _ hy)⟩
end Graupel.Outside.Truth
namespace Graupel.Outside
open Classical Common Common.Hop Truth
theorem trueBytes_bound (Λ : Form) (D : Finset Member) (C : Finset Party) (A : Λ.Adversary D) (h : Premise Λ D C) (blind : Λ.V.Blind) :
    Λ.untrue D C A ≤ Λ.collision (Λ.toCollision D C A) + Λ.W.forged D C (Λ.toVouchers D C A) := by
  rw [collision_eq, forged_eq]
  refine lazy_le_add Form.dist _ _ _ fun g => ?_
  rw [fixed_bind, fixed_bind, fixed_map, mean_bind, mean_bind, mean_map]
  refine (mean_play h.1 g A fun w => mean (fixed g ((Λ.Untrue w.state).via fun z => call (R := Form.Ans) (Sum.inl z))) ind).trans_le ?_
  rw [mean_play h.1 g A fun w => mean (fixed g (Found Λ <$> finder w.state w.shared.2)) ind, ← mean_add]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨d, hd, inv⟩ := whole_inv h.1 g A y hy
  exact ending g blind hd inv
theorem parting {B : Type} {h : B → Digest} : ∀ {l l' : List B}, l.map h = l'.map h → l ≠ l' → ∃ b ∈ l, ∃ b' ∈ l', b ≠ b' ∧ h b = h b'
  | [], [], _, n => (n rfl).elim
  | a :: l, a' :: l', e, n => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    by_cases c : a = a'
    · obtain ⟨b, m, b', m', r⟩ := parting e₂ fun u => n (by rw [c, u])
      exact ⟨b, .tail _ m, b', .tail _ m', r⟩
    · exact ⟨a, .head _, a', .head _, c, e₁⟩
theorem walk {V : Parts} {X B : Type} (W : Build V X B) (h : B → Digest) {a a' : Hashed V X} (apart : a.Apart a') (e : h (W.calls h a).1 = h (W.calls h a').1) :
    ∃ b ∈ (W.calls h a).1 :: (W.calls h a).2, ∃ b' ∈ (W.calls h a').1 :: (W.calls h a').2, b ≠ b' ∧ h b = h b' := by
  by_cases c : (W.calls h a).1 = (W.calls h a').1
  swap; · exact ⟨_, .head _, _, .head _, c, e⟩
  cases a <;> cases a' <;> first | exact absurd (W.others c) apart | exact absurd c (W.label _ _ _) | exact absurd c.symm (W.label _ _ _) | skip
  rename_i γ γ'
  obtain ⟨d, r, t⟩ := W.keys _ _ _ _ c
  by_cases l : W.list ((W.pieces γ.pub).map h) = W.list ((W.pieces γ'.pub).map h)
  swap; · exact ⟨_, .tail _ (.head _), _, .tail _ (.head _), l, d⟩
  obtain ⟨b, m, b', m', u⟩ := parting (W.lists l) fun p => apart (by
    obtain ⟨e₁, e₂, e₃⟩ := W.table _ _ p
    simp only [kidPart, r, t, e₁, e₂, e₃])
  exact ⟨b, .tail _ (.tail _ m), b', .tail _ (.tail _ m'), u⟩
theorem onCalls : OnCalls := fun Λ D C A B W h bytes => by
  intro all
  rw [collision_eq, odds_eq A fun o => ∃ x ∈ o, ∃ b ∈ all x.1, ∃ b' ∈ all x.2, b ≠ b' ∧ h b = h b']
  have e (u l) : Found Λ <$> Truth.finder u l = (fun o => ∃ x ∈ o, x.1.Apart x.2 ∧ Λ.hash x.1 = Λ.hash x.2) <$> Truth.finder u l := by
    simp only [Truth.finder, Functor.map_map]
    exact congrArg (· <$> _) (funext fun own => propext ⟨fun ⟨x, s, _⟩ => ⟨x, s, clash_some s⟩, fun ⟨x, s, a, u⟩ => ⟨x, s, ne_of_apart a, u⟩⟩)
  refine le_of_eq_of_le (congrArg (fun f => (Env.random Form.dist).Pr (Λ.play D C A >>= f)) (funext fun r => e _ _)) ?_
  simp only [← _root_.map_bind]
  exact Env.pr_mono_map _ _ fun o _ ⟨x, s, a, u⟩ => ⟨x, s, walk W h a (by rwa [bytes, bytes] at u)⟩
end Graupel.Outside
