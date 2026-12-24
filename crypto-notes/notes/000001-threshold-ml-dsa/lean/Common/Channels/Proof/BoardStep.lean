import Common.Channels.Proof.Shape
/-! # The layer over ideal pads and commitments is the simulator beside the board -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} (bad : τ.Id → Prop)

def lay (s : IdealSt Γ) : Lay Γ := ⟨s.sim.loc, s.cur, s.sim.net.named, s.sim.side⟩
def Matched (u : Lay Γ × (Ix Γ → Part Γ)) (s : IdealSt Γ) : Prop :=
  u.1 = lay s ∧ ∃ w, u.2 = partsOf bad s.sim w ∧ Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w
theorem run_bind {β γ γ' : Type} {p : Γ.Code β} (hp : Only NoKey p) {i : τ.Id} (hi : ¬ bad i) (s : Sim Γ) (w : Extra Γ)
    (b : Board ρ) {u} (hu : u = partsOf bad s w) {Rel : γ → γ' → Prop} {f f'} (hf : ∀ z G T,
      Cp Rel (f (z, partsOf bad { s with net.G := G, tags := T } w)) (f' ((z, { s with net.G := G, tags := T }), b))) :
    Cp Rel ((lawWith (par part') (p.via (prims bad s.net.named i)) u).bind f) ((lawWith (lookH bad) (s.run bad i p) b).bind f') := by
  subst hu
  refine (run_seen bad hp hi s w b).bind fun r r' ⟨e1, e2, ⟨G, T, e3⟩, e4⟩ => ?_
  obtain ⟨z, u⟩ := r
  obtain ⟨⟨z', s'⟩, b'⟩ := r'
  dsimp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  exact hf z G T
theorem put_other {A M : Type} (f : A → τ.Id → Option M) {a a' : A} (h : a' ≠ a) (i x) : put f a i x a' = f a' := update_of_ne h ..
theorem put_same {A M : Type} (f : A → τ.Id → Option M) (a : A) (i x) : put f a i x a = update (f a) i (some x) := by
  rw [put, update_self]; congr; exact Subsingleton.elim _ _
/-- The message part of the simulator has the distribution of the ideal pads' reveal. -/
theorem law_part {M : Type} [AddCommGroup M] [Fintype M] (i : τ.Id) (S : Finset τ.Id) (shown x : τ.Id → Option M)
    (y : Looks ρ (Option M)) (b : Board ρ) (hy : (∀ j ∈ (honest bad S).erase i, (shown j).isSome) →
      lawWith (lookH bad) y b = .pure (some (∑ j ∈ honest bad S, (x j).getD 0), b)) :
    lawWith (lookH bad) (part bad i S shown y) b = (if ∀ j ∈ (honest bad S).erase i, (shown j).isSome then
      PMF.pure (∑ j ∈ honest bad S, (x j).getD 0 - ∑ j ∈ (honest bad S).erase i, (shown j).getD 0) else unif M).map (·, b) := by
  simp only [part]
  split_ifs with c
  · rw [lawWith_map, hy c, PMF.pure_map, PMF.pure_map]; rfl
  · exact lawWith_sample ..
section Ops
variable {u : Ix Γ → Part Γ} {v : Γ.View} {H : Finset τ.Id} {i : τ.Id}
theorem law_fixV {x m} (e : u (.padV v) = .idealV H (x, m)) (hi : i ∈ H) (hx : x i = none) (y) :
    lawWith (par part') (op (.padV v) (.padV (.fix i y))) u = .pure (0, update u (.padV v) (.idealV H (update x i (some y), m))) := by
  rw [law_op, e]; simp [part', Pads.ideal, PMF.pure_map, hi, hx]
theorem law_fixD {x m} (e : u (.padD v) = .idealD H (x, m)) (hi : i ∈ H) (hx : x i = none) (y) :
    lawWith (par part') (op (.padD v) (.padD (.fix i y))) u = .pure (0, update u (.padD v) (.idealD H (update x i (some y), m))) := by
  rw [law_op, e]; simp [part', Pads.ideal, PMF.pure_map, hi, hx]
theorem law_revealV {x m} (e : u (.padV v) = .idealV H (x, m)) (hx : (x i).isSome) (hm : m i = none) :
    lawWith (par part') (op (.padV v) (.padV (.reveal i))) u = (if ∀ j ∈ H.erase i, (m j).isSome then
      PMF.pure (∑ j ∈ H, (x j).getD 0 - ∑ j ∈ H.erase i, (m j).getD 0) else unif ρ.V).map
        fun k => (k, update u (.padV v) (.idealV H (x, update m i (some k)))) := by
  rw [law_op, e, part', Pads.ideal, if_neg (by simp [hm, Option.isSome_iff_ne_none.1 hx]), PMF.map_comp, PMF.map_comp]; rfl
theorem law_revealD {x m} (e : u (.padD v) = .idealD H (x, m)) (hx : (x i).isSome) (hm : m i = none) :
    lawWith (par part') (op (.padD v) (.padD (.reveal i))) u = (if ∀ j ∈ H.erase i, (m j).isSome then
      PMF.pure (∑ j ∈ H, (x j).getD 0 - ∑ j ∈ H.erase i, (m j).getD 0) else unif ρ.D).map
        fun k => (k, update u (.padD v) (.idealD H (x, update m i (some k)))) := by
  rw [law_op, e, part', Pads.ideal, if_neg (by simp [hm, Option.isSome_iff_ne_none.1 hx]), PMF.map_comp, PMF.map_comp]; rfl
theorem law_commit {c T} (e : u (.com c i) = .com false (T, none)) :
    lawWith (par part') (Prod.fst <$> op (.com c i) (.com (.commit none))) u =
      (unif Γ.Com).map fun k => (k, update u (.com c i) (.com false (T, some (k, none, none)))) := by
  rw [lawWith_map, law_op, e, part']
  exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))
theorem law_open {c T k} (e : u (.com c i) = .com false (T, some (k, none, none))) (x) :
    lawWith (par part') (Prod.snd <$> op (.com c i) (.com (.reveal x))) u = (unif Γ.Rnd).map fun r =>
      (r, update u (.com c i) (.com false (update T r (some (k.1, k.2 - x)), some (k, none, some r)))) := by
  rw [lawWith_map, law_op, e, part', Commit.host, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
end Ops
theorem total_eq {M : Type} [AddCommMonoid M] {S : Finset τ.Id} {ready : τ.Id → Prop} {x y : τ.Id → Option M}
    (h : ∀ j ∈ honest bad S, ready j ∧ x j = y j) : total bad S ready x = some (∑ j ∈ honest bad S, (y j).getD 0) := by
  rw [total, if_pos fun j hj => (h j hj).1, sum_congr rfl fun j hj => by rw [(h j hj).2]]
variable {bad} {i : τ.Id} (hi : ¬ bad i) {s : IdealSt Γ} {w : Extra Γ}
  (h : Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) (n : ℕ) (e : Γ.Proof)
/-- The relation after an act. -/
def After (s : IdealSt Γ) (r : (Γ.Msg × Lay Γ) × (Ix Γ → Part Γ)) (r' : (Γ.Msg × Sim Γ) × Board ρ) : Prop :=
  r.1.1 = r'.1.1 ∧ Matched bad (r.1.2, r.2) ⟨r'.1.2, s.cur, r'.2⟩
include hi h
theorem emit_send (a x) : Cp (After (bad := bad) s) (lawWith (par part') ((lay s).emit bad true i n e (.send a x)) (partsOf bad s.sim w))
    (lawWith (lookH bad) (s.sim.emit bad i n e (.send a ())) (s.board.act bad i (.send a x)).2) := by
  by_cases c : ρ.Member i a ∧ ¬ (s.sim.loc i).sent a
  swap
  · simp only [Lay.emit, Sim.emit, if_neg c]
    erw [if_neg c]
    refine Coupled.pure ⟨rfl, rfl, w, rfl, ?_⟩
    have := h.same (i := i) (b' := (s.board.act bad i (.send a x)).2) ⟨rfl, rfl, rfl, rfl⟩ ⟨if_neg fun k => c ⟨k.1, by
      simp [h.sent, k.2]⟩, rfl, rfl, rfl⟩ h.offer
    rwa [update_eq_self] at this
  have hH : i ∈ honest bad a.2 := mem_filter.2 ⟨c.1.1, hi⟩
  let v : Γ.View := (a, (s.sim.loc i).hist n)
  have n1 : w.xV v i = none := by_contra fun k => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 k
    exact c.2 ((h.sent ..).2 (by rw [(h.xV v i).1 y hy]; rfl))
  have n2 : s.sim.shown v i = none := by simpa [n1] using (h.xV v i).2
  have sh (m) := h.send (bad := bad) c.1 c.2 x m v.2
  simp only [Lay.emit, Sim.emit, if_pos c]
  erw [if_pos c]
  simp only [lay, lawWith_seq]
  refine run_bind bad ((noKey_streams ..).map _) hi s.sim w _ rfl fun z G T => ?_
  dsimp only
  erw [law_fixV (v := v) rfl hH n1, PMF.pure_bind, law_revealV (update_self ..) (by simp) n2]
  rw [law_part bad i a.2 _ (update (w.xV v) i (some x)) _ _ fun k => ?_, PMF.bind_map, PMF.bind_map]
  · simp only [update_idem]
    refine Cp.same _ fun m => Coupled.pure ⟨rfl, rfl, _, ?_, sh m⟩
    funext y
    by_cases k : y = .padV v
    · subst k; simp [partsOf, put_same, v]
    refine (update_of_ne k ..).trans ?_
    cases y <;> simp only [partsOf]
    rw [put_other _ fun e => k (by rw [e]), put_other _ fun e => k (by rw [e])]
  · refine (lawWith_call ..).trans (congrArg (fun y => PMF.pure (y, _)) (total_eq bad fun j hj => ?_))
    have := ((sh 0).xV v j).1
    by_cases k' : j = i
    · subst k'; rw [this x (put_self ..)]; simp
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((h.xV v j).2.2 (k j (mem_erase.2 ⟨k', hj⟩)))
      rw [this y ((put_of_ne _ _ fun e => k' e.2).trans hy), update_of_ne k', hy]; simp
theorem emit_commit (a δ) : Cp (After (bad := bad) s)
    (lawWith (par part') ((lay s).emit bad true i n e (.commit a δ)) (partsOf bad s.sim w))
    (lawWith (lookH bad) (s.sim.emit bad i n e (.commit a ())) (s.board.act bad i (.commit a δ)).2) := by
  by_cases c : ρ.Member i a ∧ ¬ (s.sim.loc i).used (ρ.ctx a.1)
  swap
  · simp only [Lay.emit, Sim.emit, if_neg c]
    erw [if_neg c]
    refine Coupled.pure ⟨rfl, rfl, w, rfl, ?_⟩
    have k : ¬ (ρ.Member i a ∧ ¬ s.board.used i (ρ.ctx a.1)) := by rwa [← h.used]
    have := h.same (i := i) (b' := (s.board.act bad i (.commit a δ)).2) ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, if_neg k, rfl, by simp only [Board.act, k, false_and, or_false]⟩ h.offer
    rwa [update_eq_self] at this
  have hH : i ∈ honest bad a.2 := mem_filter.2 ⟨c.1.1, hi⟩
  let v : Γ.View := (a, (s.sim.loc i).hist n)
  have n1 : w.xD v i = none := by_contra fun k => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 k
    obtain ⟨-, c', r', o⟩ := h.xD v i y hy
    exact c.2 (h.own _ _ _ _ _ o).2.1
  simp only [Lay.emit, Sim.emit, if_pos c]
  erw [if_pos c]
  simp only [lay, lawWith_seq]
  refine run_bind bad ((noKey_streams ..).map _) hi s.sim w _ rfl fun z G T => ?_
  dsimp only
  erw [law_fixD (v := v) rfl hH n1, PMF.pure_bind, PMF.pure_bind,
    law_commit ((update_of_ne (by simp) ..).trans (congrArg (fun o => Part.com false (_, o)) (h.free i _ c.2))), PMF.bind_map,
    lawWith_sample, PMF.bind_map]
  refine Cp.same _ fun cm => ?_
  let w' : Extra Γ := { w with xD := put w.xD v i δ, o := put w.o (ρ.ctx a.1) i (cm, none, none) }
  refine run_bind bad (noKey_streams ..) hi { s.sim with net.G := G, tags := T } w' _ ?_ fun ts G' T' =>
    Coupled.pure ⟨rfl, rfl, w', rfl, h.commit (bad := bad) c.1 c.2 δ n cm⟩
  funext y
  dsimp only
  by_cases k : y = .com (ρ.ctx a.1) i
  · subst k; simp [partsOf, w', put_self]
  rw [update_of_ne k]
  by_cases k' : y = .padD v
  · subst k'; simp [partsOf, w', put_same, v]
  rw [update_of_ne k']
  cases y <;> simp only [partsOf, w']
  · rw [put_other _ fun e => k' (by rw [e])]
  · rw [put_of_ne _ _ fun e => k (by rw [e.1, e.2])]
theorem emit_release (a L tags) (hc : s.cur i = some (.commitments a L tags)) (g : (s.sim.loc i).got a = none) :
    Cp (After (bad := bad) s) (lawWith (par part') ((lay s).emit bad true i n (.commitments a L tags) (.release a)) (partsOf bad s.sim w))
      (lawWith (lookH bad) (s.sim.emit bad i n (.commitments a L tags) (.release a)) (s.board.act bad i (.release a)).2) := by
  obtain ⟨⟨σ, ho⟩, o⟩ := h.offer i _ a hc rfl
  obtain ⟨⟨hist, c, r₀⟩, o⟩ := Option.isSome_iff_exists.1 o
  obtain ⟨hm, -, x, oc⟩ := h.own _ _ _ _ _ o
  have n2 : s.sim.opened (a, hist) i = none := by
    have := h.opened (a, hist) i
    rw [← h.counted, g] at this
    simpa using this
  have sh (r) (m) := h.release (bad := bad) o g ho (L := L) (r := r) m (l := { (s.sim.loc i).after i n (.commitments a L tags)
    (.release a : Act ρ Unit Unit) with own := update (s.sim.loc i).own a (some (hist, c, r)) }) (by simp [Local.after, o])
  simp only [Lay.emit, Sim.emit, lay, o, lawWith_seq]
  erw [law_revealD (v := (a, hist)) rfl x n2]
  rw [law_part bad i a.2 _ (w.xD (a, hist)) _ _ fun k => ?_, PMF.bind_map, PMF.bind_map]
  swap
  · refine (lawWith_call ..).trans (congrArg (fun y => PMF.pure (y, _)) (total_eq bad fun j hj => ?_))
    have S := (sh default 0).2
    have op : (put s.sim.opened (a, hist) i 0 (a, hist) j).isSome := by
      by_cases k' : j = i
      · rw [k', put_self]; rfl
      · exact put_some _ (k j (mem_erase.2 ⟨k', hj⟩))
    obtain ⟨y, cn⟩ := (S.opened ..).1 op
    obtain ⟨δ, y⟩ := Option.isSome_iff_exists.1 y
    exact ⟨cn, (S.xD _ _ _ y).1.trans y.symm⟩
  refine Cp.same _ fun m => ?_
  dsimp only [comp_apply]
  erw [law_open ((update_of_ne (by simp) ..).trans (congrArg (fun o => Part.com false (_, o)) (oc g))), PMF.bind_map,
    lawWith_sample, PMF.bind_map]
  refine Cp.same _ fun r => ?_
  let s' : Sim Γ := { s.sim with opened := put s.sim.opened (a, hist) i m
                                 net.G := update s.sim.net.G (ρ.ctx a.1, i, r) (some (c.1, c.2 - Γ.enc (m + s.sim.side a i))) }
  refine run_bind bad (noKey_streams ..) hi s' { w with o := put w.o (ρ.ctx a.1) i (c, none, some r) } _ ?_ fun ts G' T' =>
    Coupled.pure ⟨rfl, rfl, _, rfl, (sh r m).2⟩
  refine .trans ?_ (seen_G bad { s.sim with opened := put s.sim.opened (a, hist) i m } _ _ _ _ _).symm
  funext y
  dsimp only
  by_cases k : y = .com (ρ.ctx a.1) i
  · subst k; simp [put_self]
  rw [update_of_ne k, update_of_ne k]
  by_cases k' : y = .padD (a, hist)
  · subst k'; simp [partsOf, put_same]
  rw [update_of_ne k']
  cases y <;> simp only [partsOf]
  · rw [put_other _ fun e => k' (by rw [e])]
  · rw [put_of_ne _ _ fun e => k (by rw [e.1, e.2])]
theorem emit_other (x : Act ρ ρ.V ρ.D) (hx : (∃ a, x = .passes a) ∨ ∃ m, x = .follow m) : Cp (After (bad := bad) s)
    (lawWith (par part') ((lay s).emit bad true i n e x) (partsOf bad s.sim w))
    (lawWith (lookH bad) (s.sim.emit bad i n e x.head) (s.board.act bad i x).2) := by
  rcases hx with ⟨a, rfl⟩ | ⟨m, rfl⟩
  · have k := h.same (i := i) (l := (s.sim.loc i).after i n e (.passes a : Act ρ Unit Unit)) (b' := (s.board.act bad i (.passes a)).2)
      (by simp only [Local.after]; (repeat' split) <;> simp) (by simp only [Board.act]; split_ifs <;> simp)
      (by rw [(act_offer _).1]; exact h.offer)
    simp only [Lay.emit, Sim.emit, Act.head, lay]
    split_ifs
    · rw [map_eq_pure_bind, map_eq_pure_bind, lawWith_seq, lawWith_seq]
      exact run_bind bad (noKey_streams ..) hi s.sim w _ rfl fun _ _ _ => Coupled.pure ⟨rfl, rfl, w, rfl, k⟩
    · exact Coupled.pure ⟨rfl, rfl, w, rfl, k⟩
  · exact Coupled.pure ⟨rfl, rfl, w, rfl, h.same ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ h.offer⟩
omit hi h
theorem leaves_hear' (i : τ.Id) (l : Γ.Local) (e : Γ.Proof) : Leaves (fun r => r.2.sent = l.sent) (hear i l e) := by
  cases e <;> simp only [hear]
  · rfl
  case passed => split_ifs; exacts [rfl, leaves_bind _ fun _ => rfl]
  all_goals
    split
    · split_ifs
      · rfl
      · first | exact leaves_bind _ fun _ => rfl | exact leaves_bind _ fun _ => leaves_bind _ fun _ => rfl
    · rfl
theorem leaves_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β} (hp : Leaves P p)
    (k : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw p f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact leaves_bind _ fun r => ih r (hp r)
theorem board_hear {s : IdealSt Γ} {w : Extra Γ} (h : Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) (i e) :
    Cp (fun r r' => r.1 = r'.1 ∧ Matched bad r.2 r'.2) (layered bad true (.hear i e) (lay s, partsOf bad s.sim w))
      (lawOf (trustingCore bad) (.hear i e) s) := by
  simp only [layered, under, lawOf, layer, trustingCore]
  split_ifs with hi
  · erw [lawWith, PMF.pure_map, law_pure]; exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
  rw [law_onBoard, lawWith_map, PMF.map_comp, Sim.hear, lawWith_seq, PMF.map_bind, PMF.map]
  refine (((run_seen bad (noKey_hear ..) hi s.sim w _).left fun r m => lawWith_leaves (leaves_via (leaves_hear i _ e) _) _ r m).left
    fun r m => lawWith_leaves (leaves_via (leaves_hear' i _ e) _) _ r m).bind ?_
  rintro ⟨⟨ok, l⟩, u⟩ ⟨⟨_, s'⟩, b⟩ ⟨⟨⟨e1, e2, ⟨G, T, e3⟩, e4⟩, k⟩, k'⟩
  dsimp only at e1 e2 e3 e4 k k'
  subst e1 e2 e3 e4
  erw [lawWith_seq, lawWith_call, PMF.pure_bind, PMF.pure_map]
  refine Coupled.pure ⟨rfl, rfl, w, rfl, h.same ⟨k', k.2.2.1, k.1, k.2.1⟩ ⟨rfl, rfl, rfl, rfl⟩ fun j e' a h1 h2 => ?_⟩
  by_cases c : j = i
  · subst c
    simp only [update_self] at h1
    split_ifs at h1 with o
    cases h1
    refine ⟨?_, (k.2.2.2 o a h2).1⟩
    cases e <;> cases h2
    exact ⟨_, by simp only [Board.look, o, if_true, Sim.offer]; exact @update_self _ _ (_) _ _ _⟩
  · simp only [update_of_ne c] at h1
    simp only [Board.look]
    rw [@update_of_ne _ _ (_) _ _ c]
    exact h.offer j e' a h1 h2
theorem board_emit {s : IdealSt Γ} {w : Extra Γ} (h : Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) (i n x) :
    Cp (fun r r' => r.1 = r'.1 ∧ Matched bad r.2 r'.2) (layered bad true (.emit i n x) (lay s, partsOf bad s.sim w))
      (lawOf (trustingCore bad) (.emit i n x) s) := by
  simp only [layered, under, lawOf, layer, trustingCore, idealCore]
  by_cases c : bad i ∨ ¬ Allowed (s.cur i) (s.sim.loc i) x
  · erw [if_pos c, if_pos c, lawWith, PMF.pure_map, law_pure]; exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
  erw [if_neg c, if_neg c, law_onBoard]
  obtain ⟨hi, al⟩ := not_or.1 c
  refine Coupled.map (Cp.imp (Rel := After (bad := bad) s) ?_ fun _ _ k => k)
  cases x with
  | send a x => exact emit_send hi h n _ a x
  | commit a δ => exact emit_commit hi h n _ a δ
  | release a =>
    obtain ⟨⟨e, he, hr⟩, g⟩ := not_not.1 al
    cases e <;> cases hr
    have := emit_release hi h n _ _ _ he g
    rw [show Proof.commitments _ _ _ = (s.cur i).getD .none by rw [show s.cur i = _ from he]; rfl] at this
    exact this
  | passes a => exact emit_other hi h _ _ _ (.inl ⟨a, rfl⟩)
  | follow m => exact emit_other hi h _ _ _ (.inr ⟨m, rfl⟩)
theorem board_prim {s : IdealSt Γ} {w : Extra Γ} (h : Shape s.sim.loc s.cur s.board s.sim.shown s.sim.opened w) (c y) :
    Cp (fun r r' => r.1 = r'.1 ∧ Matched bad r.2 r'.2) (layered bad true (.prim c y) (lay s, partsOf bad s.sim w))
      (lawOf (trustingCore bad) (.prim c y) s) := by
  simp only [layered, under, lawOf, layer, trustingCore, idealCore]
  split_ifs with hc
  swap
  · erw [lawWith, PMF.pure_map, law_pure]; exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
  rw [law_onBoard, Sim.run, lawWith_map, Prog.serve]
  cases y with
  | stream j x =>
    have : serve Γ.random bad c (.stream j x) (s.sim.net, s.sim.tags) =
        (pure ((0, 0, default), s.sim.net, s.sim.tags) : Looks ρ _) := by
      cases c with
      | none => rfl
      | some i => exact if_pos (hc i rfl)
    erw [this, lawWith, lawWith, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
  | G a j r =>
    erw [lawWith_seq, lawWith_map, lawWith_map, law_lookup, law_op]
    simp only [partsOf, part', Commit.host, Commit.hash, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    rw [PMF.map]
    refine Cp.same _ fun y => ?_
    erw [PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, w, (seen_G ..).symm, h⟩
  | key n i j k =>
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, w, rfl, h⟩
theorem board_step (x : Core Γ) (u) (s : IdealSt Γ) (hm : Matched bad u s) :
    Cp (fun r r' => r.1 = r'.1 ∧ Matched bad r.2 r'.2) (layered bad true x u) (lawOf (trustingCore bad) x s) := by
  obtain ⟨l, u⟩ := u
  obtain ⟨rfl, w, rfl, h⟩ := hm
  cases x
  exacts [board_hear h _ _, board_emit h _ _ _, board_prim h _ _]
theorem stepBoard (bad : τ.Id → Prop) (Z : Prog (Core Γ) Core.Ans Prop) : StepBoard bad Z := by
  have := (Cp.run (fun x u s _ => board_step x u s) (Only.all Z) (s := (.init, start bad false false)) (t := .init)
    ⟨rfl, _, by funext y; cases y <;> rfl, Shape.init⟩).mean_fst_le (fun _ _ h => h.1) ind_le_one
  rw [one_mul, add_zero] at this
  exact this
end Common.Channels
