import KeyMoves.Proof.BlameDeal

/-! # The reply on the deal, and the hashes of cells -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

/-- What a party takes from dealer `i` on the table `t`, and the row that it forms. -/
def Run.took (r : Run T) (D : Design T) (t : Pos T → Val T) (p n : ℕ) (old new : Com T) (got : ℕ → List (Cell T) × T.B) (i : ℕ) : List (Cell T) × T.B :=
  if (⟨false, i⟩ : Role) = r.me then dealtV D t (D.at p) (.seed p n) old.f new.f r.me else
    let x := r.padsV D t ⟨false, i⟩ ⟨false, i⟩ r.me (if r.me.new then new.f + 1 else 1); (List.zipWith (· - ·) (got i).1 x.1, (got i).2 - x.2)
theorem bind_code {old new} (live : s.Live D p n r) (rows : r.Rows old new) (step : r.step = if r.me.new then 2 else 3) :
    (s.rowsRun D p n 2 <|> s.rowsRun D p n 3) = pure (r, old, new) := by
  split at step
  · rw [live.rows step rows]; rfl
  obtain ⟨K, j, sits⟩ := live.sits
  have : s.rowsRun D p n 2 = failure := by
    simp only [State.rowsRun, State.run, sits.code, live.run]
    show ((guard (r.step = 2) >>= fun _ => pure r : Code T _) >>= _) = _
    rw [guard, if_neg (by omega)]; rfl
  rw [this, live.rows step rows]; rfl
section
variable {old new : Com T} {seeds : ℕ → Key T} {got : ℕ → List (Cell T) × T.B} (live : s.Live D p n r) (rows : r.Rows old new)
  (step : r.step = if r.me.new then 2 else 3) (seed : r.me.new = false → seeds r.me.index = .seed p n)
  (len : ∀ i ∈ r.sets.1, (⟨false, i⟩ : Role) ≠ r.me → (got i).1.length = if r.me.new then new.f + 1 else 1)
include step seed in
theorem bind_test : if r.me.new then r.step = 2 else r.step = 3 ∧ seeds r.me.index = .seed p n := by
  cases e : r.me.new <;> simp only [e, Bool.false_eq_true, if_false, if_true] at step ⊢
  exacts [⟨step, seed e⟩, step]
include live rows step seed len
theorem sure_bind : Sure (bind D s p n seeds got) := by
  refine .is (bind_code live rows step) (.guard (bind_test step seed) (.guard len (.bind (.mapM fun i _ => ?_) fun _ _ => ?_)))
  · split
    exacts [.map _ (sure_dealt _ _ _ _ _), .bind (sure_pads _ _ _ _ _) fun _ _ => .pure _]
  · dsimp only; split <;> exact .pure _
theorem bind_vals {o} (e : val t (bind D s p n seeds got) = some (o, s')) : ∃ r', (s'.place p).runs n = some r' ∧
    let w := #r.sets.1 - old.f
    let row := (List.range (if r.me.new then new.f + 1 else 1)).map fun h => (D.at p).joinCell w ((D.at p).outputs r.sets.1 w fun i => (r.took D t p n old new got i).1.getD h 0)
    if r.me.new then r'.row = row else r'.mask = row.headD 0 ∧ r'.share = (D.at p).joinCoin w ((D.at p).outputs r.sets.1 w fun i => (r.took D t p n old new got i).2) := by
  simp only [KeyMoves.bind, bind_code live rows step, pure_bind, val_bind, val_guard, if_pos (bind_test step seed), if_pos len,
    Option.bind_some] at e
  rw [val_mapM t _ _ (fun i => (i, r.took D t p n old new got i)) fun i _ => by
    unfold Run.took; split <;> simp only [val_map, val_dealt, val_bind, val_pads, val_pure, Option.map_some, Option.bind_some]] at e
  have look {M : Type} [AddCommGroup M] [Module T.A M] (w) (f : List (Cell T) × T.B → M) :
      (D.at p).outputs r.sets.1 w (fun i => f ((((rising r.sets.1).map fun i => (i, r.took D t p n old new got i)).lookup i).getD ([], 0))) =
        (D.at p).outputs r.sets.1 w fun i => f (r.took D t p n old new got i) :=
    Rings.outputs_congr _ _ fun i hi => by rw [lookup_map_pair, if_pos (mem_rising.2 hi)]; rfl
  simp only [Option.bind_some, fun w h => look w fun x => x.1.getD h 0, fun w => look w fun x => x.2] at e
  split at e <;> rename_i me <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e) <;> refine ⟨_, putRun_run, ?_⟩ <;> simp only [me, if_true, if_false, and_self, Bool.false_eq_true]
end
theorem Move.Dealt.took {w : Stage T X} {seed dealOf} (d : z.Dealt D y t seed dealOf) (h : z.Base D C A S y w) (hj : j ∈ y.cast) (g : z.good j = true)
    (a : y.Plays D z.invite (z.task y) j r) {i} (hi : i ∈ y.S) :
    r.took D t (z.invite.owner j) (y.num j) z.K z.K' (dealOf · j) i = z.taken D y t seed dealOf j i := by
  unfold Run.took Move.taken
  rw [a.me, h.ring hj g]
  by_cases e : old i = j
  · subst e; rw [if_pos rfl, if_pos (show (⟨false, i⟩ : Role) = old i from rfl), Move.clear, d.own i hi (good_old.1 g)]
  · rw [if_neg e, if_neg (show ¬ (⟨false, i⟩ : Role) = j from e), a.padsV (l := ⟨false, i⟩) (mem_S.1 hi) (h.peer (mem_S.1 hi) e (.inl rfl))]
    simp only [Move.pad, Run.padsV, Talk.key_symm (D := D) (y := y) (v := z.invite) (t := z.task y) e (by simp [old])]
    rfl

theorem seen_salts (s : State T) : s.seen.bound.map Prod.fst = s.bound.map Prod.fst := by simp [State.seen, Function.comp_def]
/-- The hashes of a good new role. -/
abbrev Move.mine (D : Design T) (z : Move T) (y : Talk T) (j u : ℕ) : Seal T := .honest (saltOf D (z.K'.owner j) (z.form D y ⟨true, j⟩).rid z.K' u)
/-- A good role takes the reply on the deal, sends its tags and binds its row. -/
theorem Move.AtBind.one {w : Stage T X} {seed dealOf hash k} (h : z.AtBind D C A S y seed dealOf t w) (hj : j ∈ y.cast) (g : z.good j = true)
    (live : s.Live D (z.invite.owner j) (y.num j) r) (a : y.Plays D z.invite (z.task y) j r) (th : r.th = r.rid) (step : r.step = if j.new then 2 else 3) :
    Sure (KeyMoves.step D C k (.bind (z.invite.owner j) (y.num j) seed (dealOf · j)) s) ∧
    ∀ o s', Leads (On t) (KeyMoves.step D C k (.bind (z.invite.owner j) (y.num j) seed (dealOf · j)) s).run (some (o, s')) →
      ∃ r', (s'.place (z.invite.owner j)).runs (y.num j) = some r' ∧ r.Next D s (z.invite.owner j) (y.num j) (.bind (z.invite.owner j) (y.num j) seed (dealOf · j)) r' ∧
        (r'.step = 4 ∧ r'.th = z.th₂ D y seed ∧ z.Vals D y t ⟨seed, dealOf, hash⟩ j r' ∧
          (j.new = true → r'.seals = [(j.index, listed (z.K'.all.erase j.index) (z.mine D y j.index))])) ∧
        (∀ l ∈ y.olds, j ≠ l → ((y.leaf l j).tagKey, D.H (.tag 3 j l (z.th₂ D y seed) (y.leaf j l).ct
          (if j.new then .seals (listed (z.K'.all.erase j.index) (z.mine D y j.index)) else .empty))) ∈ s'.logs.tags) ∧
        (j.new = true → ∀ u ∈ z.K'.all.erase j.index, (saltOf D (z.K'.owner j.index) (z.form D y ⟨true, j.index⟩).rid z.K' u,
          poly (z.row D y t ⟨seed, dealOf, hash⟩ j) ((z.ring D).pt u)) ∈ s'.bound) := by
  obtain ⟨rows, sets, others⟩ := a.rows
  have ring := h.toBase.ring hj g
  have seed' (e : r.me.new = false) : seed r.me.index = .seed (z.invite.owner j) (y.num j) := by
    rw [a.me] at e ⊢
    obtain ⟨_, i⟩ := j
    cases e
    exact h.dealt.own i (mem_S.2 hj) (good_old.1 g)
  have len : ∀ i ∈ r.sets.1, (⟨false, i⟩ : Role) ≠ r.me → (dealOf i j).1.length = if r.me.new then z.K'.f + 1 else 1 := by
    rw [sets, a.me]; exact fun i hi ne => h.dealt.len i hi j hj ne.symm
  refine ⟨sure_bind live rows (a.me ▸ step) seed' len, fun o s' e => ?_⟩
  obtain ⟨r₁, run, vals⟩ := bind_vals live rows (a.me ▸ step) seed' len ((plain_step D C k s (.bind ..)).leads_on.1 e)
  have took {M : Type} [AddCommGroup M] [Module T.A M] (n) (f : List (Cell T) × T.B → M) :
      (z.ring D).outputs y.S n (fun i => f (r.took D t (z.invite.owner j) (y.num j) z.K z.K' (dealOf · j) i)) =
        (z.ring D).outputs y.S n fun i => f (z.taken D y t seed dealOf j i) := Rings.outputs_congr _ _ fun i hi => by rw [h.dealt.took h.toBase hj g a hi]
  rw [sets] at vals
  simp only [a.me, ring, fun n h => took n fun x => x.1.getD h 0, fun n => took n fun x => x.2] at vals
  have name : D.H (.seeds r.th (listed r.sets.1 seed)) = z.th₂ D y seed := by rw [th, a.rid, sets]; rfl
  have tags {r' : Run T} {xs l x} {s₀ : State T} (b : y.Plays D z.invite (z.task y) j r') (hl : l ∈ y.olds) (ne : j ≠ l) (m : (l, x) ∈ xs) :
      ((y.leaf l j).tagKey, D.H (.tag 3 j l r'.th (y.leaf j l).ct x)) ∈ (s₀.tag D (r'.tags 3 xs)).logs.tags :=
    List.mem_append_right _ (List.mem_map.2 ⟨_, b.tags (mem_olds.1 hl).2 (h.toBase.peer (mem_olds.1 hl).2 ne.symm (.inl (mem_olds.1 hl).1)) m, rfl⟩)
  cases Can.did e.can with
  | bindNew live' next rows' me =>
    cases live.run.symm.trans live'.run; cases (rows.unique rows').2
    cases run.symm.trans putRun_run
    have b := a.next next
    have new : j.new = true := a.me ▸ me
    simp only [new, if_true] at vals
    have binds {row} : (r.binds D (z.invite.owner j) z.K' row).map (fun x => (x.1, Seal.honest x.2.1)) = listed (z.K'.all.erase j.index) (z.mine D y j.index) := by
      obtain ⟨_, i⟩ := j
      cases new
      simp only [Run.binds, List.map_map, a.me, a.rid]; rfl
    refine ⟨_, putRun_run, next, ?_⟩
    cases next with
    | bindOld _ _ me' => cases me.symm.trans me'
    | bindNew _ rows'' =>
      cases (rows.unique rows'').2
      refine ⟨⟨rfl, name, by simp only [Move.Vals, Move.row, Move.rowOf, Move.size, new, if_true]; exact vals, fun _ => by rw [← binds, ← a.me]⟩, fun l hl ne => ?_, fun _ u hu => ?_⟩
      · rw [if_pos new, ← name, ← binds]
        exact tags b hl ne (List.mem_map.2 ⟨l, by rwa [sets], rfl⟩)
      · refine List.mem_append_right _ (mem_binds.2 ⟨u, a.me ▸ hu, ?_⟩)
        obtain ⟨_, i⟩ := j
        cases new
        rw [ring, a.rid]
        exact congrArg (fun x => (_, poly x _)) vals.symm
  | bindOld live' next me =>
    cases live.run.symm.trans live'.run
    cases run.symm.trans putRun_run
    have b := a.next next
    have old' : j.new = false := a.me ▸ me
    simp only [old', Bool.false_eq_true, if_false] at vals
    refine ⟨_, putRun_run, next, ?_⟩
    cases next with
    | bindNew _ _ me' => cases me.symm.trans me'
    | bindOld =>
      refine ⟨⟨rfl, name, ?_, by simp [old']⟩, fun l hl ne => ?_, by simp [old']⟩
      · simp only [Move.Vals, Move.row, Move.rowOf, Move.size, old', Bool.false_eq_true, if_false]
        exact ⟨congrArg ([·]) vals.1, vals.2⟩
      · rw [if_neg (by simp [old']), ← name]
        exact tags b hl ne (List.mem_map.2 ⟨l, by rw [others]; exact List.mem_filter.2 ⟨hl, decide_eq_true ne.symm⟩, rfl⟩)

theorem ends_binding (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) {seed dealOf}
    (next : ∀ hash, z.Ends D C A S q' (z.atCoin D C A y ⟨seed, dealOf, hash⟩) (z.AtCoin D C A S y ⟨seed, dealOf, hash⟩)) :
    z.Ends D C A S (q + q') (z.atBind D C A y seed dealOf) (z.AtBind D C A S y seed dealOf) := by
  have hH := hD.names
  let b : Board T := ⟨seed, dealOf, z.mine D y⟩
  let Q (t : Pos T → Val T) (j : Role) (r : Run T) := r.step = 4 ∧ r.th = z.th₂ D y seed ∧ z.Vals D y t b j r ∧
    (j.new = true → r.seals = [(j.index, listed (z.K'.all.erase j.index) (z.mine D y j.index))])
  let G (t : Pos T → Val T) (j : Role) (s : State T) := (∀ l ∈ y.olds, j ≠ l → ((y.leaf l j).tagKey, D.H (.tag 3 j l (z.th₂ D y seed) (y.leaf j l).ct
      (if j.new then .seals (listed (z.K'.all.erase j.index) (z.mine D y j.index)) else .empty))) ∈ s.logs.tags) ∧
    (j.new = true → ∀ u ∈ z.K'.all.erase j.index, (saltOf D (z.K'.owner j.index) (z.form D y ⟨true, j.index⟩).rid z.K' u,
      poly (z.row D y t b j) ((z.ring D).pt u)) ∈ s.bound)
  refine Move.Ends.le (Move.Ends.round (q' := q') hA (Acted.doAll fun _ => rfl) (fun r s m => by dsimp only; rw [seen_salts]; rfl)
    (Mid := fun r t w => z.Base D C A S y w ∧ z.Dealt D y t seed dealOf ∧ Just S A z.good y.cast (refused r) ∧ ∀ j ∈ y.cast, z.good j = true →
      (refused r ≠ [] ∧ (S → ∃ x j, A.late x j = true)) ∨ z.Has D S y j (Q t j) w.2.1 ∧ G t j w.2.1) (fun t w r w₁ w₂ h e₁ e₂ _ => ?_) fun r s m => ?_) (by omega)
  · obtain ⟨a, -, fair, -, done⟩ := h.toBase.round hH e₁ e₂ h.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩) (F := fun _ => True)
      (Q := fun j _ => Q t j) (G := G t) (fun j hj g _ => h.runs j hj g) trivial (fun _ _ _ _ => trivial)
      (fun j s s' c a => ⟨fun l hl ne => c.tags (a.1 l hl ne), fun e u hu => c.bound.subset (a.2 e u hu)⟩)
      fun j hj g k s r _ live plays a => h.one hj g live plays a.1 a.2
    exact ⟨a, h.dealt, fair, fun j hj g => (done j hj g).imp (·.2) fun ⟨_, _, c⟩ => c⟩
  have form {j} (g : j ∈ z.G') {M : Type} {a b : M} : (if j ∈ z.G' then a else b) = a := if_pos g
  refine Move.Ends.stopIf (fun t w a => ?_) fun e => ?_
  · obtain ⟨⟨base, -, fair, done⟩, rfl⟩ := a
    refine ⟨base, fair.append fun x hx => ?_⟩
    obtain ⟨⟨_, j⟩, hj, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hj, no⟩ := List.mem_filter.1 hj
    obtain ⟨new, cast⟩ := mem_news.1 hj
    cases new
    refine ⟨cast, fun g => ⟨rfl, (done _ cast g).elim (·.2) fun c => (of_decide_eq_true no ⟨_, form (good_new.1 g), fun u hu k e => ?_⟩).elim⟩⟩
    rw [seen_salts]
    exact List.mem_map.2 ⟨_, c.2.2 rfl u hu, Option.some.inj e⟩
  obtain ⟨e₁, e₂⟩ := List.append_eq_nil_iff.1 e
  have listed' {j} (hj : j ∈ y.S') := not_not.1 (mt decide_eq_true (List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 e₂) ⟨true, j⟩ (mem_news.2 ⟨rfl, mem_S'.1 hj⟩)))
  generalize hs : (fun j u => (Option.map (· u) (if j ∈ z.G' then some (z.mine D y j) else A.seals m j)).getD (Seal.honest (.own 0))) = hash
  have mine {j} (g : j ∈ z.G') : hash j = z.mine D y j := by rw [← hs]; simp only [g, if_true]; rfl
  have entry {i : Role} (g : z.good i = true) : (if i.new then .seals (listed (z.K'.all.erase i.index) (hash i.index)) else .empty : Entry T) =
      if i.new then .seals (listed (z.K'.all.erase i.index) (z.mine D y i.index)) else .empty := by
    obtain ⟨_ | _, i⟩ := i
    exacts [rfl, by rw [mine (good_new.1 g)]]
  subst hs
  refine Move.Ends.blame hH (n := 3) (from_ := y.cast) (fun l i hi => by rw [decide_eq_true_iff, and_iff_right hi]) (fun _ h => h) (fun t w a => ?_)
    ((next _).imp fun t w a => ?_)
  · obtain ⟨⟨base, -, -, done⟩, rfl⟩ := a
    have all (j hj g) := (done j hj g).resolve_left fun c => c.1 e₁
    refine ⟨base, rfl, fun j hj g => ?_, fun i hi g l hl ne => entry g ▸ (all i hi g).2.1 l hl ne⟩
    obtain ⟨r, live, plays, step, -⟩ := (all j (mem_olds.1 hj).2 g).1
    exact ⟨r, live, plays, by simp only [Run.Waits, plays.invite, step, true_or]⟩
  · obtain ⟨⟨⟨base, dealt, -, done⟩, rfl⟩, heard⟩ := a
    have all (j hj g) := (done j hj g).resolve_left fun c => c.1 e₁
    refine ⟨⟨base, dealt, fun j hj u hu k e => ?_, fun j hj g u hu => ⟨congrFun (mine g) u, (all _ (mem_S'.1 hj) (good_new.2 g)).2.2 rfl u hu⟩⟩,
      fun j hj g => (all j hj g).1.imp fun r ⟨a, b, c, d⟩ => ⟨a, b, c, fun new => ?_⟩, heard⟩
    · obtain ⟨x, a, c⟩ := listed' hj
      rw [← seen_salts]
      exact c u hu k (congrArg Seal.salt? ((congrArg (fun o : Option _ => (o.map fun h : ℕ → Seal T => h u).getD (Seal.honest (.own 0))) a).symm.trans e))
    · obtain ⟨_, j⟩ := j
      cases new
      exact (d rfl).trans (congrArg (fun x => [(j, listed _ x)]) (mine (good_new.1 g)).symm)

end KeyMoves
