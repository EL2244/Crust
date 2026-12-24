import Refine.StatelessKeygen.Witness.Run
/-! # Under constant calls, party 0 answers each step of part B -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Common Rust Classical

/-- Party 0 has the view v, the parts of parties 1 and 2, no ban and no final state. -/
structure Ready (p : Party) (v : View) : Prop where
  me : p.disk.me = 0
  view : p.view = some v
  parts : (p.disk.parts 1).isSome ∧ (p.disk.parts 2).isSome
  free : p.disk.lost = false ∧ p.disk.draw = 0
  final : p.final = none
/-- The step s gives a reply of kind k and leaves a view with P. -/
def Goes (p : Party) (s : Step) (k : ℕ) (P : View → Prop) : Prop :=
  ∃ r p' v', env.step p s = (.ok r, p') ∧ r.bytes.head? = some (.ofNat 256 k) ∧ Ready p' v' ∧ P v'
@[simp] theorem M_eq (k p x) : calls.M k p x = zeros 32 := ofFn_zero 32
variable {p : Party} {v : View}
theorem Ready.on (h : Ready p v) (f : View → Out Reply) : env.onView p f = f v := by
  simp [Setting.onView, h.view, Setting.Elsewhere]
theorem Ready.pair (h : Ready p v) (w : View) {i : ℕ} (hi : i = 1 ∨ i = 2) : ∃ k, env.pair p w i = some k := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.parts.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.parts.2
  rcases hi with rfl | rfl <;> simp [Setting.pair, Setting.pairKey, Setting.partsOf, h.me, ha, hb]

def twoDeals : List (Header × Item) := [(header 1, item 96), (header 2, item 96)]
theorem listed (sk σ : Bytes) : Goes (fresh sk σ) (.list list twoDeals [] []) 2 fun _ => True := by
  have op (i : ℕ) (h : i < 4) (n : i ≠ 0) : ∃ b, env.openDeal σ 0 0 (header i) (item 96) = some b ∧ b.length = 96 :=
    ⟨_, if_pos ⟨⟨n, rfl, (keyHash_eq _).symm⟩, valid_header h, by simp [header]⟩, by simp [item]⟩
  obtain ⟨b, e, l⟩ := op 1 (by decide) (by decide)
  obtain ⟨b', e', l'⟩ := op 2 (by decide) (by decide)
  have u : Under list (header 1) := ⟨header 1, by simp [list], rfl, rfl⟩
  have u' : ¬ Under list (header 2) := by simp [Under, list, header]
  have n : needed list 0 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)] := by decide
  have o : (others 1 0).map (1, ·) = [(1, 2), (1, 3)] := by decide
  have o0 : others 0 0 = [1, 2, 3] := by decide
  have s (i) : (header i).src = i := rfl
  obtain ⟨f, ef, g, k⟩ : ∃ f, env.gather σ 0 0 list twoDeals [] [] = f ∧ f.stop list 0 = none ∧
      (f.parts 1).isSome ∧ (f.parts 2).isSome := by
    refine ⟨_, rfl, ?_⟩
    simp only [Setting.gather, twoDeals, List.foldl_cons, List.foldl_nil, Setting.takeDeal, e, e', l, l', u, u',
      (true_deal b).2 l, if_true, not_true, if_false, not_false_eq_true, Found.stop, Option.map_none, Option.none_or, lacking, n, s, o]
    refine ⟨if_pos ?_, by simp [Parts.keep], by simp [Parts.keep]⟩
    simp [Held.putAll, Held.put, Setting.ownBytes, meets]
  have fit : Fit 0 [] := ⟨by simp, by simp⟩
  have el : ¬ env.Elsewhere (fresh sk σ) (env.lambda list) := by simp [Setting.Elsewhere, fresh, Disk.start]
  have ban : ¬ (fresh sk σ).Banned := by simp [Party.Banned, fresh, Disk.start]
  have ef' : env.gather (fresh sk σ).disk.σ (fresh sk σ).disk.me (fresh sk σ).disk.draw list twoDeals []
    (fresh sk σ).prior = f := ef
  have g' : f.stop list (fresh sk σ).disk.me = none := g
  simp only [Goes, Setting.step, Setting.onList, valid_list, fit, el, ban, ef', g', not_true, and_false, if_false, sig_eq]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 k.1
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 k.2
  refine ⟨_, _, _, rfl, rfl, ⟨rfl, rfl, ?_, ⟨rfl, rfl⟩, rfl⟩, trivial⟩
  cases hz : f.parts 3 <;> simp [Party.keep, fresh, Disk.start, o0, hx, hy, hz, Parts.keep]

def nothing : List Fq := .replicate 5635 0
theorem committed (h : Ready p v) : Goes p (.commit none nothing []) 6 (·.o₁ = some nothing) := by
  have ban : ¬ p.Banned := by simp [Party.Banned, h.free.1, h.free.2]
  have fit : Fit 1 [] := ⟨by simp, by simp⟩
  have l : nothing.length = 5635 := List.length_replicate
  simp only [Goes, Setting.step, Setting.onCommit, h.on, ban, fit, l, Option.mem_def, reduceCtorEq, false_and, exists_false,
    or_self, if_false, ne_eq, not_true, sig_eq]
  have k : (if v.o₁ = some nothing then v else { v.forget with o₁ := some nothing }).o₁ = some nothing := by
    split_ifs with c
    exacts [c, rfl]
  generalize (if v.o₁ = some nothing then v else { v.forget with o₁ := some nothing }) = w at k ⊢
  split_ifs
  all_goals exact ⟨_, _, w, rfl, rfl, ⟨h.me, rfl, h.parts, h.free, h.final⟩, k⟩
/-- The windows of the other three parties. -/
def far (r : ℕ) : Window := ⟨r, 0, 5635, [1, 2, 3]⟩
def fars : List Window := [far 0, far 1]
theorem cover_far : Cover fars := by
  refine ⟨fun w m => ?_, by simp [fars, far, Window.places, first, List.range_eq_range']⟩
  simp only [fars, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> exact ⟨(by decide : 0 < 5635), by simp [far], by simp [far]⟩
theorem provers_far : provers fars = [1, 2, 3] := by simp [provers, fars, far, List.range_succ]
theorem proved (h : Ready p v) (o : v.o₁ = some nothing) : Goes p (.prove nothing fars) 7 fun w =>
    w.o₁ = some nothing ∧ w.o₂ = nothing ∧ w.ws = fars ∧ w.proof.isSome := by
  have l : nothing.length = 5635 := List.length_replicate
  simp only [Goes, Setting.step, Setting.onProve, h.on, l, cover_far, o, ne_eq, not_true, reduceCtorEq, or_self, if_false]
  refine ⟨_, _, _, rfl, rfl, ⟨h.me, rfl, h.parts, h.free, h.final⟩, ?_, rfl, rfl, rfl⟩
  split_ifs <;> exact o
def blankProof : Proof := ⟨0, .replicate 30 0⟩
def shown : List Shown := [1, 2, 3].map (·, blankProof, zeros 32, some (zeros 3309))
theorem levels_far (R γ) {h : ℕ} (m : h ∈ [1, 2, 3]) : (claims R γ fars h).c = 14 := by
  have a : (products fars).filter (h ∈ ·.1.1.parties) = products fars := List.filter_eq_self.2 fun x hx => by
    obtain ⟨w, hw, hy⟩ := List.mem_flatMap.1 (List.fst_mem_of_mem_zipIdx hx)
    obtain ⟨i, -, e⟩ := List.mem_map.1 hy
    simp only [fars, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [← e]
    rcases hw with rfl | rfl <;> simpa [far] using m
  have l : (products fars).length = 11270 := by simp [products, fars, far, Window.places]
  simp only [claims, a, l]
  norm_num [Nat.clog]
theorem challenge_ne (x) : calls.challenge x ≠ 1 := fun e => by
  have a := K.coeff_mk (fun i => ((Nunatak.Rule.modq.kept (calls.coin x) 0 i : ℕ) : Fq)) 1 (by norm_num)
  have b := K.coeff_mk (fun i => if i = 0 then 1 else 0) 1 (by norm_num)
  have c : K.mk (fun i => if i = 0 then 1 else 0) = 1 := by simp [K.mk, Fin.sum_univ_succ]
  rw [c, ← e, Calls.challenge, a] at b
  have d : Nunatak.Rule.modq.kept (calls.coin x) 0 1 = 65793 := by
    have c (n) : Nunatak.Rule.modq.value (calls.coin x) n = 65793 := (by decide : 1 + 256 * 1 + 65536 * (1 % 128) = 65793)
    rw [Nunatak.Rule.kept, c]
  rw [d, if_neg (by decide)] at b
  exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 b) (by norm_num [q])
theorem ends_far (k R ctx) {h : ℕ} (m : h ∈ [1, 2, 3]) : ∃ e, calls.ends k 0 R ctx fars h blankProof = .ok e ∧ e.length = 48 := by
  unfold Calls.ends
  dsimp only
  rw [if_neg (by simp [levels_far R _ m, blankProof, challenge_ne])]
  exact ⟨_, rfl, by simp [K.values, first]⟩
theorem ended' (h : Ready p v) (o : v.o₁ = some nothing ∧ v.o₂ = nothing ∧ v.ws = fars ∧ v.proof.isSome) :
    Goes p (.ends shown) 10 fun w => w.o₁ = some nothing ∧ w.o₂ = nothing ∧ w.ws = fars ∧
      w.proofs = .replicate 3 blankProof ∧ w.ends.length = 144 := by
  obtain ⟨own, ho⟩ := Option.isSome_iff_exists.1 o.2.2.2
  obtain ⟨a, ea, la⟩ := ends_far (env.seeds v) (env.rounds 0 v) v.ctx (h := 1) (by simp)
  obtain ⟨b, eb, lb⟩ := ends_far (env.seeds v) (env.rounds 0 v) v.ctx (h := 2) (by simp)
  obtain ⟨c, ec, lc⟩ := ends_far (env.seeds v) (env.rounds 0 v) v.ctx (h := 3) (by simp)
  have m : shown.mapM (fun x => env.ends (env.seeds v) 0 (env.rounds 0 v) v.ctx fars x.1 x.2.1) = .ok [a, b, c] := by
    simp only [shown, List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, env_calls, ea, eb, ec]; rfl
  have x : ∃ own ∈ v.proof, shown.map (·.1) = provers fars ∧ ∀ x ∈ shown, x.1 = 0 → x.2.1 = own :=
    ⟨own, ho, provers_far.symm, by simp [shown]⟩
  simp only [Goes, Setting.step, Setting.onEnds, h.on, h.me, o.2.2.1, x, m, not_true, if_false]
  rw [if_neg (by simp [shown])]
  exact ⟨_, _, _, rfl, rfl, ⟨h.me, rfl, h.parts, h.free, h.final⟩, o.1, o.2.1, rfl, rfl, by simp [la, lb, lc]⟩

theorem line01 (u w : List Fq) (x : Fq) : line 0 u 1 w x = List.zipWith (fun y z => (2 - x) * y + (x - 1) * z) u w := by
  have a : weight [0, 1] 0 x = 2 - x := by simp [weight, point]; ring
  have b : weight [0, 1] 1 x = x - 1 := by simp [weight, point]
  rw [line, a, b]
/-- The vector of party 1 that puts zeros at each prover's point in its block. -/
def beside (e : List Fq) : List Fq := e.zipIdx.map fun x => x.1 * ((x.2 / 48 : ℕ) : Fq) / ((x.2 / 48 + 1 : ℕ) : Fq)
def shownEnds (e : List Fq) : List (ℕ × List Fq × Bytes) :=
  [(1, beside e, zeros 32), (2, line 0 e 1 (beside e) (point 2), zeros 32)]
theorem passes_far (γ) {e : List Fq} (l : e.length = 144) {held : ℕ → Option (List Fq)} (h0 : held 0 = some e)
    (h1 : held 1 = some (beside e)) (h2 : held 2 = some (line 0 e 1 (beside e) (point 2))) {o : ℕ → List Fq}
    (ho : ∀ r, o r = nothing) : Passes 0 γ fars (.replicate 3 blankProof) held o := by
  have lb : e.length = (beside e).length := by simp [beside]
  have on (i z) (a : held i = some z) (b : line 0 e 1 (beside e) (point i) = z) : OnLine held 0 1 i :=
    ⟨_, h0, _, h1, _, a, lb, b⟩
  have on0 := on 0 _ h0 (List.ext_getElem (by simp [line01, ← lb]) fun i _ _ => by simp [line01, point]; ring)
  have on1 := on 1 _ h1 (List.ext_getElem (by simp [line01, ← lb]) fun i _ _ => by
    simp only [line01, point, List.getElem_zipWith]; push_cast; ring)
  have on2 := on 2 _ h2 rfl
  have fit : fitted held = some (0, 1) := by
    rw [fitted, List.find?_cons_of_pos]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.countP_cons, on0, on1, on2,
      decide_true, if_true, decide_eq_true_eq]
    omega
  have el (k j : ℕ) (hk : k < 3) (hj : j < 3) : element ((line 0 e 1 (beside e) (point (k + 1)))[·]!) (3 * k + j) = 0 := by
    rw [element, K.mk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := i.isLt
    have n : 16 * (3 * k + j) + i.val < e.length := by omega
    have d : (16 * (3 * k + j) + i.val) / 48 = k := by omega
    have nz : ((k + 1 : ℕ) : Fq) ≠ 0 := fun z => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 z); norm_num [q] at this; omega
    have : (line 0 e 1 (beside e) (point (k + 1)))[16 * (3 * k + j) + i.val]! = 0 := by
      rw [getElem!_pos _ _ (by simp [line01, ← lb, n])]
      simp only [line01, List.getElem_zipWith, beside, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, d, point]
      push_cast at nz ⊢
      field_simp
      ring
    simp only [this, map_zero, zero_mul]
  refine ⟨cover_far, by simp [provers_far], ⟨_, fit, on0, _, h0, _, h1, by simp [provers_far, l], fun x m => ?_⟩, ?_⟩
  · simp only [provers_far, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact (congrArg (· * _) (el 0 0 (by decide) (by decide))).trans ((zero_mul _).trans (el 0 2 (by decide) (by decide)).symm)
    · exact (congrArg (· * _) (el 1 0 (by decide) (by decide))).trans ((zero_mul _).trans (el 1 2 (by decide) (by decide)).symm)
    · exact (congrArg (· * _) (el 2 0 (by decide) (by decide))).trans ((zero_mul _).trans (el 2 2 (by decide) (by decide)).symm)
  · rw [List.sum_eq_zero (l := (products fars).map _) fun x m => ?_]
    · simp [blankProof]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 m
      have : (o y.1.1.round)[y.1.2]! = 0 := by
        rw [ho, nothing, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
      rw [this]
      exact mul_eq_zero_of_right _ (map_zero _)
theorem cubed (h : Ready p v) (o : v.o₁ = some nothing ∧ v.o₂ = nothing ∧ v.ws = fars ∧
    v.proofs = .replicate 3 blankProof ∧ v.ends.length = 144) :
    Goes p (.cubes (sigs [0, 1, 2]) (shownEnds v.ends)) 11 fun w =>
      w.o₁ = some nothing ∧ w.o₂ = nothing ∧ w.cubes.length = 5655 := by
  obtain ⟨k1, e1⟩ := h.pair v (.inl rfl)
  obtain ⟨k2, e2⟩ := h.pair v (.inr rfl)
  have a (x) : env.Enough 3 "commit" x (sigs [0, 1, 2]) := enough _ _ (by simp) (by simp) le_rfl
  have n : v.ends ≠ [] := fun e => by simpa [e] using o.2.2.2.2
  simp only [Goes, Setting.step, Setting.onCubes, h.on, h.me, a, n, not_true, or_self, if_false]
  rw [if_neg (not_not.2 ?_)]
  · exact ⟨_, _, _, rfl, rfl, ⟨rfl, rfl, h.parts, h.free, h.final⟩, o.1, o.2.1, by
      simp only [first, List.length_append, List.length_map, List.length_range]⟩
  rw [o.2.2.1, o.2.2.2.1]
  refine passes_far _ o.2.2.2.2 (by simp) ?_ ?_ fun r => ?_
  · simp [shownEnds, e1, Calls.endsMac]
  · simp [shownEnds, e2, Calls.endsMac]
  · split_ifs
    exacts [by rw [o.1]; rfl, o.2.1]

theorem opens (h : Ready p v) (kd s U) {own w : List Fq} (l : w.length = own.length) :
    env.opening 0 (env.pair p v) kd s U own (1, w) (four fun _ => zeros 32) = .ok (line 0 own 1 w 0) := by
  obtain ⟨k1, e1⟩ := h.pair v (.inl rfl)
  obtain ⟨k2, e2⟩ := h.pair v (.inr rfl)
  have o0 : others 0 0 = [1, 2, 3] := by decide
  rw [Calls.opening, if_neg (by simp [l]), if_neg]
  simp only [o0, List.countP_cons, e1, e2, Calls.openMac, env_calls, M_eq, four, not_lt]
  simp [List.range_succ]
/-- The vector of party 1 on whose line with u the value at 0 is x. -/
def aiming (u x : List Fq) : List Fq := List.zipWith (fun a b => 2 * a - b) u x
theorem aimed {u x : List Fq} (l : x.length = u.length) : line 0 u 1 (aiming u x) 0 = x :=
  List.ext_getElem (by simp [line01, aiming, l]) fun i _ _ => by simp [line01, aiming]
theorem image {ρ : Bytes} (e : Expands ρ) (s) : ∃ t, imageOf ρ s = .ok t ∧ t.length = 1536 := ⟨_, if_pos e, List.length_ofFn⟩
theorem keyed (h : Ready p v) {y : List Fq} {f} (l : y.length = v.cubes.length) (ef : factors (y.take 5635) = .ok f)
    (ex : Expands (rhoOf (y.drop 5635))) (o : v.o₁ = some nothing ∧ v.o₂ = nothing ∧ v.cubes.length = 5655) :
    Goes p (.key (1, aiming v.cubes y) (four fun _ => zeros 32)) 11 fun w =>
      w.o₁ = some nothing ∧ w.o₂ = nothing ∧ w.o₃ = y ∧ w.t.length = 1536 := by
  have n : v.cubes ≠ [] := fun e => by simpa [e] using o.2.2
  have la : (aiming v.cubes y).length = v.cubes.length := by rw [aiming, List.length_zipWith, l, min_self]
  obtain ⟨t, et, lt⟩ := image ex (keyFrom f (env.rounds 0 v 0).x (env.rounds 0 v 1).x)
  simp only [Goes, Setting.step, Setting.onKey, h.on, h.me, n, if_false, opens h _ _ _ la, aimed l, bind, Except.bind, ef, et,
    pure, Except.pure]
  exact ⟨_, _, _, rfl, rfl, ⟨h.me, rfl, h.parts, h.free, h.final⟩, o.1, o.2.1, rfl, lt⟩
theorem signed (h : Ready p v) {x : List Fq} (lx : x.length = 20)
    (o : v.o₁ = some nothing ∧ v.o₂ = nothing ∧ v.o₃ = .replicate 5635 1 ++ x ∧ v.t.length = 1536) :
    ∃ r p', env.step p (.final (1, aiming v.t (.replicate 1536 0)) (four fun _ => zeros 32)) = (.ok r, p') ∧
      r.bytes.head? = some (.ofNat 256 12) ∧ p'.final.isSome := by
  have l : (List.replicate 1536 (0 : Fq)).length = v.t.length := by rw [List.length_replicate, o.2.2.2]
  have n : v.t ≠ [] := fun e => by simpa [e] using o.2.2.2
  have la : (aiming v.t (.replicate 1536 0)).length = v.t.length := by rw [aiming, List.length_zipWith, l, min_self]
  obtain ⟨g, eg⟩ := factors_ones (n := 5635) (by norm_num)
  have t : (replies x)[2]!.take 5635 = .replicate 5635 1 := List.take_left' List.length_replicate
  obtain ⟨f, ef⟩ : ∃ f, env.derive v.list v.bytes (replies x) = .ok f := by
    simp only [Setting.derive, replies_fit lx, not_true, if_false, t, eg]; exact ⟨_, rfl⟩
  have r : [v.o₁.getD [], v.o₂, v.o₃, List.replicate 1536 0] = replies x := by rw [o.1, o.2.1, o.2.2.1]; rfl
  simp only [Setting.step, Setting.onFinal, h.on, h.me, n, if_false, opens h _ _ _ la, aimed l, bind, Except.bind, r, ef, pure,
    Except.pure, Setting.ending, h.final, sig_eq, Option.mem_def, reduceCtorEq, false_and, exists_false]
  exact ⟨_, _, rfl, rfl, rfl⟩

end Refine.StatelessKeygen.Witness
