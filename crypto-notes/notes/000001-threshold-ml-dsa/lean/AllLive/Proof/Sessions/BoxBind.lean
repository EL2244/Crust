import AllLive.Proof.Sessions.BoxEasy
/-! # The box's answer to a binding, and the tie after it -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} {g : Tbl G} {b : Fixed G} {γ : Dig} {s : Front G} {K : Kept G} {E : List (Entry G.r)}
  {cs : List (Content G.r)}

/-- The content after party `i` binds it with the nonces `y`. -/
def joined (g : Tbl G) (b : Fixed G) (c : Content G.r) (i : G.Party) (off : G.r.Wraps) (y : Fin G.r.K → Pair) : Content G.r :=
  let p (k : Fin G.r.K) := steerAt G.r g.f b.k.a.2 b.k.t (List.ofFn c.mu) (G.r.opened (off k + cellsOf b.k.a.2 y k))
  if ∀ j ∉ G.C, (update c.y i (some y) j).isSome then { c with y := update c.y i (some y), picks := some p }
  else { c with y := update c.y i (some y) }
theorem run_bound {m : ℕ} {c i} (off) (hc : cs[m]? = some c) (lost : ¬ b.k.lost) (hi : i ∉ G.C) (new : c.y i = none)
    (room : Held.Room G.qs cs i) (sp : ¬ c.spoilt) : run g (Outer.inner (.bind m i off)) (below b cs) =
    (each G.r.K fun _ => nonceLaw G.r).map fun y => (some (cellsOf b.k.a.2 y), below b (cs.set m (joined g b c i off y))) := by
  rw [run_inner]
  have hc' : (below b cs).contents[m]? = some c := hc
  simp only [Held.answer, hc']
  erw [if_pos ⟨lost, hi, new, room⟩]
  show (each G.r.K fun _ => nonceLaw G.r).bind _ = _
  refine congrArg _ (funext fun y => ?_)
  simp only [sp, Bool.false_eq_true, not_false_eq_true, true_and, if_false, joined, comp_apply]
  show fixed g.f (if ∀ j ∉ G.C, (update c.y i (some y) j).isSome then _ else _) = _
  split_ifs
  · rw [fixed_eval]
    · simp only [eval_bind, eval_each, eval_map, eval_pure, Inner.challenges]; rfl
    · exact noDraw_bind (noDraw_each fun _ => noDraw_each fun _ => noDraw_call _) fun _ =>
        noDraw_bind (noDraw_each fun _ => noDraw_map _ (noDraw_each fun _ => noDraw_map _ (noDraw_call _))) fun _ => trivial
  · rfl
theorem joined_y (c : Content G.r) (i off y) : (joined g b c i off y).y = update c.y i (some y) := by unfold joined; dsimp only; split_ifs <;> rfl
theorem joined_rest (c : Content G.r) (i off y) : let c' := joined g b c i off y
    c'.mu = c.mu ∧ c'.spoilt = c.spoilt ∧ c'.flags = c.flags ∧ c'.asked = c.asked := by
  unfold joined; dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- What holds of an entry and its content just before party `i` binds the session `e`. -/
structure Ready (g : Tbl G) (b : Fixed G) (γ : Dig) (K : Kept G) (i : G.Party) (e : Session G.r) (x : Entry G.r) (c : Content G.r) : Prop where
  name : x.ssid = e.ssid
  mu : List.ofFn c.mu = e.mu
  opened : ∀ j a e', (j, a, e') ∈ K.opened → e'.ssid = e.ssid →
    e' = e ∧ j ≠ i ∧ c.y j = some a.y ∧ x.pads j = a.sw - cellsOf b.k.a.2 a.y
  bound : ∀ j, (c.y j).isSome → Opened K j e.ssid
  picks : c.picks = none
  spoilt : ¬ c.spoilt
  flags : ∀ j, c.flags j = none ∧ c.asked j = none
  untested : ∀ j, ¬ Tested K j e.ssid
theorem Ready.new {i e x c} (h : Ready g b γ K i e x c) : c.y i = none := by
  by_contra n
  obtain ⟨a, e', o, q⟩ := h.bound i (Option.isSome_iff_ne_none.2 n)
  exact (h.opened _ _ _ o q).2.1 rfl
/-- The pads that the layer reads at a binding. -/
def othersAt (g : Tbl G) (γ : Dig) (i : G.Party) (e : Session G.r) (x : Entry G.r) (j : G.Party) : G.r.Wraps :=
  if j = i then 0 else if j ∈ G.C then g (.pads γ j (e.cms j)) else x.pads j
theorem sum_full {i e x} (hi : i ∉ G.C) (p : G.r.Wraps) :
    ∑ j, full g γ { x with pads := update x.pads i p } e j = ∑ j, othersAt g γ i e x j + p := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (othersAt g γ i e x) (mem_univ i)]
  simp only [full, othersAt, hi, if_false, if_true, update_self, zero_add]
  rw [add_comm]
  exact congrArg (· + p) (sum_congr rfl fun j hj => by simp only [(mem_erase.1 hj).1, if_false, update_of_ne (mem_erase.1 hj).1])
theorem Ready.both {i e x c} (h : Ready g b γ K i e x c) (hi : i ∉ G.C) (a : Tok G.r) {s' : Front G}
    (se : ∀ k j, (K.sent (e.ssid, k) j).isSome → Tested K j e.ssid)
    (st : ∀ (n : ℕ) j gid a' e' lb picks bits, s'.states[n]? = some (j, gid, .flagged a' e' lb picks bits) → Tested K j e'.ssid) :
    Both g b γ s' (K.write b.k.a.2 γ i a e) { x with pads := update x.pads i (a.sw - cellsOf b.k.a.2 a.y) }
      (joined g b c i (e.sum - ∑ j, othersAt g γ i e x j - a.sw) a.y) := by
  obtain ⟨r1, r2, r3, r4⟩ := joined_rest (g := g) (b := b) c i (e.sum - ∑ j, othersAt g γ i e x j - a.sw) a.y
  have none' (k j) : K.sent (e.ssid, k) j = none := by
    by_contra n; exact h.untested j (se k j (Option.isSome_iff_ne_none.2 n))
  have only {j a' e'} (o : (j, a', e') ∈ (K.write b.k.a.2 γ i a e).opened) (q : e'.ssid = x.ssid) : e' = e :=
    (List.mem_cons.1 o).elim (fun o => by cases o; rfl) fun o => (h.opened _ _ _ o (q.trans h.name)).1
  refine ⟨fun j a' e' o q => ?_, fun j hj => ?_, ⟨i, a, e, List.mem_cons_self .., h.name.symm⟩, fun p hp => ?_, fun hp => ?_,
    fun f => (h.spoilt (r2 ▸ f)).elim, fun j f => by simp [r3, (h.flags j).1] at f, fun j f => by simp [r4, (h.flags j).2] at f,
    fun n j gid a' e' lb picks bits x' q => (h.untested j ?_).elim, fun j k => ?_, fun j k z v x' => ?_⟩
  · rw [r1, joined_y, only o q]
    rcases List.mem_cons.1 o with o | o
    · cases o; exact ⟨h.mu, update_self .., update_self ..⟩
    · obtain ⟨-, ne, y, p⟩ := h.opened _ _ _ o (q.trans h.name)
      exact ⟨h.mu, (update_of_ne ne ..).trans y, (update_of_ne ne ..).trans p⟩
  · rw [joined_y] at hj
    by_cases q : j = i
    · exact ⟨a, e, q ▸ List.mem_cons_self .., h.name.symm⟩
    · obtain ⟨a', e', o, q'⟩ := h.bound j (by rwa [update_of_ne q] at hj)
      exact ⟨a', e', List.mem_cons_of_mem _ o, q'.trans h.name.symm⟩
  · rw [joined_y]; unfold joined at hp; dsimp only at hp; split_ifs at hp with all
    · refine ⟨all, fun j a' e' o q => ?_⟩
      rw [only o q, ← Option.some.inj hp]
      funext k
      have := congrFun (sum_full (g := g) (γ := γ) (e := e) (x := x) hi (a.sw - cellsOf b.k.a.2 a.y)) k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply] at this
      simp only [picksAt, h.mu, this, Pi.sub_apply, Finset.sum_apply]
      congr 2; abel
    · simp [h.picks] at hp
  · rw [joined_y]; unfold joined at hp; dsimp only at hp; split_ifs at hp with all
    push Not at all
    obtain ⟨j, hj, n⟩ := all
    exact ⟨j, hj, by simpa using n⟩
  · exact h.name ▸ q ▸ st _ _ _ _ _ _ _ _ x'
  · show (K.sent (x.ssid, k) j).isSome ↔ _
    simp [h.name, none', r4, (h.flags j).2]
  · have : K.sent (x.ssid, k) j = some (z, v) := x'
    simp [h.name, none'] at this
theorem countP_set {δ : Type} {l : List δ} {m : ℕ} {x y : δ} (p : δ → Bool) (h : l[m]? = some x) :
    (l.set m y).countP p + (p x).toNat = l.countP p + (p y).toNat := by
  induction l generalizing m with
  | nil => cases h
  | cons a l ih =>
    cases m with
    | zero => cases h; simp only [List.set_cons_zero, List.countP_cons]; cases p x <;> cases p y <;> simp
    | succ m => have := ih (m := m) h; simp only [List.set_cons_succ, List.countP_cons]; omega
/-- The tie after a binding, from lists `E` and `cs` that hold the session at place `m`. -/
theorem tie_bound {n m : ℕ} {i gid a e x c ctx msg} {K₁ : Kept G} (R : Records g b γ s K₁) (hγ : γ = gidOf g s) (hi : i ∉ G.C)
    (len : cs.length = E.length) (once : (E.map (·.ssid)).Nodup) (cover : ∀ j d, Opened K₁ j d → d ∈ E.map (·.ssid))
    (sent : ∀ d k j, (K₁.sent (d, k) j).isSome → Tested K₁ j d)
    (room : ∀ j, cs.countP (fun c => (c.y j).isSome) ≤ s.bound.countP (·.1 = j))
    (hx : E[m]? = some x) (hc : cs[m]? = some c) (rd : Ready g b γ K₁ i e x c)
    (both : ∀ (m' : ℕ) x' c', m' ≠ m → E[m']? = some x' → cs[m']? = some c' → Both g b γ s K₁ x' c') :
    Tie g (b, s.bind n i gid a e ctx msg, K₁.write b.k.a.2 γ i a e)
      (E.set m { x with pads := update x.pads i (a.sw - cellsOf b.k.a.2 a.y) })
      (cs.set m (joined g b c i (e.sum - ∑ j, othersAt g γ i e x j - a.sw) a.y)) := by
  have st (n' : ℕ) j gd a' e' lb picks bits (h : (s.bind n i gid a e ctx msg).states[n']? = some (j, gd, .flagged a' e' lb picks bits)) :
      s.states[n']? = some (j, gd, .flagged a' e' lb picks bits) := (put_cases (s := s) h).elim (fun y => nomatch y.2) (·.2)
  have ids := map_set_ssid (e' := { x with pads := update x.pads i (a.sw - cellsOf b.k.a.2 a.y) }) hx rfl
  refine ⟨by simp only [List.length_set, len], by rwa [ids], fun j d ⟨a', e', o, q⟩ => ?_, sent, fun j => ?_,
    fun m' x' c' hx' hc' => ?_⟩
  · rw [ids]
    rcases List.mem_cons.1 o with o | o
    · cases o; exact List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rd.name.trans q⟩
    · exact cover j d ⟨a', e', o, q⟩
  · have := countP_set (y := joined g b c i (e.sum - ∑ j, othersAt g γ i e x j - a.sw) a.y) (fun c => (c.y j).isSome) hc
    have r := room j
    simp only [joined_y] at this
    show _ ≤ List.countP _ (_ :: s.bound)
    rw [List.countP_cons]
    by_cases q : j = i
    · subst q; simp only [update_self, Option.isSome_some, Bool.toNat_true, decide_true, if_true] at this ⊢; omega
    · rw [update_of_ne q] at this; omega
  · subst hγ
    rcases set_cases hx' with ⟨rfl, rfl⟩ | ⟨ne, hx'⟩
    · obtain rfl := ((set_cases hc').resolve_right fun y => y.1 rfl).2
      refine rd.both hi a (fun k j => sent _ k j) fun n' j gd a' e' lb picks bits h => ?_
      obtain ⟨-, -, -, -, o, y, -⟩ := R.state _ _ _ _ (st _ _ _ _ _ _ _ _ h)
      exact ⟨a', e', o, y, rfl⟩
    · have B := both m' x' c' ne hx' ((set_cases hc').resolve_left fun y => ne y.1).2
      have far : e.ssid ≠ x'.ssid := fun q => ne (place_eq once hx' hx (q.symm.trans rd.name.symm))
      have old {j a' e'} (o : (j, a', e') ∈ (K₁.write b.k.a.2 (gidOf g s) i a e).opened) (q : e'.ssid = x'.ssid) : (j, a', e') ∈ K₁.opened :=
        (List.mem_cons.1 o).resolve_left fun o => by cases o; exact far q
      have up {j} : Opened K₁ j x'.ssid → Opened (K₁.write b.k.a.2 (gidOf g s) i a e) j x'.ssid :=
        fun ⟨a', e', o, q⟩ => ⟨a', e', List.mem_cons_of_mem _ o, q⟩
      exact ⟨fun j a' e' o q => B.opened j a' e' (old o q) q, fun j h => up (B.bound j h), B.made.imp fun _ => up,
        fun p hp => ⟨(B.picks p hp).1, fun j a' e' o q => (B.picks p hp).2 j a' e' (old o q) q⟩, B.waiting, B.spoilt, B.flags, B.asked,
        fun n' j gd a' e' lb picks bits h => B.live n' j gd a' e' lb picks bits (st _ _ _ _ _ _ _ _ h), B.sent, B.value⟩
end AllLive.Proof.Boxed
