import RangeKeys.Proof.GuessEval
/-! # The relation between the two runs -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} (g : Cells G) (a : Rho × Mat) (τ : Fin G.U)

def Held (s : State G) (π : Plan G) : Prop := ∃ l, s.HoldsPlan τ l π
/-- The lot at which the signer stands. -/
def target (π : Plan G) (w : Option ℕ) : Label G := (τ, π.place w (π.first w))
/-- A lot that the signer never takes. -/
def Free (s : State G) (e : Label G) : Prop := e.1 ≠ τ ∨ (∃ l d, s.HoldsDeal τ l d ∧ d.Spare e.2.1 e.2.2) ∨
  ∃ π w i, Held τ s π ∧ π.Uses w ∧ e = (τ, π.place w i) ∧ i ≠ π.first w
def Planted (s : State G) (u : Shown G) (e : Label G) : Prop :=
  ∃ π w, Held τ s π ∧ π.Uses w ∧ e = target τ π w ∧ u e ≠ none
def padAt (u : Shown G) (π : Plan G) (w : Option ℕ) (i : Fin G.D) : Cover G :=
  if (π.place w i).1 ∈ G.C then g (.inr (.pad (τ, π.place w i) (π.deal.cm (π.place w i).1 (π.place w i).2)))
  else (u (τ, π.place w i)).elim 0 (·.2)
def total (u : Shown G) (π : Plan G) (w : Option ℕ) : Cover G := ∑ i, padAt g τ u π w i
def Full (u : Shown G) (π : Plan G) (w : Option ℕ) : Prop := ∀ i, (π.place w i).1 ∉ G.C → u (τ, π.place w i) ≠ none
def dig (pk : PK) (msg : Bytes) : Bytes := take 64 (gH g (take 64 (gH g pk.encode) ++ msg))
def chal (mu : Bytes) (x : Pad G.b) : Fin 256 → ℤ :=
  sampleInBall (gH g (take 48 (gH g (mu ++ w1Encode (steered G.R a.2 (dec x))))))
structure Rel (s : State G) (u : Shown G) (T : Vecs G) (st : Signs G) (T' : Vecs G) : Prop where
  inv : Inv a s
  same : ∀ e, T e = T' e ∨ Planted τ s u e
  read : ∀ e, T e ≠ none ∨ u e ≠ none → Free τ s e ∨ Planted τ s u e
  honest : ∀ e, u e ≠ none → e.2.1 ∉ G.C
  key : ∀ π, Held τ s π → u (target τ π none) ≠ none → Full τ u π none ∧
    st.t = some (π.sum - (total g τ u π none).1) ∧ T (target τ π none) = some st.s ∧ st.r = 0
  keyed : st.t ≠ none → ∃ π, Held τ s π ∧ u (target τ π none) ≠ none
  slot : ∀ π v, Held τ s π → v < π.size → u (target τ π (some v)) ≠ none → Full τ u π (some v) ∧
    ∃ l r x, s.HoldsRequest τ l π v r ∧ T (target τ π (some v)) = some x ∧
      st.sessions v = some ⟨r.mu, chal g a r.mu (r.sum - (total g τ u π (some v)).2), x.1, 0⟩
  slotted : ∀ v, st.sessions v ≠ none → ∃ π, Held τ s π ∧ v < π.size ∧ u (target τ π (some v)) ≠ none
  t : ∀ l t, (s.proc τ l).t = some t → st.t = some t
  mu : ∀ l v r t, (s.proc τ l).req v = some r → (s.proc τ l).t = some t → r.mu = dig g (PK.of a t) r.msg
  known : ∀ l v c, (s.proc τ l).known v = some c → ∃ e, st.sessions v = some e ∧ e.c = c
variable {g a τ} {E : Fin G.f ↪ Party G} {n : ℕ} {s s' : State G} {u u' : Shown G} {T T' U U' : Vecs G} {st : Signs G}
  {π π' : Plan G} {w w' : Option ℕ} {e : Label G}

theorem uses_none (π : Plan G) : π.Uses none := fun _ h => by simp at h
theorem uses_some {v : ℕ} : π.Uses (some v) ↔ v < π.size := ⟨fun h => h v rfl, fun h _ e => Option.some.inj e ▸ h⟩
theorem Held.mono (h : Held τ s π) (le : s.Le s') : Held τ s' π := h.imp fun _ => le.holdsPlan
theorem Free.mono (h : Free τ s e) (le : s.Le s') : Free τ s' e :=
  h.imp_right (Or.imp (fun ⟨l, d, x, y⟩ => ⟨l, d, le.holdsDeal x, y⟩) fun ⟨π, w, i, x, y⟩ => ⟨π, w, i, x.mono le, y⟩)
/-- Shown lots stay as they are. -/
def Stays (u u' : Shown G) : Prop := ∀ e y, u e = some y → u' e = some y
theorem Stays.ne (h : Stays u u') (x : u e ≠ none) : u' e ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 x; simp [h e y hy]
theorem Planted.mono (h : Planted τ s u e) (le : s.Le s') (k : Stays u u') : Planted τ s' u' e :=
  let ⟨π, w, x, y, z, t⟩ := h; ⟨π, w, x.mono le, y, z, k.ne t⟩
theorem Full.mono (h : Full τ u π w) (k : Stays u u') : Full τ u' π w := fun i hi => k.ne (h i hi)
theorem Full.total (h : Full τ u π w) (k : Stays u u') : total g τ u' π w = total g τ u π w :=
  sum_congr rfl fun i _ => by
    unfold padAt; split
    · rfl
    · rename_i hi; obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h i hi); rw [hy, k _ y hy]
variable (hG : G.Fit E n)
include hG
theorem Held.unique (h : Held τ s π) (h' : Held τ s π') : π = π' :=
  let ⟨l, x⟩ := h; let ⟨l', y⟩ := h'; (agree G E n hG s τ l l').2.1 _ _ x y
theorem Held.layout (i : Inv a s) (h : Held τ s π) (hw : π.Uses w) : (∃ i, (π.place w i).1 ∉ G.C) ∧
    ∀ i, (π.place w i).1 ∈ π.deal.counted ∧ ¬ π.deal.Spare (π.place w i).1 (π.place w i).2 ∧
    (((π.place w i).2.val < G.ks) ↔ w = none) ∧ ∀ w' i', π.Uses w' → π.place w i = π.place w' i' → w = w' ∧ i = i' :=
  let ⟨_, x⟩ := h; RangeKeys.layout G E n hG π (i.plan_ok x.1).2.1 (i.plan_ok x.1).2.2.1 w hw
theorem Held.first_honest (i : Inv a s) (h : Held τ s π) (hw : π.Uses w) : (π.place w (π.first w)).1 ∉ G.C := by
  have := (h.layout hG i hw).1
  rw [Plan.first, dif_pos this]; exact Fin.find_spec this
theorem Held.not_free (i : Inv a s) (h : Held τ s π) (hw : π.Uses w) : ¬ Free τ s (target τ π w) := by
  rintro (x | ⟨l, d, x, y⟩ | ⟨π', w', j, x, y, z, t⟩)
  · exact x rfl
  · obtain ⟨l', h'⟩ := h
    rw [i.plan_deal hG h'.1 x] at y
    exact ((Held.layout hG i ⟨l', h'⟩ hw).2 _).2.1 y
  · obtain rfl := h.unique hG x
    obtain ⟨rfl, e⟩ := ((h.layout hG i hw).2 _).2.2.2 w' j y (congrArg Prod.snd z)
    exact t e.symm
theorem Held.target_inj (i : Inv a s) (h : Held τ s π) (hw : π.Uses w) (hw' : π.Uses w') (e : target τ π w = target τ π w') :
    w = w' := (((h.layout hG i hw).2 _).2.2.2 w' _ hw' (congrArg Prod.snd e)).1
theorem Planted.not_free (i : Inv a s) (h : Planted τ s u e) : ¬ Free τ s e :=
  let ⟨_, _, x, y, z, _⟩ := h; z ▸ x.not_free hG i y
/-- A step of the parties keeps the relation, given its clauses on processes. -/
theorem Rel.state (h : Rel g a τ s u T st T') (le : s.Le s') (i : Inv a s')
    (ht : ∀ l t, (s'.proc τ l).t = some t → st.t = some t)
    (hm : ∀ l v r t, (s'.proc τ l).req v = some r → (s'.proc τ l).t = some t → r.mu = dig g (PK.of a t) r.msg)
    (hk : ∀ l v c, (s'.proc τ l).known v = some c → ∃ e, st.sessions v = some e ∧ e.c = c) : Rel g a τ s' u T st T' := by
  have k : Stays u u := fun _ _ => id
  have back {π w} (x : Held τ s' π) (y : π.Uses w) (z : u (target τ π w) ≠ none) : Held τ s π := by
    rcases h.read _ (.inr z) with f | ⟨π', w', x', -⟩
    · exact absurd (f.mono le) (x.not_free hG i y)
    · exact (x'.mono le).unique hG x ▸ x'
  exact ⟨i, fun e => (h.same e).imp_right (·.mono le k), fun e x => (h.read e x).imp (·.mono le) (·.mono le k), h.honest,
    fun π x z => h.key π (back x (uses_none π) z) z, fun x => (h.keyed x).imp fun _ y => ⟨y.1.mono le, y.2⟩,
    fun π v x y z => (h.slot π v (back x (uses_some.2 y) z) y z).imp_right
      fun ⟨l, r, x, b, c⟩ => ⟨l, r, x, le.holdsRequest b, c⟩,
    fun v x => (h.slotted v x).imp fun _ y => ⟨y.1.mono le, y.2⟩, ht, hm, hk⟩
theorem Rel.agree_free (h : Rel g a τ s u T st T') : Tracks (Free τ s) T T' T T' :=
  ⟨fun e f => (h.same e).resolve_right fun p => p.not_free hG h.inv f, fun _ _ => ⟨rfl, rfl⟩⟩
/-- What code on free lots does to the lots shown. -/
def Shows (τ : Fin G.U) (s : State G) (u u' : Shown G) : Prop :=
  Stays u u' ∧ ∀ e, u' e ≠ none → u e ≠ none ∨ (Free τ s e ∧ e.2.1 ∉ G.C)
/-- Code on free lots keeps the relation. -/
theorem Rel.free (h : Rel g a τ s u T st T') (k : Shows τ s u u') (tr : Tracks (Free τ s) T T' U U') :
    Rel g a τ s u' U st U' := by
  have back {π w} (x : Held τ s π) (y : π.Uses w) (z : u' (target τ π w) ≠ none) :
      u (target τ π w) ≠ none ∧ U (target τ π w) = T (target τ π w) :=
    have nf := x.not_free hG h.inv y
    ⟨(k.2 _ z).resolve_right fun f => nf f.1, (tr.2 _ nf).1⟩
  refine ⟨h.inv, fun e => ?_, fun e x => ?_, fun e x => (k.2 e x).elim (h.honest e) And.right, fun π x z => ?_,
    fun x => (h.keyed x).imp fun _ y => ⟨y.1, k.1.ne y.2⟩, fun π v x y z => ?_,
    fun v x => (h.slotted v x).imp fun _ y => ⟨y.1, y.2.1, k.1.ne y.2.2⟩, h.t, h.mu, h.known⟩
  · by_cases f : Free τ s e
    · exact .inl (tr.1 e f)
    · rw [(tr.2 e f).1, (tr.2 e f).2]; exact (h.same e).imp_right (·.mono (.refl _) k.1)
  · by_cases f : Free τ s e
    · exact .inl f
    · rw [(tr.2 e f).1] at x
      exact (h.read e (x.imp_right fun y => (k.2 e y).resolve_right fun z => f z.1)).imp_right (·.mono (.refl _) k.1)
  · obtain ⟨z, e⟩ := back x (uses_none π) z
    obtain ⟨f, r⟩ := h.key π x z
    rw [e, f.total k.1]; exact ⟨f.mono k.1, r⟩
  · obtain ⟨z, e⟩ := back x (uses_some.2 y) z
    obtain ⟨f, r⟩ := h.slot π v x y z
    rw [e, f.total k.1]; exact ⟨f.mono k.1, r⟩
/-- Before the signer's lot is shown, its short vector is not drawn. -/
theorem Rel.unread (h : Rel g a τ s u T st T') (x : Held τ s π) (y : π.Uses w) (z : u (target τ π w) = none) :
    T (target τ π w) = none := by
  by_contra c
  rcases h.read _ (.inl c) with f | ⟨_, _, _, _, _, p⟩
  · exact x.not_free hG h.inv y f
  · exact p z
/-- The parts of the relation that any plant keeps. -/
theorem Rel.plant (h : Rel g a τ s u T st T') (x : Held τ s π) (y : π.Uses w) (z : u (target τ π w) = none) (o v)
    (hu : u' = update u (target τ π w) (some o)) (hU : U = update T (target τ π w) (some v)) :
    Stays u u' ∧ (∀ e, U e = T' e ∨ Planted τ s u' e) ∧ (∀ e, U e ≠ none ∨ u' e ≠ none → Free τ s e ∨ Planted τ s u' e) ∧
      (∀ e, u' e ≠ none → e.2.1 ∉ G.C) ∧ ∀ w', π.Uses w' → w' ≠ w →
        u' (target τ π w') = u (target τ π w') ∧ U (target τ π w') = T (target τ π w') := by
  subst hu hU
  have k : Stays u (update u (target τ π w) (some o)) := update_stays z o
  have p : Planted τ s (update u (target τ π w) (some o)) (target τ π w) := ⟨π, w, x, y, rfl, by simp⟩
  refine ⟨k, fun e => ?_, fun e c => ?_, fun e c => ?_, fun w' y' c => ?_⟩
  · by_cases c : e = target τ π w
    · exact .inr (c ▸ p)
    · rw [update_of_ne c]; exact (h.same e).imp_right (·.mono (.refl _) k)
  · by_cases c' : e = target τ π w
    · exact .inr (c' ▸ p)
    · rw [update_of_ne c', update_of_ne c'] at c; exact (h.read e c).imp_right (·.mono (.refl _) k)
  · by_cases c' : e = target τ π w
    · exact c' ▸ x.first_honest hG h.inv y
    · rw [update_of_ne c'] at c; exact h.honest e c
  · have : target τ π w' ≠ target τ π w := fun e => c (x.target_inj hG h.inv y' y e)
    exact ⟨update_of_ne this .., update_of_ne this ..⟩
theorem Rel.plant_key (h : Rel g a τ s u T st T') (x : Held τ s π) (z : u (target τ π none) = none) (o v)
    (hu : u' = update u (target τ π none) (some o)) (f : Full τ u' π none) :
    Rel g a τ s u' (update T (target τ π none) (some v)) ⟨v, some (π.sum - (total g τ u' π none).1), 0, st.sessions⟩ T' := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h.plant hG x (uses_none π) z o v hu rfl
  have no : st.t = none := by
    by_contra c; obtain ⟨π', x', z'⟩ := h.keyed c; exact z' (x.unique hG x' ▸ z)
  refine ⟨h.inv, h1, h2, h3, fun π' x' _ => ?_, fun _ => ⟨π, x, by simp [hu]⟩, fun π' i x' y' z' => ?_,
    fun i c => (h.slotted i c).imp fun _ y => ⟨y.1, y.2.1, k.ne y.2.2⟩, fun l t c => ?_, h.mu, h.known⟩
  · obtain rfl := x.unique hG x'; exact ⟨f, rfl, update_self .., rfl⟩
  · obtain rfl := x.unique hG x'
    obtain ⟨e1, e2⟩ := h4 (some i) (uses_some.2 y') (by simp)
    obtain ⟨f', r⟩ := h.slot π i x y' (e1 ▸ z')
    rw [e2, f'.total k]; exact ⟨f'.mono k, r⟩
  · have := h.t l t c; simp [no] at this
theorem Rel.plant_slot (h : Rel g a τ s u T st T') {l v r} (x : s.HoldsRequest τ l π v r) (z : u (target τ π (some v)) = none)
    (o) (y : Pair) (hu : u' = update u (target τ π (some v)) (some o)) (f : Full τ u' π (some v)) :
    Rel g a τ s u' (update T (target τ π (some v)) (some y)) { st with sessions := (update st.sessions v
      (some ⟨r.mu, chal g a r.mu (r.sum - (total g τ u' π (some v)).2), y.1, 0⟩)) } T' := by
  obtain ⟨hp, hv⟩ := h.inv.req_plan x.1 (v := v) (by simp [x.2.1])
  have hh : Held τ s π := ⟨l, hp⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := h.plant hG hh (uses_some.2 hv) z o y hu rfl
  have no : st.sessions v = none := by
    by_contra c; obtain ⟨π', x', -, z'⟩ := h.slotted v c; exact z' (hh.unique hG x' ▸ z)
  refine ⟨h.inv, h1, h2, h3, fun π' x' z' => ?_, fun c => (h.keyed c).imp fun _ y => ⟨y.1, k.ne y.2⟩,
    fun π' i x' y' z' => ?_, fun i c => ?_, h.t, h.mu, fun l i c e => ?_⟩
  · obtain rfl := hh.unique hG x'
    obtain ⟨e1, e2⟩ := h4 none (uses_none π) (by simp)
    obtain ⟨f', r⟩ := h.key π hh (e1 ▸ z')
    rw [e2, f'.total k]; exact ⟨f'.mono k, r⟩
  · obtain rfl := hh.unique hG x'
    by_cases c : i = v
    · subst c; exact ⟨f, l, r, y, x, update_self .., update_self ..⟩
    · obtain ⟨e1, e2⟩ := h4 (some i) (uses_some.2 y') (by simpa using c)
      obtain ⟨f', r⟩ := h.slot π i hh y' (e1 ▸ z')
      rw [e2, f'.total k]; exact ⟨f'.mono k, by simpa only [update_of_ne c] using r⟩
  · by_cases c' : i = v
    · subst c'; exact ⟨π, hh, hv, by simp [hu]⟩
    · exact (h.slotted i (by simpa only [update_of_ne c'] using c)).imp fun _ y => ⟨y.1, y.2.1, k.ne y.2.2⟩
  · obtain ⟨e', h5, h6⟩ := h.known l i c e
    exact ⟨e', update_stays no _ _ _ h5, h6⟩
end RangeKeys
