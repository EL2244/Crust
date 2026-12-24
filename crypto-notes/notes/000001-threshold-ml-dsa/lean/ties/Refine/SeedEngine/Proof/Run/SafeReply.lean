import Refine.SeedEngine.Proof.Run.SafeMem
/-! # What a reply adds to memory -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me : ℕ} {m m' : Mem}

/-- No reply uses the wire up. -/
def Unspent (P : Plan) (w : ℕ) : Prop :=
  ∀ s ∈ P.steps.val, (s.out.isSome → s.mask.map (·.val) ≠ some w) ∧ ∀ a ∈ s.also.val, a.1.val ≠ w
/-- A place with a wire has a mask and a public reply, and the wire stands after its round. -/
theorem out_facts {p : ℕ} (h : StepOk P p) {o : Wire} (ho : o ∈ (step P p).out) : (step P p).mask.isSome ∧ (step P p).public.isSome ∧
    (node P o.val).op = .Shown ∧ (node P o.val).ready = (step P p).round := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  have e : (step P p).out = some o := ho
  revert h
  cases (step P p).kind <;> simp only [e] <;> intro h
  · obtain ⟨-, -, -, a, o', u, h1, h2, h3, h4, h5⟩ := h; cases h2; simp [*]
  · simp at h
  · obtain ⟨⟨a, o', u, h1, h2, h3, h4, h5⟩, -⟩ := h; cases h2; simp [*]
  all_goals simp at h
theorem shown_no_mask (hp : Framed P) {p : ℕ} (hp' : p < P.steps.val.length) {a : Wire} (ha : a ∈ (step P p).mask) :
    (node P a.val).op ≠ .Shown := fun e => by
  rcases (mask_kind hp hp' ha).2 with ⟨G, i, t | t⟩ | ⟨⟨b, t⟩, -⟩ <;> rw [e] at t <;> cases t
theorem shown_not_drawn {w : ℕ} (h : (node P w).op = .Shown) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e | e⟩ <;> rw [h] at e <;> cases e
theorem shown_unspent (hp : Framed P) {w : ℕ} (h : (node P w).op = .Shown) : Unspent P w := by
  intro s hs
  obtain ⟨p, hp', rfl⟩ := exists_step hs
  refine ⟨fun _ e => ?_, fun a ha e => shown_not_drawn h (e ▸ (also_facts hp hp' ha).2.2.2.2.1)⟩
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
  exact shown_no_mask hp hp' ha h
theorem spent_not_shown (hp : Framed P) {p : ℕ} (hp' : p < P.steps.val.length) {a : Wire} (ha : a ∈ spent (step P p)) :
    (node P a.val).op ≠ .Shown := by
  rcases List.mem_append.1 ha with ha | ha
  · exact shown_no_mask hp hp' (by simpa using ha)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact fun e => shown_not_drawn e (also_facts hp hp' hb).2.2.2.2.1
theorem free_of_shown (hp : Framed P) {w : ℕ} (hw : w < P.nodes.val.length) (h : (node P w).op = .Shown) : Free P w :=
  ⟨hw, shown_unspent hp h, fun G a e => by rw [h] at e; rcases e with ⟨⟨⟩⟩ | ⟨⟨⟩⟩⟩
theorem opened_facts {p v b e} (h : StepOk P p) (o : Party.opened (step P p) v b = some e) :
    ((step P p).public.isSome → Shape (step P p).ring e.1) ∧ ((step P p).voids.isSome → IsK e.2) := by
  obtain ⟨hr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, h⟩ := h
  unfold Party.opened at o
  split at o
  · rename_i c k
    rw [k] at h
    obtain ⟨l, -, o⟩ := Option.bind_eq_some_iff.1 o
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 o
    exact ⟨fun _ => by rw [h.1]; exact ⟨_, rfl⟩, fun _ => isK_k _⟩
  · rename_i ne
    refine ⟨fun t => ?_, fun t => ?_⟩
    · split at o
      · rename_i lo
        obtain ⟨⟨u, k⟩, -⟩ := lo
        rw [k] at h
        simp [h.2.2.2.2.2] at t
      · obtain ⟨x, d, rfl⟩ := Option.map_eq_some_iff.1 o
        exact shape_decode (hr.imp_right (·.imp (·.1) (·.1))) d
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 t
      obtain ⟨k, e⟩ := hv u hu
      exact absurd e (ne k)
theorem there_put {o : Option Public} {v : Vec} {x : ℕ → Vec} (hv : o.isSome → v.There) {u : ℕ} (h : (x u).There) : (put o v x u).There := by
  cases o with
  | none => exact h
  | some a => exact there_update (hv rfl) h
theorem isK_put {o : Option Public} {v : Vec} {x : ℕ → Vec} (hv : ∀ a ∈ o, (shown P a.val).ring = .Bit → IsK v) {u : ℕ}
    (h : (shown P u).ring = .Bit → (x u).There → IsK (x u)) : (shown P u).ring = .Bit → (put o v x u).There → IsK (put o v x u) := by
  cases o with
  | none => exact h
  | some a => exact isK_update (p := fun u => (shown P u).ring = .Bit) (hv a rfl) h

/-- The wires that the reply to a place gives. -/
def gained (s : Step) : List Wire := s.out.toList ++ s.also.val.map (·.2)
theorem gained_facts (hp : Framed P) {p : ℕ} (hp' : p < P.steps.val.length) {o : Wire} (ho : o ∈ gained (step P p)) :
    (node P o.val).op = .Shown ∧ (node P o.val).ready = (step P p).round := by
  rcases List.mem_append.1 ho with ho | ho
  · exact (out_facts (hp.steps p hp') (by simpa using ho)).2.2
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    exact (also_facts hp hp' ha).2.2.2.2.2
theorem shown_gained (F : FlowOk P) {w : ℕ} (hw : w < P.nodes.val.length) (h : (node P w).op = .Shown) : ∃ p < P.steps.val.length,
    ∃ o ∈ gained (step P p), o.val = w ∧ ∀ j < P.terms.n.val, Knows P w j → ∃ i, (step P p).kind = .Input i ∧ i.val = j := by
  obtain ⟨s, hs, ho, kn⟩ := F.shown w hw h
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  rcases ho with ho | ⟨a, ha, e⟩
  · obtain ⟨o, ho, e⟩ := Option.map_eq_some_iff.1 ho
    exact ⟨p, hp, o, List.mem_append_left _ (by simp [ho]), e, kn⟩
  · exact ⟨p, hp, a.2, List.mem_append_right _ (List.mem_map_of_mem ha), e, kn⟩
theorem mask_spent {s : Step} {a : Wire} (h : a ∈ s.mask) : a ∈ spent s := List.mem_append_left _ (by simpa using h)
theorem also_spent {s : Step} {a : Wire × Wire} (h : a ∈ s.also.val) : a.1 ∈ spent s := List.mem_append_right _ (List.mem_map_of_mem h)
/-- The further masks of a place are used up, and their wires take the reply. -/
theorem also_fold {ring : Ring} {e : Vec} (he : Shape ring e) (l : List (Wire × Wire)) (nd : (l.map (·.1)).Nodup)
    (apart : ∀ a ∈ l, ∀ b ∈ l, a.1.val ≠ b.2.val) (v : ℕ → Vec) (sh : ∀ a ∈ l, Shape ring (v a.1.val)) :
    let v' := l.foldl (init := v) fun v a => update (update v a.1.val .none) a.2.val ((v a.1.val).add e)
    (∀ a ∈ l, Shape ring (v' a.2.val)) ∧ (∀ w, (∀ a ∈ l, a.1.val ≠ w) → (∀ a ∈ l, a.2.val ≠ w) → v' w = v w) ∧
      ∀ w, (∃ a ∈ l, a.1.val = w) → v' w = .none := by
  induction l generalizing v with
  | nil => exact ⟨by simp, fun _ _ _ => rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
    have ne (b) (hb : b ∈ l) : b.1.val ≠ a.1.val := fun t => new (List.mem_map.2 ⟨b, hb, UScalar.eq_of_val_eq t⟩)
    obtain ⟨h1, h2, h3⟩ := ih nd (fun b hb c hc => apart b (by simp [hb]) c (by simp [hc]))
      (update (update v a.1.val .none) a.2.val ((v a.1.val).add e)) fun b hb => by
        rw [update_of_ne (apart b (by simp [hb]) a (by simp)), update_of_ne (ne b hb)]; exact sh b (by simp [hb])
    refine ⟨fun b hb => ?_, fun w t t' => ?_, fun w ⟨b, hb, t⟩ => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      swap
      · exact h1 b hb
      by_cases c : ∃ x ∈ l, x.2.val = b.2.val
      · obtain ⟨x, hx, t⟩ := c
        exact t ▸ h1 x hx
      · rw [List.foldl_cons, h2 _ (fun x hx => apart x (by simp [hx]) b (by simp)) fun x hx t => c ⟨x, hx, t⟩, update_self]
        exact (sh b (by simp)).add he
    · rw [List.foldl_cons, h2 w (fun x hx => t x (by simp [hx])) fun x hx => t' x (by simp [hx]),
        update_of_ne (t' a (by simp)).symm, update_of_ne (t a (by simp)).symm]
    · rcases List.mem_cons.1 hb with rfl | hb
      · subst t
        rw [List.foldl_cons, h2 _ ne fun x hx => (apart b (by simp) x (by simp [hx])).symm, update_of_ne (apart b (by simp) b (by simp)),
          update_self]
      · exact h3 w ⟨b, hb, t⟩

/-- How memory changes while the places in S are read. -/
structure Read (P : Plan) (m m' : Mem) (S : ℕ → Prop) : Prop where
  points : ∀ w, Unspent P w → (m.points w).There → (m'.points w).There
  values : ∀ w, Unspent P w → (m.values w).There → (m'.values w).There
  back : ∀ w, (m'.values w).There → (m.values w).There
  publics : ∀ u, (m.publics u).There → (m'.publics u).There
  masks : ∀ p < P.steps.val.length, ¬ S p → ∀ a ∈ spent (step P p), m'.points a.val = m.points a.val ∧ m'.values a.val = m.values a.val
  outs : ∀ p, S p → ∀ o ∈ gained (step P p), (m'.points o.val).There
  stored : ∀ p, S p → Stored (step P p) → ∀ u ∈ (step P p).public, (m'.publics u.val).There
  bits : Bits P m → Bits P m'
  stars : m'.stars = m.stars
  same : ∀ w, Unspent P w → (∀ p, S p → ∀ o ∈ gained (step P p), o.val ≠ w) → m'.points w = m.points w

theorem shows_read (hp : Framed P) (F : FlowOk P) {p v b e} (hp' : p < P.steps.val.length) (o : Party.opened (step P p) v b = some e)
    (hm : ∀ a ∈ spent (step P p), Shape (step P p).ring (m.points a.val)) : Read P m (Party.shows P p e m) (· = p) := by
  have S := hp.steps p hp'
  obtain ⟨e1, e2⟩ := opened_facts S o
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmask, hout, hpub, _⟩ := S
  -- the first part: wires
  let m1 : Mem := match (step P p).mask, (step P p).out with
    | some a, some o => { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e.1)
                                 values := update m.values a.val .none }
    | _, _ => m
  have r1 : (∀ w, Unspent P w → (m.points w).There → (m1.points w).There) ∧ (∀ w, Unspent P w → (m.values w).There → (m1.values w).There) ∧
      (∀ w, (m1.values w).There → (m.values w).There) ∧ m1.publics = m.publics ∧
      (∀ q < P.steps.val.length, ∀ a ∈ spent (step P q), (step P p).mask ≠ some a → m1.points a.val = m.points a.val ∧ m1.values a.val = m.values a.val) ∧
      (∀ o ∈ (step P p).out, (m1.points o.val).There) ∧ (Bits P m → Bits P m1) ∧ m1.stars = m.stars ∧
      ∀ w, Unspent P w → (∀ o ∈ (step P p).out, o.val ≠ w) → m1.points w = m.points w := by
    cases ho : (step P p).out with
    | none =>
      have : m1 = m := by simp only [m1, ho]; split <;> simp_all
      rw [this]; exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h, rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩, by simp, id, rfl, fun _ _ _ => rfl⟩
    | some o =>
      obtain ⟨ma, pu, sh, -⟩ := out_facts S ho
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ma
      have sv := (hm a (mask_spent ha)).add (e1 pu)
      have : m1 = { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e.1)
                           values := update m.values a.val .none } := by simp only [m1, ho, ha]
      rw [this]
      have ne (w : ℕ) (u : Unspent P w) : w ≠ a.val := fun t => (u _ (step_mem hp')).1 (by simp [ho]) (by simp [ha, t])
      refine ⟨fun w u t => there_update sv.there (by rwa [update_of_ne (ne w u)]), fun w u t => by simpa [update_of_ne (ne w u)] using t,
        fun w t => ?_, rfl, fun q hq a' ha' nq => ?_, fun o' t => by cases t; simpa using sv.there, fun B => ⟨fun w => ?_, fun w => ?_, B.publics⟩, rfl,
        fun w u t => by simp only [update_of_ne (t o rfl).symm, update_of_ne (ne w u)]⟩
      · by_cases c : w = a.val
        · subst c; simp [Vec.There] at t
        · simpa [update_of_ne c] using t
      · have n1 : a'.val ≠ a.val := fun t => nq (by rw [UScalar.eq_of_val_eq t]; exact ha)
        have n2 : a'.val ≠ o.val := fun t => spent_not_shown hp hq ha' (t ▸ sh)
        simp [update_of_ne n1, update_of_ne n2]
      · refine isK_update (p := fun u => (node P u).ring = .Bit) (fun r => ?_) fun r t => ?_
        · rw [(hout o ho).2.1] at r; exact (r ▸ sv).bit
        · by_cases c : w = a.val
          · subst c; simp [Vec.There] at t
          · rw [update_of_ne c] at t ⊢; exact B.points w r t
      · intro r t
        by_cases c : w = a.val
        · subst c; simp [Vec.There] at t
        · simp only [update_of_ne c] at t ⊢; exact B.values w r t
  obtain ⟨b1, a2, a3, a4, b5, b6, b7, a8, b9⟩ := r1
  -- the second part: further masks
  let m2 : Mem := { m1 with points := ((step P p).also.val.foldl (init := m1.points) fun v a =>
    update (update v a.1.val .none) a.2.val ((v a.1.val).add e.1)) }
  have r2 : (∀ a ∈ (step P p).also.val, Shape (step P p).ring (m2.points a.2.val)) ∧
      (∀ w, (∀ a ∈ (step P p).also.val, a.1.val ≠ w) → (∀ a ∈ (step P p).also.val, a.2.val ≠ w) → m2.points w = m1.points w) ∧
      ∀ w, (∃ a ∈ (step P p).also.val, a.1.val = w) → m2.points w = .none := by
    by_cases c : (step P p).also.val = []
    · simp [m2, c]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ c
    have k := (also_facts hp hp' hx).1
    have pu : (step P p).public.isSome := by
      have := S.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [k] at this
      obtain ⟨⟨_, _, _, -, -, t, -⟩, -⟩ := this
      simp [t]
    have nd := List.nodup_append.1 (spent_nodup F hp')
    refine also_fold (e1 pu) _ nd.2.1 (fun a ha b hb t => spent_not_shown hp hp' (also_spent ha) (t ▸ (also_facts hp hp' hb).2.2.2.2.2.1)) _
      fun a ha => ?_
    rw [(b5 p hp' _ (also_spent ha) fun t => nd.2.2 _ (by simp [t]) _ (List.mem_map_of_mem ha) rfl).1]
    exact hm _ (also_spent ha)
  obtain ⟨c1, c2, c3⟩ := r2
  have keep (w) (u : ∀ a ∈ (step P p).also.val, a.1.val ≠ w) (t : (m1.points w).There) : (m2.points w).There := by
    by_cases c : ∃ a ∈ (step P p).also.val, a.2.val = w
    · obtain ⟨a, ha, rfl⟩ := c; exact (c1 a ha).there
    · rwa [c2 w u fun a ha t => c ⟨a, ha, t⟩]
  have a1 (w) (u : Unspent P w) (t : (m.points w).There) : (m2.points w).There := keep w (u _ (step_mem hp')).2 (b1 w u t)
  have a5 (q) (hq : q < P.steps.val.length) (nq : q ≠ p) (a) (ha : a ∈ spent (step P q)) :
      m2.points a.val = m.points a.val ∧ m1.values a.val = m.values a.val := by
    rw [c2 _ (fun x hx => spent_apart F hp' hq nq.symm (also_spent hx) ha)
      fun x hx t => spent_not_shown hp hq ha (t ▸ (also_facts hp hp' hx).2.2.2.2.2.1)]
    exact b5 q hq a ha fun t => spent_apart F hp' hq nq.symm (mask_spent t) ha rfl
  have a6 (o) (ho : o ∈ gained (step P p)) : (m2.points o.val).There := by
    rcases List.mem_append.1 ho with t | t
    · exact keep _ (shown_unspent hp (gained_facts hp hp' ho).1 _ (step_mem hp')).2 (b6 o (by simpa using t))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 t; exact (c1 a ha).there
  have a7 (B : Bits P m) : Bits P m2 := by
    refine ⟨fun w r t => ?_, (b7 B).values, (b7 B).publics⟩
    by_cases c : ∃ a ∈ (step P p).also.val, a.1.val = w
    · exact absurd (c3 w c) t
    by_cases c' : ∃ a ∈ (step P p).also.val, a.2.val = w
    · obtain ⟨a, ha, rfl⟩ := c'
      rw [(also_facts hp hp' ha).2.2.2.1.2.1] at r
      exact (r ▸ c1 a ha).bit
    · rw [c2 w (fun a ha t => c ⟨a, ha, t⟩) fun a ha t => c' ⟨a, ha, t⟩] at t ⊢
      exact (b7 B).points w r t
  have a9 (w) (u : Unspent P w) (t : ∀ q, q = p → ∀ o ∈ gained (step P q), o.val ≠ w) : m2.points w = m.points w := by
    rw [c2 w (u _ (step_mem hp')).2 fun a ha => t p rfl _ (List.mem_append_right _ (List.mem_map_of_mem ha))]
    exact b9 w u fun o ho => t p rfl o (List.mem_append_left _ (by simpa using ho))
  have v1 (u : ℕ) (t : (m.publics u).There) : (put (step P p).voids e.2 m1.publics u).There :=
    there_put (fun c => (e2 c).there) (a4 ▸ t)
  have v2 (B : Bits P m) (u : ℕ) := isK_put (P := P) (o := (step P p).voids) (v := e.2) (fun a c _ => e2 (by simp [show _ = some a from c]))
    ((a7 B).publics u)
  have masks : ∀ q < P.steps.val.length, ¬ q = p → ∀ a ∈ spent (step P q), m2.points a.val = m.points a.val ∧ m2.values a.val = m.values a.val := a5
  have outs : ∀ q, q = p → ∀ o ∈ gained (step P q), (m2.points o.val).There := fun q c => c ▸ a6
  show Read P m (if (step P p).public = none then { m2 with publics := put (step P p).voids e.2 m1.publics, handed := update m1.handed p e.1 }
    else if (step P p).ring = .Bit ∧ (step P p).mask.isSome ∧ (step P p).read = false then
      { m2 with publics := put (step P p).voids e.2 m1.publics }
    else { m2 with publics := put (step P p).public e.1 (put (step P p).voids e.2 m1.publics) }) _
  split
  · rename_i c
    exact ⟨a1, a2, a3, v1, masks, outs, fun q t _ u hu => (by subst t; rw [c] at hu; cases hu),
      fun B => ⟨(a7 B).points, (a7 B).values, v2 B⟩, a8, a9⟩
  split
  · rename_i c
    exact ⟨a1, a2, a3, v1, masks, outs, fun q t s => by subst t; exact absurd c s, fun B => ⟨(a7 B).points, (a7 B).values, v2 B⟩, a8, a9⟩
  · refine ⟨a1, a2, a3, fun u t => there_put (fun c => (e1 c).there) (v1 u t), masks, outs, fun q t _ u hu => ?_,
      fun B => ⟨(a7 B).points, (a7 B).values, fun u => isK_put (fun a c r => ?_) (v2 B u)⟩, a8, a9⟩
    · subst t
      have hu' : (step P q).public = some u := hu
      simpa [hu', put] using (e1 (by simp [hu'])).there
    · rw [(hpub a c).1.2.1] at r
      exact (r ▸ e1 (by simp [show _ = some a from c])).bit

theorem Read.snoc (hp : Framed P) {S : ℕ → Prop} {p : ℕ} {a b c : Mem} (hS : ∀ q, S q → q < P.steps.val.length) (h : Read P a b S)
    (h' : Read P b c (· = p)) : Read P a c fun q => S q ∨ q = p := by
  refine ⟨fun w u t => h'.points w u (h.points w u t), fun w u t => h'.values w u (h.values w u t), fun w t => h.back w (h'.back w t),
    fun u t => h'.publics u (h.publics u t), fun q hq n x hx => ?_, fun q t o ho => ?_, fun q t s u hu => ?_, fun B => h'.bits (h.bits B),
    h'.stars.trans h.stars, fun w u t => (h'.same w u fun q e => t q (.inr e)).trans (h.same w u fun q e => t q (.inl e))⟩
  · obtain ⟨e1, e2⟩ := h'.masks q hq (fun t => n (.inr t)) x hx
    obtain ⟨e3, e4⟩ := h.masks q hq (fun t => n (.inl t)) x hx
    exact ⟨e1.trans e3, e2.trans e4⟩
  · rcases t with t | t
    · exact h'.points _ (shown_unspent hp (gained_facts hp (hS q t) ho).1) (h.outs q t o ho)
    · exact h'.outs q t o ho
  · rcases t with t | t
    · exact h'.publics _ (h.stored q t s u hu)
    · exact h'.stored q t s u hu

/-- The places l, each read once. -/
theorem read_all (hp : Framed P) (F : FlowOk P) (l : List ℕ) (hl : ∀ p ∈ l, p < P.steps.val.length) (nd : l.Nodup)
    (E : ℕ → Option (Vec × Vec)) (hE : ∀ i < l.length, ∃ v b, E i = Party.opened (step P l[i]!) v b)
    (hm : ∀ p ∈ l, ∀ a ∈ spent (step P p), Shape (step P p).ring (m.points a.val)) (n : ℕ) (hn : n ≤ l.length) (ok : ∀ i < n, (E i).isSome) :
    Read P m ((List.range n).foldl (init := m) fun m i => Party.shows P l[i]! ((E i).getD default) m) (· ∈ l.take n) := by
  induction n with
  | zero => exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ _ => ⟨rfl, rfl⟩, by simp, by simp, id, rfl,
      fun _ _ _ => rfl⟩
  | succ n ih =>
    have lt : n < l.length := hn
    have r := ih lt.le fun i t => ok i (by omega)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (ok n (by omega))
    obtain ⟨v, b, o⟩ := hE n lt
    have mem : l[n]! ∈ l := by rw [bang lt]; exact List.getElem_mem lt
    have new : l[n]! ∉ l.take n := by
      rw [bang lt]
      intro t
      obtain ⟨i, hi, t⟩ := List.getElem_of_mem t
      rw [List.getElem_take] at t
      have : i < n := by simp at hi; omega
      have := (List.Nodup.getElem_inj_iff nd).1 t
      omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, he, Option.getD_some]
    have s := shows_read (m := (List.range n).foldl (init := m) fun m i => Party.shows P l[i]! ((E i).getD default) m) hp F (hl _ mem)
      (o ▸ he) fun a ha => by rw [(r.masks _ (hl _ mem) new a ha).1]; exact hm _ mem a ha
    have := Read.snoc hp (fun q t => hl q (List.mem_of_mem_take t)) r s
    convert this using 2
    rw [bang lt, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]

/-- After all places of round d + 1. -/
theorem Mems.read (hp : Framed P) (F : FlowOk P) {d c e s : ℕ} (h : Mems P me m d c e s) (hd : d + 1 ≤ rounds P) (hs : s ≤ d + 1)
    (r : Read P m m' (· ∈ places P (d + 1))) : Mems P me m' (d + 1) c e s := by
  have mem {p : ℕ} := hp.mem_places (r := d + 1) (by omega) hd (p := p)
  refine ⟨fun t w f du la => ?_, fun w f du k => r.values w f.2.1 (h.values w f du k), fun p hp' a ha t => ?_, fun p hp' t st u hu => ?_,
    r.bits h.bits, fun a ha => (h.stars a (r.stars ▸ ha)).keep le_rfl fun w f _ lt => r.same w f.2.1 fun p hp' o ho e => ?_, r.stars ▸ h.few,
    fun p hp' a ha t => by
      rw [(r.masks p hp' (fun c => by have := (mem.1 c).2; omega) _ (also_spent ha)).1]; exact h.also p hp' a ha (by omega)⟩
  rotate_right
  · have := (gained_facts hp (mem.1 hp').1 ho).2
    rw [← e, this, (mem.1 hp').2] at lt
    omega
  · by_cases c : (node P w).op = .Shown ∧ (node P w).ready.val = d + 1
    · obtain ⟨p, hp', o, ho, rfl, -⟩ := shown_gained F f.1 c.1
      exact r.outs p (mem.2 ⟨hp', by rw [← (gained_facts hp hp' ho).2]; exact c.2⟩) o ho
    · refine r.points w f.2.1 (h.points t w f ?_ la)
      rcases du with du | du | du
      · exact .inl du
      · exact .inr (.inl ⟨du.1, by have := du.2; have : _ ≠ _ := fun t => c ⟨du.1, t⟩; omega⟩)
      · exact .inr (.inr du)
  · obtain ⟨e1, e2⟩ := r.masks p hp' (fun c => by have := (mem.1 c).2; omega) a (mask_spent ha)
    rw [e1, e2]; exact h.masks p hp' a ha (by omega)
  · by_cases c : (step P p).round.val = d + 1
    · exact r.stored p (mem.2 ⟨hp', c⟩) st u hu
    · exact r.publics _ (h.publics p hp' (by omega) st u hu)
theorem Waits.read (F : FlowOk P) {wait c S} (h : Waits P me m wait c) (r : Read P m m' S) (hS : ∀ p, S p → (step P p).round.val ≤ c) :
    Waits P me m' wait c := by
  refine ⟨h.1, h.2.1, fun w a b le d => (h.2.2 w a b le d).imp_right fun t => ?_⟩
  by_cases u : Unspent P w
  · exact ⟨r.points w u t.1, fun k => r.values w u (t.2 k)⟩
  simp only [Unspent, not_forall, not_and_or, not_not] at u
  obtain ⟨s, hs, ⟨-, e⟩ | ⟨x, hx, e⟩⟩ := u
  swap
  · obtain ⟨G, i, t, -⟩ := F.also.2 s hs x hx
    exact absurd ⟨G, i, e ▸ t⟩ (not_drawn b)
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e1, e2⟩ := r.masks p hp (fun c => by
    rcases (F.masks p hp x hx).1 with ⟨G, i, t, -⟩ | ⟨-, t⟩
    · exact not_drawn b ⟨G, i, t⟩
    · have := hS p c; omega) x (mask_spent hx)
  rw [Formed, e1, e2]; exact t

end Refine.SeedEngine.Batch.Proof.Safe
