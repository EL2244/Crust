import Refine.SeedEngine.Proof.After.SafeBase
/-! # A run after the message: what a reply adds to memory -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {m m' : Mem}

/-- The reply of the place is stored. -/
def Stored (s : Step) : Prop := ¬ (s.ring = .Bit ∧ s.mask.isSome ∧ s.read = false)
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
theorem shown_free {w : ℕ} (h : (node P w).op = .Shown) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e⟩; rw [h] at e; cases e
theorem opened_facts (hp : Framed P) {p v b e} (hp' : p < P.steps.val.length) (o : Party.opened (step P p) v b = some e) :
    ((step P p).public.isSome → Shape (step P p).ring e.1) ∧ ((step P p).voids.isSome → IsK e.2) := by
  have hr := (hp.sized hp').ring
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, h⟩ := hp.steps p hp'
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
        exact shape_decode hr d
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 t
      obtain ⟨k, e⟩ := hv u hu
      exact absurd e (ne k)
theorem grows_put {o : Option Public} {v : Vec} (hv : o.isSome → v.There) (hk : ∀ a ∈ o, (shown P a.val).ring = .Bit → IsK v) :
    Grows P m { m with publics := put o v m.publics } := by
  cases o with
  | none => exact .refl P m
  | some a => exact grows_publics (hv rfl) (hk a rfl)

/-- How memory changes while the places in S are read. -/
structure Read (P : Plan) (m m' : Mem) (S : ℕ → Prop) : Prop where
  points : ∀ w, ¬ IsDrawn P w → (m.points w).There → (m'.points w).There
  publics : ∀ u, (m.publics u).There → (m'.publics u).There
  masks : ∀ w, IsDrawn P w → (∀ p, S p → (step P p).mask.map (·.val) ≠ some w) → m'.points w = m.points w
  outs : ∀ p, S p → ∀ o ∈ (step P p).out, (m'.points o.val).There
  stored : ∀ p, S p → Stored (step P p) → ∀ u ∈ (step P p).public, (m'.publics u.val).There
  bits : Bits P m → Bits P m'
  stars : m'.stars = m.stars

theorem shows_read (hp : Framed P) (F : FlowRun P) {p v b e} (hp' : p < P.steps.val.length) (o : Party.opened (step P p) v b = some e)
    (hm : ∀ a ∈ (step P p).mask, Shape (step P p).ring (m.points a.val)) : Read P m (Party.shows P p e m) (· = p) := by
  have S := hp.steps p hp'
  obtain ⟨e1, e2⟩ := opened_facts hp hp' o
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmask, hout, hpub, _⟩ := S
  let m1 : Mem := match (step P p).mask, (step P p).out with
    | some a, some o => { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e.1)
                                 values := update m.values a.val .none }
    | _, _ => m
  have r1 : (∀ w, ¬ IsDrawn P w → (m.points w).There → (m1.points w).There) ∧ m1.publics = m.publics ∧ m1.stars = m.stars ∧
      (∀ w, IsDrawn P w → (step P p).mask.map (·.val) ≠ some w → m1.points w = m.points w) ∧
      (∀ o ∈ (step P p).out, (m1.points o.val).There) ∧ (Bits P m → Bits P m1) := by
    cases ho : (step P p).out with
    | none =>
      have : m1 = m := by simp only [m1, ho]; split <;> simp_all
      rw [this]; exact ⟨fun _ _ h => h, rfl, rfl, fun _ _ _ => rfl, by simp, id⟩
    | some o =>
      obtain ⟨ma, pu, sh, -⟩ := out_facts S ho
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ma
      have sv := (hm a ha).add (e1 pu)
      have : m1 = { m with points := update (update m.points a.val .none) o.val ((m.points a.val).add e.1)
                           values := update m.values a.val .none } := by simp only [m1, ho, ha]
      rw [this]
      have da := IsMask.drawn ((F.masks p hp').2 a ha).1
      refine ⟨fun w u t => there_update sv.there (by rwa [update_of_ne fun c : w = a.val => u (c ▸ da)]), rfl, rfl, fun w d n => ?_,
        fun o' t => by cases t; simpa using sv.there, fun B => ⟨fun w => ?_, B.publics⟩⟩
      · have n1 : w ≠ a.val := fun t => n (by simp [ha, t])
        have n2 : w ≠ o.val := fun t => shown_free sh (t ▸ d)
        simp [update_of_ne n1, update_of_ne n2]
      · refine isK_update (p := fun u => (node P u).ring = .Bit) (fun r => ?_) fun r t => ?_
        · rw [(hout o ho).2.1] at r; rwa [r] at sv
        · by_cases c : w = a.val
          · subst c; simp [Vec.There] at t
          · rw [update_of_ne c] at t ⊢; exact B.points w r t
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r1
  have g1 := grows_put (P := P) (m := m1) (o := (step P p).voids) (v := e.2) (fun c => (e2 c).there) fun a c _ => e2 (by simp [show _ = some a from c])
  have fin {z : Mem} (g : Grows P m1 z) (pts : z.points = m1.points)
      (st : Stored (step P p) → ∀ u ∈ (step P p).public, (z.publics u.val).There) : Read P m z (· = p) :=
    ⟨fun w u t => pts ▸ a1 w u t, fun u t => g.publics u (a2 ▸ t), fun w d n => pts ▸ a4 w d (n p rfl), fun q c => c ▸ pts ▸ a5,
      fun q c => c ▸ st, fun B => g.bits (a6 B), g.stars.trans a3⟩
  have al := (F.masks p hp').1
  have : Party.shows P p e m = if (step P p).public = none then
      { m1 with publics := put (step P p).voids e.2 m1.publics, handed := update m1.handed p e.1 }
    else if (step P p).ring = .Bit ∧ (step P p).mask.isSome ∧ (step P p).read = false then
      { m1 with publics := put (step P p).voids e.2 m1.publics }
    else { m1 with publics := put (step P p).public e.1 (put (step P p).voids e.2 m1.publics) } := by
    simp only [Party.shows, al, List.foldl_nil]; rfl
  rw [this]
  split
  · rename_i c
    exact fin (g1.trans (grows_rest _ _)) rfl fun _ u hu => by rw [c] at hu; cases hu
  split
  · rename_i c
    exact fin g1 rfl fun s => absurd c s
  · refine fin (g1.trans (grows_put (fun c => (e1 c).there) fun a c r => ?_)) rfl fun _ u hu => ?_
    · rw [(hpub a c).1.2.1] at r
      have := e1 (by simp [show _ = some a from c])
      rwa [r] at this
    · have hu' : (step P p).public = some u := hu
      simpa [hu', put] using (e1 (by simp [hu'])).there

theorem Read.snoc (hp : Framed P) {S : ℕ → Prop} {p : ℕ} {a b c : Mem} (hS : ∀ q, S q → q < P.steps.val.length) (h : Read P a b S)
    (h' : Read P b c (· = p)) : Read P a c fun q => S q ∨ q = p := by
  refine ⟨fun w u t => h'.points w u (h.points w u t), fun u t => h'.publics u (h.publics u t), fun w d n => ?_, fun q t o ho => ?_,
    fun q t s u hu => ?_, fun B => h'.bits (h.bits B), h'.stars.trans h.stars⟩
  · exact (h'.masks w d fun q t => n q (.inr t)).trans (h.masks w d fun q t => n q (.inl t))
  · rcases t with t | t
    · exact h'.points _ (shown_free (out_facts (hp.steps q (hS q t)) ho).2.2.1) (h.outs q t o ho)
    · exact h'.outs q t o ho
  · rcases t with t | t
    · exact h'.publics _ (h.stored q t s u hu)
    · exact h'.stored q t s u hu

/-- The places l, each read once. -/
theorem read_all (hp : Framed P) (F : FlowRun P) (l : List ℕ) (hl : ∀ p ∈ l, p < P.steps.val.length) (nd : l.Nodup)
    (E : ℕ → Option (Vec × Vec)) (hE : ∀ i < l.length, ∃ v b, E i = Party.opened (step P l[i]!) v b)
    (hm : ∀ p ∈ l, ∀ a ∈ (step P p).mask, Shape (step P p).ring (m.points a.val)) (n : ℕ) (hn : n ≤ l.length) (ok : ∀ i < n, (E i).isSome) :
    Read P m ((List.range n).foldl (init := m) fun m i => Party.shows P l[i]! ((E i).getD default) m) (· ∈ l.take n) := by
  induction n with
  | zero => exact ⟨fun _ _ h => h, fun _ h => h, fun _ _ _ => rfl, by simp, by simp, id, rfl⟩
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
      (o ▸ he) fun a ha => by
        obtain ⟨k, -, one⟩ := (F.masks _ (hl _ mem)).2 a ha
        rw [r.masks _ (IsMask.drawn k) fun q hq c => new ?_]
        · exact hm _ mem a ha
        · obtain ⟨a', ha', e⟩ := Option.map_eq_some_iff.1 c
          exact one q (hl q (List.mem_of_mem_take hq)) (UScalar.eq_of_val_eq e ▸ ha') ▸ hq
    have := Read.snoc hp (fun q t => hl q (List.mem_of_mem_take t)) r s
    convert this using 2
    rw [bang lt, List.take_succ_eq_append_getElem lt, List.mem_append, List.mem_singleton]

end Refine.SeedEngine.Batch.Proof.SafeRun
