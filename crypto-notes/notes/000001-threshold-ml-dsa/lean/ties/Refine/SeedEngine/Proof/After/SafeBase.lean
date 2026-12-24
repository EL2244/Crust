import Refine.SeedEngine.Statement.SafeRun
import Refine.SeedEngine.Proof.Plan.Facts
/-! # A run after the message: the steps on memory lose nothing that is read later -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.SafeRun
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me : ℕ} {m m' : Mem}

/-- The vector has the form of its ring. -/
def Shape (ring : Ring) (v : Vec) : Prop := match ring with
  | .Residue => ∃ l, v = .q l
  | .F => ∃ l, v = .f l
  | .Z _ | .L _ => ∃ l, v = .sized l
  | .P => ∃ l, v = .big l
  | .Six => ∃ l, v = .six l
  | .Short => ∃ l, v = .ten l
  | .P26 => ∃ l, v = .p26 l
  | .Large => ∃ l, v = .large l
  | .Large6 => ∃ l, v = .large6 l
  | _ => ∃ l, v = .k l
abbrev IsK (v : Vec) : Prop := Shape .Bit v
theorem Shape.there {ring v} (h : Shape ring v) : v.There := by
  cases ring <;> obtain ⟨l, rfl⟩ := h <;> simp [Vec.There]
theorem Shape.add {ring a b} (h : Shape ring a) (h' : Shape ring b) : Shape ring (a.add b) := by
  cases ring <;> obtain ⟨l, rfl⟩ := h <;> obtain ⟨l', rfl⟩ := h' <;> exact ⟨_, rfl⟩
theorem IsK.mul {a b : Vec} (h : IsK a) (h' : IsK b) : IsK (a.mul b) := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨_, rfl⟩
theorem isK_k (l : List K) : IsK (.k l) := ⟨l, rfl⟩
theorem shape_decode {ring c b v} (hr : RingOk ring) (h : decode ring c b = some v) : Shape ring v := by
  rcases hr.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [decode] at h
  case inr.inr.inl =>
    split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  all_goals obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩
theorem isK_of_isVec {a b c d v} (h : IsVec a b .Bit c d v) (t : v.There) : IsK v := by
  cases v with
  | k l => exact ⟨l, rfl⟩
  | none => exact absurd rfl t
  | _ => cases d <;> simp [IsVec] at h
theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem step_mem {p : ℕ} (hp : p < P.steps.val.length) : step P p ∈ P.steps.val := step_eq hp ▸ List.getElem_mem hp
theorem exists_step {s : Step} (h : s ∈ P.steps.val) : ∃ p < P.steps.val.length, step P p = s := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
  exact ⟨p, hp, (step_eq hp).symm⟩

/-- Vectors of bits that are there are lists over K. -/
structure Bits (P : Plan) (m : Mem) : Prop where
  points : ∀ w, (node P w).ring = .Bit → (m.points w).There → IsK (m.points w)
  publics : ∀ p, (shown P p).ring = .Bit → (m.publics p).There → IsK (m.publics p)
def IsDrawn (P : Plan) (w : ℕ) : Prop := ∃ G a, (node P w).op = .Drawn G a
theorem IsMask.drawn {w : ℕ} (h : IsMask P w) : IsDrawn P w := let ⟨_, G, a, e, _⟩ := h; ⟨G, a, e⟩
theorem Stays.free {w : ℕ} (h : Stays P w) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e⟩
  have := h.2.1
  simp [e, Local] at this
theorem local_free {w : ℕ} (h : Local (node P w).op) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e⟩; rw [e] at h; exact h
/-- Nothing is lost, masks stay, bits keep their form, and no star is kept. -/
structure Grows (P : Plan) (m m' : Mem) : Prop where
  points : ∀ w, (m.points w).There → (m'.points w).There
  publics : ∀ p, (m.publics p).There → (m'.publics p).There
  masks : ∀ w, IsMask P w → Shape (node P w).ring (m.points w) → Shape (node P w).ring (m'.points w)
  bits : Bits P m → Bits P m'
  stars : m'.stars = m.stars
theorem Grows.refl (P : Plan) (m : Mem) : Grows P m m := ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, id, rfl⟩
theorem Grows.trans {a b c : Mem} (h : Grows P a b) (h' : Grows P b c) : Grows P a c :=
  ⟨fun w t => h'.points w (h.points w t), fun w t => h'.publics w (h.publics w t), fun w k t => h'.masks w k (h.masks w k t),
    fun t => h'.bits (h.bits t), h'.stars.trans h.stars⟩
theorem grows_foldl {α : Type} (f : Mem → α → Mem) (l : List α) (h : ∀ m, ∀ a ∈ l, Grows P m (f m a)) (m : Mem) :
    Grows P m (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact .refl P m
  | cons a l ih => exact (h m a (by simp)).trans (ih (fun m b hb => h m b (by simp [hb])) _)
theorem there_update {x : ℕ → Vec} {w u : ℕ} {v : Vec} (hv : v.There) (h : (x u).There) : (update x w v u).There := by
  by_cases e : u = w
  · subst e; simpa using hv
  · simpa [update_of_ne e] using h
theorem isK_update {x : ℕ → Vec} {w u : ℕ} {v : Vec} {p : ℕ → Prop} (hv : p w → IsK v) (h : p u → (x u).There → IsK (x u)) :
    p u → (update x w v u).There → IsK (update x w v u) := by
  by_cases e : u = w
  · subst e; intro a _; simpa using hv a
  · simpa [update_of_ne e] using h
theorem grows_rest (v h : ℕ → Vec) : Grows P m { m with values := v, handed := h } :=
  ⟨fun _ h => h, fun _ h => h, fun _ _ h => h, fun b => ⟨b.points, b.publics⟩, rfl⟩
theorem grows_points {w : ℕ} {v : Vec} (hw : ¬ IsDrawn P w) (hv : v.There) (hk : (node P w).ring = .Bit → IsK v) :
    Grows P m { m with points := update m.points w v } :=
  ⟨fun _ => there_update hv, fun _ h => h, fun u k t => by
      simpa only [update_of_ne (fun e : u = w => hw (e ▸ IsMask.drawn k))] using t,
    fun b => ⟨fun u => isK_update (p := fun u => (node P u).ring = .Bit) hk (b.points u), b.publics⟩, rfl⟩
theorem grows_publics {p : ℕ} {v : Vec} (hv : v.There) (hk : (shown P p).ring = .Bit → IsK v) :
    Grows P m { m with publics := update m.publics p v } :=
  ⟨fun _ h => h, fun _ => there_update hv, fun _ _ h => h,
    fun b => ⟨b.points, fun u => isK_update (p := fun u => (shown P u).ring = .Bit) hk (b.publics u)⟩, rfl⟩

/-! ## Sums of bits -/
theorem isK_foldl {x : ℕ → Vec} (l : List Wire) (h : ∀ a ∈ l, IsK (x a.val)) {v : Vec} (hv : IsK v) :
    IsK (l.foldl (fun sum a => sum.add (x a.val)) v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih (fun b hb => h b (by simp [hb])) (hv.add (h a (by simp)))
theorem isK_linear {w : ℕ} (h : NodeOk P w) (b : Bits P m) (hx : ∀ a ∈ operands (node P w).op, (m.points a).There)
    (hu : ∀ p ∈ coefficients (node P w).op, (m.publics p).There) : IsK (linear (node P w) m.points m.publics) := by
  obtain ⟨-, -, -, -, h⟩ := h
  unfold linear
  split <;> rename_i e <;> first | exact isK_k _ | simp only [e, operands, coefficients, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h hx hu
  · exact (b.points _ h.2.1.1.2.1 hx.1).add (b.points _ h.2.2.1.2.1 hx.2)
  · exact (b.points _ h.2.1.2.1 hx).add (isK_k _)
  · exact (b.points _ h.2.1.1.2.1 hx).mul (b.publics _ h.2.2.1.2.1 hu)
  · exact (b.points _ h.2.1.1.2.1 hx).add (b.publics _ h.2.2.1.2.1 hu)
  · exact isK_foldl _ (fun a ha => b.points _ (h.2.2 a ha).1.2.1 (hx _ (List.mem_map.2 ⟨a, ha, rfl⟩))) (isK_k _)
theorem formed_grows (hp : Framed P) {w : ℕ} (hw : w < P.nodes.val.length) (hl : Local (node P w).op) (b : Bits P m)
    (f : Formable P m w me) : Grows P m (formed P m w me) ∧ ((formed P m w me).points w).There := by
  by_cases e : ∃ U, (node P w).op = .OfSet U
  · obtain ⟨U, e⟩ := e
    simp only [formed, e]
    exact ⟨grows_points (local_free hl) (isK_k _).there fun _ => isK_k _, by simpa using (isK_k _).there⟩
  have f' : (∀ a ∈ operands (node P w).op, (m.points a).There ∧ (Knows P w me → (m.values a).There)) ∧
      ∀ p ∈ coefficients (node P w).op, (m.publics p).There := by
    unfold Formable at f; split at f
    · exact absurd ⟨_, ‹_›⟩ e
    · exact f
  have k1 := isK_linear (hp.nodes w hw) b (fun a t => (f'.1 a t).1) f'.2
  obtain ⟨v, ev⟩ : ∃ v, formed P m w me = { m with points := update m.points w (linear (node P w) m.points m.publics), values := v } := by
    unfold formed; dsimp only; split
    · exact absurd ⟨_, ‹_›⟩ e
    · exact ⟨_, rfl⟩
  rw [ev]
  exact ⟨(grows_points (local_free hl) k1.there fun _ => k1).trans (grows_rest v m.handed), by simpa using k1.there⟩
/-- The pass over the sums that wait. -/
theorem form_pass (hp : Framed P) (l : List ℕ) (hl : ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) (m : Mem) (left : List ℕ)
    (b : Bits P m) :
    let a := l.foldl (init := (m, left)) fun a w => if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])
    Grows P m a.1 ∧ (∀ w ∈ a.2, w ∈ left ∨ w ∈ l) ∧ (∀ w ∈ left, w ∈ a.2) ∧ ∀ w ∈ l, w ∈ a.2 ∨ (a.1.points w).There := by
  induction l generalizing m left with
  | nil => exact ⟨.refl P m, fun w h => .inl h, fun w h => h, by simp⟩
  | cons w l ih =>
    have hw := hl w (by simp)
    have hl' : ∀ u ∈ l, u < P.nodes.val.length ∧ Local (node P u).op := fun u h => hl u (by simp [h])
    simp only [List.foldl_cons]
    by_cases f : Formable P m w me
    · rw [if_pos f]
      obtain ⟨g, fo⟩ := formed_grows hp hw.1 hw.2 b f
      obtain ⟨g', h1, h2, h3⟩ := ih hl' _ left (g.bits b)
      refine ⟨g.trans g', fun u t => (h1 u t).imp_right fun t => by simp [t], h2, fun u t => ?_⟩
      rcases List.mem_cons.1 t with rfl | t
      · exact .inr (g'.points _ fo)
      · exact h3 u t
    · rw [if_neg f]
      obtain ⟨g', h1, h2, h3⟩ := ih hl' m (left ++ [w]) b
      refine ⟨g', fun u t => ?_, fun u t => h2 u (by simp [t]), fun u t => ?_⟩
      · rcases h1 u t with t | t
        · rcases List.mem_append.1 t with t | t
          · exact .inl t
          · exact .inr (by simp at t; simp [t])
        · exact .inr (by simp [t])
      · rcases List.mem_cons.1 t with rfl | t
        · exact .inl (h2 _ (by simp))
        · exact h3 u t

/-! ## Draws -/
theorem shape_total (aes k rid G) (n : Node) (a h x y) : Shape n.ring (total aes k rid G n a h x y) := by
  unfold total Shape; cases n.ring <;> exact ⟨_, rfl⟩
theorem drawn_or (aes k rid D) (w : ℕ) : Shape (node P w).ring ((drawnOn aes P k rid D m).points w) ∨
    (drawnOn aes P k rid D m).points w = m.points w := by
  simp only [drawnOn]
  split
  iterate 2
    split
    · exact .inl (shape_total ..)
    · exact .inr rfl
  exact .inr rfl
theorem drawn_at (aes k rid) {D : ℕ → Prop} {w G a} (e : (node P w).op = .Drawn G a) (h : D G.val) :
    Shape (node P w).ring ((drawnOn aes P k rid D m).points w) := by
  simp only [drawnOn, e, if_pos h]
  exact shape_total ..
theorem grows_drawn (aes k rid D) : Grows P m (drawnOn aes P k rid D m) := by
  have o := drawn_or (P := P) (m := m) aes k rid D
  refine ⟨fun w t => ?_, fun _ t => t, fun w _ t => ?_, fun b => ⟨fun w r t => ?_, b.publics⟩, rfl⟩
  · exact (o w).elim (·.there) fun e => e ▸ t
  · exact (o w).elim id fun e => e ▸ t
  · exact (o w).elim (fun s => by rwa [r] at s) fun e => e ▸ b.points w r (e ▸ t)

/-! ## Steps that may halt -/
/-- The step finds all that it reads, and its result meets Q. -/
def Fine {α : Type} (a : Halts α) (Q : α → Prop) : Prop := a ≠ .error .missing ∧ ∀ r, a = .ok r → Q r
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem Fine.pure {a : α} (h : Q a) : Fine (pure a) Q := ⟨by simp [Pure.pure, Except.pure], fun r e => by cases e; exact h⟩
theorem Fine.bind {a : Halts α} {f : α → Halts β} (h : Fine a Q) (hf : ∀ r, Q r → Fine (f r) R) : Fine (a >>= f) R := by
  cases a with
  | ok r => exact hf r (h.2 r rfl)
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), fun r c => by cases c⟩
theorem Fine.map {a : Halts α} {f : α → β} (h : Fine a fun r => R (f r)) : Fine (f <$> a) R := by
  cases a with
  | ok r => exact ⟨fun c => (by cases c), fun r' c => by cases c; exact h.2 r rfl⟩
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), fun r c => by cases c⟩
theorem Fine.mono {a : Halts α} {Q' : α → Prop} (h : Fine a Q) (i : ∀ r, Q r → Q' r) : Fine a Q' := ⟨h.1, fun r e => i r (h.2 r e)⟩
theorem Fine.need {p : Prop} {f : Unit → Halts β} (hp : p) (hf : Fine (f ()) R) : Fine (need p >>= f) R := by
  simpa [Batch.need, hp, Bind.bind, Except.bind] using hf
theorem Fine.draws {o : Option α} (h : ∀ r, o = some r → Q r) : Fine (draws o) Q := by
  cases o with
  | none => exact ⟨fun c => (by cases c), fun r c => by cases c⟩
  | some r => exact ⟨fun c => (by cases c), fun r' c => by cases c; exact h r rfl⟩
theorem Fine.any (o : Option α) : Fine (Batch.draws o) fun _ => True := .draws fun _ _ => trivial
theorem Fine.dry : Fine (.error .dry) Q := ⟨fun c => (by cases c), fun r c => by cases c⟩
/-- A loop whose steps are fine keeps an invariant on what is done. -/
theorem Fine.foldlM (l : List β) (f : α → β → Halts α) (I : List β → α → Prop) (a : α) (h0 : I [] a)
    (hs : ∀ u b v, l = u ++ b :: v → ∀ a, I u a → Fine (f a b) (I (u ++ [b]))) : Fine (l.foldlM f a) (I l) := by
  suffices ∀ v u a, l = u ++ v → I u a → Fine (v.foldlM f a) (I l) from this l [] a rfl h0
  intro v
  induction v with
  | nil => intro u a e h; rw [e, List.append_nil]; exact .pure h
  | cons b v ih =>
    intro u a e h
    rw [List.foldlM_cons]
    exact (hs u b v e a h).bind fun r hr => ih (u ++ [b]) r (by simp [e]) hr
end

end Refine.SeedEngine.Batch.Proof.SafeRun
