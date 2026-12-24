import SeedEngine.OnFamily.Statement
import SeedEngine.Main
/-! The engine on a family is the engine behind a layer that names fixed streams. -/
noncomputable section
namespace SeedEngine.OnFamily.Proof
open Common Finset Function Classical Setting

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem abs_inv {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    {Inv : σ → Prop} (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)

variable {G : Setting} [G.Chosen] {𝒰 : Finset G.Sets} {z : G.Stream} {Φ : Finset (Finset G.H)} {X : G.Profile}

theorem on_on (t : G.Table) : (t.on 𝒰 z Φ).on 𝒰 z Φ = t.on 𝒰 z Φ := by
  simp only [Table.on, Table.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3 funext n U; split_ifs <;> rfl
  funext r g B; split_ifs <;> rfl

theorem family_family (s : G.Real) : (s.onFamily 𝒰 z Φ).onFamily 𝒰 z Φ = s.onFamily 𝒰 z Φ := by
  simp only [Real.onFamily, on_on, Option.map_map, comp_def]

/-- The state with other streams. -/
def reset (s : G.Real) (h : G.Table) (k : Option (G.Program → G.Table)) : G.Real := { s with hid := h, known := k }

/-- The table with other streams for covers. -/
abbrev recover (t : G.Table) (c : ZMod (2 ^ 16) → G.Dg → Finset G.H → (b : G.Bundle) → (G.carrier b).T) : G.Table := { t with cover := c }

theorem send_cover (L : G.Live) (t : G.Table) (c) (h : ∀ v j, covering L.req.prog (recover t c) v j = covering L.req.prog t v j) (j y) :
    L.send X (recover t c) j y = L.send X t j y := by
  have e : L.padded (recover t c) j y = L.padded t j y := funext fun x => by simp only [Live.padded, padding, h]; rfl
  have m : L.message (recover t c) j y = L.message t j y := by funext w x; simp only [Live.message, e]; rfl
  simp only [Live.send, m]; rfl

/-- The programs of open runs have a property. -/
def Open (O : G.Program → Prop) (s : G.Real) : Prop := ∀ i n L, s.runs i n = .joining L ∨ s.runs i n = .live L → O L.req.prog

/-- A step reads streams through `Real.table` alone, the streams for covers through their sums, and it keeps them. -/
theorem frame {O : G.Program → Prop} (s : G.Real) (hs : Open O s) (h : G.Table) (k : Option (G.Program → G.Table))
    (e : ∀ P, ∃ c, (reset s h k).table P = recover (s.table P) c ∧ (O P → ∀ v j, covering P (recover (s.table P) c) v j = covering P (s.table P) v j))
    (some' : k.isSome = s.known.isSome) (c : G.Call) (hc : ∀ k, c ≠ .fix k) :
    engine X c (reset s h k) = (fun r => (r.1, reset r.2 h k)) <$> engine X c s := by
  choose w e cov using e
  have e : (reset s h k).table = fun P => recover (s.table P) (w P) := funext e
  cases c with
  | fix k => exact absurd rfl (hc k)
  | hash y => rfl
  | store | result => rfl
  | peek i n late => simp only [engine, e]; rfl
  | draw i =>
    simp only [engine, show (reset s h k).known = k from rfl, some']
    split_ifs <;> rfl
  | start i x priv =>
    simp only [engine, e]
    cases X.parse x with
    | none => rfl
    | some y =>
      dsimp only
      rw [apply_ite (Functor.map _)]
      exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  | join i n y entry =>
    simp only [engine, e, show (reset s h k).runs = s.runs from rfl]
    cases r : s.runs i n <;> try rfl
    rename_i L
    dsimp only
    rw [send_cover L _ _ (cov _ (hs i n L (.inl r)))]
    split_ifs
    · simp only [map_bind, map_pure]; rfl
    · rfl
  | reply i n y entry =>
    simp only [engine, e, show (reset s h k).runs = s.runs from rfl]
    cases r : s.runs i n <;> try rfl
    rename_i L
    dsimp only
    split_ifs
    · simp only [map_bind]
      refine congrArg _ (funext fun a => ?_)
      rcases a with _ | v
      · rfl
      · dsimp only
        rw [send_cover { L with view := v } _ _ (cov _ (hs i n L (.inr r)))]
        simp only [map_bind, map_pure]; rfl
    · rfl
  | aside i n p y =>
    simp only [engine, show (reset s h k).runs = s.runs from rfl]
    cases s.runs i n <;> rfl
  | verdict i n y =>
    simp only [engine, e, show (reset s h k).runs = s.runs from rfl]
    cases s.runs i n <;> try rfl
    dsimp only
    rw [apply_ite (Functor.map _)]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl

theorem leaves_bind {Q α β : Type} {R : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (hp : Common.Leaves P p) {f : α → Prog Q R β}
    (hf : ∀ a, P a → Common.Leaves P' (f a)) : Common.Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)

theorem leaves_true {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Common.Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem send_req (L : G.Live) (t j y) : Common.Leaves (fun r => r.2.req = L.req) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  split_ifs <;> first | exact leaves_bind (leaves_true _) fun _ _ => rfl | rfl

theorem Open.put {O : G.Program → Prop} {s s' : G.Real} (hs : Open O s) {i n r} (e : s'.runs = put s.runs i n r)
    (h : ∀ L, r = .joining L ∨ r = .live L → O L.req.prog) : Open O s' := fun i' n' L k => by
  rw [e] at k
  by_cases a : i' = i ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := a
    simp only [Setting.put, update_self] at k
    exact h L k
  · refine hs i' n' L ?_
    by_cases b : i' = i
    · subst b
      simpa only [Setting.put, update_self, update_of_ne (fun c => a ⟨rfl, c⟩)] using k
    · simpa only [Setting.put, update_of_ne b] using k

theorem open_step {O : G.Program → Prop} (hX : ∀ x y, X.parse x = some y → O y.prog) {s : G.Real} (hs : Open O s) (c : G.Call) :
    Common.Leaves (fun r => Open O r.2) (engine X c s) := by
  cases c with
  | hash y => exact fun _ => hs
  | fix | store | result | peek => exact hs
  | draw i => simp only [engine]; split_ifs; exacts [fun _ => hs, hs]
  | start i x priv =>
    simp only [engine]
    cases e : X.parse x with
    | none => exact hs
    | some y =>
      dsimp only
      split_ifs
      · exact fun _ => hs.put rfl fun L k => by rcases k with k | k <;> cases k; exact hX x y e
      · exact hs
  | join i n y entry =>
    simp only [engine]
    cases r : s.runs i n <;> try exact hs
    rename_i L
    dsimp only
    split_ifs
    · exact leaves_bind (send_req L _ _ _) fun a e => hs.put rfl fun L' k => by
        rcases k with k | k <;> cases k; exact e ▸ hs i n L (.inl r)
    · exact hs.put rfl fun L' k => by rcases k with k | k <;> cases k
  | reply i n y entry =>
    simp only [engine]
    cases r : s.runs i n <;> try exact hs
    rename_i L
    dsimp only
    split_ifs
    · refine leaves_bind (leaves_true _) fun a _ => ?_
      rcases a with _ | v
      · exact hs.put rfl fun L' k => by rcases k with k | k <;> cases k
      · exact leaves_bind (send_req { L with view := v } _ _ _) fun a e => hs.put rfl fun L' k => by
          rcases k with k | k <;> cases k; exact e ▸ hs i n L (.inr r)
    · exact hs.put rfl fun L' k => by rcases k with k | k <;> cases k
  | aside i n p y =>
    simp only [engine]
    cases r : s.runs i n <;> try exact hs
    have o := hs i n _ (.inr r)
    refine hs.put rfl fun L' k => ?_
    split_ifs at k <;> rcases k with k | k <;> cases k
    exact o
  | verdict i n y =>
    simp only [engine]
    cases r : s.runs i n <;> try exact hs
    dsimp only
    split_ifs <;> exact hs.put rfl fun L' k => by rcases k with k | k <;> cases k

/-! ## Hidden keys outside `Φ` move into those of the anchor -/

variable (Φ) in
/-- The sets of honest holders with a key in `Φ`, or with none. -/
def honestIn (b : Prop) : Finset (Finset G.H) := {B ∈ G.family | (B ∈ Φ ↔ b) ∧ Disjoint B G.corrupt}

theorem mem_in {B : Finset G.H} {p : Prop} : B ∈ honestIn Φ p ↔ B ∈ G.family ∧ (B ∈ Φ ↔ p) ∧ Disjoint B G.corrupt := @mem_filter _ _ (_) _ _

variable (Φ) in
/-- Values at the keys in `Φ` that give the covers of the other hidden keys. -/
def moved (t : G.Table) (r : ZMod (2 ^ 16)) (g : G.Dg) (B : Finset G.H) (b : G.Bundle) : (G.carrier b).T :=
  if B ∈ honestIn Φ True then epsilon (fun d : Finset G.H → (G.carrier b).T => ∀ j, ∑ A ∈ honestIn Φ True, d A * (G.carrier b).slots.word univ A j =
    ∑ A ∈ honestIn Φ False, t.cover r g A b * (G.carrier b).slots.word univ A j) B else 0

theorem moved_same (t : G.Table) (c) (h : ∀ r g B, B ∉ Φ → c r g B = t.cover r g B) : moved Φ (recover t c) = moved Φ t := by
  funext r g B b
  have e (j) : ∑ A ∈ honestIn Φ False, c r g A b * (G.carrier b).slots.word univ A j =
      ∑ A ∈ honestIn Φ False, t.cover r g A b * (G.carrier b).slots.word univ A j :=
    sum_congr rfl fun A hA => by rw [h r g A (mem_in.1 hA).2.1.1]
  simp only [moved, e]

theorem moved_out (t : G.Table) (r g) {B} (h : B ∉ Φ) : moved Φ t r g B = 0 :=
  funext fun b => if_neg fun k => h ((mem_in.1 k).2.1.2 trivial)

variable (Φ) in
/-- The shear. -/
def shear : G.Table ≃ G.Table where
  toFun t := recover t (t.cover + moved Φ t)
  invFun t := recover t (t.cover - moved Φ t)
  left_inv t := by
    have := moved_same (Φ := Φ) t (t.cover + moved Φ t) fun r g B h => by simp [moved_out t r g h]
    show recover t (t.cover + moved Φ t - moved Φ (recover t (t.cover + moved Φ t))) = t
    rw [this, add_sub_cancel_right]
  right_inv t := by
    have := moved_same (Φ := Φ) t (t.cover - moved Φ t) fun r g B h => by simp [moved_out t r g h]
    show recover t (t.cover - moved Φ t + moved Φ (recover t (t.cover - moved Φ t))) = t
    rw [this, sub_add_cancel]

theorem moved_spec (card : ∀ B ∈ G.family, #B = Fintype.card G.σ + 1) (sub : Φ ⊆ G.family) {O : Finset G.H} (hO : #O = Fintype.card G.σ)
    (hon : Disjoint O G.corrupt) (key : ∀ j ∉ O, insert j O ∈ Φ) (t : G.Table) (r g b) (j : G.H) :
    ∑ B ∈ honestIn Φ True, moved Φ t r g B b * (G.carrier b).slots.word univ B j =
      ∑ B ∈ honestIn Φ False, t.cover r g B b * (G.carrier b).slots.word univ B j := by
  have fam (p : Prop) : ∀ B ∈ honestIn Φ p, B ⊆ univ ∧ #B = Fintype.card G.σ + 1 := fun B hB => ⟨subset_univ _, card B (mem_in.1 hB).1⟩
  have ex := SeedEngine.Proof.Cover.covers_span (G.carrier b).slots (M := univ) (fam True) hO (T := G.corruptᶜ \ O)
    (fun l hl => by
      obtain ⟨a, c⟩ := mem_sdiff.1 hl
      have : insert l O ∈ honestIn Φ True := mem_in.2 ⟨sub (key l c), iff_true_intro (key l c), disjoint_insert_left.2 ⟨mem_compl.1 a, hon⟩⟩
      exact ⟨c, by convert this⟩)
    (SeedEngine.Proof.Cover.decode_cover _ (fam False) (t.cover r g · b)) fun l hl a c => by
      rw [SeedEngine.Proof.Cover.cover_eq _ _ hl]
      refine sum_eq_zero fun B hB => ?_
      rw [SeedEngine.Proof.Cover.word_zero _ hl fun m => c (mem_sdiff.2 ⟨mem_compl.2 (disjoint_left.1 (mem_in.1 hB).2.2 m), a⟩), mul_zero]
  have := epsilon_spec (p := fun d : Finset G.H → (G.carrier b).T => ∀ j, ∑ A ∈ honestIn Φ True, d A * (G.carrier b).slots.word univ A j =
    ∑ A ∈ honestIn Φ False, t.cover r g A b * (G.carrier b).slots.word univ A j) (ex.imp fun d h j => by
      have := h j (mem_univ j)
      rwa [SeedEngine.Proof.Cover.cover_eq _ _ (mem_univ j), SeedEngine.Proof.Cover.cover_eq _ _ (mem_univ j)] at this) j
  exact (sum_congr rfl fun B hB => by rw [moved, if_pos hB]).trans this

/-- One bijection of hidden streams serves all programs of the profile. -/
theorem exists_shear (hU : G.plus ∈ 𝒰) (hA : Anchored Φ X) : ∃ (σ : G.Table ≃ G.Table) (O : G.Program → Prop),
    (∀ x y, X.parse x = some y → O y.prog) ∧ ∀ (t k : G.Table) (P), k.on 𝒰 z Φ = k → ∃ c, ((σ t).on 𝒰 z Φ).mix k = recover (t.mix k) c ∧
      (O P → ∀ v j, covering P (recover (t.mix k) c) v j = covering P (t.mix k) v j) := by
  rcases hA with all | ⟨sub, card, prep, O, hO, hon, key⟩
  · refine ⟨.refl _, fun _ => True, fun _ _ _ => trivial, fun t k P _ => ⟨((t.on 𝒰 z Φ).mix k).cover, by
      simp only [Table.mix, Table.on, if_pos hU, Equiv.refl_apply, recover], fun _ v j => funext fun x => ?_⟩⟩
    cases x <;> try rfl
    refine sum_congr rfl fun B hB => ?_
    have := ((@mem_filter _ _ (_) _ _).1 ((@mem_filter _ _ (_) _ _).1 hB).1).1
    simp only [Table.mix, Table.on, if_pos (all this)]
  · refine ⟨shear Φ, fun P => P.preparers = univ, prep, fun t k P _ => ⟨(((shear Φ t).on 𝒰 z Φ).mix k).cover, by
      simp only [Table.mix, Table.on, if_pos hU, shear, Equiv.coe_fn_mk, recover], fun e v j => funext fun x => ?_⟩⟩
    cases x <;> try rfl
    rename_i b
    have m := moved_spec card sub hO hon key t (v.len + 1 : ℕ) v.now b j
    simp only [covering, e, subset_univ, filter_true]
    rw [SeedEngine.Proof.Cover.cover_eq _ _ (mem_univ j), SeedEngine.Proof.Cover.cover_eq _ _ (mem_univ j), ← sub_eq_zero, ← sub_eq_zero.2 m,
      ← sum_sub_distrib, honestIn, honestIn, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun B hB => ?_
    simp only [Table.mix, Table.on, shear, Equiv.coe_fn_mk, recover, Pi.add_apply]
    by_cases a : B ∈ Φ <;> by_cases c : Disjoint B G.corrupt <;> simp [a, c, add_mul]

/-- No party has drawn a salt. -/
def Blank (s : G.Real) : Prop := s.known = none ∧ (∀ i, s.salt i = none) ∧ (∀ i n, s.runs i n = .unused) ∧ ∀ i n, s.joined i n = none

variable (𝒰 z Φ) in
/-- Known streams stand at members only, or none are named yet. -/
def Inv (O : G.Program → Prop) (s : G.Real) : Prop := Open O s ∧ (Blank s ∨ ∃ k, s.known = some k ∧ ∀ P, (k P).on 𝒰 z Φ = k P)

/-- Before streams are named, a step reads none. -/
theorem blank_step {s : G.Real} (b : Blank s) (c : G.Call) (hc : ∀ k, c ≠ .fix k) (h : G.Table) :
    engine X c (reset s h none) = (fun r => (r.1, reset r.2 h none)) <$> engine X c s ∧ Common.Leaves (fun r => Blank r.2 ∧ r.2.hid = s.hid) (engine X c s) := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := b
  have b : Blank s ∧ s.hid = s.hid := ⟨⟨b₁, b₂, b₃, b₄⟩, rfl⟩
  cases c with
  | fix k => exact absurd rfl (hc k)
  | hash y => exact ⟨rfl, fun _ => b⟩
  | store => exact ⟨rfl, b⟩
  | result => exact ⟨rfl, b⟩
  | peek i n late => exact ⟨by simp only [engine, reset, b₄, Option.bind_none]; rfl, b⟩
  | draw i => simp only [engine, reset, b₁, Option.isSome_none, Bool.false_eq_true, and_false, if_false]; exact ⟨by simp [b₁], b⟩
  | start i x priv =>
    simp only [engine, reset]
    cases X.parse x with
    | none => exact ⟨rfl, b⟩
    | some y =>
      dsimp only
      have n : ¬ y.Fits i (s.salt i) priv (fun g k o => (s.memory i g k o).bind (·.address)) (s.stood i) := fun f => by
        simpa [b₂] using f.2.1
      rw [if_neg n]
      exact ⟨if_neg n, b⟩
  | join i n | reply i n | aside i n | verdict i n => simp only [engine, reset, b₃]; exact ⟨rfl, b⟩

theorem leaves_map {Q α β : Type} {R : Q → Type} {P : β → Prop} (f : α → β) (h : ∀ a, P (f a)) (p : Prog Q R α) : Common.Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih

theorem map_congr {Q α β : Type} {R : Q → Type} {P : α → Prop} {f g : α → β} (h : ∀ a, P a → f a = g a) {p : Prog Q R α}
    (hp : Common.Leaves P p) : f <$> p = g <$> p := by
  induction p with
  | ret a => exact congrArg Prog.ret (h a hp)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (hp b))

theorem leaves_mono {Q α : Type} {R : Q → Type} {P P' : α → Prop} (h : ∀ a, P a → P' a) {p : Prog Q R α} (hp : Common.Leaves P p) : Common.Leaves P' p := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)

theorem keeps (s : G.Real) (c : G.Call) (hc : ∀ k, c ≠ .fix k) :
    Common.Leaves (fun r => r.2.hid = s.hid ∧ r.2.known = s.known) (engine X c s) := by
  have same := frame (X := X) (O := fun _ => True) s (fun _ _ _ _ => trivial) s.hid s.known (fun P => ⟨_, rfl, fun _ _ _ => rfl⟩) rfl c hc
  rw [show engine X c s = _ from same]
  exact leaves_map (P := fun r : _ × G.Real => r.2.hid = s.hid ∧ r.2.known = s.known) _ (fun _ => ⟨rfl, rfl⟩) _

theorem leaves_and {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Common.Leaves P p) (h' : Common.Leaves P' p) :
    Common.Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)

section Step
variable {σ : G.Table ≃ G.Table} {O : G.Program → Prop} (hX : ∀ x y, X.parse x = some y → O y.prog)
  (hσ : ∀ (t k : G.Table) (P), k.on 𝒰 z Φ = k → ∃ c, ((σ t).on 𝒰 z Φ).mix k = recover (t.mix k) c ∧
    (O P → ∀ v j, covering P (recover (t.mix k) c) v j = covering P (t.mix k) v j))

variable (𝒰 z Φ σ) in
/-- The state on the family that stands for a state on all sets. -/
def image (s : G.Real) : G.Real := (reset s (σ s.hid) s.known).onFamily 𝒰 z Φ

include hX hσ in
/-- A step on the streams of members is the step itself. -/
theorem step {s : G.Real} (hs : Inv 𝒰 z Φ O s) (c : G.Call) (hc : ∀ k, c ≠ .fix k) :
    engine X c (image 𝒰 z Φ σ s) = (fun r => (r.1, image 𝒰 z Φ σ r.2)) <$> engine X c s ∧
      Common.Leaves (fun r => Inv 𝒰 z Φ O r.2) (engine X c s) := by
  have op := open_step hX hs.1 c
  rcases hs with ⟨o, b | ⟨k, hk, fixd⟩⟩
  · obtain ⟨e, l⟩ := blank_step (X := X) b c hc ((σ s.hid).on 𝒰 z Φ)
    refine ⟨?_, leaves_and op (leaves_mono (fun _ a => .inl a.1) l)⟩
    rw [show image 𝒰 z Φ σ s = reset s ((σ s.hid).on 𝒰 z Φ) none by simp only [image, Real.onFamily, reset, b.1, Option.map_none], e]
    exact map_congr (fun r a => by simp only [image, Real.onFamily, reset, a.1.1, a.2, Option.map_none]) l
  · have l := keeps (X := X) s c hc
    have kk : s.known.map (fun k P => (k P).on 𝒰 z Φ) = s.known := by rw [hk]; exact congrArg some (funext fixd)
    refine ⟨?_, leaves_and op (leaves_mono (fun r a => .inr ⟨k, a.2.trans hk, fixd⟩) l)⟩
    rw [show image 𝒰 z Φ σ s = reset s ((σ s.hid).on 𝒰 z Φ) s.known by simp only [image, Real.onFamily, reset, kk],
      frame s o _ _ (fun P => by simpa only [Real.table, reset, hk, Option.getD_some] using hσ s.hid (k P) P (fixd P)) rfl c hc]
    exact map_congr (fun r a => by simp only [image, Real.onFamily, reset, a.1, a.2, kk]) l
end Step

/-- **The same world.** -/
theorem same (hU : G.plus ∈ 𝒰) (hA : Anchored Φ X) {α : Type} (A : Prog G.Call (Call.Ans G) α) :
    (realOn 𝒰 z Φ X).law A = (real X).law (A.via (onMembers 𝒰 z Φ)) := by
  obtain ⟨σ, O, hX, hσ⟩ := exists_shear (z := z) hU hA
  let abs (u : G.Real × G.oracle.σ) : G.Real × G.oracle.σ := (u.1.onFamily 𝒰 z Φ, u.2)
  let img (u : G.Real × G.oracle.σ) : G.Real × G.oracle.σ := (image 𝒰 z Φ σ u.1, u.2)
  have fam (s : G.Real) : (image 𝒰 z Φ σ s).onFamily 𝒰 z Φ = image 𝒰 z Φ σ s := family_family _
  let h' (c : G.Call) (u : G.Real × G.oracle.σ) := (under G.oracle.answer (covered 𝒰 z Φ X) c u).map fun r => (r.1, abs r.2)
  have left (u) : (lawWith (under G.oracle.answer (covered 𝒰 z Φ X)) A u).map (fun r => (r.1, abs r.2)) = lawWith h' A (abs u) :=
    lawWith_abs abs (fun c u => by simp only [h', abs, under, covered, family_family]) A u
  have right (u) (hu : Inv 𝒰 z Φ O u.1) : (lawWith (fun c t => lawWith (under G.oracle.answer (engine X)) (onMembers 𝒰 z Φ c) t) A u).map
      (fun r => (r.1, img r.2)) = lawWith h' A (img u) := by
    refine abs_inv img (Inv := fun u => Inv 𝒰 z Φ O u.1) (fun c u hu => ?_) (fun c u hu r hr => ?_) A hu
    · by_cases f : ∃ k, c = .fix k
      · obtain ⟨k, rfl⟩ := f
        simp only [onMembers, lawWith_call, h', abs, img, under, covered, fam, engine, lawWith_pure, PMF.pure_map]
        cases e : u.1.known <;> simp [image, reset, Real.onFamily, e, on_on]
      · have hc : ∀ k, c ≠ .fix k := fun k e => f ⟨k, e⟩
        rw [show onMembers 𝒰 z Φ c = call c by cases c <;> first | rfl | exact absurd rfl (hc _), lawWith_call]
        simp only [h', abs, img, under, covered, fam, (step hX hσ hu c hc).1]
        refine ext_mean fun φ => ?_
        simp only [mean_map, mean_lawWith_map, fam]
    · by_cases f : ∃ k, c = .fix k
      · obtain ⟨k, rfl⟩ := f
        simp only [onMembers, lawWith_call, under, engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr
        rcases hu with ⟨o, b | ⟨k', hk, fixd⟩⟩
        · exact ⟨o, .inr ⟨_, by simp only [b.1]; rfl, fun P => on_on _⟩⟩
        · exact ⟨o, .inr ⟨k', by simp only [hk]; rfl, fixd⟩⟩
      · have hc : ∀ k, c ≠ .fix k := fun k e => f ⟨k, e⟩
        rw [show onMembers 𝒰 z Φ c = call c by cases c <;> first | rfl | exact absurd rfl (hc _), lawWith_call] at hr
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact lawWith_leaves (step hX hσ hu c hc).2 _ w hw
  let first (t : G.Table) : G.Real :=
    ⟨t, none, fun _ _ => none, 0, fun _ => none, fun _ _ => .unused, fun _ _ => none, fun _ _ _ _ => none, fun _ _ _ => none⟩
  have one (t T) : (lawWith (under G.oracle.answer (covered 𝒰 z Φ X)) A (first (σ t), T)).map Prod.fst =
      (lawWith (under G.oracle.answer (engine X)) (A.via (onMembers 𝒰 z Φ)) (first t, T)).map Prod.fst := by
    have a := congrArg (PMF.map Prod.fst) ((left (first (σ t), T)).trans (right (first t, T)
      ⟨fun _ _ _ k => k.elim nofun nofun, .inl ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩).symm)
    rw [PMF.map_comp, PMF.map_comp] at a
    exact a.trans (congrArg (PMF.map Prod.fst) (lawWith_via (onMembers 𝒰 z Φ) A _).symm)
  show ((unif G.Table).bind fun t => G.oracle.start.map (first t, ·)).bind _ = ((unif G.Table).bind fun t => G.oracle.start.map (first t, ·)).bind _
  refine (PMF.bind_bind _ _ _).trans (.trans ?_ (PMF.bind_bind _ _ _).symm)
  refine (congrArg (PMF.bind · _) (unif_map_equiv σ).symm).trans ((PMF.bind_map _ _ _).trans (congrArg _ (funext fun t => ?_)))
  exact (PMF.bind_map _ _ _).trans (.symm ((PMF.bind_map _ _ _).trans (congrArg _ (funext fun T => (one t T).symm))))

/-- Once streams are named, the layer changes nothing. -/
theorem named {α : Type} (A : Prog G.Call (Call.Ans G) α) (u : G.Real × G.oracle.σ) (hu : u.1.known.isSome) :
    lawWith (real X).answer (A.via (onMembers 𝒰 z Φ)) u = lawWith (real X).answer A u := by
  have e (c : G.Call) (u : G.Real × G.oracle.σ) (hu : u.1.known.isSome) :
      lawWith (real X).answer (onMembers 𝒰 z Φ c) u = (real X).answer c u := by
    cases c with
    | fix k =>
      obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 hu
      simp only [onMembers, lawWith_call, real, under, engine, hk, Option.getD_some]
    | _ => exact lawWith_call _ _ _
  refine (lawWith_via (onMembers 𝒰 z Φ) A u).trans (lawWith_congr (Inv := fun u : G.Real × G.oracle.σ => u.1.known.isSome) e
    (fun c u hu r hr => ?_) A hu)
  rw [e c u hu] at hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  by_cases f : ∃ k, c = .fix k
  · obtain ⟨k, rfl⟩ := f
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
    rfl
  · exact (congrArg Option.isSome (lawWith_leaves (keeps (X := X) u.1 c fun k e => f ⟨k, e⟩) _ w hw).2).trans hu

theorem passesCovered : PassesCovered := fun G _ 𝒰 z Φ hU X hA p hp => by
  rw [same hU hA]
  unfold Env.law
  refine congrArg _ (funext fun u => congrArg _ ?_)
  rw [Plan.run, via_bind, via_call, lawWith_seq, lawWith_seq]
  rw [show onMembers 𝒰 z Φ (.fix fun _ => p.known) = call (R := Call.Ans G) (.fix fun _ => p.known) by
    show call (R := Call.Ans G) (.fix fun _ => p.known.on 𝒰 z Φ) = _; exact congrArg (fun t : G.Table => (Prog.ask (.fix fun _ => t) .ret : Prog G.Call (Call.Ans G) Unit)) hp]
  refine bind_congr_support _ fun r hr => named (X := X) _ _ ?_
  rw [lawWith_call] at hr
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hw
  rfl

/-- The layer keeps the counts. -/
theorem bound_via {α : Type} {A : Prog G.Call (Call.Ans G) α} {N : Counts} (h : N.Bound A) : N.Bound (A.via (onMembers 𝒰 z Φ)) := by
  have keep {o : G.Call → Bool} (ho : ∀ k k', o (.fix k) = o (.fix k')) {n} (hA : A.Calls o n) : (A.via (onMembers 𝒰 z Φ)).Calls o n := by
    simpa using Prog.Calls.via (o' := o) (k := 1) (fun c => by
      rw [one_mul]
      cases c with
      | fix k => exact ho _ k ▸ Prog.Calls.call (R := Call.Ans G) (o := o) _
      | _ => exact .call _) hA
  refine ⟨keep (fun _ _ => rfl) h.1, keep (fun _ _ => rfl) h.2.1, keep (fun _ _ => rfl) h.2.2.1, keep (fun _ _ => rfl) h.2.2.2.1, ?_⟩
  have few := h.2.2.2.2
  clear h keep
  generalize (∅ : Finset G.Name) = S at few ⊢
  induction A generalizing S with
  | ret a => exact few
  | draw l k ih => exact fun b => ih b S (few b)
  | ask c k ih => cases c <;> exact fun r => ih r _ (few r)

theorem membersOnly : MembersOnly := fun G _ 𝒰 z Φ P k w t n h e hz => by
  have a (U) : w.piece U ((t.on 𝒰 z Φ).src n U) (P.within U.1 h.vals) e =
      if U ∈ 𝒰 then w.piece U (t.src n U) (P.within U.1 h.vals) e else 0 := by
    simp only [Table.on]; split_ifs with m; exacts [rfl, hz U m _]
  refine ⟨by simp only [Program.wire, Points.at, a, sum_ite_mem, univ_inter, Pi.zero_apply, sum_const_zero, zero_add, add_assoc], fun j => ?_⟩
  simp only [Program.wire, Points.at, Points.point, a, ite_mul, zero_mul, sum_filter, Pi.zero_apply, sum_const_zero, zero_add, add_assoc]
  rw [← sum_subset (subset_univ 𝒰) fun U _ hU => by simp [hU]]
  exact congrArg (· + _) (sum_congr rfl fun U hU => by simp [hU])

theorem realizesCovered : RealizesCovered := fun G _ ok 𝒰 z Φ hU X M hX hA k link a b c α A N hN => by
  rw [same hU hA]; exact realizes G ok X M hX k link a b c α _ N (bound_via hN)

theorem coveredAtSize : CoveredAtSize := fun G _ ok 𝒰 z Φ hU X M hX hA l a b α A N hN cap => by
  rw [same hU hA]; exact atSize G ok X M hX l a b α _ N (bound_via hN) cap

variable (𝒰 z Φ) in
/-- The layer for environments that also make offers and choices. -/
def lifted : (c : G.Call ⊕ (G.Offer ⊕ G.Choice)) → G.Testing (Two (Call.Ans G) (Pick.Ans G) c)
  | .inl (.fix k) => call (R := Two (Call.Ans G) (Pick.Ans G)) (.inl (.fix fun P => (k P).on 𝒰 z Φ))
  | c => call c

theorem lifted_via {α : Type} (A : G.Testing α) (b : Bool) :
    (A.via (lifted 𝒰 z Φ)).via (taking X b) = (A.via (taking X b)).via (onMembers 𝒰 z Φ) := by
  rw [via_via, via_via]
  refine congrArg A.via (funext fun c => ?_)
  rcases c with c | o | o
  · cases c <;> rfl
  · simp only [lifted, via_call, taking]; split_ifs <;> rfl
  · simp only [lifted, via_call, taking]; split_ifs <;> rfl

theorem hidesCovered : HidesCovered := fun G _ ok 𝒰 z Φ hU X M hX hA k link a b c α A N hN care => by
  have keep {o : G.Call ⊕ (G.Offer ⊕ G.Choice) → Bool} (ho : ∀ k k', o (.inl (.fix k)) = o (.inl (.fix k'))) (hA : A.Calls o 0) :
      (A.via (lifted 𝒰 z Φ)).Calls o 0 := by
    simpa using Prog.Calls.via (o' := o) (k := 1) (fun c => by
      rw [one_mul]
      rcases c with c | c
      · cases c with
        | fix k => exact ho _ k ▸ Prog.Calls.call (R := Two (Call.Ans G) (Pick.Ans G)) (o := o) _
        | _ => exact .call _
      · exact .call _) hA
  rw [same hU hA, same hU hA, ← lifted_via, ← lifted_via]
  refine hidesReal G ok X M hX k link a b c α _ N (fun b => lifted_via (X := X) A b ▸ bound_via (hN b)) ?_
  exact care.imp (keep fun _ _ => rfl) fun h => ⟨keep (fun _ _ => rfl) h.1, h.2.1, h.2.2.imp_left (keep fun _ _ => rfl)⟩

end SeedEngine.OnFamily.Proof
