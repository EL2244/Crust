import GyreHelped.Proof.Blame.SimInv
import GyreHelped.Proof.Blame.SimMidFill
import GyreHelped.Proof.Blame.SimLift
/-! # Public blame, simulation: moving the checkers' keys and pads in the reduction's run

In the run of `hEngine` the public values read no honest checker's key or pad. These are read by the checker's tests, by the
last message of a row, and by the checker's drop. A step that reads the same tags after the keys and pads are moved takes
the moved state to the moved result. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open Layer (weight)
open scoped BigOperators ENNReal

variable {N r : ℕ}

/-- A move of every checker's key in each batch, and of its pads in each attempt. -/
abbrev Move2 (N r : ℕ) := (ℕ → Fin N → Key r) × (ℕ → ℕ → Fin N → Row → Tag r)

/-- An attempt with each checker's pads moved by `D`. -/
def shA (D : Fin N → Row → Tag r) (t : Attempt N r) : Attempt N r :=
  { t with sg := fun i => ⟨(t.sg i).dealt, (t.sg i).pads + D i⟩ }

/-- A batch with each checker's key moved by `K` and its pads by `D`. -/
def shB (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (B : Batch N r) : Batch N r :=
  { B with
    sg := fun i => ⟨(B.sg i).rho, (B.sg i).keyTags, (B.sg i).key + K i, (B.sg i).keyPads⟩
    attempts := B.attempts.mapIdx fun a t => shA (D a) t }

/-- A state with the keys and pads moved. -/
def shS (F : Move2 N r) (st : State N r) : State N r := st.mapIdx fun b B => shB (F.1 b) (F.2 b) B

/-- The same, beside the engine's state. -/
def shZ {σ : Type} (F : Move2 N r) (z : State N r × σ) : State N r × σ := (shS F z.1, z.2)

/-- The same, on a step's result. -/
def shR {β σ : Type} (F : Move2 N r) (v : β × (State N r × σ)) : β × (State N r × σ) := (v.1, shZ F v.2)

theorem shA_add (D D' : Fin N → Row → Tag r) (t : Attempt N r) : shA D (shA D' t) = shA (D' + D) t := by
  simp only [shA, Pi.add_apply, add_assoc]

theorem shA_zero (t : Attempt N r) : shA 0 t = t := by
  simp only [shA, Pi.zero_apply, add_zero]

theorem shB_add (K K' : Fin N → Key r) (D D' : ℕ → Fin N → Row → Tag r) (B : Batch N r) :
    shB K D (shB K' D' B) = shB (K' + K) (D' + D) B := by
  simp only [shB, Pi.add_apply, add_assoc, List.mapIdx_mapIdx, Function.comp_def, shA_add]

theorem shS_add (F F' : Move2 N r) (st : State N r) : shS F (shS F' st) = shS (F' + F) st := by
  simp only [shS, List.mapIdx_mapIdx, Function.comp_def, shB_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]

theorem shZ_add {σ : Type} (F F' : Move2 N r) (z : State N r × σ) : shZ F (shZ F' z) = shZ (F' + F) z := by
  simp only [shZ, shS_add]

theorem mapIdx_congr' {α β : Type} {l : List α} {f g : ℕ → α → β} (h : ∀ a x, l[a]? = some x → f a x = g a x) :
    l.mapIdx f = l.mapIdx g := by
  refine List.ext_getElem? fun a => ?_
  simp only [List.getElem?_mapIdx]
  cases e : l[a]? with
  | none => rfl
  | some x => simp only [Option.map_some, h a x e]

/-- A move reads its pads at the attempts that exist. -/
theorem shB_congr {K : Fin N → Key r} {D D' : ℕ → Fin N → Row → Tag r} {B : Batch N r}
    (h : ∀ a t, B.attempts[a]? = some t → D a = D' a) : shB K D B = shB K D' B := by
  unfold shB
  rw [mapIdx_congr' (g := fun a t => shA (D' a) t) fun a t e => by rw [h a t e]]

theorem shB_zero (B : Batch N r) : shB 0 0 B = B := by
  have : B.attempts.mapIdx (fun a t => shA ((0 : ℕ → Fin N → Row → Tag r) a) t) = B.attempts := by
    refine List.ext_getElem? fun a => ?_
    simp only [List.getElem?_mapIdx, Pi.zero_apply, shA_zero]
    cases B.attempts[a]? <;> rfl
  unfold shB; rw [this]; simp only [Pi.zero_apply, add_zero]

theorem shS_congr {F F' : Move2 N r} {st : State N r}
    (h : ∀ b B, st[b]? = some B → shB (F.1 b) (F.2 b) B = shB (F'.1 b) (F'.2 b) B) : shS F st = shS F' st :=
  mapIdx_congr' h

theorem shS_eq_self {F : Move2 N r} {st : State N r} (h : ∀ b B, st[b]? = some B → shB (F.1 b) (F.2 b) B = B) :
    shS F st = st := by
  refine List.ext_getElem? fun b => ?_
  simp only [shS, List.getElem?_mapIdx]
  cases e : st[b]? with
  | none => rfl
  | some B => simp only [Option.map_some, h b B e]

theorem shS_get (F : Move2 N r) (st : State N r) (b : ℕ) : (shS F st)[b]? = (st[b]?).map (shB (F.1 b) (F.2 b)) := by
  simp only [shS, List.getElem?_mapIdx]

theorem shS_length (F : Move2 N r) (st : State N r) : (shS F st).length = st.length := by simp [shS]

theorem shB_att (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (B : Batch N r) (a : ℕ) :
    (shB K D B).attempts[a]? = (B.attempts[a]?).map (shA (D a)) := by
  simp only [shB, List.getElem?_mapIdx]

theorem shB_att_length (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (B : Batch N r) :
    (shB K D B).attempts.length = B.attempts.length := by simp [shB]

theorem shS_find (F : Move2 N r) (st : State N r) (b a : ℕ) :
    find (shS F st) b a = (find st b a).map fun p => (shB (F.1 b) (F.2 b) p.1, shA (F.2 b a) p.2) := by
  unfold find
  rw [shS_get]
  cases st[b]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some, Option.bind_some, shB_att]
    cases B.attempts[a]? <;> rfl

theorem shS_find_some (F : Move2 N r) {st : State N r} {b a : ℕ} {B : Batch N r} {t : Attempt N r}
    (h : find st b a = some (B, t)) : find (shS F st) b a = some (shB (F.1 b) (F.2 b) B, shA (F.2 b a) t) := by
  rw [shS_find, h]; rfl

theorem shS_set (F : Move2 N r) (st : State N r) (b : ℕ) (B : Batch N r) :
    shS F (st.set b B) = (shS F st).set b (shB (F.1 b) (F.2 b) B) := by
  simp only [shS, List.mapIdx_set]

theorem shB_put (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (B : Batch N r) (a : ℕ) (t : Attempt N r) :
    shB K D (B.put a t) = (shB K D B).put a (shA (D a) t) := by
  simp only [shB, Batch.put, List.mapIdx_set]

/-- The part of a sum that a checker's key reads: `M - 8 c δ`. -/
def keyed (B : Batch N r) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) : Vec 6 Fq :=
  M - toRow (8 • scale (rowChal row c) (∑ j ∈ B.S, weight B.S j • B.pub.delta j))

theorem sumTag_sh (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (D' : Fin N → Row → Tag r) (B : Batch N r)
    (t : Attempt N r) (i : Fin N) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    sumTag (shB K D B) (shA D' t) i row c M = sumTag B t i row c M + (mac (K i) (keyed B row c M) + D' i row) := by
  show mac ((B.sg i).key + K i) (keyed B row c M) + ((t.sg i).pads row + D' i row) - t.pub.corr i row +
      8 • combine (rowChal row c) ((B.sg i).keyPads - B.pub.keyCorr i) =
    mac (B.sg i).key (keyed B row c M) + (t.sg i).pads row - t.pub.corr i row +
      8 • combine (rowChal row c) ((B.sg i).keyPads - B.pub.keyCorr i) + (mac (K i) (keyed B row c M) + D' i row)
  rw [mac_add_key]; abel


section Comm
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y))

/-- A step of the parties with `hEngine`. -/
abbrev hP (x : Q₀ ⊕ Ask N r) (z : State N r × (Hidden × Opened)) :
    Plain (Two R₀ Ask.Reply x × (State N r × (Hidden × Opened))) :=
  parties up Γ (hEngine Γ A sh s₁) x z

/-- The sum from which the last message of a row is made. -/
def lastX (id : ℕ × ℕ) (d : Vec 6 Fq) (row : Row) (c : Fin 256 → ℤ) (e : Hidden × Opened) : Vec 6 Fq :=
  (openRow Γ s₁ id d c (e.1 id) e.2 row id row).getD 0

/-- The engine's state after a message. -/
def sentE (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ)
    (e : Hidden × Opened) : Hidden × Opened :=
  (e.1, if IsLast Γ B t j row then openRow Γ s₁ id t.d c (e.1 id) e.2 row else e.2)

/-- The move keeps every checker's tag on the sum `M`. -/
def Fix (K : Fin N → Key r) (D : Fin N → Row → Tag r) (B : Batch N r) (row : Row) (c : Fin 256 → ℤ) (M : Vec 6 Fq) :
    Prop := ∀ i, mac (K i) (keyed B row c M) + D i row = 0

theorem send_sh {K : Fin N → Key r} {D : ℕ → Fin N → Row → Tag r} {D' : Fin N → Row → Tag r} {id : ℕ × ℕ}
    {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} {c : Fin 256 → ℤ} {e : Hidden × Opened} (msg : Bytes)
    (h : IsLast Γ B t j row → Fix K D' B row c (lastX Γ s₁ id t.d row c e)) :
    (hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id (shB K D B) (shA D' t) j row msg c e =
      (hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id B t j row msg c e := by
  rw [hEngine_send, hEngine_send]
  unfold sendWith
  by_cases hl : IsLast Γ B t j row
  · have hl' : IsLast Γ (shB K D B) (shA D' t) j row := hl
    rw [if_pos hl, if_pos hl']
    have e1 : lastMsg Γ (shB K D B) (shA D' t) j row c (lastX Γ s₁ id t.d row c e) =
        lastMsg Γ B t j row c (lastX Γ s₁ id t.d row c e) := by
      rw [lastMsg, lastMsg]
      refine congrArg₂ Prod.mk rfl (funext fun v => ?_)
      rw [sumTag_sh, h hl v, add_zero]; rfl
    exact congrArg (fun p => (pure (finishMsg B t j row c p, (e.1, openRow Γ s₁ id t.d c (e.1 id) e.2 row)) :
      Plain (Msg N r × (Hidden × Opened)))) e1
  · have hl' : ¬ IsLast Γ (shB K D B) (shA D' t) j row := hl
    rw [if_neg hl, if_neg hl']; rfl

theorem hSend_leaves (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (msg : Bytes)
    (c : Fin 256 → ℤ) (e : Hidden × Opened) : Leaves (fun p => p.2 = sentE Γ s₁ id B t j row c e)
      ((hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id B t j row msg c e) :=
  (hEngine_opens Γ sh s₁ A).send id B t j row msg c e

theorem bind_congr_leaves {Q α β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p)
    {f g : α → Prog Q R β} (h : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  induction p with
  | ret a => exact h a hp
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun v => ih v (hp v))

variable (F : Move2 N r) (st : State N r) (e : Hidden × Opened)

theorem comm_request (b : ℕ) (β : Binding) :
    hP Γ A sh s₁ up (.inr (.request b β)) (shS F st, e) = shR F <$> hP Γ A sh s₁ up (.inr (.request b β)) (st, e) := by
  simp only [hP, parties, shS_get]
  cases hb : st[b]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some]
    have hc : (∀ a t, (shB (F.1 b) (F.2 b) B).attempts[a]? = some t → t.started.isSome → a < β.first) ↔
        ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first := by
      simp only [shB_att, Option.map_eq_some_iff]
      exact ⟨fun h a t ha hs => h a _ ⟨t, ha, rfl⟩ hs, fun h a _ ⟨t, ha, e⟩ hs => h a t ha (by rw [← e] at hs; exact hs)⟩
    by_cases h : B.honest ∧ B.cert none = none ∧ (∀ β' ∈ B.requests, β'.counter < β.counter) ∧
        ∀ a t, B.attempts[a]? = some t → t.started.isSome → a < β.first
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.1, hc.2 h.2.2.2⟩]
      show pure _ = pure _
      simp only [shR, shZ, shS_set]; rfl
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1, hc.1 h'.2.2.2⟩]; rfl

theorem comm_bind (b : ℕ) (j : Fin N) (β : Binding) :
    hP Γ A sh s₁ up (.inr (.bind b j β)) (shS F st, e) = shR F <$> hP Γ A sh s₁ up (.inr (.bind b j β)) (st, e) := by
  simp only [hP, parties, shS_get]
  cases hb : st[b]? with
  | none => rfl
  | some B =>
    simp only [Option.map_some]
    by_cases h : j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ (B.honest → β ∈ B.requests) ∧
        (∀ β' ∈ B.bindings j, β'.counter < β.counter) ∧ B.top j ≤ β.first
    · rw [if_pos h, if_pos (by exact h)]
      show pure _ = pure _
      simp only [shR, shZ, shS_set]; rfl
    · rw [if_neg h, if_neg (by exact h)]; rfl

theorem comm_start (b a : ℕ) (β : Binding) :
    hP Γ A sh s₁ up (.inr (.start b a β)) (shS F st, e) = shR F <$> hP Γ A sh s₁ up (.inr (.start b a β)) (st, e) := by
  simp only [hP, parties, shS_find]
  cases hf : find st b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    simp only [Option.map_some]
    by_cases h : B.honest ∧ B.cert none = none ∧ t.started = none ∧ B.requests.head? = some β ∧ B.Bound Γ β ∧ β.first ≤ a
    · rw [if_pos h, if_pos (by exact h)]
      show pure _ = pure _
      simp only [shR, shZ, shS_set, shB_put]; rfl
    · rw [if_neg h, if_neg (by exact h)]; rfl

theorem shB_co (K : Fin N → Key r) (D : ℕ → Fin N → Row → Tag r) (B : Batch N r) :
    (shB K D B).attempts.map (·.co) = B.attempts.map (·.co) := by
  refine List.ext_getElem? fun a => ?_
  simp only [List.getElem?_map, shB_att]
  cases B.attempts[a]? <;> rfl

theorem comm_deliver (b a : ℕ) (row : Row) (j : Fin N) (m : Msg N r) :
    hP Γ A sh s₁ up (.inr (.deliver b a row j m)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.deliver b a row j m)) (st, e) := by
  simp only [hP, parties, shS_find]
  cases hf : find st b a with
  | none => rfl
  | some p =>
    obtain ⟨B, t⟩ := p
    simp only [Option.map_some]
    have e0 : (if j ∈ Γ.C then some m else if rowChal row ((shA (F.2 b a) t).chalOf Γ j) =
        rowChal row ((shA (F.2 b a) t).chal0 Γ (shB (F.1 b) (F.2 b) B).S) then (shA (F.2 b a) t).sent j row else none) =
        (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
          else none) := rfl
    rw [e0]
    cases (if j ∈ Γ.C then some m else if rowChal row (t.chalOf Γ j) = rowChal row (t.chal0 Γ B.S) then t.sent j row
          else none) with
    | none => rfl
    | some m' =>
      simp only []
      by_cases h : B.honest ∧ B.cert none = none ∧ j ∈ B.S ∧ t.Due Γ B.S row ∧ t.got j row = none
      · rw [if_pos h, if_pos (by exact h)]
        by_cases hp : m'.2.2 = shareTag B t j row (rowChal row (t.chal0 Γ B.S)) m'.1 m'.2.1
        · rw [if_pos hp, if_pos (by exact hp)]
          show pure _ = pure _
          simp only [shR, shZ, shS_set, shB_put]; rfl
        · rw [if_neg hp, if_neg (by exact hp)]
          show pure _ = pure _
          simp only [shR, shZ, shS_set, shB_co]; rfl
      · rw [if_neg h, if_neg (by exact h)]; rfl
end Comm

section Eqs
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) {st : State N r} (e : Hidden × Opened) {b a : ℕ} {B : Batch N r} {t : Attempt N r}

/-- `hEngine` on plain programs. -/
abbrev hE : Engine Empty (fun _ => Unit) N r (Hidden × Opened) := hEngine Γ A sh s₁

/-- Round 1 is due. -/
def Due1 (B : Batch N r) (t : Attempt N r) (a : ℕ) (j : Fin N) (β : Binding) : Prop :=
  (B.bindings j).head? = some β ∧ j ∈ B.S \ Γ.C ∧ B.cert (some j) = none ∧ t.under j = none ∧ β.first ≤ a ∧
    B.Bound Γ β ∧ (B.honest → t.started = some β)
/-- The attempt after round 1. -/
def post1 (t : Attempt N r) (j : Fin N) (β : Binding) (m : Msg N r) : Attempt N r :=
  { t.send j .digits m with under := update t.under j (some β) }
/-- The batch after round 1. -/
def bat1 (B : Batch N r) (a : ℕ) (j : Fin N) (t : Attempt N r) : Batch N r :=
  { B.put a t with top := update B.top j (max (B.top j) (a + 1)) }

theorem first_eq (hf : find st b a = some (B, t)) {j : Fin N} {β : Binding} (h : Due1 Γ B t a j β) :
    hP Γ A sh s₁ up (.inr (.first b a j)) (st, e) = (hE Γ A sh s₁).send (b, a) B t j .digits β.msg 0 e >>= fun p =>
      pure (.sends [p.1], st.set b (bat1 B a j (post1 t j β p.1)), p.2) := by
  simp only [hP, parties, hf, h.1]
  rw [if_pos h.2]; rfl

theorem first_idle {j : Fin N} (h : ¬ ∃ B t β, find st b a = some (B, t) ∧ Due1 Γ B t a j β) :
    hP Γ A sh s₁ up (.inr (.first b a j)) (st, e) = pure (.nothing, (st, e)) := by
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · rename_i β hβ
      rw [if_neg fun hc => h ⟨B, t, β, hf, hβ, hc⟩]
    · rfl
  · rfl

/-- Round 2 is due, on the sum `s`. -/
def Due2 (B : Batch N r) (t : Attempt N r) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding) (s : Vec 6 Fq × Tag r) :
    Prop := t.under i = some β ∧ received B t .digits i s₀ = some s ∧ B.cert (some i) = none ∧ t.took i .digits = none

theorem second_pass (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    (h : Due2 B t i s₀ β s) (hp : s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1) :
    hP Γ A sh s₁ up (.inr (.second b a i s₀)) (st, e) =
      (hE Γ A sh s₁).send (b, a) B (t.take i .digits s.1) i .nonce β.msg ((t.take i .digits s.1).chalOf Γ i) e >>= fun p =>
      (hE Γ A sh s₁).send (b, a) B ((t.take i .digits s.1).send i .nonce p.1) i .rounding β.msg
        ((t.take i .digits s.1).chalOf Γ i) p.2 >>= fun p' =>
      pure (.sends [p.1, p'.1], st.set b (B.put a (((t.take i .digits s.1).send i .nonce p.1).send i .rounding p'.1)),
        p'.2) := by
  simp only [hP, parties, hf, h.1, h.2.1]
  rw [if_pos h.2.2, if_pos (by exact hp)]

theorem second_drop (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    (h : Due2 B t i s₀ β s) (hp : ¬ (s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1)) :
    hP Γ A sh s₁ up (.inr (.second b a i s₀)) (st, e) =
      pure ((drop st b B i (.sum b a .digits 0 i s.1 s.2)).1, (drop st b B i (.sum b a .digits 0 i s.1 s.2)).2, e) := by
  simp only [hP, parties, hf, h.1, h.2.1]
  rw [if_pos h.2.2, if_neg (by exact hp)]

theorem second_idle {i : Fin N} {s₀ : Vec 6 Fq × Tag r}
    (h : ¬ ∃ B t β s, find st b a = some (B, t) ∧ Due2 B t i s₀ β s) :
    hP Γ A sh s₁ up (.inr (.second b a i s₀)) (st, e) = pure (.nothing, (st, e)) := by
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · rename_i β s hu hr
      rw [if_neg fun hc => h ⟨B, t, β, s, hf, hu, hr, hc⟩]
    · rfl
  · rfl

/-- Round 3 is due, on the sums `s₂` and `s₃`. -/
def Due3 (B : Batch N r) (t : Attempt N r) (i : Fin N) (n₂ n₃ : Vec 6 Fq × Tag r) (β : Binding) (E : Vec 6 Fq)
    (s₂ s₃ : Vec 6 Fq × Tag r) : Prop :=
  t.under i = some β ∧ t.took i .digits = some E ∧ received B t .nonce i n₂ = some s₂ ∧
    received B t .rounding i n₃ = some s₃ ∧ B.cert (some i) = none ∧ t.took i .nonce = none
/-- The tests of round 3 pass. -/
def Ok3 (B : Batch N r) (t : Attempt N r) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) (o : Row → Option (Vec 6 Fq)) : Prop :=
  s₂.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂.1 ∧ s₃.2 = sumTag B t i .rounding (t.chalOf Γ i) s₃.1 ∧
    o .nonce = some s₂.1 ∧ o .rounding = some s₃.1
/-- The statement that round 3 publishes when it drops the batch. -/
def stmt3 (b a : ℕ) (B : Batch N r) (t : Attempt N r) (i : Fin N) (s₂ s₃ : Vec 6 Fq × Tag r) : Stmt N r :=
  if s₂.2 = sumTag B t i .nonce (t.chalOf Γ i) s₂.1 then .sum b a .rounding 0 i s₃.1 s₃.2
  else .sum b a .nonce (t.chalOf Γ i) i s₂.1 s₂.2

theorem third_mask (hf : find st b a = some (B, t)) {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃) (hp : Ok3 Γ B t i s₂ s₃ (e.2 (b, a)))
    (hv : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) =
      (hE Γ A sh s₁).send (b, a) B ((t.take i .nonce s₂.1).take i .rounding s₃.1) i .mask β.msg (t.chalOf Γ i) e >>=
        fun p => pure (.sends [p.1],
          st.set b (B.put a (((t.take i .nonce s₂.1).take i .rounding s₃.1).send i .mask p.1)), p.2) := by
  simp only [hP, parties, hf, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rw [if_pos h.2.2.2.2, if_pos (by exact hp), if_pos (by exact hv)]

theorem third_rejects (hf : find st b a = some (B, t)) {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃) (hp : Ok3 Γ B t i s₂ s₃ (e.2 (b, a)))
    (hv : ¬ Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) =
      pure (.rejects, st.set b (B.put a ((t.take i .nonce s₂.1).take i .rounding s₃.1)), e) := by
  simp only [hP, parties, hf, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rw [if_pos h.2.2.2.2, if_pos (by exact hp), if_neg (by exact hv)]

theorem third_drop (hf : find st b a = some (B, t)) {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃) (hp : ¬ Ok3 Γ B t i s₂ s₃ (e.2 (b, a))) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) =
      pure ((drop st b B i (stmt3 Γ b a B t i s₂ s₃)).1, (drop st b B i (stmt3 Γ b a B t i s₂ s₃)).2, e) := by
  simp only [hP, parties, hf, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rw [if_pos h.2.2.2.2, if_neg (by exact hp)]; rfl

theorem third_idle {i : Fin N} {n₂ n₃ : Vec 6 Fq × Tag r}
    (h : ¬ ∃ B t β E s₂ s₃, find st b a = some (B, t) ∧ Due3 B t i n₂ n₃ β E s₂ s₃) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) = pure (.nothing, (st, e)) := by
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · rename_i β E s₂ s₃ hu hE hr₂ hr₃
      rw [if_neg fun hc => h ⟨B, t, β, E, s₂, s₃, hf, hu, hE, hr₂, hr₃, hc⟩]
    · rfl
  · rfl

/-- Round 4 is due, on the sum `s`. -/
def Due4 (B : Batch N r) (t : Attempt N r) (i : Fin N) (s₀ : Vec 6 Fq × Tag r) (β : Binding) (m : Msg N r)
    (v : Gyre.Online.View) (s : Vec 6 Fq × Tag r) : Prop :=
  t.under i = some β ∧ t.sent i .mask = some m ∧ t.viewOf Γ i = some v ∧ received B t .mask i s₀ = some s ∧
    B.cert (some i) = none ∧ t.took i .mask = none

theorem fourth_pass (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding} {m : Msg N r}
    {v : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m v s)
    (hp : s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1) :
    hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (st, e) =
      pure (.outputs (Γ.sign β.msg (t.chalOf Γ i) v s.1), st.set b (B.put a (t.take i .mask s.1)), e) := by
  simp only [hP, parties, hf, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rw [if_pos h.2.2.2.2, if_pos (by exact hp)]

theorem fourth_drop (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding} {m : Msg N r}
    {v : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m v s)
    (hp : ¬ (s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1)) :
    hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (st, e) =
      pure ((drop st b B i (.sum b a .mask 0 i s.1 s.2)).1, (drop st b B i (.sum b a .mask 0 i s.1 s.2)).2, e) := by
  simp only [hP, parties, hf, h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  rw [if_pos h.2.2.2.2, if_neg (by exact hp)]

theorem fourth_idle {i : Fin N} {s₀ : Vec 6 Fq × Tag r}
    (h : ¬ ∃ B t β m v s, find st b a = some (B, t) ∧ Due4 Γ B t i s₀ β m v s) :
    hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (st, e) = pure (.nothing, (st, e)) := by
  simp only [hP, parties]
  split
  · rename_i B t hf
    split
    · rename_i β m v s hu hm hv hr
      rw [if_neg fun hc => h ⟨B, t, β, m, v, s, hf, hu, hm, hv, hr, hc⟩]
    · rfl
  · rfl
end Eqs

section Comm2
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}
  (up : (y : Q₀) → Plain (R₀ y)) (F : Move2 N r) {st : State N r} (e : Hidden × Opened) {b a : ℕ} {B : Batch N r}
  {t : Attempt N r}

theorem comm_first (hf : find st b a = some (B, t)) {j : Fin N} {β : Binding} (h : Due1 Γ B t a j β)
    (hfix : IsLast Γ B t j .digits → Fix (F.1 b) (F.2 b a) B .digits 0 (lastX Γ s₁ (b, a) t.d .digits 0 e)) :
    hP Γ A sh s₁ up (.inr (.first b a j)) (shS F st, e) = shR F <$> hP Γ A sh s₁ up (.inr (.first b a j)) (st, e) := by
  rw [first_eq Γ A sh s₁ up e hf h, first_eq Γ A sh s₁ up e (shS_find_some F hf) (β := β) (by exact h),
    map_bind_prog, send_sh Γ A sh s₁ β.msg hfix]
  refine congrArg _ (funext fun p => ?_)
  show pure _ = pure _
  simp only [shR, shZ, shS_set]
  congr 4
  show _ = shB (F.1 b) (F.2 b) { B.put a (post1 t j β p.1) with top := update B.top j (max (B.top j) (a + 1)) }
  have := shB_put (F.1 b) (F.2 b) B a (post1 t j β p.1)
  simp only [shB, Batch.put, bat1, List.mapIdx_set]
  rfl

theorem comm_second (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    (h : Due2 B t i s₀ β s) (hp : s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1)
    (hx : mac (F.1 b i) (keyed B .digits 0 s.1) + F.2 b a i .digits = 0)
    (hfix₂ : IsLast Γ B (t.take i .digits s.1) i .nonce → Fix (F.1 b) (F.2 b a) B .nonce ((t.take i .digits s.1).chalOf Γ i)
      (lastX Γ s₁ (b, a) t.d .nonce ((t.take i .digits s.1).chalOf Γ i) e))
    (hfix₃ : ∀ m, IsLast Γ B ((t.take i .digits s.1).send i .nonce m) i .rounding →
      Fix (F.1 b) (F.2 b a) B .rounding ((t.take i .digits s.1).chalOf Γ i)
        (lastX Γ s₁ (b, a) t.d .rounding ((t.take i .digits s.1).chalOf Γ i)
          (sentE Γ s₁ (b, a) B (t.take i .digits s.1) i .nonce ((t.take i .digits s.1).chalOf Γ i) e))) :
    hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.second b a i s₀)) (st, e) := by
  rw [second_pass Γ A sh s₁ up e hf h hp, second_pass Γ A sh s₁ up e (shS_find_some F hf) (β := β) (s := s) (by exact h)
    ⟨by rw [sumTag_sh, hx, add_zero]; exact hp.1, hp.2⟩, map_bind_prog]
  have e1 := send_sh Γ A sh s₁ (D := F.2 b) β.msg hfix₂
  refine (congrArg (· >>= _) e1).trans (bind_congr_leaves (hSend_leaves Γ A sh s₁ _ _ _ _ _ _ _ _) fun p hp' => ?_)
  have e2 := send_sh Γ A sh s₁ (D := F.2 b) (e := p.2) β.msg (by rw [hp']; exact hfix₃ p.1)
  rw [map_bind_prog]
  refine (congrArg (· >>= _) e2).trans (congrArg _ (funext fun p' => ?_))
  show pure _ = pure _
  simp only [shR, shZ, shS_set, shB_put]; rfl

theorem drop_sh {i : Fin N} (hK : F.1 b i = 0) (hD : ∀ a, F.2 b a i = 0) (x : Stmt N r) :
    drop (shS F st) b (shB (F.1 b) (F.2 b) B) i x = ((drop st b B i x).1, shS F (drop st b B i x).2) := by
  have hp : (shB (F.1 b) (F.2 b) B).attempts.map (fun t => (t.sg i).pads) = B.attempts.map fun t => (t.sg i).pads := by
    refine List.ext_getElem? fun a => ?_
    simp only [List.getElem?_map, shB_att]
    cases B.attempts[a]? with
    | none => rfl
    | some t => simp only [Option.map_some, shA, hD, add_zero]
  unfold drop
  rw [hp, shS_set]
  have hk : ((shB (F.1 b) (F.2 b) B).sg i).key = (B.sg i).key := by simp only [shB, hK, add_zero]
  rw [hk]; rfl

theorem sumTag_sh_zero {i : Fin N} (hK : F.1 b i = 0) (hD : ∀ a, F.2 b a i = 0) (row : Row) (c : Fin 256 → ℤ)
    (M : Vec 6 Fq) : sumTag (shB (F.1 b) (F.2 b) B) (shA (F.2 b a) t) i row c M = sumTag B t i row c M := by
  rw [sumTag_sh, hK, hD]
  have : mac (0 : Key r) (keyed B row c M) = 0 := by funext l; simp [mac]
  rw [this]; simp

theorem comm_second_drop (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    (h : Due2 B t i s₀ β s) (hp : ¬ (s.2 = sumTag B t i .digits 0 s.1 ∧ e.2 (b, a) .digits = some s.1))
    (hK : F.1 b i = 0) (hD : ∀ a, F.2 b a i = 0) :
    hP Γ A sh s₁ up (.inr (.second b a i s₀)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.second b a i s₀)) (st, e) := by
  rw [second_drop Γ A sh s₁ up e hf h hp, second_drop Γ A sh s₁ up e (shS_find_some F hf) (β := β) (s := s) (by exact h)
    (by rw [sumTag_sh_zero F hK hD]; exact hp), drop_sh F hK hD]
  rfl

theorem ok3_sh {i : Fin N} {s₂ s₃ : Vec 6 Fq × Tag r} {o : Row → Option (Vec 6 Fq)}
    (hx₂ : mac (F.1 b i) (keyed B .nonce (t.chalOf Γ i) s₂.1) + F.2 b a i .nonce = 0)
    (hx₃ : mac (F.1 b i) (keyed B .rounding (t.chalOf Γ i) s₃.1) + F.2 b a i .rounding = 0) :
    Ok3 Γ (shB (F.1 b) (F.2 b) B) (shA (F.2 b a) t) i s₂ s₃ o ↔ Ok3 Γ B t i s₂ s₃ o := by
  unfold Ok3
  rw [show (shA (F.2 b a) t).chalOf Γ i = t.chalOf Γ i from rfl, sumTag_sh, sumTag_sh, hx₂, hx₃, add_zero, add_zero]

theorem comm_third (hf : find st b a = some (B, t)) {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃) (hp : Ok3 Γ B t i s₂ s₃ (e.2 (b, a)))
    (hx₂ : mac (F.1 b i) (keyed B .nonce (t.chalOf Γ i) s₂.1) + F.2 b a i .nonce = 0)
    (hx₃ : mac (F.1 b i) (keyed B .rounding (t.chalOf Γ i) s₃.1) + F.2 b a i .rounding = 0)
    (hfix : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1) →
      IsLast Γ B ((t.take i .nonce s₂.1).take i .rounding s₃.1) i .mask →
      Fix (F.1 b) (F.2 b a) B .mask (t.chalOf Γ i) (lastX Γ s₁ (b, a) t.d .mask (t.chalOf Γ i) e)) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) := by
  have hp' := (ok3_sh Γ F hx₂ hx₃).2 hp
  by_cases hv : Passes t.d Γ.t (t.chalOf Γ i) (Γ.view t.d (t.chalOf Γ i) E s₂.1 s₃.1)
  · rw [third_mask Γ A sh s₁ up e hf h hp hv, third_mask Γ A sh s₁ up e (shS_find_some F hf) (β := β) (E := E)
      (s₂ := s₂) (s₃ := s₃) (by exact h) hp' (by exact hv), map_bind_prog]
    have e1 := send_sh Γ A sh s₁ (D := F.2 b) β.msg (hfix hv)
    refine (congrArg (· >>= _) e1).trans (congrArg _ (funext fun p' => ?_))
    show pure _ = pure _
    simp only [shR, shZ, shS_set, shB_put]; rfl
  · rw [third_rejects Γ A sh s₁ up e hf h hp hv, third_rejects Γ A sh s₁ up e (shS_find_some F hf) (β := β) (E := E)
      (s₂ := s₂) (s₃ := s₃) (by exact h) hp' (by exact hv)]
    show pure _ = pure _
    simp only [shR, shZ, shS_set, shB_put]; rfl

theorem comm_third_drop (hf : find st b a = some (B, t)) {i : Fin N} {n₂ n₃ s₂ s₃ : Vec 6 Fq × Tag r} {β : Binding}
    {E : Vec 6 Fq} (h : Due3 B t i n₂ n₃ β E s₂ s₃) (hp : ¬ Ok3 Γ B t i s₂ s₃ (e.2 (b, a)))
    (hK : F.1 b i = 0) (hD : ∀ a, F.2 b a i = 0) :
    hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.third b a i n₂ n₃)) (st, e) := by
  have z0 : ∀ row c M, mac (F.1 b i) (keyed B row c M) + F.2 b a i row = 0 := fun row c M => by
    rw [hK, hD]; funext l; simp [mac]
  have hs : stmt3 Γ b a (shB (F.1 b) (F.2 b) B) (shA (F.2 b a) t) i s₂ s₃ = stmt3 Γ b a B t i s₂ s₃ := by
    unfold stmt3
    rw [show (shA (F.2 b a) t).chalOf Γ i = t.chalOf Γ i from rfl, sumTag_sh_zero F hK hD]
  rw [third_drop Γ A sh s₁ up e hf h hp, third_drop Γ A sh s₁ up e (shS_find_some F hf) (β := β) (E := E)
    (s₂ := s₂) (s₃ := s₃) (by exact h) (fun h' => hp ((ok3_sh Γ F (z0 _ _ _) (z0 _ _ _)).1 h')), hs, drop_sh F hK hD]
  rfl

theorem comm_fourth (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding} {m : Msg N r}
    {v : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m v s)
    (hp : s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1)
    (hx : mac (F.1 b i) (keyed B .mask 0 s.1) + F.2 b a i .mask = 0) :
    hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (st, e) := by
  rw [fourth_pass Γ A sh s₁ up e hf h hp, fourth_pass Γ A sh s₁ up e (shS_find_some F hf) (β := β) (m := m) (v := v)
    (s := s) (by exact h) ⟨by rw [sumTag_sh, hx, add_zero]; exact hp.1, hp.2⟩]
  show pure _ = pure _
  simp only [shR, shZ, shS_set, shB_put]; rfl

theorem comm_fourth_drop (hf : find st b a = some (B, t)) {i : Fin N} {s₀ s : Vec 6 Fq × Tag r} {β : Binding}
    {m : Msg N r} {v : Gyre.Online.View} (h : Due4 Γ B t i s₀ β m v s)
    (hp : ¬ (s.2 = sumTag B t i .mask 0 s.1 ∧ e.2 (b, a) .mask = some s.1))
    (hK : F.1 b i = 0) (hD : ∀ a, F.2 b a i = 0) :
    hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (shS F st, e) =
      shR F <$> hP Γ A sh s₁ up (.inr (.fourth b a i s₀)) (st, e) := by
  rw [fourth_drop Γ A sh s₁ up e hf h hp, fourth_drop Γ A sh s₁ up e (shS_find_some F hf) (β := β) (m := m) (v := v)
    (s := s) (by exact h) (by rw [sumTag_sh_zero F hK hD]; exact hp), drop_sh F hK hD]
  rfl

theorem find_of_sh {B' : Batch N r} {t' : Attempt N r} (h : find (shS F st) b a = some (B', t')) :
    ∃ B t, find st b a = some (B, t) ∧ B' = shB (F.1 b) (F.2 b) B ∧ t' = shA (F.2 b a) t := by
  rw [shS_find] at h
  obtain ⟨⟨B, t⟩, hf, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨B, t, hf, (Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩

/-- The move leaves the corrupt signers' coins alone. -/
def HonMove (F : Move2 N r) : Prop := ∀ j ∈ Γ.C, ∀ b, F.1 b j = 0 ∧ ∀ a, F.2 b a j = 0

theorem comm_prepare (hF : HonMove Γ F) (st : State N r) (b : ℕ) (d : Vec 6 Fq) (sg : Fin N → SignerAtt N r)
    (co : CoordAtt N r) :
    law (hP Γ A sh s₁ up (.inr (.prepare b d sg co)) (shS F st, e)) =
      (law (hP Γ A sh s₁ up (.inr (.prepare b d sg co)) (st, e))).map (shR F) := by
  simp only [hP, parties, shS_get]
  cases hb : st[b]? with
  | none => simp only [Option.map_none, LowerBounds.Exact.law_pure, PMF.pure_map]; rfl
  | some B =>
    simp only [Option.map_some]
    by_cases h : ∀ j, B.bindings j = []
    · rw [if_pos h, if_pos (by exact h)]
      refine ext_mean fun g => ?_
      simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind, mean_map, law_hPrepare, shB_att_length,
        LowerBounds.Exact.law_pure, mean_pure]
      rw [← mean_draw_shift (F.2 b B.attempts.length)]
      refine mean_congr _ fun sg₀ _ => mean_congr _ fun co₀ _ => mean_congr _ fun ρ _ => ?_
      have hsg : (fun j => if j ∈ Γ.C then sg j else (⟨(sg₀ j).dealt, fun row => (sg₀ j).pads row +
          F.2 b B.attempts.length j row⟩ : SignerAtt N r)) = fun j => ⟨(if j ∈ Γ.C then sg j else sg₀ j).dealt,
            (if j ∈ Γ.C then sg j else sg₀ j).pads + F.2 b B.attempts.length j⟩ := by
        funext j
        by_cases hj : j ∈ Γ.C
        · simp only [if_pos hj, (hF j hj b).2, add_zero]
        · simp only [if_neg hj]; rfl
      rw [hsg]
      refine mean_congr _ fun pub _ => congrArg g ?_
      simp only [shR, shZ, shS_set, shB, List.mapIdx_concat]
      rfl
    · rw [if_neg h, if_neg (by exact h)]
      simp only [LowerBounds.Exact.law_pure, PMF.pure_map]; rfl

theorem mean_drawB_shift (c : Fin N → Key r) (g : (Fin N → SignerBatch N r) → ℝ≥0∞) :
    mean (SignerBatch.draw N r) (fun sg => g fun j => ⟨(sg j).rho, (sg j).keyTags, (sg j).key + c j, (sg j).keyPads⟩) =
      mean (SignerBatch.draw N r) g := by
  unfold SignerBatch.draw
  simp only [mean_bind', mean_pure', mean_bind, mean_pure]
  refine mean_congr _ fun rho _ => mean_congr _ fun tags _ => ?_
  exact mean_unif_equiv (Equiv.addRight c)
    (fun key => mean (unif (Fin N → Fin 256 → Tag r)) fun pads => g fun j => ⟨rho j, tags j, key j, pads j⟩)

theorem comm_batch (hF : HonMove Γ F) (st : State N r) (S : Finset (Fin N)) (honest : Bool)
    (sg : Fin N → SignerBatch N r) (co : CoordBatch N r) :
    law (hP Γ A sh s₁ up (.inr (.batch S honest sg co)) (shS F st, e)) =
      (law (hP Γ A sh s₁ up (.inr (.batch S honest sg co)) (st, e))).map (shR F) := by
  simp only [hP, parties]
  by_cases h : S.card ≠ Γ.T
  · rw [if_pos h, if_pos h]
    simp only [LowerBounds.Exact.law_pure, PMF.pure_map]; rfl
  · rw [if_neg h, if_neg h]
    refine ext_mean fun g => ?_
    simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind, mean_map, LowerBounds.Exact.law_pure, mean_pure]
    rw [← mean_drawB_shift (F.1 st.length)]
    refine mean_congr _ fun sg₀ _ => mean_congr _ fun co₀ _ => ?_
    have hsg : (fun j => if j ∈ Γ.C then sg j else (⟨(sg₀ j).rho, (sg₀ j).keyTags, (sg₀ j).key + F.1 st.length j,
        (sg₀ j).keyPads⟩ : SignerBatch N r)) = fun j => ⟨(if j ∈ Γ.C then sg j else sg₀ j).rho,
          (if j ∈ Γ.C then sg j else sg₀ j).keyTags, (if j ∈ Γ.C then sg j else sg₀ j).key + F.1 st.length j,
          (if j ∈ Γ.C then sg j else sg₀ j).keyPads⟩ := by
      funext j
      by_cases hj : j ∈ Γ.C
      · simp only [if_pos hj, (hF j hj _).1, add_zero]
      · simp only [if_neg hj]
    rw [hsg]
    refine mean_congr _ fun pub _ => congrArg g ?_
    simp only [shR, shZ, shS, List.mapIdx_concat]
    rfl
end Comm2

end GyreHelped.Blame
