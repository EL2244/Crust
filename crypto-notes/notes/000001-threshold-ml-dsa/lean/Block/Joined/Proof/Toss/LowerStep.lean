import Common.Tools.Prog
import Block.Joined.Proof.Toss.State
import Block.Proof.CheapParty
/-! # Honest steps neither name a session nor ask for a coin, so they do not read the list of coins -/
noncomputable section
namespace Block.Joined.Toss
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Classical
section
variable {X Y α β σ σ' : Type} {RX : X → Type} {RY : Y → Type}
theorem leaves_mono {P P' : α → Prop} {u : Prog X RX α} (h : Leaves P u) (e : ∀ a, P a → P' a) : Leaves P' u := by
  induction u with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {u : Prog X RX α} {f : α → Prog X RX β} (h : Leaves P u)
    (e : ∀ a, P a → Leaves P' (f a)) : Leaves P' (u >>= f) := by
  induction u with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_all {P : α → Prop} (e : ∀ a, P a) (u : Prog X RX α) : Leaves P u := by
  induction u with
  | ret a => exact e a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P' : β → Prop} {u : Prog X RX α} {f : α → β} (h : Leaves (fun a => P' (f a)) u) : Leaves P' (f <$> u) :=
  leaves_bind h fun _ e => e
variable {mark : X → Bool} {h : (x : X) → σ → Prog Y RY (RX x × σ)} {u : Prog X RX α}
theorem unmarked {x : X} (e : (mark x).toNat ≤ 0) : mark x = false := by
  cases hm : mark x
  · rfl
  · rw [hm] at e; cases e
theorem serve_abs_calls (abs : σ → σ') {h' : (x : X) → σ' → Prog Y RY (RX x × σ')}
    (e : ∀ x s, mark x = false → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s)) (hu : u.Calls mark 0) (s : σ) :
    (fun r => (r.1, abs r.2)) <$> u.serve h s = u.serve h' (abs s) := by
  induction u generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (hu b) s)
  | ask x k ih =>
    show _ <$> (h x s >>= fun r => (k r.1).serve h r.2) = h' x (abs s) >>= fun r => (k r.1).serve h' r.2
    rw [← e x s (unmarked hu.1), _root_.map_bind, bind_map_left]
    exact bind_congr fun r => ih r.1 (Nat.zero_sub _ ▸ hu.2 r.1) r.2
theorem serve_keeps_calls {I : σ → σ → Prop} (i1 : ∀ s, I s s) (i2 : ∀ s t v, I s t → I t v → I s v)
    (e : ∀ x s, mark x = false → Leaves (fun r => I s r.2) (h x s)) (hu : u.Calls mark 0) (s : σ) :
    Leaves (fun r => I s r.2) (u.serve h s) := by
  induction u generalizing s with
  | ret a => exact i1 s
  | draw q k ih => exact fun b => ih b (hu b) s
  | ask x k ih =>
    exact leaves_bind (e x s (unmarked hu.1)) fun r hr =>
      leaves_mono (ih r.1 (Nat.zero_sub _ ▸ hu.2 r.1) r.2) fun r' h' => i2 _ _ _ hr h'
end

variable [p : Params] {Q : Caps}
def reads : (IdealSigner.Oracle ⊕ Ask) ⊕ Act rounds Val F → Bool
  | .inl (.inr (.name ..)) => true
  | .inl (.inr (.coin _)) => true
  | _ => false
open Block.Machine Prog.Calls in
theorem step_quiet (i n : ℕ) (m : Machine) (x) : (m.step i n x).Calls reads 0 := by
  have ha (z) : (reads (.inl (.inl z))).toNat ≤ 0 := le_rfl
  have hb (y) : (reads (.inr y)).toNat ≤ 0 := le_rfl
  have f (m : Machine) (sid t new) : (m.fetch sid t new).Calls reads 0 := ⟨le_rfl, fun _ => trivial⟩
  have k (m : Machine) (sid t L) : (m.keying i n sid t L).Calls reads 0 := (calls_keying ha hb i n m sid t L).mono (by simp)
  have o := calls_ora ha; have d := calls_act hb
  cases x with
  | inl x =>
    simp only [Block.Machine.step]; unfold Block.Machine.start
    split
    · refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
      split; exacts [k _ _ _ _, trivial]
    · trivial
    · refine Prog.Calls.ite (bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl) trivial
      split; exacts [k _ _ _ _, trivial]
    · exact Prog.Calls.ite ⟨le_rfl, fun _ => trivial⟩ trivial
    · rename_i old _ _
      cases m.stored old with
      | none => trivial
      | some y =>
        refine bind_le (f _ _ _ _) (fun r => ?_) (b := 0) le_rfl
        split; exacts [calls_batch ha hb i n _ _ _ _ _ _, trivial]
    · exact Prog.Calls.ite (calls_online ha hb i n _ _ _ _ _ _) trivial
    · trivial
    · trivial
  | inr x =>
    simp only [Block.Machine.step]
    split
    · exact k _ _ _ _
    · unfold Block.Machine.join
      split
      · refine calls_given (u := 0) (v := 0) _ (d _) (Prog.Calls.bind (f _ _ _ _) (b := 0) fun r => ?_)
        split
        · exact bind_le (o _) (fun _ => pure _ 0) le_rfl
        · trivial
      · exact calls_given (u := 0) (v := 0) _ (d _) (Prog.Calls.bind (o _) (b := 0) fun _ =>
          Prog.Calls.ite (pure _ 0) (calls_quiet _ 0))
      · trivial
    · exact calls_batch ha hb i n m _ _ _ _ _
    · exact calls_online ha hb i n m _ _ _ _ _
    · exact calls_gather ha n m _ _ _ _ _
    · trivial

abbrev Held (Q : Caps) := (scheme Q).Shared
def bare (z : Held Q) : Held Q := (({ z.1.1 with coins := [] }, z.1.2), z.2)
def Grows (z z' : Held Q) : Prop := z'.1.1.coins = z.1.1.coins ∧ z.1.1.joined ⊆ z'.1.1.joined
theorem Grows.refl (z : Held Q) : Grows z z := ⟨rfl, subset_rfl⟩
theorem Grows.trans (s t v : Held Q) (h : Grows s t) (h' : Grows t v) : Grows s v := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
/-- The calls of the resources that do not read the list of coins. -/
def Blind : (scheme Q).Ask → Prop
  | .inl (.name ..) => False
  | .inl (.coin _) => False
  | _ => True
variable (bad : ℕ → Prop) (c : Option ℕ) {y : (scheme Q).Ask}
theorem ideal_bare (hy : Blind y) (z : Held Q) :
    (fun r => (r.1, bare r.2)) <$> (scheme Q).ideal bad c y z = (scheme Q).ideal bad c y (bare z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact hy.elim
  · cases c with
    | none => rfl
    | some i =>
      have e : Prep.may { b with coins := [] } bad i sid t new = b.may bad i sid t new := rfl
      simp only [bare, Prep.answer, e]
      cases b.may bad i sid t new with
      | none => rfl
      | some N => cases b.drawn sid <;> rfl
  · simp only [bare, Prep.answer]
    split_ifs <;> rfl
  · exact hy.elim
  · cases c with
    | none => rfl
    | some i => dsimp only; split_ifs <;> rfl
  · rfl
theorem ideal_grows (hy : Blind y) (z : Held Q) : Leaves (fun r => Grows z r.2) ((scheme Q).ideal bad c y z) := by
  obtain ⟨⟨b, s⟩, B⟩ := z
  rcases y with (_ | ⟨sid, t, new⟩ | sid | _) | y | y
  · exact hy.elim
  · cases c with
    | none => exact .refl _
    | some i =>
      simp only [Prep.answer]
      cases b.may bad i sid t new with
      | none => exact .refl _
      | some N => exact leaves_map (leaves_bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ⟨rfl, subset_rfl⟩)
  · simp only [Prep.answer]
    split_ifs
    exacts [⟨rfl, Set.subset_insert _ _⟩, .refl _]
  · exact hy.elim
  · cases c with
    | none => exact .refl _
    | some i => dsimp only; split_ifs <;> exact ⟨rfl, subset_rfl⟩
  · exact ⟨rfl, subset_rfl⟩
variable (i n : ℕ) (x) (u) (m : Machine) (z : Held Q)
theorem step_bare : (fun r => (r.1, bare r.2)) <$> ((scheme Q).step i n x u m).serve ((scheme Q).link bad i) z =
    ((scheme Q).step i n x u m).serve ((scheme Q).link bad i) (bare z) := by
  show _ <$> ((m.step i n x).via (protocol Q).route).serve _ z = ((m.step i n x).via (protocol Q).route).serve _ _
  rw [serve_via, serve_via]
  refine serve_abs_calls bare (fun y z hy => ?_) (step_quiet i n m x) z
  rcases y with (y | y) | y
  · rfl
  · refine Eq.trans (congrArg _ (serve_call ..)) (.trans (ideal_bare bad _ (y := .inl y) ?_ z) (serve_call ..).symm)
    cases y <;> first | trivial | cases hy
  · exact Eq.trans (congrArg _ (serve_call ..)) (.trans (ideal_bare bad _ (y := .inr (.inl y)) trivial z) (serve_call ..).symm)
theorem step_grows : Leaves (fun r => Grows z r.2) (((scheme Q).step i n x u m).serve ((scheme Q).link bad i) z) := by
  show Leaves _ (((m.step i n x).via (protocol Q).route).serve _ z)
  rw [serve_via]
  refine serve_keeps_calls Grows.refl Grows.trans (fun y z hy => ?_) (step_quiet i n m x) z
  rcases y with (y | y) | y
  · exact fun _ => .refl _
  · refine leaves_bind (ideal_grows bad _ (y := .inl y) ?_ z) fun _ h => h
    cases y <;> first | trivial | cases hy
  · exact leaves_bind (ideal_grows bad _ (y := .inr (.inl y)) trivial z) fun _ h => h
end Block.Joined.Toss
