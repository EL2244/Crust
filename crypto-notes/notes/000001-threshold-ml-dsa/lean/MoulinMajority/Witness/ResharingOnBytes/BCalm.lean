import MoulinMajority.Witness.ResharingOnBytes.BLow
import MoulinMajority.Witness.ResharingOnBytes.WalkLogic
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Hand
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.Hand.Walk (Can Calm can_bind)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low2 σ o h} {α β ι : Type}

variable (L) in
def Stays (s s' : σ) : Prop := ∀ i, L.named s i → L.named s' i ∧ L.name s' i = L.name s i
theorem Stays.path {γ : Type} {p : Prog (Vault Tri) Vault.Reply γ} {s s' : σ} {b} (u : Approvals.Path L.act p s b s') :
    Stays L s s' := fun i n => path_keep L.keep p s b s' u i n

variable (L) in
def Calm2 (n : ℕ) (p : W Tri β) (U : β → σ → Prop) : Prop := ∀ w s, n ≤ L.room s →
  ∃ b s', Approvals.Path L.act (p w) s (some b, w) s' ∧ L.core s' = L.core s ∧ L.Keeps n s s' ∧ U b s'
variable {n m : ℕ} {U : β → σ → Prop}
theorem calm2_of {p : W Tri β} {U' : β → (ℕ → Prop) → Prop} (u : Walk.Calm L.toLow n p U') (v : ∀ b s, U' b (L.named s) → U b s) :
    Calm2 L n p U := fun w s r => let ⟨b, s', a, c, k, x⟩ := u w s r; ⟨b, s', a, c, k, v _ _ x⟩
theorem Calm2.mono {p : W Tri β} {U' : β → σ → Prop} (u : Calm2 L n p U) (v : ∀ b s, U b s → U' b s) : Calm2 L n p U' :=
  fun w s r => let ⟨b, s', a, c, k, x⟩ := u w s r; ⟨b, s', a, c, k, v _ _ x⟩
theorem calm2_pure {b : β} (u : ∀ s, U b s) : Calm2 L 0 (pure b) U := fun _ s _ =>
  ⟨b, s, ⟨rfl, rfl⟩, rfl, ⟨le_rfl, le_rfl⟩, u s⟩
theorem calm2_bind {p : W Tri α} {V : α → σ → Prop} {f : α → W Tri β} (u : Calm2 L n p V)
    (v : ∀ a s₁, V a s₁ → Calm2 L m (f a) fun b s₂ => Stays L s₁ s₂ → U b s₂) : Calm2 L (n + m) (p >>= f) U := fun w s r => by
  obtain ⟨a, s₁, e, c, k, x⟩ := u w s (by omega)
  obtain ⟨b, s₂, e', c', k', x'⟩ := v a s₁ x w s₁ (by have := k.1; omega)
  refine ⟨b, s₂, ?_, c'.trans c, ⟨by have := k.1; have := k'.1; omega, k.2.trans k'.2⟩, x' (Stays.path e')⟩
  rw [Byte.wc_bind_eq]
  exact path_bind.2 ⟨(some a, w), s₁, e, e'⟩
theorem calm2_bind0 {p : W Tri α} {V : α → σ → Prop} {f : α → W Tri β} (u : Calm2 L 0 p V)
    (v : ∀ a s₁, V a s₁ → Calm2 L m (f a) fun b s₂ => Stays L s₁ s₂ → U b s₂) : Calm2 L m (p >>= f) U := by
  simpa using calm2_bind u v
theorem calm2_map {p : W Tri α} {f : α → β} (u : Calm2 L n p fun a s => ∀ s', Stays L s s' → U (f a) s') :
    Calm2 L n (f <$> p) U := by
  simpa using calm2_bind (m := 0) (f := fun a => pure (f a)) u fun a s₁ v => calm2_pure fun s₂ st => v s₂ st
theorem calm2_run (k : ℕ) (ys : List Bytes) (u) : Calm2 L 0 (down (.sec (.run k ys) u)) fun y s => L.named s y ∧ L.name s y = mark ys :=
  fun w s _ => by
  obtain ⟨y, s', a, c, k', k'', v⟩ := L.sec (.run k ys) u s (by simp)
  exact ⟨y, s', ⟨y, s', a, rfl, rfl⟩, c, ⟨by simpa using k', k''⟩, v, L.run k ys u s y s' a⟩
theorem calm2_mapM {f : ι → W Tri α} {V : ι → α → σ → Prop} (pers : ∀ i a s s', V i a s → Stays L s s' → V i a s') :
    ∀ l : List ι, (∀ i ∈ l, Calm2 L 0 (f i) (V i)) → Calm2 L 0 (l.mapM f) fun y s => List.Forall₂ (V · · s) l y
  | [], _ => by simpa using calm2_pure (L := L) (U := fun y s => List.Forall₂ (V · · s) [] y) fun _ => .nil
  | i :: l, u => by
    rw [List.mapM_cons]
    refine calm2_bind0 (u i List.mem_cons_self) fun a s₁ v => ?_
    refine calm2_bind0 (calm2_mapM pers l fun j m => u j (List.mem_cons_of_mem _ m)) fun b s₂ v' =>
      calm2_pure fun s₃ st₂ st₁ => ?_
    exact .cons (pers _ _ _ _ v st₁) (v'.imp fun _ _ x => pers _ _ _ _ x st₂)
theorem can_calm2 {p : W Tri α} {V : α → σ → Prop} {f : α → W Tri β} {w : Wires Tri} {s : σ} {P : β → Wires Tri → σ → Prop}
    (u : Calm2 L 0 p V) (go : ∀ a s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → V a s₁ → Can L.toLow (f a) w s₁ P) :
    Can L.toLow (p >>= f) w s P :=
  let ⟨a, s₁, e, c, k, v⟩ := u w s (Nat.zero_le _); can_bind ⟨a, w, s₁, e, go a s₁ c k v⟩

theorem calm2_join {c : Prop} [Decidable c] {p q : W Tri α} {f : α → W Tri β} (u : Calm2 L 0 p fun _ _ => True) (v : Calm2 L 0 q fun _ _ => True)
    (w : ∀ a, Calm2 L 0 (f a) U) : Calm2 L 0 (if c then p >>= f else q >>= f) U := by
  split_ifs
  exacts [calm2_bind0 u fun a _ _ => (w a).mono fun _ _ x _ => x, calm2_bind0 v fun a _ _ => (w a).mono fun _ _ x _ => x]
theorem lookup_of' {V : Sit → α → Prop} : ∀ {l : List Sit} {y : List (Sit × α)}, List.Forall₂ (fun j x => x.1 = j ∧ V j x.2) l y →
    ∀ j ∈ l, ∀ d, V j ((y.lookup j).getD d)
  | _, _, .nil, _, m, _ => by cases m
  | i :: l, (i', x) :: y, .cons ⟨a, b⟩ r, j, m, d => by
    obtain rfl : i' = i := a
    by_cases e : j = i'
    · subst e; simpa using b
    · have : (j == i') = false := by simpa using e
      simp only [List.lookup, this]; exact lookup_of' r j ((List.mem_cons.1 m).resolve_left e) d

theorem calm_keyed2 {l : Link Tri} {x : Cut Tri} {w : Wires Tri}
    (u : ∀ y ∈ x.ps, y.2.length = 1568) :
    Calm2 L 0 (l.keyed kit x w) fun l' s => ∃ keys runs apart, l' = { l with keys := keys, runs := runs, apart := apart } ∧
      ∀ i ∈ l.task.partners l.party, L.named s (runs i) ∧ L.name s (runs i) = mark (l.sid :: (l.ends i).map l.task.part) := by
  unfold Link.keyed
  dsimp only
  refine calm2_join (p := pure _) (q := Hash _ _) (calm2_pure fun _ => trivial) (calm2_of (Hand.Walk.calm_hash _ _) fun _ _ _ => trivial) fun y => Calm2.mono (U := fun l' s => True → _) ?_ fun _ _ v => v trivial
  refine calm2_bind0 (V := fun _ _ => True) (calm2_of (U' := fun _ _ => True) ?_ fun _ _ _ => trivial) fun got _ _ => ?_
  · exact (Hand.Walk.calm_mapM0 (V := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) _ fun z m =>
      Hand.Walk.calm_need (u z m) (Hand.Walk.calm_map' (Hand.Walk.calm_sec' _ _))).mono fun _ _ _ => trivial
  refine calm2_bind0 (calm2_mapM (V := fun j (x : Sit × ℕ) s => x.1 = j ∧ L.named s x.2 ∧ L.name s x.2 = mark (l.sid :: (l.ends j).map l.task.part))
    (fun _ _ _ _ v st => ⟨v.1, (st _ v.2.1).1, (st _ v.2.1).2.trans v.2.2⟩) _ fun j _ =>
    calm2_map ((calm2_run _ _ rfl).mono fun y s v s' st => ⟨rfl, (st _ v.1).1, (st _ v.1).2.trans v.2⟩)) fun runs s v =>
    calm2_pure fun s' st _ _ => ?_
  exact ⟨_, _, _, rfl, fun i m => lookup_of' (V := fun i x => L.named s' x ∧ L.name s' x = mark (l.sid :: (l.ends i).map l.task.part))
    (v.imp fun j x e => ⟨e.1, (st _ e.2.1).1, (st _ e.2.1).2.trans e.2.2⟩) i m 0⟩
end MoulinMajority.ByteMove.Hand
