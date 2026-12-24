import MoulinHelped.Proof.Approvals.GateBase
import MoulinHelped.Proof.ByteCountWire
import MoulinHelped.Witness.PackedOnBytes.ReachZPlan
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Approvals (Path Does hashOf keyOf path_bind)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} (L : Low σ o h) {α β ι : Type}

def Can (p : W Tri β) (w : Wires Tri) (s : σ) (P : β → Wires Tri → σ → Prop) : Prop :=
  ∃ b w' s', Approvals.Path L.act (p w) s (some b, w') s' ∧ P b w' s'
variable {L} {w : Wires Tri} {s : σ} {P : β → Wires Tri → σ → Prop}
theorem Can.mono {p : W Tri β} {P'} (u : Can L p w s P) (v : ∀ b w' s', P b w' s' → P' b w' s') : Can L p w s P' :=
  let ⟨b, w', s', a, c⟩ := u; ⟨b, w', s', a, v _ _ _ c⟩
theorem can_bind {p : W Tri α} {f : α → W Tri β} (u : Can L p w s fun a w' s' => Can L (f a) w' s' P) : Can L (p >>= f) w s P := by
  obtain ⟨a, w₁, s₁, e, b, w', s', e', v⟩ := u
  refine ⟨b, w', s', ?_, v⟩
  rw [Byte.wc_bind_eq]
  exact path_bind.2 ⟨(some a, w₁), s₁, e, e'⟩
theorem can_pure {b : β} (u : P b w s) : Can L (pure b) w s P := ⟨b, w, s, ⟨rfl, rfl⟩, u⟩
theorem can_get {f : Wires Tri → W Tri β} (u : Can L (f w) w s P) : Can L (get >>= f) w s P := u
theorem can_set {w' : Wires Tri} {f : Unit → W Tri β} (u : Can L (f ()) w' s P) : Can L (set w' >>= f) w s P := u
theorem can_modify {g : Wires Tri → Wires Tri} {f : Unit → W Tri β} (u : Can L (f ()) (g w) s P) : Can L (modify g >>= f) w s P := u
theorem can_need {p : Prop} {f : Unit → W Tri β} (c : p) (u : Can L (f ()) w s P) : Can L (need' p >>= f) w s P := by
  unfold need'; rw [if_pos c]; exact u
theorem can_down {x : Vault Tri} {f : x.Reply → W Tri β} {y s₁} (e : L.act x s y s₁) (u : Can L (f y) w s₁ P) : Can L (down x >>= f) w s P :=
  let ⟨b, w', s', a, c⟩ := u; ⟨b, w', s', ⟨y, s₁, e, a⟩, c⟩
theorem keeps_refl : L.Keeps 0 s s := ⟨le_rfl, le_rfl⟩
theorem _root_.MoulinHelped.ByteMove.PkWit.R5.Low.Keeps.trans {n m s s₁ s₂} (a : L.Keeps n s s₁) (b : L.Keeps m s₁ s₂) : L.Keeps (n + m) s s₂ :=
  ⟨by have := a.1; have := b.1; omega, a.2.trans b.2⟩

variable (L) in
def Calm (n : ℕ) (p : W Tri β) (U : β → (ℕ → Prop) → Prop) : Prop := ∀ w s, n ≤ L.room s →
  ∃ b s', Approvals.Path L.act (p w) s (some b, w) s' ∧ L.core s' = L.core s ∧ L.Keeps n s s' ∧ U b (L.named s')
variable {n m : ℕ} {U : β → (ℕ → Prop) → Prop}
theorem can_calm {p : W Tri α} {V} {f : α → W Tri β} (u : Calm L n p V) (r : n ≤ L.room s)
    (go : ∀ a s₁, L.core s₁ = L.core s → L.Keeps n s s₁ → V a (L.named s₁) → Can L (f a) w s₁ P) : Can L (p >>= f) w s P :=
  let ⟨a, s₁, e, c, k, v⟩ := u w s r; can_bind ⟨a, w, s₁, e, go a s₁ c k v⟩
theorem can_calm0 {p : W Tri α} {V} {f : α → W Tri β} (u : Calm L 0 p V)
    (go : ∀ a s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → V a (L.named s₁) → Can L (f a) w s₁ P) : Can L (p >>= f) w s P :=
  can_calm u (Nat.zero_le _) go
theorem Calm.can {p : W Tri β} (u : Calm L 0 p U) (go : ∀ b s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → U b (L.named s₁) → P b w s₁) :
    Can L p w s P := let ⟨a, s₁, e, c, k, v⟩ := u w s (Nat.zero_le _); ⟨a, w, s₁, e, go a s₁ c k v⟩
theorem Calm.mono {p : W Tri β} {U'} (u : Calm L n p U) (v : ∀ b N, U b N → U' b N) : Calm L n p U' :=
  fun w s r => let ⟨b, s', a, c, k, x⟩ := u w s r; ⟨b, s', a, c, k, v _ _ x⟩
theorem calm_pure {b : β} (u : ∀ N, U b N) : Calm L 0 (pure b) U := fun _ s _ => ⟨b, s, ⟨rfl, rfl⟩, rfl, keeps_refl, u _⟩
theorem calm_bind {p : W Tri α} {V} {f : α → W Tri β} (u : Calm L n p V) (v : ∀ a N, V a N → Calm L m (f a) fun b N' => N ≤ N' → U b N') :
    Calm L (n + m) (p >>= f) U := fun w s r => by
  obtain ⟨a, s₁, e, c, k, x⟩ := u w s (by omega)
  obtain ⟨b, s₂, e', c', k', x'⟩ := v a _ x w s₁ (by have := k.1; omega)
  refine ⟨b, s₂, ?_, c'.trans c, k.trans k', x' k'.2⟩
  rw [Byte.wc_bind_eq]
  exact path_bind.2 ⟨(some a, w), s₁, e, e'⟩
theorem calm_bind0 {p : W Tri α} {V} {f : α → W Tri β} (u : Calm L 0 p V) (v : ∀ a N, V a N → Calm L m (f a) fun b N' => N ≤ N' → U b N') :
    Calm L m (p >>= f) U := by simpa using calm_bind u v
theorem calm_map {p : W Tri α} {f : α → β} (u : Calm L n p fun a N => ∀ N', N ≤ N' → U (f a) N') : Calm L n (f <$> p) U :=
  calm_bind (m := 0) (f := fun a => pure (f a)) u fun _ _ v => calm_pure v
theorem calm_need {p : Prop} {f : Unit → W Tri β} (c : p) (u : Calm L n (f ()) U) : Calm L n (need' p >>= f) U := by
  unfold need'; rw [if_pos c]; exact u
def cost : SecretCall Tri → ℕ | .enc _ => 1 | _ => 0
theorem calm_sec (x : SecretCall Tri) (u) : Calm L (cost x) (down (.sec x u)) fun y N => Nice h N x y := fun w s r => by
  obtain ⟨y, s', a, c, k, k', v⟩ := L.sec x u s fun e => by cases x <;> simp [cost] at e r ⊢; omega
  exact ⟨y, s', ⟨y, s', a, rfl, rfl⟩, c, ⟨by cases x <;> simpa [cost] using k, k'⟩, v⟩
theorem calm_hash (x : String) (l : List Bytes) : Calm L 0 (Hash x l) fun y _ => y = hashOf h x l := calm_sec (.hash _) rfl
theorem calm_ora (x) : Calm L 0 (down (.ora x)) fun y _ => y = o x := fun _ s _ => ⟨_, s, ⟨_, s, L.ora x s, rfl, rfl⟩, rfl, keeps_refl, rfl⟩
theorem calm_audit (l b) : Calm L 0 (down (.audit l b)) fun _ _ => True := fun _ s _ =>
  let ⟨y, s', a, c, k, k'⟩ := L.audit l b s; ⟨y, s', ⟨y, s', a, rfl, rfl⟩, c, ⟨k.ge, k'⟩, trivial⟩
theorem calm_owing {l : Link Tri} (u : l.attempts = 0) (r) : Calm L 0 (l.owing r) fun l' _ => ∃ x y, l' = { l with ctx := x, owed := y } := by
  unfold Link.owing
  split_ifs with a b b'
  · refine calm_bind0 (calm_hash _ _) fun x _ _ => calm_map (fun _ s _ => ?_)
    obtain ⟨y, s', a, c, k, k'⟩ := L.owed { l with ctx := x } s
    exact ⟨y, s', ⟨y, s', a, rfl, rfl⟩, c, ⟨k.ge, k'⟩, fun _ _ _ => ⟨x, y, rfl⟩⟩
  · exact (b.2 u).elim
  · exact (b.2 u).elim
  · exact calm_pure fun _ => ⟨_, _, rfl⟩
theorem can_owing {l : Link Tri} {r} {f : Link Tri → W Tri β} (u : l.attempts = 0) (go : ∀ x y s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ →
    (l.n ≠ 19 → s₁ = s) → Can L (f { l with ctx := x, owed := y }) w s₁ P) : Can L (l.owing r >>= f) w s P := by
  by_cases c : l.n = 19
  · exact can_calm0 (calm_owing u r) fun _ s₁ a k ⟨x, y, e⟩ => e ▸ go x y s₁ a k fun n => (n c).elim
  · rw [Link.owing, if_neg fun v => c v.1, if_neg fun v => v.2 u]
    exact go l.ctx l.owed s rfl keeps_refl fun _ => rfl
theorem calm_mapM {f : ι → W Tri α} {V : ι → α → (ℕ → Prop) → Prop} (mono : ∀ i a N N', N ≤ N' → V i a N → V i a N') :
    ∀ l : List ι, (∀ i ∈ l, Calm L n (f i) (V i)) → Calm L (l.length * n) (l.mapM f) fun y N => List.Forall₂ (V · · N) l y
  | [], _ => by simpa using calm_pure (L := L) (U := fun y N => List.Forall₂ (V · · N) [] y) fun _ => .nil
  | i :: l, u => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine calm_bind (u i List.mem_cons_self) fun a N v => ?_
    refine calm_bind (m := 0) (calm_mapM mono l fun j m => u j (List.mem_cons_of_mem _ m)) fun b N' v' => calm_pure fun N'' a' b' => ?_
    exact .cons (mono _ _ _ _ b' v) (v'.imp fun _ _ => mono _ _ _ _ a')
theorem calm_mapM0 {f : ι → W Tri α} {V : ι → α → (ℕ → Prop) → Prop} (mono : ∀ i a N N', N ≤ N' → V i a N → V i a N') (l : List ι)
    (u : ∀ i ∈ l, Calm L 0 (f i) (V i)) : Calm L 0 (l.mapM f) fun y N => List.Forall₂ (V · · N) l y := by simpa using calm_mapM mono l u
theorem calm_mapM' {f : ι → W Tri α} (l : List ι) (u : ∀ i, Calm L 0 (f i) fun _ _ => True) : Calm L 0 (l.mapM f) fun _ _ => True :=
  (calm_mapM0 (V := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) l fun i _ => u i).mono fun _ _ _ => trivial
theorem calm_filterM {f : ι → W Tri Bool} (l : List ι) (u : ∀ i ∈ l, Calm L 0 (f i) fun y _ => y = false) :
    Calm L 0 (l.filterM f) fun y _ => y = [] := by
  unfold List.filterM
  refine calm_bind0 (V := fun y _ => y = []) ?_ fun _ _ e => calm_pure fun _ _ => by rw [e]; rfl
  induction l with
  | nil => exact calm_pure fun _ => rfl
  | cons x l ih =>
    refine calm_bind0 (u x List.mem_cons_self) fun b _ e => ?_
    subst e
    exact (ih fun i m => u i (List.mem_cons_of_mem _ m)).mono fun _ _ e _ => e
theorem calm_sec' (x : SecretCall Tri) (u) (e : cost x = 0 := by rfl) : Calm L 0 (down (.sec x u)) fun _ _ => True :=
  e ▸ (calm_sec (L := L) x u).mono fun _ _ _ => trivial
theorem calm_map' {p : W Tri α} {f : α → β} (u : Calm L n p fun _ _ => True) : Calm L n (f <$> p) fun _ _ => True :=
  calm_map (u.mono fun _ _ _ _ _ => trivial)
theorem calm_keyHash (key : KeyInfo) : Calm L 0 (keyHash key) fun y _ => y = Approvals.keyOf o h key.rho key.t := by
  unfold keyHash
  refine calm_bind0 (calm_ora _) ?_
  rintro _ _ rfl
  refine calm_bind0 (calm_hash _ _) ?_
  rintro _ _ rfl
  exact (calm_hash _ _).mono fun _ _ e _ _ => e
theorem calm_entry (l : Link Tri) (b : Message Tri) (f : Field Tri) : Calm L 0 (l.entry b f) fun _ _ => True := by
  unfold Link.entry
  split
  all_goals repeat' (first
    | exact calm_pure fun _ => trivial | exact calm_sec' _ _ | exact calm_audit _ _
    | refine calm_map' ?_ | refine calm_mapM' _ (fun _ => ?_) | split)
theorem calm_message (l : Link Tri) (b : Message Tri) : Calm L 0 (l.message b) fun _ _ => True := by
  unfold Link.message
  refine calm_map' (calm_mapM' _ fun f => ?_)
  refine calm_bind0 (calm_entry l b f) fun x _ _ => Calm.mono (U := fun _ _ => True) ?_ fun _ _ _ _ => trivial
  split
  all_goals repeat' (first | exact calm_pure fun _ => trivial | exact calm_sec' _ _ | refine calm_map' ?_ | refine calm_mapM' _ (fun _ => ?_))
def Goes (l : Link Tri) : Prop := l.attempts = 0 ∧ (∀ n a t x y, Field.echo n a t x y ∈ l.fields → l.party ∈ t) ∧ l.fast = false ∧
  l.task.receivers = ∅ ∧ (l.n = 19 → l.task.attempts = 0)
theorem can_put {P : Bytes → Wires Tri → σ → Prop} (l : Link Tri) (c : ℕ) (x : Response Tri)
    (go : ∀ y b op s₁, L.core s₁ = L.core s → L.Keeps 0 s s₁ → (∀ b', x = .sent b' → b = b' ∧ (Goes l → op = true)) →
      P y { w with links := w.links.set c { l with last := b, isOpen := op } } s₁) : Can L (l.put c x) w s P := by
  cases x with
  | sent b => exact can_modify ((calm_message l b).can fun y s₁ a k _ => go y b _ s₁ a k fun _ e => by
      cases e
      refine ⟨rfl, fun g => ?_⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro f m
      cases f <;> simp [g.1, g.2.2.1, g.2.2.2.1]
      · exact g.2.2.2.2
      · exact fun h => absurd (g.2.1 _ _ _ _ _ m) h)
  | _ => exact can_modify (can_pure (go _ l.last false s rfl keeps_refl fun _ e => by cases e))
end MoulinHelped.ByteMove.PkWit.R5.Walk
