import Glaze.Counted.Proof.Check
/-! # What a step of the joined form changes -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {i : Party Γ.ρ} {k : Public} {α : Type}

abbrev Mark := Option (Dig × Chal)
def noting (k : Public) (i : Party Γ.ρ) (y : Op Γ) (v : Vault Γ × Mark) : Calls Γ (y.Ans × Vault Γ × Mark) :=
  (fun r => (r.1, r.2, (noted y).or v.2)) <$> operate k i y v.1
abbrev Under (Γ : Setting) := (Vault Γ × Mark) × Pools Γ
/-- A path of code of party `i`. -/
abbrev Does (k : Public) (i : Party Γ.ρ) (p : Code Γ α) (u : Under Γ) (a : α) (u' : Under Γ) : Prop := Via (both (noting k i) (link i)) p u a u'
variable {u u' : Under Γ}
theorem does_op {x : Op Γ} {r} (h : Does k i (op x) u r u') : ∃ v', Via (link i) (operate k i x u.1.1) u.2 (r, v') u'.2 ∧ u'.1.2 = (noted x).or u.1.2 := by
  obtain ⟨⟨⟨_, _⟩, _⟩, w, ⟨⟩⟩ := reach_map.1 (via_call.1 h)
  obtain ⟨a, w', ⟨⟩⟩ := via_map.1 w
  exact ⟨a.2, w', rfl⟩
/-- The operations that change no entry, proof or note. -/
def Silent : Op Γ → Prop | .join .. | .prove .. | .respond .. => False | _ => True
def Idle (i : Party Γ.ρ) (u u' : Under Γ) : Prop := Still (some i) u.2 u'.2 ∧ u'.1.2 = u.1.2
theorem Idle.refl (u : Under Γ) : Idle i u u := ⟨.refl _, rfl⟩
theorem Idle.trans {u''} (a : Idle i u u') (b : Idle i u' u'') : Idle i u u'' := ⟨a.1.trans b.1, b.2.trans a.2⟩
theorem op_idle {x : Op Γ} {r} (s : Silent x) (h : Does k i (op x) u r u') : Idle i u u' := by
  obtain ⟨v, w, e⟩ := does_op h
  refine ⟨(mild_still (quiet_mild (by cases x <;> trivial)) w).2, ?_⟩
  cases x <;> first | exact e | exact s.elim
theorem silent_idle {P : α → Prop} {p : Code Γ α} (c : Calm Silent P p) {a} (h : Does k i p u a u') : P a ∧ Idle i u u' :=
  c.via (E := Idle i) .refl .trans (fun _ _ _ _ s w => op_idle s (via_call.2 w)) h
theorem calm_members (S : Finset (Party Γ.ρ)) (d : α) {f : Party Γ.ρ → Code Γ α} (h : ∀ l, Calm Silent (fun _ => True) (f l)) : Calm Silent (fun _ => True) (forMembers S d f) :=
  (bind_pure (forMembers S d f)) ▸ Calm.bind (p := each _ _) (Calm.each (P := fun _ _ => True) fun l => by split_ifs; exacts [h l, trivial]) fun _ _ => trivial
theorem calm_steer (t mu x) : Calm Silent (fun _ => True) (steer (Γ := Γ) t k mu x) :=
  Calm.bind (p := each _ _) (Calm.each (P := fun _ _ => True) fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ _ =>
    Calm.bind (p := each _ _) (Calm.each (P := fun _ _ => True) fun _ => by exact ⟨trivial, fun _ => trivial⟩) fun _ _ => trivial
theorem calm_climb (d p x s) : Calm Silent (fun _ => True) (HashTree.climb (fun l r => op (Γ := Γ) (.ora (.sumTree l r))) d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s with
    | nil => trivial
    | cons y s =>
      refine (ih _ _).bind fun r _ => ?_
      cases r
      · trivial
      · dsimp only [Option.elim]; split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
theorem calm_rebound (id) (p : Held Γ) (b n sum path seeds) : Calm Silent (fun _ => True) (rebound id p b n sum path seeds) :=
  (calm_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
    (calm_climb ..).bind fun r _ => by cases r; exacts [trivial, ⟨trivial, fun _ => trivial⟩]⟩⟩

theorem calm_score (f : Out → Chal) (id S B n) (pick : Seed) : Calm Silent (fun r : Option (Seed × Chal) × Score => ∀ x, r.1 = some x → Fit x.2) (do
    let c := f (← op (Γ := Γ) (.hash (List.ofFn pick)))
    if Fit c then (some (pick, c), ·) <$> op (.score id S B n c) else pure (none, 0)) := by
  refine ⟨trivial, fun o => Calm.ite (fun c => ⟨trivial, fun _ x e => ?_⟩) fun _ x e => ?_⟩
  · have e : some (pick, f o) = some x := e
    cases e; exact c
  · have e : none = some x := e
    cases e

/-- What a stage holds. -/
def Sound (B : Order Γ) (b : ℕ) : Stage Γ → Prop
  | .committed => b < B.blocks
  | .scored _ kept _ => ∀ n x, kept n = some x → Fit x.2
  | .proved _ n x .. => n < B.K ∧ Fit x.2
  | _ => True
/-- A change of stage that binds nothing. -/
def Soft (B : Order Γ) (b : ℕ) (x y : Stage Γ) : Prop := y = x ∨ y = .used ∨ (x = .fresh ∧ y = .committed ∨ Pending x ∧ Pending y) ∧ (Sound B b x → Sound B b y)
abbrev Books (Γ : Setting) := Sid → Option (Held Γ)
/-- The ledger changes by such steps alone. -/
def Softly (l l' : Books Γ) : Prop := ∀ id, (l id = none → l' id = none) ∧ ∀ p, l id = some p → ∃ p', l' id = some p' ∧ p'.set = p.set ∧ p'.order = p.order ∧ ∀ b, Soft p.order b (p.stage b) (p'.stage b)
theorem Softly.refl (l : Books Γ) : Softly l l := fun _ => ⟨id, fun p h => ⟨p, h, rfl, rfl, fun _ => .inl rfl⟩⟩
theorem softly_update {l : Books Γ} {id p p'} (h : l id = some p) (s : p'.set = p.set) (o : p'.order = p.order) (f : ∀ b, Soft p.order b (p.stage b) (p'.stage b)) :
    Softly l (update l id (some p')) := fun id' => by
  by_cases e : id' = id
  · subst e; rw [h, update_self]; exact ⟨nofun, fun _ c => by cases c; exact ⟨p', rfl, s, o, f⟩⟩
  · rw [update_of_ne e]; exact Softly.refl l id'
theorem softly_staged {l : Ledger Γ} {id p b x} (h : l.pools id = some p) (f : Soft p.order b (p.stage b) x) : Softly l.pools (l.staged id p b x).pools :=
  softly_update h rfl rfl fun b' => by
    by_cases e : b' = b
    · subst e; simpa using f
    · simp only [update_of_ne e]; exact .inl rfl
theorem softly_spend (l : Ledger Γ) (id P) : Softly l.pools (spend l id P).pools := by
  cases e : l.pools id
  · rw [spend, e, Option.map_none, ← e, update_eq_self]; exact .refl _
  · rw [spend, e]; exact softly_update e rfl rfl fun b => by dsimp only; split_ifs; exacts [.inr (.inl rfl), .inl rfl]
/-- The proofs that a party can add: on a block that it has bound and not closed. -/
def Provable (l : Books Γ) (id : Sid) (n : ℕ) : Prop := ∃ p, l id = some p ∧ Pending (p.stage (n / p.order.K))

variable {run : ℕ} {l l' : Ledger Γ} {y : Said Γ}
theorem number_div (B : Order Γ) {b n : ℕ} (h : n < B.K) : B.number b n / B.K = b := by
  rw [Order.number, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.zero_add]
/-- The inputs that neither join, bind nor answer. -/
def Plain : Command (types Γ) ⊕ Joined.In Γ → Prop | .inr (.join ..) | .inr (.reveal ..) | .inr (.answer ..) => False | _ => True
theorem does_plain {x} (px : Plain x) (h : Does k i (control k i run x l) u (y, l') u') :
    Softly l.pools l'.pools ∧ Change (some i) (fun _ => False) (Provable l.pools) u.2 u'.2 := by
  have same {y'} (w : Does k i (pure (y', l)) u (y, l') u') : Softly l.pools l'.pools ∧ Change (some i) (fun _ => False) (Provable l.pools) u.2 u'.2 := by
    obtain ⟨⟨⟩, rfl⟩ := via_pure.1 w; exact ⟨.refl _, .refl _⟩
  rcases x with (_ | _ | r | _ | _) | (_ | id | ⟨id, b⟩ | _ | ⟨id, b, picks⟩ | ⟨id, b, n, sum, path, seeds, os⟩ | _) <;> first | exact same h | exact px.elim | skip
  · obtain ⟨e, rfl⟩ := via_pure.1 h
    split_ifs at e <;> cases e <;> exact ⟨.refl _, .refl _⟩
  all_goals
    rw [control] at h
    cases e : l.pools id <;> simp only [e] at h
    · exact same h
    rename_i p
  · obtain ⟨t, u₁, a, h⟩ := via_bind.1 h
    obtain ⟨c, rfl⟩ := via_pure.1 h
    refine ⟨?_, (op_idle (by trivial) a).1.to⟩
    split_ifs at c <;> cases c
    exacts [softly_update e rfl rfl fun _ => .inl rfl, .refl _]
  · split_ifs at h with c
    swap; · exact same h
    obtain ⟨t, u₁, a, h⟩ := via_bind.1 h
    obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h
    exact ⟨softly_staged e (.inr (.inr ⟨.inl ⟨c.2.2, rfl⟩, fun _ => c.2.1⟩)), (op_idle (by trivial) a).1.to⟩
  · cases s : p.stage b <;> simp only [s] at h <;> try exact same h
    obtain ⟨r, u₁, a, h⟩ := via_bind.1 h
    obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h
    obtain ⟨fit, a⟩ := silent_idle (Calm.each fun n => calm_score sampleInBall ..) a
    refine ⟨softly_staged e (.inr (.inr ⟨.inr ⟨s ▸ trivial, trivial⟩, fun _ n x c => ?_⟩)), a.1.to⟩
    rw [padWith] at c
    split_ifs at c
    exact fit _ x c
  · cases s : p.stage b <;> simp only [s] at h <;> try exact same h
    split_ifs at h with c
    swap; · exact same h
    rename_i v kept o
    obtain ⟨_, u₁, a₁, h⟩ := via_bind.1 h
    obtain ⟨_, u₂, a₂, h⟩ := via_bind.1 h
    obtain ⟨_, u₃, a₃, h⟩ := via_bind.1 h
    have a := ((silent_idle (calm_rebound ..) a₁).2.trans (silent_idle (calm_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩) a₂).2).trans (silent_idle (calm_steer ..) a₃).2
    have used (w : Does k i (pure (.refused, l.staged id p b .used)) u₃ (y, l') u') : Softly l.pools l'.pools ∧ Change (some i) (fun _ => False) (Provable l.pools) u.2 u'.2 := by
      obtain ⟨⟨⟩, rfl⟩ := via_pure.1 w; exact ⟨softly_staged e (.inr (.inl rfl)), a.1.to⟩
    cases t : kept n <;> simp only [t, Option.elim] at h
    · exact used h
    split_ifs at h
    swap; · exact used h
    obtain ⟨r, w, f⟩ := via_map.1 h
    obtain ⟨_, w, -⟩ := does_op w
    refine ⟨?_, a.1.to.trans ((op_prove w).mono nofun ?_)⟩
    · cases r <;> cases f
      exacts [softly_staged e (.inr (.inl rfl)), softly_staged e (.inr (.inr ⟨.inr ⟨s ▸ trivial, trivial⟩, fun q => ⟨c, (s ▸ q : Sound _ _ (.scored ..)) n _ t⟩⟩))]
    · rintro _ _ ⟨rfl, rfl⟩
      exact ⟨p, e, by rw [number_div _ c, s]; trivial⟩
theorem does_join {id S B} (h : Does k i (control k i run (.inr (.join id S B)) l) u (y, l') u') : y = .refused ∧ l' = l ∧ Still (some i) u.2 u'.2 ∨
    y = .done ∧ l.pools id = none ∧ i ∈ S ∧ l'.pools = update l.pools id (some { set := S, order := B }) ∧ Change (some i) (· = id) (fun _ _ => False) u.2 u'.2 ∧
      ∃ p, u'.2 id = some p ∧ p.set = S ∧ p.order = B := by
  rw [control] at h
  split_ifs at h with c
  swap; · obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h; exact .inl ⟨rfl, rfl, .refl _⟩
  obtain ⟨r, u₁, a, h⟩ := via_bind.1 h
  obtain ⟨_, a, -⟩ := does_op a
  obtain ⟨e, w⟩ | ⟨e, w⟩ := op_join a <;> cases e <;> obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h
  exacts [.inl ⟨rfl, rfl, w⟩, .inr ⟨rfl, c.1, c.2.1, rfl, w⟩]
theorem does_reveal {id b e p} (hp : l.pools id = some p) (ha : l.approved run ≠ none) (s : p.stage b = .committed) (h : Does k i (control k i run (.inr (.reveal id b e)) l) u (y, l') u') :
    (∃ sd v, y = .seed sd ∧ l' = l.staged id p b (.bound v)) ∧ Still (some i) u.2 u'.2 := by
  obtain ⟨M, ha⟩ := Option.ne_none_iff_exists'.1 ha
  simp only [control, hp, ha, s, if_true] at h
  obtain ⟨_, u₁, a₁, h⟩ := via_bind.1 h
  obtain ⟨_, u₂, a₂, h⟩ := via_bind.1 h
  obtain ⟨_, u₃, a₃, h⟩ := via_bind.1 h
  obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h
  exact ⟨⟨_, _, rfl, rfl⟩, (((silent_idle (P := fun _ => True) (by exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) a₁).2.trans (op_idle (by trivial) a₂)).trans (op_idle (by trivial) a₃)).1⟩
theorem does_answer {id b ls p ct n x os ℓ} (hp : l.pools id = some p) (s : p.stage b = .proved ct n x os ℓ) (h : Does k i (control k i run (.inr (.answer id b ls)) l) u (y, l') u') :
    l' = l.staged id p b .used ∧ Still (some i) u.2 u'.2 ∧ (y = .refused ∧ u'.1.2 = u.1.2 ∨ ∃ label, u'.1.2 = some (label, x.2) ∧
      ∀ j ∈ before p.set i, ∃ q c, u.2 id = some q ∧ q.proved c ≠ none ∧ c.who = j ∧ c.n = p.order.number b n) := by
  simp only [control, hp, s] at h
  obtain ⟨_, u₁, a₁, h⟩ := via_bind.1 h
  obtain ⟨ok, u₂, a₂, h⟩ := via_bind.1 h
  have a₁ := op_idle (by trivial) a₁
  obtain ⟨a, all⟩ := via_each (E := Idle i) .refl .trans (fun j s a t w => by
    split_ifs at w
    exacts [op_idle (by trivial) w, (via_pure.1 w).2 ▸ .refl _]) a₂
  split_ifs at h with c
  swap; · obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h; exact ⟨rfl, (a₁.trans a).1, .inl ⟨rfl, (a₁.trans a).2⟩⟩
  obtain ⟨label, u₃, a₃, h⟩ := via_bind.1 h
  obtain ⟨_, u₄, a₄, h⟩ := via_bind.1 h
  obtain ⟨⟨⟩, rfl⟩ := via_pure.1 h
  obtain ⟨_, w, e⟩ := does_op a₄
  refine ⟨rfl, ((a₁.trans a).trans (op_idle (by trivial) a₃)).1.trans (mild_still (quiet_mild (by trivial)) w).2, .inr ⟨label, e, fun j hj => ?_⟩⟩
  obtain ⟨t, t', d, w⟩ := all j
  rw [if_pos hj, c.2.2 j] at w
  obtain ⟨_, w, -⟩ := does_op w
  obtain ⟨q, f, g⟩ := op_check w
  obtain ⟨q', f', g'⟩ | ⟨-, ⟨⟩⟩ := (a₁.trans d).1.proved id q _ f g
  exact ⟨q', _, f', g', rfl, rfl⟩

end Glaze.Game.Joined.Counted
