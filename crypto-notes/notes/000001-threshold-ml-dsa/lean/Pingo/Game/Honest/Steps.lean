import Pingo.Game.Honest.Check
import Pingo.Game.Honest.Format

/-! # Pingo, an honest run: the steps of one signer up to Score -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common
variable {Γ : Family} {X : Ctx Γ} {s t : Vault Γ × Ideal Γ}

theorem put_self (v : Vault Γ) (b k : Serial) (a : Secret Γ) : (v.put b k a).att b k = some a := by simp [Vault.put]
theorem put_ne (v : Vault Γ) (b : Serial) {k k' : Serial} (a : Secret Γ) (h : k' ≠ k) : (v.put b k a).att b k' = v.att b k' := by
  simp [Vault.put, h]
/-- The secrets of all other blocks stay. -/
def Off (b : Serial) (v v' : Vault Γ) : Prop := ∀ b' ≠ b, v'.att b' = v.att b'
theorem Off.refl (b : Serial) (v : Vault Γ) : Off b v v := fun _ _ => rfl
theorem Off.trans {b : Serial} {u v w : Vault Γ} (h : Off b u v) (h' : Off b v w) : Off b u w := fun b' e => (h' b' e).trans (h b' e)
theorem off_put (v : Vault Γ) (b k : Serial) (a : Secret Γ) : Off b v (v.put b k a) := fun b' e => by simp [Vault.put, e]
abbrev nodeAt (g : Table Γ) (pid : Dig) (b : Serial) (i : Party Γ) (p : ℕ) (x y : Dig) : Dig := digOf g (.node pid b i p x y)
variable (X) (T : Tapes Γ) (pid tr : Dig) (b : Serial)
/-- The digest of the leaf of attempt `k`. -/
abbrev Ctx.leaf (k : Serial) (a : Secret Γ) : Dig := digOf X.g (.leaf pid b k (X.L.S X.j) a.salt (leafOf T X.L pid b X.j a.leaf))
def Ctx.Leafed (y : Serial → Dig) (v : Vault Γ) : Prop :=
  ∀ k < X.L.size, ∃ a, v.att b k = some a ∧ (a.leaf, a.held) ∈ Γ.draws.fix.support ∧ y k = X.leaf T pid b k a
/-- A block after Roots. -/
def Ctx.Rooted (root : Option Dig) (u : Block Γ) (v : Vault Γ) : Prop :=
  (Γ.Active b X.j → ∃ y, u = .rooted y ∧ root = some (treeOf (nodeAt X.g pid b (X.L.S X.j)) (placed X.L y) X.L.depth 1) ∧
    X.Leafed T pid b y v) ∧ (¬ Γ.Active b X.j → u = .idle ∧ root = none)
/-- The masked `κ` that Roots sends. -/
def Ctx.kappas (n : Place Γ) : Option (Fin 128 → ℤ) :=
  if X.L.Uses n ∧ Γ.Active n X.j then some (kappaOf T X.L (X.part (X.L.team n)) pid n X.j) else none
/-- Leaf and nonce are draws, and `h'` is what was held after the nonce. -/
def Ctx.Nonced (y : Serial → Dig) (k : Serial) (a : Secret Γ) (h' : Γ.draws.Held) : Prop :=
  (∃ h, (a.leaf, h) ∈ Γ.draws.fix.support ∧
    (a.nonce, h') ∈ (Γ.draws.commit X.A (X.part (X.L.team b)) (twistOf X.g tr b k (X.L.S X.j)) a.leaf h).support) ∧
  y k = X.leaf T pid b k a
variable {X T pid tr b}
theorem Ctx.Rooted.off {root u v v' b'} (h : X.Rooted T pid b root u v) (o : Off b' v v') (e : b ≠ b') : X.Rooted T pid b root u v' :=
  ⟨fun a => let ⟨y, p, q, r⟩ := h.1 a; ⟨y, p, q, fun k hk => o b e ▸ r k hk⟩, h.2⟩

theorem can_roots {dg : Dig} {d : Coins} {o : Option (Said Γ)} {u : Stage Γ} (h : Can X.rel (roots X.L X.j pid dg d) s (o, u) t) :
    t.2 = s.2 ∧ ∃ m : Roots Γ, m.kappa = X.kappas s.2.tapes pid ∧ (∀ b, (m.root b).isSome ↔ b < X.L.blocks ∧ Γ.Active b X.j) ∧
      (¬ m.Shaped X.L X.j ∧ o = none ∨ m.Shaped X.L X.j ∧ o = some (.roots m) ∧ ∃ blk, u = .rooted ⟨pid, dg, d, blk⟩ m ∧
        ∀ b < X.L.blocks, X.Rooted s.2.tapes pid b (m.root b) (blk b) t.1) := by
  rw [roots] at h
  replace h := (Gives.every fun n => Gives.ite (fun _ => (gives_kappa pid n).map some) fun _ => .pure none).seq.1 h
  replace h := can_bind.1 h
  obtain ⟨y, w, c, h⟩ := h
  obtain ⟨p, q, l⟩ := c.below (σ := Vault Γ × Ideal Γ) (Pre := fun _ s' => s'.2 = s.2) (Post := fun b r s' => X.Rooted s.2.tapes pid b r.1 r.2 s'.1)
    (L := fun s₁ s₂ => s₂.2 = s₁.2) (fun _ => rfl) (fun _ _ _ a b => b.trans a) (fun b _ s₁ r s₂ e c => by
      suffices k : X.Rooted s.2.tapes pid b r.1 r.2 s₂.1 ∧ s₂.2 = s₁.2 ∧ Off b s₁.1 s₂.1 from
        ⟨k.1, k.2.1, fun b' n => ⟨fun e => k.2.1.trans e, fun _ h => h.off k.2.2 n⟩⟩
      split_ifs at c with a
      · replace c := can_bind.1 c
        obtain ⟨x, w, c, c'⟩ := c
        replace c' := (gives_tree (node := nodeAt X.g pid b (X.L.S X.j)) _ (fun _ _ _ => gives_dig _) _ _).seq.1 c'
        obtain ⟨rfl, rfl⟩ := can_pure.1 c'
        obtain ⟨p, -, l⟩ := c.below (σ := Vault Γ × Ideal Γ) (Pre := fun _ s' => s'.2 = s.2)
          (Post := fun k r s' => ∃ a, s'.1.att b k = some a ∧ (a.leaf, a.held) ∈ Γ.draws.fix.support ∧ r = X.leaf s.2.tapes pid b k a)
          (L := fun s₁ s₂ => s₂.2 = s₁.2 ∧ Off b s₁.1 s₂.1) (fun _ => ⟨rfl, .refl _ _⟩)
          (fun _ _ _ a b => ⟨b.1.trans a.1, a.2.trans b.2⟩) (fun k _ s₁ r s₂ e c => by
            obtain ⟨z, a, ha, v, q⟩ := can_leaf c
            exact ⟨⟨a, v ▸ put_self .., ha, e ▸ q⟩, ⟨z, v ▸ off_put _ _ _ _⟩, fun k' n => ⟨fun e => z.trans e,
              fun _ ⟨a', x, y⟩ => ⟨a', by rw [v, put_ne _ _ _ n, x], y⟩⟩⟩) fun _ _ => e
        exact ⟨⟨fun _ => ⟨x, rfl, rfl, p⟩, fun n => absurd a n⟩, l⟩
      · obtain ⟨rfl, rfl⟩ := can_pure.1 c
        exact ⟨⟨fun n => absurd n a, fun _ => ⟨rfl, rfl⟩⟩, rfl, .refl _ _⟩) fun _ _ => rfl
  · obtain ⟨e, rfl⟩ := can_pure.1 h
    refine ⟨l, ⟨_, fun b => (y b).1⟩, rfl, fun b => ?_, ?_⟩
    · by_cases e : b < X.L.blocks
      · by_cases a : Γ.Active b X.j
        · obtain ⟨_, -, r, -⟩ := (p b e).1 a; simp [r, e, a]
        · simp [((p b e).2 a).2, a]
      · simp [q b e, e]
    · split_ifs at e with k
      · exact .inr ⟨k, congrArg Prod.fst e, _, congrArg Prod.snd e, p⟩
      · exact .inl ⟨k, congrArg Prod.fst e⟩

variable {x : Pool Γ} {y : Serial → Dig} {o : Option (Said Γ)} {u : Block Γ}
theorem can_committing (pre : X.Leafed s.2.tapes x.pid b y s.1) (h : Can X.rel (commit X.L X.j x tr b y) s (o, u) t) :
    t.2 = s.2 ∧ Off b s.1 t.1 ∧ ∃ v : Cells, let cm := digOf X.g (.commit x.pid b (X.L.S X.j) (t.1.sd b))
      o = some (.commit cm v) ∧ u = .committed y cm ∧ (∀ k, ¬ k < X.L.size → v k = 0) ∧ ∀ k < X.L.size, ∃ a, t.1.att b k = some a ∧
        X.Nonced s.2.tapes x.pid tr b y k a a.held ∧
        v k = JointTest.cells (image X.A (JointTest.parts a.nonce)) + padOf X.g x.pid b (X.L.S X.j) (t.1.sd b) k := by
  rw [commit] at h
  replace h := can_bind.1 h
  obtain ⟨cm, w, c, h⟩ := h
  obtain ⟨z, sd, e, rfl⟩ := can_commit c
  replace h := can_bind.1 h
  obtain ⟨v, w', c', h⟩ := h
  obtain ⟨e', rfl⟩ := can_pure.1 h
  obtain ⟨p, q, l⟩ := c'.below (σ := Vault Γ × Ideal Γ) (Pre := fun k s' => s'.1.sd b = sd ∧ s'.1.att b k = s.1.att b k)
    (Post := fun k r s' => ∃ a, s'.1.att b k = some a ∧ X.Nonced s.2.tapes x.pid tr b y k a a.held ∧
      r = JointTest.cells (image X.A (JointTest.parts a.nonce)) + padOf X.g x.pid b (X.L.S X.j) sd k)
    (L := fun s₁ s₂ => s₂.2 = s₁.2 ∧ Off b s₁.1 s₂.1 ∧ s₂.1.sd = s₁.1.sd) (fun _ => ⟨rfl, .refl _ _, rfl⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, a.2.1.trans b.2.1, b.2.2.trans a.2.2⟩) (fun k hk s₁ r s₂ e c => by
      obtain ⟨a, ha, f, l⟩ := pre k hk
      obtain ⟨z, n, h', d, v, q⟩ := can_cells (e.2.trans ha) ((gives_hash _).seq.1 c)
      exact ⟨⟨{ a with nonce := n, held := h' }, by rw [v, put_self], ⟨⟨_, f, d⟩, l⟩, by rw [q, e.1]⟩, ⟨z, v ▸ off_put _ _ _ _, by rw [v]; rfl⟩, fun k' n =>
        ⟨fun e => ⟨by rw [v]; exact e.1, by rw [v, put_ne _ _ _ n, e.2]⟩,
          fun _ ⟨a', x, y⟩ => ⟨a', by rw [v, put_ne _ _ _ n, x], y⟩⟩⟩) fun _ _ => by rw [e]; exact ⟨update_self .., rfl⟩
  have sd' : t.1.sd b = sd := by rw [l.2.2, e]; exact update_self ..
  rw [sd']
  exact ⟨l.1.trans z, fun b' n => (l.2.1 b' n).trans (by rw [e]), v, congrArg Prod.fst e', congrArg Prod.snd e', q, p⟩
variable {mu : Bytes} {cm : Slot Γ → Dig}
theorem gives_idle (g : Dig) : let ct := digOf X.g (.content tr b mu cm g)
    Gives X.rel (reveal X.L X.j x tr b mu cm (.inr g) .idle) s (some (.gates fun a => if Keeps a then
      some (s.2.tapes {X.L.S X.j, X.L.S (Γ.seat X.j b a)} (.gate ct (X.L.S X.j) (X.L.S (Γ.seat X.j b a)))) else none), .approved ct) := by
  refine (gives_dig _).bind (Gives.bind (Gives.every fun a => Gives.ite (fun _ => (gives_gate _ (X.L.S (Γ.seat X.j b a))).map some)
    fun _ => .pure none) ?_)
  exact .pure _
theorem gives_bound {sum : Cells} {own : Dig} (h : ∀ a, Γ.seat X.j b a = X.j → cm a = own) (h' : ∀ k, X.L.size ≤ k → sum k = 0) :
    let ct := digOf X.g (.content tr b mu cm (digOf X.g (.sum x.pid b sum)))
    Gives X.rel (reveal X.L X.j x tr b mu cm (.inl sum) (.committed y own)) s (some (.sd (s.1.sd b +
      ∑ p, if X.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then coverOf X.g s.2.tapes X.L ct p X.j else 0)), .bound y ct mu cm sum) := by
  rw [reveal, if_pos ⟨h, h'⟩]
  exact (gives_dig _).bind ((gives_dig _).bind ((gives_reply _ _).bind (.pure _)))
/-- What Score does with attempt `k`, for the pick `c` of steering. -/
def Ctx.Scored (X : Ctx Γ) (T : Tapes Γ) (pid tr : Dig) (b k : Serial) (c : Option Pick) (h : Γ.draws.Held) (a : Secret Γ)
    (r : Option (Pick × Coin.Score)) : Prop :=
  r = none ∧ (Γ.tw.void (twistOf X.g tr b k (X.L.S X.j)) ∨ c = none) ∨ ¬ Γ.tw.void (twistOf X.g tr b k (X.L.S X.j)) ∧
    ∃ c' ∈ c, (a.score, a.held) ∈ (Γ.draws.score (X.part (X.L.team b)) c'.c h).support ∧
      r = some (c', Coin.shown a.score (Coin.mask X.j (bitsAt T X.L pid b k X.j)))
theorem can_scoring {key : KeyOnly.Public} {sd : Slot Γ → Sd} {ct : Dig} {sum : Cells} {a : Serial → Secret Γ}
    (opens : ∀ p, digOf X.g (.commit x.pid b (X.L.S (Γ.seat X.j b p)) (sd p)) = cm p) (pre : ∀ k < X.L.size, s.1.att b k = some (a k))
    (h : Can X.rel (score key X.L X.j x tr b sd y ct mu cm sum) s (o, u) t) :
    t.2 = s.2 ∧ Off b s.1 t.1 ∧ ∃ r : Picks, o = some (.scores fun k => (r k).elim 0 (·.2)) ∧ u = .scored y ct r ∧
      ∀ k < X.L.size, ∃ a', t.1.att b k = some a' ∧ a'.leaf = (a k).leaf ∧ a'.salt = (a k).salt ∧ a'.nonce = (a k).nonce ∧
        X.Scored s.2.tapes x.pid tr b k ((chooseOf (hashOf X.g) Γ.rules key mu
          (sum k - ∑ p, padOf X.g x.pid b (X.L.S (Γ.seat X.j b p)) (sd p) k)).map (·.2)) (a k).held a' (r k) := by
  rw [score] at h
  replace h := (Gives.every fun _ => gives_dig _).seq.1 h
  rw [if_pos (funext opens)] at h
  replace h := can_bind.1 h
  obtain ⟨r, w, c, h⟩ := h
  obtain ⟨e, rfl⟩ := can_pure.1 h
  obtain ⟨p, -, l⟩ := c.below (σ := Vault Γ × Ideal Γ) (Pre := fun k s' => s'.2 = s.2 ∧ s'.1.att b k = some (a k))
    (Post := fun k r s' => ∃ a', s'.1.att b k = some a' ∧ a'.leaf = (a k).leaf ∧ a'.salt = (a k).salt ∧ a'.nonce = (a k).nonce ∧
      X.Scored s.2.tapes x.pid tr b k ((chooseOf (hashOf X.g) Γ.rules key mu
        (sum k - ∑ p, padOf X.g x.pid b (X.L.S (Γ.seat X.j b p)) (sd p) k)).map (·.2)) (a k).held a' r)
    (L := fun s₁ s₂ => s₂.2 = s₁.2 ∧ Off b s₁.1 s₂.1) (fun _ => ⟨rfl, .refl _ _⟩)
    (fun _ _ _ a b => ⟨b.1.trans a.1, a.2.trans b.2⟩) (fun k hk s₁ r s₂ e c => by
      replace c := (Gives.every (α := Pad 10) fun p => gives_hash (.pad x.pid b (X.L.S (Γ.seat X.j b p)) (sd p) k)).seq.1 c
      replace c := (gives_fips (gives_steer _ _ _ _ _)).seq.1 c
      replace c := (gives_hash _).seq.1 c
      generalize Option.map _ _ = pick at c ⊢
      have quiet (q : Γ.tw.void (twistOf X.g tr b k (X.L.S X.j)) ∨ pick = none) (c : Can X.rel (pure none) s₁ r s₂) := by
        exact (⟨a k, (can_pure.1 c).2 ▸ e.2, rfl, rfl, rfl, .inl ⟨(can_pure.1 c).1, q⟩⟩ : ∃ a', s₂.1.att b k = some a' ∧ a'.leaf = (a k).leaf ∧
          a'.salt = (a k).salt ∧ a'.nonce = (a k).nonce ∧ X.Scored s.2.tapes x.pid tr b k pick (a k).held a' r)
      split_ifs at c with v
      · exact ⟨quiet (.inl v) c, (can_pure.1 c).2 ▸ ⟨⟨rfl, .refl _ _⟩, fun _ _ => ⟨id, fun _ => id⟩⟩⟩
      · cases pick with
        | none => exact ⟨quiet (.inr rfl) c, (can_pure.1 c).2 ▸ ⟨⟨rfl, .refl _ _⟩, fun _ _ => ⟨id, fun _ => id⟩⟩⟩
        | some c' =>
          replace c := can_map.1 c
          obtain ⟨o', c, rfl⟩ := c
          obtain ⟨z, n, h', d, v', q⟩ := can_score e.2 c
          exact ⟨⟨{ a k with held := h', score := n }, by rw [v', put_self], rfl, rfl, rfl, .inr ⟨v, c', rfl, d, by rw [q, e.1]⟩⟩, ⟨z, v' ▸ off_put _ _ _ _⟩, fun k' n =>
            ⟨fun e => ⟨z.trans e.1, by rw [v', put_ne _ _ _ n, e.2]⟩, fun _ ⟨a', x, y⟩ => ⟨a', by rw [v', put_ne _ _ _ n, x], y⟩⟩⟩) fun k hk => ⟨rfl, pre k hk⟩
  exact ⟨l.1, l.2, r, congrArg Prod.fst e, congrArg Prod.snd e, p⟩
end Pingo.Honest
