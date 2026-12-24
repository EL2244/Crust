import SeedEngine.Proof.HonestPromiseTop
import SeedEngine.Statement.Secrecy
/-! What a step of the functionality shows, and what it keeps of a record. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

/-- The answers of calls that leave the state as it is. -/
def Fine (s : G.Func) : (c : G.Both) → Both.Ans G c → G.Func → Prop
  | .inr (.show rid S), a, _ => ∀ B, s.records rid = some B → B.Joined → ∀ p ∈ S, B.req.prog.round p ≤ B.stage + 1 →
      (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) → (∃ j x, B.priv j = some x) →
      ∃ x, a p = B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (B.privs x) (B.run (s.streams B.req.prog rid) x) p
  | .inr (.name rid _), _, s' => ∀ B, s.records rid = some B → B.Joined → B.stage < B.req.prog.span → s'.records rid ≠ some B
  | .inr (.go i n), _, s' => ∀ rid B, s.stand i n = .joined rid → s.records rid = some B → B.Joined → s'.stand i n ≠ .joined rid
  | .inr (.enter i n e offset), a, s' => (s'.stand i n = s.stand i n → a = 0) ∧
      ∀ rid r B x z, s.stand i n = .going rid r → s.entry i n = some z → s.records rid = some B → B.priv i = some x →
        i ∈ B.req.prog.preparers → r ≤ B.req.prog.depth + 1 → r ≤ B.stage + 1 → s'.stand i n ≠ .going rid r ∧ ∃ u,
          let o := B.enter (s.streams B.req.prog rid) x i r (B.extend i r e)
            (z (B.req.prog.early i (Program.held i (s.streams B.req.prog rid)))) offset u
          a = o.1 ∧ s'.records rid = some o.2
  | _, _, _ => True

theorem fine (c : G.Both) (s : G.Func × Tb G) : ∀ r ∈ (host X M c s).support, Fine s.1 c r.1 r.2.1 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rcases c with c | c
  · trivial
  cases c with
  | «show» rid S =>
    obtain rfl := mem_lawWith_pure.1 hy
    intro B e j p hp r k x
    simp only [e]
    exact ⟨_, dif_pos ⟨j, hp, r, k, x⟩⟩
  | name rid e =>
    obtain rfl := mem_lawWith_pure.1 hy
    intro B b j d k
    simp only [b, if_pos (And.intro j d), Func.note, update_self] at k
    have := congrArg Record.stage (Option.some.inj k)
    simp at this
  | go i n =>
    obtain rfl := mem_lawWith_pure.1 hy
    intro rid B e b j
    simp [e, b, j, put_self]
  | enter i n e offset =>
    have still : ∀ y ∈ (lawWith (ro (Hash.law G)) (pure ((0 : G.Replies), s.1)) s.2).support, y.1.1 = 0 := fun y hy => by
      obtain rfl := mem_lawWith_pure.1 hy; rfl
    refine ⟨fun k => ?_, fun rid r B x z e1 e2 e3 e4 e5 e6 e7 => ?_⟩
    swap
    · simp only [adversary, e1, e2, e3, e4, if_pos (And.intro e5 (And.intro e6 e7))] at hy
      obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨by simp [put_self], a.1, rfl, by simp only [Func.note, update_self]⟩
    simp only [adversary] at hy
    split at hy
    · next rid r z e1 e2 =>
      split at hy
      · split at hy
        · split_ifs at hy with h
          · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hy
            simp [put_self, e1] at k
          · exact still y hy
        · exact still y hy
      · exact still y hy
    · exact still y hy
  | _ => trivial

/-- A record and a later one, as runs read them. -/
structure Keeps (B B' : G.Record) : Prop where
  req : B'.req = B.req
  car : B'.car = B.car
  las : B'.las = B.las
  priv : B.Joined → B'.priv = B.priv
  grow : ∀ j a, B.priv j = some a → B'.priv j = some a
  stage : B.stage ≤ B'.stage
  named : ∀ p, B.req.prog.round p ≤ B.stage → B'.named p = B.named p

theorem Keeps.refl (B : G.Record) : Keeps B B := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => id, le_rfl, fun _ _ => rfl⟩

theorem Keeps.hand {B B' : G.Record} (h : Keeps B B') (t) : B'.hand t = B.hand t := by
  simp only [Record.hand, h.req, h.car, h.las]

theorem run_names {P : G.Program} (h : G.Hand) (x : G.H → G.Priv) {named named' : G.Replies} {r : ℕ}
    (hn : ∀ p, P.round p ≤ r → named' p = named p) {m : ℕ} (hm : m ≤ r) : P.run h x named' m = P.run h x named m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext p
    simp only [Program.run, ih (by omega)]
    split_ifs with a b
    exacts [rfl, hn p (by omega), rfl]

theorem Keeps.privs {B B' : G.Record} (h : Keeps B B') (j : B.Joined) (x) : B'.privs x = B.privs x := by
  unfold Record.privs; rw [h.priv j]

theorem Keeps.before {B B' : G.Record} (h : Keeps B B') (j : B.Joined) {k} (r : k ≤ B.stage + 1) (t x) :
    B.req.prog.before k (B'.run t x) = B.req.prog.before k (B.run t x) := by
  simp only [Record.run, h.hand, h.privs j, h.req]
  funext q
  unfold Program.before
  split_ifs with a
  · rw [run_later (show B.req.prog.round q ≤ B.stage by omega) h.stage, run_names _ _ h.named le_rfl]
  · rfl

theorem Keeps.truth {B B' : G.Record} (h : Keeps B B') (j : B.Joined) {p} (r : B.req.prog.round p ≤ B.stage + 1) (t x) :
    B'.req.prog.truth (B'.hand t) (B'.privs x) (B'.run t x) p = B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p := by
  rw [h.hand, h.privs j, h.req]
  exact truth_before (h.before j r t x)

theorem Keeps.summed {B B' : G.Record} (h : Keeps B B') (j : B.Joined) {p} (r : B.req.prog.round p ≤ B.stage + 1) (t x) :
    B'.req.prog.summed (B'.hand t) (B'.run t x) p = B.req.prog.summed (B.hand t) (B.run t x) p := by
  rw [h.hand, h.req]
  simp only [Program.summed, h.before j r]

theorem Move.streams {T c a} (m : Move X M s T c a s') (k : s.known.isSome) : s'.streams = s.streams := by
  cases m with
  | fix =>
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 k
    funext P rid; simp [Func.streams, e]
  | _ => rfl

theorem Inv.starts (h : Inv X l s) {i x a y rid B t} (p : X.parse x = some y) (f : y.Fits i (s.salt i) a (addresses s i) t)
    (b : s.records rid = some B) (bx : B.x = x) (bp : B.priv i = none) : ¬ B.Joined := fun j => by
  obtain rfl : B.req = y := Option.some.inj ((h.each _ _ b).parse.symm.trans (bx ▸ p))
  have := j i f.1 (h.salt i (by rw [f.2.1]; rfl)).1
  simp [bp] at this

/-- A record after a move is a later form of an old one, or it is new. -/
theorem Move.back (h : Inv X l s) {T c a} (m : Move X M s T c a s') {rid B'} (e : s'.records rid = some B') :
    (∃ B, s.records rid = some B ∧ Keeps B B') ∨ s.records rid = none ∧ ∃ i x b y, y.Fits i (s.salt i) b (addresses s i) (s.stood i) ∧
      B' = { fresh s x y with priv := update (fresh s x y).priv i (some b) } := by
  have upd : ∀ {n B B₁}, update s.records n (some B₁) rid = some B' → s.records n = some B → Keeps B B₁ →
      ∃ B, s.records rid = some B ∧ Keeps B B' := fun e b k => by
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [⟨_, b, k⟩, ⟨_, e, .refl _⟩]
  cases m with
  | start i x b y n B p f _ hB bx bp =>
    rcases hB with hB | ⟨hB, rfl⟩
    · refine .inl (upd e hB ⟨rfl, rfl, rfl, fun j => absurd j (h.starts p f hB bx bp), fun j a k => ?_, le_rfl, fun _ _ => rfl⟩)
      exact (update_of_ne (by rintro rfl; simp [bp] at k) ..).trans k
    · rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      exacts [.inr ⟨hB, i, x, b, y, f, rfl⟩, .inl ⟨_, e, .refl _⟩]
  | name n z B hB =>
    exact .inl (upd e hB ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => id, Nat.le_succ _, fun p k => if_neg (by omega)⟩)
  | enter i n z offset g r B x y u _ _ hB =>
    exact .inl (upd e hB ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => id, le_rfl, fun _ _ => rfl⟩)
  | spoil n B hB => exact .inl (upd e hB ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => id, le_rfl, fun _ _ => rfl⟩)
  | pass i n g z got y r k B x _ hB =>
    exact .inl (upd e hB ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => id, le_rfl, fun _ _ => rfl⟩)
  | _ => exact .inl ⟨_, e, .refl _⟩

/-! ## Names, rounds and the store in the log -/

theorem joined_cons {rid} (e) (j : l.Joined X rid) : Log.Joined (e :: l) X rid := by
  obtain ⟨y, ⟨i, n, x, a, k, p⟩, j⟩ := j
  exact ⟨y, ⟨i, n, x, a, List.mem_cons_of_mem _ k, p⟩, fun w b c =>
    let ⟨n, x, a, k⟩ := j w b c
    ⟨n, x, a, List.mem_cons_of_mem _ k⟩⟩

theorem joined_append {rid} (l₁ : G.Log) (j : l.Joined X rid) : Log.Joined (l₁ ++ l) X rid := by
  induction l₁ with
  | nil => exact j
  | cons e l₁ ih => exact joined_cons e ih

theorem named_zero {rid} (h : ¬ l.Joined X rid) : l.named X rid = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have : ¬ Log.Joined l X rid := fun j => h (joined_cons e j)
    rw [Log.named, ih this, if_neg fun k => this k.2]

theorem Inv.joined (h : Inv X l s) {rid} (j : l.Joined X rid) : ∃ B, s.records rid = some B ∧ B.Joined := by
  obtain ⟨y, k, j⟩ := j
  obtain ⟨B, b, rfl⟩ := h.names k
  refine ⟨B, b, fun w t c => ?_⟩
  obtain ⟨n, x, a, k⟩ := j w t c
  obtain ⟨B', b', -, e, -⟩ := h.run _ _ _ _ _ k
  obtain rfl := Option.some.inj (b'.symm.trans b)
  simp [e]

theorem Inv.joined' (h : Inv X l s) {rid B i a} (b : s.records rid = some B) (p : B.priv i = some a) (j : B.Joined) :
    l.Joined X rid := by
  have R := h.each _ _ b
  obtain ⟨n, k⟩ := (R.priv i a p).2.2
  refine ⟨B.req, ⟨i, n, _, a, k, R.parse⟩, fun w t c => ?_⟩
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (j w t c)
  obtain ⟨n, k⟩ := (R.priv w v e).2.2
  exact ⟨n, _, v, k⟩

theorem put_keeps {t : G.Store} {k n w} (e : t k n = some w) (k' n' v y) : t.put k' n' v y k n = some w := by
  simp only [Store.put]
  split_ifs with d
  · by_cases d1 : k = k'
    · subst d1
      rw [update_self, update_of_ne (by rintro rfl; rw [d.1] at e; cases e), e]
    · rw [update_of_ne d1, e]
  · exact e

theorem Move.stored {T c a} (m : Move X M s T c a s') {k n w} (e : s.store k n = some w) : s'.store k n = some w := by
  cases m with
  | store => exact put_keeps e ..
  | _ => exact e

theorem Move.logged {T c a} (m : Move X M s T c a s') (e : s.store = l.store) : s'.store = Log.store (⟨c, a⟩ :: l) := by
  cases m with
  | store k n v y => show s.store.put k n v y = (Log.store l).put k n v y; rw [e]
  | _ => exact e

/-- The part of the further invariant on records. -/
structure Staged (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  store : s.store = l.store
  las : ∀ rid B, s.records rid = some B → ∀ k n, B.req.prog.needs k n → ∃ z, s.store k n = some (B.las k n, z)
  priv : ∀ rid B, s.records rid = some B → ∃ j a, B.priv j = some a
  stage : ∀ rid B, s.records rid = some B → B.stage = min B.req.prog.span (l.named X rid)
  shown : ∀ rid S a (l₁ l₂ : G.Log), l = l₁ ++ ⟨.inr (.show rid S), a⟩ :: l₂ → l₂.Joined X rid → ∀ B, s.records rid = some B →
    ∀ p ∈ S, B.req.prog.round p ≤ l₂.named X rid + 1 → (B.req.prog.Loose p ∨ ∃ how, B.req.prog.Opens p how) →
      B.req.prog.round p ≤ B.stage + 1 ∧
        ∃ x, a p = B.req.prog.truth (B.hand (s.streams B.req.prog rid)) (B.privs x) (B.run (s.streams B.req.prog rid) x) p

theorem staged_first (t : G.Dg → G.Stream) : Staged X [] (first t) :=
  ⟨rfl, nofun, nofun, nofun, fun _ _ _ l₁ _ e => by cases l₁ <;> cases e⟩

theorem Staged.stage_move (h : Inv X l s) (k : Staged X l s) {T c a} (m : Move X M s T c a s') (f : Fine s c a s') {rid B'}
    (e : s'.records rid = some B') : B'.stage = min B'.req.prog.span (Log.named X rid (⟨c, a⟩ :: l)) := by
  have upd : ∀ {n B B₁}, update s.records n (some B₁) rid = some B' → s.records n = some B → B₁.stage = B.stage → B₁.req = B.req →
      B'.stage = min B'.req.prog.span (l.named X rid) := fun e b k1 k2 => by
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rw [k1, k2]; exact k.stage _ _ b
    · exact k.stage _ _ e
  rw [Log.named]
  cases m with
  | start i x b y n B p f _ hB =>
    rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k)]
    rcases hB with hB | ⟨hB, rfl⟩
    · exact upd e hB rfl rfl
    · rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · rw [named_zero fun j => by obtain ⟨B, b, -⟩ := h.joined j; simp [hB] at b]
        exact (Nat.min_zero _).symm
      · exact k.stage _ _ e
  | name n z B hB j d =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨ne, e⟩
    · obtain ⟨i, b, p⟩ := k.priv _ _ hB
      rw [if_pos ⟨⟨z, rfl⟩, h.joined' hB p j⟩]
      have := k.stage _ _ hB
      show B.stage + 1 = min B.req.prog.span _
      omega
    · rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k; exact ne rfl)]
      exact k.stage _ _ e
  | still c a =>
    have := k.stage _ _ e
    split_ifs with d
    · obtain ⟨⟨z, d1⟩, d2⟩ := d
      cases d1
      obtain ⟨B, b, j⟩ := h.joined d2
      obtain rfl := Option.some.inj (b.symm.trans e)
      have : ¬ B.stage < B.req.prog.span := fun lt => f B b j lt b
      omega
    · exact this
  | enter i n z offset g r B x y u _ _ hB => rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k)]; exact upd e hB rfl rfl
  | spoil n B hB => rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k)]; exact upd e hB rfl rfl
  | pass i n g z got y r k B x _ hB => rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k)]; exact upd e hB rfl rfl
  | _ => rw [if_neg (by rintro ⟨⟨_, k⟩, -⟩; cases k)]; exact k.stage _ _ e

theorem Staged.move (sh : ∀ x y, X.parse x = some y → y.prog.Shape X) (h : Inv X l s) (st : Stood s) (k : Staged X l s) {T c a}
    (m : Move X M s T c a s') (f : Fine s c a s') : Staged X (⟨c, a⟩ :: l) s' where
  store := m.logged k.store
  las rid B' e t n d := by
    rcases m.back h e with ⟨B, b, q⟩ | ⟨-, i, x, b, y, q, rfl⟩
    · obtain ⟨z, w⟩ := k.las _ _ b t n (q.req ▸ d)
      exact ⟨z, q.las ▸ m.stored w⟩
    · obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (q.2.2.2.1 t n d)
      replace e := st _ _ _ _ e
      refine ⟨w.2, m.stored ?_⟩
      simp [fresh, Store.at, e]
  priv rid B' e := by
    rcases m.back h e with ⟨B, b, q⟩ | ⟨-, i, x, b, y, q, rfl⟩
    · obtain ⟨j, a, p⟩ := k.priv _ _ b
      exact ⟨j, a, q.grow _ _ p⟩
    · exact ⟨i, b, update_self ..⟩
  stage _ _ e := k.stage_move h m f e
  shown rid S z l₁ l₂ e j B' b' p hp r o := by
    cases l₁ with
    | nil =>
      cases e
      cases m
      obtain ⟨B, b, jn⟩ := h.joined j
      obtain rfl := Option.some.inj (b.symm.trans b')
      have d := ((sh _ _ (h.each _ _ b).parse).places p).2
      have := k.stage _ _ b
      have r' : B.req.prog.round p ≤ B.stage + 1 := by omega
      exact ⟨r', f B b jn p hp r' o (k.priv _ _ b)⟩
    | cons e₀ l₁ =>
      obtain ⟨-, rfl⟩ := List.cons.inj e
      obtain ⟨B, b, jn⟩ := h.joined (joined_append l₁ (joined_cons _ j))
      rcases m.back h b' with ⟨B₀, b₀, q⟩ | ⟨b₀, -⟩
      · obtain rfl := Option.some.inj (b.symm.trans b₀)
        obtain ⟨r', x, v⟩ := k.shown rid S z l₁ l₂ rfl j B b p hp (q.req ▸ r) (q.req ▸ o)
        refine ⟨q.req ▸ r'.trans (Nat.succ_le_succ q.stage), x, ?_⟩
        rw [m.streams (h.each _ _ b).known, q.truth jn r', v, q.req]
      · simp [b₀] at b

end SeedEngine.Proof.Promise
