import SeedEngine.Proof.Game.MendShowsNotes
/-! The turns of a run in the log, and the terms at sum places. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

theorem turn_mono (e) (rid i n) : (l.turn X rid i n).1 ≤ (Log.turn X rid i n (e :: l)).1 := by
  rw [Log.turn]
  split
  · split_ifs <;> exact le_rfl
  · split_ifs with d
    exacts [d.2.2.1.le.trans zero_le_one, le_rfl]
  · split_ifs
    exacts [Nat.le_succ _, le_rfl]
  · exact le_rfl

theorem enters_cons (e) {rid i n r z o l₂} (h : l.Enters X rid i n r z o l₂) : Log.Enters (e :: l) X rid i n r z o l₂ :=
  let ⟨a, b, l₁, w, v, c⟩ := h
  ⟨a, b, e :: l₁, w, v, by rw [c]; rfl⟩

/-- The private terms in a record. -/
def privsOf (B : G.Record) (j : G.H) : G.Replies := fun p => ((B.terms p j).map Prod.fst).getD 0

/-- The turns in the log are those of the state. -/
structure Turns (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  idle : ∀ i n rid, (s.stand i n = .idle ∨ s.stand i n = .joined rid) → l.turn X rid i n = (0, s.entry i n)
  going : ∀ i n rid r B, s.stand i n = .going rid r → s.records rid = some B → i ∈ B.req.prog.preparers →
    r ≤ B.req.prog.depth + 1 → l.turn X rid i n = (r, s.entry i n)

theorem turns_first (t : G.Dg → G.Stream) : Turns X [] (first t) := ⟨fun _ _ _ _ => rfl, nofun⟩

section
variable {T : Tb G} {c : G.Both} {a : Both.Ans G c}

theorem Move.earlier (h : Inv X l s) (m : Move X M s T c a s') {rid B₀ B'} (b : s.records rid = some B₀)
    (e : s'.records rid = some B') : Keeps B₀ B' := by
  rcases m.back h e with ⟨B, w, q⟩ | ⟨w, -⟩
  · exact Option.some.inj (b.symm.trans w) ▸ q
  · simp [b] at w

theorem Turns.other (h : Inv X l s) (k : Turns X l s) (m : Move X M s T c a s') (n1 : ∀ i n z, c ≠ .inl (.give i n z))
    (n2 : ∀ i n, c ≠ .inr (.go i n)) (n3 : ∀ i n z o, c ≠ .inr (.enter i n z o)) : Turns X (⟨c, a⟩ :: l) s' := by
  have t : ∀ rid i n, Log.turn X rid i n (⟨c, a⟩ :: l) = l.turn X rid i n := fun rid i n => by
    rw [Log.turn]
    split
    · next e => exact absurd e (n1 _ _ _)
    · next e => exact absurd e (n2 _ _)
    · next e => exact absurd e (n3 _ _ _ _)
    · rfl
  have en : s'.entry = s.entry := by
    cases m with
    | give => exact absurd rfl (n1 _ _ _)
    | enter => exact absurd rfl (n3 _ _ _ _)
    | _ => rfl
  refine ⟨fun i n rid d => ?_, fun i n rid r B' d e p w => ?_⟩ <;> rw [t, en] <;>
    rcases m.stands h n3 i n with q | ⟨_, q, v, -⟩ | ⟨_, -, -, q⟩ | q | ⟨_, q⟩
  · exact k.idle i n rid (q ▸ d)
  · exact k.idle i n rid (.inl v)
  · exact absurd q (n2 _ _)
  · simp [q] at d
  · simp [q] at d
  · replace d := q.symm.trans d
    obtain ⟨B, b, -⟩ := h.going _ _ _ _ d
    have := (m.earlier h b e).req
    exact k.going i n rid r B d b (this ▸ p) (this ▸ w)
  · simp [q] at d
  · exact absurd q (n2 _ _)
  · simp [q] at d
  · simp [q] at d

theorem Turns.move (h : Inv X l s) (sg : Staged X l s) (en : Entered l s) (k : Turns X l s) (m : Move X M s T c a s')
    (f : Fine s c a s') : Turns X (⟨c, a⟩ :: l) s' := by
  by_cases n1 : ∃ i n z, c = .inl (.give i n z)
  · obtain ⟨i, n, z, rfl⟩ := n1
    cases m
    have : ∀ {rid j m r}, l.turn X rid j m = (r, s.entry j m) →
        Log.turn X rid j m (⟨.inl (.give i n z), ()⟩ :: l) = (r, put s.entry i n (some z) j m) := fun {rid j m r} e => by
      simp only [Log.turn, e]
      split_ifs with d
      · obtain ⟨rfl, rfl⟩ := d; rw [put_self]
      · rw [put_ne _ _ fun q => d ⟨q.1.symm, q.2.symm⟩]
    exact ⟨fun j m rid d => this (k.idle j m rid d), fun j m rid r B d e p w => this (k.going j m rid r B d e p w)⟩
  by_cases n2 : ∃ i n, c = .inr (.go i n)
  · obtain ⟨i, n, rfl⟩ := n2
    have away : ∀ {rid j m}, ¬ (j = i ∧ m = n) → Log.turn X rid j m (⟨.inr (.go i n), a⟩ :: l) = l.turn X rid j m := fun d => by
      simp only [Log.turn]
      exact if_neg fun q => d ⟨q.1.symm, q.2.1.symm⟩
    cases m with
    | go _ _ g B h1 h2 h3 =>
      refine ⟨fun j m rid d => ?_, fun j m rid r B' d e p w => ?_⟩ <;>
        rcases put_cases s.stand i n (.going g 1) j m with ⟨rfl, rfl, q⟩ | ⟨ne, q⟩
      · simp [q] at d
      · rw [away ne]; exact k.idle j m rid (q ▸ d)
      · cases q.symm.trans d
        obtain ⟨_, _, pr⟩ := sg.priv _ _ h2
        simp only [Log.turn, k.idle j m g (.inr h1)]
        exact if_pos ⟨trivial, trivial, trivial, h.back _ _ _ (.inl h1), h.joined' h2 pr h3⟩
      · rw [away ne]; exact k.going j m rid r B' (q ▸ d) e p w
    | still =>
      refine ⟨fun j m rid d => ?_, fun j m rid r B d e p w => ?_⟩
      · simp only [Log.turn, k.idle j m rid d]
        refine if_neg ?_
        rintro ⟨rfl, rfl, -, ⟨x, b, st⟩, jn⟩
        rcases d with d | d
        · obtain ⟨_, -, -, -, bl⟩ := h.run _ _ _ _ _ st
          rw [d] at bl; exact bl
        · obtain ⟨B, b, jn⟩ := h.joined jn
          exact f rid B d b jn d
      · have := (en.ahead j m rid r B d e).1
        simp only [Log.turn, k.going j m rid r B d e p w]
        exact if_neg fun q => by omega
  by_cases n3 : ∃ i n z o, c = .inr (.enter i n z o)
  · obtain ⟨i, n, z, o, rfl⟩ := n3
    have away : ∀ {rid j m}, ¬ (j = i ∧ m = n) → Log.turn X rid j m (⟨.inr (.enter i n z o), a⟩ :: l) = l.turn X rid j m := fun d => by
      simp only [Log.turn]
      exact if_neg fun q => d ⟨q.1.symm, q.2.1.symm⟩
    have mv := m
    cases m with
    | enter _ _ _ _ g r B x y u h1 h2 h3 h4 h5 h6 h7 =>
      refine ⟨fun j m rid d => ?_, fun j m rid r' B' d e p w => ?_⟩ <;>
        rcases put_cases s.stand i n (.going g (r + 1)) j m with ⟨rfl, rfl, q⟩ | ⟨ne, q⟩
      · simp [q] at d
      · rw [away ne]
        exact (k.idle j m rid (q ▸ d)).trans (by simp only [put_ne _ _ ne])
      · cases q.symm.trans d
        have := (en.ahead _ _ _ _ _ h1 h3).1
        have := sg.stage _ _ h3
        simp only [Log.turn, k.going j m g r B h1 h3 h5 h6, put_self]
        exact if_pos ⟨trivial, trivial, by omega, h2, by omega⟩
      · replace d := q.symm.trans d
        obtain ⟨B₀, b, -⟩ := h.going _ _ _ _ d
        have := (mv.earlier h b e).req
        rw [away ne]
        exact (k.going j m rid r' B₀ d b (this ▸ p) (this ▸ w)).trans (by simp only [put_ne _ _ ne])
    | still =>
      refine ⟨fun j m rid d => ?_, fun j m rid r B d e p w => ?_⟩
      · simp only [Log.turn, k.idle j m rid d]
        exact if_neg fun q => q.2.2.1 rfl
      · simp only [Log.turn, k.going j m rid r B d e p w]
        refine if_neg ?_
        rintro ⟨rfl, rfl, -, q, q'⟩
        obtain ⟨v, q⟩ := Option.isSome_iff_exists.1 q
        obtain ⟨_, b, st⟩ := h.back _ _ _ (.inr ⟨r, d⟩)
        obtain ⟨B₀, b₀, -, pr, -⟩ := h.run _ _ _ _ _ st
        obtain rfl := Option.some.inj (b₀.symm.trans e)
        have := sg.stage _ _ e
        have : B₀.req.prog.depth ≤ B₀.req.prog.span := Nat.le_add_right _ _
        exact (f.2 rid r B₀ b v d q e pr p w (by omega)).1 d
  simp only [not_exists] at n1 n2 n3
  exact k.other h m n1 n2 n3
end

/-- The term of an honest sender. -/
def Termed (X : G.Profile) (l : G.Log) (t : G.Sets → G.Stream) (rid : G.Dg) (B : G.Record) (p : G.Place) (j : G.H) : Prop :=
  let P := B.req.prog
  ∃ e, B.given j (P.round p) = some e ∧ ∀ n x a, l.Started j n x a rid →
    (∀ S b w cut k, P.role p = .sum S b w cut k → cut (padsOf B j p) = l.entered j n p) ∧
    ∃ z offset l₂, l.Enters X rid j n (P.round p) z offset l₂ ∧
      privsOf B j p = P.privately j (P.own j (B.hand t) a) e (z (P.early j (Program.held j t))) p

/-- The sum of the terms of all honest senders. -/
def Added (X : G.Profile) (l : G.Log) (t : G.Sets → G.Stream) (rid : G.Dg) (B : G.Record) (p : G.Place) (S : Finset G.H) : Prop :=
  let P := B.req.prog
  P.round p ≤ B.stage + 1 ∧ B.Joined ∧ ∃ j ∈ S \ G.corrupt, ∃ n x a z offset l₂, l.Started j n x a rid ∧
    l.Enters X rid j n (P.round p) z offset l₂ ∧
    (∀ i ∈ (S \ G.corrupt).erase j, ∀ m x a, l.Started i m x a rid → P.round p < (l₂.turn X rid i m).1) ∧
    ∃ x₀, ∑ i ∈ S \ G.corrupt, padsOf B i p = ∑ i ∈ S \ G.corrupt, privsOf B i p + P.summed (B.hand t) (B.run t x₀) p + offset p

/-- The part of the further invariant on terms. -/
structure Summed (X : G.Profile) (l : G.Log) (s : G.Func) : Prop where
  past : ∀ i n x a rid B r, l.Started i n x a rid → s.records rid = some B → (B.given i r).isSome → r < (l.turn X rid i n).1
  all : ∀ rid B, s.records rid = some B → ∀ p j, Sends B.req.prog p j → (B.given j (B.req.prog.round p)).isSome → (B.terms p j).isSome
  term : ∀ rid B, s.records rid = some B → ∀ p j, (B.terms p j).isSome → Termed X l (s.streams B.req.prog rid) rid B p j
  sum : ∀ rid B, s.records rid = some B → ∀ p S b w cut k, B.req.prog.role p = .sum S b w cut k → (S \ G.corrupt).Nonempty →
    (∀ j ∈ S \ G.corrupt, (B.terms p j).isSome) → Added X l (s.streams B.req.prog rid) rid B p S

theorem summed_first (t : G.Dg → G.Stream) : Summed X [] (first t) := ⟨nofun, nofun, nofun, nofun⟩

section
variable {T : Tb G} {c : G.Both} {a : Both.Ans G c}

theorem Move.old (h : Inv X l s) (m : Move X M s T c a s') {i n x b rid B r} (k : Log.Started (⟨c, a⟩ :: l) i n x b rid)
    (w : s.records rid = some B) (g : (B.given i r).isSome) : l.Started i n x b rid :=
  (m.started k).resolve_right fun d => by simp [h.ungiven w (d B w)] at g

theorem Termed.move (h : Inv X l s) (m : Move X M s T c a s') {rid B B' p j} (w : s.records rid = some B) (q : Keeps B B')
    (g : B'.given j (B.req.prog.round p) = B.given j (B.req.prog.round p)) (t : B'.terms p j = B.terms p j)
    (en : ∀ n x b, l.Started j n x b rid → Log.entered j n (⟨c, a⟩ :: l) p = l.entered j n p)
    (k : Termed X l (s.streams B.req.prog rid) rid B p j) : Termed X (⟨c, a⟩ :: l) (s'.streams B'.req.prog rid) rid B' p j := by
  obtain ⟨e, k1, k2⟩ := k
  simp only [Termed, q.req, q.hand, g, padsOf, privsOf, t, m.streams (h.each _ _ w).known]
  refine ⟨e, k1, fun n x b st => ?_⟩
  replace st := m.old h st w (r := B.req.prog.round p) (by simp [k1])
  obtain ⟨k3, z, o, l₂, k4, k5⟩ := k2 n x b st
  exact ⟨en n x b st ▸ k3, z, o, l₂, enters_cons _ k4, k5⟩

theorem Added.move (h : Inv X l s) (en : Entered l s) (m : Move X M s T c a s') {rid B B' p S} (w : s.records rid = some B)
    (q : Keeps B B') (t : B'.terms p = B.terms p) (all : ∀ j ∈ S \ G.corrupt, (B.terms p j).isSome)
    (k : Added X l (s.streams B.req.prog rid) rid B p S) : Added X (⟨c, a⟩ :: l) (s'.streams B'.req.prog rid) rid B' p S := by
  obtain ⟨k1, k2, j, hj, n, x, b, z, o, l₂, k3, k4, k5, x₀, k6⟩ := k
  have sm := q.summed k2 k1 (s.streams B.req.prog rid) x₀
  rw [show s'.streams B'.req.prog rid = s.streams B.req.prog rid by rw [q.req, m.streams (h.each _ _ w).known]]
  simp only [Added, padsOf, privsOf, t]
  refine ⟨q.req ▸ k1.trans (Nat.succ_le_succ q.stage), by unfold Record.Joined; rw [q.req, q.priv k2]; exact k2, j, hj, n, x, b, z, o, l₂,
    List.mem_cons_of_mem _ k3, q.req ▸ enters_cons _ k4, fun i hi m' x' b' st => ?_, x₀, sm ▸ k6⟩
  exact q.req ▸ k5 i hi m' x' b' (m.old h st w (en.termed _ _ w p i (all i (mem_of_mem_erase hi))).2)

theorem Summed.other (h : Inv X l s) (en : Entered l s) (k : Summed X l s) (m : Move X M s T c a s')
    (kept : ∀ rid B', s'.records rid = some B' → (∃ B, s.records rid = some B ∧ B'.given = B.given ∧ B'.terms = B.terms) ∨
      (∀ j k, B'.given j k = none) ∧ ∀ p j, B'.terms p j = none)
    (ent : ∀ i n, Log.entered i n (⟨c, a⟩ :: l) = l.entered i n) : Summed X (⟨c, a⟩ :: l) s' where
  past i n x b rid B' r st e g := by
    rcases kept _ _ e with ⟨B, w, g₁, -⟩ | ⟨g₁, -⟩
    · rw [g₁] at g
      exact (k.past i n x b rid B r (m.old h st w g) w g).trans_le (turn_mono ..)
    · simp [g₁] at g
  all rid B' e p j d g := by
    rcases kept _ _ e with ⟨B, w, g₁, g₂⟩ | ⟨g₁, -⟩
    · rw [(m.earlier h w e).req] at d g
      rw [g₂]; exact k.all _ _ w p j d (g₁ ▸ g)
    · simp [g₁] at g
  term rid B' e p j d := by
    rcases kept _ _ e with ⟨B, w, g₁, g₂⟩ | ⟨-, g₂⟩
    · exact (k.term _ _ w p j (g₂ ▸ d)).move h m w (m.earlier h w e) (by rw [g₁]) (by rw [g₂]) fun n _ _ _ => by rw [ent]
    · simp [g₂] at d
  sum rid B' e p S b w' cut z r ne all := by
    rcases kept _ _ e with ⟨B, w, -, g₂⟩ | ⟨-, g₂⟩
    · rw [g₂] at all
      exact (k.sum _ _ w p S b w' cut z ((m.earlier h w e).req ▸ r) ne all).move h en m w (m.earlier h w e) (by rw [g₂]) all
    · obtain ⟨j, hj⟩ := ne
      simpa [g₂] using all j hj
end

theorem Summed.enter (T : Tb G) (h : Inv X l s) (sg : Staged X l s) (en : Entered l s) (tn : Turns X l s) (k : Summed X l s)
    {i n z offset rid r B x f u} (h1 : s.stand i n = .going rid r) (h2 : s.entry i n = some f) (h3 : s.records rid = some B)
    (h4 : B.priv i = some x) (h5 : i ∈ B.req.prog.preparers) (h6 : r ≤ B.req.prog.depth + 1) (h7 : r ≤ B.stage + 1) {o}
    (ho : o = B.enter (s.streams B.req.prog rid) x i r (B.extend i r z)
      (f (B.req.prog.early i (Program.held i (s.streams B.req.prog rid)))) offset u)
    (m : Move X M s T (.inr (.enter i n z offset)) o.1 s') (rc : s'.records = update s.records rid (some o.2)) :
    Summed X (⟨.inr (.enter i n z offset), o.1⟩ :: l) s' := by
  have self : Log.entered i n (⟨.inr (.enter i n z offset), o.1⟩ :: l) = o.1 + l.entered i n := by simp [Log.entered]
  have away : ∀ {j m}, ¬ (j = i ∧ m = n) → Log.entered j m (⟨.inr (.enter i n z offset), o.1⟩ :: l) = l.entered j m := fun d => by
    rw [Log.entered, if_neg fun q => d ⟨q.1.symm, q.2.symm⟩, zero_add]
  have giv : o.2.given = put B.given i r (some (B.extend i r z)) := ho ▸ rfl
  have req : o.2.req = B.req := ho ▸ rfl
  have trm := fun p j => enter_terms (B := B) (i := i) (r := r) (s.streams B.req.prog rid) x (B.extend i r z)
    (f (B.req.prog.early i (Program.held i (s.streams B.req.prog rid)))) offset u p j
  rw [← ho] at trm
  obtain ⟨a1, a2, a3⟩ := en.ahead _ _ _ _ _ h1 h3
  obtain ⟨x₀, b₀, st⟩ := h.back i n rid (.inr ⟨r, h1⟩)
  obtain rfl : b₀ = x := by
    obtain ⟨B₀, e₀, -, e₁, -⟩ := h.run _ _ _ _ _ st
    obtain rfl := Option.some.inj (e₀.symm.trans h3)
    exact Option.some.inj (e₁.symm.trans h4)
  have tr := h2 ▸ tn.going _ _ _ _ _ h1 h3 h5 h6
  have nm : r ≤ l.named X rid + 1 := by have := sg.stage _ _ h3; omega
  have ents : Log.Enters (⟨.inr (.enter i n z offset), o.1⟩ :: l) X rid i n r f offset l := ⟨tr, nm, [], z, o.1, rfl⟩
  have keeps : Keeps B o.2 := m.earlier h h3 (by rw [rc, update_self])
  have str : s'.streams = s.streams := m.streams (h.each _ _ h3).known
  have old : ∀ {j m x b g}, Log.Started (⟨.inr (.enter i n z offset), o.1⟩ :: l) j m x b g → l.Started j m x b g := fun d =>
    (List.mem_cons.1 d).resolve_left nofun
  have other : ∀ {g j m x b}, g ≠ rid → l.Started j m x b g → ¬ (j = i ∧ m = n) := fun ne d => by
    rintro ⟨rfl, rfl⟩
    obtain ⟨_, -, -, -, bl⟩ := h.run _ _ _ _ _ d
    rw [h1] at bl
    exact ne (Eq.symm bl)
  refine ⟨fun j m' x' b g B' r' d e q => ?_, fun g B' e p j d q => ?_, fun g B' e p j d => ?_, fun g B' e p S b w cut y c ne all => ?_⟩ <;>
    rw [rc] at e <;> rcases update_cases e with ⟨rfl, rfl⟩ | ⟨ne', e⟩
  · rw [giv] at q
    rcases put_cases B.given i r (some (B.extend i r z)) j r' with ⟨rfl, rfl, -⟩ | ⟨-, c⟩
    · obtain rfl := h.once _ _ _ _ _ _ _ _ (old d) st
      simp only [Log.turn, tr]
      rw [if_pos ⟨trivial, trivial, by omega, rfl, nm⟩]
      exact Nat.lt_succ_self _
    · exact (k.past j m' x' b g B r' (old d) h3 (c ▸ q)).trans_le (turn_mono ..)
  · exact (k.past j m' x' b g B' r' (old d) e q).trans_le (turn_mono ..)
  · rw [req] at d q
    rw [trm]
    split_ifs with c
    · rfl
    · refine k.all _ _ h3 p j d ?_
      rwa [giv, put_ne _ _ fun w => c ⟨w.1, w.2, w.1 ▸ d⟩] at q
  · exact k.all _ _ e p j d q
  · by_cases c : j = i ∧ B.req.prog.round p = r ∧ Sends B.req.prog p i
    · have t := (trm p j).trans (if_pos c)
      obtain ⟨rfl, pr, sd⟩ := c
      simp only [Termed, req, keeps.hand, giv, pr, put_self, padsOf, privsOf, t, str, Option.map_some, Option.getD_some]
      refine ⟨_, rfl, fun m' x' b d => ?_⟩
      obtain rfl := h.once _ _ _ _ _ _ _ _ (old d) st
      obtain rfl : b = b₀ := by
        obtain ⟨B₀, e₀, -, e₁, -⟩ := h.run _ _ _ _ _ (old d)
        obtain rfl := Option.some.inj (e₀.symm.trans h3)
        exact Option.some.inj (e₁.symm.trans h4)
      refine ⟨fun S b' w cut y g => ?_, f, offset, l, ents, rfl⟩
      obtain ⟨_, _, _, _, _, g', mem⟩ := sd
      cases g.symm.trans g'
      rw [self, Pi.add_apply, a2 p pr.ge, add_zero, ho]
      exact enter_sum _ _ _ _ _ _ g pr mem
    · have t := (trm p j).trans (if_neg c)
      have ne : ¬ (j = i ∧ B.req.prog.round p = r) := fun w => c ⟨w.1, w.2, w.1 ▸ (en.termed _ _ h3 p j (t ▸ d)).1⟩
      refine (k.term _ _ h3 p j (t ▸ d)).move h m h3 keeps (by rw [giv, put_ne _ _ ne]) t fun m' x' b d => ?_
      by_cases ji : j = i
      · subst ji
        obtain rfl := h.once _ _ _ _ _ _ _ _ d st
        rw [self, Pi.add_apply, ho, enter_zero _ _ _ _ _ _ fun w => ne ⟨rfl, w⟩, zero_add]
      · rw [away fun w => ji w.1]
  · exact (k.term _ _ e p j d).move h m e (.refl _) rfl rfl fun m' x' b d => by rw [away (other ne' d)]
  · rw [req] at c
    by_cases w' : B.req.prog.round p = r ∧ Sends B.req.prog p i
    · obtain ⟨pr, sd⟩ := w'
      have mem : i ∈ S := by obtain ⟨_, _, _, _, _, g', mem⟩ := sd; cases c.symm.trans g'; exact mem
      have hi : i ∈ S \ G.corrupt := mem_sdiff.2 ⟨mem, ((h.each _ _ h3).priv _ _ h4).1⟩
      have rest : ∀ j ∈ (S \ G.corrupt).erase i, o.2.terms p j = B.terms p j := fun j hj =>
        (trm p j).trans (if_neg fun w => ne_of_mem_erase hj w.1)
      have full : ∀ j ∈ (S \ G.corrupt).erase i, (B.terms p j).isSome := fun j hj => rest j hj ▸ all j (mem_of_mem_erase hj)
      obtain ⟨B₀, e₀, jn⟩ := h.going _ _ _ _ h1
      obtain rfl := Option.some.inj (e₀.symm.trans h3)
      refine ⟨by rw [req, pr]; exact h7.trans (Nat.succ_le_succ keeps.stage),
        by unfold Record.Joined; rw [req, keeps.priv jn]; exact jn, i, hi, n, x₀, b₀, f, offset, l, List.mem_cons_of_mem _ st,
        by rw [req, pr]; exact ents, fun j hj m' x' b' d => ?_, b₀, ?_⟩
      · rw [req]
        exact k.past j m' x' b' g B₀ _ (old d) h3 (en.termed _ _ h3 p j (full j hj)).2
      · rw [str, keeps.summed jn (pr ▸ h7), req, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi]
        have t := (trm p i).trans (if_pos ⟨rfl, pr, sd⟩)
        have sd' : B₀.req.prog.senders (.prog p) = S := by simp only [Program.senders, c]
        have e₁ : ∑ j ∈ (S \ G.corrupt).erase i, ((B₀.terms p j).map fun y => y.1 - y.2).getD 0 =
            ∑ j ∈ (S \ G.corrupt).erase i, privsOf o.2 j p - ∑ j ∈ (S \ G.corrupt).erase i, padsOf o.2 j p := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j hj => ?_
          rw [privsOf, padsOf, rest j hj]
          cases B₀.terms p j <;> simp
        simp only [padsOf, privsOf, t, Option.map_some, Option.getD_some, padded, c, Record.shownTerms, sd', pr, mem, and_self, if_true,
          if_pos full] at e₁ ⊢
        rw [e₁]
        abel
    · have t : o.2.terms p = B.terms p := funext fun j => (trm p j).trans (if_neg fun w => w' w.2)
      rw [t] at all
      exact (k.sum _ _ h3 p S b w cut y c ne all).move h en m h3 keeps t all
  · exact (k.sum _ _ e p S b w cut y c ne all).move h en m e (.refl _) rfl all

theorem Summed.move (h : Inv X l s) (sg : Staged X l s) (en : Entered l s) (tn : Turns X l s) (k : Summed X l s) {T c a}
    (m : Move X M s T c a s') (f : Fine s c a s') : Summed X (⟨c, a⟩ :: l) s' := by
  by_cases ne : ∀ i n z o, c ≠ .inr (.enter i n z o)
  · refine k.other h en m (fun rid B' e => ?_) (entered_cons ne)
    rcases m.kept ne e with ⟨B, w, -, -, g₁, -, g₂⟩ | ⟨-, g⟩
    exacts [.inl ⟨B, w, g₁, g₂⟩, .inr g]
  simp only [not_forall, not_not] at ne
  obtain ⟨i, n, z, o, rfl⟩ := ne
  have mv := m
  cases m with
  | enter _ _ _ _ rid r B x y u h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨g, h2⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨-, u', e₁, e₂⟩ := f.2 rid r B x g h1 h2 h3 h4 h5 h6 h7
    exact k.enter T h sg en tn h1 h2 h3 h4 h5 h6 h7 (Prod.ext e₁ (by simpa using e₂)) mv rfl
  | still =>
    obtain rfl : a = 0 := f.1 rfl
    exact k.other h en mv (fun rid B e => .inl ⟨B, e, rfl, rfl⟩) fun j m => by simp [Log.entered]

end SeedEngine.Proof.Promise
