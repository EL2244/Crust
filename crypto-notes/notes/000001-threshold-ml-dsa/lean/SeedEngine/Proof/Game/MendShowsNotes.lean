import SeedEngine.Proof.Game.MendShows
/-! What a party shows as it enters, and the notes that stand at a pass. -/
noncomputable section
namespace SeedEngine.Proof.Promise
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {l : G.Log} {s s' : G.Func}

section Enter
variable (B : G.Record) (t : G.Sets → G.Stream) (x : G.Priv) (i : G.H) (r : ℕ) (e : G.Replies) (y : G.Entry) (offset u : G.Replies)

/-- The padded terms of a party that enters. -/
def padded : G.Replies := fun p =>
  match B.req.prog.role p with
  | .sum .. => B.shownTerms t x i r (B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y) offset u p
  | _ => 0

variable {B r i}

theorem enter_zero {p} (k : B.req.prog.round p ≠ r) : (B.enter t x i r e y offset u).1 p = 0 := by
  simp only [Record.enter, k, false_and, if_false]
  split <;> rfl

theorem enter_round {p} (k : B.req.prog.round p ≠ r) : (B.enter t x i r e y offset u).2.own p = B.own p := by
  simp only [Record.enter, k, if_false, Option.none_or]

theorem enter_other {p j value} (k : B.req.prog.role p = .note j value) (ne : j ≠ i) :
    (B.enter t x i r e y offset u).2.own p = B.own p := by
  simp only [Record.enter, k, ne, if_false, ite_self, Option.none_or]

theorem enter_note {p value} (k : B.req.prog.role p = .note i value) (d : B.req.prog.round p = r) :
    (B.enter t x i r e y offset u).2.own p = some ((B.enter t x i r e y offset u).1 p) ∧
    (B.enter t x i r e y offset u).1 p =
      value (B.req.prog.own i (B.hand t) x) (B.req.prog.pub (B.req.prog.before r e)) (padded B t x i r e y offset u) := by
  simp only [Record.enter, k, d, if_true, Option.some_or, Option.getD_some, true_and]
  rfl

theorem enter_sum {p S b w cut c} (k : B.req.prog.role p = .sum S b w cut c) (d : B.req.prog.round p = r) (m : i ∈ S) :
    cut (padded B t x i r e y offset u p) = (B.enter t x i r e y offset u).1 p := by
  simp only [Record.enter, padded, k, d, m, and_self, if_true]

theorem padded_ne {p} (k : padded B t x i r e y offset u p ≠ 0) :
    B.req.prog.round p = r ∧ ∃ S b w c k, B.req.prog.role p = .sum S b w c k ∧ i ∈ S := by
  unfold padded at k
  split at k
  · next S b w c z g =>
    by_cases d : B.req.prog.round p = r ∧ i ∈ B.req.prog.senders (.prog p)
    · exact ⟨d.1, S, b, w, c, z, g, by simpa only [Program.senders, g] using d.2⟩
    · exact absurd (if_neg d) k
  · exact absurd rfl k

/-- The party sends a term at this sum place. -/
def Sends (P : G.Program) (p : G.Place) (j : G.H) : Prop := ∃ S b w c k, P.role p = .sum S b w c k ∧ j ∈ S

theorem enter_terms (p j) : (B.enter t x i r e y offset u).2.terms p j =
    if j = i ∧ B.req.prog.round p = r ∧ Sends B.req.prog p i then
      some (B.req.prog.privately i (B.req.prog.own i (B.hand t) x) e y p, padded B t x i r e y offset u p) else B.terms p j := by
  by_cases h : ∃ S b w c k, B.req.prog.role p = .sum S b w c k
  · obtain ⟨S, b, w, c, k, g⟩ := h
    have m : Sends B.req.prog p i ↔ i ∈ S :=
      ⟨fun ⟨_, _, _, _, _, g', m⟩ => by cases g.symm.trans g'; exact m, fun m => ⟨S, b, w, c, k, g, m⟩⟩
    simp only [Record.enter, padded, g, m]
    by_cases d : B.req.prog.round p = r ∧ i ∈ S
    · by_cases ji : j = i
      · subst ji; simp only [d, and_self, if_true, update_self]
      · simp only [d, and_self, if_true, update_of_ne ji, ji, false_and, if_false]
    · simp only [d, if_false, and_false]
  · rw [if_neg fun ⟨_, _, S, b, w, c, k, g, _⟩ => h ⟨S, b, w, c, k, g⟩]
    simp only [Record.enter]
    split
    · next g => exact absurd ⟨_, _, _, _, _, g⟩ h
    · rfl
end Enter

/-- The padded terms in a record. -/
def padsOf (B : G.Record) (j : G.H) : G.Replies := fun p => ((B.terms p j).map Prod.snd).getD 0

/-- The notes of the run `n` of `i`, in the rounds that it has entered. -/
def Noted (l : G.Log) (t : G.Sets → G.Stream) (B : G.Record) (i : G.H) (n : ℕ) (a : G.Priv) : Prop :=
  let P := B.req.prog
  ∀ p value e, P.role p = .note i value → B.given i (P.round p) = some e → B.own p = some (l.entered i n p) ∧
    l.entered i n p = value (P.own i (B.hand t) a) (P.pub (P.before (P.round p) e))
      fun p' => if P.round p' = P.round p then padsOf B i p' else 0

/-- What held of notes and given values at the first pass. -/
def Held (B : G.Record) (t : G.Sets → G.Stream) : Prop :=
  let P := B.req.prog
  ∃ j a, B.priv j = some a ∧ (∀ p v, B.own p = some v → B.run t a p = v) ∧
    ∀ j ∈ P.preparers, j ∉ G.corrupt → ∀ r, 1 ≤ r → r ≤ P.depth + 1 →
      ∃ e', B.given j r = some e' ∧ P.pub (P.before r e') = P.pub (P.before r (B.run t a))

/-- The part of the further invariant on entering. -/
structure Entered (l : G.Log) (s : G.Func) : Prop where
  idle : ∀ i n, (s.stand i n = .idle ∨ ∃ rid, s.stand i n = .joined rid) → l.entered i n = 0
  unseen : ∀ i n rid B, s.stand i n = .joined rid → s.records rid = some B → ∀ k, B.given i k = none
  ahead : ∀ i n rid r B, s.stand i n = .going rid r → s.records rid = some B →
    1 ≤ r ∧ (∀ p, r ≤ B.req.prog.round p → l.entered i n p = 0) ∧ ∀ k, r ≤ k → B.given i k = none
  noted : ∀ i n x a rid B, l.Started i n x a rid → s.records rid = some B → Noted l (s.streams B.req.prog rid) B i n a
  held : ∀ rid B, s.records rid = some B → B.first.isSome → Held B (s.streams B.req.prog rid)
  termed : ∀ rid B, s.records rid = some B → ∀ p j, (B.terms p j).isSome → Sends B.req.prog p j ∧ (B.given j (B.req.prog.round p)).isSome

theorem entered_first (t : G.Dg → G.Stream) : Entered [] (first t) := ⟨fun _ _ _ => rfl, nofun, nofun, nofun, nofun, nofun⟩

theorem Inv.ungiven (h : Inv X l s) {rid B i} (b : s.records rid = some B) (p : B.priv i = none) (k) : B.given i k = none := by
  cases e : B.given i k with
  | none => rfl
  | some w => have := (h.each _ _ b).given _ _ _ e; simp [p] at this

theorem Entered.held_move (h : Inv X l s) (k : Entered l s) {T c a} (m : Move X M s T c a s') {rid B'}
    (e : s'.records rid = some B') (f : B'.first.isSome) : Held B' (s'.streams B'.req.prog rid) := by
  have old : s.records rid = some B' → Held B' (s'.streams B'.req.prog rid) := fun b => by
    rw [m.streams (h.each _ _ b).known]; exact k.held _ _ b f
  have sound : ∀ {n B}, s.records n = some B → B.first.isSome → Sound (strip B) (s.streams B.req.prog n) := fun b f =>
    let ⟨w, f⟩ := Option.isSome_iff_exists.1 f
    ((h.each _ _ b).first w.1 w.2 f).2
  cases m with
  | start i x b y n B p q _ hB bx bp =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rcases hB with hB | ⟨-, rfl⟩
      · exact (h.starts p q hB bx bp (sound hB f).1).elim
      · cases f
    · exact old e
  | name n z B hB _ d =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [absurd (sound hB f).2.1 (not_le.2 d), old e]
  | enter i n z offset g r B x y u h1 _ hB h4 h5 h6 =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · obtain ⟨_, _, -, -, q⟩ := k.held _ _ hB f
      obtain ⟨a1, -, a2⟩ := k.ahead _ _ _ _ _ h1 hB
      obtain ⟨w, q, -⟩ := q i h5 ((h.each _ _ hB).priv _ _ h4).1 r a1 h6
      simp [a2 r le_rfl] at q
    · exact old e
  | spoil n B hB _ _ d =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · simp [d] at f
    · exact old e
  | pass i n g z got y r k B x _ hB p al =>
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    exacts [⟨i, x, p, al.2.2.2.2.1, al.2.2.2.1⟩, old e]
  | _ => exact old e

section Other
variable {T : Tb G} {c : G.Both} {a : Both.Ans G c}

theorem entered_cons (ne : ∀ i n z o, c ≠ .inr (.enter i n z o)) (i n) : Log.entered i n (⟨c, a⟩ :: l) = l.entered i n := by
  rcases c with c | c
  · rfl
  · cases c with
    | enter => exact absurd rfl (ne _ _ _ _)
    | _ => rfl

theorem Move.kept (m : Move X M s T c a s') (ne : ∀ i n z o, c ≠ .inr (.enter i n z o)) {rid B'} (e : s'.records rid = some B') :
    (∃ B, s.records rid = some B ∧ B'.req = B.req ∧ (∀ t, B'.hand t = B.hand t) ∧ B'.given = B.given ∧ B'.own = B.own ∧ B'.terms = B.terms) ∨
      s.records rid = none ∧ (∀ j k, B'.given j k = none) ∧ ∀ p j, B'.terms p j = none := by
  have upd : ∀ {n B B₁}, update s.records n (some B₁) rid = some B' → s.records n = some B → B₁.req = B.req →
      (∀ t, B₁.hand t = B.hand t) → B₁.given = B.given → B₁.own = B.own → B₁.terms = B.terms →
      ∃ B, s.records rid = some B ∧ B'.req = B.req ∧ (∀ t, B'.hand t = B.hand t) ∧ B'.given = B.given ∧ B'.own = B.own ∧ B'.terms = B.terms :=
    fun e b k1 k2 k3 k4 k5 => by
      rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      exacts [⟨_, b, k1, k2, k3, k4, k5⟩, ⟨_, e, rfl, fun _ => rfl, rfl, rfl, rfl⟩]
  cases m with
  | start i x b y n B p f _ hB =>
    rcases hB with hB | ⟨hB, rfl⟩
    · exact .inl (upd e hB rfl (fun _ => rfl) rfl rfl rfl)
    · rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      exacts [.inr ⟨hB, fun _ _ => rfl, fun _ _ => rfl⟩, .inl ⟨_, e, rfl, fun _ => rfl, rfl, rfl, rfl⟩]
  | name n z B hB => exact .inl (upd e hB rfl (fun _ => rfl) rfl rfl rfl)
  | enter => exact absurd rfl (ne _ _ _ _)
  | spoil n B hB => exact .inl (upd e hB rfl (fun _ => rfl) rfl rfl rfl)
  | pass i n g z got y r k B x _ hB => exact .inl (upd e hB rfl (fun _ => rfl) rfl rfl rfl)
  | _ => exact .inl ⟨_, e, rfl, fun _ => rfl, rfl, rfl, rfl⟩

theorem Move.stands (h : Inv X l s) (m : Move X M s T c a s') (ne : ∀ i n z o, c ≠ .inr (.enter i n z o)) (j k) :
    s'.stand j k = s.stand j k ∨
      (∃ rid, s'.stand j k = .joined rid ∧ s.stand j k = .idle ∧ ∀ B, s.records rid = some B → B.priv j = none) ∨
      (∃ rid, s'.stand j k = .going rid 1 ∧ s.stand j k = .joined rid ∧ c = .inr (.go j k)) ∨ s'.stand j k = .over ∨ ∃ out, s'.stand j k = .passed out := by
  cases m with
  | start i x b y n B p f _ hB bx bp =>
    rcases put_cases s.stand i (s.count i) (.joined n) j k with ⟨rfl, rfl, d⟩ | ⟨-, d⟩
    · refine .inr (.inl ⟨n, d, ?_, fun B₀ b₀ => ?_⟩)
      · by_contra q
        rcases h.used _ _ q with q | q
        · exact lt_irrefl _ q
        · simp [f.2.1] at q
      · rcases hB with hB | ⟨hB, -⟩
        · exact Option.some.inj (hB.symm.trans b₀) ▸ bp
        · simp [hB] at b₀
    · exact .inl d
  | go i n rid B h1 =>
    rcases put_cases s.stand i n (.going rid 1) j k with ⟨rfl, rfl, d⟩ | ⟨-, d⟩
    exacts [.inr (.inr (.inl ⟨rid, d, h1, rfl⟩)), .inl d]
  | enter => exact absurd rfl (ne _ _ _ _)
  | pass i n =>
    by_cases d : j = i ∧ k = n
    · obtain ⟨rfl, rfl⟩ := d
      exact .inr (.inr (.inr (.inr ⟨_, put_self ..⟩)))
    · exact .inl (put_ne _ _ d)
  | fail i n =>
    rcases put_cases s.stand i n .over j k with ⟨rfl, rfl, d⟩ | ⟨-, d⟩
    exacts [.inr (.inr (.inr (.inl d))), .inl d]
  | _ => exact .inl rfl

theorem Move.started (m : Move X M s T c a s') {i n x b rid} (k : Log.Started (⟨c, a⟩ :: l) i n x b rid) :
    l.Started i n x b rid ∨ ∀ B, s.records rid = some B → B.priv i = none := by
  refine (List.mem_cons.1 k).symm.imp_right fun k B₀ b₀ => ?_
  cases m with
  | start j x b y n B p f _ hB bx bp =>
    cases k
    rcases hB with hB | ⟨hB, -⟩
    · exact Option.some.inj (hB.symm.trans b₀) ▸ bp
    · simp [hB] at b₀
  | _ => cases k

theorem Entered.other (h : Inv X l s) (k : Entered l s) (m : Move X M s T c a s') (ne : ∀ i n z o, c ≠ .inr (.enter i n z o)) :
    Entered (⟨c, a⟩ :: l) s' where
  idle i n d := by
    rw [entered_cons ne]
    rcases m.stands h ne i n with q | ⟨_, -, q, -⟩ | ⟨_, q, -⟩ | q | ⟨_, q⟩
    · exact k.idle i n (q ▸ d)
    · exact k.idle i n (.inl q)
    all_goals simp [q] at d
  unseen i n rid B' d e r := by
    rcases m.kept ne e with ⟨B, b, -, -, g, -⟩ | ⟨-, g, -⟩
    · rw [g]
      rcases m.stands h ne i n with q | ⟨_, q, -, w⟩ | ⟨_, q, -⟩ | q | ⟨_, q⟩
      · exact k.unseen i n rid B (q ▸ d) b r
      · cases q.symm.trans d
        exact h.ungiven b (w B b) r
      all_goals simp [q] at d
    · exact g i r
  ahead i n rid r B' d e := by
    rw [entered_cons ne]
    rcases m.stands h ne i n with q | ⟨_, q, -⟩ | ⟨_, q, w, -⟩ | q | ⟨_, q⟩
    · replace d := q.symm.trans d
      obtain ⟨B₀, b₀, -⟩ := h.going _ _ _ _ d
      rcases m.kept ne e with ⟨B, b, g₁, -, g, -⟩ | ⟨b, -⟩
      · rw [g, g₁]; exact k.ahead i n rid r B d b
      · simp [b] at b₀
    · simp [q] at d
    · cases q.symm.trans d
      refine ⟨le_rfl, fun p _ => by rw [k.idle i n (.inr ⟨_, w⟩)]; rfl, fun r _ => ?_⟩
      rcases m.kept ne e with ⟨B, b, -, -, g, -⟩ | ⟨-, g, -⟩
      exacts [g ▸ k.unseen i n rid B w b r, g i r]
    all_goals simp [q] at d
  noted i n x b rid B' d e := by
    rcases m.kept ne e with ⟨B, w, g₁, g₂, g₃, g₄, g₅⟩ | ⟨-, g, -⟩
    · rcases m.started d with d | d
      · simp only [Noted, entered_cons ne, m.streams (h.each _ _ w).known, g₁, g₂, g₃, g₄, padsOf, g₅]
        exact k.noted i n x b rid B d w
      · intro p v z _ q
        simp [g₃, h.ungiven w (d B w)] at q
    · intro p v z _ q
      simp [g] at q
  held _ _ e f := k.held_move h m e f
  termed rid B' e p j d := by
    rcases m.kept ne e with ⟨B, w, g₁, -, g₃, -, g₅⟩ | ⟨-, -, g⟩
    · rw [g₁, g₃]; exact k.termed _ _ w p j (g₅ ▸ d)
    · simp [g] at d
end Other

theorem Entered.enter (M : G.Program → G.Matching) (T : Tb G) (h : Inv X l s) (k : Entered l s) {i n z offset rid r B x y u}
    (h1 : s.stand i n = .going rid r) (h2 : (s.entry i n).isSome) (h3 : s.records rid = some B) (h4 : B.priv i = some x)
    (h5 : i ∈ B.req.prog.preparers) (h6 : r ≤ B.req.prog.depth + 1) (h7 : r ≤ B.stage + 1) :
    Entered (⟨.inr (.enter i n z offset), (B.enter (s.streams B.req.prog rid) x i r (B.extend i r z) y offset u).1⟩ :: l) { s with
      records := update s.records rid (some (B.enter (s.streams B.req.prog rid) x i r (B.extend i r z) y offset u).2)
      stand := put s.stand i n (.going rid (r + 1))
      entry := put s.entry i n none } := by
  have mv : Move X M s T _ _ _ := .enter i n z offset rid r B x y u h1 h2 h3 h4 h5 h6 h7
  set o := B.enter (s.streams B.req.prog rid) x i r (B.extend i r z) y offset u with ho
  have self : Log.entered i n (⟨.inr (.enter i n z offset), o.1⟩ :: l) = o.1 + l.entered i n := by simp [Log.entered]
  have away : ∀ {j m}, ¬ (j = i ∧ m = n) → Log.entered j m (⟨.inr (.enter i n z offset), o.1⟩ :: l) = l.entered j m := fun d => by
    rw [Log.entered, if_neg fun q => d ⟨q.1.symm, q.2.symm⟩, zero_add]
  have giv : o.2.given = put B.given i r (some (B.extend i r z)) := rfl
  obtain ⟨a1, a2, a3⟩ := k.ahead _ _ _ _ _ h1 h3
  obtain ⟨x₀, b₀, st⟩ := h.back i n rid (.inr ⟨r, h1⟩)
  have one : ∀ {m}, (s.stand i m = .joined rid ∨ ∃ r, s.stand i m = .going rid r) → m = n := fun d =>
    let ⟨_, _, st'⟩ := h.back _ _ _ d
    h.once _ _ _ _ _ _ _ _ st' st
  refine ⟨fun j m d => ?_, fun j m g B' d e w => ?_, fun j m g r' B' d e => ?_, fun j m x' b g B' d e => ?_,
    fun _ _ e f => k.held_move h mv e f, fun g B' e p j d => ?_⟩
  · rcases put_cases s.stand i n (.going rid (r + 1)) j m with ⟨rfl, rfl, q⟩ | ⟨ne, q⟩
    · simp [q] at d
    · rw [away ne]; exact k.idle j m (q ▸ d)
  · rcases put_cases s.stand i n (.going rid (r + 1)) j m with ⟨rfl, rfl, q⟩ | ⟨ne, q⟩
    · simp [q] at d
    · replace d := q.symm.trans d
      rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · rw [giv, put_ne _ _ fun c => ne ⟨c.1, by obtain ⟨rfl, -⟩ := c; exact one (.inl d)⟩]
        exact k.unseen j m _ B d h3 w
      · exact k.unseen j m g B' d e w
  · rcases put_cases s.stand i n (.going rid (r + 1)) j m with ⟨rfl, rfl, q⟩ | ⟨ne, q⟩
    · cases q.symm.trans d
      obtain rfl : o.2 = B' := by simpa using e
      refine ⟨by omega, fun p c => ?_, fun w c => ?_⟩
      · replace c : r + 1 ≤ B.req.prog.round p := c
        rw [self, Pi.add_apply, a2 p (by omega), add_zero]
        exact enter_zero _ _ _ _ _ _ (by omega)
      · rw [giv, put_ne _ _ (by omega)]
        exact a3 w (by omega)
    · replace d := q.symm.trans d
      rw [away ne]
      rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
      · obtain ⟨c1, c2, c3⟩ := k.ahead j m _ r' B d h3
        refine ⟨c1, c2, fun w c => ?_⟩
        rw [giv, put_ne _ _ fun c => ne ⟨c.1, by obtain ⟨rfl, -⟩ := c; exact one (.inr ⟨_, d⟩)⟩]
        exact c3 w c
      · exact k.ahead j m g r' B' d e
  · replace d : l.Started j m x' b g := (List.mem_cons.1 d).resolve_left nofun
    rcases update_cases e with ⟨rfl, rfl⟩ | ⟨ne, e⟩
    · have N := k.noted j m x' b g B d h3
      intro p v w c q
      replace c : B.req.prog.role p = .note j v := c
      replace q : o.2.given j (B.req.prog.round p) = some w := q
      by_cases ji : j = i
      · subst ji
        obtain rfl := h.once _ _ _ _ _ _ _ _ d st
        obtain ⟨B₀, e₀, -, e₁, -⟩ := h.run _ _ _ _ _ d
        obtain rfl := Option.some.inj (e₀.symm.trans h3)
        obtain rfl := Option.some.inj (e₁.symm.trans h4)
        rw [self]
        by_cases pr : B₀.req.prog.round p = r
        · rw [giv, pr, put_self] at q
          obtain rfl := Option.some.inj q
          have E := enter_note (s.streams B₀.req.prog g) b (B₀.extend j r z) y offset u c pr
          have z₀ : ∀ p', B₀.req.prog.round p' = r → (o.1 + l.entered j m) p' = o.1 p' := fun p' c => by
            rw [Pi.add_apply, a2 p' c.ge, add_zero]
          rw [z₀ p pr]
          refine ⟨E.1, E.2.trans ?_⟩
          have : padded B₀ (s.streams B₀.req.prog g) b j r (B₀.extend j r z) y offset u =
              fun p' => if B₀.req.prog.round p' = r then padsOf o.2 j p' else 0 := funext fun p' => by
            have zero : ¬ (B₀.req.prog.round p' = r ∧ Sends B₀.req.prog p' j) →
                padded B₀ (s.streams B₀.req.prog g) b j r (B₀.extend j r z) y offset u p' = 0 :=
                fun w => by_contra fun c => w (padded_ne _ _ _ _ _ _ c)
            split_ifs with c
            · rw [padsOf, ho, enter_terms]
              split_ifs with w
              · rfl
              · cases q : B₀.terms p' j with
                | none => exact zero fun c => w ⟨rfl, c⟩
                | some v => have := (k.termed _ _ h3 p' j (by simp [q])).2; simp [c, a3 r le_rfl] at this
            · exact zero fun w => c w.1
          rw [this, ← pr]; rfl
        · rw [giv, put_ne _ _ fun c => pr c.2] at q
          have z₀ : ∀ p', B₀.req.prog.round p' ≠ r → (o.1 + l.entered j m) p' = l.entered j m p' := fun p' c => by
            rw [Pi.add_apply, enter_zero _ _ _ _ _ _ c, zero_add]
          obtain ⟨n1, n4⟩ := N p v w c q
          rw [z₀ p pr]
          refine ⟨(enter_round _ _ _ _ _ _ pr).trans n1, n4.trans (congrArg (v _ _) (funext fun p' => ?_))⟩
          refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
          rw [padsOf, padsOf, ho, enter_terms, if_neg fun w => pr (Eq.symm c ▸ w.2.1)]
      · rw [giv, put_ne _ _ fun c => ji c.1] at q
        rw [away fun c => ji c.1]
        refine ⟨(enter_other _ _ _ _ _ _ c ji).trans (N p v w c q).1, (N p v w c q).2.trans (congrArg (v _ _) (funext fun p' => ?_))⟩
        refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
        rw [padsOf, padsOf, ho, enter_terms, if_neg fun w => ji w.1]
    · have : ¬ (j = i ∧ m = n) := by
        rintro ⟨rfl, rfl⟩
        obtain ⟨_, -, -, -, bl⟩ := h.run _ _ _ _ _ d
        rw [h1] at bl
        exact ne (Eq.symm bl)
      simp only [Noted, away this]
      exact k.noted j m x' b g B' d e
  · rcases update_cases e with ⟨rfl, rfl⟩ | ⟨-, e⟩
    · rw [ho, enter_terms] at d
      show Sends B.req.prog p j ∧ (o.2.given j (B.req.prog.round p)).isSome
      rw [giv]
      split_ifs at d with c
      · obtain ⟨rfl, rfl, c⟩ := c
        exact ⟨c, by rw [put_self]; rfl⟩
      · refine ⟨(k.termed _ _ h3 p j d).1, ?_⟩
        rcases put_cases B.given i r (some (B.extend i r z)) j (B.req.prog.round p) with ⟨-, -, q⟩ | ⟨-, q⟩ <;> rw [q]
        exacts [rfl, (k.termed _ _ h3 p j d).2]
    · exact k.termed _ _ e p j d

theorem Entered.move (h : Inv X l s) (k : Entered l s) {T c a} (m : Move X M s T c a s') (f : Fine s c a s') :
    Entered (⟨c, a⟩ :: l) s' := by
  by_cases ne : ∀ i n z o, c ≠ .inr (.enter i n z o)
  · exact k.other h m ne
  simp only [not_forall, not_not] at ne
  obtain ⟨i, n, z, o, rfl⟩ := ne
  cases m with
  | enter _ _ _ _ rid r B x y u h1 h2 h3 h4 h5 h6 h7 => exact k.enter M T h h1 h2 h3 h4 h5 h6 h7
  | still =>
    obtain rfl : a = 0 := f.1 rfl
    have e : ∀ j m, Log.entered j m (⟨.inr (.enter i n z o), (0 : G.Replies)⟩ :: l) = l.entered j m := fun j m => by simp [Log.entered]
    refine ⟨fun j m d => e j m ▸ k.idle j m d, k.unseen, fun j m g r B d b => e j m ▸ k.ahead j m g r B d b,
      fun j m x b g B d w => ?_, k.held, k.termed⟩
    simp only [Noted, e]
    exact k.noted j m x b g B ((List.mem_cons.1 d).resolve_left nofun) w

end SeedEngine.Proof.Promise
