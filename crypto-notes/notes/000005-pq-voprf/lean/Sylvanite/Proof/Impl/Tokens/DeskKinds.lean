import Sylvanite.Proof.Impl.Tokens.DeskKindsBase
/-! The anonymity set, tries and forgetting. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
open Final hiding Bytes
open Final.Model Gate Impl.Tok.Cl
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G : Type} {RG : G → Type} {Λ : Keys.Lists} {F : Feed Λ} {l : Limits}
  {D P : ℕ} {k : Kind} {Y : Simulation M G RG} {q : Query Λ} {h n : ℕ} {j : Job}

theorem Step.client {s u : Ideal Λ} (st : Step F D P k s q u) {c} (e : s.clients n = some c) :
    (u.now = s.now ∧ ∃ κ, u.clients n = some (c.1, { c.2 with kept := κ })) ∨
    (u.now = s.now ∧ ∃ h j κ, Writes P s q h j ∧ j.owner = n ∧
      u.clients n = some (c.1, { c.2.write P j s.now.1 (batch k c.1) with kept := κ })) ∨
    s.now.1 ≤ u.now.1 ∧ u.clients n = some (c.1, c.2.later P s.now.1 u.now.1) := by
  cases st
  case setup m _ _ a _ => exact .inl ⟨rfl, c.2.kept, (update_of_ne (by rintro rfl; rw [a] at e; cases e) ..).trans e⟩
  case go h x j d p' key a f i _ =>
    obtain ⟨nw, -, -, κ, -, cl⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := d) (x := x) (p' := p') (key := key)
    by_cases o : n = j.owner
    · subst o; cases f.symm.trans e
      by_cases z : Wrote P c.2 j s.now.1 x
      · exact .inr (.inl ⟨nw, h, j, _, writes_of a f i z, rfl, by rw [cl, if_pos rfl, Mem.after, if_pos z]; rfl⟩)
      · exact .inl ⟨nw, _, by rw [cl, if_pos rfl, Mem.after, if_neg z]; rfl⟩
    · exact .inl ⟨nw, _, by rw [cl, if_neg o, e]; rfl⟩
  case ask x => exact .inr (.inr ⟨pass_le .., by simp only [e]; rfl⟩)
  all_goals exact .inl ⟨rfl, c.2.kept, e⟩

theorem Step.absent {s u : Ideal Λ} (st : Step F D P k s q u) (e : s.clients n = none) : ∀ c ∈ u.clients n, c.2.purse = fun _ _ => 0 := by
  intro c a
  cases st
  case setup => 
    simp only [Option.mem_def, update_apply] at a
    split at a
    · cases a; rfl
    · cases e.symm.trans a
  case go h x j d p' key _ f _ _ =>
    obtain ⟨-, -, -, κ, -, cl⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := d) (x := x) (p' := p') (key := key)
    rw [Option.mem_def, cl, if_neg (by rintro rfl; cases e.symm.trans f), e] at a; cases a
  case ask => simp [e] at a
  all_goals cases e.symm.trans a

theorem Step.job {s u : Ideal Λ} (st : Step F D P k s q u) {g d} (e : s.jobs g = some d) :
    (∃ fr : Rec → Bool, (∀ r, fr r → d.fresh r) ∧ u.jobs g = some { d with fresh := fr }) ∨ u.jobs g = some { d with phase := .idle } ∨
    (∃ c f a b, (d.phase = .idle ∨ d.op = 0#u8) ∧ u.jobs g = some (d.start P c f a b).2) ∨
    ∃ x c p' keyed, q = .go g x ∧ s.clients d.owner = some c ∧ InTime d s.now.1 x ∧ Follows d.phase p' (Good P c.2 d s.now.1 x) keyed ∧
      u.jobs g = some { d with phase := p', fresh := fun r => d.fresh r ∨ d.phase.reads = some r } := by
  have same {v : Ideal Λ} (z : v.jobs g = s.jobs g) : ∃ fr : Rec → Bool, (∀ r, fr r → d.fresh r) ∧ v.jobs g = some { d with fresh := fr } :=
    ⟨d.fresh, fun _ a => a, z.trans e⟩
  cases st
  case make h _ _ a _ _ => exact .inl (same (update_of_ne (by rintro rfl; cases a.symm.trans e) ..))
  case start h f _ j c a _ _ b =>
    by_cases o : g = h
    · subst o; cases a.symm.trans e; exact .inr (.inr (.inl ⟨_, f, _, _, b, update_self ..⟩))
    · exact .inl (same (update_of_ne o ..))
  case late h _ j a =>
    by_cases o : g = h
    · subst o; cases a.symm.trans e; exact .inr (.inl (update_self ..))
    · exact .inl (same (update_of_ne o ..))
  case go h x j c p' key a f i y =>
    obtain ⟨-, jh, jg, -⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := c) (x := x) (p' := p') (key := key)
    by_cases o : g = h
    · subst o; cases a.symm.trans e; exact .inr (.inr (.inr ⟨x, c, p', _, rfl, f, i, y, jh⟩))
    · exact .inl ⟨(d.stale j (Wrote P c.2 j s.now.1 x)).fresh, fun r a => by simp only [Job.stale, decide_eq_true_eq] at a; exact a.1,
        by rw [jg g o, e]; rfl⟩
  all_goals exact .inl (same rfl)

variable {s s' : Scene Λ Y}

theorem Writes.client (a : Writes P s.1 q h j) (n : j.phase.writes ≠ none) (m : Moves F l D P k Y s q s') :
    s'.1.now = s.1.now ∧ ∃ c x κ, s.1.jobs h = some j ∧ s.1.clients j.owner = some c ∧ InTime j s.1.now.1 x ∧ Wrote P c.2 j s.1.now.1 x ∧
      s'.1.clients j.owner = some (c.1, { c.2.write P j s.1.now.1 (batch k c.1) with kept := κ }) ∧
      ∀ g, g ≠ h → s'.1.jobs g = (s.1.jobs g).map (·.stale j True) := by
  obtain ⟨x, c, p', key, e, f, i, w, z⟩ := a.fin n m
  obtain ⟨nw, -, jg, κ, -, cl⟩ := wf_fin (s := s.1) (P := P) (k := k) (h := h) (j := j) (c := c) (x := x) (p' := p') (key := key)
  rw [z]
  exact ⟨nw, c, x, _, e, f, i, w, by rw [cl, if_pos rfl, Mem.after, if_pos w]; rfl, fun g o => by rw [jg g o, eq_true w]⟩

theorem Served.full (hP : 86400 ≤ P) {i m} (a : Served F l D P k Y n i m s) : Reached F l D P k Y s ∧ m ≤ era P s.1.now.1 + 1 ∧
    ∃ c, s.1.clients n = some c ∧ (m = era P s.1.now.1 → c.2.purse false i = .ofNat _ (batch k c.1)) ∧
      (m = era P s.1.now.1 + 1 → c.2.purse true i = .ofNat _ (batch k c.1) ∧ c.2.tried i) := by
  induction a with
  | fill r w p o ce e mv =>
    subst o ce
    obtain ⟨nw, c, x, κ, a, f, i, -, cl, -⟩ := w.client (by rw [p]; nofun) mv
    obtain ⟨_, f', z⟩ := (r.wf hP).sane _ _ a
    cases f.symm.trans f'
    have := (z.era (by simp [p, Phase.fills, Phase.ctorIdx]) i).2.2.1 (by simp [p, Phase.past, Phase.ctorIdx])
    exact ⟨r.moves mv, by rw [nw, e], _, cl, by rw [nw]; omega, fun _ => by simp [Mem.write, p, this]⟩
  | next _ sp mv ih =>
    obtain ⟨r, le, c, e, a, b⟩ := ih
    refine ⟨r.moves mv, ?_⟩
    rcases mv.step.client e with ⟨nw, κ, cl⟩ | ⟨nw, h, j, κ, w, o, cl⟩ | ⟨t, cl⟩
    · rw [nw]; exact ⟨le, _, cl, a, b⟩
    · rw [nw]
      refine ⟨le, _, cl, fun z => ?_, fun z => ?_⟩
      · have := a z
        have sp := fun y : j.on P _ false => sp h j w o (by rw [z]; exact y.symm)
        unfold Mem.write; split <;> simp_all
      · have := b z
        have sp := fun y : j.on P _ true => sp h j w o (by rw [z]; exact y.symm)
        unfold Mem.write; split <;> simp_all [update_apply]
    · have := wf_era_mono (P := P) t
      refine ⟨by omega, _, cl, ?_⟩
      unfold Mem.later
      dsimp only
      split
      · rename_i z; rw [z]; exact ⟨a, b⟩
      · exact ⟨fun z => by dsimp only; rw [if_pos ⟨rfl, by omega⟩]; exact (b (by omega)).1, fun _ => by omega⟩

theorem anonymous (hP : 86400 ≤ P) : Anonymous F l D P k Y := fun s r n n' c a a' e e' => by
  have y := (r.wf hP).shape _ _ e
  have y' := (r.wf hP).shape _ _ e'
  have one {n a i m} (e : s.1.clients n = some (c, a)) (z : Served F l D P k Y n i m s) :
      (m = era P s.1.now.1 → a.purse false i = .ofNat _ (batch k c)) ∧
      (m = era P s.1.now.1 + 1 → a.purse true i = .ofNat _ (batch k c) ∧ a.tried i) := by
    obtain ⟨-, -, _, f, z⟩ := z.full hP
    cases e.symm.trans f; exact z
  refine ⟨fun al q => funext fun i => ?_, fun al u v => ?_⟩
  · by_cases lt : i.val < c.cells.length
    · simp only [Mem.now]; rw [(one e (al i lt).1).1 rfl, (one e' (al i lt).2).1 rfl]
    · simp only [Mem.now]; rw [y.zero _ lt, y'.zero _ lt]
  · simp only [Mem.rest, u, v, Prod.mk.injEq, true_and]
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> by_cases lt : i.val < c.cells.length
    · rw [((one e (al i lt).1).2 rfl).2, ((one e' (al i lt).2).2 rfl).2]
    · rw [y.untried lt, y'.untried lt]
    · rw [((one e (al i lt).1).2 rfl).1, ((one e' (al i lt).2).2 rfl).1]
    · rw [y.zero _ lt, y'.zero _ lt]

theorem start_used {c f a b} (o : j.op = 1#u8) (u : j.used) : (j.start P c f a b).2 = j := by simp [Job.start, o, u]

theorem follows_next {p p' : Phase} {g keyed} (f : p.fills) (y : Follows p p' g keyed) : p.Next p' (g ∧ (p = .mark → keyed)) := by
  rcases y with y | y
  · exact .inl y
  · revert y f; cases p <;> simp [Phase.fills, Phase.ctorIdx]

theorem Sane.refill {t c} (z : Sane D P t c j) (o : j.op = 1#u8) (n : j.phase ≠ .idle) : j.phase.fills := by
  have a := z.shows; have b := z.drops
  revert a b n; rw [o]; cases j.phase <;> simp [Phase.fills, Phase.ctorIdx]

theorem oneTry (hP : 86400 ≤ P) : OneTry F l D P k Y := fun s r q s' mv => by
  have y := r.wf hP
  refine ⟨fun h j c w f => ?_, fun n c e i t er => ?_, fun h j e o u => ?_⟩
  · obtain ⟨x, _, -, e, f', a₁, a₂, a₃⟩ := id w
    cases f.symm.trans f'
    obtain ⟨_, f', z⟩ := y.sane _ _ e
    cases f.symm.trans f'
    refine ⟨fun p => ⟨?_, ?_⟩, fun p p' => (z.era (by unfold Phase.fills; simp [Phase.ctorIdx] at p ⊢; omega)
      ⟨by rintro v; simp [v, Phase.ctorIdx] at p, a₁, a₂⟩).2.2.1 ⟨p, p'⟩⟩
    · have := (z.era (by simp [p, Phase.fills, Phase.ctorIdx]) ⟨by simp [p], a₁, a₂⟩).2.2.2 (by simp [p]) (by rw [p])
        (by simpa [bit, p, Phase.swaps] using a₃.2)
      simpa using this
    · obtain ⟨-, _, _, _, -, f', -, -, cl, -⟩ := w.client (by rw [p]; nofun) mv
      exact ⟨_, cl, by simp [Mem.write, p]⟩
  · rcases mv.step.client e with ⟨-, κ, cl⟩ | ⟨-, h, j, κ, w, o, cl⟩ | ⟨-, cl⟩ <;> refine ⟨_, cl, ?_⟩
    · exact t
    · unfold Mem.write; split <;> simp_all [update_apply]
    · simpa [Mem.later, er] using t
  · rcases mv.step.job e with ⟨_, -, z⟩ | z | ⟨_, _, _, _, -, z⟩ | ⟨x, c, p', _, rfl, f, i, g, z⟩
    · exact ⟨_, z, o, u, rfl, rfl, .inl rfl, fun a b => by dsimp only at b; omega⟩
    · exact ⟨_, z, o, u, rfl, rfl, .inr (.inl rfl), fun a b => by simp [Phase.ctorIdx] at b⟩
    · rw [start_used o u] at z; exact ⟨_, z, o, u, rfl, rfl, .inl rfl, fun a b => by omega⟩
    obtain ⟨_, f', sn⟩ := y.sane _ _ e
    rcases follows_next (sn.refill o i.1) g with rfl | ⟨lt, -, g⟩
    · exact ⟨_, z, o, u, rfl, rfl, .inr (.inl rfl), fun a b => by simp [Phase.ctorIdx] at b⟩
    refine ⟨_, z, o, u, rfl, rfl, .inr (.inr ⟨i.1, lt⟩), fun a b v => ?_⟩
    obtain ⟨⟨g₁, -⟩, g₂⟩ := g (.inl ⟨a, v⟩)
    have pm : j.phase = .mark := by
      dsimp only at b; revert g₂ a b; cases j.phase <;> simp [Phase.ctorIdx] <;> omega
    simp only [Good, pm] at g₁
    exact ⟨pm, writes_of e f i ⟨by simp_all, fun _ => by simpa [Phase.wants, Phase.swaps] using g₁.2⟩⟩

/-- A refill that can no longer get to adding; with `z`, also not add. -/
def Barred (g n sh : ℕ) (z : Prop) (s : Ideal Λ) : Prop := Wf D P k s ∧ ∃ d, s.jobs g = some d ∧ d.op = 1#u8 ∧ d.used ∧ d.owner = n ∧ d.shelf = sh ∧
  (d.phase = .idle ∨ Phase.unbar.ctorIdx < d.phase.ctorIdx ∧ d.fresh .bar = false) ∧ (z → d.phase = .add → d.fresh .wallet = false)

theorem Barred.step (hP : 86400 ≤ P) {g sh z} (s : Ideal Λ) (q u) (b : Barred (D := D) (P := P) (k := k) g n sh z s)
    (st : Step F D P k s q u) : Barred (D := D) (P := P) (k := k) g n sh z u := by
  obtain ⟨y, d, e, o, us, ow, sf, a, w⟩ := b
  refine ⟨y.step hP st, ?_⟩
  have no {fr : Rec → Bool} (v : ∀ r, fr r → d.fresh r) {r} (x : d.fresh r = false) : fr r = false :=
    Bool.eq_false_iff.2 fun t => by rw [v r t] at x; cases x
  rcases st.job e with ⟨_, v, t⟩ | t | ⟨_, _, _, _, -, t⟩ | ⟨x, c, p', _, rfl, f, i, v, t⟩
  · exact ⟨_, t, o, us, ow, sf, a.imp_right fun x => ⟨x.1, no v x.2⟩, fun x x' => no v (w x x')⟩
  · exact ⟨_, t, o, us, ow, sf, .inl rfl, nofun⟩
  · rw [start_used o us] at t; exact ⟨_, t, o, us, ow, sf, a, w⟩
  obtain ⟨_, -, sn⟩ := y.sane _ _ e
  obtain ⟨a₁, a₂⟩ := a.resolve_left i.1
  rcases follows_next (sn.refill o i.1) v with rfl | ⟨lt, -, v⟩
  · exact ⟨_, t, o, us, ow, sf, .inl rfl, nofun⟩
  refine ⟨_, t, o, us, ow, sf, .inr ⟨a₁.trans lt, ?_⟩, ?_⟩
  · revert a₁; cases d.phase <;> simp [a₂, Phase.reads, Phase.ctorIdx]
  · rintro - rfl
    obtain ⟨⟨v₁, -⟩, v₂⟩ := v (.inr (.inr rfl))
    have : d.phase = .barred := by revert v₂; cases d.phase <;> simp [Phase.ctorIdx]
    simp [Good, this, Phase.wants, bit, a₂] at v₁

theorem write_le {m : Mem} {t b β i} (z : ¬ (j.phase = .add ∧ j.cell = i)) : ((m.write P j t b).purse β i).val ≤ (m.purse β i).val := by
  unfold Mem.write
  split <;> try exact le_rfl
  all_goals dsimp only; split <;> try exact le_rfl
  · exact (wf_ofNat_le _).trans (Nat.sub_le ..)
  · exact Nat.zero_le _
  · rename_i p v; exact (z ⟨p, v.2.symm⟩).elim

theorem later_self (m : Mem) (t) : m.later P t t = m := by simp [Mem.later]

theorem later_later (m : Mem) {t t' t''} (a : t ≤ t') (b : t' ≤ t'') : (m.later P t t').later P t' t'' = m.later P t t'' := by
  have x := wf_era_mono (P := P) a
  have y := wf_era_mono (P := P) b
  have z : (Fin.ofNat 4202 (m.lease.val - (t' - t))).val - (t'' - t') = m.lease.val - (t'' - t) := by
    have := m.lease.isLt
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  unfold Mem.later
  generalize era P t = e, era P t' = e', era P t'' = e'' at x y
  by_cases u : e' = e <;> by_cases v : e'' = e'
  · simp only [u, v, if_true, z]
  · subst u; simp only [v, if_true, if_false, z]
  · subst v; simp only [u, if_true, if_false, z]
  · simp only [u, v, if_false, z, show ¬ e'' = e by omega, show ¬ e'' = e + 1 by omega]; simp

/-- Without a write, a client ages and may lose the bit for its key. -/
theorem Step.quiet {s u : Ideal Λ} (st : Step F D P k s q u) (w : ∀ h j, Writes P s q h j → j.owner ≠ n) {c} (e : s.clients n = some c) :
    s.now.1 ≤ u.now.1 ∧ ∃ κ : Bool, (κ → c.2.kept) ∧ u.clients n = some (c.1, { c.2.later P s.now.1 u.now.1 with kept := κ }) := by
  have same {u : Ideal Λ} (a : u.now = s.now) {κ : Bool} (b : κ → c.2.kept) (d : u.clients n = some (c.1, { c.2 with kept := κ })) :
      s.now.1 ≤ u.now.1 ∧ ∃ κ : Bool, (κ → c.2.kept) ∧ u.clients n = some (c.1, { c.2.later P s.now.1 u.now.1 with kept := κ }) :=
    ⟨a ▸ le_rfl, κ, b, by rw [a, later_self, d]⟩
  cases st
  case setup m _ _ a _ => exact same rfl id ((update_of_ne (by rintro rfl; rw [a] at e; cases e) ..).trans e)
  case go h x j d p' key a f i _ =>
    obtain ⟨nw, -, -, κ, lo, cl⟩ := wf_fin (s := s) (P := P) (k := k) (h := h) (j := j) (c := d) (x := x) (p' := p') (key := key)
    refine same nw (lo _) ?_
    by_cases o : n = j.owner
    · subst o; cases f.symm.trans e
      rw [cl, if_pos rfl, Mem.after, if_neg fun z => w h j (writes_of a f i z) rfl]; rfl
    · rw [cl, if_neg o, e]; rfl
  case ask x =>
    refine ⟨?_, c.2.kept, id, ?_⟩
    · rcases x with t | x <;> simp only [Feed.pass, Sum.elim_inl, Sum.elim_inr, le_refl]
      split <;> omega
    · simp only [e, Option.map_some, Mem.later]; split <;> rfl
  all_goals exact same rfl id e

theorem lasts (hP : 86400 ≤ P) : Lasts F l D P k Y := fun n s s' i two c e => by
  have : s.1.now.1 ≤ s'.1.now.1 ∧ ∃ κ : Bool, (κ → c.2.kept) ∧
      s'.1.clients n = some (c.1, { c.2.later P s.1.now.1 s'.1.now.1 with kept := κ }) := by
    clear two
    induction i with
    | refl => exact ⟨le_rfl, _, id, by rw [later_self]; exact e⟩
    | tail _ m ih =>
      obtain ⟨q, m, w⟩ := m
      obtain ⟨a, κ, b, d⟩ := ih
      obtain ⟨a', κ', b', d'⟩ := m.step.quiet w d
      refine ⟨a.trans a', κ', fun x => b (b' x), d'.trans ?_⟩
      rw [← later_later c.2 a a']
      unfold Mem.later; dsimp only; repeat' split
      all_goals rfl
  obtain ⟨-, κ, a, b⟩ := this
  exact ⟨κ, a, by rw [b, later_two hP _ two]⟩

theorem forgets (hP : 86400 ≤ P) : Forgets F l D P k Y := fun s r q s' mv => by
  have y := r.wf hP
  refine ⟨fun n m i lt => ?_, fun h j w p m i sh => ?_, fun h x j e eq op c f => ?_, fun h j g x e w p ow pa s₁ q₁ h₁ j₁ s₂ s₃ l₁ w₁ p₁ o₁ sh m₁ l₂ q₃ v w₃ p₃ => ?_⟩
  · unfold Ideal.held at lt
    rcases e : s.1.clients n with _ | c
    · rcases f : s'.1.clients n with _ | d
      · simp [f] at lt
      · simp [f, mv.step.absent e d f] at lt
    rcases mv.step.client e with ⟨nw, κ, cl⟩ | ⟨nw, h, j, κ, w, o, cl⟩ | ⟨t, cl⟩ <;> simp only [e, cl, Option.elim_some] at lt
    · simp [nw] at lt
    · refine ⟨h, j, w, ?_⟩
      rw [nw] at lt
      refine by_contra fun z => ?_
      have le := fun β => write_le (P := P) (m := c.2) (t := s.1.now.1) (b := batch k c.1) (β := β) fun v : j.phase = .add ∧ j.cell = i => z ⟨v.1, o, v.2⟩
      have := le false; have := le true
      revert lt; (repeat' split) <;> omega
    · have := wf_era_mono (P := P) t
      exfalso; revert lt; unfold Mem.later; dsimp only
      (repeat' split) <;> first | omega | simp_all
  · obtain ⟨nw, c, _, _, -, -, -, -, cl, -⟩ := w.client (by rw [p]; nofun) mv
    simp only [Ideal.held, cl, Option.elim_some, nw, Mem.write, p]
    split
    · rename_i z; rw [if_pos (show j.on P _ false by rw [z] at sh; exact sh)]; rfl
    · split
      · rename_i z; rw [if_pos (show j.on P _ true by rw [z] at sh; exact sh)]; rfl
      · rfl
  · subst eq
    have st := mv.step
    generalize s'.1 = u at st
    cases st
    case go j' d p' key g a i _ =>
      cases a.symm.trans e
      cases g.symm.trans f
      obtain ⟨_, -, sn⟩ := y.sane _ _ e
      have ph : j.phase = .bar ∨ j.phase = .read ∨ j.phase = .clear := by
        have u := fun z => (sn.shows z).1
        have v := fun z => (sn.fills z).1
        have := i.1
        rw [op] at u v
        revert u v this
        cases j.phase <;> simp [Phase.fills, Phase.ctorIdx]
      simp only [Ideal.fin, if_neg (show j.phase ≠ .list by rcases ph with z | z | z <;> rw [z] <;> nofun), Ideal.effect, update_self, Mem.write]
      split
      · rcases ph with z | z | z <;> rw [z] <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    all_goals exact ⟨_, f⟩
  · obtain ⟨-, _, _, _, a, -, -, -, -, jg⟩ := w.client (by rw [p]; nofun) mv
    have ne : g ≠ h := by rintro rfl; cases a.symm.trans e; simp [p, Phase.ctorIdx] at pa
    obtain ⟨_, -, sn⟩ := y.sane _ _ e
    obtain ⟨o, us, -⟩ := sn.fills (by unfold Phase.fills; simp [Phase.ctorIdx] at pa ⊢; omega)
    have b₀ : Barred (D := D) (P := P) (k := k) g j.owner x.shelf False s'.1 := ⟨y.step hP mv.step, x.stale j True, by rw [jg g ne, e]; rfl,
      o, us, ow, rfl, .inr ⟨pa, by simp [Job.stale, ow, p, Phase.writes]⟩, nofun⟩
    have b₁ := l₁.ind (Barred.step hP) b₀
    obtain ⟨y₂, d₂, e₂, z₂⟩ := b₁.step hP _ _ _ m₁.step
    obtain ⟨-, d, e₁, o', -, ow', sf, -⟩ := b₁
    obtain ⟨-, _, _, _, a₁, -, -, -, -, jg₁⟩ := w₁.client (by rw [p₁]; nofun) m₁
    have ne₁ : g ≠ h₁ := by
      rintro rfl; cases a₁.symm.trans e₁
      obtain ⟨_, -, sn⟩ := ((r.moves mv).later l₁).wf hP |>.sane _ _ e₁
      have := (sn.drops (.inr (.inr p₁))).1; rw [o'] at this; cases this
    rw [jg₁ g ne₁, e₁] at e₂
    cases e₂
    have b₂ : Barred (D := D) (P := P) (k := k) g j.owner x.shelf True s₂.1 := ⟨y₂, _, by rw [jg₁ g ne₁, e₁]; rfl, z₂.1, z₂.2.1, z₂.2.2.1,
      z₂.2.2.2.1, z₂.2.2.2.2.1, fun _ _ => by simp [Job.stale, ow', o₁, p₁, Phase.writes, sf, sh]⟩
    obtain ⟨-, d₃, e₃, -, -, -, -, -, z₃⟩ := l₂.ind (Barred.step hP) b₂
    obtain ⟨_, _, -, e₄, -, -, -, -, w₄⟩ := w₃
    cases e₃.symm.trans e₄
    simp [p₃, Phase.swaps, bit, z₃ trivial p₃] at w₄

end Sylvanite.Tok.Desk
