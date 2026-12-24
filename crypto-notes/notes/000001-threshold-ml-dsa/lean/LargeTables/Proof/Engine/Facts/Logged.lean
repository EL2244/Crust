import LargeTables.Proof.Engine.Facts.Old

/-! The facts on logs, and StepFacts. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {s s' t z : Pub G} {τ τ' : Log G}

/-- The part of the facts on logs that grows entry by entry. -/
structure Lined (z : Pub G) (τ : Log G) : Prop where
  who : ∀ e ∈ τ, OldWho z e
  test : ∀ e ∈ τ, OldTest z e
  first : ∀ e ∈ τ, OldFirst z e
  pair : τ.Pairwise Rel
def Said (z : Pub G) (τ : Log G) : Prop := ∀ j n p a k m, z.runs j n = some (p, a) → (z.said j n)[k]? = some m → ∃ S, ⟨.send j (p.upto k) S, m⟩ ∈ τ
theorem Lined.move (h : Lined s τ) (m : Move C X s s') : Lined s' τ :=
  ⟨fun e he => m.who (h.who e he), fun e he => m.test (h.test e he), fun e he => m.first (h.first e he), h.pair⟩
theorem Lined.snoc (h : Lined z τ) {e : Entry G} (a : OldWho z e) (b : OldTest z e) (c : OldFirst z e) (d : ∀ e' ∈ τ, Rel e' e) : Lined z (τ ++ [e]) :=
  ⟨List.forall_mem_append.2 ⟨h.who, by simpa using a⟩, List.forall_mem_append.2 ⟨h.test, by simpa using b⟩,
    List.forall_mem_append.2 ⟨h.first, by simpa using c⟩, pairwise_snoc h.pair d⟩
theorem who_now (b : Base C X z) (h : Clean z) (e₁ : t.past = z.past) (e₂ : t.known = z.known) (g : z.Good → t.Good) {j n p a} (hp : z.runs j n = some (p, a))
    {e : Entry G} (w : e.1.who = some (j, p, t.snap p)) : OldWho z e := fun _ _ _ v => by
  cases w.symm.trans v
  exact ⟨(snap_now b h e₁ e₂ hp).1, (snap_now b h e₁ e₂ hp).2, g⟩
/-- The log with the test that opens a reply. -/
theorem Lined.tested (h : Lined s τ) (m : Move C X s s') {i n p e b q a} (hp : s.runs i n = some (p, .live)) (hq : s'.runs i n = some (q, a))
    (w : a ≠ .live ∨ p.L.taken < q.L.taken) : Lined s' (τ ++ [⟨.test i p (s.snap p) e, b⟩]) := by
  refine (h.move m).snoc (m.who (who_now m.base m.clean rfl rfl id hp rfl)) (fun j p' S r v => ?_) (fun _ _ _ _ v => by cases v)
    fun e' he => rel_test (h.who e' he) (h.test e' he) m.clean hp
  cases v
  obtain ⟨q', a', u, le, -⟩ := m.goes.runs _ _ _ _ hp
  cases hq.symm.trans u
  exact ⟨n, q, a, le.rid ▸ m.clean'.named _ _ _ _ hq, hq, w⟩
theorem Lined.send (h : Lined z τ) (b : Base C X z) (c : Clean z) (e₁ : t.past = z.past) (e₂ : t.known = z.known) (g : z.Good → t.Good) {i n p a m}
    (hp : z.runs i n = some (p, a)) (ne : ∀ e ∈ τ, ∀ q S, e.1 = .send i q S → q.L.rid = p.L.rid → q.L.taken ≠ p.L.taken) :
    Lined z (τ ++ [⟨.send i p (t.snap p), m⟩]) :=
  h.snoc (who_now b c e₁ e₂ g hp rfl) (fun _ _ _ _ v => by cases v) (fun _ _ _ _ v => by cases v) fun e he => rel_send (h.who e he) e₁ (ne e he)
theorem Lined.result (h : Lined z τ) (b : Base C X z) (c : Clean z) (e₁ : t.past = z.past) (e₂ : t.known = z.known) (g : z.Good → t.Good) {i n p a o r}
    (hp : z.runs i n = some (p, a)) : Lined z (τ ++ [⟨.result i p (t.snap p) o, r⟩]) :=
  h.snoc (who_now b c e₁ e₂ g hp rfl) (fun _ _ _ _ v => by cases v) (fun _ _ _ _ v => by cases v) fun e he => rel_result (h.who e he) e₁
/-- An entry of a party shows a state of its run. -/
theorem OldWho.past {e : Entry G} (h : OldWho s e) {j p S} (w : e.1.who = some (j, p, S)) : ∃ p', s.past p.L.rid j = some p' ∧ p.Le p' :=
  let ⟨a, b, _⟩ := h j p S w; let ⟨p', u, v, x, _⟩ := b j p a; ⟨p', u, v, x⟩

theorem Step.lined {c r} (k : Step C C' X s τ c r s' τ') (m : Move C X s s') (w : ¬ s'.clash) (h : Lined s τ) : Lined s' τ' := by
  cases k with
  | start i x priv y rid o p s₁ hx hs _ ha hp e =>
    subst e
    refine (h.move m).send m.base' m.clean' rfl rfl id (n := s.salts.count i) (put_self ..) fun e he q S u v => ?_
    obtain ⟨q', a, -⟩ := (h.who e he).past (j := i) (p := q) (S := S) (by rw [u]; rfl)
    obtain ⟨n, b, -, d⟩ := past_iff.1 a
    exact absurd ((m.base.past_rid a).trans (v.trans (by rw [hp]; rfl))) (fresh_name m.base hx hs ha m.clean'.apart (fun u => w (.inl u)) d)
  | failed i n e p _ hp => exact h.tested m hp (put_self ..) (.inl (by simp))
  | stopped i n e p _ s₁ hp _ _ k => rw [k.frame] at m ⊢; exact h.tested m hp (put_self ..) (.inl (by simp))
  | sent i n e p _ L s₁ o s₂ hp d _ k _ e' =>
    subst e'; obtain ⟨-, rd, -, -, tk⟩ := k.next; rw [k.frame] at m ⊢
    refine (h.tested m hp (put_self ..) (.inr (tk ▸ Nat.lt_succ_self _))).send m.base' m.clean' rfl rfl id (n := n) (put_self ..) fun e he q S u v => ?_
    rcases List.mem_append.1 he with he | he
    · obtain ⟨q', a, le⟩ := (h.who e he).past (j := i) (p := q) (S := S) (by rw [u]; rfl)
      rw [v, show (p.next L).L.rid = p.L.rid from rd, m.clean.past hp] at a; cases a
      have := le.1; change _ ≠ L.taken; omega
    · rw [List.mem_singleton.1 he] at u; cases u
  | later i n e p _ L s₁ s₂ o hp d _ k _ e' =>
    subst e'; rw [k.frame] at m ⊢
    exact (h.tested m hp (put_self ..) (.inl (by simp))).result m.base' m.clean' rfl rfl id (n := n) (put_self ..)
  | first i n e p _ L s₁ s₂ o r hp d _ k fin e' f =>
    subst e'; rw [k.frame] at m f ⊢
    have hq := put_self s.runs i n (some (p.next L, Status.passed))
    refine Lined.result (Lined.snoc (h.tested m hp hq (.inl (by simp))) (fun _ _ _ v => by cases v) (fun _ _ _ _ v => by cases v) (fun Pr S y o' v => ?_)
      fun e he => rel_first fun Pr₀ S₀ y₀ j q l q' u a b => ?_) m.base' m.clean' rfl rfl id (n := n) hq
    · cases v
      obtain ⟨a, b⟩ := snap_now m.base' m.clean' rfl rfl hq
      refine ⟨i, p.next L, a, rfl, fin, b, show update s.first L.rid (some L.now) L.rid = _ from update_self .., ?_⟩
      change update s.made L.now ((s.made L.now).or o) L.now = o
      rw [update_self]
      rcases u : s.made L.now with _ | o'
      · rfl
      · obtain ⟨rid, v⟩ := m.clean.made _ _ u
        obtain rfl := m.clean'.first_inj m.base' (m.later.first _ _ v) (rid' := L.rid) (show update s.first L.rid (some L.now) L.rid = _ from update_self ..)
        cases (show s.first L.rid = none from f).symm.trans v
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨q₀, o₀⟩ := e
        cases u
        obtain ⟨j₀, p₀, -, -, -, bf, fs, -⟩ := h.first _ he _ _ _ _ rfl
        rw [bf.rid m.base a, m.base'.past_rid (rid := L.rid) b]
        intro v; rw [v] at fs; cases (show s.first L.rid = none from f).symm.trans fs
      · rw [List.mem_singleton.1 he] at u; cases u
  | _ => exact h.move m
theorem said_old (m : Move C X s s') (h : Said s τ) (pre : τ <+: τ') {j n p a p' a' k o} (hp : s.runs j n = some (p, a)) (hp' : s'.runs j n = some (p', a'))
    (u : (s.said j n)[k]? = some o) : ∃ S, ⟨.send j (p'.upto k) S, o⟩ ∈ τ' := by
  obtain ⟨q, b, v, le, -⟩ := m.goes.runs _ _ _ _ hp
  cases hp'.symm.trans v
  obtain ⟨S, w⟩ := h _ _ _ _ _ _ hp u
  have := (List.getElem?_eq_some_iff.1 u).1; have := (m.base.runs _ _ _ _ hp).said
  exact ⟨S, pre.subset (by rw [le.upto (k := k) (by omega)]; exact w)⟩
theorem said_same (m : Move C X s s') (h : Said s τ) (pre : τ <+: τ') (e : s'.said = s.said) (d : ∀ j n, s.runs j n = none → s'.runs j n = none) : Said s' τ' :=
  fun j n p' a' k o hp' u => by
    rcases hp : s.runs j n with _ | ⟨p, a⟩
    · cases hp'.symm.trans (d j n hp)
    · exact said_old m h pre hp hp' (e ▸ u)
theorem put_none {i n j m : _} {f : G.H → ℕ → Option (Past G × Status)} {x y} (hp : f i n = some x) (h : f j m = none) : put f i n y j m = none :=
  (put_ne _ _ (by rintro ⟨rfl, rfl⟩; cases hp.symm.trans h)).trans h
theorem Step.said {c r} (k : Step C C' X s τ c r s' τ') (m : Move C X s s') (h : Said s τ) : Said s' τ' := by
  have pre := k.prefix
  cases k with
  | start i x priv y rid o p s₁ hx hs _ ha hp e =>
    subst e
    intro j n q a k o' hq u
    rcases put_cases s.runs i (s.salts.count i) (some (p, .live)) j n with ⟨rfl, rfl, v⟩ | ⟨v, v'⟩
    · cases v.symm.trans hq
      simp only [Pub.say, Pub.begun, Pub.hashed, put_self, List.nil_append] at u
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ o = o' := by rcases k with _ | k <;> simp_all
      have := (m.base'.runs _ _ _ _ hq).shaped.self
      rw [show p.L.taken = 0 by rw [hp]; rfl] at this
      rw [← this]; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact said_old m h pre (v'.symm.trans hq) hq ((congrArg (·[k]?) ((put_ne _ _ v).trans (put_ne _ _ v))).symm.trans u)
  | undue i n e p hp | failed i n e p _ hp => exact said_same m h pre rfl fun _ _ => put_none hp
  | stopped i n e p _ s₁ hp _ _ k => rw [k.frame] at m ⊢; exact said_same m h pre rfl fun _ _ => put_none hp
  | later i n e p _ L s₁ s₂ o hp d _ k _ e' | first i n e p _ L s₁ s₂ o r hp d _ k fin e' f =>
    subst e'; rw [k.frame] at m pre ⊢; exact said_same m h pre rfl fun _ _ => put_none hp
  | sent i n e p _ L s₁ o s₂ hp d _ kk ne e' =>
    subst e'; obtain ⟨-, rd, -, -, tk⟩ := kk.next; rw [kk.frame] at m pre ⊢
    intro j n' q a k o' hq u
    change (put s.said i n (s.said i n ++ [o]) j n')[k]? = _ at u
    rcases put_cases s.runs i n (some (p.next L, .live)) j n' with ⟨rfl, rfl, v⟩ | ⟨v, v'⟩
    · cases v.symm.trans hq
      rw [put_self] at u
      rcases lt_or_ge k (s.said j n').length with c | c
      · exact said_old m h pre hp hq (by rwa [List.getElem?_append_left c] at u)
      · have b := m.base.runs _ _ _ _ hp; have b' := m.base'.runs _ _ _ _ hq
        have l := (List.getElem?_eq_some_iff.1 u).1
        have : p.L.taken ≠ p.L.levels + 4 := fun x => by cases b.stage.2.2 x
        have : k = (p.next L).L.taken := by have := b.said; have := b.stage.1; simp at l; change k = L.taken; omega
        rw [List.getElem?_append_right c] at u
        obtain rfl : o = o' := by rcases w : k - (s.said j n').length with _ | w <;> simp_all
        rw [this, ← b'.shaped.self]; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
    · exact said_old m h pre (v'.symm.trans hq) hq (by rwa [put_ne _ _ v] at u)
  | _ => exact said_same m h pre rfl fun _ _ => id
theorem Reach.lined {z τ} (h : Reach C C' X z τ) : ¬ z.clash → Lined z τ ∧ Said z τ :=
  h.steps (I := fun z τ => ¬ z.clash → Lined z τ ∧ Said z τ) (fun _ => ⟨⟨by simp, by simp, by simp, by simp⟩, by simp [Said]⟩)
    fun _ _ _ _ _ _ r b k w =>
      have w' := fun u => w (k.grows.clash u)
      have m := k.move r.base (r.clean w') w
      ⟨k.lined m w (b w').1, k.said m (b w').2⟩

theorem Reach.facts {z τ} (h : Reach C C' X z τ) (w : ¬ z.clash) : Facts C X z τ := by
  have b := h.base; have c := h.clean w; obtain ⟨l, sd⟩ := h.lined w
  have pr := List.pairwise_iff_getElem.1 l.pair
  refine ⟨fun j n p a e => ?_, b.run, fun rid j l p p' u v => ?_, fun j n p a l n' p' a' i i' u v => views c.apart (b.runs _ _ _ _ u) (b.runs _ _ _ _ v) i i',
    l.who, fun Pr S y m e => l.first _ e Pr S y m rfl, sd, fun i i' j p S p' S' u v x => ?_, fun i i' Pr S y Pr' S' y' j p l p' u v x y z => ?_,
    fun i i' le j p S j' p' S' u v x => ?_⟩
  · have r := b.runs _ _ _ _ e
    obtain ⟨x, y, a₁, a₂, a₃, -⟩ := r.named
    exact ⟨r.honest, ⟨c.named _ _ _ _ e, x, y, a₁, a₂, a₃⟩, r.known, ⟨r.shaped.self, r.shaped.seen, r.shaped.trail, r.shaped.zero, r.stage⟩, r.tabled.chain,
      r.shaped.kinds, r.tabled.form, r.shaped.clear, r.said⟩
  · obtain ⟨_, _, -, r⟩ := b.past u; obtain ⟨_, _, -, r'⟩ := b.past v
    exact same_prog c.apart r r' ((b.past_rid u).trans (b.past_rid v).symm)
  · rcases lt_trichotomy i i' with d | d | d
    · exact absurd x ((pr i i' i.2 i'.2 d).once j p S p' S' u v)
    · exact d
    · exact absurd (x.imp And.symm fun ⟨e, e', a, b⟩ => ⟨e', e, b, a⟩) ((pr i' i i'.2 i.2 d).once j p' S' p S u.symm v.symm)
  · rcases lt_trichotomy i i' with d | d | d
    · exact absurd z ((pr i i' i.2 i'.2 d).first _ _ _ _ _ _ _ _ _ _ u v x y)
    · exact d
    · exact absurd z.symm ((pr i' i i'.2 i.2 d).first _ _ _ _ _ _ _ _ _ _ v u y x)
  · rcases le.lt_or_eq with d | rfl
    · exact (pr i i' i.2 i'.2 d).grow _ _ _ _ _ _ u v x
    · cases u.symm.trans v; exact fun l q hq => ⟨q, hq, le_rfl⟩
theorem stepFacts : StepFacts := fun _ _ _ _ _ _ _ _ h w => h.facts w

end LargeTables.Engine
