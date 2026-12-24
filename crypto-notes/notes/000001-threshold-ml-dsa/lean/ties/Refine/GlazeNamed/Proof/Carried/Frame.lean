import Refine.GlazeNamed.Proof.Carried.Eval
/-! # A step touches one pool -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn Shelf rowOf)
variable {Y : Setup} {K : Funs Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

/-- The states hold the same on the pool id'. -/
abbrev Agree (id' : B32) (s s' : Y.S.State) : Prop :=
  s'.1.1.1.1.2.1.pools id' = s.1.1.1.1.2.1.pools id' ∧ s'.1.1.1.2 id' = s.1.1.1.2 id' ∧ s'.1.1.2.1 id' = s.1.1.2.1 id' ∧
    s'.1.1.2.2 id' = s.1.1.2.2 id' ∧ (∀ n, s'.1.1.1.1.2.2.seed (id', n) = s.1.1.1.1.2.2.seed (id', n) ∧ s'.1.2.listed (id', n) = s.1.2.listed (id', n) ∧
      s'.1.2.drawn (id', n) = s.1.2.drawn (id', n)) ∧ (id' ∈ s'.2.centred ↔ id' ∈ s.2.centred) ∧ ∀ n, s'.2.views (id', n) = s.2.views (id', n)
theorem Agree.refl (id : B32) (s : Y.S.State) : Agree id s s := ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, .rfl, fun _ => rfl⟩
/-- The state s' differs from s in the pool id alone. -/
structure Beside (id : B32) (s s' : Y.S.State) : Prop where
  keys : s'.1.1.1.1.1 = s.1.1.1.1.1 ∧ s'.1.1.1.1.2.2.key = s.1.1.1.1.2.2.key ∧ s'.1.1.1.1.2.2.pair = s.1.1.1.1.2.2.pair
  files : s'.2.files = s.2.files
  rest : ∀ id' ≠ id, Agree id' s s'
theorem Beside.refl (id : B32) (s : Y.S.State) : Beside id s s := ⟨⟨rfl, rfl, rfl⟩, rfl, fun _ _ => .refl _ _⟩
/-- A step below the shelf that touches the pool id alone, with the shelf as it was. -/
theorem Beside.inner {id : B32} {s : Y.S.State} {s' : Y.Inner}
    (keys : s'.1.1.1.1 = s.1.1.1.1.1 ∧ s'.1.1.1.2.2.key = s.1.1.1.1.2.2.key ∧ s'.1.1.1.2.2.pair = s.1.1.1.1.2.2.pair)
    (rest : ∀ id' ≠ id, s'.1.1.1.2.1.pools id' = s.1.1.1.1.2.1.pools id' ∧ s'.1.1.2 id' = s.1.1.1.2 id' ∧ s'.1.2.1 id' = s.1.1.2.1 id' ∧
      s'.1.2.2 id' = s.1.1.2.2 id' ∧ ∀ n, s'.1.1.1.2.2.seed (id', n) = s.1.1.1.1.2.2.seed (id', n) ∧ s'.2.listed (id', n) = s.1.2.listed (id', n) ∧
        s'.2.drawn (id', n) = s.1.2.drawn (id', n)) : Beside id s (s', s.2) :=
  ⟨keys, rfl, fun j n => have ⟨a, b, c, d, e⟩ := rest j n; ⟨a, b, c, d, e, .rfl, fun _ => rfl⟩⟩
/-- The notes t' differ from t at the signer (i, a) and the pool id alone. -/
structure Renoted (i : Party Y.ρ) (a : Seat Y) (id : B32) (t t' : Notes Y) : Prop where
  pool : ∀ j a', (j, a') ≠ (i, a) → t'.pool j a' = t.pool j a'
  files : t'.files = t.files
  ready : ∀ j id', (j, id') ≠ (i, id) → ((j, id') ∈ t'.ready ↔ (j, id') ∈ t.ready)
  retired : ∀ j id' b, (j, id') ≠ (i, id) → ((id', j, b) ∈ t'.retired ↔ (id', j, b) ∈ t.retired)
  run : t.run ≤ t'.run
theorem Renoted.refl (i : Party Y.ρ) (a id) (t : Notes Y) : Renoted i a id t t :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, le_rfl⟩

theorem Pooled.beside {i j : Party Y.ρ} {a a' id file} {t t' : Notes Y} {s s' : Y.S.State} {σ} (h : Pooled K g j a' file t s σ)
    (n : Renoted i a id t t') (ne : (j, a') ≠ (i, a)) (b : Beside id s s') (other : ∀ B, t.pool j a' = some (id, B) → j ≠ i ∧ s' = s) :
    Pooled K g j a' file t' s' σ := by
  unfold Pooled at h ⊢
  rw [n.pool j a' ne]
  rcases e : t.pool j a' with _ | ⟨id', B⟩
  · rwa [e] at h
  rw [e] at h
  have far : (j, id') ≠ (i, id) := fun z => by cases z; exact (other B e).1 rfl
  have same : Agree id' s s' := if c : id' = id then by subst c; rw [(other B e).2]; exact .refl _ _ else b.rest id' c
  obtain ⟨h, r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, z⟩ := h
  refine ⟨h, r, m, same.1.trans a1, same.2.1.trans a2, same.2.2.1.trans a3, same.2.2.2.1.trans a4, a5, a6, a7, a8, a9, a10, a11, a12,
    same.2.2.2.2.2.1.trans a13, fun c k => (same.2.2.2.2.2.2 k).trans (a14 c k), ?_⟩
  rcases e' : σ.pool with _ | p <;> rw [e'] at z
  · exact ⟨z.1, z.2.1, z.2.2.1, fun c => z.2.2.2 ((n.ready _ _ far).1 c)⟩
  refine ⟨z.named, z.lengths, z.own, z.paths, z.lines, z.link, z.sent, ⟨z.tag.1, z.tag.2.1, z.tag.2.2.trans (n.ready _ _ far).symm⟩, z.early,
    fun b c => z.retired b ((n.retired _ _ b far).1 c), fun k hk => ?_⟩
  have := z.stages k hk
  rw [b.keys.1, b.keys.2.1, propext (n.retired _ _ k far)]
  have l (n) := (same.2.2.2.2.1 n).2.1
  have d (n) := (same.2.2.2.2.1 n).2.2
  have v := (same.2.2.2.2.1 k).1
  have w := same.2.2.2.2.2.2 k
  revert this
  cases p.state[k]! <;> cases h.stage k <;> simp only [AtStage, Stored, Sampled, l, d, v, w, imp_self]

/-- The relation after a move at the signer (i, a) that touches the pool id, which party i took, at this seat. -/
theorem Sim.frame {s s' : Hosted Y} {t t' : Notes Y} {c c' : Config Y.S} (h : Sim K g pub dealt s t c) {i a id σ'} (hi : HasSigner i a)
    (mine : ∀ a' B, HasSigner i a' → t.pool i a' = some (id, B) → a' = a)
    (signers : s'.signers = update s.signers i (update (s.signers i) a σ')) (files : s'.files = s.files)
    (file : ∀ j a', (j, a') ≠ (i, a) → s'.file j a' = s.file j a') (broke : s'.broke = false)
    (pub' : c'.log.pub = pub) (corrupt : ∀ j, c'.log.Corrupt j ↔ j ∈ Y.C) (ideal : c'.shared = s'.ideal) (asked : joinsOf c'.log = s'.asked)
    (answered : (answersOf c'.log).map (fun x => (str x.1, x.2)) = s'.answered)
    (started : ∀ j run x, c'.log.Started j run x → run < t'.run ∧ ∃ S M, M ∈ s'.approved ∧ x = .sign ⟨holding pub.1, S, [0, 0] ++ M, ()⟩)
    (others : ∀ j ≠ i, c'.state j = c.state j) (beside : Beside id (c.state i) (c'.state i)) (notes : Renoted i a id t t')
    (sizes : ∀ id, ∀ p ∈ s'.ideal.coins id, p.order.size < 2 ^ 16) (grows : ∀ j id, Took s.ideal j id → Took s'.ideal j id)
    (took : Took s'.ideal i id) (last : σ'.last = (s.signers i a).last ∨ σ'.last = some (str id))
    (coins : σ'.coins = none) (here : Pooled K g i a (s'.file i a) t' (c'.state i) σ') : Sim K g pub dealt s' t' c' := by
  have at' (j a') : s'.signers j a' = if (j, a') = (i, a) then σ' else s.signers j a' := by
    rw [signers]
    by_cases x : j = i
    · subst x; by_cases b : a' = a
      · subst b; simp
      · simp [b]
    · simp [x]
  have inj {a b : B32} (e : str a = str b) : a = b := List.ofFn_injective e
  refine ⟨broke, pub', corrupt, ideal, asked, answered, started, fun j => ?_, fun j hj => ?_, sizes, fun j hj id' w => ?_, fun j a' x hx => ?_,
    fun j a' hj => ?_⟩
  · by_cases x : j = i
    · subst x; rw [beside.keys.1, beside.keys.2.1, beside.keys.2.2]; exact h.keys j
    · rw [others j x]; exact h.keys j
  · rw [notes.files, files]
    by_cases x : j = i
    · subst x; rw [beside.files]; exact h.files j hj
    · rw [others j x]; exact h.files j hj
  · by_cases far : (j, id') = (i, id)
    · cases far; exact took
    refine grows _ _ (h.took j hj id' ?_)
    have rest : Agree id' (c.state j) (c'.state j) := if x : j = i then by subst x; exact beside.rest id' fun z => far (by rw [z])
      else by rw [others j x]; exact .refl _ _
    rcases w with c | c | ⟨b, c⟩ | ⟨a', c⟩ | c | ⟨b, c⟩
    · exact .inl (rest.1 ▸ c)
    · exact .inr (.inl ((notes.ready _ _ far).1 c))
    · exact .inr (.inr (.inl ⟨b, (notes.retired _ _ b far).1 c⟩))
    · rw [at'] at c
      split at c
      · rename_i e; cases e
        rcases last with l | l <;> rw [l] at c
        · exact .inr (.inr (.inr (.inl ⟨_, c⟩)))
        · exact (far (by rw [inj (Option.some.inj c)])).elim
      · exact .inr (.inr (.inr (.inl ⟨_, c⟩)))
    · exact .inr (.inr (.inr (.inr (.inl (rest.2.2.2.2.2.1.1 c)))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨b, rest.2.2.2.2.2.2 b ▸ c⟩))))
  · rw [at'] at hx
    split at hx
    · rcases last with l | l <;> rw [l] at hx
      · exact h.last _ _ x hx
      · cases hx; simp [str]
    · exact h.last _ _ x hx
  · rw [at']
    split
    · rename_i e; cases e; exact ⟨coins, here⟩
    rename_i ne
    refine ⟨(h.signers j a' hj).1, ?_⟩
    rw [file j a' ne]
    by_cases x : j = i
    · subst x
      exact (h.signers j a' hj).2.beside notes ne beside fun B e => (ne (by rw [mine a' B hj e])).elim
    · rw [others j x]
      exact (h.signers j a' hj).2.beside notes ne (.refl _ _) fun _ _ => ⟨x, rfl⟩
/-- A seat is fixed by its set and the order of a pool. -/
theorem seat_of_order {a a' : Seat Y} {b b' f f'} (e : a'.1 = a.1) (o : a'.order b' f' = a.order b f) : a' = a := by
  obtain ⟨S, x⟩ := a; obtain ⟨S', x'⟩ := a'
  cases e
  simp only [Seat.order, Order.mk.injEq] at o
  rcases x with _ | ⟨r, d⟩ <;> rcases x' with _ | ⟨r', d'⟩ <;> simp_all [Named.rowOf]
/-- A pool that the front noted belongs to one seat, and the party took its coins. -/
theorem Sim.noted {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim K g pub dealt s t c) {i a id B} (hi : HasSigner i a)
    (e : t.pool i a = some (id, B)) : (∀ a' B', HasSigner i a' → t.pool i a' = some (id, B') → a' = a) ∧ Took s.ideal i id := by
  have x := (h.signers i a hi).2
  rw [Pooled, e] at x
  obtain ⟨x, _, _, a1, -, -, -, a5, -, a7, -, -, -, -, a12, -⟩ := x
  refine ⟨fun a' B' hi' e' => ?_, h.took i hi.1 id (.inl (by rw [a1]; nofun))⟩
  have b := (h.signers i a' hi').2
  rw [Pooled, e'] at b
  obtain ⟨y, _, _, b1, -, -, -, b5, -, b7, -, -, -, -, b12, -⟩ := b
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  exact seat_of_order (b5.symm.trans a5) (b12.symm.trans ((b7.symm.trans a7).trans a12))
/-- The log after a step that neither starts a pool nor approves nor answers. -/
theorem Sim.logged {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim K g pub dealt s t c) (i run) (x : Y.S.In) (y st z) :
    let c' := stepped c i run (.inr x) y st z
    c'.log.pub = pub ∧ (∀ j, c'.log.Corrupt j ↔ j ∈ Y.C) ∧ (¬ (x matches .request ..) → joinsOf c'.log = s.asked) ∧
    (¬ (x matches .other (.answer .., _)) ∨ ¬ (y matches .inner (.inner (.response _), _)) →
      (answersOf c'.log).map (fun x => (str x.1, x.2)) = s.answered) ∧
    ∀ j run x, c'.log.Started j run x → c.log.Started j run x := by
  refine ⟨h.public, fun j => Iff.trans (by simp [stepped, Log.add, Log.Corrupt]) (h.corrupt j), fun n => ?_, fun n => ?_, ?_⟩
  · rw [← h.asked]; cases x <;> first | rfl | exact (n rfl).elim
  · rw [← h.answered]
    rcases x with _ | _ | ⟨x, _⟩ <;> try rfl
    cases x <;> try rfl
    rcases y with _ | ⟨y, o⟩ <;> try rfl
    cases y <;> try rfl
    rename_i y; cases y <;> first | rfl | (rcases n with n | n <;> exact (n rfl).elim)
  · rintro j run x ⟨o, n, e⟩
    exact ⟨o, n, by simpa [stepped, Log.add] using e⟩
/-- A request that the front does not pass on, and that the text refuses with no change. -/
theorem Sim.same {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim K g pub dealt s t c) (i a) (l : List Bytes) :
    Sim K g pub dealt { s with signers := update s.signers i (update (s.signers i) a (s.signers i a)), approved := l ++ s.approved } t c := by
  rw [update_eq_self, update_eq_self]
  exact { h with started := fun j run x e => (h.started j run x e).imp_right fun ⟨S, M, a, b⟩ => ⟨S, M, List.mem_append_right _ a, b⟩ }
/-- The order of the host's call on a noted pool has the row, the name and the file of the pool. -/
theorem Sim.order {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim K g pub dealt s t c) {i a id B} (hi : HasSigner i a)
    (e : t.pool i a = some (id, B)) : a.order 0 (s.file i a) = { B with blocks := 0 } ∧ widths (c.state i).1 id = B.K := by
  have x := (h.signers i a hi).2
  rw [Pooled, e] at x
  obtain ⟨x, _, _, a1, -, -, -, -, -, a7, -, -, -, -, a12, -⟩ := x
  exact ⟨by rw [a12]; rfl, by rw [widths, a1, ← a7]; rfl⟩

end Refine.Glaze.Play
