import Refine.Glaze.Proof.Carried.Eval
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}

/-- The state s' differs from s in the pool id alone. -/
structure Beside (id : B32) (s s' : Y.S.State) : Prop where
  keys : s'.1.1.1.1 = s.1.1.1.1 ∧ s'.1.1.1.2.2.key = s.1.1.1.2.2.key ∧ s'.1.1.1.2.2.pair = s.1.1.1.2.2.pair
  rest : ∀ id' ≠ id, s'.1.1.1.2.1.pools id' = s.1.1.1.2.1.pools id' ∧ s'.1.1.2 id' = s.1.1.2 id' ∧ s'.1.2.1 id' = s.1.2.1 id' ∧
    s'.1.2.2 id' = s.1.2.2 id' ∧ ∀ n, s'.1.1.1.2.2.seed (id', n) = s.1.1.1.2.2.seed (id', n) ∧ s'.2.listed (id', n) = s.2.listed (id', n) ∧
      s'.2.drawn (id', n) = s.2.drawn (id', n)
theorem Beside.refl (id : B32) (s : Y.S.State) : Beside id s s := ⟨⟨rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩⟩
/-- The notes t' differ from t at the signer (i, S) and the pool id alone. -/
structure Renoted (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (id : B32) (t t' : Notes Y) : Prop where
  pool : ∀ j S', (j, S') ≠ (i, S) → t'.pool j S' = t.pool j S'
  ready : ∀ j id', (j, id') ≠ (i, id) → ((j, id') ∈ t'.ready ↔ (j, id') ∈ t.ready)
  retired : ∀ j id' b, (j, id') ≠ (i, id) → ((id', j, b) ∈ t'.retired ↔ (id', j, b) ∈ t.retired)
  run : t.run ≤ t'.run
theorem Renoted.refl (i : Party Y.ρ) (S id) (t : Notes Y) : Renoted i S id t t := ⟨fun _ _ _ => rfl, fun _ _ _ => .rfl, fun _ _ _ _ => .rfl, le_rfl⟩

theorem Pooled.beside {i j : Party Y.ρ} {S S' id} {t t' : Notes Y} {s s' : Y.S.State} {σ} (h : Pooled g j S' t s σ) (n : Renoted i S id t t')
    (ne : (j, S') ≠ (i, S)) (b : Beside id s s') (other : ∀ B, t.pool j S' = some (id, B) → j ≠ i ∧ s' = s) : Pooled g j S' t' s' σ := by
  unfold Pooled at h ⊢
  rw [n.pool j S' ne]
  rcases e : t.pool j S' with _ | ⟨id', B⟩
  · rwa [e] at h
  rw [e] at h
  have far : (j, id') ≠ (i, id) := fun z => by cases z; exact (other B e).1 rfl
  have same : s'.1.1.1.2.1.pools id' = s.1.1.1.2.1.pools id' ∧ s'.1.1.2 id' = s.1.1.2 id' ∧ s'.1.2.1 id' = s.1.2.1 id' ∧
      s'.1.2.2 id' = s.1.2.2 id' ∧ ∀ n, s'.1.1.1.2.2.seed (id', n) = s.1.1.1.2.2.seed (id', n) ∧ s'.2.listed (id', n) = s.2.listed (id', n) ∧
      s'.2.drawn (id', n) = s.2.drawn (id', n) := by
    by_cases c : id' = id
    · subst c; rw [(other B e).2]; exact ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
    · exact b.rest id' c
  obtain ⟨h, r, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, z⟩ := h
  refine ⟨h, r, m, same.1.trans a1, same.2.1.trans a2, same.2.2.1.trans a3, same.2.2.2.1.trans a4, a5, a6, a7, a8, a9, a10, a11, ?_⟩
  rcases e' : σ.pool with _ | p <;> rw [e'] at z
  · exact ⟨z.1, z.2.1, z.2.2.1, fun c => z.2.2.2 ((n.ready _ _ far).1 c)⟩
  refine ⟨z.named, z.lengths, z.own, z.paths, z.lines, z.link, z.sent, ⟨z.tag.1, z.tag.2.1, z.tag.2.2.trans (n.ready _ _ far).symm⟩, z.early,
    fun b c => z.retired b ((n.retired _ _ b far).1 c), fun k hk => ?_⟩
  have := z.stages k hk
  rw [b.keys.1, b.keys.2.1, propext (n.retired _ _ k far)]
  have l (n) := (same.2.2.2.2 n).2.1
  have d (n) := (same.2.2.2.2 n).2.2
  have v := (same.2.2.2.2 k).1
  revert this
  cases p.state[k]! <;> cases h.stage k <;> simp only [AtStage, Stored, Sampled, l, d, v, imp_self]

/-- The relation after a move at the signer (i, S) that touches the pool id, which party i took, for the set S. -/
theorem Sim.frame {s s' : Hosted Y} {t t' : Notes Y} {c c' : Config Y.S} (h : Sim g pub dealt s t c) {i S id σ'} (hi : HasSigner i S)
    (mine : ∀ S' B, HasSigner i S' → t.pool i S' = some (id, B) → S' = S)
    (signers : s'.signers = update s.signers i (update (s.signers i) S σ')) (broke : s'.broke = false)
    (pub' : c'.log.pub = pub) (corrupt : ∀ j, c'.log.Corrupt j ↔ j ∈ Y.C) (ideal : c'.shared = s'.ideal) (asked : joinsOf c'.log = s'.asked)
    (answered : (answersOf c'.log).map (fun x => (str x.1, x.2)) = s'.answered)
    (started : ∀ j run x, c'.log.Started j run x → run < t'.run ∧ ∃ S M, M ∈ s'.approved ∧ x = .sign ⟨holding pub.1, S, [0, 0] ++ M, ()⟩)
    (others : ∀ j ≠ i, c'.state j = c.state j) (beside : Beside id (c.state i) (c'.state i)) (notes : Renoted i S id t t')
    (sizes : ∀ id, ∀ p ∈ s'.ideal.coins id, p.blocks * Y.ρ.K < 2 ^ 16) (grows : ∀ j id, Took s.ideal j id → Took s'.ideal j id)
    (took : Took s'.ideal i id) (last : σ'.last = (s.signers i S).last ∨ σ'.last = some (str id))
    (coins : σ'.coins = none) (here : Pooled g i S t' (c'.state i) σ') : Sim g pub dealt s' t' c' := by
  have at' (j S') : s'.signers j S' = if (j, S') = (i, S) then σ' else s.signers j S' := by
    rw [signers]
    by_cases a : j = i
    · subst a; by_cases b : S' = S
      · subst b; simp
      · simp [b]
    · simp [a]
  have inj {a b : B32} (e : str a = str b) : a = b := List.ofFn_injective e
  refine ⟨broke, pub', corrupt, ideal, asked, answered, started, fun j => ?_, sizes, fun j hj id' c => ?_, fun j S' x hx => ?_, fun j S' hj => ?_⟩
  · by_cases a : j = i
    · subst a; rw [beside.keys.1, beside.keys.2.1, beside.keys.2.2]; exact h.keys j
    · rw [others j a]; exact h.keys j
  · by_cases far : (j, id') = (i, id)
    · cases far; exact took
    refine grows _ _ (h.took j hj id' ?_)
    rcases c with c | c | ⟨b, c⟩ | ⟨S', c⟩
    · left
      by_cases a : j = i
      · subst a; rwa [(beside.rest id' fun z => far (by rw [z])).1] at c
      · rwa [others j a] at c
    · exact .inr (.inl ((notes.ready _ _ far).1 c))
    · exact .inr (.inr (.inl ⟨b, (notes.retired _ _ b far).1 c⟩))
    · rw [at'] at c
      split at c
      · rename_i e; cases e
        rcases last with l | l <;> rw [l] at c
        · exact .inr (.inr (.inr ⟨_, c⟩))
        · exact (far (by rw [inj (Option.some.inj c)])).elim
      · exact .inr (.inr (.inr ⟨_, c⟩))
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
    refine ⟨(h.signers j S' hj).1, ?_⟩
    by_cases a : j = i
    · subst a
      exact (h.signers j S' hj).2.beside notes ne beside fun B e => (ne (by rw [mine S' B hj e])).elim
    · rw [others j a]
      exact (h.signers j S' hj).2.beside notes ne (.refl _ _) fun _ _ => ⟨a, rfl⟩
/-- A pool that the front noted belongs to one set, and the party took its coins. -/
theorem Sim.noted {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim g pub dealt s t c) {i S id B} (hi : HasSigner i S)
    (e : t.pool i S = some (id, B)) : (∀ S' B', HasSigner i S' → t.pool i S' = some (id, B') → S' = S) ∧ Took s.ideal i id := by
  have a := (h.signers i S hi).2
  rw [Pooled, e] at a
  obtain ⟨x, _, _, a1, -, -, -, a5, -⟩ := a
  refine ⟨fun S' B' hi' e' => ?_, h.took i hi.1 id (.inl (by rw [a1]; nofun))⟩
  have b := (h.signers i S' hi').2
  rw [Pooled, e'] at b
  obtain ⟨y, _, _, b1, -, -, -, b5, -⟩ := b
  rw [← b5, ← a5, Option.some.inj (a1.symm.trans b1)]
/-- The log after a step that neither starts a pool nor approves nor answers. -/
theorem Sim.logged {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim g pub dealt s t c) (i run) (x : Y.S.In) (y st z) :
    let c' := stepped c i run (.inr x) y st z
    c'.log.pub = pub ∧ (∀ j, c'.log.Corrupt j ↔ j ∈ Y.C) ∧ (¬ (x.1 matches .pool1 ..) → joinsOf c'.log = s.asked) ∧
    (¬ (x.1 matches .answer ..) ∨ ¬ (y.1 matches .inner (.response _)) → (answersOf c'.log).map (fun x => (str x.1, x.2)) = s.answered) ∧
    ∀ j run x, c'.log.Started j run x → c.log.Started j run x := by
  refine ⟨h.public, fun j => Iff.trans (by simp [stepped, Log.add, Log.Corrupt]) (h.corrupt j), fun n => ?_, fun n => ?_, ?_⟩
  · rw [← h.asked]; obtain ⟨x, _⟩ := x; cases x <;> first | rfl | exact (n rfl).elim
  · rw [← h.answered]; obtain ⟨x, _⟩ := x; obtain ⟨y, _⟩ := y
    cases x <;> try rfl
    cases y <;> try rfl
    rename_i y; cases y <;> first | rfl | (rcases n with n | n <;> exact (n rfl).elim)
  · rintro j run x ⟨o, n, e⟩
    exact ⟨o, n, by simpa [stepped, Log.add] using e⟩
/-- A request that the front does not pass on, and that the text refuses with no change. -/
theorem Sim.same {s : Hosted Y} {t : Notes Y} {c : Config Y.S} (h : Sim g pub dealt s t c) (i S) (l : List Bytes) :
    Sim g pub dealt { s with signers := update s.signers i (update (s.signers i) S (s.signers i S)), approved := l ++ s.approved } t c := by
  rw [update_eq_self, update_eq_self]
  exact { h with started := fun j run x e => (h.started j run x e).imp_right fun ⟨S, M, a, b⟩ => ⟨S, M, List.mem_append_right _ a, b⟩ }

end Refine.Glaze.Play
