import MoulinUnaided.Proof.Box.KeepBase
open Common
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G} {r of : ℕ} {j h : Party G} {u : Run G}

theorem Duo.Facts.of_waves (F : D.Facts O) (g : D.Grows D') (len : D'.2.length = D.2.length)
    (runs : D'.1.s.runs = D.1.s.runs) (told : D'.1.told = D.1.told) (member : D'.1.s.place = D.1.s.place)
    (recs : D'.1.s.stored = D.1.s.stored) (made : D'.1.s.made = D.1.s.made) (batches : D'.1.s.batches = D.1.s.batches)
    (hands : D'.1.s.reshares = D.1.s.reshares) (met : D'.1.s.met ≤ G.N)
    (tags : ∀ x ∈ D'.1.s.tags, x ∈ D.1.s.tags ∨ x.2.1 < D.1.s.runs.length ∧ (∃ ts m, .request ts m ∈ x.2.2.1) ∧
      x.2.2.2 = none ∧ ∀ l yq L, x.2.2.1 ≠ .opens l yq :: L)
    (keys : ∀ k ∈ D'.2, (∃ e, k.s = Moulin.Proof.keyOf e) ∧ (∀ x ∈ k.live, Common.image x.1.A k.s = x.2) ∧
      (∀ x ∈ k.runs, x.1 ≤ D'.1.s.runs.length) ∧ k.runs.length ≤ 1 + D'.1.s.reshares ∧
      (∀ x ∈ k.tries.blocks, x.1 < 8 * D'.1.s.runs.length) ∧ k.tries.blocks.length ≤ 8 * D'.1.s.batches ∧
      k.tries.mus.length + D'.1.s.hidden ≤ D'.1.s.met)
    (pooled : ∀ r P key j, D.1.s.runs[r]? = some (.batch P key) → lead P = some j →
      ∀ p ∈ (D.1.s.place r j).stage.pool, D'.Pooled O r key p)
    (started : ∀ a ∈ D'.1.s.requests, ∃ P key, D.1.s.runs[a.run]? = some (.batch P key))
    (waved : ∀ a ∈ D'.1.s.requests, ∀ P key, D.1.s.runs[a.run]? = some (.batch P key) → lead P = some a.party →
      D'.Waved O a key (D'.known O 0 a.run (.batch P key)))
    (apart : D'.1.s.requests.Pairwise fun a b => a.run = b.run → D.1.s.Leads a.run a.party → D.1.s.Leads b.run b.party →
      Disjoint a.took b.took)
    (signed : ∀ of, ∀ k ∈ D'.2[of]?, ∀ mu ∈ k.tries.mus, ∃ a ∈ D'.1.s.requests, D'.1.s.Signs a of ∧ a.mu = mu)
    (wavy : ∀ a ∈ D'.1.s.requests, ∃ ts m, .request ts m ∈ a.seen) : D'.Facts O := by
  have ld (r j) : D'.1.s.Leads r j ↔ D.1.s.Leads r j := by unfold State.Leads; rw [runs]
  have c := F.counts
  refine
    { counts := by dsimp only at c ⊢; rw [len, runs, made, batches, hands]; exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, met⟩
      keys := keys
      runs := fun r u e => by rw [runs] at e; exact (F.runs r u e).grows g (lt_runs e)
      recs := fun x hx => (F.recs x (recs ▸ hx)).grows g
      shaped := by rw [runs, told, member]; exact F.shaped
      serving := by simp only [ld, told, member]; exact F.serving
      pooled := by rw [runs, member]; exact pooled
      started := by rw [runs]; exact started
      waved := by rw [runs]; exact waved
      apart := by simp only [ld]; exact apart
      signed := signed
      tags := fun x hx => ?_
      plain := by rw [member]; exact F.plain
      wavy := wavy
      weights := fun h r P key ρ id l yq l' y yq' x e hl t => ?_
      seated := by simp only [ld, member]; exact F.seated
      guessed := by rw [runs, told, member]; exact fun r j d dw a u e l n s => g.found (F.guessed r j d dw a u e l n s)
      sound := ?_ }
  · rw [runs, member]
    exact (tags x hx).elim (F.tags x) fun y => ⟨y.1, .inl y.2.1⟩
  · rw [told]
    exact F.weights h r P key ρ id l yq l' y yq' x (runs ▸ e) hl ((tags _ t).resolve_right fun z => z.2.2.2 _ _ _ rfl)
  · obtain ⟨sig, S⟩ := F.sound
    refine ⟨sig, S.grows F g ?_ fun x hx => (tags x hx).imp_right (·.2.2.1)⟩
    simp only [ld, member]; exact S.stage

structure Duo.Still (D D' : Duo G) : Prop where
  box : D'.2 = D.2
  told : D'.1.told = D.1.told
  notes : D'.1.notes = D.1.notes
  runs : D'.1.s.runs = D.1.s.runs
  waves : D'.1.s.requests = D.1.s.requests
  made : D'.1.s.made = D.1.s.made
  batches : D'.1.s.batches = D.1.s.batches
  hands : D'.1.s.reshares = D.1.s.reshares
  met : D'.1.s.met = D.1.s.met
  tags : D.1.s.tags ⊆ D'.1.s.tags
  found : D.1.found ⊆ D'.1.found
theorem Duo.Still.holder (S : D.Still D') (of : ℕ) : D'.holder of = D.holder of := by unfold Duo.holder; rw [S.box]
theorem Duo.Still.grows (S : D.Still D') : D.Grows D' :=
  ⟨S.box ▸ le_rfl, fun of _ => by rw [S.holder]; exact ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => by rw [S.runs],
    fun _ _ => by rw [S.told], S.tags, S.found⟩
theorem Duo.Still.leads (S : D.Still D') (r j) : D'.1.s.Leads r j ↔ D.1.s.Leads r j := by unfold State.Leads; rw [S.runs]
theorem Duo.Still.pooled (S : D.Still D') {key p} (x : D.Pooled O r key p) : D'.Pooled O r key p :=
  x.congr (fun i _ => ⟨by unfold Duo.At; rw [S.holder]; exact id, by rw [S.notes]⟩) fun a ha e l =>
    .inr ⟨a, S.waves ▸ ha, e, (S.leads ..).1 l, rfl⟩
namespace Keep
theorem written {M M' : ℕ → Party G → PartyRun G} {a : PartyRun G} (e : M' = update M r (update (M r) j a)) (r' j') :
    r' = r ∧ j' = j ∧ M' r' j' = a ∨ ¬ (r' = r ∧ j' = j) ∧ M' r' j' = M r' j' := by
  subst e
  by_cases hr : r' = r
  · subst hr
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hr]
end Keep

theorem Duo.Facts.of_member (F : D.Facts O) (S : D.Still D') (e : D.1.s.runs[r]? = some u) {a : PartyRun G} {x : Option Moulin.F}
    (member : D'.1.s.place = update D.1.s.place r (update (D.1.s.place r) j a))
    (tags : ∀ t ∈ D'.1.s.tags, t ∈ D.1.s.tags ∨ t = (j, r, a.seen, x))
    (recs : ∀ y ∈ D'.1.s.stored, y ∈ D.1.s.stored ∨ D.Has O y.2)
    (shaped : a.Shaped (D.1.told r) (O (.tie u.sid (D.1.told r).ω)) u)
    (serving : ∀ d dw p, lead u.parties = some j → a.stage = .serving d dw p → d.v = (D.1.told r).d.v)
    (pooled : ∀ P key, u = .batch P key → lead P = some j → ∀ p ∈ a.stage.pool, D.Pooled O r key p)
    (longer : (D.1.s.place r j).seen.length ≤ a.seen.length) (plain : ∀ ts m, .request ts m ∉ a.seen)
    (weights : ∀ P key ρ id l yq l' y yq' z, u = .reshare P key ρ id → a.seen = [.opens l yq, .coms l', .opened y yq', z] →
      omegaOf y = (D.1.told r).ω)
    (seated : lead u.parties = some j → ¬ (a.stage matches .waiting | .listed ..))
    (guessed : ∀ d dw b, lead u.parties = some j → ¬ (u matches .keygen ..) → a.seen.getLast? = some (.sums d dw b) →
      (u.of, guess (d - (D.1.told r).d)) ∈ D'.1.found)
    (sound : ∃ sig, D'.Sound O sig) : D'.Facts O := by
  have g := S.grows
  have same {r' : ℕ} {u'} (e' : D'.1.s.runs[r']? = some u') : D.1.s.runs[r']? = some u' := S.runs ▸ e'
  have one {u'} (e' : D'.1.s.runs[r]? = some u') : u' = u := Option.some.inj ((same e').symm.trans e)
  have ld (l : D'.1.s.Leads r j) : lead u.parties = some j := (State.leads_iff e).1 ((S.leads ..).1 l)
  refine
    { counts := by dsimp only; rw [S.box, S.runs, S.made, S.batches, S.hands, S.met]; exact F.counts
      keys := by rw [S.box, S.runs, S.batches, S.hands, S.met, F.hidden g S.waves]; exact F.keys
      runs := fun r u e => (F.runs r u (same e)).grows g (lt_runs (same e))
      recs := fun y hy => ((recs y hy).elim (F.recs y) id).grows g
      shaped := fun r' u' e' j' => ?_
      serving := fun r' j' d dw p l st => ?_
      pooled := fun r' P key j' e' l p hp => S.pooled ?_
      started := by rw [S.waves, S.runs]; exact F.started
      waved := fun b hb P key e' l => ?_
      apart := by simp only [S.leads, S.waves]; exact F.apart
      signed := fun of k hk mu hm => ?_
      tags := fun t ht => ?_
      plain := fun r' j' => ?_
      wavy := S.waves ▸ F.wavy
      weights := fun h r' P key ρ id l yq l' y yq' z e' hl t => ?_
      seated := fun r' j' l => ?_
      guessed := fun r' j' d dw b u' e' l n st => ?_
      sound := sound }
  · rw [S.told]
    rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w]
    · exact one e' ▸ shaped
    · exact F.shaped r' u' (same e') j'
  · rw [S.told]
    rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w] at st
    · exact serving d dw p (ld l) st
    · exact F.serving r' j' d dw p ((S.leads ..).1 l) st
  · rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w] at hp
    · exact pooled P key (one e').symm l p hp
    · exact F.pooled r' P key j' (same e') l p hp
  · rw [S.waves] at hb
    exact (F.waved b hb P key (same e') l).grows g (F.wave_lt hb) (F.has (same e')).lt fun i _ =>
      ⟨by rw [S.holder], by rw [S.notes]⟩
  · obtain ⟨b, hb, y, z⟩ := F.signed of k (S.box ▸ hk) mu hm
    exact ⟨b, S.waves ▸ hb, g.signs y, z⟩
  · rw [S.runs]
    rcases tags t ht with ht | rfl
    · refine ⟨(F.tags t ht).1, (F.tags t ht).2.imp_right fun y => y.trans ?_⟩
      rcases written member t.2.1 t.1 with ⟨e1, e2, w⟩ | ⟨-, w⟩ <;> rw [w]
      rw [e1, e2]; exact longer
    · refine ⟨lt_runs e, .inr ?_⟩
      rcases written member r j with ⟨-, -, w⟩ | ⟨n, -⟩
      · exact (congrArg (·.seen.length) w).ge
      · exact absurd ⟨rfl, rfl⟩ n
  · rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w]
    · exact plain
    · exact F.plain r' j'
  · rw [S.told]
    rcases tags _ t with t | t
    · exact F.weights h r' P key ρ id l yq l' y yq' z (same e') hl t
    · simp only [Prod.mk.injEq] at t
      obtain ⟨-, rfl, t, -⟩ := t
      exact weights P key ρ id l yq l' y yq' z (one e').symm t.symm
  · rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w]
    · exact seated (ld l)
    · exact F.seated r' j' ((S.leads ..).1 l)
  · rw [S.told]
    rcases written member r' j' with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w] at st
    · cases one e'; exact guessed d dw b l n st
    · exact S.found (F.guessed r' j' d dw b u' (same e') l n st)

theorem Duo.Facts.of_same (F : D.Facts O) (S : D.Still D') (member : D'.1.s.place = D.1.s.place)
    (tags : D'.1.s.tags = D.1.s.tags) (recs : D'.1.s.stored = D.1.s.stored) : D'.Facts O :=
  have g := S.grows
  F.of_waves g (by rw [S.box]) S.runs S.told member recs S.made S.batches S.hands (S.met ▸ F.counts.2.2.2.2.2)
    (fun _ hx => .inl (tags ▸ hx)) (by rw [S.box, S.runs, S.batches, S.hands, S.met, F.hidden g S.waves]; exact F.keys)
    (fun r P key j e l p hp => S.pooled (F.pooled r P key j e l p hp)) (S.waves ▸ F.started)
    (fun b hb P key e l => (F.waved b (S.waves ▸ hb) P key e l).grows g (lt_runs e) (F.has e).lt fun i _ =>
      ⟨by rw [S.holder], by rw [S.notes]⟩)
    (S.waves ▸ F.apart) (fun of k hk mu hm => let ⟨b, hb, y, z⟩ := F.signed of k (S.box ▸ hk) mu hm
      ⟨b, S.waves ▸ hb, g.signs y, z⟩) (S.waves ▸ F.wavy)
end MoulinUnaided.Box
