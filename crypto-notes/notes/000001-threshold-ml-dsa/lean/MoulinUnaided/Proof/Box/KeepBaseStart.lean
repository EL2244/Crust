import MoulinUnaided.Proof.Box.KeepBaseFrame
open Common
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common MoulinUnaided.Box.Keep
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {D D' : Duo G} {r of : ℕ} {j h : Party G} {u : Run G}

def Stage.First : Stage G → Prop | .idle | .made .. | .entered .. | .resharing .. | .waiting => True | _ => False
theorem Keep.appended {l : List (Run G)} {u' : Run G} (e : (l ++ [u])[r]? = some u') :
    l[r]? = some u' ∨ r = l.length ∧ u' = u := by
  rcases lt_trichotomy r l.length with h | rfl | h
  · exact .inl ((List.getElem?_append_left h).symm.trans e)
  · exact .inr ⟨rfl, by simpa using e.symm⟩
  · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e

theorem Duo.Facts.of_start (F : D.Facts O) (g : D.Grows D') {st : Party G → Stage G} (runs : D'.1.s.runs = D.1.s.runs ++ [u])
    (member : D'.1.s.place = update D.1.s.place D.1.s.runs.length fun j => ⟨[], st j⟩)
    (waves : D'.1.s.requests = D.1.s.requests) (tags : D'.1.s.tags = D.1.s.tags) (recs : D'.1.s.stored = D.1.s.stored)
    (notes : ∀ r < D.1.s.runs.length, D'.1.notes r = D.1.notes r)
    (tries : ∀ of < D.2.length, ∀ r < D.1.s.runs.length, ∀ i : Tn,
      (D'.holder of).tries.get (blockNo r i) i.2 = (D.holder of).tries.get (blockNo r i) i.2)
    (mus : ∀ of : ℕ, ∀ k ∈ D'.2[of]?, ∀ mu ∈ k.tries.mus, ∃ k' ∈ D.2[of]?, mu ∈ k'.tries.mus)
    (counts : D'.2.length = D'.1.s.made ∧ D'.1.s.runs.length = D'.1.s.made + D'.1.s.batches + D'.1.s.reshares ∧
      D'.1.s.made ≤ G.R ∧ D'.1.s.batches ≤ G.B ∧ D'.1.s.reshares ≤ G.Rh ∧ D'.1.s.met ≤ G.N)
    (keys : ∀ k ∈ D'.2, (∃ e, k.s = Moulin.Proof.keyOf e) ∧ (∀ x ∈ k.live, Common.image x.1.A k.s = x.2) ∧
      (∀ x ∈ k.runs, x.1 ≤ D'.1.s.runs.length) ∧ k.runs.length ≤ 1 + D'.1.s.reshares ∧
      (∀ x ∈ k.tries.blocks, x.1 < 8 * D'.1.s.runs.length) ∧ k.tries.blocks.length ≤ 8 * D'.1.s.batches ∧
      k.tries.mus.length + D.1.s.hidden ≤ D'.1.s.met)
    (ran : D'.Ran O D.1.s.runs.length u) (shaped : ∀ j t g, (⟨[], st j⟩ : PartyRun G).Shaped t g u) (first : ∀ j, (st j).First)
    (seated : ∀ j, lead u.parties = some j → st j ≠ .waiting)
    (pooled : ∀ P key j, u = .batch P key → lead P = some j → ∀ p ∈ (st j).pool, D'.Pooled O D.1.s.runs.length key p) :
    D'.Facts O := by
  have old {r : ℕ} (e : r ≠ D.1.s.runs.length) : D'.1.s.place r = D.1.s.place r := by rw [member, update_of_ne e]
  have new (j) : D'.1.s.place D.1.s.runs.length j = ⟨[], st j⟩ := by rw [member, update_self]
  have split {r : ℕ} {u'} (e : D'.1.s.runs[r]? = some u') :
      D.1.s.runs[r]? = some u' ∨ r = D.1.s.runs.length ∧ u' = u := appended (runs ▸ e)
  have back {a : Request G} (ha : a ∈ D.1.s.requests) {u'} (e : D'.1.s.runs[a.run]? = some u') : D.1.s.runs[a.run]? = some u' :=
    (g.runs _ (F.wave_lt ha)).symm.trans e
  obtain ⟨sig, S⟩ := F.sound
  refine
    { counts := counts
      keys := by rw [F.hidden g waves]; exact keys
      runs := fun r u' e => ?_
      recs := fun y hy => (F.recs y (recs ▸ hy)).grows g
      shaped := fun r u' e j => ?_
      serving := fun r j d dw p ⟨u', e, l⟩ s => ?_
      pooled := fun r P key j e l p hp => ?_
      started := fun a ha => let ⟨P, key, e⟩ := F.started a (waves ▸ ha); ⟨P, key, g.run e⟩
      waved := fun a ha P key e l => ?_
      apart := ?_
      signed := fun of k hk mu hm => ?_
      tags := fun t ht => ?_
      plain := fun r j => ?_
      wavy := waves ▸ F.wavy
      weights := fun h r P key ρ id l yq l' y yq' z e hl t => ?_
      seated := fun r j ⟨u', e, l⟩ => ?_
      guessed := fun r j d dw b u' e l n s => ?_
      sound := ⟨sig, S.grows F g (fun r i y σ k s n => ?_) fun x hx => .inl (tags ▸ hx)⟩ }
  · rcases split e with e | ⟨rfl, rfl⟩
    · exact (F.runs r u' e).grows g (lt_runs e)
    · exact ran
  · rcases split e with e | ⟨rfl, rfl⟩
    · rw [old (lt_runs e).ne, g.told r (lt_runs e)]; exact F.shaped r u' e j
    · rw [new]; exact shaped ..
  · rcases split e with e | ⟨rfl, rfl⟩
    · rw [old (lt_runs e).ne] at s
      rw [g.told r (lt_runs e)]; exact F.serving r j d dw p ⟨u', e, l⟩ s
    · rw [new] at s
      exact absurd (first j) (by rw [show st j = _ from s]; exact id)
  · rcases split e with e | ⟨rfl, e2⟩
    · rw [old (lt_runs e).ne] at hp
      refine (F.pooled r P key j e l p hp).congr (fun i _ => ⟨?_, by rw [notes r (lt_runs e)]⟩) fun a ha e' l' =>
        .inr ⟨a, waves ▸ ha, e', (g.leads (lt_runs e)).1 l', rfl⟩
      unfold Duo.At; rw [tries _ (F.has e).lt r (lt_runs e)]; exact id
    · rw [new] at hp; exact pooled P key j e2.symm l p hp
  · rw [waves] at ha
    exact (F.waved a ha P key (back ha e) l).grows g (F.wave_lt ha) (F.has (back ha e)).lt fun i _ =>
      ⟨tries _ (F.has (back ha e)).lt _ (F.wave_lt ha) i, by rw [notes _ (F.wave_lt ha)]⟩
  · rw [waves]
    exact F.apart.imp_of_mem fun ha hb y e l l' => y e ((g.leads (F.wave_lt ha)).1 l) ((g.leads (F.wave_lt hb)).1 l')
  · obtain ⟨k', hk', hm'⟩ := mus of k hk mu hm
    obtain ⟨b, hb, y, z⟩ := F.signed of k' hk' mu hm'
    exact ⟨b, waves ▸ hb, g.signs y, z⟩
  · rw [tags] at ht
    have lt := (F.tags t ht).1
    rw [old lt.ne, runs, List.length_append]
    exact ⟨by omega, (F.tags t ht).2⟩
  · by_cases e : r = D.1.s.runs.length
    · subst e; rw [new]; simp
    · rw [old e]; exact F.plain r j
  · rw [tags] at t
    have lt := (F.tags _ t).1
    rw [g.told r lt]
    exact F.weights h r P key ρ id l yq l' y yq' z ((g.runs r lt).symm.trans e) hl t
  · rcases split e with e | ⟨rfl, rfl⟩
    · rw [old (lt_runs e).ne]; exact F.seated r j ⟨u', e, l⟩
    · rw [new]
      have := first j; have := seated j l
      clear keys
      cases hs : st j <;> simp_all [Stage.First]
  · rcases split e with e | ⟨rfl, rfl⟩
    · rw [old (lt_runs e).ne] at s
      rw [g.told r (lt_runs e)]; exact g.found (F.guessed r j d dw b u' e l n s)
    · rw [new] at s; cases s
  · by_cases e : r = D.1.s.runs.length
    · subst e; rw [new] at s
      exact absurd (first i) (by rw [show st i = _ from s]; exact id)
    · rw [old e] at s ⊢
      exact S.stage r i y σ k s fun ⟨u', e', l⟩ => n ⟨u', g.run e', l⟩

theorem Duo.Sound.reset {sig} (S : D.Sound O sig) (F : D.Facts O) {L : Seen G} (plain : ∀ ts m, .request ts m ∉ L)
    (longer : (D.1.s.place r j).seen.length < L.length) (σ : Moulin.F) : ∃ sig', D.Sound O sig' ∧ sig' j r L = σ := by
  refine ⟨fun i r' L' => if i = j ∧ r' = r ∧ L' = L then σ else sig i r' L', ⟨?_, ?_, ?_⟩, by simp⟩
  · intro r' i y σ' k s n
    rw [if_neg, ← S.stage r' i y σ' k s n]
    rintro ⟨rfl, rfl, e⟩
    rw [e] at longer; omega
  · intro i r' l L' σ' t n
    rw [if_neg, ← S.opened i r' l L' σ' t n]
    rintro ⟨rfl, rfl, rfl⟩
    have := F.short t (by simpa using plain)
    simp only [List.length_cons] at this; omega
  · intro h r' l L' σ' t u' e hl
    obtain ⟨y, z⟩ := S.lead h r' l L' σ' t u' e hl
    refine ⟨y, ?_⟩
    rwa [sum_congr rfl fun i hi => if_neg ?_]
    rintro ⟨rfl, rfl, rfl⟩
    have := F.short (y i (mem_of_mem_erase hi)) plain
    omega
theorem Duo.Sound.step {sig} (S : D.Sound O sig) (F : D.Facts O) (T : D.Still D') {a : PartyRun G}
    (member : D'.1.s.place = update D.1.s.place r (update (D.1.s.place r) j a))
    (tags : ∀ t ∈ D'.1.s.tags, t ∈ D.1.s.tags ∨ t.2.2.2 = none)
    (stage : ∀ y σ k, a.stage = .coms y σ k → ¬ D.1.s.Leads r j → σ = sig j r a.seen) : D'.Sound O sig :=
  S.grows F T.grows (fun r' i y σ k s n => by
    rw [T.leads] at n
    rcases written member r' i with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w] at s ⊢
    · exact stage y σ k s n
    · exact S.stage r' i y σ k s n) tags
theorem Duo.Sound.opening {sig} (S : D.Sound O sig) (F : D.Facts O) (T : D.Still D') (e : D.1.s.runs[r]? = some u)
    {y σ k l L} (was : D.1.s.place r j = ⟨L, .coms y σ k⟩) (t : D.1.s.Tagged u.parties r L)
    (member : D'.1.s.place = update D.1.s.place r (update (D.1.s.place r) j ⟨.coms l :: L, .opens y l k⟩))
    (tags : ∀ t ∈ D'.1.s.tags, t ∈ D.1.s.tags ∨ t = (j, r, .coms l :: L, some σ))
    (miss : Box.lead u.parties = some j → (D.known O 0 r u).Holds u L ∨
      σ + ∑ i ∈ (u.parties \ G.C).erase j, sig i r L + ∑ i ∈ u.parties ∩ G.C, l i ≠ 0) : D'.Sound O sig where
  stage r' i y σ k s n := by
    rw [T.leads] at n
    rcases written member r' i with ⟨rfl, rfl, w⟩ | ⟨-, w⟩ <;> rw [w] at s ⊢
    · cases s
    · exact S.stage r' i y σ k s n
  opened i r' l' L' σ' t' n := by
    rw [T.leads] at n
    rcases tags _ t' with t' | t'
    · exact S.opened i r' l' L' σ' t' n
    · cases t'
      simpa [was] using S.stage r j y σ k (by rw [was]) n
  lead h r' l' L' σ' t' u' e' hl := by
    rw [T.runs] at e'
    rw [F.holds_iff T.grows e']
    rcases tags _ t' with t' | t'
    · exact (S.lead h r' l' L' σ' t' u' e' hl).imp_left T.grows.tagged
    · cases t'
      cases e.symm.trans e'
      exact ⟨T.grows.tagged t, miss hl⟩
theorem Duo.Facts.vouches (F : D.Facts O) (e : D.1.s.runs[r]? = some u) {l c : Listing G} {L}
    (t : D.1.s.Tagged u.parties r (.coms c :: L) (l ·)) (hc : ∀ i ∈ u.parties ∩ G.C, l i = c i) (z : ∑ i ∈ u.parties, l i = 0) :
    (D.known O 0 r u).Holds u L := by
  obtain ⟨sig, S⟩ := F.sound
  obtain ⟨h, hl⟩ := Option.isSome_iff_exists.1 (F.runs r u e).lead
  refine (S.lead h r c L (l h) (t h (lead_mem hl)) u e hl).2.resolve_right fun n => n ?_
  rw [← sum_congr rfl hc, ← sum_congr rfl fun i hi => S.opened i r c L (l i) (t i (mem_of_mem_erase hi)) fun y =>
    ne_of_mem_erase hi (y.unique ⟨u, e, hl⟩), add_sum_erase _ _ (lead_mem hl), add_comm, sum_inter_add_sum_sdiff, z]
end MoulinUnaided.Box
