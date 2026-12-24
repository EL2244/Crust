import RimeCapped.Levers.Proof.Any.Front.LinkOpenCore
import RimeCapped.Levers.Proof.Any.Front.LinkOpenJoin
/-! # Any T of N: the relation after Open -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {h : ℕ} {u v : Rec G}
  {S : Signers G} {list : Fin G.ρ.T → Dig × Dig} {sums : Fin G.ρ.K → G.ρ.Index} {n : Fin G.ρ.T} {vw : Dig} {pk : Public} {F : Bytes}

/-- All records on the view were opened on this input. -/
def St.OnView (t : St G) (S : Signers G) (list : Fin G.ρ.T → Dig × Dig) (sums : Fin G.ρ.K → G.ρ.Index) (vw : Dig) : Prop :=
  ∀ v ∈ t.sessions, 2 ≤ v.passed → v.vw = vw → v.S = some S ∧ v.list = list ∧ v.sums = sums
theorem St.OnView.of_sound {t' : St G} (hs : t.Shape) (hu : t.sessions[h]? = some u) (p : u.passed = 1) {sd y first}
    (e : t'.sessions = t.sessions.set h (u.opened pk F S list sums vw sd y first)) (o : t'.Sound) : t.OnView S list sums vw := fun v hv q z =>
  let c := o.view v ((mem_set hs hu e).2 (.inr ⟨hv, fun r => by cases hs.eq (St.mem_all hv) (St.mem_all (List.mem_of_getElem? hu)) r; omega⟩)) _
    ((mem_set hs hu e).2 (.inl rfl)) q le_rfl z
  ⟨c.1, c.2.1, c.2.2.1⟩
section
variable (s : t.Fine) (hu : t.sessions[h]? = some u) (p : u.passed = 1) (hn : S.at n = u.i) (hl : list n = (u.cm, u.cm'))
  (fit : t.OnView S list sums vw)
include s hu p hn hl fit
theorem St.OnView.other (hv : v ∈ t.sessions) (q : 2 ≤ v.passed) (e : v.vw = vw) : v.i ∈ S.honest.erase u.i := by
  obtain ⟨a, b, -⟩ := fit v hv q e
  refine mem_erase.2 ⟨fun z => ?_, (s.2.well v hv).mem q a⟩
  obtain ⟨S', m, c1, c2, c3⟩ := (s.2.well v hv).listed q
  cases a.symm.trans c1
  cases Signers.at_inj S (c2.trans (z.trans hn.symm))
  have mu := List.mem_of_getElem? hu
  cases s.2.shape.eq (St.mem_all hv) (St.mem_all mu) (s.1.cm v hv u mu z (congrArg Prod.fst (c3.symm.trans (b ▸ hl))))
  omega
theorem St.OnView.unjoined : t.joined vw = none := by
  rcases e : t.joined vw with _ | J
  · rfl
  obtain ⟨⟨w, hw, a1, a2, a3, -⟩, b⟩ := s.2.joined vw J e
  cases (fit w hw a1 a2).1.symm.trans a3
  obtain ⟨v, hv, c1, c2, c3⟩ := b u.i (mem_sdiff.2 ⟨hn ▸ Signers.at_mem _ n, (s.2.well u (List.mem_of_getElem? hu)).honest⟩)
  exact absurd c1 (mem_erase.1 (fit.other s hu p hn hl hv c2 c3)).1
/-- Open with no join. -/
theorem Tied.opened (L : Tied key ν t f c) (hK : G.ρ.ns ≤ G.ρ.K) (sd : Seed) (y : Fin G.ρ.K → Pair) {log : Core.Record G Pair Challenge}
    (own : ∀ j : Fin G.ρ.K, log.attempts (u.i, (t.books u.i).att + j) = some ⟨(t.books u.i).next + j % G.ρ.ns, none, .drawn, none, y j⟩)
    (rest : ∀ z, (∀ j : Fin G.ρ.K, z ≠ (u.i, (t.books u.i).att + j)) → log.attempts z = c.log.attempts z) (teams : log.teams = c.log.teams)
    (aimed : log.aimed = c.log.aimed) (flagged : log.flagged = c.log.flagged) :
    Tied key { ν with st := update ν.st u.run (t.books u.i).att }
      { t.put h (u.opened pk F S list sums vw sd y (t.books u.i).next) with books := update t.books u.i (((t.books u.i).opened G.ρ.ns).drawn G.ρ.K) }
      { f with sessions := f.sessions.set h { shadow t ν u with
        stage := 2, passed := 2, first := (t.books u.i).next, start := (t.books u.i).att, S := S, list := list, sums := sums, vw := vw, last := vw,
        pk := pk, file := F, seeds := none } }
      { c with books := update c.books u.i (((c.books u.i).opened G.ρ.ns).drawn G.ρ.K), log := log } := by
  have mu := List.mem_of_getElem? hu
  have no := fit.unjoined s hu p hn hl
  have ek := L.early u mu (by omega)
  have nx : u.Then (u.opened pk F S list sums vw sd y (t.books u.i).next) := ⟨rfl, rfl, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  refine L.set s.2.shape hu rfl nx rfl rfl (fun k e => update_of_ne e ..) rfl
    (fun _ => ⟨.inr ⟨by omega, update_self .., no⟩, by simp [Books.drawn, Books.opened]⟩) (fun z => absurd z (by simp [Rec.opened])) (fun i => ?_)
    (fun _ _ _ _ _ => .rfl) (fun m z => rest m fun j => ?_) teams (fun _ j => ⟨.drawn, ?_, ?_⟩) (fun _ => ek) L.key₁ L.key₂ L.gid
    (by rw [L.books]) L.given (fun i => ?_) (aimed ▸ L.aimed) (flagged ▸ L.flagged) ?_ (L.owed.put s.2.shape hu rfl nx rfl rfl rfl)
    (L.listed.put s.2.shape hu rfl (fun _ => id) fun z => absurd z (by simp [Rec.opened]))
    (L.tags.put s.2.shape hu rfl nx (fun z => absurd z (by simp [Rec.opened])) rfl)
  · by_cases q : i = u.i
    · subst q; simp [Books.drawn, Books.opened]
    · simp [q]
  · simpa [Names.of, Rec.opened] using z le_rfl j
  · simp [Staged, Rec.opened]
  · simp [Names.of, Rec.opened, own, attempt, St.put, no, ek]
  · have := L.next i
    by_cases q : i = u.i
    · subst q; simp only [update_self, Books.drawn, Books.opened]; omega
    · simpa [q] using this
  · simp [shadow, Rec.opened, St.put, no, ek, p]
theorem tied_opened (L : Tied key ν t f c) (hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (T : Table D) (g : Dig) (sd : Seed) (y : Fin G.ρ.K → Pair)
    (keys : Fin G.ρ.K → G.ρ.Keys) {o} (ho : joins t T u g S list n vw sd = o) {num : Party G → ℕ}
    (hnum : o.isSome → ∀ l ∈ S.honest.erase u.i, ∃ v ∈ t.sessions, v.i = l ∧ v.stage = 2 ∧ v.vw = vw ∧ num l = ν.st v.run)
    {log : Core.Record G Pair Challenge} (d : Drawn a.2 S u.i (t.books u.i).att (fun j => (t.books u.i).next + j % G.ρ.ns)
      (o.map fun w => (num, fun j => low (sums j) - low (u.sent j) - ∑ m, (w m).2 j, G.ρ.offsets pk F)) y keys c.log G.ρ.K log) :
    ∃ ν', Tied key ν' (opened a t T h u g pk F S list sums n vw sd y keys).1
      { f with sessions := (f.sessions.map fun s =>
        if s.stage = 2 ∧ s.vw = vw then { s with seeds := o.map fun w m => (w m).1 } else s).set h { shadow t ν u with
          stage := 2, passed := 2, first := (t.books u.i).next, start := (t.books u.i).att, S := S, list := list, sums := sums, vw := vw,
          last := vw, pk := pk, file := F, seeds := o.map fun w m => (w m).1 } }
      { c with books := update c.books u.i (((c.books u.i).opened G.ρ.ns).drawn G.ρ.K), log := log } := by
  have mu := List.mem_of_getElem? hu
  have no := fit.unjoined s hu p hn hl
  have steady (v) (hv : v ∈ t.sessions) (q : v.stage = 2) : v.passed = 2 := by rcases (s.2.well v hv).stage with z | z <;> omega
  simp only [opened, ho]
  rcases o with _ | w
  · have := L.opened (pk := pk) (F := F) s hu p hn hl fit hK sd y (log := log) (fun j => d.own j j.2) (fun z q => d.rest z (fun j _ => q j) nofun)
      (funext fun z => d.teams z nofun) d.aimed d.flagged
    have e : (f.sessions.map fun s => if s.stage = 2 ∧ s.vw = vw then { s with seeds := none } else s) = f.sessions := by
      rw [L.shadows, List.map_map]
      refine List.map_congr_left fun v _ => ?_
      by_cases q : v.vw = vw <;> simp [shadow, q, no]
    simp only [Option.map_none, Option.elim_none, e]
    exact ⟨_, this⟩
  replace hnum := hnum rfl
  let u' := u.opened pk F S list sums vw sd y (t.books u.i).next
  let mid : Core.Record G Pair Challenge := { c.log with
    attempts := fun z =>
      if ∃ j : Fin G.ρ.K, z = (u.i, (t.books u.i).att + j) then (log.attempts z).map ({ · with team := none }) else c.log.attempts z }
  have L1 := L.opened (pk := pk) (F := F) s hu p hn hl fit hK sd y (log := mid) (fun j => by simp only [mid]; rw [if_pos ⟨j, rfl⟩, d.own j j.2]; rfl)
    (fun z q => if_neg fun ⟨j, e⟩ => q j e) rfl rfl rfl
  have mem {v} := mem_set (v := v) (t' := t.put h u') s.2.shape hu rfl
  have two (v) (hv : v ∈ t.sessions) (q : 2 ≤ v.passed) (e : v.vw = vw) : v.stage = 2 ∧ num v.i = ν.st v.run := by
    obtain ⟨v', hv', a1, a2, a3, a4⟩ := hnum _ (fit.other s hu p hn hl hv q e)
    cases s.2.one_view s.1 hv' hv (steady v' hv' a2).ge q (a3.trans e.symm) a1
    exact ⟨a2, a4⟩
  have old (v) (hv : v ∈ t.sessions) (q : 2 ≤ v.passed) (j j' : Fin G.ρ.K) : ν.of v j ≠ (u.i, (t.books u.i).att + j') := fun z => by
    have := L.room v hv q
    have e : ν.st v.run + j = (t.books u.i).att + j' := congrArg Prod.snd z
    rw [show v.i = u.i from congrArg Prod.fst z] at this
    have := j.2; omega
  have name (v : Rec G) (q : v.run ≠ u.run) :
      Names.of { ν with st := update ν.st u.run (t.books u.i).att } v = ν.of v := by
    funext j; simp only [Names.of, update_of_ne q]
  have name' (j) :
      Names.of { ν with st := update ν.st u.run (t.books u.i).att } u' j = (u.i, (t.books u.i).att + j) := by simp [Names.of, u', Rec.opened]
  have sh := s.2.shape.put hu (u' := u') rfl
  have := L1.join ⟨sh.1, sh.2, sh.3, sh.4, sh.5⟩ (u := u') (mem.2 (.inl rfl)) le_rfl ⟨S, list, sums, fun m => (w m).1,
      fun j => low (idx a.2 (y j)) + (low (sums j) - low (u.sent j) - ∑ m, (w m).2 j), keys, pk, F⟩ no (log := log) (fun v hv e => ?_)
    (fun v hv q e j => ?_) (fun v hv q e j => ?_) (fun j => ⟨_, (congrArg _ (name' j)).trans (d.team _ rfl j j.2), fun v hv q e => ?_⟩)
    (fun z q => d.teams z fun _ j => name' j ▸ q j) d.aimed d.flagged
  · rw [List.map_set, if_pos ⟨rfl, rfl⟩] at this
    exact ⟨_, this⟩
  · rcases mem.1 hv with rfl | ⟨m, -⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => le_rfl⟩
    · exact ⟨fun q => ⟨(two v m q e).1, steady v m (two v m q e).1⟩, fun q => (steady v m q).ge⟩
  · rw [name']
    rcases mem.1 hv with rfl | ⟨m, r⟩
    · rw [name']; simp only [mid]
      rw [if_pos ⟨j, rfl⟩, d.own j j.2]; rfl
    · rw [name v r]; simp only [mid]
      rw [if_neg fun ⟨j', z⟩ => old v m q j j' z, Names.of, ← (two v m q e).2]
      exact d.mate _ rfl _ (fit.other s hu p hn hl m q e) j j.2
  · rcases mem.1 hv with rfl | ⟨m, r⟩
    · exact absurd rfl e
    · rw [name v r]; simp only [mid]
      rw [if_neg fun ⟨j', z⟩ => old v m q j j' z]
      refine d.rest _ (fun j' _ => old v m q j j') fun x hx l hl j' _ z => ?_
      cases hx
      obtain ⟨v', hv', a1, a2, a3, a4⟩ := hnum l hl
      refine L.of_ne m hv' q (steady v' hv' a2).ge (fun r => e ?_) j j' (z.trans (by simp only [Names.of, a1, a4]))
      cases s.2.shape.eq (St.mem_all m) (St.mem_all hv') r
      exact a3
  · rcases mem.1 hv with rfl | ⟨m, r⟩
    · simp [u', Rec.opened]
    · simp only [update_of_ne (mem_erase.1 (fit.other s hu p hn hl m q e)).1, update_of_ne r, (two v m q e).2]
end
end RimeCapped.Levers.Any.Middle
