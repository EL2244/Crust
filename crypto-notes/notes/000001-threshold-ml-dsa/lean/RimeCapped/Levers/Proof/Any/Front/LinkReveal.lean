import RimeCapped.Levers.Proof.Any.Front.LinkRevealOne
/-! # Any T of N: Reveal in the middle game and at the front -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx highPads)
open RimeCapped.Mid (folds folds_inv)
open RimeCapped.Any (Tag)
open Levers.Front (found)
variable {G : Sharing} {D : Draws G} {key : Key G} {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G} {h : ℕ} {u : Rec G}
  {S : Signers G} {vw : Dig} {live : Fin G.ρ.K → Option G.ρ.Fine} {mu msg : Bytes} {sd : Seed}

/-- The core's state once the attempts before m have been revealed. -/
def Before (ν : Names G) (u : Rec G) (c : Core.State G) (m : ℕ) (s : Core.State G) : Prop :=
  (∀ j : Fin G.ρ.K, m ≤ j → s.log.attempts (ν.of u j) = c.log.attempts (ν.of u j) ∧
    s.log.teams (ν.team u.vw j) = c.log.teams (ν.team u.vw j)) ∧ ∀ n : Name G, n.1 ≠ u.i → s.log.attempts n = c.log.attempts n
theorem Before.keep (j : Fin G.ρ.K) (s : Core.State G) (x) (b : Before ν u c j s) : Before ν u c (j + 1) (aimedAt t ν u mu j x s) := by
  refine ⟨fun j' l => ?_, fun n l => (update_of_ne (fun e => l (congrArg Prod.fst e)) _ _).trans (b.2 n l)⟩
  have : j' ≠ j := fun e => by subst e; omega
  exact ⟨(update_of_ne ((ν.of_inj u).ne this) _ _).trans (b.1 j' (by omega)).1,
    (update_of_ne ((ν.team_inj u.vw).ne this) _ _).trans (b.1 j' (by omega)).2⟩
theorem Before.start : Before ν u c 0 c := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
/-- The state of the middle game after Reveal. -/
def St.revealed (t : St G) (h : ℕ) (u : Rec G) (S : Signers G) (msg mu : Bytes) (live : Fin G.ρ.K → Option G.ρ.Fine) (vw : Dig) (sd : Seed)
    (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (hit : Fin G.ρ.K → Option (Bytes × Bytes × Challenge)) (spare : Fin G.ρ.K → G.ρ.Fine)
    (τ : Party G → Tag) : St G :=
  { t.put h (u.revealed mu live vw sd spare) with
    approved := msg :: t.approved, aimed := mu :: t.aimed
    aims := others.elim t.aims fun o => update t.aims vw (some ⟨S, u.revealed mu live vw sd spare, fun m => (o m).1, hit⟩)
    tags := fun z => if z.1 = vw ∧ z.2.1 = u.i then some (τ z.2.2) else t.tags z }
section
variable (s : t.Fine) (hu : t.sessions[h]? = some u) (p : u.passed = 3)
include s hu p
theorem fits_of_sound {others hit spare τ} (o : (t.revealed h u S msg mu live vw sd others hit spare τ).Sound) : Fits t u vw live := fun v hv p' e => by
  have ne : v.run ≠ u.run := fun q => by
    cases s.2.shape.eq (St.mem_all hv) (St.mem_all (List.mem_of_getElem? hu)) q
    omega
  obtain ⟨a1, -, -, a2, a3⟩ := o.last v ((St.mem_put s.2.shape hu).2 (.inr ⟨hv, ne⟩)) _ ((St.mem_put s.2.shape hu).2 (.inl rfl)) p' le_rfl e
  exact ⟨a1, a2, a3⟩
theorem tied_revealed (L : Tied key ν t f c) (hS : u.S = some S) (F : Fits t u vw live) {others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)}
    (jo : others.isSome → (t.joined u.vw).isSome) {z : Fin G.ρ.K → Fin G.ρ.k × Option (Fin G.ρ.k → Option (Bytes × Bytes × Challenge))}
    {hit : Fin G.ρ.K → Option (Bytes × Bytes × Challenge)} (hz : ∀ j, (z j).2.bind (· (z j).1) = hit j)
    (hh : ∀ j, (hit j).isSome → others.isSome ∧ (u.kept j).isSome) (spare : Fin G.ρ.K → G.ρ.Fine) (τ : Party G → Tag) :
    Tied key ν (t.revealed h u S msg mu live vw sd others hit spare τ) { f with
      tags := fun z => if z.1 = vw ∧ z.2.1 = u.i then some (if z.2.2 ∈ S.honest.erase u.i then τ z.2.2 else 0) else f.tags z
      sessions := (f.sessions.map fun v => if 4 ≤ v.passed ∧ v.last = vw then { v with seeds' := others.map fun o m => (o m).1 } else v).set h
        { shadow t ν u with stage := 4, passed := 4, last := vw, seeds' := others.map fun o m => (o m).1, live := live } }
      (folds G.ρ.K (fun j => aimedAt t ν u mu j (z j)) c) := by
  have mu' := List.mem_of_getElem? hu
  have hs := s.2.shape
  have new := F.aims s mu' p hS
  set c' := folds G.ρ.K (fun j => aimedAt t ν u mu j (z j)) c
  set u' := u.revealed mu live vw sd spare with hu'
  obtain ⟨a1, a2⟩ := folds_at (fun s : Core.State G => s.log.attempts) (ν.of_inj u) (g := fun j => aimedAt t ν u mu j (z j))
    (new := fun j => some (attempt t ν u j (if (u.kept j).isSome then .shown else .done))) (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ => rfl) (s := c) trivial
  obtain ⟨b1, b2⟩ := folds_at (fun s : Core.State G => s.log.teams) (ν.team_inj u.vw) (g := fun j => aimedAt t ν u mu j (z j))
    (new := fun j => aimTeam u j (hit j) (c.log.teams (ν.team u.vw j))) (Before ν u c) (fun j s => Before.keep j s _)
    (fun j s b => by rw [← (b.1 j le_rfl).2, ← hz j]; rfl) (s := c) Before.start
  obtain ⟨d1, d2, d3, d4⟩ := folds_inv (g := fun j => aimedAt t ν u mu j (z j)) (fun _ s => s.key = c.key ∧ s.books = c.books ∧
    s.log.flagged = c.log.flagged ∧ ∀ y ∈ s.log.aimed, y ∈ mu :: t.aimed) (fun j s hs => ⟨hs.1, hs.2.1, hs.2.2.1, fun y hy => by
      change y ∈ (z j).2.elim s.log.aimed fun _ => mu :: s.log.aimed at hy
      rcases e : (z j).2 with _ | v <;> rw [e] at hy
      · exact hs.2.2.2 y hy
      · exact (List.mem_cons.1 hy).elim (· ▸ List.mem_cons_self) (hs.2.2.2 y)⟩)
    (s := c) ⟨rfl, rfl, rfl, fun y hy => List.mem_cons_of_mem _ (L.aimed y hy)⟩
  have n : u.Then u' := ⟨rfl, rfl, fun _ => ⟨show 2 ≤ 4 by omega, rfl, rfl, rfl⟩, fun z => by omega, fun z => by omega⟩
  let tags : Dig × Party G × Party G → Option Tag := fun z =>
    if z.1 = vw ∧ z.2.1 = u.i then some (if z.2.2 ∈ S.honest.erase u.i then τ z.2.2 else 0) else f.tags z
  let t₁ := t.revealed h u S msg mu live vw sd none hit spare τ
  have e₁ : t₁.sessions = t.sessions.set h u' := rfl
  have L₁ : Tied key ν t₁ { f with tags := tags, sessions := f.sessions.set h (shadow t₁ ν u') }
      { c' with log := { c'.log with teams := c.log.teams } } := by
    refine L.set hs hu e₁ n rfl rfl (fun _ _ => rfl) rfl (fun _ => ⟨.inl ⟨by omega, rfl⟩, L.room u mu' (by omega)⟩) (fun _ => .inr new)
      (fun _ => le_rfl) (fun _ _ _ _ _ => .rfl) (fun m z => a2 m (z (show 2 ≤ 4 by omega))) rfl
      (fun _ j => ⟨_, ⟨fun z => ?_, fun z => ?_, fun _ => rfl, fun z => ?_⟩, a1 j⟩) (fun z => ?_) L.key₁ (d1.trans L.key₂) L.gid (d2.trans L.books)
      L.given L.next d4 (d3 ▸ L.flagged) rfl (L.owed.put hs hu e₁ n rfl rfl rfl) (L.listed.put hs hu e₁ (fun _ => id) fun z => ?_)
      ⟨fun z => ?_, fun v hv p' S' hS' l hl => ?_⟩
    iterate 3 cases z
    · exact absurd z (show ¬ 4 < 3 by omega)
    · cases z
    · simp only [tags, t₁, St.revealed]
      split_ifs
      any_goals simp
      exact by simpa using L.tags.1 z
    · simp only [tags, t₁, St.revealed]
      rcases (mem_set hs hu e₁).1 hv with rfl | ⟨m, -⟩
      · cases hS.symm.trans hS'
        have e : u'.last = vw ∧ u'.i = u.i := ⟨rfl, rfl⟩
        rw [if_pos e, if_pos e, if_pos (show l ∈ S.honest.erase u.i from hl)]
      · have : ¬ (v.last = vw ∧ v.i = u.i) := fun z => other_party s mu' p m p' (F v m p' z.1).1 z.2
        rw [if_neg this, if_neg this]
        exact L.tags.2 v m p' S' hS' l hl
  have seeds : ((t.revealed h u S msg mu live vw sd others hit spare τ).aims vw).map (·.seeds) = others.map fun o m => (o m).1 := by
    rcases others with _ | o <;> simp [St.revealed, new]
  have shadows : (f.sessions.map fun v => if 4 ≤ v.passed ∧ v.last = vw then { v with seeds' := others.map fun o m => (o m).1 } else v).set h
      { shadow t ν u with stage := 4, passed := 4, last := vw, seeds' := others.map fun o m => (o m).1, live := live } =
      t₁.sessions.map (shadow (t.revealed h u S msg mu live vw sd others hit spare τ) ν) := by
    rw [L.shadows, List.map_map, map_set hs hu e₁ fun v _ _ => ?_]
    · congr 1
      simp only [shadow, hu', Rec.revealed, seeds, p, Nat.reduceLeDiff, if_true, le_refl, Front.Shadow.mk.injEq, true_and, and_true]
      refine ⟨rfl, funext fun j => ?_⟩
      rcases e : u.kept j with _ | k <;> simp [Rec.fines, e]
    · simp only [comp_apply]
      split_ifs with q
      · have q' : 4 ≤ v.passed ∧ v.last = vw := q
        simp only [shadow, q'.1, q'.2, if_true, seeds]; rfl
      · have q' : ¬ (4 ≤ v.passed ∧ v.last = vw) := q
        have : 4 ≤ v.passed → (t.revealed h u S msg mu live vw sd others hit spare τ).aims v.last = t.aims v.last := fun z => by
          rcases others with _ | o
          · rfl
          · exact update_of_ne (fun e => q' ⟨z, e⟩) _ _
        simp only [shadow, Front.Shadow.mk.injEq, true_and, and_true]
        exact ⟨rfl, if_ctx_congr .rfl (fun z => by rw [this z]) fun _ => rfl⟩
  rw [shadows]
  rcases others with _ | o
  · have : c'.log.teams = c.log.teams := funext fun m => by
      by_cases q : ∃ j : Fin G.ρ.K, m = ν.team u.vw j
      · obtain ⟨j, rfl⟩ := q
        have : hit j = none := Option.not_isSome_iff_eq_none.1 fun z => nomatch (hh j z).1
        rw [b1 j, this]; rfl
      · exact b2 m (not_exists.1 q)
    rw [← this] at L₁
    exact { L₁ with shadows := rfl }
  · have hs' := hs.put hu (u' := u') rfl
    have zero := F.zero s mu' p hS
    have free := L.free s mu' p hS (jo rfl)
    refine L₁.aim (u := u') ⟨hs'.1, hs'.2, hs'.3, hs'.4, hs'.5⟩ ⟨S, u', fun m => (o m).1, hit⟩ ((mem_set hs hu e₁).2 (.inl rfl)) le_rfl (jo rfl) new
      zero (fun v hv p' e => ?_) free (fun j z => (hh j z).2) ⟨b1, b2⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ rfl
    rcases (mem_set hs hu e₁).1 hv with rfl | ⟨m, -⟩
    · exact ⟨rfl, fun j k hk k' hk' => by cases hk.symm.trans hk'; rfl⟩
    · exact ⟨(F v m p' e).1, fun j k hk k' hk' => ((F v m p' e).2.2 j k hk k' hk').2⟩
end
/-- The front reads the same seeds off the table. -/
theorem Tied.completes (L : Tied key ν t f c) (p : u.passed = 3) (T : Table D) (g : Dig) (n : Fin G.ρ.T) :
    (do let _ ← (shadow t ν u).seeds; let _ ← Front.mates f.sessions S u.i fun v => 4 ≤ v.passed ∧ v.last = vw
        found n sd fun m x p => T.cells (.high g (S.at m) x) = some ((u.list m).2, some p)) = completes t T u g S n vw sd := by
  have : (∀ x ∈ S.honest.erase u.i, ∃ v ∈ f.sessions, v.i = x ∧ 4 ≤ v.passed ∧ v.last = vw) ↔
      t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw := by
    simp only [L.shadows, List.mem_map, exists_exists_and_eq_and]; rfl
  simp only [shadow, p, Nat.reduceLeDiff, if_true, Front.mates, this, Middle.completes]
  by_cases q : t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = vw <;> cases t.joined u.vw <;> simp [q] <;> rfl

theorem after_ranks {A : Mat} (T : Table D) (others : Option (Fin G.ρ.T → Seed × HighPads G.ρ)) (ns : Fin G.ρ.K → Fin G.ρ.k)
    (tags : Dig × Party G × Party G → Option Tag) (Φ : World D → ℝ≥0∞) :
    after A key (each G.ρ.K fun j => (others.map fun o m => (o m).1).elim (pure ()) fun sds => Front.write D (.rank vw sds j) (ns j))
      ({ (world T f c).1 with tags := tags }, (world T f c).2) (fun _ s => Φ s) = Φ (world (ranked T vw others ns) { f with tags := tags } c) := by
  show after A key _ (world T { f with tags := tags } c) _ = _
  rcases others with _ | o
  · exact ((Mirrors.each fun _ => Mirrors.pure ()) _ _ _ _).trans (by rw [each_pure, mean_run_pure]; rfl)
  · exact after_writes _ _ _ (fun j => .rank vw (fun m => (o m).1) j) ns _
theorem le_elim {α : Type} {o : Option α} {e x : ℝ≥0∞} {k : α → ℝ≥0∞} (h : e ≤ x) (h' : ∀ v, e ≤ k v) : e ≤ o.elim x k := by
  cases o; exacts [h, h' _]
theorem reveal_sim (_hn : 1 ≤ G.ρ.ns) (_hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (L : Tied key ν t f c) (s : t.Fine) (T : Table D) (h : ℕ) (msg : Bytes)
    (live : Fin G.ρ.K → Option G.ρ.Fine) :
    Sim a.2 key (answer D a key (.reveal h msg live) (t, T)) (Front.answer D a (.reveal h msg live)) (world T f c) (Moved key) := by
  refine take_sim L s.2 T h 3 _ _ fun u g hu _ p hg F Φ hF => ?_
  have mu' := List.mem_of_getElem? hu
  obtain ⟨S, n, hS, hn', -⟩ := (s.2.well u mu').listed (by omega)
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (s.2.keyed (by simp [hg]))
  have pl : (List.finRange _).find? (S.at · = (shadow t ν u).i) = some n := place_eq_some.2 hn'
  have same : ∀ j, ((shadow t ν u).kept j).isSome = (u.kept j).isSome := fun j => Option.isSome_map
  simp only [reveal, hS, place_eq_some.2 hn', hk, Option.elim_some, after_obind, after_need, show (shadow t ν u).S = some S from hS, pl, after_test, same]
  split_ifs with q
  swap
  · rw [mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  simp only [Option.elim_some, after_obind, after_oget, after_need, after_lift, show (world T f c).1.key = some k from L.key₁.trans hk]
  rw [Mirrors.digest, mean_bind']
  refine mean_mono _ fun d hd => ?_
  have hmu : d.1.length = 64 := lawWith_leaves (P := fun mu : Bytes => mu.length = 64)
    (p := digest (Code.hash D) (.of a k) msg) (fun _ _ => length_take64 _) T d hd
  rw [Mirrors.look, mean_bind']
  refine mean_mono _ fun w _ => ?_
  by_cases fit : Fits t u w.1 live
  swap
  · simp only [mean_bind', mean_pure']
    refine mean_le _ fun sd _ => mean_le _ fun r _ => mean_le _ fun ns _ => mean_le _ fun spare _ => mean_le _ fun τ _ => ?_
    have H := Stepped.free hF (fun z => fit (fits_of_sound (S := S) (msg := msg) (mu := d.1) (sd := sd) (others := completes t w.2 u g S n w.1 sd)
      (hit := fun j => (r.1 j).bind (· (ns j))) (spare := spare) (τ := τ) s hu p z.1)) (v := (sd, fun l => if l ∈ S.honest.erase u.i then τ l else 0))
      (ranked (update r.2 (cell (.high g u.i sd)) (some (u.cm', some (highPads a.2 u.sent u.y (u.fines spare))))) w.1 (completes t w.2 u g S n w.1 sd) ns)
    repeat first | exact H _ _ | refine le_elim (H _ _) fun _ => ?_ | refine le_after _ _ fun _ _ => ?_
  simp only [Option.elim_some, after_obind, after_oget, after_fresh, after_lift, mean_bind']
  refine mean_mono _ fun sd _ => ?_
  have eo := L.completes (S := S) (vw := w.1) (sd := sd) p w.2 g n
  set others := completes t w.2 u g S n w.1 sd with ho
  have oth : others.isSome → (t.joined u.vw).isSome ∧ t.Mates S u.i fun v => 4 ≤ v.passed ∧ v.last = w.1 := fun z => by
    by_contra q; rw [ho, completes, if_neg q] at z; cases z
  refine le_of_le_of_eq ?_ ((after_each _ (fun j => withDraw (residue G.ρ.k) (aim (D := D) a t u n d.1 live others j).run)
    (fun j v => some (idx a.2 (u.y j), (u.kept j).map fun k => steps k.I (k.y.2 - (u.y j).2), v.1)) (fun j => aimedAt t ν u d.1 j) (Before ν u c) f
    (fun j s' b T Φ => ?_) (fun j s' v => Before.keep j s' v) Before.start _ _).symm)
  swap
  · obtain ⟨st, g1, g2⟩ := L.attempts u mu' (by omega) j
    refine Eq.trans ?_ (reveal_one (key := key) a u n live others j hmu ((b.1 j le_rfl).1.trans g2) (g1.2.1 p) (fun z l k hk => ?_) f T Φ)
    · rw [← eo]; rfl
    obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (oth z).1
    obtain ⟨m, m1, m2, m4, m3⟩ := L.others s mu' p hS fit hJ (oth z).2 l hk
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ((s.2.well u mu').kept p.ge j k hk).1
    exact ⟨J, e, m, hJ, he, (b.1 j le_rfl).2.trans m1, m2, m4, fun l hl => let ⟨v, v1, v2⟩ := m3 l hl; ⟨v, (b.2 _ (mem_erase.1 hl).1).trans v1, he ▸ v2⟩⟩
  rw [mean_each_withDraw]
  refine mean_mono _ fun r hr => mean_mono _ fun ns _ => ?_
  simp only [every_some, Option.elim_some, after_write, after_opure, mean_pure', after_omodify, after_odiscard, after_lift, Option.map_some]
  refine mean_mono _ fun spare _ => mean_mono _ fun τ _ => ?_
  have tied := tied_revealed (msg := msg) (mu := d.1) (sd := sd) s hu p L hS fit (fun z => (oth z).1)
    (z := fun j => (ns j, r.1 j)) (fun _ => rfl) (fun j q => leaves_each (fun j => aim_leaves a u n live others j) _ r hr j (Option.isSome_of_isSome_bind q)) spare τ
  refine (hF _ (some ((sd, fun l => if l ∈ S.honest.erase u.i then τ l else 0),
    { shadow t ν u with passed := 4, last := w.1, seeds' := others.map fun o m => (o m).1, live := live })) _
    (.inr ⟨_, _, rfl, .inr ⟨_, ν, { f with
      tags := fun z => if z.1 = w.1 ∧ z.2.1 = u.i then some (if z.2.2 ∈ S.honest.erase u.i then τ z.2.2 else 0) else f.tags z
      sessions := f.sessions.map fun v => if 4 ≤ v.passed ∧ v.last = w.1 then { v with seeds' := others.map fun o m => (o m).1 } else v },
      _, rfl, rfl, tied⟩⟩)).trans_eq ?_
  have pads : highPads a.2 u.sent u.y (u.fines spare) = fun j => (Levers.Mid.top (u.sent j - idx a.2 (u.y j)),
      (do pure ((← (shadow t ν u).kept j) - (← (u.kept j).map fun k : Kept G.ρ => steps k.I (k.y.2 - (u.y j).2))) : Option G.ρ.Fine).getD
        (spare j)) := funext fun j => by
    refine Prod.ext rfl ?_
    rcases e : u.kept j with _ | k <;> simp [highPads, Rec.fines, shadow, e]
  simp only [revealed, pads, ← eo, show (shadow t ν u).S = some S from hS]
  refine Eq.trans ?_ (after_ranks _ _ ns _ _).symm
  refine Eq.trans ?_ (after_modify _ _ _).symm
  congr 2
  simp only [world]
  congr!
end RimeCapped.Levers.Any.Middle
