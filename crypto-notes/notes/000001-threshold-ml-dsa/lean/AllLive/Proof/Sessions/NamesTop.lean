import AllLive.Proof.Sessions.Names
/-! # Tokens by number: the coupling while no fresh bytes repeat, and the step -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple
open scoped ENNReal
variable {G : Setting}
namespace Names
/-- A number, with the party, the group and the fresh bytes of its Commit. -/
abbrev Place (G : Setting) := ℕ × G.Party × Dig × Seed
def place (w : Wait G) : Place G := (w.a.n, w.i, w.gid, w.a.fresh)
abbrev Place.cell (p : Place G) : Low G := .lasting p.2.1 p.2.2.1 p.2.2.2
structure Tied (n : ℕ) (P : Set (Place G)) (u : Noted G) (T : LowTab G) : Prop where
  sync : Sync (·.shared) u.1 T
  len : u.2.1.length ≤ n
  seen : ∀ i gid x, u.1 (.lasting i gid x) ≠ none → x ∈ u.2.1
  names : ∀ j, n ≤ j → T (.name j) = none
  each : ∀ p ∈ P, p.1 < n ∧ p.2.2.2 ∈ u.2.1 ∧ T (.name p.1) = u.1 p.cell ∧ ∀ q ∈ P, (q.1 = p.1 ↔ q.2 = p.2)
variable {n n' : ℕ} {P P' : Set (Place G)} {u : Noted G} {T : LowTab G}
theorem Tied.mono (t : Tied n P u T) (l : n ≤ n') (s : P' ⊆ P) : Tied n' P' u T :=
  ⟨t.sync, t.len.trans l, t.seen, fun j k => t.names j (l.trans k), fun p hp => let ⟨a, b, c, d⟩ := t.each p (s hp)
    ⟨a.trans_le l, b, c, fun q hq => d q (s hq)⟩⟩
theorem tied_keeps : Keeps (G := G) side (lowHost G) lowIn call (Tied n P) := fun z u T hz t => by
  have off {y : Low G} (hy : ¬ y.shared) : y ≠ z := fun e => hy (e ▸ hz)
  refine Le.peek (law_lowIn ..) ((law_read ..).trans (by rw [t.sync z hz])) (fun _ => ⟨rfl, t⟩) fun v _ =>
    ⟨rfl, t.sync.update z v, t.len, fun i g x e => t.seen i g x ?_, fun j l => ?_, fun p hp => ?_⟩
  · rwa [show (update u.1 z (some v), u.2).1 (.lasting i g x) = _ from update_of_ne (off (by simp [Low.shared])) ..] at e
  · exact (update_of_ne (off (by simp [Low.shared])) ..).trans (t.names j l)
  · obtain ⟨a, b, c, d⟩ := t.each p hp
    exact ⟨a, b, (update_of_ne (off (by simp [Low.shared])) ..).trans (c.trans (update_of_ne (off (by simp [Low.shared])) ..).symm), d⟩
theorem tied_read {p : Place G} (hp : p ∈ P) (t : Tied n P u T) :
    Le side (lowHost G) (lowIn p.cell) u (call (Low.name p.1)) T fun a u a' T => a' = a ∧ Tied n P u T := by
  obtain ⟨a, b, c, d⟩ := t.each p hp
  refine Le.peek (law_lowIn ..) ((law_read ..).trans (by rw [c]; rfl)) (fun _ => ⟨rfl, t⟩) fun v _ =>
    ⟨rfl, fun z hz => ?_, t.len, fun i g x e => ?_, fun j l => ?_, fun q hq => ?_⟩
  · exact (update_of_ne (by rintro rfl; cases hz) ..).trans ((t.sync z hz).trans (update_of_ne (by rintro rfl; cases hz) ..).symm)
  · by_cases k : Low.lasting i g x = p.cell
    · cases k; exact b
    · exact t.seen i g x (by rwa [show (update u.1 p.cell (some v), u.2).1 (.lasting i g x) = _ from update_of_ne k ..] at e)
  · exact (update_of_ne (by rintro ⟨⟩; omega) ..).trans (t.names j l)
  · obtain ⟨a', b', c', d'⟩ := t.each q hq
    refine ⟨a', b', ?_, d'⟩
    by_cases k : q.1 = p.1
    · obtain rfl : q = p := Prod.ext k ((d q hq).1 k)
      exact (update_self ..).trans (update_self q.cell (some v) u.1).symm
    · refine (update_of_ne (fun e => k (Low.name.inj e)) ..).trans (c'.trans (update_of_ne (fun e => k ((d q hq).2 ?_)) ..).symm)
      obtain ⟨e1, e2, e3⟩ := Low.lasting.inj e
      exact Prod.ext e1 (Prod.ext e2 e3)
theorem tied_token (b : Fixed G) {k i gid fresh} (hp : (k, i, gid, fresh) ∈ P) (x u T) (t : Tied n P u T) : Le side (lowHost G)
    ((byLasting b gid i k fresh x).via lowIn) u ((byName b gid i k fresh x).via call) T fun a u a' T => a' = a ∧ Tied n P u T := by
  simp only [byLasting, byName, Common.via_bind, Common.via_call]
  exact (tied_read hp t).bind fun _ _ _ _ j => by rw [j.1]; exact tied_keeps.plain (plain_at _ x) j.2
theorem Tied.add (t : Tied n P u T) {x : Seed} (new : x ∉ u.2.1) (i gid bad) :
    Tied (n + 1) (insert (n, i, gid, x) P) (u.1, x :: u.2.1, bad) T := by
  refine ⟨t.sync, Nat.succ_le_succ t.len, fun i g y e => .tail _ (t.seen i g y e), fun j l => t.names j (by omega), ?_⟩
  have apart (q) (hq : q ∈ P) : q.1 ≠ n ∧ q.2 ≠ (i, gid, x) :=
    ⟨(t.each q hq).1.ne, fun e => new (by have := (t.each q hq).2.1; rwa [e] at this)⟩
  rintro p (rfl | hp)
  · refine ⟨n.lt_succ_self, .head _, (t.names n le_rfl).trans (by_contra fun e => new (t.seen _ _ _ (Ne.symm e))), ?_⟩
    rintro q (rfl | hq)
    · simp
    · exact iff_of_false (apart q hq).1 (apart q hq).2
  · obtain ⟨a, b, c, d⟩ := t.each p hp
    refine ⟨a.trans n.lt_succ_self, .tail _ b, c, ?_⟩
    rintro q (rfl | hq)
    · exact iff_of_false (apart p hp).1.symm (apart p hp).2.symm
    · exact d q hq
def second : Tie G (Noted G) (LowTab G) := fun _ n S u T => (∀ w ∈ S, w.a' = w.a) ∧ Tied n (place '' S) u T
theorem fits_second (b : Fixed G) : Fits side (lowHost G) noting (tokened byName false) b second where
  mono _ _ _ _ _ _ _ i l s := ⟨fun w hw => i.1 w (s hw), i.2.mono l (Set.image_mono s)⟩
  read x c n S u T i := by
    have := tied_keeps.plain (plain_planted b x) i.2
    rw [via_self] at this; exact this.mono fun _ _ _ _ j => ⟨j.1, i.1, j.2⟩
  f y c n S u T i := by
    have := tied_keeps.plain (Plain.call (z := .f y) rfl) i.2
    rw [via_self] at this; exact this.mono fun _ _ _ _ j => ⟨j.1, i.1, j.2⟩
  mask i s lb k v K K' n S u T lv j := by
    have := tied_keeps.inner false b i s lb k v lv j.2
    rw [via_self] at this; exact this.mono fun _ _ _ _ k => ⟨k.1, k.2.1, k.2.2.1, j.1, k.2.2.2⟩
  close gid i c n S u T j _ hq := by
    refine Le.bind (f' := rest byName b gid i n) (J := fun a v a' T' => a' = a ∧ T' = T ∧
      v = (u.1, a :: u.2.1, u.2.2 || decide (u.2.1.length < G.qc ∧ a ∈ u.2.1))) (Le.drawn (law_call ..) (law_sample ..) fun _ => ⟨rfl, rfl, rfl⟩)
      fun _ v fresh T' ⟨e, e', e''⟩ => ?_
    subst e e' e''
    by_cases old : fresh ∈ u.2.1
    · exact Le.dead (by simp [side, old, j.2.len.trans_lt hq])
    have := rest_le (tied_token (n := n + 1) b (P := insert (n, i, gid, fresh) (place '' S)) (.inl rfl)) tied_keeps
      (j.2.add old i gid (u.2.2 || decide (u.2.1.length < G.qc ∧ fresh ∈ u.2.1)))
    rw [via_self] at this
    refine this.mono fun _ _ _ _ k => k.imp (fun k => ⟨k.1, k.2.1, j.1, k.2.2.mono le_rfl (Set.subset_insert ..)⟩)
      fun ⟨a, e, e', en, ef, k⟩ => ⟨a, a, e, e', en, rfl, rfl, ?_, k.mono le_rfl ?_⟩
    · rintro w (rfl | hw)
      · rfl
      · exact j.1 w hw
    · rw [Set.image_insert_eq, place, en, ef]
  shown w c n S u T i _ hw _ := by
    refine .pure ⟨by rw [i.1 w hw], rfl, ?_, i.2.mono le_rfl ?_⟩
    · rintro v (rfl | hv)
      · exact i.1 w hw
      · exact i.1 v hv.1
    · rintro _ ⟨v, rfl | hv, rfl⟩
      · exact ⟨w, hw, rfl⟩
      · exact ⟨v, hv.1, rfl⟩
  test w lb c n S u T i _ hw _ := by
    rw [i.1 w hw]
    have := test_le (tied_token (n := n) b (P := place '' S) ⟨w, hw, rfl⟩) rfl rfl lb i.2
    rw [via_self] at this
    exact this.mono fun _ _ _ _ j => ⟨j.1, fun v hv => i.1 v hv.1, j.2.mono le_rfl (Set.image_mono fun _ hv => hv.1)⟩
end Names
open Names in
theorem names : Names := by
  intro G A _ _ ρ
  rw [chance_stored, chance_stored]
  have one := wholeRun_le fits_first (t := fun _ => none) (t' := (fun _ => none, [], false)) (fun _ => ⟨rfl, fun _ h => h.elim⟩) ρ false A
    (fun r => indB r.1) (fun r => indB r.1) (fun _ _ d => d.elim) same_end
  have two := wholeRun_le fits_second (t := (fun _ => none, [], false)) (t' := fun _ => none) (fun _ => ⟨fun _ h => h.elim,
    fun _ _ => rfl, le_rfl, fun _ _ _ e => (e rfl).elim, fun _ _ => rfl, fun _ ⟨_, h, _⟩ => h.elim⟩) ρ false A
    (fun r => indB (r.1 && !r.2.2.2)) (fun r => indB r.1) (fun _ _ d => by simp [show _ = true from d, indB])
    fun a u a' _ e => by subst e; cases a' <;> cases u.2.2 <;> simp [indB]
  have split := avg_le_avg (p := lawWith host (wholeRun noting ρ false A) (fun _ => none, [], false)) (F := fun r => indB r.1)
    (F' := fun r => indB (r.1 && !r.2.2.2) + indB r.2.2.2) fun r _ => by cases r.1 <;> cases r.2.2.2 <;> simp [indB]
  rw [avg_eq_mean _ fun r => _ + _, mean_add] at split
  have all := one.trans (split.trans (add_le_add two (rare _)))
  have top := avg_ne_top (lawWith (lowHost G) (wholeRun (tokened byName false) ρ false A) fun _ => none) fun r => indB_le_one r.1
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨top, ENNReal.ofReal_ne_top⟩) all).trans_eq ?_
  rw [ENNReal.toReal_add top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
end AllLive.Proof
