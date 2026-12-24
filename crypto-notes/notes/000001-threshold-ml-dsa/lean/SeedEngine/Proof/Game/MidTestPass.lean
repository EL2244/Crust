import SeedEngine.Proof.Game.MidTestAllow
/-! The state after a pass keeps the invariant. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

/-- The points of `C⁺` that the simulator names. -/
def namedPts (m : Mid G) (h : Past G) (T : G.Track) : G.Outs := fun k o l => ((h.P.out k o).map fun u =>
  h.P.wire u.wire (some l) (T.world (m.1.table h.P) h.rid 0 l).toHand (h.P.replies h.v.seen)).getD 0

/-- The points that the functionality keeps. -/
def keptPts (m : Mid G) (h : Past G) (B : G.Record) (T : G.Track) : G.Outs := (B.first.map (·.2)).getD (namedPts m h T)

def passSim (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (T : G.Track) : G.Sim :=
  { m.1 with
    runs := put m.1.runs i n .over
    made := update m.1.made h.v.now fun k o => (namedPts m h T k o, (h.P.out k o).bind fun u =>
      if e : ∃ l ∈ G.plus.1, l ∈ u.knows then some (h.P.wire u.wire none
        (h.P.mine e.choose (T.world (m.1.table h.P) h.rid 0 e.choose).toHand) (h.P.replies h.v.seen)) else none) }

def passOut (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) : G.Result :=
  B.result (m.2.1.F.streams B.req.prog h.rid) h.L.priv h.rid i h.v.now h.L.got (keptPts m h B T)

def passFunc (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track) : G.Func :=
  { m.2.1.F.note h.rid { B with first := some (h.v.now, keptPts m h B T) } with
    stand := put m.2.1.F.stand i n (.passed (passOut m i h B T))
    made := update m.2.1.F.made h.v.now (some (B.outputs (m.2.1.F.streams B.req.prog h.rid) h.L.priv h.rid))
    holds := fun j g => m.2.1.F.holds j g ∨ (j = i ∧ g = h.v.now) }

def passMid (m : Mid G) (i : G.H) (n : ℕ) (h : Past G) (B : G.Record) (T : G.Track) : Mid G :=
  (passSim m i n h T, { m.2.1 with F := passFunc m i n h B T }, m.2.2)

def passGhost (m : Mid G) (Γ : Ghost G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) : Ghost G :=
  { Γ with mem := update Γ.mem i (update (Γ.mem i) h.v.now (passOut m i h B T).held) }

theorem pass_record : (passMid m i n h B T).2.1.F.records h.rid = some { B with first := some (h.v.now, keptPts m h B T) } := by
  simp only [passMid, passFunc, Func.note, update_self]

theorem pass_made :
    (passMid m i n h B T).2.1.F.made h.v.now = some (B.outputs (m.2.1.F.streams B.req.prog h.rid) h.L.priv h.rid) := by
  simp only [passMid, passFunc, update_self]

namespace Ripe
variable (k : Ripe X M m Γ i n h B T) (ok : G.Ok) (hX : X.Ok M)
  (hs : T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v))
include k ok hX hs

theorem outputs_eq : B.outputs (m.2.1.F.streams B.req.prog h.rid) h.L.priv h.rid = fun s o => (B.req.prog.out s o).map fun u =>
    (u.tag.map fun a => ⟨h.rid, a, u.wire.slot, u.knows⟩,
      B.req.prog.wire u.wire none (m.2.1.world h.rid B).toHand (B.req.prog.replies h.v.seen)) := by
  unfold Record.outputs
  rw [k.run_eq ok hX hs, ← show B.req.prog = h.P from congrArg (·.prog) k.req]
  rfl

theorem held_eq : (passOut m i h B T).held =
    heldOf B.req.prog h.rid (m.2.1.world h.rid B).toHand (B.req.prog.replies h.v.seen) (keptPts m h B T) i := by
  unfold passOut Record.result heldOf
  simp only [k.run_eq ok hX hs, ← show B.req.prog = h.P from congrArg (·.prog) k.req]
  rfl

omit ok hX hs in
/-- The kept points agree with the named ones on `C⁺`. -/
theorem kept_eq {s o u} {l : G.H} (hu : h.P.out s o = some u) (hl : l ∈ G.plus.1) (hf : ∀ g ys, B.first = some (g, ys) → g = h.v.now) :
    keptPts m h B T s o l = namedPts m h T s o l ∧
      namedPts m h T s o l = h.P.wire u.wire (some l) (T.world (m.1.table h.P) h.rid 0 l).toHand (h.P.replies h.v.seen) := by
  have b : namedPts m h T s o l = h.P.wire u.wire (some l) (T.world (m.1.table h.P) h.rid 0 l).toHand (h.P.replies h.v.seen) := by
    simp only [namedPts, hu]; rfl
  refine ⟨?_, b⟩
  unfold keptPts
  cases e : B.first with
  | none => rfl
  | some a =>
    have hP : B.req.prog = h.P := congrArg (·.prog) k.req
    obtain ⟨v, -, a2, -, a4, -, -, -, a8, -⟩ := k.name.first a.1 a.2 e
    obtain rfl := k.same_view a2 (a4.trans (hf _ _ e))
    rw [b, ← hP]
    exact a8 s o u l (hP ▸ hu) hl

theorem first_now {g ys} (e : B.first = some (g, ys)) : g = h.v.now := by
  have := k.first_ok ok hX hs
  rw [e] at this; exact this

omit hs in
theorem open_eq {s o u} (hu : h.P.out s o = some u) : ((passSim m i n h T).made h.v.now s o).2 =
    if ∃ l ∈ G.plus.1, l ∈ u.knows then
      some (B.req.prog.wire u.wire none (m.2.1.world h.rid B).toHand (B.req.prog.replies h.v.seen)) else none := by
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  simp only [passSim, update_self, hu, Option.bind_some]
  split_ifs with e
  · have sp := k.inv.spread_plus ok hX k.record k.track
    have o' := (k.good hX).shape.outputs s o u hu
    rw [hP] at sp ⊢
    exact congrArg some (wire_known sp e.choose_spec.1 o'.1 (o'.2 _ e.choose_spec.2) _)
  · rfl

/-- What was made under this digest stays as it was. -/
theorem made_stays {g : G.Dg} {o} (e : m.2.1.F.made g = some o) : (passFunc m i n h B T).made g = some o ∧
    ∀ s x y, o s x = some y → ∀ l ∈ G.plus.1, ((passSim m i n h T).made g s x).1 l = (m.1.made g s x).1 l := by
  by_cases hg : g = h.v.now
  · subst hg
    have hP : B.req.prog = h.P := congrArg (·.prog) k.req
    obtain ⟨rid, B', ys, a, b⟩ := k.inv.made _ (by rw [e]; rfl)
    obtain rfl := k.own_digest a b
    rw [k.record, Option.some.injEq] at a; subst a
    obtain ⟨v, -, a2, -, a4, -, -, -, a8, a9, a10, -⟩ := k.name.first _ _ b
    obtain rfl := k.same_view a2 a4
    rw [e, Option.some.injEq] at a9
    refine ⟨by simp only [passFunc, update_self, k.outputs_eq ok hX hs, a9], fun s x y hy l hl => ?_⟩
    rw [a9] at hy
    obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.1 hy
    rw [(a10 s x u hu).1 l hl, a8 s x u l hu hl]
    simp only [passSim, update_self]
    rw [(k.kept_eq (hP ▸ hu) hl fun _ _ e => k.first_now ok hX hs e).2, hP]
  · exact ⟨by simp only [passFunc, update_of_ne hg]; exact e, fun s x y _ l _ => by simp only [passSim, update_of_ne hg]⟩

omit ok hX hs in
theorem ne_over {i' n'} (e : m.1.runs i' n' = .over) : ¬ (i' = i ∧ n' = n) := by
  rintro ⟨rfl, rfl⟩; rw [k.live] at e; cases e

theorem source_stays {rid B' T'} (r : NameOk X M m Γ rid B' T') : ∀ s c, (B'.req.prog.reads s c).isSome →
    (∃ o a, (passFunc m i n h B T).made (B'.req.source s c).1 = some o ∧ o s (B'.req.source s c).2 = some (a, B'.car s c)) ∧
    ∀ l ∈ G.plus.1, T'.car l s c = ((passSim m i n h T).made (B'.req.source s c).1 s (B'.req.source s c).2).1 l := by
  intro s c hc
  obtain ⟨⟨o, a, e, e'⟩, w⟩ := r.source s c hc
  obtain ⟨u, v⟩ := k.made_stays ok hX hs e
  exact ⟨⟨o, a, u, e'⟩, fun l hl => (w l hl).trans (v s _ _ e' l hl).symm⟩

theorem name_self : NameOk X M (passMid m i n h B T) (passGhost m Γ i h B T) h.rid
    { B with first := some (h.v.now, keptPts m h B T) } T := by
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  have r := k.name
  refine { r with source := k.source_stays ok hX hs (B' := B) r, spoil := ?_, first := ?_, peak := ?_ }
  · have s := r.spoil
    rw [(k.unspoiled hs).1] at s ⊢
    exact s
  · rintro g ys ⟨⟩
    have fn : ∀ g ys, B.first = some (g, ys) → g = h.v.now := fun _ _ e => k.first_now ok hX hs e
    refine ⟨h.v, rfl, hP ▸ k.run.leads, hP ▸ k.full.1, rfl, k.run.joined (.inl (by rw [k.sent]; omega)), hs.1,
      ⟨i, n, h, passOut m i h B T, k.hist, rfl, Plain.put_self _ _ _ _, Plain.put_self _ _ _ _⟩, fun s o u l hu hl => ?_, ?_,
      fun s o u hu => ⟨fun l hl => ?_, k.open_eq ok hX (hP ▸ hu)⟩, fun j hj => ?_⟩
    · have := k.kept_eq (hP ▸ hu) hl fn
      exact (this.1.trans this.2).trans (by rw [← hP]; rfl)
    · exact pass_made.trans (congrArg some (k.outputs_eq ok hX hs))
    · have := (k.kept_eq (hP ▸ hu) hl fn).1
      simp only [passMid, passSim, update_self]
      exact this.symm
    · by_cases e : j = i
      · subst e
        simp only [passGhost, update_self]
        exact k.held_eq ok hX hs
      · have hj : m.2.1.F.holds j h.v.now := hj.resolve_right fun c => e c.1
        have md := k.inv.holds j h.v.now
        rw [if_pos hj] at md
        obtain ⟨rid, B', ys, a, b⟩ := k.inv.made _ md
        obtain rfl := k.own_digest a b
        rw [k.record, Option.some.injEq] at a; subst a
        obtain ⟨v, -, a2, -, a4, -, -, -, -, -, -, a11⟩ := k.name.first _ _ b
        obtain rfl := k.same_view a2 a4
        simp only [passGhost, update_of_ne e]
        rw [a11 j hj]
        simp only [keptPts, b]; rfl
  · rintro g ys ⟨⟩
    rw [k.main ok hX hs.1]

theorem name_other {rid B' T'} (ne : rid ≠ h.rid) (hB : m.2.1.F.records rid = some B') (r : NameOk X M m Γ rid B' T') :
    NameOk X M (passMid m i n h B T) (passGhost m Γ i h B T) rid B' T' := by
  refine { r with source := k.source_stays ok hX hs r, spoil := ?_, first := fun g ys e => ?_ }
  · have s := r.spoil
    cases d : T'.spoil <;> simp only [d] at s ⊢
    · exact s
    · obtain ⟨a1, a2, a3, a4, a5, a, a6, a7, a8⟩ := s
      exact ⟨a1, a2, a3, a4, a5, a, a6, a7, fun B'' hB'' => a8 B'' ((update_of_ne ne _ _).symm.trans hB'')⟩
  have hg : g ≠ h.v.now := fun c => ne (k.own_digest hB (c ▸ e))
  obtain ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, b1, b2, b3, b4⟩, a8, a9, a10, a11⟩ := r.first g ys e
  refine ⟨v, a1, a2, a3, a4, a5, a6, ⟨i', n', h', out, b1, b2, (Plain.put_ne _ _ (k.ne_over b3)).trans b3,
    (Plain.put_ne _ _ (k.ne_over b3)).trans b4⟩, a8, (update_of_ne hg _ _).trans a9, fun s o u hu => ?_, fun j hj => ?_⟩
  · simp only [passMid, passSim, update_of_ne hg]
    exact a10 s o u hu
  · have hj : m.2.1.F.holds j g := hj.resolve_right fun c => hg c.2
    have : (passGhost m Γ i h B T).mem j g = Γ.mem j g := by
      by_cases e : j = i
      · subst e; simp only [passGhost, update_self, update_of_ne hg]
      · simp only [passGhost, update_of_ne e]
    rw [this]; exact a11 j hj

theorem inv_pass : Inv X M (passMid m i n h B T) (passGhost m Γ i h B T) none where
  base := { k.inv.base with }
  run j n' h' hh := by
    obtain ⟨B', T', hB, hT, r⟩ := k.inv.run j n' h' hh
    by_cases e : h'.rid = h.rid
    · rw [e, k.record, Option.some.injEq] at hB; rw [e, k.track, Option.some.injEq] at hT
      subst hB hT
      refine ⟨{ B with first := some (h.v.now, keptPts m h B T) }, T, by rw [e]; exact pass_record,
        by rw [e]; exact k.track,
        { r with count := by simpa using r.count, state := ?_, first := fun _ hp => ?_ }⟩
      · by_cases c : j = i ∧ n' = n
        · obtain ⟨rfl, rfl⟩ := c
          simp only [passMid, passSim, passFunc, Plain.put_self]
          exact .inr ⟨_, rfl, rfl⟩
        · have s := r.state
          simp only [passMid, passSim, passFunc, Plain.put_ne _ _ c]
          cases d : m.1.runs j n' <;> simp only [d] at s ⊢
          · exact s
          · exact s
          · exact s.imp id fun ⟨o, a, _⟩ => ⟨o, a, rfl⟩
      · have q : h'.L.req = h.L.req := r.record.2.1.symm.trans k.req
        have hP : h'.P = h.P := congrArg (·.prog) q
        rw [hP]
        exact (k.holds' hX hh e (hP ▸ hp)).2.2
    · have c : ¬ (j = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; cases k.hist.symm.trans hh; exact e rfl
      refine ⟨B', T', (update_of_ne e _ _).trans hB, hT, { r with count := by simpa using r.count, state := ?_ }⟩
      simp only [passMid, passSim, passFunc, Plain.put_ne _ _ c]
      exact r.state
  idle j n' hn := by
    have c : ¬ (j = i ∧ n' = n) := by rintro ⟨rfl, rfl⟩; exact absurd (k.hist.symm.trans hn) (by simp)
    simp only [passMid, passSim, passFunc, Plain.put_ne _ _ c]
    exact k.inv.idle j n' hn
  name rid B' hB := by
    by_cases e : rid = h.rid
    · subst e
      obtain rfl := Option.some.inj (pass_record.symm.trans hB)
      exact ⟨T, k.track, k.name_self ok hX hs⟩
    · have hB' : m.2.1.F.records rid = some B' := (update_of_ne e _ _).symm.trans hB
      obtain ⟨T', hT, r⟩ := k.inv.name rid B' hB'
      exact ⟨T', hT, k.name_other ok hX hs e hB' r⟩
  blank rid hB := by
    have e : rid ≠ h.rid := by rintro rfl; exact absurd (pass_record.symm.trans hB) (by simp)
    exact k.inv.blank rid ((update_of_ne e _ _).symm.trans hB)
  sent := k.inv.sent
  told := k.inv.told
  made g hg := by
    by_cases e : g = h.v.now
    · exact ⟨h.rid, _, _, pass_record, by rw [e]⟩
    · obtain ⟨rid, B', ys, a, b⟩ := k.inv.made g (by simpa only [passMid, passFunc, update_of_ne e] using hg)
      have ne : rid ≠ h.rid := by
        rintro rfl
        rw [k.record, Option.some.injEq] at a; subst a
        exact e (k.first_now ok hX hs b)
      exact ⟨rid, B', ys, (update_of_ne ne _ _).trans a, b⟩
  holds j g := by
    have a := k.inv.holds j g
    by_cases e : g = h.v.now
    · subst e
      split_ifs with c
      · simp only [passMid, passFunc, update_self]; rfl
      · have c' : ¬ (m.2.1.F.holds j h.v.now ∨ (j = i ∧ h.v.now = h.v.now)) := c
        have ji : j ≠ i := fun d => c' (.inr ⟨d, rfl⟩)
        rw [if_neg fun d => c' (.inl d)] at a
        simp only [passGhost, update_of_ne ji]; exact a
    · have q : (passMid m i n h B T).2.1.F.holds j g ↔ m.2.1.F.holds j g := or_iff_left fun c => e c.2
      have w : (passGhost m Γ i h B T).mem j g = Γ.mem j g := by
        by_cases d : j = i
        · subst d; simp only [passGhost, update_self, update_of_ne e]
        · simp only [passGhost, update_of_ne d]
      simp only [q, w]
      split_ifs at a ⊢
      · simpa only [passMid, passFunc, update_of_ne e] using a
      · exact a

end Ripe

end SeedEngine.Proof.Game
