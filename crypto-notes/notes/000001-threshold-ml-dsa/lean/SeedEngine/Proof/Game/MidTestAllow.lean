import SeedEngine.Proof.Game.MidTestFacts
/-! On a complete and sound view the functionality allows a pass, and the call is fair. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem owner_prep {P : G.Program} (hP : P.Shape X) {p : G.Place} (ho : P.owner (.prog p) = some j) :
    j ∈ P.preparers ∧ P.when (.prog p) = P.round p ∧ 1 ≤ P.round p := by
  have := (hP.places p).1
  unfold Program.Fitted at this
  unfold Program.owner at ho
  unfold Program.when
  cases e : P.role p <;> simp only [e] at this ho ⊢ <;> cases ho
  all_goals exact ⟨this.2, by simp, this.1⟩

theorem label_eq (e : h'.v = h.v) (r : ℕ) : h'.label r = h.label r := by unfold Past.label; rw [e]

namespace Ripe
variable (k : Ripe X M m Γ i n h B T)
include k

theorem other (hh : Γ.hist j n' = some h') (e : h'.v = h.v) : RunOk X m none j n' h' B T :=
  have e' : h'.rid = h.rid := congrArg View.rid e
  k.inv.runOk hh (e' ▸ k.record) (e' ▸ k.track)

/-- Each place with pads or covers has completed on the view. -/
theorem done_all (hX : X.Ok M) (e : h'.v = h.v) (q : h'.L.req = h.L.req) {y : G.Spot}
    (hy : h.P.when y ≠ 0) (ho : h.P.owner y = none) : Done m.1 h' y := by
  have hP : h'.P = h.P := congrArg (·.prog) q
  have all : ∀ l ∈ h.P.preparers \ G.corrupt, (m.1.sent (h.P.when y) (h'.label (h.P.when y)) l).isSome := fun l hl => by
    obtain ⟨a, b⟩ := mem_sdiff.1 hl
    obtain ⟨n'', h'', c, d, f, g⟩ := k.holds hX a b
    have hP' : h''.P = h.P := congrArg (·.prog) f
    have le := when_le_last (k.good hX).shape y
    exact (k.inv.sent _ _ _).2 ⟨n'', h'', c, by rw [hP']; exact a, by omega, by omega, by rw [hP']; exact le,
      by rw [label_eq e, label_eq d]⟩
  unfold Done
  rw [hP]
  exact ⟨ho, fun l hl => all l (sdiff_subset_sdiff (Wholes.senders_sub (k.good hX).shape y) Subset.rfl hl),
    fun _ => Pack.earlier_all all⟩

theorem recorded_padded (ok : G.Ok) (hX : X.Ok M) {y : G.Spot} (hr : h.P.Recorded y) (ho : h.P.owner y = none) :
    (T.record y).isSome := by
  obtain ⟨l, hp, hl', hl⟩ := Wholes.honest_server ok (k.good hX).shape hr.1 ho hr.2.1
  obtain ⟨n', h', a, b, c, d⟩ := k.holds hX hp hl'
  have hP : h'.P = h.P := congrArg (·.prog) c
  have le := when_le_last (k.good hX).shape y
  have := ((k.other a b).done (by rw [hP]; exact hp) y (by rw [hP]; exact hr.1) (by rw [hP]; omega) (by rw [hP]; exact hl)
    (k.done_all hX b c hr.1 ho)).1 (by rw [hP]; exact hr)
  rw [this]; rfl

theorem recorded_matched (ok : G.Ok) (hX : X.Ok M) {p : G.Place} (hp : h.P.Matched p) : (T.record (.prog p)).isSome := by
  have sh := (k.good hX).shape
  have fit := (sh.places p).1
  unfold Program.Fitted at fit
  unfold Program.Matched at hp
  have ns : ∀ {r}, h.P.role p = r → (∀ S a w c b, r ≠ .sum S a w c b) → ¬ h.P.IsSum (.prog p) := by
    rintro r e hr ⟨p', S, a, w, c, b, e', e''⟩
    cases e'; exact hr S a w c b (e.symm.trans e'')
  have ng : ∀ {r}, h.P.role p = r → (∀ j a, r ≠ .note j a) → (∀ j a, r = .input j a → j ∉ G.plus.1) →
      ¬ h.P.Given (.prog p) := by
    rintro r e h1 h2 ⟨p', e', ⟨j, a, e''⟩ | ⟨j, a, e'', hj⟩⟩
    · cases e'; exact h1 j a (e.symm.trans e'')
    · cases e'; exact h2 j a (e.symm.trans e'') hj
  cases e : h.P.role p with
  | input l a =>
    simp only [e] at fit hp
    have ho : h.P.owner (.prog p) = some l := by simp only [Program.owner, e]
    have hw := (owner_prep sh ho).2.1
    obtain ⟨n', h', a', b, c, d⟩ := k.holds hX fit.2 fun hc => hp (ok.within hc)
    have hP : h'.P = h.P := congrArg (·.prog) c
    have le := when_le_last sh (.prog p)
    obtain ⟨z, -, w⟩ := (k.other a' b).lists (by rw [hP]; exact fit.2) (h.P.round p) fit.1 (by omega) (by rw [hP]; omega)
    have := (w (.prog p) (by rw [hP]; exact hw) (by rw [hP]; exact ho)).2 (by
      rw [hP]
      refine ⟨by omega, ns e (by simp), ng e (by simp) ?_, fun j' hj' => ?_, nofun⟩
      · rintro j a ⟨⟩; exact hp
      · rw [ho] at hj'; cases hj'; exact hp)
    rw [this]; rfl
  | kept S φ =>
    simp only [e] at fit
    have ho : h.P.owner (.prog p) = none := by simp only [Program.owner, e]
    exact k.recorded_padded ok hX ⟨by simp only [Program.when, e]; omega, ns e (by simp), ng e (by simp) (by simp),
      by simp [ho], nofun⟩ ho
  | opened S φ how =>
    simp only [e] at fit
    have ho : h.P.owner (.prog p) = none := by simp only [Program.owner, e]
    exact k.recorded_padded ok hX ⟨by simp only [Program.when, e]; omega, ns e (by simp), ng e (by simp) (by simp),
      by simp [ho], nofun⟩ ho
  | loose S φ w =>
    simp only [e] at fit
    have ho : h.P.owner (.prog p) = none := by simp only [Program.owner, e]
    exact k.recorded_padded ok hX ⟨by simp only [Program.when, e]; omega, ns e (by simp), ng e (by simp) (by simp),
      by simp [ho], nofun⟩ ho
  | idle => simp only [e] at hp
  | note => simp only [e] at hp
  | sum => simp only [e] at hp

variable (ok : G.Ok) (hX : X.Ok M) (hs : T.Sound (M h.P) h.P (m.1.table h.P) h.v (m.1.sums h.P T h.v))
include ok hX hs

omit ok hX in
theorem unspoiled : T.spoil = none ∧ ¬ B.spoiled := by
  have := k.name.spoil
  cases e : T.spoil with
  | none => rw [e] at this; exact ⟨rfl, this.1⟩
  | some W => rw [e] at this; exact absurd this.2.1 hs.1

theorem stage_eq : B.stage = h.P.span := by
  have := (k.name.calm hs.1).1
  rw [k.main ok hX hs.1, k.req, k.full.1] at this
  exact this.trans (min_eq_right h.P.span_le_last)

theorem run_eq : B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv = h.P.replies h.v.seen := by
  have sh := (k.good hX).shape
  have tr := sound_true ok (k.good hX) (k.inv.whole ok hX k.hist k.full k.record k.track) hs
  have nm := (k.name.calm hs.1).2.1
  rw [k.main ok hX hs.1, k.req, k.stage_eq ok hX hs] at nm
  unfold Record.run
  rw [k.stage_eq ok hX hs]
  have := run_true (P := h.P) (W := (m.2.1.world h.rid B).toHand) (x := B.privs h.L.priv) (named := B.named)
    (fun p hp => reply_idle _ (Nat.eq_zero_of_le_zero (hp ▸ when_prog_le h.P p))) tr.1 nm h.P.span le_rfl
  rw [show B.hand (m.2.1.F.streams B.req.prog h.rid) = (m.2.1.world h.rid B).toHand from rfl,
    show B.req.prog = h.P from congrArg (·.prog) k.req]
  exact this.trans (funext fun p => if_pos (Nat.lt_succ_of_le (sh.round_span p)))

theorem allows : B.Allows (m.2.1.F.streams B.req.prog h.rid) h.L.priv (h.P.replies h.v.seen) := by
  have sh := (k.good hX).shape
  have tr := sound_true ok (k.good hX) (k.inv.whole ok hX k.hist k.full k.record k.track) hs
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  have le := depth_le_last h.P
  unfold Record.Allows
  simp only [k.run_eq ok hX hs, show B.hand (m.2.1.F.streams B.req.prog h.rid) = (m.2.1.world h.rid B).toHand from rfl]
  simp only [hP]
  refine ⟨(k.unspoiled hs).2, (k.stage_eq ok hX hs).ge, trivial, fun j hj hj' r r1 r2 => ?_, fun p v hv => ?_, tr.2.1, tr.2.2,
    fun r r1 r2 => ?_⟩
  · obtain ⟨n', h', a, b, c, d⟩ := k.holds hX hj hj'
    have hP' : h'.P = h.P := congrArg (·.prog) c
    refine ⟨_, (k.other a b).given (by rw [hP']; exact hj) r r1 (by omega) (by rw [hP']; exact r2), ?_⟩
    rw [hP']
    show h.P.pub (h.P.before r (h.P.replies (h'.v.upto (r - 1)).seen)) = _
    rw [b, (Agree.upto h.v (r - 1)).before (by omega)]
  · obtain ⟨-, j, ho, hj⟩ := k.name.owned p (by rw [hv]; rfl)
    rw [hP] at ho
    obtain ⟨n', h', a, e⟩ := (k.name.started j).1.1 hj
    obtain ⟨hp, hw, h1⟩ := owner_prep sh ho
    obtain ⟨b, c, -⟩ := k.holds' hX a e hp
    have hP' : h'.P = h.P := congrArg (·.prog) c
    have r := k.other a b
    have o := (r.own p v (by rw [hP']; exact ho) hv).2
    have s := r.stands (.prog p) (by rw [hP']; exact ho) (by rw [hP']; omega) (by
      rw [hP', b, k.full.1]; exact when_le_last sh _)
    rw [hP'] at o s
    rw [hw, b] at s
    exact s.trans o.symm
  · rw [← pub_upto]
    exact k.run.tests r r1 (by rw [k.full.1]; omega) r2

theorem fair (got pts) : Fair M m.2.1 (.inl (.inr (.judge i n (some (h.v.now, h.P.replies h.v.seen, got, pts))))) := by
  intro rid r B' x st hB hx _
  have s := k.run.state
  rw [k.live] at s
  obtain rfl : rid = h.rid := by rw [s.2.2] at st; cases st; rfl
  rw [k.record, Option.some.injEq] at hB; subst hB
  rw [k.run.record.2.2.1, Option.some.injEq] at hx; subst hx
  have hP : B.req.prog = h.P := congrArg (·.prog) k.req
  refine ⟨by rw [hP]; exact (k.stage_eq ok hX hs).ge, k.run_eq ok hX hs, fun p hp => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (k.recorded_matched ok hX (hP ▸ hp))
  obtain ⟨v, z, lg, ag⟩ := k.name.matched (k.unspoiled hs).1 p b hp hb
  refine ⟨_, lg, ?_, (k.name.calm hs.1).2.2.1 p (by rw [lg]; rfl)⟩
  have := ag (.inl hs.1)
  rw [k.main ok hX hs.1] at this
  rw [← hP]; exact this

theorem first_ok : B.first.elim (m.2.1.F.made h.v.now = none) fun a => a.1 = h.v.now := by
  cases e : B.first with
  | none =>
    show _ = none
    by_contra hn
    obtain ⟨rid, B', ys, a, b⟩ := k.inv.made h.v.now (Option.isSome_iff_ne_none.2 hn)
    obtain rfl := k.own_digest a b
    rw [k.record, Option.some.injEq] at a; subst a
    rw [e] at b; cases b
  | some a =>
    show a.1 = _
    rw [← k.name.peak a.1 a.2 e, k.main ok hX hs.1]

end Ripe

end SeedEngine.Proof.Game
