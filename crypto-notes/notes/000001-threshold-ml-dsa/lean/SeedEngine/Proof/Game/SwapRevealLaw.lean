import SeedEngine.Proof.Game.SwapKeeps
/-! The laws of revealed values in both modes. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
namespace Reveal
variable {s : Vault G} {rid : G.Dg} {B : G.Record} {S : Finset G.Spot} {v : G.Seen} {zc : ℕ → G.K.Λ} {ask : Finset G.Place}

/-- Both hidden streams of a name. -/
def bothAt (rid : G.Dg) : Lens (Omega G) (G.Stream × G.Side) where
  get ω := (ω.1 rid, ω.2 rid)
  set ω a := (update ω.1 rid a.1, update ω.2 rid a.2)
  get_set _ _ := by simp
  set_get _ := by simp
  set_set _ _ _ := by simp

/-- The hidden stream of the program under a name. -/
def progAt (rid : G.Dg) : Lens (Omega G) G.Stream where
  get ω := ω.1 rid
  set ω a := (update ω.1 rid a, ω.2)
  get_set _ _ := by simp
  set_get _ := by simp
  set_set _ _ _ := by simp

theorem streams_of {k} (hk : s.F.known = some k) (ω ω₁ : Omega G) (n : G.Dg) {P : G.Program} :
    (plug s ω).F.streams P n = pick (ω.1 n) ((plug s ω₁).F.streams P n) := by
  rw [plug_streams hk, plug_streams hk, pick_pick]

theorem streams_same {k} (hk : s.F.known = some k) {ω ω₁ : Omega G} {n : G.Dg} {P : G.Program} (e : ω.1 n = ω₁.1 n) :
    (plug s ω).F.streams P n = (plug s ω₁).F.streams P n := by
  rw [plug_streams hk, plug_streams hk, e]

theorem side_of {ks} (hk : s.kside = some ks) (ω : Omega G) (n : G.Dg) {P : G.Program} :
    ((plug s ω).streams P).2 n = pick (ω.2 n) (ks P n) := by
  show pick (ω.2 n) (s.kside.getD _ P n) = _
  rw [hk]; rfl

theorem world_of {k ks} (hk : s.F.known = some k) (hks : s.kside = some ks) (ω ω₁ : Omega G) (n : G.Dg) (C : G.Record) :
    (plug s ω).world n C = worldWith ((plug s ω₁).world n C) ((bothAt n).get ω) := by
  simp only [Vault.world, worldWith, side_of hks, pick_pick, streams_of hk ω ω₁]
  rfl

theorem counted_of {P : G.Program} {y : G.Spot} {u : G.Seen} (h : Serves P y u) : Counted P y := by
  cases y
  case prog => exact h.1
  case bundle => exact h.1.2.2.2.2 ⟨_, rfl⟩
  all_goals trivial

theorem left_law (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M s) (hB : s.F.records rid = some B) (hj : B.Joined)
    (hks : s.kside.isSome) (hS : ∀ y ∈ S, s.log rid y = none ∧ Serves B.req.prog y v ∧
      ∀ p, y = .prog p → (s.opened rid).isSome → B.req.prog.Loose p) (hl : ∃ ω, Left M (plug s ω)) (x : G.Priv) :
    (among fun ω => Left M (plug s ω)).map
        (fun ω => cutTo (· ∈ S) (actual B.req.prog ((plug s ω).world rid B) (B.privs x) v zc)) =
      (unif G.Msg).map (cutTo (· ∈ S)) := by
  have K := hs.kept rid B hB
  have hP := K.good hX
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 K.known
  obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.1 hks
  obtain ⟨ω₁, h₁⟩ := id hl
  let w : Views G := fun y => if y ∈ S then some (v, zc) else (s.log rid y).map fun l => (l.1, l.2.1)
  have hw : ∀ y l, w y = some l → Serves B.req.prog y l.1 := fun y l e => by
    simp only [w] at e
    split_ifs at e with a
    · cases e; exact (hS y a).2.1
    · obtain ⟨l', a', rfl⟩ := Option.map_eq_some_iff.1 e
      exact (K.log y l' a').2.2
  have one := tau_oneOne (N := M B.req.prog) ok hP (W := (plug s ω₁).world rid B) (K.values _) hw (B.privs x)
  have rest (ω) (h : Left M (plug s ω)) : (M B.req.prog).rest (pick (ω.1 rid) ((plug s ω₁).F.streams B.req.prog rid)) =
      (M B.req.prog).rest ((plug s ω₁).F.streams B.req.prog rid) := by
    rw [← streams_of hk]
    exact Option.some.inj ((h rid B hB).1.trans (h₁ rid B hB).1.symm)
  have law := one.law (bothAt rid) hl rest (S := (· ∈ S)) (fun y hy => counted_of (hS y hy).2.1) ?_
  · rw [← law]
    congr 1
    funext ω y
    simp only [cutTo]
    split_ifs with a
    · simp only [tau, w, if_pos a, world_of hk hks ω ω₁]
    · rfl
  intro ω a h ha same n C hC
  by_cases e : n = rid
  · subst e
    obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
    have pin : some ((M C.req.prog).rest ((plug s ((bothAt n).set ω a)).F.streams C.req.prog n)) = s.pin n := by
      rw [streams_of hk _ ω₁]
      simp only [bothAt, update_self]
      exact (congrArg some ha).trans (h₁ n C hB).1
    have wa : (plug s ((bothAt n).set ω a)).world n C = worldWith ((plug s ω₁).world n C) a := by
      rw [world_of hk hks _ ω₁, (bothAt n).get_set]
    refine ⟨pin, fun y l x' hy => ?_, fun a₀ h₀ p hp hn => ?_⟩
    · have hy : s.log n y = some l := hy
      have ny : y ∉ S := fun c => by rw [(hS y c).1] at hy; cases hy
      have := same y (counted_of (K.log y l hy).2.2) ny
      simp only [tau, w, if_neg ny, hy, Option.map_some] at this
      rw [wa, actual_priv hP.shape (K.log y l hy).2.2.1 (privs_eq ok hP.shape hj x' x), this, ← world_of hk hks]
      exact (h n C hB).2.1 y l x hy
    · have op : (s.opened n).isSome := by rw [show s.opened n = some a₀ from h₀]; rfl
      have old := (h n C hB).2.2 a₀ h₀ p hp hn
      have pc := apart_piece hP (K.spoiled (K.opened op)).1 (K.values _) (K.alike (h n C hB).1 pin) rfl (x := C.privs x)
        (w := fun p => (w (.prog p)).map fun l => C.req.prog.replies l.1) (fun q hq hq' => by
          have := same (.prog q) hq fun c => hq' ((hS _ c).2.2 q rfl op)
          rw [← wa, ← world_of hk hks, tau_prog hq, tau_prog hq] at this
          exact this.symm) p hp hn
      refine Eq.trans ?_ (old.trans pc)
      rw [plug_streams hk, plug_streams hk, pick_pick, pick_pick]
  · have e1 : (plug s ((bothAt rid).set ω a)).F.streams C.req.prog n = (plug s ω).F.streams C.req.prog n :=
      streams_same hk (update_of_ne e _ _)
    have e2 : (plug s ((bothAt rid).set ω a)).world n C = (plug s ω).world n C := by
      simp only [Vault.world, e1, side_of hks]
      simp only [bothAt, update_of_ne e]
    rw [e1, e2]
    exact h n C hC

/-- Values at places of the program, as a message. -/
def liftR (e : G.Replies) : G.Msg
  | .prog p => e p
  | _ => 0

theorem oneOne_liftR {A : Type} {K : A → Prop} {J : G.Place → Prop} {f : A → G.Replies} (h : OneOne K J f) :
    OneOne K (fun y => ∃ p, y = .prog p ∧ J p) fun a => liftR (f a) := by
  refine ⟨fun a a' k k' e => h.inj a a' k k' fun p hp => e _ ⟨p, rfl, hp⟩, fun m => ?_⟩
  obtain ⟨a, k, e⟩ := h.surj fun p => m (.prog p)
  exact ⟨a, k, by rintro _ ⟨p, rfl, hp⟩; exact e p hp⟩

/-- On the run of the functionality, the value that stands for missing private values is not read. -/
theorem ran_priv (ok : G.Ok) (hP : B.req.prog.Shape X) (hj : B.Joined) (t) (x x' : G.Priv) {p : G.Place}
    (hp : B.req.prog.Matched p) : B.req.prog.truth (B.hand t) (B.privs x) (B.run t x) p =
      B.req.prog.truth (B.hand t) (B.privs x') (B.run t x') p := by
  rw [Record.run, run_priv hP (privs_eq ok hP hj x x')]
  refine truth_priv (fun j a e => ?_) _
  have f := (hP.places p).1
  simp only [Program.Fitted, Program.Matched, e] at f hp
  exact privs_eq ok hP hj x x' j f.2 hp

theorem right_law (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M s) (hB : s.F.records rid = some B) (hj : B.Joined)
    (hask : ∀ p ∈ ask, s.log rid (.prog p) = none ∧ B.req.prog.Matched p) (hr : ∃ ω, Right M (plug s ω)) (x : G.Priv) :
    (among fun ω => Right M (plug s ω)).map (fun ω => cutTo (fun y => ∃ p, y = .prog p ∧ p ∈ ask)
        (liftR (B.req.prog.truth (B.hand ((plug s ω).F.streams B.req.prog rid)) (B.privs x)
          (B.run ((plug s ω).F.streams B.req.prog rid) x)))) =
      (unif G.Msg).map (cutTo fun y => ∃ p, y = .prog p ∧ p ∈ ask) := by
  have K := hs.kept rid B hB
  have hP := K.good hX
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 K.known
  obtain ⟨ω₁, h₁⟩ := id hr
  have one := oneOne_liftR (run_oneOne hP (K.values ((plug s ω₁).F.streams B.req.prog rid)) (B.privs x) B.named B.stage)
  have rest (ω) (h : Right M (plug s ω)) : (M B.req.prog).rest (pick (ω.1 rid) ((plug s ω₁).F.streams B.req.prog rid)) =
      (M B.req.prog).rest ((plug s ω₁).F.streams B.req.prog rid) := by
    rw [← streams_of hk]
    exact Option.some.inj ((h rid B hB).1.trans (h₁ rid B hB).1.symm)
  have law := one.law (progAt rid) hr rest (S := fun y => ∃ p, y = .prog p ∧ p ∈ ask)
    (fun y ⟨p, a, b⟩ => ⟨p, a, (hask p b).2⟩) ?_
  · rw [← law]
    congr 1
    funext ω
    rw [streams_of hk ω ω₁]
    rfl
  intro ω a h ha same n C hC
  by_cases e : n = rid
  · subst e
    obtain rfl : C = B := Option.some.inj ((show s.F.records n = some C from hC).symm.trans hB)
    have st : (plug s ((progAt n).set ω a)).F.streams C.req.prog n = pick a ((plug s ω₁).F.streams C.req.prog n) := by
      rw [streams_of hk _ ω₁]
      simp only [progAt, update_self]
    rw [st]
    refine ⟨(congrArg some ha).trans (h₁ n C hB).1, fun p l x' hp hy => ?_⟩
    have hy : s.log n (.prog p) = some l := hy
    have mp : C.req.prog.Matched p := (K.log _ l hy).2.2.1
    have := same (.prog p) ⟨p, rfl, mp⟩ (by
      rintro ⟨q, c, d⟩
      cases c
      rw [(hask p d).1] at hy; cases hy)
    rw [ran_priv ok hP.shape hj _ x' x mp, ← (h n C hB).2 p l x hp hy, streams_of hk ω ω₁]
    exact this
  · have e1 : (plug s ((progAt rid).set ω a)).F.streams C.req.prog n = (plug s ω).F.streams C.req.prog n :=
      streams_same hk (update_of_ne e _ _)
    rw [e1]
    exact h n C hC
end Reveal

end SeedEngine.Proof.Game.Swap
