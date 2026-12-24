import Refine.Frazil.Proof.Joined.Key.Plan
import Refine.Frazil.Proof.Joined.Reads
/-! # What a run of key generation holds and takes -/
noncomputable section
namespace Refine.Frazil.Joined.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.SeedEngine.Batch Classical
open frazil.profile (Profile)
open frazil.keygen (Layout)
open seed_engine.program (Plan Program Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
variable {x : Party} {r : Run} {aes : Cipher} {p : Profile} {l : Layout}

theorem prepares (h : Lays p l x.plan) (me : x.me ∈ allTargets x.plan) : x.Prepares := by
  rw [allTargets, h.parties.2.1, Batch.Proof.mem_listed] at me
  simpa [Party.Prepares] using me.2
theorem node_at (R : Runs r x) {w : ℕ} (h : w < x.plan.nodes.val.length) : r.plan.nodes.val[w]? = some (node x.plan w) := by
  rw [R.fixed.1, node, getElem!_pos _ w h, List.getElem?_eq_getElem h]
theorem Opened.last {G : Plan} (R : Plain G) {u ring c t} (h : Opened G u ring c t) : Opened G u ring c (rounds G) :=
  let ⟨a, q, hq, b, _, e⟩ := h; ⟨a, q, hq, b, (R.steps q hq).2.2.2.2.1, e⟩
section
variable (E : Engine) (L : Larger) (W : Words64) (h : Reached aes x) (R : Runs r x) (s : x.stage ≠ .Joined) (s' : x.stage ≠ .Stopped)
include E W h s s'
theorem opened_there {u ring c t} (T : Opened x.plan u ring c t) (ht : t ≤ x.done) : (x.mem.publics u.val).There :=
  let ⟨_, q, a, b, e, f⟩ := T
  E.publics W aes x h s s' q a (e.trans ht) (.inl f) u b
include L R
theorem shows {u c t} (T : Opened x.plan u .Large c t) (ht : t ≤ x.done) : Keygen.Shows r (u, c) := by
  obtain ⟨d, e, i⟩ := public_vec R T.1
  obtain ⟨v, rfl, a⟩ := L.reads _ _ _ _ _ i (opened_there E W h s s' T ht)
  simp only [Keygen.Shows, e, Keygen.wideIn]; exact a
theorem has (pr : x.Prepares) {w c t} (T : Readable x.plan w c t) (ht : t ≤ x.done) : Keygen.Has r (w, c) := by
  obtain ⟨i, o, b, e⟩ := T
  obtain ⟨d, e', j⟩ := point_vec R i
  obtain ⟨v, rfl, a⟩ := L.reads _ _ _ _ _ j (E.points W aes x h s s' pr _ o ⟨b.1, b.2.1.trans ht, b.2.2⟩ e (.inl (by rw [i.2.1]; simp)))
  refine ⟨by simpa only [e', Keygen.wideIn] using a.1, by simp only [e', Keygen.wideIn]; exact a.2, fun y hy => ?_⟩
  rw [node_at R i.1] at hy
  cases hy
  rcases e with ⟨_, _, e⟩ | e <;> simp [e]
end
section
variable (E : Engine) (L : Larger) (W : Words64) (h : Reached aes x) (R : Runs r x) (la : Lays p l x.plan)
include E L W h R la
theorem serves (s : x.stage = .Ready) : Keygen.Serves p l r := by
  have s1 : x.stage ≠ .Joined := by simp [s]
  have s2 : x.stage ≠ .Stopped := by simp [s]
  have pr := prepares la (E.rules W aes x h).2.2.1
  have d := R.view.2.2.1
  refine ⟨fun y hy => has E L W h R s1 s2 pr (la.reads _ y hy) d.le, fun y hy => shows E L W h R s1 s2 (la.sees _ y hy) d.le, fun y hy => ?_,
    fun e => has_rho R.store.publics la.rho.1 (opened_there E W h s1 s2 la.rho (by omega))⟩
  obtain ⟨i, o, t⟩ := la.gives _ y hy
  exact ⟨.inl (R.view.2.1.trans s), R.store.points.1 ▸ i.1, _, node_at R i.1, i.2.1, o, i.2.2, t⟩
theorem ends (hp : Loose p) (s : x.stage = .Passed) (d : x.done = rounds x.plan) : Keygen.Ends l r := by
  have s1 : x.stage ≠ .Joined := by simp [s]
  have s2 : x.stage ≠ .Stopped := by simp [s]
  obtain ⟨ok, -, me, -⟩ := E.rules W aes x h
  have there {u ring c t} (T : Opened x.plan u ring c t) := opened_there E W h s1 s2 (T.last ok.plain) d.ge
  refine ⟨has_rho R.store.publics la.rho.1 (there la.rho), has_t hp la R.store.publics fun y hy => ?_,
    has E L W h R s1 s2 (prepares la me) (la.reads 3 (l.gamma.2, 128) (by simp [Keygen.reads])) (by have := la.rounds; omega)⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact there (la.t.2 k hk)
end
theorem words_fit {ty : UScalarTy} {m : ℕ} [NeZero m] (hm : m ≤ 2 ^ ty.numBits) (v : List (ZMod m)) (h : v.length ≤ Usize.max) :
    Sized v.length m (Script.vec (v.map fun a => (⟨.ofNat _ a.val⟩ : UScalar ty))).val := by
  have e : (Script.vec (v.map fun a => (⟨.ofNat _ a.val⟩ : UScalar ty))).val = v.map fun a => ⟨.ofNat _ a.val⟩ := by simp [Script.vec, h]
  rw [e]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
  exact (Nat.mod_le ..).trans_lt (ZMod.val_lt y)
theorem gifts (L : Larger) (gs : List (Wire × Data)) (h : Reached aes x) (R : Runs r x) (la : Lays p l x.plan) (s : x.stage = .Ready)
    (ok : ∀ g ∈ gs, Meets p l x.done g) : ∃ y, Reached aes y ∧ Runs (gs.foldl Keygen.give r) y ∧ Same x y ∧ y.stage = .Ready ∧
      ∀ w, (x.mem.points w).There ∨ w ∈ gs.map (·.1.val) → (y.mem.points w).There := by
  induction gs generalizing r x with
  | nil => exact ⟨x, h, R, .refl x, s, fun w t => t.elim id nofun⟩
  | cons g gs ih =>
    obtain ⟨n, m, e⟩ := ok g (by simp)
    obtain ⟨i, o, t⟩ := la.gives _ _ m
    have big : n ≤ Usize.max := by have := i.2.2; scalar_tac
    obtain ⟨v, a, b, c⟩ : ∃ v, IsVec (Batch.deg x.plan) (Batch.deg x.plan) (if x.done = 14 then .Residue else .Large) n g.2 v ∧ v.There ∧
        ∀ h y, v ≠ .two h y := by
      split at e <;> obtain ⟨v, e, rfl⟩ := e <;> rw [e]
      · obtain ⟨a, b⟩ := words_fit (ty := .U32) (m := q) (by decide) v big
        rw [if_pos ‹_›]
        exact ⟨.q _, ⟨rfl, a, b, rfl⟩, by simp [Vec.There], by simp⟩
      · rw [if_neg ‹_›]
        exact L.holds _ _ _ _ (words_fit (ty := .U64) (by decide) v big)
    obtain ⟨h', R'⟩ := give_runs h R ⟨i, o, .inl s, t⟩ a b fun _ _ e => absurd e (c _ _)
    obtain ⟨y, p1, p2, p3, p4, k⟩ := ih (x := x.give g.1.val v) h' R' la s fun g m => ok g (by simp [m])
    refine ⟨y, p1, p2, p3, p4, fun w hw => k w ?_⟩
    by_cases c : w = g.1.val
    · exact .inl (by simpa [Party.give, c] using b)
    · exact hw.imp (fun i => by simpa [Party.give, Function.update_of_ne c] using i) fun i => by simpa [c] using i

end Refine.Frazil.Joined.Key
