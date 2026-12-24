import Rime.BoundSessions.Proof.KeyGeneration.CountBox
import Rime.BoundSessions.Proof.KeyGeneration.EndPass
import Rime.Proof.KeyGeneration.EndSeen
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Twin Twin.fixed Twin.of_calls Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.«then» calls images twinO_discard twinO_fail twinO_ite twinO_pure twin_call twin_each twin_ite twin_pure twin_sample)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Ending
export Rime.Keygen.Ending (merge plain_noDraw starImage)
end Rime.BoundSessions.Keygen.Ending
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.BoundSessions.Keygen.Ending
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {g₁ : (z : _) → Below T z} {g : (z : _) → Both T z}
  {b : Box' T} {vs : Party G → G.W.identity.VK} {d : Dealt.State T}
theorem read_noDraw (s : Box' T) (x) : NoDraw (read C' ld 13 s x) := plain_noDraw (read_plain 13 s x)
theorem must_noDraw (p : Prop) : NoDraw (must p : Act T Unit).run := by unfold must; split_ifs <;> trivial
theorem up_noDraw {α} {p : Low T α} (h : NoDraw p) : NoDraw (up p).run := noDraw_bind h fun _ => trivial
theorem must_eval {p : Prop} {u} : Hop.eval g₁ (must p : Act T Unit).run = some u ↔ p := by unfold must; split_ifs with e <;> simp [e]
theorem up_eval {α} (p : Low T α) : Hop.eval g₁ (up p).run = some (Hop.eval g₁ p) := eval_optionLift ..
theorem got_eval {α} (x : Option α) : Hop.eval g₁ (got x : Act T α).run = x := rfl
theorem coins_noDraw (pid) (c : Party G → Key) :
    NoDraw (each G.n fun j => if Honest j then pure 0 else base (T := T) (.h (.coin pid j (c j)))) :=
  noDraw_each fun j => by split_ifs; exacts [trivial, fun _ => trivial]
theorem seen_sure (s : Box' T) (c) {r} (h : some r ∈ (fixed g₁ (act C' ld 13 s (.seen c)).run).support) :
    r.2 = { s with seen := some (c, s.rho₀, s.sid₀, s.A₀) } := by
  have n : NoDraw (act C' ld 13 s (.seen c)).run := by
    simp only [act, discard_bind]
    exact noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind (up_noDraw (coins_noDraw ..)) fun _ => noDraw_optionBind (must_noDraw _) fun _ =>
      noDraw_optionBind (up_noDraw (read_noDraw ..)) fun _ => noDraw_optionBind (up_noDraw (plain_noDraw (ask_plain ..))) fun _ => trivial
  rw [fixed_eval g₁ n, PMF.mem_support_pure_iff, eq_comm] at h
  simp only [act, hash, discard_bind, eval_optionBind, got_eval, up_eval, Option.bind_eq_some_iff, Option.bind_some, must_eval, eval_optionPure] at h
  obtain ⟨⟨k, V, cs, ds⟩, ht, pid, hp, -, -, -, m, e⟩ := h
  have e' : Hop.eval g₁ (read C' ld 13 s (.rho V c)) = (s.rho₀, s.sid₀) := by
    simp only [read, ht, m.1, Nat.reduceLeDiff, and_self, if_true, Option.getD_some, eval_bind, eval_pure]
    obtain rfl : pid = s.pid.getD 0 := by simp [hp]
    rw [if_pos m.2.1]; rfl
  simp only [e', ask, Nat.reduceLeDiff, and_self, if_true, eval_pure, Option.some.injEq] at e
  rw [← e]
theorem seen_sim (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (c) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.seen c)) (finish C' ld (.seen c) (b, vs)) :=
  sim_twin L I _ (Rl := fun r r' => r = (r'.1, merge C' ld r'.2 d)) (by
    simp only [act, hash, ask, merge, read]
    repeat' first
      | intro _ | with_reducible rfl | with_reducible exact twinO_got' _
      | with_reducible exact twinO_fail | with_reducible exact twinO_pure rfl | with_reducible exact twin_sample _ | with_reducible exact twin_pure rfl | exact twinO_pure rfl
      | apply twinO_up | apply twinO_discard | apply twinO_must | apply twinO_ite | apply twin_ite | apply twin_each
      | with_reducible apply TwinO.then | with_reducible apply TwinO.over | with_reducible apply Twin.then | with_reducible apply Twin.over
      | exact Twin.of_calls ⟨Nat.le_of_eq rfl, fun _ => trivial⟩ | apply TwinO.then | split) fun _ r' e m => ⟨e, seen_sure b c m ▸
    ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, by simp, I.image, I.hid, I.shown, I.img, I.sent⟩⟩
theorem image_sim (I : Inv C' ld g₁ g b vs d) (V ims) : Sim C' ld g₁ g vs d (refuse C' ld 13 (merge C' ld b d) (.image V ims)) (finish C' ld (.image V ims) (b, vs)) :=
  sim_of I _ fun F F' le => le_trans (worthO_must_le fun m => worthO_got_le fun y (h : d.star = some y) => worthO_got_le fun E hE =>
    worthO_got_le fun v hv => by
    subst hE
    have i : b.image = none := by simpa [merge] using m.1
    have hv : b.seen = some v := hv
    have s : ¬ b.si.isSome := fun s => by obtain ⟨x, _, _, e, -⟩ := I.shown s; simp [i] at e
    simp only [act, Nat.reduceLeDiff, if_true, bind_map_left, worthO_bind, worthO_up, worthO_pure, worthO_must, worthO_got, i, m.2, I.piece, h, hv,
      and_self, Option.map_some, Option.elim_some, fixed, sample]
    refine avg_le_avg fun r _ => ?_
    have := le (some (r.1, List.ofFn r.2)) { b with image := some (V, ims.set ((dealtBy ld).idxOf C') (image v.2.2.2 0), r.1, List.ofFn r.2) } d
      ⟨I.rho, I.A, I.ok, I.lost, I.won, I.vs, I.ks, I.piece, I.seen, by simp [h, m.2], I.hid, fun x => absurd x s, I.img, I.sent⟩
    simpa [merge, starImage, h, (I.seen v hv).2, I.A, I.piece, hv] using this) (side_worth I _ F')
theorem read_merge (I : Inv C' ld g₁ g b vs d) (x) : read C' ld 13 (merge C' ld b d) x = read C' ld 13 b x := by
  cases x <;> try rfl
  by_cases s : b.si.isSome
  · obtain ⟨x, _, _, e, -, -, -, k, -⟩ := I.shown s
    simp only [read, merge, e, Option.map_some, k]
  · have s : b.si = none := by simpa using s
    simp only [read, merge, s]
    cases b.image <;> simp
theorem pub_sim (L : Link g₁ (fun z => g (.inl z)) fun z => g (.inr z)) (I : Inv C' ld g₁ g b vs d) (z) :
    Sim C' ld g₁ g vs d (answer C' ld 13 (.pub z) (merge C' ld b d)) (finish C' ld (.pub z) (b, vs)) := fun F F' _ le => by
  simp only [answer, finish, fixed_map, ran_map, avg_map]
  rcases z with x | rho | x | y
  · have e : read C' ld 13 (b.data.box T) x = read C' ld 13 b x := by cases x <;> rfl
    simp only [answerOf, ask, read_merge I, e]
    erw [ran_side, avg_map]
    exact (read_twin C' ld b x).fixed L.rest fun _ _ e => e ▸ le _ _ _ I
  · simp only [answerOf]
    erw [ran_side, avg_map]
    exact Twin.fixed (Rl := Eq) (c := given) (twin_ite (fun _ => twin_pure rfl) fun _ => twin_call (V := Below T) rfl) L.rest
      fun _ _ e => e ▸ le _ _ _ I
  · simp only [answerOf]; erw [ran_down]
    exact ((avg_pure ..).le.trans (L.s x ▸ le _ _ _ I)).trans (Eq.ge (avg_pure ..))
  · simp only [answerOf]; erw [ran_down]
    exact ((avg_pure ..).le.trans (L.f y ▸ le _ _ _ I)).trans (Eq.ge (avg_pure ..))
end Rime.BoundSessions.Keygen.Ending
