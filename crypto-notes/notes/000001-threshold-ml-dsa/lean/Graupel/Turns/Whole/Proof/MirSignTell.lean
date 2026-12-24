import Graupel.Proof.Top.MirSignTell
import Graupel.Turns.Whole.Proof.MirSignOpen
open Graupel.Proof
/-! Graupel with tokens: step R2 keeps the relation. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {δ X : Type} {w : Under E Z C} {l : Seen E}
open Graupel.Proof.Up (steerOf cellsOf)
theorem law_flood (n a) : (unif (Fin 1 → NoiseBytes)).map (fun u (k : Fin 1) => Noise.flood.value (u k)) =
    Up.Tokens.Draws.dist (n, a, .noise .value 1) := Graupel.Mirror.law_flood n a
namespace Ground
variable {G : Ground F Z C} {p : Secrets}
theorem Reads.pick {ev : Graupel.Code E δ → X} (h : G.Reads ev) (A μ y) : Yields ev (pickChallenge A μ y) (steerOf G.low.top A μ y) :=
  (Yields.each (w := cellsOf G.low.top A μ y) fun _ => h.oracle (.H _)).bind
    ((Yields.each fun _ => (h.oracle (.H _)).map _).bind (.pure _))
theorem opening_some {P st L x y} (e : G.low.opening P st L x = some y) : ∀ k ∈ P, y k = (G.low.lot (st k) ((x k).getD 0)).2 := by
  unfold Low.opening at e
  split_ifs at e
  cases e
  exact fun k m => if_pos m
theorem value_eq (i : Party) (t : Task) (ct : Ciphertext) (c : Fin 1 → NoiseBytes) :
    noisy (setup E Z C) (2 ^ 8 * P4) .value ((setup E Z C).ofL (G.task t).set (G.store.share (G.task t)) ct i) (fun k => Noise.flood.value (c k)) 0 =
      smudge E .flood (2 ^ 8 * P4) (coefficients (phaseShare (G.secrets i) t.signers ct) 0) (c 0) := rfl
set_option maxRecDepth 20000 in
/-- The share of v for one attempt. -/
theorem sim_value {i t n a o} {v : Kept E × Pick} {W : Wide.Tokens.Content (setup E Z C)} (hi : i ∉ C)
    (wv : G.Waved l i t (W.rid (links F Z C)) W) (listed : hashed F Z C (W.seedsIn (links F Z C) o) ∈ l)
    (e : w.mem.tries n a = .steered (G.attempt i t n a v.1.block) W o v.2) (d : G.Dithered w i t n a v.1 false) :
    G.Sim (G.secrets i) (old (shareValue (G.secrets i) t.signers ((links F Z C).hash (W.seedsIn (links F Z C) o)) a v))
      (Graupel.Turns.Whole.wide (.tell n a)) l w fun x l' y w' => y = some x ∧ G.Within w n (fun j => j = a ∧ True) l' w' ∧
        w'.mem.tries n a = .told (G.attempt i t n a v.1.block) W o v.2 ∧ G.Dithered w' i t n a v.1 true := by
  refine .hashOld fun _ X Y _ u => ?_
  rw [val_wide, Low.val_tell e (d.2 _ nofun nofun), val_old, val_coins hi]
  refine le_trans (Hop.avg_le_avg fun c _ => ?_) ((Hyb.avg_map ..).symm.trans (congrArg (avg · _) (law_flood n a))).le
  have task := wv.2.1.task
  refine (val_yields ((gives_pad hi wv.1 .value nofun _ ((G.attempt i t n a v.1.block).onL G.low.T W o v.2) task rfl _ _).map _)).trans_le
    (u _ _ _ _ ⟨?_, .still (A := fun _ => True) trivial (by rfl) (fun _ _ _ z => setAt_other _ _ z) (by rfl) fun x m => ?_, put_self .., ?_, fun k z z' => ?_⟩)
  · rw [task, add_assoc]; exact congrArg some (congrArg₂ (· + ·) (congrArg Int.cast (value_eq i t _ c)) (Eq.refl _))
  · rcases List.mem_cons.1 m with rfl | m
    · refine .inr ((wv.mono (List.subset_cons_self ..)).fit rfl fun y m => ?_)
      simp only [Wide.Tokens.Input.hashed, Wide.Tokens.At.onL, Wide.Tokens.Content.chain, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with m | m | m | rfl | m | m | rfl
      exacts [.inl m, .inr (.inl m), .inr (.inr (.inl m)), .inr (.inr (.inr (.inr (.inr (List.mem_cons_self ..))))),
        .inr (.inr (.inr (.inl m))), .inr (.inr (.inr (.inr (.inl m)))),
        .inr (.inr (.inr (.inr (.inr (List.mem_cons_of_mem _ listed)))))]
    · exact .inl m
  · obtain ⟨z, e₁, e₂⟩ := d.1
    exact ⟨z, (setAt_ne _ (by simp) _).trans e₁, e₂⟩
  · exact (setAt_ne _ (fun c => z' rfl 1 (by cases c; rfl)) _).trans (d.2 k z nofun)

theorem opened_keeps (G : Ground F Z C) {s : State E} {r : ℕ} {t rid view μ x kept}
    (h : s.run r = .opened t rid view μ x kept) (o) : G.Keeps s r (.openers o) := by
  intro i g l w _ hi all mem _
  have h' : (s.bare G.offset).run r = .opened t rid view μ x fun a => (kept a).map Kept.shown := congrArg Run.bare h
  have sec : (s.bare G.offset).secrets = { G.secrets i with share := 0 } := by rw [← mem.secrets]; rfl
  have same : (∀ a, On (fun j => j ∈ t.signers ∧ ((kept a).map Kept.shown).isSome) (o a) ∧
      ∀ v ∈ (kept a).map Kept.shown, o a (G.secrets i).id = some v.opener) ↔
      ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a (G.secrets i).id = some v.opener :=
    forall_congr' fun a => by cases kept a <;> simp [Kept.shown]
  simp only [step, thin, h, h', bare_alive, mem.secrets, sec]
  by_cases al : s.Alive rid
  swap
  · rw [if_pos al, if_pos al]; exact .pure (.refuse all mem)
  rw [if_neg (not_not.2 al), if_neg (not_not.2 al)]
  by_cases ok : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a (G.secrets i).id = some v.opener
  swap
  · rw [if_pos ok, if_pos (mt same.1 ok)]; exact .pure (.drop' (A := fun _ => False) all mem al.live .refl (List.Subset.refl _))
  rw [if_neg (not_not.2 ok), if_neg (not_not.2 (same.2 ok))]
  simp only [old_bind, old_ite, old_pure, old_map, forEach, old_each]
  have tie := mem.runs r
  rw [h] at tie
  rcases tie with z | ⟨-, W, wv, rfl, rfl, rfl, tie⟩
  · obtain ⟨_, _, _, _, e⟩ := al; cases e.symm.trans z
  obtain rfl := wv.2.1.2.1
  have set : W.task.set = t.signers := by rw [wv.2.1.task]; rfl
  set n := g.batch (W.rid (links F Z C)) with hn
  have holds (a) : (s.run r).Holds (W.rid (links F Z C)) a ↔ (kept a).isSome := by rw [h]; exact and_iff_right rfl
  refine (Sim.tries n ((s.run r).Holds (W.rid (links F Z C))) (fun a c c' u => c' = c ∧ ∀ v ∈ kept a, ∀ y, c = some (some (some y)) →
      u.mem.tries n a = .steered (G.attempt i t n a v.block) W o y ∧ G.Dithered u i t n a v false)
      (fun a _ _ _ _ e q => ⟨q.1, fun v m y z => ⟨e.1.trans (q.2 v m y z).1, (q.2 v m y z).2.keep e⟩⟩) fun a l' u _ near => ?_).bind
      fun c l₁ c' u ⟨sub, within, done⟩ => ?_
  · beta_reduce
    rcases e : kept a with _ | v
    · exact .pure ⟨.refl, rfl, nofun⟩
    obtain ⟨has, q1, q2⟩ := tie a v e
    have same := (near.same a (not_not.2 rfl)).1
    have st := Low.val_steer (G := G.low) o (near.touch.e.trans all.e) (same.1.trans q1)
    refine old_map some _ ▸ Sim.map (P := fun c l₁ c' u₁ => c' = c ∧ G.Within u n (fun j => j = a ∧ (s.run r).Holds (W.rid (links F Z C)) a) l₁ u₁ ∧
      ∀ y, c = some (some y) → u₁.mem.tries n a = .steered (G.attempt i t n a v.block) W o y ∧ G.Dithered u₁ i t n a v false)
      (old_bind _ _ ▸ .left (gives_old (gives_openAll (.w (W.rid (links F Z C)) a) Prod.snd (fun j o => gives_oracle (.wCommit _ a j o))
        (fun j m => (wv.2.2.1 a j).2 ⟨m, has⟩) (o a))) ?_) fun _ _ _ _ q =>
          ⟨q.2.1, congrArg some q.1, fun v' m y z => by cases m; exact q.2.2 y (Option.some.inj z)⟩
    rw [set] at st
    rcases op : G.low.opening t.signers (.w (W.rid (links F Z C)) a) (W.reply a).2 (o a) with _ | y
    · exact .last (fun Y => (st Y).trans (by rw [op]; rfl)) ⟨rfl, .refl, nofun⟩
    refine .given (gives_old fun _ _ => ((reads_plain _).pick _ _ _).map some) (.last (fun Y => (st Y).trans (by rw [op]; rfl)) ?_)
    have pk : steerOf G.low.top G.table.A W.mu (widen (drop #t.signers) ((W.reply a).1 - ∑ j ∈ t.signers,
        (if j ∈ t.signers then some (y j).2 else none).getD 0)) = G.low.pick W o a := by
      rw [Low.pick, set, sum_congr rfl fun j m => by rw [if_pos m, Option.getD_some, opening_some op j m]]; rfl
    refine ⟨congrArg some pk.symm, .still ((holds a).2 (by rw [e]; rfl)) (by rfl) (fun _ _ _ _ => by rfl) (by rfl) fun _ => .inl, fun z c => ?_⟩
    have c' : G.low.pick W o a = some z := pk.symm.trans (Option.some.inj c)
    exact ⟨(put_self ..).trans (by rw [c']; rfl), by simp only [Dithered, same.2]; exact q2⟩
  obtain rfl : c' = c := funext fun a => (done a).1
  split_ifs
  · exact .pure (.drop' all mem al.live within sub)
  refine .hash fun _ => .right (own_hash _) ?_
  let live (a : Attempt) : Option (Kept E × Pick) := (kept a).bind fun v => (c' a).join.join.bind fun y => some (v, y)
  have from' {a v} (m : live a = some v) : kept a = some v.1 ∧ c' a = some (some (some v.2)) := by
    unfold live at m
    rcases e : kept a with _ | k <;> rcases e' : c' a with _ | _ | _ | y <;> rw [e, e'] at m <;> cases m
    exact ⟨rfl, rfl⟩
  have bare (a) : (((kept a).map Kept.shown).bind fun v => (c' a).join.join.bind fun y => some (v, y)) =
      (live a).map fun v => (v.1.shown, v.2) := by
    unfold live; cases kept a <;> cases (c' a).join.join <;> rfl
  have sub₁ : l ⊆ hashed F Z C (W.seedsIn (links F Z C) o) :: l₁ := List.Subset.trans sub (List.subset_cons_self ..)
  refine (Sim.tries n ((s.run r).Holds (W.rid (links F Z C))) (a := fun a => old ((live a).elim (Pure.pure none) fun v => some <$>
      shareValue (G.secrets i) t.signers ((links F Z C).hash (W.seedsIn (links F Z C) o)) a v))
      (fun a y y' u => y' = y ∧ ∀ v ∈ live a,
      u.mem.tries n a = .told (G.attempt i t n a v.1.block) W o v.2 ∧ G.Dithered u i t n a v.1 true)
      (fun a _ _ _ _ e q => ⟨q.1, fun v m => ⟨e.1.trans (q.2 v m).1, (q.2 v m).2.keep e⟩⟩) fun a l' u' sub' near => ?_).map
      fun y l₂ y' u' ⟨sub₂, within', done'⟩ => ?_
  · show G.Sim _ _ ((((kept a).map Kept.shown).bind fun v => (c' a).join.join.bind fun y => some (v, y)).elim _ _) _ _ _
    rw [bare]
    rcases e : live a with _ | v
    · exact .pure ⟨.refl, rfl, nofun⟩
    obtain ⟨q1, q2⟩ := (done a).2 v.1 (from' e).1 v.2 (from' e).2
    have same := (near.same a (not_not.2 rfl)).1
    have := (sim_value (G := G) hi (wv.mono (List.Subset.trans sub₁ sub')) (sub' (List.mem_cons_self ..)) (same.1.trans q1)
      (q2.keep same)).map (k := some) (k' := id) (P' := fun y l₁ y' u₁ => G.Within u' n
        (fun j => j = a ∧ (s.run r).Holds (W.rid (links F Z C)) a) l₁ u₁ ∧ y' = y ∧ ∀ v' ∈ some v,
          u₁.mem.tries n a = .told (G.attempt i t n a v'.1.block) W o v'.2 ∧ G.Dithered u₁ i t n a v'.1 true) fun _ _ _ _ q =>
      ⟨q.2.1.mono (fun j z => ⟨z.1, (holds a).2 (by rw [(from' e).1]; rfl)⟩) (List.Subset.refl _), q.1, fun _ m => by cases m; exact q.2.2⟩
    rwa [id_map, ← old_map] at this
  obtain rfl : y' = y := funext fun a => (done' a).1
  have all' := List.Subset.trans sub₁ sub₂
  have z := Post.turn (x := .openers o) (out := .valueShares y') (r := r)
    (X := .told t (W.rid (links F Z C)) ((links F Z C).hash (W.seedsIn (links F Z C) o)) live) all mem al
    (within.trans within' (List.Subset.trans (List.subset_cons_self ..) sub₂)) all' id
    (fun rid' a c => ⟨c.1, (holds a).2 (by obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 c.2; rw [(from' e).1]; rfl)⟩)
    (.inr ⟨al, W, o, wv.mono all', rfl, sub₂ (List.mem_cons_self ..), fun a v m => (done' a).2 v m⟩)
  exact ⟨z.out, (congrArg (fun k => (s.bare G.offset).put r (Run.told t _ _ k)) (funext bare)).trans z.bare, z.global, z.member, z.frame,
    z.next, z.logs⟩
end Ground
end Graupel.Turns.Whole.Mirror
