import Rime.BoundSessions.Proof.KeyGeneration.ShellCalmUp
import Rime.BoundSessions.Proof.KeyGeneration.ShellInvFacts
import Rime.BoundSessions.Proof.KeyGeneration.ShellPlainMake
open Common.Hop
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell.On
export Rime.Keygen.Shell.On (Open)
end Rime.BoundSessions.Keygen.Shell.On
namespace Rime.BoundSessions.Keygen.Shell.Pl
export Rime.Keygen.Shell.Pl (core rim)
end Rime.BoundSessions.Keygen.Shell.Pl
noncomputable section
namespace Rime.BoundSessions.Keygen.Shell.Pl
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen.Shell.On
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : (z : Ora T ⊕ Cell G) → Below T z} {C' : PieceSet G} {ld i : Party G} {r w m : ℕ}
  {S S' F : Kept T} {t : Right T} {b : Box' T} {α β : Type}
theorem tie_one (hk : Keeps) (f : Fit T C' ld w) (hI : Inv g S) {x : Call T} (hx : ¬ x matches .start _ | .request ..) {y}
    (ha : fixed g (left x S) = .pure y) (tie : Inv g y.2 → Ext S y.2 → ¬ Dead g r y.2 →
      y.1 = (Hop.eval g (right C' ld r x t)).1 ∧ Corr g C' ld r y.2 (Hop.eval g (right C' ld r x t)).2)
    (F : x.Reply × Kept T → ℝ≥0∞) (F' : x.Reply × Right T → ℝ≥0∞) (hF : ∀ y y', Inv g y.2 → Tie g C' ld r y y' → F y ≤ F' y') :
    avg (fixed g (left x S)) F ≤ avg (fixed g (right C' ld r x t)) F' :=
  couple' hk f hI (.pure ()) (fun _ => y) (fun _ => .pure (Hop.eval g (right C' ld r x t))) (by rw [ha, PMF.pure_map])
    (by rw [PMF.pure_bind, fixed_eval g (noDraw_right C' ld r x t hx)]) (fun _ a b z c => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 c
      exact (Classical.em _).imp_right fun d => .inr (tie a b d)) F F' hF
theorem dead_forged (h : S.1.2.forged.isSome) : Dead g r S := fun F a _ c => by have := a.forged h; rw [c.2.1] at this; cases this
theorem run_text {p : Y T α} (h : Pub p.run) (a : Party G) (b : Box' T) : run g C' ld (text i m p).run b = (Hop.eval (reads g a) p.run, b) := by
  show run g C' ld (p.run.via (route i m)) b = _
  generalize p.run = q at h
  induction q with
  | ret x => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (run_bind g C' ld (route i m z) _ b).trans ?_
    rw [route_pub h.1, run_pub, eval_ask, reads_pub h.1]; exact ih _ (h.2 _)
theorem run_H (x : Point G) {v b'} (h : run g C' ld (route i m (.h x)) b = (v, b')) : run g C' ld (text i m (H x)).run b = (some v, b') := by
  refine (run_bind g C' ld (route i m (.h x)) _ b).trans ?_; rw [h]; rfl
theorem run_hash (x : Point G) (h : Public' (T := T) (.h x)) (b : Box' T) : run g C' ld (text i m (H x)).run b = (some (at' g x), b) :=
  run_H x (by rw [route_pub h, run_pub]; rfl)
theorem run_last {p : W T α} {v b'} (h : run g C' ld p.run b = (v, b')) (k : α → β) :
    run g C' ld (p >>= fun a => text i m (pure (k a))).run b = (v.bind fun a => some (k a), b') := by
  cases v; exacts [run_stop g C' ld h, run_then g C' ld h]
theorem run_host (o : Open b) (k) : run g C' ld (text i m (H (.identity k))).run b = (some (g (.inr (.seed i .host))), b) :=
  run_H _ (run_getD g C' ld ((run_call g C' ld (.own i .host) b).trans (refuse_some g C' ld o.1 o.2 (x := .own i .host) (by simp [act]; rfl))))
theorem run_run (o : Open b) (k x) {V} (h : b.pid ≠ some V) : run g C' ld (text i m (H (.run k V x))).run b =
    (some (g (.inr (.seed i (.run V x)))), { b with roots := V :: b.roots }) :=
  run_H _ (run_getD g C' ld ((run_call g C' ld (.own i (.run V x)) b).trans (refuse_some g C' ld o.1 o.2 (x := .own i (.run V x))
    (by simp only [act, eval_optionBind, eval_must, if_pos h]; rfl))))
theorem run_mac (o : Open b) (k j x) {V} (h : ∀ c ∈ b.closed, (c.1, c.2.1) ≠ (i, V)) : run g C' ld (text i m (H (.mac k V j x))).run b =
    (some (g (.inr (.seed i (.mac V j x)))), { b with macs := (i, V) :: b.macs }) :=
  run_H _ (run_getD g C' ld ((run_call g C' ld (.own i (.mac V j x)) b).trans (refuse_some g C' ld o.1 o.2 (x := .own i (.mac V j x))
    (by simp only [act, eval_optionBind, eval_must, if_pos h]; rfl))))
theorem run_box (o : Open b) (k) {V} (h : ∀ c ∈ b.closed, (c.1, c.2.2) ≠ (i, V)) : run g C' ld (text i m (H (.box k V))).run b =
    (some (g (.inr (.seed i (.box V)))), { b with pads := (i, V) :: b.pads }) :=
  run_H _ (run_getD g C' ld ((run_call g C' ld (.own i (.box V)) b).trans (refuse_some g C' ld o.1 o.2 (x := .own i (.box V))
    (by simp only [act, eval_optionBind, eval_must, if_pos h]; rfl))))
theorem run_sign (o : Open b) (c d rnd) : run g C' ld (text i m (identitySign 0 c d rnd)).run b = (sigOf (reads g i) 0 c d rnd, b) := by
  rw [← eval_hostSign, identitySign, text_bind, run_then g C' ld (run_host o 0), run_text (a := i)]
  · rfl
  · exact pub_obind (pub_need _) fun _ => pub_obind (pub_test _) fun _ => trivial
theorem closed_sealed (hC : Corr g C' ld r S t) {c} (h : c ∈ t.2.closed) : ∃ R ∈ t.1.run, ∃ V P x, R.sealed c.1 = some (c.2.1, V, P, x) ∧
    Sealed S.1 (R.ms c.1) c.2.1 V P x ∧ x.2 = c.2.2 := by
  cases a : t.1.run with
  | none => rw [(hC.plain a).1.closed] at h; cases h
  | some R =>
    obtain ⟨_, _, _, y⟩ := hC.run R a
    obtain ⟨V, P, x, u, v, -⟩ := y.closed c h
    exact ⟨R, rfl, V, P, x, u, (sealed_of y u).2, v⟩
theorem sealed_params (hI : Inv g F) {gid V P x} (s : Sealed F.1 m gid V P x) : ∃ p, F.1.1.description = some p := by
  obtain ⟨q, a, -⟩ := s; obtain ⟨-, p, hp, -⟩ := hI.past m q a; exact ⟨p, hp⟩
theorem far_gid (hI : Inv g F) (a : Apart mark F.2) {z V pub} (f : Foreign g F z) (h : Shell.Has g F.2 (.group (rootOf' g z) V pub))
    {gid V' P x} (s : Sealed F.1 m gid V' P x) : at' g (.group (rootOf' g z) V pub) ≠ gid := fun e => by
  obtain ⟨p, hp⟩ := sealed_params hI s
  obtain ⟨q, k, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp s
  have := h.same a u.group.1 (congrArg some (e.trans u.gid'))
  injection this with e'
  exact f.ne hI hp (fun _ h => h) a (hI.pid hp k) e'
theorem mac_gid (hI : Inv g F) (a : Apart mark F.2) {gid' j w} (h : Logged g F (.inr (.seed i (.mac gid' j w)))) {gid V P x}
    (s : Sealed F.1 m gid V P x) (e : g (.inr (.seed i (.mac gid' j w))) = x.2) : gid' = gid := by
  obtain ⟨p, hp⟩ := sealed_params hI s
  obtain ⟨q, -, -, _, _, _, _, _, _, _, _, _, u⟩ := hI.sealed hp s
  exact (mac_same a h u.mac.1 (e.trans u.mac.2)).2.1
theorem job_value (hI : Inv g S) (hi : Honest i) (x : Away G) :
    (jobOf g (S.1.1.vk i) i (Hop.eval (reads g i) (planAway (S.1.1.vk i) x).run)).1 = Hop.eval (reads g i) (x.answer (T := T) 0).run := by
  rw [away_plan, eval_optionBind, hI.vk, if_pos hi]
  show _ = Option.bind (Hop.eval (reads g i) (planAway (some (G.W.identity.gen (g (.inr (.seed i .host)))).1) x).run) _
  rcases Hop.eval (reads g i) (planAway (T := T) (some (G.W.identity.gen (g (.inr (.seed i .host)))).1) x).run with _ | _ | _
  · rfl
  · rfl
  · simp only [jobOf, if_pos hi, Option.bind_some, eval_job, Option.mem_def, Option.some.injEq, exists_eq_left', Bool.decide_eq_true]; rfl
theorem pub_root (z : Root G) : Pub (z.value (T := T)).run := by cases z <;> exact pub_H trivial
theorem pub_trail (z : Trail G) : Pub (z.value (T := T)).run := by
  cases z
  exacts [pub_root _, pub_obind (pub_root _) fun _ => pub_H trivial, pub_obind (pub_H trivial) fun _ => pub_H trivial]
theorem away (hk : Keeps) : Steps fun x _ _ => x matches .away .. := by
  intro G T C' ld w g r x S t f _ hx hI hC
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, x⟩ <;> try cases hx
  cases n : spotted g S.1 (.away i x) with
  | some y => exact tie_one hk f hI (by simp) (left_spot g (by simp [Call.isOra]) hC.fresh n) fun _ _ d => (d (dead_forged rfl)).elim
  | none =>
  have ha := left_hands g (by simp [Call.isOra]) hC.fresh n
  by_cases h : Honest i ∧ ∀ p ∈ S.1.1.description, x.root ≠ some (.inl p)
  swap
  · rw [hands_home h] at ha
    refine tie_one hk f hI (by simp) ha fun _ hE _ => ?_
    rw [eval_right]; simp only [Keygen.serve, hC.params, if_neg h]
    exact ⟨rfl, corr_quiet hC f hE rfl rfl hC.fresh (by rw [← hC.away]; simp [← hC.params]) rfl rfl rfl rfl (fun _ => .inl) (fun _ => .inl) fun _ => .inl⟩
  obtain ⟨h1, h2, h3⟩ := hands_away g h
  rw [fixed_hands g h1, h2] at ha
  refine tie_one hk f hI (by simp) ha fun hI' hE d => ?_
  set S' : Kept T := (_, logOf g (asked g (hands (.away i x) S.1)) ++ looked g S (.away i x))
  have N : Noted g S' i (planAway (S.1.1.vk i) x) := fun z a b => List.mem_append_left _ (mem_logOf g (h3 a) b)
  have o : Open t.2 := ⟨hC.lost, hC.won⟩
  suffices k : ∃ b', run g C' ld (text i 0 (x.answer 0)).run t.2 = (Hop.eval (reads g i) (x.answer (T := T) 0).run, b') ∧
      core b' = core t.2 ∧ rim b' = rim t.2 ∧ (b'.group, b'.log, b'.links) = (t.2.group, t.2.log, t.2.links) ∧
      (∀ V ∈ b'.roots, V ∈ t.2.roots ∨ ∃ z, Foreign g S' z ∧ Hop.eval (reads g G.W.h) z.value.run = some V) ∧
      (∀ c ∈ b'.macs, c ∈ t.2.macs ∨ Later g r S' fun _ _ gid => c.2 ≠ gid) ∧
      ∀ c ∈ b'.pads, c ∈ t.2.pads ∨ Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms c.1) gid V P b → c.2 ≠ b.2 by
    obtain ⟨b', k, c1, c2, c3, c4, c5, c6⟩ := k
    rw [eval_right]; simp only [Keygen.serve, hC.params, if_pos h, run_map, k]
    exact ⟨job_value hI h.1 x, corr_quiet hC f hE rfl rfl hC.fresh (by simp [hC.params, hC.away, S']) rfl c1 c2 c3 c4 c5 c6⟩
  obtain ⟨F, e1, e2, e3⟩ := live d
  have fz {z : Root G} (a : x.root = some z) (b : asked (reads g i) (z.value (T := T)).run ⊆ asked (reads g i) (planAway (T := T) (S.1.1.vk i) x).run) :
      Foreign g S' z := by
    refine ⟨fun y c e => ?_, fun p c => List.mem_append_left _ (by simp [a, c])⟩
    cases z <;> cases List.mem_singleton.1 c <;> exact N.has (b (.head _)) rfl
  have gd {z V pub} (u : Foreign g S' z) (v : Shell.Has g S'.2 (.group (rootOf' g z) V pub)) :
      (∀ c ∈ t.2.closed, (c.1, c.2.1) ≠ (i, at' g (.group (rootOf' g z) V pub))) ∧
      (Later g r S' fun _ _ gid => at' g (.group (rootOf' g z) V pub) ≠ gid) ∧
      ∀ j y, Logged g S' (.inr (.seed i (.mac (at' g (.group (rootOf' g z) V pub)) j y))) →
        let mac : Dig := g (.inr (.seed i (.mac (at' g (.group (rootOf' g z) V pub)) j y)))
        (∀ c ∈ t.2.closed, (c.1, c.2.2) ≠ (i, mac)) ∧ Later g r S' fun F ms gid => ∀ V P b, Sealed F.1 (ms i) gid V P b → mac ≠ b.2 := by
    refine ⟨fun c a k => ?_, fun F ms gid a b c _ k => ?_, fun j y l => ⟨fun c a k => ?_, fun F ms gid a b c _ _ V P x s k => ?_⟩⟩
    · obtain ⟨R, -, _, _, _, -, s, -⟩ := closed_sealed hC a
      exact far_gid e2 e3.1 (foreign_mono u e1) (v.mono e1.log) ((ext_trans hE e1).sealed s) (Prod.mk.inj k).2.symm
    · obtain ⟨-, _, _, _, s⟩ := k.2 i h.1
      exact far_gid b c.1 (foreign_mono u a) (v.mono a.log) s
    · obtain ⟨R, -, _, _, _, -, s, e⟩ := closed_sealed hC a
      have s := (ext_trans hE e1).sealed s
      exact far_gid e2 e3.1 (foreign_mono u e1) (v.mono e1.log) s (mac_gid e2 e3.1 (e1.log l) s (e.trans (Prod.mk.inj k).2).symm)
    · exact far_gid b c.1 (foreign_mono u a) (v.mono a.log) s (mac_gid b c.1 (a.log l) s k)
  rcases x with ⟨z, x⟩ | ⟨V, k, j, e, rnd⟩ | ⟨z, V, pub, j, y, tail, rnd⟩ | ⟨z, V, pub, j, b, s⟩ | ⟨gid, rnd⟩
  · have u := fz (z := z) rfl (by simp only [planAway, Away.answer, asked_optionMap, asked_optionBind]; exact List.subset_append_right ..)
    refine ⟨{ t.2 with roots := rootOf' g z :: t.2.roots }, ?_, rfl, rfl, rfl, ?_, fun _ => .inl, fun _ => .inl⟩
    · rw [Away.answer, text_bind, run_then g C' ld ((run_text (pub_root z) i _).trans (by rw [eval_root])), run_run o, eval_optionBind, eval_root]
      · rfl
      intro k
      have c := hC.pid; rw [k] at c; split_ifs at c with a
      obtain ⟨p, hp, c⟩ := Option.map_eq_some_iff.1 c.symm
      obtain ⟨q, a⟩ := List.exists_mem_of_ne_nil _ a; obtain ⟨m, a⟩ := List.getElem?_of_mem a
      exact u.ne hI' hp e1.log e3.1 ((hI.pid hp a).mono (ext_trans hE e1).log) c.symm
    · rintro _ (_ | ⟨_, a⟩); exacts [.inr ⟨z, u, eval_root ..⟩, .inl a]
  · refine ⟨t.2, ?_, rfl, rfl, rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
    obtain ⟨v, a⟩ : ∃ v, Hop.eval (reads g i) (V.value (T := T)).run = some v := by
      cases V <;> simp [Trail.value, eval_root]
    rw [Away.answer, text_bind, run_then g C' ld ((run_text (pub_trail V) i _).trans (by rw [a])), text_bind,
      run_then g C' ld (run_hash (.round ..) trivial _), run_sign o]
    simp [a]; rfl
  · have u := fz (z := z) rfl (by simp only [planAway, asked_optionBind]; exact List.subset_append_right ..)
    obtain ⟨g1, g2, g3⟩ := gd u (N.has (x := .group _ V pub) (by simp only [planAway, asked_optionBind, eval_root, Option.elim_some, asked_H]; simp) rfl)
    obtain ⟨g3, g4⟩ := g3 j y (N.mac (k := 0) (by
      simp only [planAway, asked_optionBind, eval_root, Option.elim_some, asked_H, eval_H, List.mem_append]
      exact .inl (.inl (.inr (.head _)))))
    refine ⟨{ t.2 with macs := (i, _) :: t.2.macs, pads := (i, _) :: t.2.pads }, ?_, rfl, rfl, rfl, fun _ => .inl,
      by rintro _ (_ | ⟨_, a⟩); exacts [.inr g2, .inl a], by rintro _ (_ | ⟨_, a⟩); exacts [.inr g4, .inl a]⟩
    rw [Away.answer, text_bind, run_then g C' ld ((run_text (pub_root z) i _).trans (by rw [eval_root])), text_bind,
      run_then g C' ld (run_hash (.group ..) trivial _), text_bind, run_then g C' ld (run_mac o _ _ _ g1), text_bind,
      run_then g C' ld (run_box (by exact o) _ (by exact g3)), text_bind, run_then g C' ld (run_hash (.certify ..) trivial _), text_bind]
    simp only [eval_optionBind, eval_root, eval_H, Option.bind_some, eval_hostSign]
    exact run_last (run_sign (by exact o) ..) _
  · have u := fz (z := z) rfl (by simp only [planAway, asked_optionBind]; exact List.subset_append_right ..)
    have e : run g C' ld (text i 0 ((Away.reopen z V pub j b s).answer 0)).run t.2 = run g C' ld (text i 0 (do
        test (G.W.identity.verify (G.W.identity.gen (g (.inr (.seed i .host)))).1 (context "certify")
          (B.bytes (at' g (.certify (at' g (.group (rootOf' g z) V pub)) j b))) s); H (.box 0 b.2))).run t.2 := by
      rw [Away.answer, text_bind, run_then g C' ld ((run_text (pub_root z) i _).trans (by rw [eval_root])), text_bind,
        run_then g C' ld (run_hash (.group ..) trivial _), text_bind, run_then g C' ld (run_host o _), text_bind,
        run_then g C' ld (run_hash (.certify ..) trivial _)]
    rw [e, text_bind]
    simp only [Away.answer, eval_optionBind, eval_root, eval_H, Option.bind_some, eval_test]
    by_cases c : G.W.identity.verify (G.W.identity.gen (g (.inr (.seed i .host)))).1 (context "certify")
      (B.bytes (at' g (.certify (at' g (.group (rootOf' g z) V pub)) j b))) s
    · obtain ⟨y, l, k⟩ := reopened hI h.1 (fun _ a => e1.log (List.mem_append_right _ a)) e3.1 n ⟨_, by rw [hI.vk, if_pos h.1]; rfl, c⟩
      obtain ⟨g3, g4⟩ := (gd u (N.has (x := .group _ V pub) (by simp only [planAway, asked_optionBind, eval_root, Option.elim_some, asked_H]; simp) rfl)).2.2 j y (hE.log l)
      rw [← k] at g3 g4
      refine ⟨{ t.2 with pads := (i, b.2) :: t.2.pads }, ?_, rfl, rfl, rfl, fun _ => .inl, fun _ => .inl,
        by rintro _ (_ | ⟨_, a⟩); exacts [.inr g4, .inl a]⟩
      rw [run_then g C' ld ((run_text (pub_test _) i _).trans (by rw [eval_test, if_pos c])), run_box o _ g3, if_pos (by exact c)]; rfl
    · refine ⟨t.2, ?_, rfl, rfl, rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
      rw [run_stop g C' ld ((run_text (pub_test _) i _).trans (by rw [eval_test, if_neg c])), if_neg (by exact c)]; rfl
  · exact ⟨t.2, (run_sign o ..).trans (by rw [Away.answer, eval_hostSign]), rfl, rfl, rfl, fun _ => .inl, fun _ => .inl, fun _ => .inl⟩
end Rime.BoundSessions.Keygen.Shell.Pl
