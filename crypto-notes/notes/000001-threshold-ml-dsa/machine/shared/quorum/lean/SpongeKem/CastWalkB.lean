import SpongeKem.CastWalkA
/-! Key generation, batches and phases after the outputs. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} {Z : Alt K} (U : Setup) (E : Env) (s : RWorld K) (h : Nat) (P : RProc K)
attribute [local irreducible] form stored emit receive echoIn spreadIn rwrite rlast tagsFor checks readLong valV moveT picksOf shut muProg

theorem put_eq {Q : RProc K} {t : RWorld Z.kem} (l : List REv) (e : t = { (tW Z s).put h (tP Z Q) with log := l }) :
    t = tW Z { s.put h Q with log := l } := by rw [e, ← tW_put]; rfl
theorem like_go (Q : RProc K) (rid th nm y) (v : Vec) :
    LikeR Z ((tagsFor U Q th nm y).bind fun tg => emit U s h Q rid ({ ent := v }, tg))
      ((tagsFor U (tP Z Q) th nm y).bind fun tg => emit U (tW Z s) h (tP Z Q) rid ({ ent := v }, tg)) :=
  .bind (tp_tagsFor ..) fun _ => like_emit ..
theorem like_rkeygen (rid cs x sum rc) : LikeR Z (rkeygen U E s h P rid cs x sum rc) (rkeygen U E (tW Z s) h (tP Z P) rid cs x sum rc) :=
  .ite (fun _ => like_rlast ..) fun _ => like_receive U s h P x sum rc fun _ _ =>
    .ite (fun _ => .ite (fun _ => like_rrefuse ..) fun _ => like_go U s h _ ..) fun _ =>
    .ite (fun _ => like_echoIn U s h P _ _ _ _ x fun _ => .bind (tp_each (fun _ => tp_getBig _) _) fun _ => like_go U s h _ ..) fun _ =>
    .ite (fun _ => like_spreadIn U s h P _ _ _ x fun _ => like_go U s h _ ..) fun _ =>
      like_echoIn U s h P _ _ _ _ x fun _ => .ite (fun _ => like_rrefuse ..) fun _ => like_rwrite U s h _ ..
theorem like_rbatch (rid cs x sum rc) : LikeR Z (rbatch U s h P rid cs x sum rc) (rbatch U (tW Z s) h (tP Z P) rid cs x sum rc) :=
  .ite (fun _ => like_still _) fun _ => like_receive U s h P x sum rc fun _ _ =>
    .ite (fun _ => like_spreadIn U s h P _ _ _ x fun _ => like_go U s h _ ..) fun _ => like_echoIn U s h P _ _ _ _ x fun _ => like_put s h _
theorem tp_vtags (y out G) : tp Z (vtags P y out G) = vtags (tP Z P) y out G :=
  tp_each (fun _ => tp_to _ (by rw [tp_getBig]; cases out <;> rfl)) _
theorem like_rbegin (rid cs k ms I M) : LikeR Z (rbegin U E s h P rid cs k ms I M) (rbegin U E (tW Z s) h (tP Z P) rid cs k ms I M) :=
  .ite (fun _ => like_still _) fun _ => .bind (tp_liftB _) fun _ => .bind (tp_hashP _) fun _ => .bind (tp_hashP _) fun _ =>
    .bind (tp_tagsFor ..) fun _ => .bind (tp_vtags ..) fun _ => .bind (tp_getH _) fun _ => .map (tp_getBytes _) fun _ => Prod.ext rfl (put_eq s h _ rfl)
theorem like_runseal (φ tags) : LikeR Z (runseal U s P φ tags) (runseal U (tW Z s) (tP Z P) φ tags) :=
  .ite (fun _ => like_still _) fun _ => .bind (tp_each (fun _ => tp_getBit _) _) fun _ => .ite (fun _ => .ret _) fun _ =>
    .map (tp_vtags ..) fun _ => rfl
theorem like_ronline (cs k t φ x sum lk) : LikeR Z (ronline U E s h P cs k t φ x sum lk) (ronline U E (tW Z s) h (tP Z P) cs k t φ x sum lk) :=
  .ite (fun _ => .bind (tp_getBit _) fun _ => .ite (fun _ => like_still _) fun _ => .bind (tp_checks ..) fun _ => .ite (fun _ => like_still _) fun _ =>
      .bind (tp_liftB _) fun o => match o with
        | none => .ret _
        | some _ => .bind (tp_hashP _) fun _ => .map (tp_tagsFor ..) fun _ => Prod.ext rfl (put_eq s h s.log rfl)) fun _ =>
    .ite (fun _ => .bind (tp_checks ..) fun _ => .ite (fun _ => like_still _) fun _ =>
      .map (tp_each (fun _ => tp_to _ (tp_liftB _)) _) fun _ => Prod.ext rfl (put_eq s h s.log rfl)) fun _ => like_still _
theorem like_rcheck (rid φ j ys) : LikeR Z (rcheck U s P rid φ j ys) (rcheck U (tW Z s) (tP Z P) rid φ j ys) :=
  .ite (fun _ => like_still _) fun _ => .map (tp_each (fun _ => tp_ite rfl (tp_to _ (tp_getBig _))) _) fun _ => rfl
theorem like_rfree (t φ g bit x) : LikeR Z (rfree s h P t φ g bit x) (rfree (tW Z s) h (tP Z P) t φ g bit x) :=
  .ite (fun _ => like_put s h _) fun _ => .ite (fun _ => like_still _) fun _ =>
    .ite (fun _ => .map (tp_each (fun _ => tp_liftB _) _) fun _ => Prod.ext rfl (put_eq s h s.log rfl)) fun _ => like_rrefuse ..
theorem like_inPhase (t : Nat) {f f'} (hf : ∀ P rid cs k φ, LikeR Z (f P rid cs k φ) (f' (tP Z P) rid cs k φ)) :
    LikeR Z (inPhase s h t f) (inPhase (tW Z s) h t f') := by
  unfold inPhase
  rw [show (tW Z s).procs[h]? = (s.procs[h]?).map (tP Z) from List.getElem?_map]
  cases s.procs[h]? with
  | none => exact like_still _
  | some Q =>
    show LikeR Z _ (match Q.dead, Q.rid, Q.cs, Q.hd.kh, Q.phases[t]? with
      | false, some rid, some cs, some k, some φ => if φ.over then still (tW Z s) else f' (tP Z Q) rid cs k φ
      | _, _, _, _, _ => still (tW Z s))
    dsimp only
    generalize Q.dead = a, Q.rid = b, Q.cs = c, Q.hd.kh = d, Q.phases[t]? = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> first | exact like_still _ | exact .ite (fun _ => like_still _) fun _ => hf ..

end E2E.AO
