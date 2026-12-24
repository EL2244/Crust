import Model.SO.Game
import Model.SK.All
namespace E2E.RO.Open
open MM Classical Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.SK
variable {K : Kem1}

theorem Src.mono {D D' : Party → List RDisk} (h : ∀ p, D p ⊆ D' p) {p a} (s : Src D p a) : Src D' p a :=
  fun x y => let ⟨p', d, m, e⟩ := s x y; ⟨p', d, h p' m, e⟩
def FitTask (W : Nat → Cmt) (hd : Head) : Prop := FitHd W hd ∧ (hd.kind = .batch → Quorum0 (ofW W) hd.desc hd.W)
def Good (W : Nat → Cmt) (P : RProc K) : Prop := FitTask W P.hd ∧ (W P.p.1).Fit2
def FitEv (W : Nat → Cmt) : REv → Prop
  | .begun hd .. => FitTask W hd
  | .tagged hd .. => FitTask W hd
  | .failed hd .. => FitTask W hd
  | _ => True
structure WInv (W : Nat → Cmt) (s : RWorld K) : Prop where
  procs : ∀ P ∈ s.procs, Good W P
  disk : ∀ p, ∀ d ∈ s.disk p, (W p.1).Fit2
  ok : ∀ x ∈ s.okRun, Allowed W x.1 x.2 ∧ Src s.disk x.1 x.2
  log : ∀ e ∈ s.log, FitEv W e

section
variable {W : Nat → Cmt} {U : Setup} {cap : Caps} {E : Env} {s : RWorld K} {h : Nat} {Q : RProc K}
theorem WInv.init : WInv W ({} : RWorld K) :=
  ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
theorem WInv.of (I : WInv W s) {t : RWorld K} (a : ∀ P ∈ t.procs, P ∈ s.procs ∨ Good W P) (b : t.disk = s.disk)
    (c : t.okRun ⊆ s.okRun) (d : ∀ e ∈ t.log, e ∈ s.log ∨ FitEv W e) : WInv W t :=
  ⟨fun P m => (a P m).elim (I.procs P) id, by rw [b]; exact I.disk, fun x m => by rw [b]; exact I.ok x (c m),
   fun e m => (d e m).elim (I.log e) id⟩
theorem set_mem (g : Good W Q) : ∀ P ∈ s.procs.set h Q, P ∈ s.procs ∨ Good W P :=
  fun _ m => (List.mem_or_eq_of_mem_set m).elim .inl fun e => .inr (by rw [e]; exact g)
theorem add_mem (g : Good W Q) : ∀ P ∈ s.procs ++ [Q], P ∈ s.procs ∨ Good W P :=
  fun _ m => (List.mem_append.1 m).elim .inl fun m => .inr (by rw [List.mem_singleton.1 m]; exact g)
theorem WInv.put (I : WInv W s) (g : Good W Q) : WInv W (s.put h Q) :=
  I.of (set_mem g) rfl (List.Subset.refl _) fun _ m => .inl m
theorem WInv.wake (I : WInv W s) (q : RCmd K) : WInv W (s.wake q) := by
  cases q <;> exact ⟨I.procs, I.disk, I.ok, I.log⟩

abbrev Kp (W : Nat → Cmt) (T : RP K) : Prop := All (fun r => WInv W r.2) T
theorem kp_map {α : Type} (T : BP K α) {f : α → RAns K × RWorld K} (hf : ∀ x, WInv W (f x).2) : Kp W (T.map f) := All.bind' _ hf
theorem kp_ite {c : Prop} [Decidable c] {a b : RP K} (ha : c → Kp W a) (hb : ¬ c → Kp W b) : Kp W (if c then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
variable (I : WInv W s) (g : Good W Q)
include I g
theorem kp_emit (rid m hs) : Kp W (emit U s h Q rid m hs) := by
  refine All.bind' _ fun _ => kp_map _ fun r => ?_
  refine I.of (set_mem (h := h) (Q := { Q with sk := r.2.1, round := Q.round + 1 }) g) rfl (List.Subset.refl _) fun e m => ?_
  exact (List.mem_cons.1 m).symm.imp_right fun x => by rw [x]; exact g.1
theorem kp_refuse (j : Option Id) : Kp W (rrefuse s h Q j) := I.put (Q := { Q with dead := true }) g
theorem kp_onOk {v : Verdict} {k : (Id → Vec) → RP K} (hk : ∀ e, Kp W (k e)) : Kp W (ronOk s h Q v k) := by
  cases v
  · exact kp_refuse I g none
  · exact kp_refuse I g (some _)
  · exact hk _
theorem kp_receive {x sum rc} {k : Common → Y → RP K} (hk : ∀ c th, Kp W (k c th)) : Kp W (receive U s h Q x sum rc k) :=
  All.bind' _ fun _ => All.bind' _ fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => All.bind' _ fun _ => hk _ _
theorem kp_fin (rid) : Kp W (rfin U s h Q rid) := by
  refine kp_ite (fun _ => I) fun _ => All.bind' _ fun _ => kp_map _ fun r => ?_
  refine I.of (set_mem (h := h) (Q := { Q with dead := true }) g) rfl (List.Subset.refl _) fun e m => ?_
  exact (List.mem_cons.1 m).symm.imp_right fun x => by rw [x]; exact g.1
theorem kp_handed (tags) : Kp W (rhanded U s h Q tags) := kp_ite (fun _ => I) fun _ => All.bind' _ fun _ => kp_refuse I g _
theorem kp_echo {th nm sent len x} {k : (Id → Vec) → RP K} (hk : ∀ e, Kp W (k e)) : Kp W (echoIn U s h Q th nm sent len x k) :=
  All.bind' _ fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => kp_onOk I g hk
theorem kp_spread {th nm sent x} {k : (Id → Vec) → RP K} (hk : ∀ e, Kp W (k e)) : Kp W (spreadIn U s h Q th nm sent x k) :=
  All.bind' _ fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => kp_onOk I g hk
theorem kp_write (rid k d) : Kp W (rwrite U s h Q rid k d) := by
  have up : ∀ (x : RDisk) p, s.disk p ⊆ E2E.upd s.disk Q.p (x :: s.disk Q.p) p := fun x p y m => by
    unfold E2E.upd
    split
    · next e => rw [e] at m; exact List.mem_cons_of_mem _ m
    · exact m
  refine All.bind' _ fun _ => kp_emit ?_ (by exact g) _ _ _
  refine ⟨I.procs, fun p x m => ?_, fun x m => ⟨(I.ok x m).1, (I.ok x m).2.mono (up _)⟩, fun e m => ?_⟩
  · by_cases c : p = Q.p
    · rw [c]; exact g.2
    · exact I.disk p x ((if_neg c : E2E.upd s.disk Q.p _ p = s.disk p) ▸ m)
  · exact (List.mem_cons.1 m).elim (fun x => by rw [x]; trivial) (I.log e)
theorem kp_passed (rid cs first) : Kp W (rpassed U cap E s h Q rid cs first) := by
  unfold rpassed
  split
  · exact kp_ite (fun _ => All.fail _) fun _ => kp_emit (by exact ⟨I.procs, I.disk, I.ok, I.log⟩) (by exact g) _ _ _
  · refine kp_ite (fun _ => All.fail _) fun _ => ?_
    generalize form E Q.out Q.share.sec (.load (rhoAt Q.hd.kh) Q.hd.K) = v
    dsimp only
    refine All.bind' _ fun _ => ?_
    exact kp_emit (by exact ⟨I.procs, I.disk, I.ok, I.log⟩) (by exact g) _ _ _
  · split
    · exact kp_write I g _ _ _
    · exact All.fail _
theorem kp_last (x sum rc) : Kp W (rlast U s h Q x sum rc) := by
  refine kp_receive I g fun _ _ => kp_echo I g fun _ => ?_
  split
  · exact I.of (set_mem (h := h) (Q := { Q with dead := true }) g) rfl (List.Subset.refl _) fun _ m => .inl m
  · exact All.fail _
theorem kp_keygen (rid cs x sum rc) : Kp W (rkeygen U E s h Q rid cs x sum rc) := by
  unfold rkeygen
  refine kp_ite (fun _ => kp_last I g _ _ _) fun _ => kp_receive I g fun c th =>
    kp_ite (fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => ?_) fun _ =>
    kp_ite (fun _ => kp_echo I g fun _ => All.bind' _ fun _ => ?_) fun _ =>
    kp_ite (fun _ => kp_spread I g fun _ => ?_) fun _ =>
      kp_echo I g fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => kp_write I (by exact g) _ _ _
  · exact All.bind' _ fun _ => kp_emit I (by exact g) _ _ _
  · exact All.bind' _ fun _ => kp_emit I (by exact g) _ _ _
  · exact All.bind' _ fun _ => kp_emit I (by exact g) _ _ _
theorem kp_batch (rid cs x sum rc) : Kp W (rbatch U s h Q rid cs x sum rc) := by
  unfold rbatch
  refine kp_ite (fun _ => I) fun _ => kp_receive I g fun _ _ => kp_ite (fun _ => kp_spread I g fun _ => ?_) fun _ =>
    kp_echo I g fun _ => ?_
  · exact All.bind' _ fun _ => kp_emit I (by exact g) _ _ _
  · exact I.put (by exact g)
theorem kp_online (cs k nm t φ x sum) : Kp W (ronline U E s h Q cs k nm t φ x sum) := by
  have put : ∀ ψ, WInv W (s.put h { Q with phases := Q.phases.set t ψ }) := fun _ => I.put (by exact g)
  unfold ronline
  refine kp_ite (fun _ => I) fun _ => All.bind' _ fun _ => kp_ite (fun _ => put _) fun _ =>
    kp_ite (fun _ => All.bind' _ fun _ => kp_ite (fun _ => kp_refuse I g _) fun _ => kp_echo I g fun _ => All.bind' _ fun o => ?_) fun _ =>
    kp_echo I g fun _ => kp_map _ fun _ => put _
  cases o with
  | none => exact put _
  | some L => exact All.bind' _ fun _ => kp_map _ fun _ => put _
theorem kp_free (t φ j x) : Kp W (rfree s h Q t φ j x) :=
  kp_ite (fun _ => I.put (by exact g)) fun _ => kp_ite (fun _ => I) fun _ => kp_ite (fun _ => I.put (by exact g)) fun _ => kp_refuse I g _
attribute [local irreducible] Par.step in
theorem kp_run (rid x sum rc) : Kp W (rrun U cap E s h Q rid x sum rc) := by
  unfold rrun
  refine kp_ite (fun _ => I) fun _ => kp_receive I g fun c th => kp_ite (fun _ => kp_refuse I g _) fun _ =>
    All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => ?_
  dsimp only
  split
  · exact All.bind' _ fun _ => kp_emit I (by exact g) _ _ _
  · exact kp_passed I (by exact g) _ _ _
  · exact I.put (by exact g)
  · exact I.put (by exact g)
attribute [local irreducible] Par.step in
theorem kp_first (ns cts rc) : Kp W (rfirst U cap s h Q ns cts rc) := by
  unfold rfirst
  refine All.bind' _ fun u => ?_
  split
  · exact kp_refuse I g _
  · refine All.bind' _ fun _ => All.bind' _ fun _ => ?_
    dsimp only
    split
    · exact I.of (set_mem (h := h) (by exact g)) rfl (List.Subset.refl _) fun _ m => .inl m
    · exact All.fail _
theorem kp_begin (rid cs k nm J M) : Kp W (rbegin U E s h Q rid cs k nm J M) := by
  unfold rbegin
  refine All.bind' _ fun _ => kp_ite (fun _ => I) fun _ => All.bind' _ fun _ => All.bind' _ fun th => All.bind' _ fun _ =>
    All.bind' _ fun _ => kp_map _ fun _ => ?_
  refine I.of (set_mem (h := h) (by exact g)) rfl (List.Subset.refl _) fun e m => ?_
  rcases List.mem_append.1 m with m | m
  · refine .inr ?_
    rcases List.mem_append.1 m with m | m
    · rcases List.mem_cons.1 m with m | m
      · rw [m]; exact g.1
      · split at m
        · rw [List.mem_singleton.1 m]; trivial
        · cases m
    · obtain ⟨_, _, x⟩ := List.mem_map.1 m
      rw [← x]; trivial
  · exact .inl m
omit g in
theorem kp_hello {p hd name per seed} (a : FitTask W hd) (b : (W p.1).Fit2) : Kp W (rhello U s p hd name per seed) := by
  unfold rhello
  refine All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => All.bind' _ fun _ => kp_map _ fun _ => ?_
  exact I.of (add_mem (by exact ⟨a, b⟩)) rfl (List.Subset.refl _) fun _ m => .inl m
end

theorem fitted_com {W : Nat → Cmt} {d : Nat} (h : (W d).Fit2) : (fitted W).com d = W d := if_pos h
theorem quorum_of_admit {W : Nat → Cmt} {s : RWorld K} {p hd name} (f : (W hd.desc).Fit2) (a : RAdmit (fitted W) s p hd name)
    (k : hd.kind = .batch) : Quorum0 (ofW W) hd.desc hd.W := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [k] at a4
  rw [fitted_com f] at a2 a3 a4
  have sub : hd.W.Sublist hd.S := by unfold Head.W; split; exact List.take_sublist _ _; exact .refl _
  refine ⟨(a1.sublist sub).imp fun h => Fin.ne_of_lt h, fun i hi =>
    List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true (a2 i (sub.subset hi))⟩, ?_⟩
  show (W hd.desc).T ≤ _
  unfold Head.W; split
  · next c => have := a4.2.2.2 c.2; rw [List.length_take]; omega
  · exact a3

theorem kp_step {W : Nat → Cmt} (cap : Caps) (E : Env) (np : Nat) (named : Bool) {s : RWorld K} (I : WInv W s) (q : RCmd K)
    (hq : Pass W q) (hx : ∀ p a, q = .okRun p a → Allowed W p a ∧ Src s.disk p a) : Kp W (rstep (fitted W) cap E np named s q) := by
  have pm : ∀ {h : Nat} {P : RProc K}, s.procs[h]? = some P → Good W P := fun e => I.procs _ (List.mem_of_getElem? e)
  cases q with
  | hash x => exact kp_map _ fun _ => I
  | ro c => exact kp_map _ fun _ => I
  | ek p => exact kp_map _ fun _ => I
  | setEk p e => simp only [rstep]; split <;> exact ⟨I.procs, I.disk, I.ok, I.log⟩
  | okRun p a =>
    exact ⟨I.procs, I.disk, fun x m => (List.mem_cons.1 m).elim (fun e => by rw [e]; exact hx p a rfl) (I.ok x), I.log⟩
  | approve p a =>
    exact kp_ite (fun _ => I) fun _ =>
      ⟨I.procs, I.disk, I.ok, fun e m => (List.mem_cons.1 m).elim (fun x => by rw [x]; trivial) (I.log e)⟩
  | withdraw p a => exact ⟨I.procs, I.disk, I.ok, I.log⟩
  | task p hd name per seed =>
    refine kp_ite (fun _ => I) fun c => ?_
    have ft : FitTask W hd := ⟨hq.2.1, quorum_of_admit hq.2.1.1 (Classical.not_not.1 c).2.2.1⟩
    refine kp_ite (fun _ => All.fail _) fun _ => kp_ite (fun _ => kp_hello I ft hq.2.2) fun _ => ?_
    split
    · refine kp_hello ?_ ft hq.2.2
      exact I.of (fun _ m => .inl m) rfl List.erase_subset fun _ m => .inl m
    · exact I
  | drop h =>
    simp only [rstep]; split
    · next P hP => have g := pm hP; exact I.put (Q := { P with dead := true }) g
    · exact I
  | copy h =>
    simp only [rstep]; split
    · next P hP => exact kp_ite (fun _ => All.fail _) fun _ => I.of (add_mem (pm hP)) rfl (List.Subset.refl _) fun _ m => .inl m
    · exact I
  | first h ns cts rc =>
    simp only [rstep]; split
    · next P hP => exact kp_ite (fun _ => I) fun _ => kp_first I (pm hP) _ _ _
    · exact I
  | fin h =>
    simp only [rstep]; split
    · next P hP =>
      split
      · exact kp_fin I (pm hP) _
      · exact I
    · exact I
  | handed h tags =>
    simp only [rstep]; split
    · next P hP => exact kp_ite (fun _ => I) fun _ => kp_handed I (pm hP) _
    · exact I
  | reply h x sum rc =>
    simp only [rstep]; split
    · next P hP =>
      split
      · exact kp_run I (pm hP) _ _ _ _
      · split
        · exact kp_keygen I (pm hP) _ _ _ _ _
        · exact kp_batch I (pm hP) _ _ _ _ _
        · exact kp_last I (pm hP) _ _ _
      · exact I
    · exact I
  | request h J M =>
    simp only [rstep]; split
    · next P hP =>
      split
      · exact kp_begin I (pm hP) _ _ _ _ _ _
      · exact I
    · exact I
  | phase h t x sum =>
    simp only [rstep]; split
    · next P hP =>
      split
      · exact kp_ite (fun _ => I) fun _ => kp_online I (pm hP) _ _ _ _ _ _ _
      · exact I
    · exact I
  | free h t j x =>
    simp only [rstep]; split
    · next P φ e =>
      obtain ⟨Q, hQ, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      exact kp_ite (fun _ => I) fun _ => kp_free I (pm hQ) _ _ _ _
    · exact I

end E2E.RO.Open
