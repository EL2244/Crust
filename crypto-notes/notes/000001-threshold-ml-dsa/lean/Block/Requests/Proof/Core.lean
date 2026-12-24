import Block.Requests.Proof.Unread
/-! # A goal that reads what the adversary has read -/
noncomputable section
namespace Block.Requests
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {Q : Caps} {α : Type}

/-- No attempt that was read for the message belongs to a batch on the line of the key. -/
def Unread (f : Forgery τ) (T : Opened) (r : Config (scheme Q)) : Prop := r.log.Born f.origin ∧ ∀ sid k old h S z N, (sid, k, f.msg) ∈ T →
  r.shared.1.1.named sid = some (.batch old h S z, N) → (Block.model Q).Line r.log true f.origin h → ¬ (S ⊆ h.com.parties ∧ h.com.T ≤ S.card)
def unread (out : α → Forgery τ) (P : α → Opened) : Goal (scheme Q) α := fun a r =>
  (fun ok => ok ∧ Unread (out a) (P a) r) <$> (scheme Q).verify () (out a).origin.key (out a).msg (out a).sig
theorem fresh_unread {g bad} {z : Both Q} (F : Fine g bad z) {f T} (s : Signed T z.2.1) (u : Unread f T (upConfig bad (z.mid g))) :
    z.2.1.key = some f.origin.key ∧ f.msg ∉ z.2.1.signed := by
  have A := agree (z.mid g).log
  obtain ⟨_, -, i, -, n, aux, a, b⟩ := (A.born ▸ u.1 : (z.mid g).log.Born f.origin).resolve_left id
  obtain ⟨key, sid₀, nm⟩ := F.log.born _ _ _ _ _ a b
  refine ⟨key, fun hm => ?_⟩
  obtain ⟨sid, k, t, tr⟩ := s _ hm
  obtain ⟨t', msg, L, L₀, -, -, -, ⟨t'', S', sent⟩, -⟩ := (F.inv.tried sid k).resolve_left fun x => tr x.1
  obtain ⟨-, -, d, old, h, S, y, -, -, e, -⟩ := F.inv.board.sent _ _ sent
  cases (show t'' = _ from e)
  obtain ⟨⟨c, ⟨i', n', aux', k', a', b'⟩, line⟩, key', -⟩ := F.inv.started.old _ _ d old h (.inr ⟨_, _, rfl⟩)
  obtain ⟨-, sid₁, nm'⟩ := F.log.born _ _ _ _ _ a' b'
  obtain rfl := F.inv.started.one _ _ _ _ nm nm'
  have e : (⟨h.key, c⟩ : Holding τ) = f.origin := by
    cases nm.unique nm'; rw [Option.some.inj (key'.symm.trans key)]
  obtain ⟨N, nm⟩ := d.1
  exact u.2 sid k old h S y N t nm (A.symm.line ⟨rfl, rfl⟩ (e ▸ line)) (F.inv.started.fit _ _ ⟨N, nm⟩).2
theorem fixed_leaves {g : Table} {P : α → Prop} {q : Prog Oracle Oracle.Answer α} (l : Leaves P q) : ∀ a ∈ (fixed g q).support, P a := by
  induction q with
  | ret => intro a h; rwa [(PMF.mem_support_pure_iff ..).1 h]
  | draw d k ih => intro a h; obtain ⟨b, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h; exact ih b (l b) a h
  | ask x k ih => exact ih _ (l _)
theorem unread_fixed (g) (C) (hQ : Q.names = 1) (A : Adversary (scheme Q) α) (out P) (d : ∀ i, Declares P (A i)) :
    fixed g ((Block.model Q).game C (unread out P) A) True ≤ fixed g ((Core.game Q).play (toCore Q C fun i => out <$> A i)) true := by
  unfold Core.game
  rw [Hop.play_on]
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
  let bad := (start Q C s).1.log.Corrupt
  suffices ∀ p : Prog (Move (scheme Q)) Move.Reply α, Declares P p → fixed g (p.serve (Block.model Q).answer (upConfig bad ((start Q C s).mid g)) >>=
      fun r => unread out P r.1 r.2) True ≤
    fixed g (((fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$> ((out <$> p).via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1).serve
      (Core.answer Q) (start Q C s).2 >>= fun r => Core.wins r.1 r.2.1) true by
    refine Eq.trans_le (congrArg (fun c => fixed g (Prog.serve _ _ c >>= _) True) ?_) (this _ (d _))
    simp only [Both.mid, Both.joint, Joint.of, Joint.mid, start, OnCore.down, upConfig, upLog, List.map_map, upMachine, Prep.empty, Set.mem_empty_iff_false, if_false]; rfl
  intro p d
  obtain ⟨a, b⟩ := match_run (g := g) hQ p (fine_start (Q := Q) C s)
  have H : Holds (g := g) bad ((start Q C s).mid g) :=
    ⟨down_corrupt, ⟨nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩
  have sg := fixed_leaves (g := g) (signed_run (T := ∅) d (g := (start Q C s).1) (σ := (start Q C s).2) nofun)
  rw [fix_bind, run_up p H, ← a, fix_bind, PMF.bind_map, PMF.bind_map, via_map]
  simp only [Common.serve_map, Functor.map_map]
  rw [fix_map, PMF.bind_map]
  change _ ≤ ((srv g Q _ _).bind _) true
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases c : srv g Q ((p.via (toShadow Q)).serve (capped (shadow Q) Q).answer (start Q C s).1) (start Q C s).2 r = 0
  · simp only [c, zero_mul, le_refl]
  refine mul_le_mul_right ?_ _
  have S := sg r (by rw [serve_via] at c; exact c)
  rw [Set.empty_union] at S
  by_cases ok : Unread (out r.1.1) (P r.1.1) (upConfig bad (Both.mid g (r.1.2, r.2)))
  · obtain ⟨key, new⟩ := fresh_unread (b r c) S ok
    simp only [comp_apply, unread, Core.wins, show r.2.1.key = _ from key, Option.elim, map_eq_pure_bind, fix_bind, fix_pure, PMF.bind_bind,
      PMF.pure_bind]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · exact absurd (decide_eq_true ⟨(of_eq_true x.symm).1, new⟩).symm y
    all_goals exact zero_le
  · simp only [comp_apply, unread, map_eq_pure_bind, fix_bind, fix_pure, PMF.bind_bind, PMF.pure_bind]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ ?_)) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok (of_eq_true x.symm).2)
theorem unread_core (C) (hQ : Q.names = 1) (A : Adversary (scheme Q) α) (out P) (d : ∀ i, Declares P (A i)) :
    (Block.model Q).adv (.random Oracle.law) C (unread out P) A ≤ (Core.game Q).chance (toCore Q C fun i => out <$> A i) := by
  have (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
  let p := (Block.model Q).game C (unread out P) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) ((Core.game Q).play (toCore Q C fun i => out <$> A i)) (pure false) 1 0 fun g => by
    rw [fix_map, flip, one_mul, add_zero]
    exact (unread_fixed g C hQ A out P d).trans le_self_add
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
end Block.Requests
