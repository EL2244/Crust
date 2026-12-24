import MoulinUnaided.Proof.Strong.Marks
import MoulinUnaided.Proof.Released.Composed
/-! # From the scheme to the core in the strong game, the counts, and the steps joined -/
noncomputable section
namespace MoulinUnaided.Strong
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open _root_.MoulinUnaided.Core (Secrets Public)
open Released (Late Beside Twin un grow lateHost lateHost_eq honest_late line_late down_noted answer_renote notes_up late_move)
open scoped ENNReal
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {K : Released.Book} {B : Book} {w : Log (Released.scheme Q)}

/-- A forgery is under the core's key, and a mark that was not released was not answered. -/
theorem fresh_mark {z : Both Q} (F : Fine g bad z) (L : Late g bad z.joint z.1.state K w) (M : Marks g bad z.joint B w) (T : Beside z.1.log w)
    {f : Forgery τ} (born : w.Born f.origin) : z.2.1.key = some f.origin.key ∧
    ∀ y, (Released.model Q).New w (w.Released y) true 4 f → (f.msg, y) ∉ B.answered := by
  have st : (down g z.1.log).Started = w.Started := down_started.trans T.twin.2
  have co : w.Corrupt = bad := T.twin.1.symm.trans (down_corrupt.symm.trans F.log.corrupt)
  obtain ⟨_, -, i, -, n, aux, a, b⟩ := born.resolve_left id
  obtain ⟨key, sid₀, nm⟩ := F.log.born _ _ _ _ _ (st ▸ a) (down_noted.2 ((T.keys ..).2 b))
  refine ⟨key, fun y new hm => ?_⟩
  obtain ⟨sid, old, h, S, k, a, d, all⟩ := M.answered _ hm
  obtain ⟨⟨c, ⟨i', n', aux', k', a', b'⟩, line⟩, key', -⟩ := F.inv.started.old _ _ d old h (.inr ⟨_, _, rfl⟩)
  obtain ⟨-, sid₁, nm'⟩ := F.log.born _ _ _ _ _ a' b'
  obtain rfl := F.inv.started.one _ _ _ _ nm nm'
  have e : (⟨h.key, c⟩ : Holding τ) = f.origin := by
    cases nm.unique nm'; rw [Option.some.inj (key'.symm.trans key)]
  have fit := F.inv.started.fit _ _ d.1
  have did j (hj : j ∈ S) (hon : ¬ w.Corrupt j) : w.Released y j ⟨h, S, f.msg, .attempt sid a⟩ := ⟨j, rfl, all j hj (co ▸ hon)⟩
  refine new h (e ▸ line_late T line) ⟨⟨h, S, f.msg, .attempt sid a⟩, ⟨rfl, rfl⟩, fit.2.2.trans (card_le_card fun j hj => ?_),
    fun j hj hon => did j hj ((honest_late h j).1 hon), fun _ j _ ⟨y, j', e', run, q, r⟩ => ⟨?_, nofun⟩⟩
  · refine mem_filter.2 ⟨fit.2.1 hj, ?_⟩
    by_cases c : w.Corrupt j
    exacts [.inr fun q => (honest_late h j).1 q c, .inl (did j hj c)]
  · obtain ⟨r', s, m⟩ := L.signer _ _ _ r
    cases F.log.once _ _ _ _ (st ▸ q) (st ▸ s)
    exact e' ▸ m
variable (g bad) in
def Rel (c : Config (Released.scheme Q)) (t : Config (Released.shadow Q) × Books) : Prop := ∃ (z : Both Q) (v : Log (Released.shadow Q)),
  c.state = (upConfig bad (z.mid g)).state ∧ c.shared = (upConfig bad (z.mid g)).shared ∧ t.1 = ⟨v, z.1.state, z.1.shared⟩ ∧ t.2.1.1 = z.2 ∧
  Twin z.1.log v ∧ Fine g bad z ∧ Holds bad (z.mid g) ∧ Late g bad z.joint z.1.state t.2.1.2 c.log ∧ Beside z.1.log c.log ∧
  Marks g bad z.joint t.2.2 c.log
theorem step_le (hQ : Q.names = 1) (x : Move (Released.scheme Q)) (c t) (F F' : _ → ℝ≥0∞) (rel : Rel g bad c t)
    (H : ∀ r c' t', Rel g bad c' t' → F (r, c') ≤ F' (r, t')) : avg (fixed g ((Released.model Q).answer x c)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (lateHost Q x t.1).serve (both2 Q) t.2)) F' := by
  obtain ⟨w, st, sh⟩ := c
  obtain ⟨t, ⟨σ, K⟩, B⟩ := t
  obtain ⟨z, v, rfl, rfl, rfl, rfl, tw, fine, holds, late, beside, marks⟩ := rel
  have a := Middle.agree (z.mid g).log
  have tw' : Twin (upConfig bad (z.mid g)).log w :=
    ⟨a.corrupt.trans (down_corrupt.trans beside.twin.1), a.started.trans (down_started.trans beside.twin.2)⟩
  obtain ⟨f, e, lv⟩ := lateHost_eq tw x
  obtain ⟨k₁, k₂⟩ := keeps holds (un x)
  obtain ⟨m₁, m₂⟩ := match_move hQ fine (un x)
  have d' := srv2_fst (g := g) (Q := Q) (MoulinUnaided.coreHost Q (un x) z.1) ((z.2, K), B)
  have d : _ = srv g Q ((MoulinUnaided.toShadow Q (un x)).serve (capped (MoulinUnaided.shadow Q) Q).answer z.1) z.2 :=
    Released.srvK_drop (g := g) (Q := Q) (MoulinUnaided.coreHost Q (un x) z.1) (z.2, K)
  rw [show (Released.model Q).answer x _ = _ from answer_renote Q tw' x, e, Core.fix_map, show fixed g ((capped _ Q).answer _ _) = _ from k₁,
    ← m₁, serve_map, Functor.map_map, Core.fix_map]
  rw [← m₁] at k₂
  rw [← d, ← d'] at k₂ m₂ ⊢
  simp only [PMF.map_comp, Hop.avg_map] at k₂ m₂ ⊢
  refine Hop.avg_le_avg fun r hr => ?_
  obtain ⟨l, b⟩ := late_move fine late beside x (r.1, r.2.1) (d' ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
  have em : Released.mend (upConfig bad (z.mid g)).state x r.1.1 = Released.mend (S := MoulinUnaided.scheme Q) z.1.state x r.1.1 := by
    cases x <;> simp only [Released.mend, upConfig, notes_up] <;> rfl
  have eg : grow (upConfig bad (z.mid g)).state w x r.1.1 = grow (S := MoulinUnaided.scheme Q) z.1.state w x r.1.1 := by
    cases x <;> simp only [grow, upConfig, notes_up] <;> rfl
  simp only [comp, em, eg]
  exact H _ _ _ ⟨(r.1.2, r.2.1.1), _, rfl, rfl, rfl, rfl, (srv2_keeps (c := fun _ => false) (I := fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (Prog.Calls.none _ 0) lv _ trivial r hr).1, m₂ _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩),
    k₂ _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩), l, b, marks_move fine late marks x r hr⟩
theorem last_le (f : Forgery τ × Sig) (c t) (rel : Rel g bad c t) :
    fixed g ((fun b : Prop => decide b) <$> (Released.model Q).strong (marking _) 4 f c) true ≤
      fixed g (wins ((f.1.msg, f.1.sig), f.2) t.2.1.1.1.key t.2.2.answered) true := by
  obtain ⟨z, v, -, -, -, e, -, fine, -, late, beside, marks⟩ := rel
  obtain ⟨f, s⟩ := f
  by_cases ok : c.log.Born f.origin
  · obtain ⟨key, new⟩ := fresh_mark fine late marks beside ok
    simp only [Model.strong, Model.valid, marking, wins, e, key, Option.elim, fix_bind, fix_pure, fix_map, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rw [show fixed g (call (Oracle.expandA f.origin.key.1) : Prog Oracle Oracle.Answer _) = PMF.pure (g (.expandA f.origin.key.1)) from rfl]
    simp only [PMF.pure_bind]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · have := @of_decide_eq_true _ (_) x.symm
      exact absurd (decide_eq_true ⟨this.1.1, this.2.imp (new _) fun u => ⟨u.1, u.2.1.symm, fun q => u.2.2 q.symm⟩⟩).symm y
    all_goals exact zero_le
  · simp only [Model.strong, Model.valid, marking, fix_bind, fix_pure, fix_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun _ => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun _ =>
      mul_eq_zero_of_right _ ?_)))) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok (@of_decide_eq_true _ (_) x.symm).1.2.1)
theorem toCore_holds : ToCore := fun Q C A hQ => by
  let p := (Released.model Q).game C ((Released.model Q).strong (marking _) 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) ((core Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    unfold core
    rw [Hop.play_on]
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
    suffices ∀ q : Prog (Move (Released.scheme Q)) Move.Reply (Forgery τ × Sig), fixed g ((fun b : Prop => decide b) <$>
        (q.serve (Released.model Q).answer ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ >>= fun r =>
          (Released.model Q).strong (marking _) 4 r.1 r.2)) true ≤
      fixed g (((fun r : (Forgery τ × Sig) × _ => ((r.1.1.msg, r.1.1.sig), r.1.2)) <$> (q.via (Released.toShadow Q)).serve
        (capped (Released.shadow Q) Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩).serve (answer Q)
        ((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) >>= fun r => wins r.1 r.2.1.1.key r.2.2.answered) true
      from this _
    intro q
    erw [← serve_snd _ (((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩), ⟨fun _ => none, []⟩)]
    rw [bind_map_left, _root_.map_bind, serve_via, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
    obtain ⟨z, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := Released.rel_start (g := g) (Q := Q) C s
    exact (Hop.fixed_run g _ (fun f c => (fun b : Prop => decide b) <$> (Released.model Q).strong (marking _) 4 f c) q _).trans_le
      ((Hop.val_le_rel (Rel g _) last_le (step_le hQ) q _ (_, ((_, _), ⟨fun _ => none, []⟩))
        ⟨z, v, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, nofun, nofun⟩).trans_eq (Hop.fixed_run g _
        (fun (f : Forgery τ × Sig) (t : Config (Released.shadow Q) × Books) => wins ((f.1.msg, f.1.sig), f.2) t.2.1.1.1.key t.2.2.answered) q _).symm)
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
theorem online_holds : Online := fun Q C A h => (toCore_holds Q C A h).trans (simulated Q _)
/-- The reduction makes the calls of the one for late approval. -/
theorem reduction_fst (Q C) (A : Adversary (Released.scheme Q) (Forgery τ × Sig)) (i) :
    Prod.fst <$> reduction Q C A i = Released.reduction Q C (fun x => Prod.fst <$> A x) i := by
  simp only [reduction, simulator, toCore, Released.reduction, Core.simulator, Released.toCore, Model.play, pure_bind, serve_via,
    Common.serve_map, Functor.map_map]
theorem counted : Counted := fun Q C A n M hn hM => by
  obtain ⟨a, b⟩ := Released.counted Q C (fun x => Prod.fst <$> A x) n M (fun i => Law.calls_map.2 (hn i)) fun i => Law.calls_map.2 (hM i)
  exact ⟨fun i => Law.calls_map.1 (reduction_fst Q C A i ▸ a i), fun i => Law.calls_map.1 (reduction_fst Q C A i ▸ b i)⟩
theorem composes_holds : Composes := fun ideal => by
  rintro Q C A α n M ⟨h1, range, calls, sends, cap⟩
  obtain ⟨c, s⟩ := counted Q C A n M calls sends
  obtain ⟨f, l, m⟩ := ideal Q.signer α _ _ _ range c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (96 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := online_holds Q C A h1
  unfold Caps.extra
  simp only [Caps.signer] at f l m o ⊢
  exact ⟨by linarith, by linarith⟩
end MoulinUnaided.Strong
