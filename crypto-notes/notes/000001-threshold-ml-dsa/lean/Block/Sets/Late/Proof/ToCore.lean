import Block.Sets.Late.Proof.Late
import Block.Sets.Proof.Second.Top
import Common.Threshold.Refused.Proof.Bearing
/-! # From the scheme with late approval to the core -/
noncomputable section
namespace Block.Sets.Late
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open MoulinTracked.Signer (lines18)
open Block.Late (notes Book un Twin mend grow answer_renote twin_step)
open Block.Middle (Table)
open Block.Middle.OnCore (fix_bind fix_map fix_pure)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
open _root_.Block.Core (Secrets Public)
open scoped ENNReal
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {K : Book} {w : Log (scheme Q)}

omit U in
local instance (z : Oracle) : Countable z.Answer := by cases z <;> infer_instance
theorem down_noted {v : Log (Sets.shadow Q)} {i n y} : (down g v).Noted i n y ↔ v.Noted i n y := by
  refine ⟨fun ⟨x, o, l, h, m⟩ => ?_, fun ⟨x, o, l, h, m⟩ => ⟨x, o, l, List.mem_map.2 ⟨_, h, rfl⟩, m⟩⟩
  obtain ⟨e, h, q⟩ := List.mem_map.1 h
  cases e <;> cases q; exact ⟨x, o, l, h, m⟩
theorem honest_late (h : Holding τ) (c : ℕ) : (model Q).Honest w h c ↔ ¬ w.Corrupt c :=
  ⟨fun q b => q.2 ⟨c, rfl, b, fun z => z.1⟩, fun q => ⟨⟨c, rfl, trivial⟩, fun ⟨_, e, b, _⟩ => q (e ▸ b)⟩⟩
theorem line_late {v : Log (Sets.shadow Q)} (T : Beside v w) {h₀ h} (l : (Middle.model g Q).Line (down g v) true h₀ h) :
    (model Q).Line w true h₀ h := by
  have st : (down g v).Started = w.Started := down_started.trans T.twin.2
  induction l with
  | first => exact .first
  | @next h new c' _ ag mem pt ih =>
    obtain ⟨aux, ag⟩ := ag
    obtain ⟨j, e, run, aux', a, b⟩ := pt
    refine .next ih ⟨aux, le_trans ag (card_le_card fun k hk => ?_)⟩ mem ⟨j, e, run, aux', st ▸ a, (T.keys ..).1 (down_noted.1 b)⟩
    refine mem_filter.2 ((mem_filter.1 hk).imp_right (Or.imp ?_ (mt fun q => ?_)))
    · rintro ⟨j, e, run, q⟩; exact ⟨j, e, run, st ▸ q⟩
    · rw [honest_iff, down_corrupt, T.twin.1]; exact (honest_late ..).1 q
/-- A forgery is under the core's key, on a message for which the core gave no last round. -/
theorem fresh_late {z : Both Q} (F : Fine g bad z) (L : Late g bad z.joint z.1.state K w) (T : Beside z.1.log w) {f : Forgery τ}
    (born : w.Born f.origin) (new : ∀ y, (model Q).New w (w.Released y) true 4 f) : z.2.1.key = some f.origin.key ∧ f.msg ∉ K.answered := by
  have st : (down g z.1.log).Started = w.Started := down_started.trans T.twin.2
  have co : w.Corrupt = bad := T.twin.1.symm.trans (down_corrupt.symm.trans F.log.corrupt)
  obtain ⟨_, -, i, -, n, aux, a, b⟩ := born.resolve_left id
  obtain ⟨key, sid₀, nm⟩ := F.log.born _ _ _ _ _ (st ▸ a) (down_noted.2 ((T.keys ..).2 b))
  refine ⟨key, fun hm => ?_⟩
  obtain ⟨sid, old, h, S, k, a, y, d, all⟩ := L.answered _ hm
  obtain ⟨⟨c, ⟨i', n', aux', k', a', b'⟩, line⟩, key', -⟩ := F.inv.started.old _ _ d old h (.inr ⟨_, _, rfl⟩)
  obtain ⟨-, sid₁, nm'⟩ := F.log.born _ _ _ _ _ a' b'
  obtain rfl := F.inv.started.one _ _ _ _ nm nm'
  have e : (⟨h.key, c⟩ : Holding τ) = f.origin := by
    cases nm.unique nm'; rw [Option.some.inj (key'.symm.trans key)]
  have fit := F.inv.started.fit _ _ d.1
  have did j (hj : j ∈ S) (hon : ¬ w.Corrupt j) : w.Released y j ⟨h, S, f.msg, .attempt sid a⟩ := ⟨j, rfl, all j hj (co ▸ hon)⟩
  refine new y h (e ▸ line_late T line) ⟨⟨h, S, f.msg, .attempt sid a⟩, ⟨rfl, rfl⟩, fit.2.2.trans (card_le_card fun j hj => ?_),
    fun j hj hon => did j hj ((honest_late h j).1 hon), fun _ j _ ⟨y, j', e', run, q, r⟩ => ⟨?_, nofun⟩⟩
  · refine mem_filter.2 ⟨fit.2.1 hj, ?_⟩
    by_cases c : w.Corrupt j
    exacts [.inr fun q => (honest_late h j).1 q c, .inl (did j hj c)]
  · obtain ⟨r', s, m⟩ := L.signer _ _ _ r
    cases F.log.once _ _ _ _ (st ▸ q) (st ▸ s)
    exact e' ▸ m

theorem host_eq {c : Config (Sets.shadow Q)} {v : Log (shadow Q)} (T : Twin c.log v) (x : Move (scheme Q)) :
    ∃ f : (un x).Reply → Log (shadow Q), coreHost Q x ⟨v, c.state, c.shared⟩ =
      (fun r => (mend (S := Sets.scheme Q) c.state x r.1, (⟨f r.1, r.2.state, r.2.shared⟩ : Config (shadow Q)))) <$> Sets.coreHost Q (un x) c ∧
      Leaves (fun r => Twin r.2.log (f r.1)) (Sets.coreHost Q (un x) c) := by
  cases x <;> simp only [coreHost, Sets.coreHost, toShadow, Sets.toShadow] <;> erw [serve_call, serve_call]
  exacts [⟨_, answer_renote Q T (.oracle _), twin_step Q T (.oracle _)⟩, ⟨_, answer_renote Q T (.step ..), twin_step Q T (.step ..)⟩,
    ⟨_, answer_renote Q T (.corrupt _), twin_step Q T (.corrupt _)⟩, ⟨_, answer_renote Q T (.ideal _ (.inl _)), twin_step Q T (.ideal _ (.inl _))⟩]
theorem notes_up (u b i n x m l) : notes n x (upMachine bad u b i m) l = notes n x m l := by
  rcases x with _ | x; · rfl
  cases x <;> rfl
variable (g bad) in
def Rel (c : Config (scheme Q)) (t : Config (shadow Q) × (Public × Secrets) × Book) : Prop := ∃ (z : Both Q) (v : Log (shadow Q)),
  c.state = (upConfig bad (z.mid g)).state ∧ c.shared = (upConfig bad (z.mid g)).shared ∧ t.1 = ⟨v, z.1.state, z.1.shared⟩ ∧ t.2.1 = z.2 ∧
  Twin z.1.log v ∧ Fine g bad z ∧ Holds bad (z.mid g) ∧ Late g bad z.joint z.1.state t.2.2 c.log ∧ Beside z.1.log c.log
theorem step_le (hQ : Q.names = 1) (x : Move (scheme Q)) (c t) (F F' : _ → ℝ≥0∞) (rel : Rel g bad c t)
    (H : ∀ r c' t', Rel g bad c' t' → F (r, c') ≤ F' (r, t')) : avg (fixed g ((model Q).answer x c)) F ≤
      avg (fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> (coreHost Q x t.1).serve (answer Q) t.2)) F' := by
  obtain ⟨w, st, sh⟩ := c
  obtain ⟨t, σ, K⟩ := t
  obtain ⟨z, v, rfl, rfl, rfl, rfl, tw, fine, holds, late, beside⟩ := rel
  have a := Middle.agree (z.mid g).log
  have tw' : Twin (upConfig bad (z.mid g)).log w :=
    ⟨a.corrupt.trans (down_corrupt.trans beside.twin.1), a.started.trans (down_started.trans beside.twin.2)⟩
  obtain ⟨f, e, lv⟩ := host_eq tw x
  obtain ⟨k₁, k₂⟩ := keeps holds (un x)
  obtain ⟨m₁, m₂⟩ := match_move hQ fine (un x)
  have d : _ = srv g Q ((Sets.toShadow Q (un x)).serve (capped (Sets.shadow Q) Q).answer z.1) z.2 :=
    srvK_drop (g := g) (Q := Q) (Sets.coreHost Q (un x) z.1) (z.2, K)
  rw [show (model Q).answer x _ = _ from answer_renote Q tw' x, e, Core.fix_map, show fixed g ((capped _ Q).answer _ _) = _ from k₁, ← m₁,
    serve_map, Functor.map_map, Core.fix_map]
  rw [← m₁] at k₂
  rw [← d] at k₂ m₂ ⊢
  simp only [PMF.map_comp, Hop.avg_map]
  refine Hop.avg_le_avg fun r hr => ?_
  have hr' := (PMF.mem_support_map_iff (fun r => (r.1, r.2.1)) _ _).2 ⟨r, hr, rfl⟩
  obtain ⟨l, b⟩ := late_move fine late beside x r hr
  have em : mend (upConfig bad (z.mid g)).state x r.1.1 = mend (S := Sets.scheme Q) z.1.state x r.1.1 := by
    cases x <;> simp only [mend, upConfig, notes_up] <;> rfl
  have eg : grow (upConfig bad (z.mid g)).state w x r.1.1 = grow (S := Sets.scheme Q) z.1.state w x r.1.1 := by
    cases x <;> simp only [grow, upConfig, notes_up] <;> rfl
  simp only [comp, em, eg]
  exact H _ _ _ ⟨(r.1.2, r.2.1), _, rfl, rfl, rfl, rfl, (srvK_keeps (c := fun _ => false) (I := fun _ => True) (fun _ _ _ _ => id)
    (Prog.Calls.none _ 0) lv _ trivial r hr).1, m₂ _ hr', k₂ _ ((PMF.mem_support_map_iff ..).2 ⟨_, hr', rfl⟩), l, b⟩
theorem last_le (f : Forgery τ) (c t) (rel : Rel g bad c t) : fixed g ((fun b : Prop => decide b) <$> (model Q).bearing.unreleased 4 f c) true ≤
    fixed g (Core.wins (f.msg, f.sig) { t.2.1.1 with signed := t.2.2.answered }) true := by
  obtain ⟨z, v, -, -, -, e, -, fine, -, late, beside⟩ := rel
  by_cases ok : c.log.Born f.origin ∧ ∀ y, (model Q).New c.log (c.log.Released y) true 4 f
  · obtain ⟨key, new⟩ := fresh_late fine late beside ok.1 ok.2
    simp only [Model.unreleased, Model.forged, Model.valid, Core.wins, e, key, Option.elim, fix_bind, fix_pure, fix_map, PMF.bind_bind,
      PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun v => mul_le_mul_right ?_ _) _
    simp only [PMF.pure_apply]
    split_ifs with x y
    · rfl
    · exact absurd (decide_eq_true ⟨(@of_decide_eq_true _ (_) x.symm).1.1, new⟩).symm y
    all_goals exact zero_le
  · simp only [Model.unreleased, Model.forged, Model.valid, fix_bind, fix_pure, fix_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
      PMF.pure_map]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun v => mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun u =>
      mul_eq_zero_of_right _ ?_)) zero_le
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok ⟨(@of_decide_eq_true _ (_) x.symm).1.2.1,
      fun y => Common.Threshold.Refused.Proof.new_bearing.1 ((@of_decide_eq_true _ (_) x.symm).2 y)⟩)
theorem rel_start (C : Finset ℕ) (s : Pair) : Rel (Q := Q) g (OnCore.start Q C s).1.log.Corrupt
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
    (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩,
      (.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) := by
  have co {O R} (S : Scheme τ O R) (p) : Log.Corrupt (S := S) ⟨p, C.toList.map .corrupt⟩ = (· ∈ C) := by
    funext i; simp [Log.Corrupt]
  have st {O R} (S : Scheme τ O R) (p) : Log.Started (S := S) ⟨p, C.toList.map .corrupt⟩ = fun _ _ _ => False := by
    funext i n c; simp [Log.Started]
  have no {O R} (S : Scheme τ O R) (p i n y) : ¬ Log.Noted (S := S) ⟨p, C.toList.map .corrupt⟩ i n y := by simp [Log.Noted]
  refine ⟨OnCore.start Q C s, _, ?_, ?_, rfl, rfl, ⟨(co ..).trans (co ..).symm, (st ..).trans (st ..).symm⟩, fine_start C s,
    ⟨down_corrupt, ⟨nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩,
    ⟨nofun, nofun, nofun, fun _ _ => nofun, fun _ _ _ h => (no _ _ _ _ _ h).elim⟩,
    ⟨(co ..).trans (co ..).symm, (st ..).trans (st ..).symm⟩, fun _ _ _ => iff_of_false (no _ _ _ _ _) (no _ _ _ _ _)⟩
  · simp only [upConfig, Both.mid, Both.joint, Joint.mid, Joint.of, OnCore.start, upMachine, Prep.empty, Set.mem_empty_iff_false, if_false]
  · rfl
omit U in
theorem toCore_holds : ToCore := fun Q C A hQ => by
  let p := (model Q).game C ((model Q).bearing.unreleased 4) A
  have flip {P : PMF Prop} : (P.map fun x => decide x) true = P True := by
    rw [PMF.map_apply]
    exact (tsum_eq_single True fun x n => if_neg fun (e : true = decide x) => n (eq_true (of_decide_eq_true e.symm))).trans (by simp)
  have h := Hop.lazy_le Oracle.law ((fun x => decide x) <$> p) ((core Q).play (toCore Q C A)) (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]
    refine le_trans ?_ le_self_add
    unfold core
    rw [Hop.play_on]
    refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
    suffices ∀ q : Prog (Move (scheme Q)) Move.Reply (Forgery τ), fixed g ((fun b : Prop => decide b) <$> (q.serve (model Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ >>= fun r => (model Q).bearing.unreleased 4 r.1 r.2)) true ≤
      fixed g (((fun r : Forgery τ × _ => (r.1.msg, r.1.sig)) <$> (q.via (toShadow Q)).serve (capped (shadow Q) Q).answer
        ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _⟩).serve (answer Q)
        ((.init, ⟨s, default, default, 0⟩), ⟨fun _ => none, []⟩) >>= fun r => Core.wins r.1 { r.2.1.1 with signed := r.2.2.answered }) true
      from this _
    intro q
    rw [_root_.map_bind, serve_via, serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
    exact (Hop.fixed_run g _ (fun f c => (fun b : Prop => decide b) <$> (model Q).bearing.unreleased 4 f c) q _).trans_le
      ((Hop.val_le_rel (Rel g _) last_le (step_le hQ) q _ _ (rel_start C s)).trans_eq (Hop.fixed_run g _
        (fun (f : Forgery τ) (t : Config (shadow Q) × (Public × Secrets) × Book) => Core.wins (f.msg, f.sig) { t.2.1.1 with signed := t.2.2.answered }) q _).symm)
  have m : lazy Oracle.law ((fun x => decide x) <$> p) (fun _ => none) =
      (lazy Oracle.law p fun _ => none).map fun x => decide x := by rw [← Env.law_random, ← Env.law_random, Env.law_map]
  have z : lazy Oracle.law (pure false : Prog _ _ Bool) (fun _ => none) true = 0 := by
    show PMF.pure false true = 0
    simp
  rw [m, flip, z, one_mul, add_zero, add_zero] at h
  rw [Hop.chance_law _ _ rfl, forgery, Model.adv, Env.Pr, Env.law_random]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
end Block.Sets.Late
