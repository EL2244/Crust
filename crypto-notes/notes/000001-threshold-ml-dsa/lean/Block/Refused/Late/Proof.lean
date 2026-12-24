import Block.Refused.Late.Statement
import Block.Refused.Engine.Mono
import Block.Late.Proof.Joined.Drawn
import Block.Joined.Main
import Common.Threshold.Refused.Proof.Bearing
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
namespace Block.Late.Refused
open Common Common.Threshold Common.Channels Moulin Classical Function Middle Middle.OnCore Finset
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row)
set_option linter.unusedSectionVars false
variable [kit : Kit]
open _root_.Block.Core (Secrets Public)
open scoped ENNReal
variable {g : Table} {Q : Caps} {bad : ℕ → Prop} {K : Book} {w : Log (scheme Q)}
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
    exact (PMF.pure_apply ..).trans (if_neg fun x => ok ⟨(@of_decide_eq_true _ (_) x.symm).1.2.1, fun y => new_bearing.1 ((@of_decide_eq_true _ (_) x.symm).2 y)⟩)
theorem toCore_le (Q C A) (hQ : Q.names = 1) : forgery Q C A ≤ (core Q).chance (toCore Q C A) := by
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
omit kit in
theorem online_holds : Online := fun Q C A h => (toCore_le Q C A h).trans (simulated Q _)
end Block.Late.Refused

namespace Block.Late.Refused
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Loss bound)
open Block.Joined (Params kit)
open BlockSigner (Form Holds)
set_option exponentiation.threshold 6000
theorem secure_of {d : Digit} {N : ℕ} {l : Loss} (H : Holds d.keySet N fun _ => l) : Secure d N l := by
  letI := d.params
  rintro Q C A α n M hb ha ⟨h1, a1, a2, calls, sends, cap⟩
  obtain ⟨c, s⟩ := caller_counts d (C := C) calls sends
  obtain ⟨f, k, m⟩ := (H .late unread (onSets Q.signer) α (by rwa [blocks_eq]) ha a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := (online_holds Q C A h1).trans_eq (congrArg (· + Q.checks) (tie d Q.signer .message _))
  have r (x y z : ℝ) : x + y + z = x + (y + z) := add_assoc ..
  exact ⟨o.trans ((add_le_add (m.trans (add_le_add k le_rfl)) le_rfl).trans_eq (r ..)),
    o.trans ((add_le_add (m.trans (add_le_add f le_rfl)) le_rfl).trans_eq (r ..))⟩
theorem lines : Lines := ⟨⟨secure_of (BlockSigner.maps.1 .five (by simp)).1, secure_of (BlockSigner.maps.1 .five (by simp)).2⟩,
  secure_of BlockSigner.maps.2.1, secure_of BlockSigner.maps.2.2⟩
theorem inNumbers {d : Digit} {N a E : ℕ} {c k k' p : ℝ} (H : Secure d N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (hk' : Form.late.factor d.keySet * k ≤ k') (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers d N k' p E := by
  letI := d.params
  intro Q C A n M hr hb ha w le
  obtain ⟨x, y⟩ := H Q C A 4096 n M hb ha w
  obtain ⟨h0, h1⟩ := hashed_le le
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : forgery Q C A - Q.extra n M ≤ 1 :=
    (sub_le_self _ e0).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
  have u : hashed n M / 2 ^ 512 ≤ 1 / 2 ^ 199 := (div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  have u0 : 0 ≤ hashed n M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have t : (1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 199 ∧ (1 / 2 ^ 198 : ℝ) = 1 / 2 ^ 199 + 1 / 2 ^ 199 ∧ (0 : ℝ) ≤ 1 / 2 ^ 4000 := by norm_num
  have fin {Y Y' : ℝ} (y0 : 0 ≤ Y' + 1 / 2 ^ 4000) (hZ : Y' + 1 / 2 ^ 199 ≤ Y + 1 / 2 ^ 198)
      (h : forgery Q C A ≤ bound ⟨a, c, 1 / 2 ^ E⟩ Q.resharings 4096 (Form.late.price d.keySet Y') + Q.extra n M) :
      0 ≤ Y + 1 / 2 ^ 198 ∧ forgery Q C A ≤ k' * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + Q.extra n M := by
    have z : 0 ≤ Y + 1 / 2 ^ 198 := (y0.trans (add_le_add le_rfl t.1)).trans hZ
    exact ⟨z, sub_le_iff_le_add.1 ((BlockSigner.priced hr a1 c1 hE hk p0 p1 hp one y0 (add_le_add hZ le_rfl) (sub_le_iff_le_add.2 h)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg z _)) le_rfl))⟩
  have f0 : 0 ≤ forgers d Q C A := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fin (BlockSigner.positive ..) (add_le_add le_rfl (by norm_num)) x, fin (add_nonneg (add_nonneg f0 u0) t.2.2) ?_ y⟩
  rw [t.2.1, ← add_assoc]; exact add_le_add (add_le_add le_rfl u) le_rfl
theorem figure : Figure := by
  refine ⟨⟨inNumbers (k := 1.06) lines.1.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (k := 1.24) lines.1.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    inNumbers (k := 1.09) lines.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (k := 1.37) lines.2.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [Form.factor, Digit.keySet, BlockSigner.KeySet.most]
end Block.Late.Refused

section
namespace Block.Late.Joined.Refused
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open Block.Joined
set_option linter.unusedSectionVars false
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
attribute [local irreducible] Prog.Same
open Block.Joined.Layout (opened coinOf)
open MoulinBlock.Engine (Consistent Tossed)
theorem func_eq (b) : (drawn Q b Z C R).answer = func Q b Z C R := by funext x w; cases x <;> rfl
def verdict (a : Forgery τ) (w : Log (Block.scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (Block.model Q).bearing.unreleased 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩

theorem simulate (hN : NoName)
    (P : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Block.Joined.Rel C live (g s) g' ∧ (g s).key = s) 
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count ∧ b.coins = g'.prep.coins) (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (P.serve (func Q true Z C R) ((g', live), coins) >>= fun r => (decide ·) <$> verdict r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => P.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log) := by
  have hS := simulates Q C
  induction P generalizing live coins b g' g μ with
  | ret a =>
    refine .trans (Prog.Same.sample_const μ _).symm (Prog.Same.right _ fun s => .of_eq ?_)
    exact congrArg (fun w => (decide ·) <$> verdict a w) (hS.log (hr s).1).1
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun c => ih c live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun c s => (f c).serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdict r.1 r.2.2.log
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨ρ, pts⟩ | ⟨a, u, out⟩⟩
    · by_cases ho : Open Q live x
      · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, gate_open ho,
          serve_map, serve_call, early_of (open_names ho), bind_map_left]
        refine MoulinUnaided.Joined.Lock.family μ (fun s => (late_step (hr s).1 x ho).leaves (late_kept hN (open_names ho) (g s))) fun r' r h => ?_
        have hd := heard_congr hb.2.2 x r'.1
        refine (ih r'.1 live coins (heard Q b x r'.1) r'.2 (fun s => (r s).2) μ
          (fun s => ⟨(h s).1.2.1, (h s).2.1.2.2.1.trans (hr s).2⟩) ⟨hd.1.trans (hb.1.trans (h 0).1.2.2.1.symm),
            hd.2.1.trans (hb.2.1.trans (h 0).1.2.2.2.1.symm), hd.2.2.trans ?_⟩ fun c => hμ ((h 0).1.2.2.2.1 ▸ c)).trans
          (Prog.Same.right _ fun s => .of_eq ?_)
        · rw [(h 0).1.2.2.2.2, (h 0).1.1, heard_patch]
        · rw [(h s).1.1, heard_patch]
      · obtain ⟨r, h⟩ := gate_shut ho
        simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, h, map_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator]
      by_cases h : coins.length < R
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) live _ b g' g μ hr hb hμ).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Consistent layout coins a u out
    swap
    · simp only [func, MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator, if_neg hc, if_neg (fun h : True ∧ _ => hc h.2)]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key (coinOf out.told) a.t; let L := Live a.t (opened out.told); let N := names v a u out
    let after' (f : ℕ → Fetched) := (g'.enter C v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ f).setKey 0
    have tb : Enters Q C b v.sid t ↔ Enters Q C g'.prep v.sid t := takes_congr (fun j => by rw [hb.1]) hb.2.1 hb.2.2
    have tg (s) : Enters Q C g'.prep v.sid t ↔ Enters Q C (g s).prep v.sid t :=
      takes_congr (hS.names (hr s).1).2.2 (hS.names (hr s).1).1 (hS.names (hr s).1).2.1
    have left : func Q true Z C R (.inr (some v, .final a u out)) ((g', live), coins) =
        if Enters Q C g'.prep v.sid t then
          (fun f => (some (), (after' f, update live v.sid L), coins)) <$> sample (redrawn v a u out)
        else pure (some (), (g', live), coins) := by
      refine (if_pos ⟨trivial, hc⟩).trans ?_
      by_cases h : Enters Q C g'.prep v.sid t
      · rw [if_pos h, draw, if_pos (by exact (takes_true ..).2 h)]
        simp only [entered, enrol_true]; rfl
      · rw [if_neg h, draw, if_neg (by exact mt (takes_true ..).1 h)]; rfl
    rw [left]
    by_cases h : Enters Q C g'.prep v.sid t
    swap
    · simp only [if_neg h, pure_bind, both, translator, if_pos hc]
      rw [if_neg (mt (takes_true ..).1 (mt tb.1 h))]
      exact ih (some ()) live coins b g' g μ hr hb hμ
    have right (s) : both Q Z C R (.inr (some v, .final a u out)) ((live, coins, b), g s) = (fun f => (some (),
        (update live v.sid L, coins, b.name Q (· ∈ C) v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩), (g s).enter C v.sid t N f)) <$>
          sample (drawOf (· ∈ C) s t N) := by
      simp only [both, translator, if_pos hc]
      rw [if_pos ((takes_true ..).2 (tb.2 h)), enrol_true, serve_seq, serve_call, early_name, if_pos nofun, if_pos ((tg s).1 h), (hr s).2]; rfl
    simp only [if_pos h, right, bind_map_left]
    have next (f') (G : Pair → Cfg Q) (ν : PMF Pair) (h1 : ∀ s, Block.Joined.Rel C (update live v.sid L) (G s) (after' f') ∧ (G s).key = s)
        (h2 : (after' f').prep.count.1 = 0 → ν = Stock.key) := ih (some ()) (update live v.sid L) coins _ (after' f') G ν h1
      (name_congr hb.1 hb.2.1 hb.2.2 v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩) h2
    have rel (s s' f) : Block.Joined.Rel C (update live v.sid L) (((g s).enter C v.sid t N f).setKey s') (after' (kept C t L f)) :=
      hS.key s' 0 (hS.enter v.sid t N L f (hr s).1 h)
    have back (s f) : ((g s).enter C v.sid t N f).setKey s = (g s).enter C v.sid t N f := by
      conv_lhs => enter [2]; rw [← (hr s).2]
      rfl
    have cnt := takes_count h ⟨0, 0, 0, 0, 0, 0, 0⟩
    by_cases hk : ∀ c, t ≠ .keygen c
    · obtain ⟨Ω, ν, D, d1, d2⟩ := draw_apart (C := C) hk N L
      have law : redrawn v a u out = ν.map fun ω => kept C t L (D 0 ω) := by
        have : _ = (ν.map (D 0)).map (kept C t L) := congrArg _ (d1 0)
        rw [PMF.map_comp] at this
        refine Eq.trans ?_ this
        unfold redrawn
        simp only [drawOf, PMF.map_bind, PMF.map_comp]
        rcases ht : taskOf v.key (coinOf out.told) a.t with c | _ | _
        · exact absurd ht (hk c)
        all_goals simp only [t, ht]; exact PMF.pure_bind ..
      rw [law]
      simp only [d1]
      refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.right _ fun ω => next _ (fun s => (g s).enter C v.sid t N (D s ω)) μ
        (fun s => ⟨d2 s ω ▸ back s (D s ω) ▸ rel s s (D s ω), (hr s).2⟩) fun c => hμ ?_) ?_)
      · exact Nat.eq_zero_of_add_eq_zero_right (cnt.1.symm.trans c)
      · exact (Prog.Same.sample_comm ..).trans (Prog.Same.right _ fun s => .symm (Prog.Same.sample_map ..))
    · obtain ⟨c, ht⟩ : ∃ c, t = .keygen c := by simpa using hk
      have one : gens t = 1 := by rw [ht]; rfl
      rw [one] at cnt
      have law : redrawn v a u out = Stock.key.bind fun s => (drawOf (· ∈ C) s t N).map (kept C t L) := by
        unfold redrawn
        simp only [drawOf, PMF.map_bind, PMF.map_comp, t, show taskOf v.key (coinOf out.told) a.t = _ from ht]
        rfl
      rw [hμ (by omega), law]
      refine .trans (Prog.Same.sample_bind ..) (Prog.Same.right _ fun s => .trans (Prog.Same.sample_map ..) (Prog.Same.right _ fun f => ?_))
      refine (next _ (fun s' => ((g s).enter C v.sid t N f).setKey s') (.pure s) (fun s' => ⟨rel s s' f, rfl⟩) fun c => ?_).trans
        ((Prog.Same.sample_pure ..).trans (.of_eq (by rw [back])))
      exact absurd (cnt.1.symm.trans c) (by omega)
open MoulinUnaided MoulinUnaided.Many in
/-- Logs that agree give one verdict. -/
theorem agree_goal {S S' : Scheme τ Oracle Oracle.Answer} {Q} {c : Config S} {c' : Config S'} (e : Agree c.log c'.log)
    (v : S.verify = S'.verify) (f : Forgery τ) : Sim Eq ((capped S Q).bearing.unreleased 4 f c) ((capped S' Q).bearing.unreleased 4 f c') := by
  have new {S S' : Scheme τ Oracle Oracle.Answer} {w : Log S} {w' : Log S'} (e : Agree w w') (p : ∀ μ, (capped S Q).bearing.New w (w.Released μ) true 4 f)
      (μ) : (capped S' Q).bearing.New w' (w'.Released μ) true 4 f := by
    have b : Bear (capped S Q).bearing (capped S' Q).bearing := ⟨rfl, rfl⟩
    have r : w.Released = w'.Released := by unfold Log.Released; rw [e.party, e.started, e.noted]
    exact fun h l ⟨q, a, x, y, z⟩ => p μ h (e.symm.line ⟨rfl, rfl⟩ l) ⟨q, a, by rwa [e.enough b, r], by rwa [e.honest b, r],
      fun t j h a => ⟨(z t j (e.honest b ▸ h) (e.answered ▸ a)).1, nofun⟩⟩
  simp only [Model.unreleased, Model.forged, Model.valid, v]
  exact ((Sim.refl _).map (U := fun a a' => a = a') fun _ _ x => by
    rw [x]; exact propext (and_congr_right' ⟨e.protects ⟨rfl, rfl⟩, e.symm.protects ⟨rfl, rfl⟩⟩)).map
      fun _ _ x => by rw [x]; exact propext (and_congr_right' ⟨new e, new e.symm⟩)
/-- The game with late notes is the game of the scheme with late approval. -/
theorem late_game (p : Prog (Move (Block.scheme Q)) Move.Reply (Forgery τ)) (g : Cfg Q) (c : Config (scheme Q))
    (e : MoulinUnaided.Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared) :
    MoulinUnaided.Many.Sim Eq (p.serve (answer Q) g >>= fun r => verdict r.1 r.2.log)
      ((p.via (toLate Q)).serve (model Q).answer c >>= fun r => (model Q).bearing.unreleased 4 r.1 r.2) := by
  rw [serve_via]
  refine (MoulinUnaided.Many.Sim.serve (Rel := fun (g : Cfg Q) (c : Config (scheme Q)) => MoulinUnaided.Agree g.log c.log ∧ g.state = c.state ∧ g.shared = c.shared)
    (fun x ⟨w, st, z⟩ ⟨w', _, _⟩ _ ⟨l, a, b⟩ => ?_) p (Prog.Calls.none _ 0) e).bind fun a b t => t.1 ▸ agree_goal t.2.1 rfl _
  cases a; cases b
  replace l : MoulinUnaided.Agree w w' := l
  rcases x with y | ⟨i, n, x⟩ | i | ⟨c, y⟩ <;> simp only [toLate, serve_call]
  · exact .ask _ fun _ => .ret ⟨rfl, l, rfl, rfl⟩
  · have g : (¬ w'.Corrupt i ∧ (model Q).allows w' i n x ∧ (x.isLeft → ∀ t, ¬ w'.Started i n t)) ↔
        (¬ w.Corrupt i ∧ (Block.model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)) := by
      simp only [model, Block.model, capped, l.corrupt, l.started]
    rw [answer_step, step_eq, late_eq]
    by_cases h : ¬ w.Corrupt i ∧ (Block.model Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
    swap; · rw [if_neg h, if_neg (g.not.2 h)]; exact .ret ⟨rfl, l, rfl, rfl⟩
    rw [if_pos h, if_pos (g.2 h), _root_.map_bind]
    refine .draw _ fun _ => ?_
    dsimp only [Prog.bind]
    rw [Functor.map_map, l.corrupt]
    exact (MoulinUnaided.Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, agree_add l fun _ => .rfl, rfl, rfl⟩
  · rw [answer, Model.answer, if_neg fun e => e.1]; exacts [.ret ⟨rfl, l, rfl, rfl⟩, nofun]
  · show MoulinUnaided.Many.Sim _ ((Block.model Q).answer _ _) _
    rw [Model.answer, Model.answer]
    dsimp only; rw [← l.corrupt]
    split_ifs
    · exact (MoulinUnaided.Many.Sim.refl _).map fun r _ e => by cases e; exact ⟨rfl, l, rfl, rfl⟩
    · exact .ret ⟨rfl, l, rfl, rfl⟩
omit p in
theorem translates : Translates := fun Q Z C R B => by
  have hN := @noName
  have hS := simulates Q C
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  let T := Block.Joined.translate Q (Z := Z) (C := C) (R := R) B i
  have h1 := simulate hN (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdict T (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdict r.1 r.2.2.log) := by
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [T, Block.Joined.translate, serve_map, serve_serve_pair, bind_map_left]; rfl
  have h5 : (Env.random Oracle.law).Pr (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) =
      Late.Refused.forgery Q C (translate Q B) := by
    refine MoulinUnaided.Many.Sim.pr (.draw _ fun s => ?_) _
    have := late_game T (Cfg.start C Q s) ⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩
      ⟨⟨rfl, rfl, by funext; simp [Cfg.start, Log.Corrupt], by funext; simp [Cfg.start, Log.Started], by funext; simp [Cfg.start, Log.Noted]⟩, rfl, rfl⟩
    refine cast ?_ this
    show MoulinUnaided.Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Block.Joined.translate Q _ ((), _))) _) _) =
      MoulinUnaided.Many.Sim _ _ (Prog.bind (Prog.serve _ (Prog.via _ (Block.Joined.translate Q _ ((), _))) _) _)
    congr 6
    funext j; congr
  generalize (sample Stock.key >>= fun s => T.serve (answer Q) (Cfg.start C Q s) >>= fun r => verdict r.1 r.2.log) = W at h3 h5
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [MoulinBlock.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, func_eq, ← h5, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
end Block.Late.Joined.Refused
end

section
set_option maxRecDepth 4096
namespace Block.Late.Joined.Refused
open Common Common.Threshold Common.Hop Moulin Classical
open MoulinBlock.Engine (Crs simulator)
open MoulinBlock.Engine.Toss
open Block.Joined hiding drawn
open Block.Joined.Toss hiding low value_eq run_tracks
open Block.Late.Joined.Toss hiding value_eq
open scoped ENNReal
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps}
/-- The value of a layer around the adversary under the rules. -/
theorem value_eq (L : Layer _ (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) _ (face Q Z C R).R (Forgery τ))
    (b : Bool) (A : Attacker Q Z C R) : ENNReal.ofReal ((drawn Q b Z C R).ideal.chance (L.run A)) =
      val (low Q b) (fun a t => lazy IdealSigner.Oracle.law ((drawn Q b Z C R).last a t.1) t.2 true)
        (L.run A ((), fun i => if i ∈ C then some .init else none))
        (((⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False), []), fun _ => none) := by
  rw [valued]
  erw [raise_lower, avg_pure]
  congr 1
  · funext x t; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
omit p in
theorem tosses : Tosses := fun Q Z C R n A => by
  refine (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).1 (le_of_eq ?_)
  refine (value_eq (MoulinBlock.Engine.simulator (rules n)) false (admitted A)).trans
    (Eq.trans (Eq.symm ?_) (value_eq (tossing Q n) true (admitted A)).symm)
  have key (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) (f : Bool → Threshold.Forgery τ → Low Q Z C R → ENNReal)
      (hf : ∀ a t, f true a t = f false a (drop Q t)) : val (low Q true) (f true) ((tossing Q n).run (admitted A) i) t =
      val (low Q false) (f false) ((MoulinBlock.Engine.simulator (rules n)).run (admitted A) i) (drop Q t) := by
    rw [val, val, ← (run_tracks A i t ht).1, avg_map]
    exact congrArg _ (funext fun r => hf _ _)
  exact key _ _ ⟨rfl, Set.empty_subset _⟩ (fun b a t => lazy _ ((drawn Q b Z C R).last a t.1) t.2 true) fun _ _ => rfl
end Block.Late.Joined.Refused
end

namespace Block.Late.Joined.Refused
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (After Rest Draw factor soundnessError realizes honestPart_congr)
open Block.Joined
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs
section
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}

theorem lawful (hG : Gives) (ok : Z.Ok C) : (drawn Q false Z C R).IdealRules layout := by
  let K := rest Q Z C R
  have st {β : Type} := K.law_step (β := β) layout
  have call' (x) (z : K.St) (T) : MoulinBlock.Engine.distM 0 ((Coin.Prog.ask (.inr x) .ret).serve (drawn Q false Z C R).upper.answer (z, T)) =
      K.law (K.functionality layout (.inr x) z) T :=
    (congrArg _ (bind_pure ((drawn Q false Z C R).upper.answer (.inr x) (z, T)))).trans ((st _ _).trans
      (congrArg (PMF.map _) (Draw.law_eq (draw_right hG ok) (.inr x) z T)))
  refine ⟨(·.2), fun w c => (w.1, c), fun t w => K.takes t w.1, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (call' (none, .toss ρ v) w.1 w.2).trans (K.law_coin layout w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (call' (some v, .final a u out) w.1 w.2).trans
      ((K.law_gate layout w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (call' (some v, .final a u out) w.1 w.2).trans (K.law_refused layout w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after layout).step · w.2)
      (K.handOver_congr w.1 v h1 (honestPart_congr h1 h2 h3 h4))⟩, fun _ _ _ => rfl⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (p := (drawn Q false Z C R).answer (.inl x) w.1) (Functor.map_map ..).symm _).trans
      (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)
theorem total_mono {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : total Q n A x ≤ total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
end
theorem toScheme (hG : Gives) (hF : Layout.LayoutsFit) : ToScheme := fun Q Z C R n A ok => by
  have := realizes _ _ _ (drawn Q false Z C R) (rules n) (admitted A) (setup_ok ok) (rules_ok hF n) (lawful hG ok)
  have e (x w) : ((drawn Q false Z C R).answer x w).Same ((later Q (after Q Z C R).answer).answer x w) := by
    rcases x with x | x
    exacts [.refl _, drawn_same hG ok (.inr x) w]
  exact ((real_eq (later Q (after Q Z C R).answer) _ e ..).symm.trans_le this).trans
    (total_mono ((tosses Q Z C R n A).trans (translates Q Z C R _)))
attribute [local irreducible] reduce Law.Calls
theorem secure (hS : ToScheme) {d N l} (hC : Late.Refused.Secure d N l) : Secure d N l := by
  letI := d.params
  intro Q Z C R n A α k M ok h1 h2 h3 h4 h5 h6 h7 h8
  have c := counted Q Z C R n A k M h6 h7
  have s := hC Q C (reduce Q n A) α k M h1 h2 ⟨h3, h4, h5, c.1, c.2, h8⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_mono s.1), (hS Q Z C R n A ok).trans (total_mono s.2)⟩
theorem lines (hS : ToScheme) : Lines :=
  ⟨⟨secure hS Late.Refused.lines.1.1, secure hS Late.Refused.lines.1.2⟩, secure hS Late.Refused.lines.2.1, secure hS Late.Refused.lines.2.2⟩
theorem inNumbers (hS : ToScheme) {d : Digit} {N E r f : ℕ} {κ e q : ℝ} (hq : Below r q f) (hN : N ≤ 2 ^ 64) (hE : 128 ≤ E) (hκ : 0 ≤ κ)
    (h : Late.Refused.InNumbers d N κ e E) : InNumbers d N κ e r q f := by
  letI := d.params
  intro Q Z C R n A k M ok hn hr hb ha h1 h2 h3 hk K Y hY
  have c := counted Q Z C R n A k M h2 h3
  obtain ⟨y, s⟩ := h Q C (reduce Q n A) k M hr hb ha ⟨h1, by norm_num, by norm_num, c.1, c.2, by omega⟩ hk Y hY
  have h0 : 0 ≤ (drawn Q false Z C R).hidingTerms (rules n) (admitted A) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  exact sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg y _)) (extra_le Q k M h1 hr (hb.trans hN) ha hk)
    ((hS Q Z C R n A ok).trans (total_mono s))
theorem figure (hS : ToScheme) : Figure :=
  ⟨⟨inNumbers hS Block.Joined.small.1 (by norm_num) (by norm_num) (by norm_num) Late.Refused.figure.1.1,
    inNumbers hS Block.Joined.small.2 le_rfl (by norm_num) (by norm_num) Late.Refused.figure.1.2⟩,
    inNumbers hS Block.Joined.small.1 (by norm_num) le_rfl (by norm_num) Late.Refused.figure.2.1,
    inNumbers hS Block.Joined.small.2 le_rfl (by norm_num) (by norm_num) Late.Refused.figure.2.2⟩
end Block.Late.Joined.Refused

namespace Block
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem lateLarger : Refused.LateLarger := ⟨(by
    intro K Q C A; unfold Late.forgery Late.Refused.forgery; exact (((bearingPlain _ _ _ _ (Late.model Q)).2.2.2 _ C 4).1 A).2.2), (by
    intro p Z C R Q n A; unfold Late.Joined.forgery Late.Joined.Refused.forgery
    exact real_mono _ (fun _ _ => decided (unreleased_paired _ _ _ _)) _ _)⟩
end Block
