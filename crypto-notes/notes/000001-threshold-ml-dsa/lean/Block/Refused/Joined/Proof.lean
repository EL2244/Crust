import Block.Refused.Engine.Mono
import Block.Refused.Joined.Statement
import Block.Joined.Proof.Game.Top
import Block.Joined.Proof.Game.Drawn
import Block.Joined.Proof.Game.Figure
import Block.Joined.Proof.Toss.Top
import Block.Joined.Main
import Block.Refused.Forms.Proof
import Block.Refused.Engine.Transfer
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace Block.Joined
open Common Common.Threshold Common.Channels Moulin Classical Function
open IdealSigner (Oracle)
open Block.Joined.Layout (opened coinOf)
open MoulinBlock.Engine (Consistent Tossed)
attribute [local irreducible] Prog.Same
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
def verdictBorn (a : Forgery τ) (w : Log (scheme Q)) : Prog Oracle Oracle.Answer Prop :=
  (model Q).bearing.unanswered 4 a ⟨w, fun _ => .init, (.empty, 0), .init _⟩
theorem simulateBorn (hN : NoName) {Rel} (hS : Simulates C Q Rel)
    (P : Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) (live coins) (b : Prep) (g' : Cfg Q) (g : Pair → Cfg Q)
    (μ : PMF Pair) (hr : ∀ s, Rel live (g s) g' ∧ (g s).key = s) 
    (hb : b.named = g'.prep.named ∧ b.count = g'.prep.count ∧ b.coins = g'.prep.coins) (hμ : g'.prep.count.1 = 0 → μ = Stock.key) :
    (P.serve ((draw Q true Z C R).functionality layout) ((g', live), coins) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.1.1.log).Same
      (sample μ >>= fun s => P.serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.log) := by
  induction P generalizing live coins b g' g μ with
  | ret a =>
    refine .trans (Prog.Same.sample_const μ _).symm (Prog.Same.right _ fun s => .of_eq ?_)
    exact congrArg (fun w => (decide ·) <$> verdictBorn a w) (hS.log (hr s).1).1
  | draw d f ih =>
    refine .trans (Prog.Same.right (sample d) fun c => ih c live coins b g' g μ hr hb hμ) ?_
    exact Prog.Same.sample_comm d _ fun c s => (f c).serve (both Q Z C R) ((live, coins, b), g s) >>= fun r => (decide ·) <$> verdictBorn r.1 r.2.2.log
  | ask x f ih =>
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog Oracle Oracle.Answer Bool) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    simp only [e]
    rcases x with x | ⟨_ | v, ⟨ρ, pts⟩ | ⟨a, u, out⟩⟩
    · by_cases ho : Open Q live x
      · simp only [MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, gate_open ho,
          serve_map, serve_call, eager_of (open_names ho), bind_map_left]
        refine MoulinUnaided.Joined.Lock.family μ (fun s => (hS.step x (hr s).1 ho).leaves (answer_kept hN (open_names ho) (g s))) fun r' r h => ?_
        have hd := heard_congr hb.2.2 x r'.1
        refine (ih r'.1 live coins (heard Q b x r'.1) r'.2 (fun s => (r s).2) μ
          (fun s => ⟨(h s).1.2.1, (h s).2.1.2.2.1.trans (hr s).2⟩) ⟨hd.1.trans (hb.1.trans (h 0).1.2.2.1.symm),
            hd.2.1.trans (hb.2.1.trans (h 0).1.2.2.2.1.symm), hd.2.2.trans ?_⟩ fun c => hμ ((h 0).1.2.2.2.1 ▸ c)).trans
          (Prog.Same.right _ fun s => .of_eq ?_)
        · rw [(h 0).1.2.2.2.2, (h 0).1.1, heard_patch]
        · rw [(h s).1.1, heard_patch]
      · obtain ⟨r, h⟩ := gate_shut ho
        simp only [MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, rest, both, translator, h, map_pure, pure_bind]
        exact ih r live coins b g' g μ hr hb hμ
    · simp only [MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator]
      by_cases h : coins.length < R
      · simp only [if_pos h, serve_map, serve_sample, bind_map_left]
        exact (Prog.Same.right _ fun c => ih (some c) live _ b g' g μ hr hb hμ).trans (Prog.Same.sample_comm ..)
      · simp only [if_neg h]
        exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    · exact ih none live coins b g' g μ hr hb hμ
    by_cases hc : Consistent layout coins a u out
    swap
    · simp only [MoulinBlock.Engine.Draw.functionality, MoulinBlock.Engine.Rest.functionality, both, translator, if_neg hc, if_neg (fun h : True ∧ _ => hc h.2)]
      exact ih none live coins b g' g μ hr hb hμ
    let t := taskOf v.key (coinOf out.told) a.t; let L := Live a.t (opened out.told); let N := names v a u out
    let after' (f : ℕ → Fetched) := (g'.enter C v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩ f).setKey 0
    have tb : Enters Q C b v.sid t ↔ Enters Q C g'.prep v.sid t := takes_congr (fun j => by rw [hb.1]) hb.2.1 hb.2.2
    have tg (s) : Enters Q C g'.prep v.sid t ↔ Enters Q C (g s).prep v.sid t :=
      takes_congr (hS.names (hr s).1).2.2 (hS.names (hr s).1).1 (hS.names (hr s).1).2.1
    have left : (draw Q true Z C R).functionality layout (.inr (some v, .final a u out)) ((g', live), coins) =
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
      rw [if_pos ((takes_true ..).2 (tb.2 h)), enrol_true, serve_seq, serve_call, eager_name, if_pos nofun, if_pos ((tg s).1 h), (hr s).2]; rfl
    simp only [if_pos h, right, bind_map_left]
    have next (f') (G : Pair → Cfg Q) (ν : PMF Pair) (h1 : ∀ s, Rel (update live v.sid L) (G s) (after' f') ∧ (G s).key = s)
        (h2 : (after' f').prep.count.1 = 0 → ν = Stock.key) := ih (some ()) (update live v.sid L) coins _ (after' f') G ν h1
      (name_congr hb.1 hb.2.1 hb.2.2 v.sid t ⟨0, 0, 0, 0, 0, 0, 0⟩) h2
    have rel (s s' f) : Rel (update live v.sid L) (((g s).enter C v.sid t N f).setKey s') (after' (kept C t L f)) :=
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
omit p in
theorem translatesBorn : Refused.Translates := fun Q Z C R B => by
  obtain ⟨Rel, hS⟩ := steps Q C
  have hN := @noName
  let i : (rest Q Z C R).I := ((), fun i => if i ∈ C then some .init else none)
  have h1 := simulateBorn hN hS (B i) (fun _ _ => False) [] .empty (.start C Q 0) (.start C Q) Stock.key
    (fun s => ⟨hS.start s 0, rfl⟩) ⟨rfl, rfl, rfl⟩ fun _ => rfl
  have h2 (s) := lazy_eager (C := C) hN verdictBorn (translate Q B i) (.start C Q s) [] (hS.log (hS.start s s)).2 nofun fun _ _ => rfl
  have h3 : ((model Q).game C ((model Q).bearing.unanswered 4) (translate Q B)).Same (sample Stock.key >>= fun s =>
      (B i).serve (both Q Z C R) ((fun _ _ => False, [], .empty), .start C Q s) >>= fun r => verdictBorn r.1 r.2.2.log) := by
    have e : (model Q).game C ((model Q).bearing.unanswered 4) (translate Q B) = sample Stock.key >>= fun s =>
        (translate Q B i).serve (model Q).answer (Cfg.start C Q s) >>= fun r => verdictBorn r.1 r.2.log := by
      refine congrArg (Prog.draw Stock.key) (funext fun s => ?_)
      show Prog.bind (Prog.serve _ (translate Q B ((), _)) (Cfg.start C Q s)) _ =
        Prog.bind (Prog.serve _ (translate Q B ((), _)) (Cfg.start C Q s)) _
      congr 4
      funext j; congr
    rw [e]
    refine Prog.Same.right (sample Stock.key) fun s => (h2 s).trans ?_
    refine .trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_map ..) (.trans (Prog.Same.sample_pure ..) (.of_eq ?_)))
    simp only [translate, serve_map, serve_serve_pair, bind_map_left]; rfl
  have h4 := (h1.trans (Prog.Same.symm (by simpa only [_root_.map_bind] using h3.map (decide ·)))).lazy_eq Oracle.law fun _ => none
  rw [MoulinBlock.Engine.After.ideal, (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, Block.Refused.forgery, Model.adv, Env.Pr, Env.law_random]
  refine le_of_eq (congrArg ENNReal.toReal ((congrFun (congrArg DFunLike.coe h4) true).trans ?_))
  rw [← Env.law_random, ← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp
end Block.Joined
end

section
namespace Block.Joined
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (Face After Consistent Draw Rest prior honestPart factor soundnessError)
open Block.Joined.Layout (coinOf)
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
theorem drawn_sameBorn (hG : Gives) (ok : Z.Ok C) (x w) : ((Refused.drawn Q false Z C R).answer x w).Same ((Refused.after Q Z C R).answer x w) := by
  rcases x with x | ⟨_ | v, _ | ⟨a, u, out⟩⟩ <;> first | exact .refl _ | skip
  show Prog.Same ((draw Q false Z C R).functionality layout (.inr (some v, .final a u out)) w)
    ((rest Q Z C R).functionality layout (.inr (some v, .final a u out)) w)
  simp only [Draw.functionality, Rest.functionality]
  split_ifs with h
  · refine ((draw_same hG ok h.2 w.1).map _).trans (.of_eq ?_)
    rw [_root_.map_bind]
    exact congrArg _ (funext fun u' => (if_pos trivial).symm)
  · exact .refl _
theorem total_monoBorn {n} {A : Attacker Q Z C R} {x y : ℝ} (h : x ≤ y) : Refused.total Q n A x ≤ Refused.total Q n A y :=
  add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _
end Block.Joined
end

section
namespace Block.Joined
open Common Common.Threshold Moulin Classical Function
open MoulinBlock.Engine (Face After Consistent Draw Rest prior honestPart factor soundnessError)
open Block.Joined.Layout (coinOf)
attribute [local irreducible] Prog.Same layout handed redrawn MoulinBlock.Engine.crs
variable [p : Params] {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ}
omit p
theorem toSchemeBorn (hG : Gives) (hF : Layout.LayoutsFit) (hX : Refused.Tosses) (hT : Refused.Translates) : Refused.ToScheme := fun Q Z C R n A ok => by
  have := MoulinBlock.Engine.claimDrawn.ending _ (Refused.last Q Z C R) (draw Q false Z C R) (rules n) (admitted A) (setup_ok ok) (rules_ok hF n) (draw_right hG ok)
  exact ((real_eq (Refused.after Q Z C R) _ (drawn_sameBorn hG ok) ..).symm.trans_le this).trans
    (total_monoBorn ((hX Q Z C R n A).trans (hT Q Z C R _)))
theorem secureBorn (hS : Refused.ToScheme) [Params] {N l} (hC : Block.Refused.Secure N l) : Refused.Secure N l :=
  fun Q Z C R n A α k M ok h1 h2 h3 h4 h5 h6 h7 h8 => by
  have c := counted Q Z C R n A k M h6 h7
  have s := hC Q C (reduce Q n A) α k M h1 h2 ⟨h3, h4, h5, c.1, c.2, h8⟩
  exact ⟨(hS Q Z C R n A ok).trans (total_monoBorn s.1), (hS Q Z C R n A ok).trans (total_monoBorn s.2)⟩
theorem linesBorn (hS : Refused.ToScheme) (h1 : Block.LinesBorn) (h2 : WideLinesBorn) : Refused.Lines :=
  ⟨⟨@secureBorn hS .small _ _ h1.1, @secureBorn hS .small _ _ h1.2⟩, @secureBorn hS .large _ _ h2.1, @secureBorn hS .large _ _ h2.2⟩
end Block.Joined
end

section
namespace Block.Joined
open Common Common.Threshold Moulin Classical
open MoulinBlock.Engine (factor soundnessError)
open MoulinTracked.Signer (toLattices toForgery)
attribute [local irreducible] layout handed redrawn MoulinBlock.Engine.crs reduce Law.Calls
theorem inNumbersBorn (hS : Refused.ToScheme) [Params] {N E r d : ℕ} {κ e q : ℝ} (hq : Below r q d) (hN : N ≤ 2 ^ 64) (hE : 128 ≤ E) (hκ : 0 ≤ κ)
    (h : Block.Refused.InNumbers N κ e E) : Refused.InNumbers N κ e r q d := fun Q Z C R n A k M ok hn hr hb ha h1 h2 h3 hk => by
  have c := counted Q Z C R n A k M h2 h3
  obtain ⟨s, s'⟩ := h Q C (reduce Q n A) k M hr hb ha ⟨h1, by norm_num, by norm_num, c.1, c.2, by omega⟩ hk
  have x := extra_le Q k M h1 hr (hb.trans hN) ha hk
  have h0 : 0 ≤ (Refused.drawn Q false Z C R).hidingTerms (rules n) (admitted A) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  have f0 : 0 ≤ toForgery Q.signer (reduction Q C (reduce Q n A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  exact ⟨sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg (MoulinTracked.Signer.positive _ _) _)) x ((hS Q Z C R n A ok).trans (total_monoBorn s)),
    sum_le hq hn hE h0 (mul_nonneg hκ (Real.rpow_nonneg (by positivity) _)) x ((hS Q Z C R n A ok).trans (total_monoBorn s'))⟩
theorem figureBorn (hS : Refused.ToScheme) (h : Block.Refused.Figure) : Refused.Figure :=
  ⟨⟨@inNumbersBorn hS .small _ _ _ _ _ _ _ small.1 (by norm_num) (by norm_num) (by norm_num) h.1.1,
    @inNumbersBorn hS .small _ _ _ _ _ _ _ small.2 le_rfl (by norm_num) (by norm_num) h.1.2⟩,
    @inNumbersBorn hS .large _ _ _ _ _ _ _ small.1 (by norm_num) le_rfl (by norm_num) h.2.1,
    @inNumbersBorn hS .large _ _ _ _ _ _ _ small.2 le_rfl (by norm_num) (by norm_num) h.2.2⟩
end Block.Joined
end

section
set_option maxRecDepth 4096
namespace Block.Joined.Toss
open Common Common.Threshold Common.Hop Moulin Classical
open MoulinBlock.Engine (Crs simulator)
open MoulinBlock.Engine.Toss
open scoped ENNReal
variable [p : Params] {Z : Members} {C : Finset ℕ} {R : ℕ} {Q : Caps} {n N : ℕ} {β : Type} {u : Sim Z C R × Low Q Z C R}
theorem value_eqBorn (L : Layer _ (MoulinBlock.Engine.Move.Reply (F := face Q Z C R)) (Forgery τ) _ (face Q Z C R).R (Forgery τ))
    (b : Bool) (A : Attacker Q Z C R) : ENNReal.ofReal ((Refused.drawn Q b Z C R).ideal.chance (L.run A)) =
      val (low Q b) (fun a t => lazy IdealSigner.Oracle.law ((Refused.drawn Q b Z C R).last a t.1) t.2 true)
        (L.run A ((), fun i => if i ∈ C then some .init else none))
        (((⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, 0), .init _⟩, fun _ _ => False), []), fun _ => none) := by
  rw [valued]
  erw [raise_lower, avg_pure]
  congr 1
  · funext x t; exact congrArg (fun q => (lazyT _ q t.2).map _) (raise_lower _)
end Block.Joined.Toss
end

section
set_option maxRecDepth 4096
namespace Block.Joined
open Common Common.Hop Toss in
theorem tossesBorn : Refused.Tosses := fun Q Z C R n A => by
  refine (ENNReal.ofReal_le_ofReal_iff (by exact ENNReal.toReal_nonneg)).1 (le_of_eq ?_)
  refine (value_eqBorn (MoulinBlock.Engine.simulator (rules n)) false (admitted A)).trans
    (Eq.trans (Eq.symm ?_) (value_eqBorn (tossing Q n) true (admitted A)).symm)
  have key (i) (t : Low Q Z C R) (ht : Kept Q [] ∅ t) (f : Bool → Threshold.Forgery τ → Low Q Z C R → ENNReal)
      (hf : ∀ a t, f true a t = f false a (drop Q t)) : val (low Q true) (f true) ((tossing Q n).run (admitted A) i) t =
      val (low Q false) (f false) ((MoulinBlock.Engine.simulator (rules n)).run (admitted A) i) (drop Q t) := by
    rw [val, val, ← (run_tracks A i t ht).1, avg_map]
    exact congrArg _ (funext fun r => hf _ _)
  exact key _ _ ⟨rfl, Set.empty_subset _⟩ (fun b a t => lazy _ ((Refused.drawn Q b Z C R).last a t.1) t.2 true) fun _ _ => rfl
end Block.Joined
end

section
namespace Block.Joined
theorem toss_is_coinBorn : Refused.Tosses := tossesBorn
theorem joined_translatesBorn : Refused.Translates := translatesBorn
theorem joined_to_schemeBorn : Refused.ToScheme := toSchemeBorn engine_gives layouts_fit toss_is_coinBorn joined_translatesBorn
theorem joined_secureBorn : Refused.Lines := linesBorn joined_to_schemeBorn Block.secureBorn secure_wideBorn
theorem joined_numbersBorn : Refused.Figure := figureBorn joined_to_schemeBorn in_numbersBorn
end Block.Joined
end

noncomputable section
namespace Block
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem joinedLarger : Refused.JoinedLarger := (by
    intro p Z C R Q n A; unfold Joined.forgery Joined.Refused.forgery
    exact real_mono _ (fun _ _ => decided (unanswered_paired _ _ _ _)) _ _)
end Block
end

namespace Block.Joined
open Common Common.Threshold Moulin Finset Classical
theorem com_blind [Params] {Z : Members} {C : Finset ℕ} (h : Z.Ok C) (ρ : ℕ) :
    Block.Fit (· ∈ C) (Z.com ρ) ↔ Block.Fit (fun _ => False) (Z.com ρ) := by
  rcases h.2 ρ with f | ⟨e, a, b⟩
  · refine ⟨fun _ => ⟨f.1, f.2.1, f.2.2.1, ?_⟩, fun _ => f⟩
    have := f.1; simp; omega
  · have : ∀ bad, ¬ Block.Fit bad (Z.com ρ) := fun bad g => by
      have g1 := g.1; have g2 := g.2.1; rw [e] at g2; simp at g2; omega
    exact ⟨fun g => (this _ g).elim, fun g => (this _ g).elim⟩
theorem blindBorn : Block.Refused.Blind := fun Z C R Q b sid key k t N h => by
  have : (taskOf key k t).Fit (· ∈ C) ↔ (taskOf key k t).Fit (fun _ => False) := by
    unfold taskOf; split <;> simp only [Task.Fit, com_blind h]
  unfold Prep.name; simp only [this]
end Block.Joined
