import MoulinHelped.Fallback.Proof.Steps
import MoulinHelped.Fallback.Statement
import MoulinHelped.Proof.All
import MoulinHelped.Proof.Blame.All
import MoulinHelped.Proof.Tight
/-! Sound findings and the bound on failed sets, for the coordinator that picks the kind. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
set_option exponentiation.threshold 400
open Classical Finset Shared.Games Moulin.Proof Common Correct MoulinHelped.Packed MoulinHelped.Fast Common.Hop
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : Type} {g : Oracles} {z : St (later G g)} {m : CoordRuns G} {t : Task G} {o : Party G → OutputShares} {key : KeyInfo} {u : ℕ → Vals}

theorem seen_rule {i S} {p : PostCommit G β} {v x new opens c due Q} (h : Gives (strict G g) (coordAfterCommit t i S p v x new opens c due) m z Q) :
    Gives (strict G g) (seenAfterCommit t i S p v x new opens c due) m z fun y => Q (forget y) := gives_of_map (same_late t i S p v x new opens c due ▸ h)
theorem onePhase_rule (b : BatchSeen G) (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) (hk : (t.among t.signers).parties = t.signers)
    (ho : Lined t fun j => Function.update (o j) .part 0) (i : Party G) {S : Finset (Party G)} (hS : t.parties ⊆ S) {c : Party G → ℕ} {d : Transcript G}
    (hd : d.task = t) {p : ReadyBatch} (ts msg a k) (hts : ∀ τ ∈ ts, p.image τ ≠ none) (rest : ∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) p m z.2.1) :
    Gives (strict G g) (onePhase t b i S c p ts msg a k) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ (∀ x ∈ y.1, x.HoldsIn t S m') ∧
      (y.1 = none → ∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) (p.left ts) m' z'.2.1) := by
  unfold onePhase
  split_ifs
  · refine Gives.map ((seen_rule (late_rule hG ok hS (fun _ => none) (signing t i p ts msg) (door_wave (key := key) (u := u) ts msg hd hts rest) rfl
      (stocked_signing i p ts msg) (fun _ => alike_sign hG ok hn ho i p ts msg) (.inr (signing_flies ..)) fun y hy => ?_)).mono
      fun y m₂ z₂ h => h.imp_right fun ⟨le, h⟩ => ⟨le, ?_⟩)
    · cases hy; exact Nat.lt_succ_self _
    rcases y with y | ⟨b, c', l⟩
    · exact ⟨fun x hx => by cases hx; exact h, nofun⟩
    · exact ⟨nofun, fun _ j hj => .inl (h.2.1 j hj _ rfl)⟩
  · exact Gives.map (((same_four t i S _ _ _ _ _).gives (Name.brief_rule hk i hS (fastSigning t i p ts msg)
      (Name.door_brief Name.shortCovers hk ts msg (sharedPad t a) hd hts rest) (Name.alongShort G t g i p ts msg) (.inr ⟨_, _, rfl⟩))).mono
      fun y m₂ z₂ h => .inr ⟨h.1, h.2.1, fun e j hj => .inl (h.2.2 e j hj _ rfl)⟩)
theorem phases_rule (b : BatchSeen G) (hG : G.Ok) (ok : t.Ok) (hn : t.receivers = ∅) (hk : (t.among t.signers).parties = t.signers)
    (ho : Lined t fun j => Function.update (o j) .part 0) (i : Party G) {S : Finset (Party G)} (hS : t.parties ⊆ S) {c : Party G → ℕ} {d : Transcript G}
    (hd : d.task = t) (n : ℕ) : ∀ {p signed M m z}, (∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) p m z.2.1) →
      Gives (strict G g) (phases t b i S c n p signed M) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ ∀ x ∈ y.1.1, x.HoldsIn t S m' := by
  induction n with
  | zero => exact fun _ => Gives.pure (.inr ⟨.refl _, nofun⟩)
  | succ n ih =>
    intro p signed M m z rest
    rw [phases_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    split
    · rename_i ts msg hw
      have hts (k) : ∀ τ ∈ taking k ts, p.image τ ≠ none := fun τ hτ => (of_decide_eq_true (Option.filter_eq_some_iff.1 hw).2).2.2 τ (by
        unfold taking at hτ; split_ifs at hτ; exacts [hτ, List.mem_of_mem_take hτ])
      refine Gives.bind ((onePhase_rule (key := key) (u := u) b hG ok hn hk ho i hS hd _ _ a _ (hts _) fun j hj => (rest j hj).free hf).mono fun y m₂ z₂ h => ?_)
      rcases h with bad | ⟨le, h, idle⟩
      · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
      split_ifs with e
      · exact Gives.pure (.inr ⟨le, h⟩)
      all_goals exact Gives.bind ((gives_oracles _).mono fun s m₃ z₃ ⟨e', hf'⟩ => e' ▸ (ih fun j hj =>
        (idle (Option.not_isSome_iff_eq_none.1 e) j hj).free hf').mono fun y m' z' h => h.imp_right fun h => ⟨le.trans h.1, h.2⟩)
    · exact Gives.pure (.inr ⟨.refl _, nofun⟩)

theorem batch_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {S : List (Party G)} {key : KeyInfo} {K : Size}
    (ok : (Task.batch S.toFinset key K).Ok) (hz : Reached g z) (i : Party G) (hi : K.slots ≠ 0 → i ∈ (Task.batch S.toFinset key K).holders)
    (n : ℕ) (u : ℕ → Vals) (M : Memory G) :
    Gives (strict G g) (batch S i key K n M) m z fun y m' z' => Bad g key u z' ∨
      m.Le m' ∧ ∀ x ∈ y.1.1, x.HoldsIn (Task.batch S.toFinset key K).afterCommit S.toFinset m' := by
  have primed {t₀ : Task G} {o : Party G → OutputShares} {d' : Transcript G} {c' : Party G → ℕ} {p : ReadyBatch} {m₂ : CoordRuns G} {z₂ : St (later G g)}
      (e : d'.task = t₀) (rest : ∀ j ∈ t₀.parties \ G.corrupt, Rests (fun j => PostCommit.points o d' j (.done (some p))) d' j (c' j) (some p) m₂ z₂.2.1 ∨
        (j ∈ t₀.signers ∧ ∃ o₀, Rests o₀ d' j (c' j) none m₂ z₂.2.1)) :
      ∀ j ∈ t₀.parties \ G.corrupt, Primed (fun j => PostCommit.points o d' j (.done (some p))) d' j (c' j) p m₂ z₂.2.1 :=
    fun j hj => (rest j hj).imp id fun ⟨k, h⟩ => ⟨by rw [e]; exact k, h⟩
  have lined {t₀ : Task G} {o : Party G → OutputShares} {d' : Transcript G} {p : ReadyBatch} (ho : Lined t₀ o) :
      Lined t₀ fun j => Function.update (PostCommit.points o d' j (.done (some p))) .part 0 := by
    simpa only [PostCommit.points, Function.update_idem] using ho.part
  by_cases hk : K.slots = 0
  swap
  ·
    have hk' : (Task.batch S.toFinset key K).slots ≠ 0 := hk
    have okA := ok.after hG
    have hS : (Task.batch S.toFinset key K).afterCommit.parties ⊆ (Task.batch S.toFinset key K).parties := by
      rw [Task.after_old]; exact Task.holders_subset _
    rw [batch_eq]
    refine Gives.bind (((earlyAll G _ (strict G g) _ m z hG hρ ⟨ok, _, _, _, rfl⟩ (glob hG hρ hz).sane key i hi).and
      (Name.early_misfit _ key _ {} {} 0 m z)).both reached_steady hz fun y m₁ z₁ h₁ ⟨⟨le, h⟩, mis⟩ => ?_)
    rcases y with y | ⟨κ, h', c⟩
    · refine Gives.pure (.inr ⟨le, fun x hx => ?_⟩)
      cases hx
      have e := mis y rfl
      simp only [Finding.HoldsIn, e, Option.isSome_none, Bool.false_eq_true, if_false, Task.after_home]
      exact h
    simp only [batchTail, if_neg hk']
    obtain ⟨o, d, hd, door⟩ := Name.door_load_packed hG hρ rfl ok hk' h₁ h.1 (hi hk) h.2 u
    have hn : (Task.batch S.toFinset key K).afterCommit.receivers = ∅ := by rw [Task.after_new]; rfl
    have hkp : ((Task.batch S.toFinset key K).afterCommit.among (Task.batch S.toFinset key K).afterCommit.signers).parties =
        (Task.batch S.toFinset key K).afterCommit.signers := by
      obtain ⟨K', e, -⟩ := Task.after_batch (t := Task.batch S.toFinset key K) rfl; rw [e]; rfl
    refine Gives.bind ((seen_rule (late_rule hG okA hS some (openMaskedKey _ i key _ κ.revealed) door hd (stocked_some _)
      (fun ho => alike_load hG okA hn ho i key _ κ.revealed) (.inr (loading_flies ..)) nofun)).mono fun y m₂ z₂ h₂ => ?_)
    rcases h₂ with bad | ⟨le', h₂⟩
    · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
    rcases y with y | ⟨_ | p, c', l⟩
    · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
    · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
    · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
      exact (phases_rule _ hG okA hn hkp (lined h₂.1) i hS (hd'.trans hd) n
        (primed (hd'.trans hd) rest)).mono fun y m' z' h => h.imp_right fun h => ⟨(le.trans le').trans h.1, h.2⟩
  have ha : (Task.batch S.toFinset key K).afterCommit = .batch S.toFinset key K := Task.after_plain hk
  have hk' : (Task.batch S.toFinset key K).slots = 0 := hk
  rw [batch_eq]
  refine Gives.bind ((earlyAll G _ (strict G g) _ m z hG hρ ⟨ok, _, _, _, rfl⟩ (glob hG hρ hz).sane key i (absurd hk)).both reached_steady hz
    fun y m₁ z₁ h₁ ⟨le, h⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure (.inr ⟨le, fun x hx => by cases hx; rw [ha]; exact h.holdsIn⟩)
  simp only [batchTail, ha, if_pos hk']
  obtain ⟨o, d, hd, door⟩ := door_load hG hρ rfl ok hk' h₁ h.1 h.2 u
  refine Gives.bind ((seen_rule (late_rule hG ok (Subset.refl _) some (openMaskedKey _ i key _ κ.revealed) door hd (stocked_some _)
    (fun ho => alike_load hG ok rfl ho i key _ κ.revealed) (.inr (loading_flies ..)) nofun)).mono fun y m₂ z₂ h₂ => ?_)
  rcases h₂ with bad | ⟨le', h₂⟩
  · exact Gives.steady (bad_steady key u) bad fun _ _ _ h => .inl h
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure (.inr ⟨le.trans le', fun x hx => by cases hx; exact h₂⟩)
  · exact Gives.pure (.inr ⟨le.trans le', nofun⟩)
  · obtain ⟨d', hd', rest⟩ := h₂.2.2 p rfl
    exact (phases_rule _ hG ok rfl rfl (lined h₂.1) i (Subset.refl _) (hd'.trans hd) n
      (primed (hd'.trans hd) rest)).mono fun y m' z' h => h.imp_right fun h => ⟨(le.trans le').trans h.1, h.2⟩
variable {p : Selector G}
theorem life_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (key : KeyInfo) {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (u : ℕ → MoulinMajority.Vals)
    (n : ℕ) (hz : Reached g z) (hp : p.Inv key.committee G.corrupt) (M : Memory G) :
    Gives (strict G g) (lifetime key k n p M) m z fun y m' z' => Bad g key u z' ∨ m.Le m' ∧ Lived key.committee p y.1.2 y.1.1 ∧
      ∀ x ∈ y.1.2, (∀ i ∈ x.1, i ∈ G.members key.committee) ∧ x.2.Sound key.committee G.corrupt (G.corrupt ∪ m'.missed) x.1 := by
  have hC : #(G.corrupt ∩ G.members key.committee) ≤ G.f key.committee := by rw [inter_comm]; exact (hG.2 _).2.1
  induction n generalizing p z m M with
  | zero => exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)
  | succ n ih =>
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ := reached_steady.free hf hz
    split
    · rename_i p₁ i W e
      have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
      have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
      obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p a.search hp
      have pk := picked _ e2
      obtain ⟨hA, hnd, -, hon⟩ := Bound.pick_prefix e2
      have hsize := pick_size hp e2
      have hndW : (i :: W).Nodup := hnd.sublist hA.sublist
      have fits := Bound.chosen_fits hG (ρ := key.committee) a.signers hndW (fun j hj => hon j (hA.subset hj)) (by
        rw [← List.toFinset_card_of_nodup hndW]; exact (le_max_left _ _).trans hsize)
      have ok : (Task.batch (i :: W).toFinset key ⟨if p₁.failed then 4 else k, 0, 0, chosenSigners key.committee (i :: W) a.signers⟩).Ok :=
        ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨hsize, fits.1, fits.2⟩, by
          dsimp only; split_ifs
          exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
      subst e1
      obtain ⟨okw, keep, -⟩ := Bound.widen_task hG e2 ok
      obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
      generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep hWS hSA ⊢
      rcases sw with ⟨S, k', w⟩
      dsimp only at okw keep hWS hSA ⊢
      have hi : k' ≠ 0 → i ∈ (Task.batch S.toFinset key
          ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w, chosenSigners key.committee (i :: W) a.signers⟩).holders :=
        fun _ => by rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
      refine Gives.bind ((batch_rule hG hρ okw h₁ i hi n u M).both reached_steady h₁ fun ⟨⟨y, b⟩, M'⟩ m₂ z₂ h₂ h => ?_)
      rcases h with h | ⟨le, h⟩
      · exact Gives.steady (bad_steady key u) h fun _ _ _ h => .inl h
      have inv' : (p.after key.committee a.search b).Inv key.committee G.corrupt := by cases b; exacts [inv, inv.failed false]
      have pk' : Picked key.committee (p.after key.committee a.search b) (i :: W) := by cases b <;> exact pk
      rcases y with _ | y
      · refine Gives.bind ((ih (p := p.after key.committee a.search b) h₂ inv' _).mono fun r m₃ z₃ h₃ => Gives.pure ?_)
        exact h₃.imp_right fun h₃ => ⟨le.trans h₃.1, .well _ b h₃.2.1, h₃.2.2⟩
      · have hy : y.Sound key.committee G.corrupt (G.corrupt ∪ m₂.missed) (if y.misfit.isSome then i :: W else S) := by
          have h' := h y rfl
          unfold Finding.HoldsIn at h'
          rw [Task.after_home] at h'
          by_cases hm : y.misfit.isSome
          · rw [if_pos hm] at h' ⊢
            exact h'.congr (by rw [list_toFinset, Task.after_old, keep])
          · rw [if_neg hm] at h' ⊢
            exact h'.congr (sort_toFinset _ _)
        have inv'' : ((p.after key.committee a.search b).note key.committee (i :: W) y).Inv key.committee G.corrupt := by
          have hm : y.misfit.isSome → (if y.misfit.isSome then i :: W else S) = i :: W := fun e => if_pos e
          rw [note_set key.committee _ _ hm]
          have lo : i :: W <+: (if y.misfit.isSome then i :: W else S) := by split_ifs; exacts [List.prefix_refl _, hWS]
          have hi' : (if y.misfit.isSome then i :: W else S) <+: (p.pick key.committee a.search).1.allowed := by
            split_ifs; exacts [hA, hSA]
          have pkS := (drawn_of e2 lo hi' hm).picked hp
          have pkS' : Picked key.committee (p.after key.committee a.search b) (if y.misfit.isSome then i :: W else S) := by
            cases b <;> exact pkS
          exact noteInv G _ _ _ _ _ _ hG hC inv' pkS' hy
        refine Gives.bind ((ih (p := (p.after key.committee a.search b).note key.committee (i :: W) y) h₂ inv'' _).mono
          fun r m₃ z₃ h₃ => Gives.pure ?_)
        refine h₃.imp_right fun h₃ => ⟨le.trans h₃.1, ?_, fun x hx => ?_⟩
        · have lv := Lived.fails (ρ := key.committee) a.search b e2 h₃.2.1
          rwa [hw] at lv
        rcases List.mem_cons.1 hx with rfl | hx
        · refine ⟨fun j hj => ?_, hy.grow (union_subset_union_right h₃.1.2.2)⟩
          dsimp only at hj
          split_ifs at hj
          · exact (pk.2.1 j hj).1
          · exact hon j (hSA.subset hj)
        · exact h₃.2.2 x hx
    · exact Gives.pure (.inr ⟨.refl m, .stop p, nofun⟩)


abbrev endsOf (B : Cheaters G) (n L : ℕ) (g : Oracles) : Set ((RunSummary G × Memory G) × St (later G g)) :=
  (lawWith (step Task.plan (strict G g)) (beside B n L ()) (.empty, GameState.init.2, false)).support
theorem odds_le (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (ok : G.Ok) (B : Cheaters G) (n L : ℕ)
    (bad : RunSummary G → Prop) (h : ∀ g, ∀ r ∈ endsOf B n L g, r.2.2.2 = false → ¬ r.2.2.1.BrokenAt g →
      (∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports) → ¬ bad r.1.1) : odds B n L bad ≤ 2 * (G.maxRuns / 2 ^ 329) + G.maxKeys / 2 ^ 146 := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set last : RunSummary G × Memory G → State G → X Bool := fun y s => pure (decide (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.reports)) with hlast
  set A' : Adversary G Unit := fun _ => (fun _ => ()) <$> beside B n L () with hA'
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play (beside B n L)) true ≤
      0 * fixed g (pure false : X Bool) true + fixed g ((game inconsistent).play A') true + d := by
    obtain ⟨hU, he⟩ := ends G _ g last (beside B n L) ok fun _ _ _ => rfl
    let pay : Pay (later G g) (RunSummary G × Memory G) := fun y s =>
      if s.2 then 0 else if (bad y.1 ∧ ∃ j, (j, y.1.1) ∈ s.1.reports) ∧ ¬ s.1.BrokenAt g then 1 else 0
    have hp : (later G g).Ok pay := ⟨fun y s => by dsimp only [pay]; split_ifs <;> simp,
      ⟨hU.lost.1, fun y s e => if_pos e, hU.lost.2.2⟩, hU.kin⟩
    have zero : worth Task.plan (strict G g) pay (beside B n L ()) (GameState.init.2, false) = 0 := by
      refine le_antisymm ((avg_le_avg (F' := fun _ => 0) fun r hr => le_of_eq ?_).trans (by simp [avg])) zero_le
      dsimp only [pay]
      split_ifs with h1 h2
      · rfl
      · exact absurd h2.1.1 (h g r hr (by simpa using h1) h2.2 h2.1.2)
      · rfl
    have stop := stops G _ Task.plan (later G g) pay (beside B n L ()) (GameState.init.2, false) ok (planned G ok) hp World.ideal
    rw [he, (ends G _ g inconsistent A' ok (broken_outer G)).2, zero_mul, zero_add]
    refine le_trans ?_ (add_le_add le_rfl (stop.trans (le_of_eq ((congrArg (· + d) zero).trans (zero_add d)))))
    simp only [worth, Hop.val, hA', lawWith_map, avg_map]
    rw [← avg_add']
    refine avg_le_avg fun r _ => ?_
    simp only [paid, pay, fixed_broken, hlast, fixed_pure, PMF.pure_apply]
    by_cases l : r.2.2.2 <;> by_cases a : r.2.2.1.BrokenAt g <;> by_cases b : bad r.1.1 ∧ ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports <;>
      simp [l, a, b]
  have l := lazy_le Ora.law _ _ _ _ d fix
  have w := whole G A' ok
  rw [chance_eq] at w
  rw [zero_mul, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, dt⟩) l
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) dt, hd, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at this
  rw [odds, chance_eq]
  refine this.trans ((add_le_add w le_rfl).trans ?_)
  have nb0 : (0 : ℝ) ≤ G.maxRuns := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left half_le nb0
  have e : (G.maxRuns : ℝ) / 2 ^ 329 = G.maxRuns * (1 / 2 ^ 329) := by ring
  have p : (0 : ℝ) ≤ G.maxRuns * (1 / 2 ^ 329) := by positivity
  rw [e]; linarith

theorem beside_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (B : Cheaters G) (n L : ℕ) (g : Oracles) {r} (hr : r ∈ endsOf B n L g)
    (kept : r.2.2.2 = false) (whole : ¬ r.2.2.1.BrokenAt g) (told : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports) :
    (G.members r.1.1.1.committee).Nonempty ∧ Lived r.1.1.1.committee {} r.1.1.2.2.1 r.1.1.2.1 ∧
      ∀ x ∈ r.1.1.2.2.1, (∀ i ∈ x.1, i ∈ G.members r.1.1.1.committee) ∧ x.2.Sound r.1.1.1.committee G.corrupt (G.corrupt ∪ r.1.1.2.2.2) x.1 := by
  obtain ⟨j, hj⟩ := told
  obtain ⟨k, hk⟩ : ∃ k, ∀ x ∈ r.2.2.1.reports, x.2.keyNo = r.1.1.1.keyNo → r.2.2.1.Consistent (g (.a x.2.rho)) x.2 k :=
    by_contra fun e => whole ⟨_, e⟩
  obtain ⟨-, -, -, u, -, hu⟩ := hk _ hj rfl
  rw [endsOf, beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := L })) {}
      (.empty, GameState.init.2, false) fun y m' z' => Reached g z' ∧ (Bad g y.1 u z' ∨ Lived y.1.committee {} y.2.1.2 y.2.1.1 ∧
        ∀ x ∈ y.2.1.2, (∀ i ∈ x.1, i ∈ G.members y.1.committee) ∧ x.2.Sound y.1.committee G.corrupt (G.corrupt ∪ m'.missed) x.1) := by
    refine Gives.bind (Gives.hear fun a z hf => Gives.bind ?_)
    have hz := reached_steady.free hf start
    refine (life_rule (p := {}) hG hρ a.key ?_ u n hz
      ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ _).both reached_steady hz
      fun y m' z' h1 h2 => Gives.pure ⟨h1, h2.imp_right (·.2)⟩
    split_ifs with e
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      omega
    · omega
  obtain ⟨hz, h⟩ := Wp.sound B rule B.first y hy
  refine ⟨reached_reports hG hρ hz _ hj, h.resolve_left ?_⟩
  rintro (e | ⟨i, hi, x, hx, e⟩)
  · rw [kept] at e; cases e
  · exact e ((glob hG hρ hz).single i _ _ _ hx (hu.2 i hi))
theorem names_of (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (sure : SelectionSound) : NoHonestBlamed := fun G B n L ok =>
  odds_le stops ends whole planned ok B n L _ fun g ⟨⟨⟨key, p, l, missed⟩, M⟩, z⟩ hr kept good told => by
    obtain ⟨-, lived, h⟩ := beside_rule ok (planned G ok) B n L g hr kept good told
    obtain ⟨h1, h2⟩ := sure G key.committee G.corrupt _ p ok (by rw [inter_comm]; exact (ok.2 _).2.1)
      (lived.life .start fun x hx => (h x hx).2.grow (subset_univ _))
    rintro (⟨i, hi, e⟩ | ⟨e, he, d⟩ | ⟨y, hy, e⟩)
    exacts [e (h1 i hi), h2 e he d, e (h y hy).2]
theorem lasts_of (stops : CheckSound) (ends : MoulinHelped.Ends) (whole : Tight.KeyConsistent) (planned : Planned) (bounded : SelectionBound) : FailedSetsBounded := fun G B n L ok =>
  odds_le stops ends whole planned ok B n L _ fun g ⟨⟨⟨key, p, l, missed⟩, M⟩, z⟩ hr kept good told => by
    obtain ⟨ne, lived, h⟩ := beside_rule ok (planned G ok) B n L g hr kept good told
    rintro ⟨few, bad⟩
    have big : G.minBatch key.committee ≤ #(G.members key.committee) := ((ok.2 key.committee).2.2.resolve_left ne.ne_empty).2.1
    obtain ⟨-, h1, h2⟩ := bounded G key.committee (G.corrupt ∩ G.members key.committee) ((G.corrupt ∪ missed) ∩ G.members key.committee) _ p ok ne
      (inter_subset_inter subset_union_left (Subset.refl _)) inter_subset_right (by rw [inter_comm]; exact (ok.2 _).2.1)
      (by omega) (lived.life .start fun x hx => (h x hx).2.on (h x hx).1)
    rcases bad with e | ⟨z, e⟩
    · rw [zero_add] at h2; exact absurd h2 (not_le.2 e)
    · have := h1 z; rw [e] at this; cases this
theorem noHonestBlamed : NoHonestBlamed := names_of (stops keeps shifts) ends Tight.kw2_holds planned sure
theorem failedSetsBounded : FailedSetsBounded := lasts_of (stops keeps shifts) ends Tight.kw2_holds planned bounded
end MoulinHelped.Fallback
