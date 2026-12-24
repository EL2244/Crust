import MoulinHelped.Live.Hints.Proof.CompletesMost
import MoulinHelped.Live.Proof.Link.Lifetime
import MoulinHelped.Live.Proof.Void.Top
/-! # Void batches are rarer when most batches have eight attempts or more

A batch has four attempts only after a batch that ended by chance. -/
open MoulinMajority
open Common.Hop Shared.Gauss MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Live.Hints
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Find
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {α : Type} {g : Oracles} {D : Driver G} {m : CoordRuns G} {z : St (later G g)} {s : FaithfulState G}
  {t : Task G} {i : Party G} {key : KeyInfo} {u : ℕ → Vals} {msg : Bytes}

theorem twin (hz : MoulinHelped.Reached g z) : ∃ z', Find.Reaches g (Start G g) z' ∧ Correct.drop z' = Correct.drop z := by
  induction hz with
  | refl => exact ⟨_, .refl, rfl⟩
  | @tail z₁ z₂ _ st ih =>
    obtain ⟨x, -, y, hy⟩ := st
    obtain ⟨z₀, r₀, e₀⟩ := ih
    have h : (y, Correct.drop z₂) ∈ ((step Task.plan (strict G g) x z₁).map fun r => (r.1, Correct.drop r.2)).support :=
      (PMF.mem_support_map_iff ..).2 ⟨_, hy, rfl⟩
    rw [Correct.strict_drop, ← e₀, ← real_drop] at h
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨r.2, r₀.tail ⟨x, r.1, hr⟩, (Prod.mk.inj e).2⟩
theorem val_twin {z' : St (later G g)} (e : Correct.drop z' = Correct.drop z) (F : α → World G → ℝ≥0∞) (P : Prog (Move G) Move.Reply α) :
    Hop.val (step Task.plan (strict G g)) (fun a t => F a t.1) P z = Hop.val (step Task.plan (realMode G g)) (fun a t => F a t.1) P z' := by
  have a := Correct.val_proj (fun x w => fixed g (host (mode realHooks fun _ _ _ => pure 0) x w)) _ (fun a (t : GameState G) => F a t.1) Correct.drop Correct.strict_drop P z
  have b := Correct.val_proj (fun x w => fixed g (host (mode realHooks fun _ _ _ => pure 0) x w)) _ (fun a (t : GameState G) => F a t.1) Correct.drop real_drop P z'
  rw [e] at b
  exact a.trans b.symm
theorem listed_strict (hG : G.Ok) {p : Prog (Move G) Move.Reply α} (hp : Law.Calls opensBatch p 0) (h : Listed m z.1) :
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) p z).support, Listed m r.2.1 := by
  induction p generalizing z with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) h r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hx : opensBatch x = false := by simpa using hp.1
    exact ih y.1 (by simpa [hx] using hp.2 y.1) (listed_move h (moves_of hG (planned G hG) hy) (List.Subset.refl _) (by simp [hx])) r hr
theorem beside_bind {β : Type} (B : MoulinHelped.Cheaters G) (μ : Mode G (Laws (later G g))) (p : Coordinator G α) (f : α → Coordinator G β) (b : B.σ) (F) :
    Hop.val (step Task.plan μ) F (runsBeside B (p >>= f) m b) z =
      Hop.val (step Task.plan μ) (fun y t => Hop.val (step Task.plan μ) F (runsBeside B (f y.1.1) y.1.2 y.2) t) (runsBeside B p m b) z := by
  unfold runsBeside
  rw [StateT.run_bind, serve_bind', Tool.Hyb.val_bind]
theorem beside_map {β : Type} (B : MoulinHelped.Cheaters G) (μ : Mode G (Laws (later G g))) (p : Coordinator G α) (f : α → β) (b : B.σ) (F) :
    Hop.val (step Task.plan μ) F (runsBeside B (f <$> p) m b) z =
      Hop.val (step Task.plan μ) (fun y t => F ((f y.1.1, y.1.2), y.2) t) (runsBeside B p m b) z := by
  unfold runsBeside
  rw [StateT.run_map, serve_map', Tool.Hyb.val_map]
theorem beside_pure (B : MoulinHelped.Cheaters G) (μ : Mode G (Laws (later G g))) (a : α) (b : B.σ) (F) :
    Hop.val (step Task.plan μ) F (runsBeside B (pure a) m b) z = F ((a, m), b) z := Tool.Hyb.val_pure ..
def Clear (m : CoordRuns G) (w : World G) : Prop := Calm m w ∧ Listed m w
theorem Clear.not_void {s : State G} {w : World G} (h : Clear m w) : ¬ Void (w, s) := fun ⟨a, ha, h1, h2, h3, κ, hκ, h4⟩ =>
  let ⟨k, hk⟩ := List.mem_iff_getElem?.1 ha
  h.1.2.2 k (h.2 k a hk h1) a hk ⟨h1, h2, h3, κ, ((h.1.1.runs k a hk).kept κ).1 hκ, h4⟩
theorem batch_odds (hG : G.Ok) (N : ℕ) {S : List (Party G)} {K : Size} {n : ℕ} (hz : MoulinHelped.Reached g z) (h : Clear m z.1) (h0 : (batchTask S key K).slots = 0)
    (hi : i ∈ (batchTask S key K).holders) (hon : ∃ j ∈ S, j ∉ G.corrupt) :
    Hop.val (step Task.plan (strict G g)) (fun y t => mark1 (¬ Clear y.1.2 t.1) + tiny * mark1 (∃ f ∈ y.1.1.1.1, ¬ f.Nonempty))
      (runsBeside (faithful D N) (forgetCommands (Recording.batch S i key K n)) m s) z ≤ voidAt K.attempts + tiny * eps := by
  obtain ⟨z', r', e⟩ := twin hz
  have e₁ : z'.1 = z.1 := congrArg (fun x : GameState G => x.1) e
  have one : FindBatch := findBatch_of (earlyHit_of keeps planned midTied (hitFixed_of hitRid)
    (fixedRare_of (shiftBound_of keeps planned) planned shifts (Packed.shifts sizes)) (quietHit planned)) (earlyAudit_of keeps planned)
  have a := batch_void (faithful D N) hG (n := n) (b := s) r' (e₁ ▸ h.1) hi
  have b := one G g (faithful D N) S i key K n m s z' hG (few_plain h0) hi hon r' (e₁ ▸ h.1.2.1)
  have c := WpL.sound (g := g) (z := z') hG (faithful D N) (faithful_noBatch D N) (lists_closed.batch S i key K n (fun j _ =>
    ⟨LawfulFunctor.id_map (move (.start j _) : Coordinator G _) ▸ lists_visit (x := .start j _) (f := id),
      fun c r p => LawfulFunctor.id_map (move (.reply c r p) : Coordinator G _) ▸ lists_visit (x := .reply c r p) (f := id)⟩) m z'.1 (e₁ ▸ h.2)) s
  have all : Hop.val (step Task.plan (realMode G g)) (fun y t => mark1 (¬ Clear y.1.2 t.1) + tiny * mark1 (∃ f ∈ y.1.1.1, ¬ f.Nonempty))
      (runsBeside (faithful D N) (batch S i key K n) m s) z' ≤ voidAt K.attempts + tiny * eps := by
    rw [val_add']
    refine add_le_add (le_trans (val_mono_supp g _ _ _ _ fun r hr => ?_) a) (le_trans (le_of_eq (Correct.avg_mul_left' ..)) (mul_le_mul_right ?_ _))
    · by_cases q : Calm r.1.1.2 r.2.1
      · rw [mark1_neg (not_not.2 ⟨q, c r hr⟩)]; exact zero_le
      · rw [if_pos q]; exact mark1_le _
    · unfold hubChance at b
      convert b
      all_goals rfl
  rw [← drop_batch] at all
  replace all := (beside_map ..).symm.trans_le all
  exact (val_twin e (fun (y : (((Option (Finding G) × Bool) × List (SessionRecord G)) × CoordRuns G) × FaithfulState G) w =>
    mark1 (¬ Clear y.1.2 w) + tiny * mark1 (∃ f ∈ y.1.1.1.1, ¬ f.Nonempty)) _).trans_le all
theorem waves_signed (hs : D.signed = true) (br S c) (n : ℕ) : ∀ p signed m (z : St (later G g)) s,
    GivesF g D (forgetCommands (Recording.sessions t br i S c n p signed)) m z s fun y _ _ _ => signed = true ∨ y.2 ≠ [] → y.1.2 = true := by
  induction n with
  | zero => exact fun _ _ _ _ _ => GivesF.pure fun h => h.resolve_right (by simp)
  | succ n ih =>
    intro p signed m z s
    rw [dropWaves_succ]
    refine GivesF.bind (anyF fun a _ _ _ => ?_)
    rcases a.request.filter _ with _ | y
    · exact GivesF.pure fun h => h.resolve_right (by simp)
    refine GivesF.bind (anyF fun r _ _ _ => ?_)
    rcases r with f | r
    · exact GivesF.pure fun h => h.resolve_right (by simp)
    exact GivesF.bind (GivesF.hear fun _ _ _ => GivesF.bind ((ih _ _ _ _ _).mono fun q _ _ _ h => GivesF.pure fun _ => h (.inl (by simp [Driver.act, hs]))))
theorem batch_signed (hs : D.signed = true) (S : List (Party G)) (K n) :
    GivesF g D (forgetCommands (Recording.batch S i key K n)) m z s fun y _ _ _ => y.2 ≠ [] → y.1.2 = true := by
  rw [Recording.batch, drop_bind]
  refine GivesF.bind (anyF fun y _ _ _ => ?_)
  rcases y with y | ⟨κ, h, c⟩
  · exact GivesF.pure (by simp)
  dsimp only
  rw [drop_bind]
  refine GivesF.bind (anyF fun y _ _ _ => ?_)
  rcases y with y | ⟨_ | p, c, l⟩
  · exact GivesF.pure (by simp)
  · exact GivesF.pure (by simp)
  · exact (waves_signed hs _ _ _ _ _ _ _ _ _).mono fun _ _ _ _ h e => h (.inr e)
theorem sound_beside (N : ℕ) {p : Coordinator G α} {Q} (h : GivesF g D p m z s Q) (hs : s.phase ≠ .first) :
    ∀ r ∈ (lawWith (step Task.plan (strict G g)) (runsBeside (faithful D N) p m s) z).support, Q r.1.1.1 r.1.1.2 r.2 r.1.2 := by
  refine WpF.sound (fun _ _ => rfl) (fun x s hs => if_neg fun e => hs ?_) h hs
  rcases e' : s.phase <;> simp [e'] at e ⊢
/-- The chance of a void batch, for each batch. -/
abbrev rate : ℝ≥0∞ := .ofReal (1 / 2 ^ 62) + tiny * eps
theorem life_few (hD : AllAt D msg) (hs : D.signed = true) (big : 8 ≤ D.size) (hG : G.Ok) (N' : ℕ) {runs N L} (room : Room G key.committee runs N)
    (choice : Choice G key.committee L) (ne : (G.members key.committee).Nonempty) (n : ℕ) : ∀ {p : Selector G} {m z} {s : FaithfulState G} (b : ℕ), b + n = N →
    MoulinHelped.Reached g z → Held g key u z → Fresh L p → p.Inv key.committee G.corrupt → s.phase = .pick → s.key = key → s.plan = p → s.left = n + 1 → m.missed ⊆ G.corrupt →
    z.1.runs.length ≤ (runs + b) * #(G.members key.committee) → cnt 1 z.1 ≤ b → z.2.1.attemptsSpent ≤ 32 * b → Clear m z.1 →
    Hop.val (step Task.plan (strict G g)) (fun _ t => mark1 (¬ Bad g key u t ∧ Void (t.1, t.2.1)))
      (runsBeside (faithful D N') (forgetCommands (firstBatches key D.size n p)) m s) z ≤ n * rate + if p.failed then tiny else 0 := by
  have hρ := planned G hG
  have hk := size_ok D
  obtain ⟨three, le, -⟩ := (hG.2 key.committee).2.2.resolve_left ne.ne_empty
  obtain ⟨i, W, eW⟩ : ∃ i W, ((G.members key.committee \ L).sort (· ≤ ·)).take (G.minBatch key.committee) = i :: W :=
    List.exists_cons_of_ne_nil (by
      have := le_card_sdiff L (G.members key.committee); have := choice.few
      have : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right ..
      rw [← List.length_pos_iff, List.length_take, length_sort]; omega)
  induction n with
  | zero =>
    intro p m z s _ _ _ _ _ _ _ _ _ _ _ _ _ _ clear
    exact ((beside_pure _ _ _ _ _).trans (mark1_neg fun h => clear.not_void h.2)).trans_le zero_le
  | succ n ih =>
    intro p m z s b hb hz held fr hp ph sk sp sl calm c₁ c₂ c₃ clear
    rw [firstBatches, drop_bind, drop_hearS]
    refine (beside_bind ..).trans_le <| avg_le_of _ _ _ fun ⟨⟨⟨a, m₁⟩, s₁⟩, z₁⟩ hr => ?_
    obtain ⟨w, hw, ea, em, ez⟩ := sound_beside N' (GivesF.hear (Q := fun a m' z' s' => ∃ w, Says g D s {} w s' ∧ a = D.act w s'.T s.key s.pool (s'.sum {} w) ∧ m' = m ∧ z' = z)
      fun w _ h => ⟨w, h, rfl, rfl, rfl⟩) (by rw [ph]; nofun) _ hr
    dsimp only at hw ea em ez
    subst ea em ez
    have e := fr.pick choice.few D.search
    rw [eW] at e
    set p₁ : Selector G := { p with matched := D.search.pairs ∅ [], allowed := (G.members key.committee \ L).sort (· ≤ ·) }
    have wd : p₁.widen key.committee (i :: W) = (i :: W, 0, 0) := if_pos (choice.plain.imp_right fun h => by simp only [p₁, length_sort]; omega)
    simp only [Says, FaithfulState.step, ph, sk, sp, e, wd] at hw
    obtain ⟨-, e₁⟩ := Prod.mk.inj (says_pure hw)
    simp only [Driver.act, e, wd, drop_bind]
    refine (beside_bind ..).trans_le ?_
    have e2 : (p.pick key.committee D.search).2 = some (i :: W) := congrArg Prod.snd e
    obtain ⟨inv, picked, -⟩ := pickInv G key.committee G.corrupt p D.search hp
    rw [e] at inv
    have pk := picked _ e2
    obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch (i :: W).toFinset key ⟨if p₁.failed then 4 else D.size, 0, 0, chosenSigners key.committee (i :: W) ∅⟩ := ⟨_, rfl⟩
    have fits := Packed.Bound.chosen_fits hG (ρ := key.committee) ∅ pk.1 (fun j hj => (pk.2.1 j hj).1) (by
      rw [← List.toFinset_card_of_nodup pk.1]; exact (le_max_left _ _).trans (pick_size hp e2))
    have ok : t.Ok := ht ▸ ⟨fun j hj => (pk.2.1 j (List.mem_toFinset.1 hj)).1, ⟨i, by simp [Task.parties]⟩, ⟨pick_size hp e2, fits.1, fits.2⟩, by
      dsimp only; split_ifs
      exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
    have sub : t.parties ⊆ G.members key.committee := by have := ok.1; rwa [show t.committee = key.committee by rw [ht]; rfl] at this
    have card := card_le_card sub
    have mul : (runs + b) * #(G.members key.committee) + #(G.members key.committee) = (runs + (b + 1)) * #(G.members key.committee) := by ring
    have top : (runs + (b + 1)) * #(G.members key.committee) ≤ G.maxRuns := (Nat.mul_le_mul_right _ (by omega)).trans room.runCap
    have path := sound_beside N' (((batch_most (s₀ := s₁) (u := u) (m := m₁) (n := n) (i := i) earlyRule loadDoor loadAlike signAlike hD hG hρ ht (by rw [ht]; rfl)
      (disjoint_left.2 fun j hj => choice.honestFirst j (by rw [eW]; rw [ht] at hj; exact List.mem_toFinset.1 hj))
      ⟨ok, by omega, by rw [ht]; exact c₂.trans_lt (show b < G.maxBatches by have := room.batchCap; omega), fun j hj => by
        have := held.1 j (sdiff_subset_sdiff sub (Subset.refl _) hj)
        rw [ht] at hj ⊢
        simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map, List.find?_isSome]
        exact ⟨_, this, by simp⟩⟩ hz (by rw [ht]; simp [Task.parties])
      (by rw [e₁]) (by rw [e₁, ht]) (by rw [e₁]) (by rw [e₁]; simp [sl]) (by rw [e₁]) (by have := room.attemptCap; omega) calm).and (batch_signed hs _ _ _)).both
      (I := fun z => MoulinHelped.Reached g z ∧ Held g key u z) (fun x z h r hr => ⟨reached_steady x z h.1 r hr, held_steady _ _ x z h.2 r hr⟩) ⟨hz, held⟩
      fun _ _ _ _ h h' => And.intro h h') (by rw [e₁]; nofun)
    have odds := batch_odds (D := D) (s := s₁) (n := n + 1) (key := key) (K := ⟨if p₁.failed then 4 else D.size, 0, 0, chosenSigners key.committee (i :: W) ∅⟩) hG N' hz clear rfl
      (show i ∈ (batchTask (i :: W) key _).holders by simp [Task.holders, Task.parties])
      ⟨i, List.mem_cons_self, choice.honestFirst i (by rw [eW]; exact List.mem_cons_self)⟩
    have size : voidAt (if p₁.failed then 4 else D.size) ≤ .ofReal (1 / 2 ^ 62) + if p.failed then tiny else 0 := by
      show voidAt (if p.failed then 4 else D.size) ≤ _
      split_ifs
      · exact le_add_left (voidAt_le _)
      · rw [voidAt, if_pos big, add_zero]
    refine le_trans (avg_mono_supp' _ fun ⟨⟨⟨⟨⟨y, b'⟩, ws⟩, m₂⟩, s₂⟩, z₂⟩ hr₂ => ?_) (le_trans (le_of_eq ((Tool.Hyb.avg_add _ _ fun _ => n * rate).trans
      (congrArg _ (Tool.Hyb.avg_const _ _)))) ((add_le_add (odds.trans (add_le_add size le_rfl)) le_rfl).trans_eq (by push_cast; ring)))
    obtain ⟨h₂, h, sg⟩ := path _ hr₂
    dsimp only at h₂ h sg ⊢
    refine (beside_bind ..).trans_le ?_
    refine le_trans (b := Hop.val (step Task.plan (strict G g)) (fun _ t => mark1 (¬ Bad g key u t ∧ Void (t.1, t.2.1))) (runsBeside (faithful D N')
      (forgetCommands (firstBatches key D.size n (y.elim (if b' then { p₁ with failed := false } else p₁) (Selector.note key.committee
        (if b' then { p₁ with failed := false } else p₁) (i :: W))))) m₂ s₂) z₂) (avg_mono_supp' _ fun r _ => (beside_pure ..).le) ?_
    by_cases cl : Clear m₂ z₂.1
    swap
    · rw [mark1_pos cl]
      exact le_add_right (le_add_right (Tool.Hyb.val_le_one _ _ (fun _ _ => mark1_le _) _ _))
    rcases h with (bad | void) | ⟨⟨eb, o1, o2, o3, -, o5, -⟩ | ⟨⟨b'', eb, o1, o2, o3, -, o5, -⟩, w₁, ew, -⟩, calm₂, l₁, l₂, l₃, l₄⟩
    · refine (avg_le_of _ _ 0 fun r hr => (mark1_neg fun h => h.1 ?_).le).trans zero_le
      exact (bad_steady key u).free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
        rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) _) r hr) bad
    · exact absurd void.2 cl.not_void
    · cases eb
      subst e₁
      have nt := note_empty (L := L) (p := p₁) ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩ key.committee (i :: W)
      refine (ih (b + 1) (by omega) h₂.1 h₂.2 ?_ ?_ o1 o2 o5 (o3.trans (by simp [sl])) calm₂ (by omega) (by omega) (by omega) cl).trans ?_
      · show Fresh L (p₁.note key.committee (i :: W) {})
        rw [nt]; exact ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩
      · show (p₁.note key.committee (i :: W) {}).Inv _ _
        rw [nt]; exact inv.failed true
      · rw [mark1_pos (P := ∃ f ∈ some ({} : Finding G), ¬ f.Nonempty) ⟨_, rfl, by simp [Finding.Nonempty]⟩, mul_one, add_comm]
        exact add_le_add (le_add_left (by split_ifs <;> simp)) le_rfl
    cases eb
    cases ew
    cases sg (by simp)
    subst e₁
    exact (ih (p := { p₁ with failed := false }) (b + 1) (by omega) h₂.1 h₂.2 ⟨fr.named, fr.queue, fr.suspects, fr.pairs, fr.wide, fr.stuck⟩ (inv.failed false) o1 o2 o5 (o3.trans (by simp [sl]))
      calm₂ (by omega) (by omega) (by omega) cl).trans (le_add_left (add_zero _).le)
theorem network_few (hD : AllAt D msg) (hs : D.signed = true) (big : 8 ≤ D.size) (hG : G.Ok) {n} (room : Room G D.committee D.runs n) (choice : Choice G D.committee D.late) :
    avg (lawWith (step Task.plan (strict G g)) (network D n ()) (.empty, GameState.init.2, false))
      (fun r => mark1 (r.2.2.2 = false ∧ r.1.1.1.committee = D.committee ∧ Void (r.2.1, r.2.2.1))) ≤ n * rate := by
  have hρ := planned G hG
  rw [network, Cheaters.withRecords]
  erw [lawWith_bind]
  refine (avg_bind ..).trans_le (le_trans (avg_le_avg (F' := fun y => mark1 (y.2.2.2 = false ∧ y.1.1.1.committee = D.committee ∧ Void (y.2.1, y.2.2.1)))
    fun y _ => avg_le_of _ _ _ fun r hr => ?_) ?_)
  · erw [lawWith_bind] at hr
    obtain ⟨y', hy', hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rw [tail_same _ _ _ hy']
  rw [besideT_drop, lawWith_map, Tool.Hyb.avg_map, drop_bind, drop_hearS]
  change avg (lawWith _ (Prog.serve _ (.ask (.inr ({}, {})) fun a => (forgetCommands (firstBatches a.key
    (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a) >>= fun l => pure (a.key, l))) {}) _) _) _ ≤ _
  rw [Prog.serve, lawWith_bind]
  refine (avg_bind ..).trans_le (avg_le_of _ _ _ fun x hx => ?_)
  have start : MoulinHelped.Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have hz := reached_law _ start x hx
  have li : Listed {} x.2.1 := listed_strict hG (faithful_noBatch D (n + 1) _ _) (fun _ _ h => by simp [World.empty] at h) x hx
  dsimp only [faithful] at hx
  rw [if_pos ⟨rfl, rfl, rfl⟩, lawWith_map] at hx
  obtain ⟨⟨s, z⟩, hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have first : z.2.2 = true ∨ s.key.committee ≠ D.committee ∨ Keyed g D s.key z s ∧ (G.members D.committee).Nonempty ∧
      Grew (D.runs * #(G.members D.committee)) (.empty, GameState.init.2, false) z := by
    rcases e : ((G.members D.committee).sort (· ≤ ·)).head? with _ | i <;> rw [e] at hs'
    · cases (PMF.mem_support_pure_iff ..).1 hs'; exact .inr (.inl (Nat.succ_ne_self _))
    · have hi := (mem_sort _).1 (List.mem_of_mem_head? e)
      exact (keyed_rule earlyRule keyDoor keyAlike hG hρ hi _ start _ hs').imp_right (Or.imp_right fun h => ⟨h, ⟨i, hi⟩, keyed_counts hG hρ i _ _ hs'⟩)
  rw [drop_bind]
  refine le_trans (le_of_eq (beside_bind (faithful D (n + 1)) (strict G g) (forgetCommands (firstBatches s.key D.size n { queue := D.late.sort (· ≤ ·) }))
    (fun l => pure (s.key, l)) (m := {}) { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }
    fun y t => mark1 (t.2.2 = false ∧ y.1.1.1.committee = D.committee ∧ Void (t.1, t.2.1)))) ?_
  rcases first with lost | ne | ⟨⟨hk, u, held, sh⟩, ne, c₁, c₂, c₃⟩
  · exact (avg_le_of _ _ 0 fun r hr => ((beside_pure ..).trans (mark1_neg fun h => by rw [lost_law _ lost r hr] at h; cases h.1)).le).trans zero_le
  · exact (avg_le_of _ _ 0 fun r hr => ((beside_pure ..).trans (mark1_neg fun h => ne h.2.1)).le).trans zero_le
  rw [← hk] at room choice ne c₁
  refine le_trans (avg_mono_supp' _ fun r hr => (beside_pure ..).trans_le ?_) ((life_few (u := u) (p := { queue := D.late.sort (· ≤ ·) }) (m := {})
    (s := { s with phase := .pick, plan := { queue := D.late.sort (· ≤ ·) }, left := n + 1 }) hD hs big hG (n + 1) room choice ne n 0 (Nat.zero_add _) hz held
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨by simp, List.nodup_nil, by simp, List.nodup_nil, by simp, List.Pairwise.nil⟩ rfl rfl rfl rfl (empty_subset _)
    (by simpa [World.empty] using c₁) c₂ c₃.le ⟨⟨(glob hG hρ hz).sane, nofun, nofun⟩, li⟩).trans_eq (add_zero _))
  dsimp only
  by_cases h : r.2.2.2 = false ∧ s.key.committee = D.committee ∧ Void (r.2.1, r.2.2.1)
  swap; · rw [mark1_neg h]; exact zero_le
  have held' := (held_steady s.key u).free (free_of_calls (m := {}) (calls_none (fun x => decide_eq_false (by
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds])) _) r hr) held
  refine (mark1_le _).trans (mark1_pos ⟨?_, h.2.2⟩).ge
  rintro (e | ⟨i, hi, x, hx, e⟩)
  · rw [h.1] at e; cases e
  · exact e ((glob hG hρ (reached_law _ hz r hr)).single i _ _ _ hx (held'.1 i hi))
/-- With eight attempts or more in a batch, void batches cost n 2^-53 in all. -/
theorem completesFew : CompletesFew := by
  intro G ρ runs tries search msg late fast n εk hG room choice big D key
  have hρ := planned G hG
  set d : ℝ≥0∞ := G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have dt : d ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hd' : d.toReal ≤ checkError G := by
    rw [hd, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), checkError, div_eq_mul_one_div]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (half_le.trans (by norm_num)) (Nat.cast_nonneg _)) (by positivity)
  have small : rate ≤ .ofReal (1 / 2 ^ 53) := by
    have e : (2 : ℝ) ^ (-22.88 : ℝ) ≤ 0.6 / 2 ^ 22 := by
      refine le_of_pow_le_pow_left₀ (n := 25) (by norm_num) (by positivity) ?_
      rw [← Real.rpow_natCast (2 ^ (-22.88 : ℝ)), ← Real.rpow_mul zero_le_two, show (-22.88 * (25 : ℕ) : ℝ) = -(572 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
        Real.rpow_natCast]
      norm_num
    rw [rate, tiny, eps, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have size : 8 ≤ D.size := by
    rw [Driver.size, if_pos (show D.attempts ∈ _ from big)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at big
    show 8 ≤ tries
    omega
  have one := chance_le_add (E := fun o _ => ¬ Done ρ msg (n - empties o) o) (E₁ := fun (o : Output G) _ => o.1.1.committee ≠ D.committee)
    (E₂ := fun (_ : Output G) _ => False) (network D n) (network D n) (d := d + n * .ofReal (1 / 2 ^ 53))
    (ENNReal.add_ne_top.2 ⟨dt, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩) fun g => by
    refine le_trans ?_ (add_le_add le_self_add (add_le_add (Correct.lost_le (g := g) hG (network D n))
      ((network_few (g := g) (msg := msg) (fun _ => rfl) rfl size hG room choice).trans (mul_le_mul_right small _))))
    rw [Hop.val, ← avg_add', ← avg_add']
    refine avg_le_avg fun r hr => ?_
    by_cases l : r.2.2.2 = true
    · rw [if_pos l]; exact le_add_left (le_add_right (mark1_le _))
    by_cases k : r.1.1.1.committee = D.committee
    · rcases network_most hG hρ (msg := msg) (fun _ => rfl) room choice hr (by simpa using l) k with h | h
      · rw [mark1_neg (not_not.2 (show Done ρ msg (n - empties r.1) r.1 from h))]; exact zero_le
      · rw [mark1_pos (P := _ ∧ _) ⟨by simpa using l, k, h⟩]; exact le_add_left (le_add_left (mark1_le _))
    · rw [mark1_pos (k : _ ≠ _)]; exact le_add_right (mark1_le _)
  have k' : (Correct.watched fun (o : Output G) _ => pure (decide (o.1.1.committee ≠ D.committee))).chance (network D n) ≤ εk := key
  have z0 : (Correct.watched fun (_ : Output G) _ => pure (decide False)).chance (network D n) ≤ 0 := by
    have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
    exact (chance_le_of_fixed (fun (_ : Output G) _ => pure (decide False)) (network D n) 0 ENNReal.zero_ne_top fun g =>
      ((fixed_ind (fun _ _ => False) _).trans_le (avg_le_of _ _ _ fun _ _ => (mark1_neg id).le))).trans_eq ENNReal.toReal_zero
  rw [ENNReal.toReal_add dt (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top), ENNReal.toReal_mul (a := n), ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity), mul_one_div] at one
  change (Correct.watched fun o _ => pure (decide ¬ Done ρ msg (n - empties o) o)).chance (network D n) ≤ _
  linarith
end MoulinHelped.Live.Hints
