import ExactSeeds.Robust.Proof.Join.GuessLow
/-! # The first coin of a link is seldom hashed before it is drawn

Each entry of the chain is charged once, when the coin at its round and digest is drawn. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Function Common Setup
open RobustTools (Extra)
open SeedEngine.Setting (Adv sends)
open SlotBatch.Joined.Proof.Guess
open Miss (Upper up down core)
open scoped ENNReal

namespace Guess
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
/-- The entries of the chain at rounds and digests that have not been tested. -/
def waiting (T : J.Table) (S : Finset (ℕ × J.E.Dg)) : Set (ℕ × J.E.Dg × J.E.Str) :=
  {x | T (.chain x.1 x.2.1 x.2.2) ≠ none ∧ (x.1, x.2.1) ∉ S}
/-- The chance of a guess so far, and that which the waiting entries may add. -/
def weight (T : J.Table) (φ : Flags J) : ℝ≥0∞ := ind φ.guessed + (waiting T φ.tested).encard / Fintype.card J.E.K.Λ

theorem waiting_near {n : ℕ} {T T' : J.Table} (k : Near n T T') (S : Finset (ℕ × J.E.Dg)) :
    (waiting T' S).encard ≤ (waiting T S).encard + n := by
  obtain ⟨N, hN, e⟩ := k
  refine le_trans (Set.encard_le_encard (t := waiting T S ∪ N) fun x hx => ?_) ((Set.encard_union_le ..).trans (by gcongr))
  by_cases m : x ∈ N
  exacts [.inr m, .inl ⟨e x.1 x.2.1 x.2.2 m ▸ hx.1, hx.2⟩]
theorem weight_calm {n : ℕ} {d d' : J.Desk h × Flags J} (k : Calm n d d') :
    weight d'.1.table d'.2 ≤ weight d.1.table d.2 + n * (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
  unfold weight
  rw [k.1, k.2.1, add_assoc, ← div_eq_mul_inv, ← ENNReal.add_div]
  gcongr
  exact_mod_cast waiting_near k.2.2 _
theorem near_zero {T T' : J.Table} (k : Near 0 T T') (r g e) : T' (.chain r g e) = T (.chain r g e) := by
  obtain ⟨N, hN, e'⟩ := k
  obtain rfl : N = ∅ := by simpa using hN
  exact e' r g e (by simp)

/-- The coins that entries at a round and digest hold. -/
def coins (T : J.Table) (P : J.E.Program) (key : ℕ × J.E.Dg) : Set J.E.K.Λ :=
  {τ | ∃ e v m, T (.chain key.1 key.2 e) = some v ∧ J.X.read P key.1 e = some m ∧ τ = m (.coin false)}
theorem coins_card (T : J.Table) (P : J.E.Program) {key : ℕ × J.E.Dg} {S : Finset (ℕ × J.E.Dg)} (hk : key ∉ S) :
    (coins T P key).encard + (waiting T (insert key S)).encard ≤ (waiting T S).encard := by
  let At : Set (ℕ × J.E.Dg × J.E.Str) := {x ∈ waiting T S | (x.1, x.2.1) = key}
  have a : (coins T P key).encard ≤ At.encard := by
    refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (fun x => ((J.X.read P key.1 x.2.2).map (· (.coin false))).getD 0) At)
    rintro τ ⟨e, v, m, hv, hm, rfl⟩
    exact ⟨(key.1, key.2, e), ⟨⟨by simp [hv], hk⟩, rfl⟩, by simp [hm]⟩
  have d : Disjoint At (waiting T (insert key S)) := Set.disjoint_left.2 fun x hx hx' => hx'.2 (hx.2 ▸ Finset.mem_insert_self ..)
  calc _ ≤ At.encard + (waiting T (insert key S)).encard := by gcongr
    _ = (At ∪ waiting T (insert key S)).encard := (Set.encard_union_eq d).symm
    _ ≤ _ := Set.encard_le_encard (Set.union_subset (fun x hx => hx.1) fun x hx => ⟨hx.1, fun m => hx.2 (Finset.mem_insert_of_mem m)⟩)

variable (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg)
/-- The host below, on the side of the adversary. -/
def side (c : J.E.Adv) (u : Below J h) : PMF (Adv.Ans J.E c × Below J h) := below ends want (.inl (.inr c)) u
theorem side_calm {α : Type} {p : J.E.Acts α} {n : ℕ} (hp : p.Calls advChains n) (u : Below J h) :
    ∀ r ∈ (lawWith (side ends want) p u).support, Calm n u.2 r.2.2 :=
  Graded.run (Gr := fun n (u u' : Below J h) => Calm n u.2 u'.2) ⟨fun _ _ => calm_graded.refl .., calm_graded.trans⟩
    (fun c u => below_calm ends want (.inl (.inr c)) u) hp u
theorem law_acts {α : Type} (p : J.E.Acts α) (u : Below J h) :
    lawWith (below ends want) (p.via fun c => up (.inr c)) u = lawWith (side ends want) p u := by
  rw [lawWith_via]; congr 1; funext c u; exact lawWith_call _ _ _

variable (w : J.Inner' h) (i : J.E.H) (n : ℕ) (e : J.E.Str)
/-- The weight after a reply that ends with the state `s` of the simulator of the engine and the state `u` below it. -/
def after (s : J.E.Sim) (u : Below J h) : ℝ≥0∞ :=
  weight u.2.1.table (u.2.2.top (.inr (.reply i n e)) w ⟨(w.sim.1, { w.sim.2 with base := s }), u.1.1, u.2.1, u.1.2⟩)
theorem after_still {s : J.E.Sim} (u : Below J h) (k : ∀ L, s.runs i n = .live L →
    ¬ (L.view.len = L.req.prog.tied ∧ coinIn w.sim.2.base L.view.rid = none ∧ coinIn s L.view.rid ≠ none ∧
      (L.req.prog.tied + 1, L.view.now) ∉ u.2.2.tested)) : after w i n e s u = weight u.2.1.table u.2.2 := by
  unfold after Flags.top
  dsimp only
  split
  · rename_i L hL; exact congrArg _ (if_neg (k L hL))
  · rfl
theorem after_idle (u : Below J h) : after w i n e w.sim.2.base u = weight u.2.1.table u.2.2 :=
  after_still w i n e u fun _ _ k => k.2.2.1 k.2.1
theorem after_calm (s : J.E.Sim) {u u' : Below J h} (k : Calm 0 u.2 u'.2) : after w i n e s u' = after w i n e s u := by
  have hT := near_zero k.2.2
  have hw (S) : waiting u'.2.1.table S = waiting u.2.1.table S := by ext x; simp only [waiting, Set.mem_setOf_eq, hT]
  unfold after Flags.top weight coinOf
  dsimp only
  split
  · rw [k.2.1]
    split
    · simp only [hw, hT, k.1]
    · rw [hw, k.1, k.2.1]
  · rw [hw, k.1, k.2.1]
/-- Steps that call no chain and keep the state of the simulator of the engine keep the weight. -/
theorem after_tail {Q α : Type} {R : Q → Type} {g : (c : Q) → Below J h → PMF (R c × Below J h)} {p : Prog Q R α} {s : J.E.Sim}
    (f : α → J.E.Sim) {u : Below J h} (calm : ∀ r ∈ (lawWith g p u).support, Calm 0 u.2 r.2.2) (same : Leaves (fun a => f a = s) p) :
    mean (lawWith g p u) (fun r => after w i n e (f r.1) r.2) ≤ after w i n e s u :=
  mean_le _ fun r hr => by rw [lawWith_leaves same u r hr, after_calm w i n e s (calm r hr)]
theorem sends_weight (M : J.E.Matching) (s : J.E.Sim) (L : J.E.Copy) (T : J.E.Track)
    (hT : T.record (.coin false) = coinIn w.sim.2.base L.view.rid) (u : Below J h) :
    mean (lawWith (side ends want) (sends J.X M s i n L T) u) (fun r => after w i n e r.1.2 r.2) ≤ weight u.2.1.table u.2.2 := by
  have calm := side_calm ends want (sends_calls J.X M s i n L T) u
  have run := lawWith_leaves (h := side ends want) (sends_run J.X M s i n L T) u
  have still (k : ∀ r ∈ (lawWith (side ends want) (sends J.X M s i n L T) u).support,
      ¬ (L.view.len = L.req.prog.tied ∧ coinIn w.sim.2.base L.view.rid = none ∧ coinIn r.1.2 L.view.rid ≠ none ∧
        (L.req.prog.tied + 1, L.view.now) ∉ u.2.2.tested)) :
      mean (lawWith (side ends want) (sends J.X M s i n L T) u) (fun r => after w i n e r.1.2 r.2) ≤
        weight u.2.1.table u.2.2 := by
    refine mean_le _ fun r hr => ?_
    obtain ⟨L', hL, hv, hq⟩ := run r hr
    rw [after_still]
    · simpa using weight_calm (calm r hr)
    · intro L'' hL'
      obtain rfl : L' = L'' := by rw [hL] at hL'; injection hL'
      rw [hv, hq, (calm r hr).2.1]; exact k r hr
  rcases sends_coin J.X M s i n L T with same | ⟨sets, draws⟩
  · exact still fun r hr k => k.2.2.1 ((lawWith_leaves same u r hr).trans (hT.trans k.2.1))
  by_cases st : L.view.len = L.req.prog.tied ∧ coinIn w.sim.2.base L.view.rid = none ∧ (L.req.prog.tied + 1, L.view.now) ∉ u.2.2.tested
  swap
  · exact still fun r _ k => st ⟨k.1, k.2.1, k.2.2.2⟩
  let key := (L.req.prog.tied + 1, L.view.now)
  let B := coins u.2.1.table L.req.prog key
  calc _ ≤ mean (lawWith (side ends want) (sends J.X M s i n L T) u) fun r => ind (∃ τ ∈ B, coinIn r.1.2 L.view.rid = some τ) +
        (ind u.2.2.guessed + (waiting u.2.1.table (insert key u.2.2.tested)).encard / Fintype.card J.E.K.Λ) := by
        refine mean_mono _ fun r hr => ?_
        obtain ⟨L', hL, hv, hq⟩ := run r hr
        obtain ⟨hg, ht, hn⟩ := calm r hr
        unfold after Flags.top
        dsimp only
        rw [hL]
        dsimp only
        rw [hv, hq, ht, if_pos ⟨st.1, st.2.1, lawWith_leaves sets u r hr, st.2.2⟩]
        unfold weight
        dsimp only
        rw [hg, ← add_assoc, add_comm (ind _) (ind u.2.2.guessed)]
        gcongr
        · refine (ind_or_le _ _).trans (add_le_add le_rfl (ind_mono ?_))
          rintro ⟨e', v, m, hv', hm, hc⟩
          exact ⟨_, ⟨e', v, m, near_zero hn _ _ _ ▸ hv', hm, rfl⟩, hc⟩
        · exact fun x hx => ⟨near_zero hn _ _ _ ▸ hx.1, hx.2⟩
    _ ≤ B.encard / Fintype.card J.E.K.Λ + (ind u.2.2.guessed +
        (waiting u.2.1.table (insert key u.2.2.tested)).encard / Fintype.card J.E.K.Λ) := by
        rw [mean_add_const]; gcongr; exact draws B _ _ u
    _ ≤ _ := by
        unfold weight
        rw [add_left_comm, ← ENNReal.add_div]
        gcongr
        exact_mod_cast coins_card u.2.1.table L.req.prog st.2.2
theorem takes_weight (L : J.E.Copy) (u : Below J h) :
    mean (lawWith (side ends want) (Extra.takes J.X J.matching w.sim.2.base i n L e) u) (fun r => after w i n e r.1.2 r.2) ≤
      weight u.2.1.table u.2.2 + (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
  have idle (u : Below J h) : mean (lawWith (side ends want) (pure ((.stop : J.E.Sent), w.sim.2.base)) u)
      (fun r => after w i n e r.1.2 r.2) ≤ weight u.2.1.table u.2.2 := by rw [mean_lawWith_pure, after_idle]
  unfold Extra.takes
  dsimp only
  split
  swap
  · exact (idle u).trans le_self_add
  rename_i T hT
  split
  swap
  · exact (idle u).trans le_self_add
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => le_trans ?_ (by simpa using weight_calm (side_calm ends want (advance_calls hash_calls ..) u r hr))
  have rid := lawWith_leaves (advance_rid ..) u r hr
  obtain ⟨o, u'⟩ := r
  cases o with
  | none => exact idle u'
  | some v =>
    have hc : T.record (.coin false) = coinIn w.sim.2.base v.rid := by rw [rid v rfl, coinIn, hT]; rfl
    dsimp only
    split
    · rw [mean_lawWith_seq]
      refine mean_le _ fun r hr => le_trans (sends_weight ends want w i n e _ _ { L with view := v } r.1 ?_ r.2) ?_
      · refine (lawWith_leaves (P := fun T' : J.E.Track => T'.record (.coin false) = T.record (.coin false)) ?_ u' r hr).trans hc
        exact leaves_seq (leaves_mono (follows_coin ..) fun T₁ h₁ => leaves_mono (spoil_coin ..) fun T₂ h₂ => h₂ ▸ h₁)
      · simpa using weight_calm (side_calm ends want ((follows_calls ..).bind fun _ => spoil_calls ..) u' r hr)
    · exact sends_weight ends want w i n e _ _ { L with view := v } T hc u'
theorem reply_weight (u : Below J h) :
    mean (lawWith (below ends want) ((core J).reply i n e w.sim.2) u) (fun r => after w i n e r.1.2.base r.2) ≤
      weight u.2.1.table u.2.2 + (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
  have idle : mean (lawWith (below ends want) (pure ((none : Option (J.E.View × Option J.E.Msg)), w.sim.2)) u)
      (fun r => after w i n e r.1.2.base r.2) ≤ weight u.2.1.table u.2.2 + (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
    rw [mean_lawWith_pure, after_idle]; exact le_self_add
  unfold core Extra.simulator
  dsimp only
  split
  · rw [mean_lawWith_map]
    refine mean_le _ fun r hr => (after_idle ..).trans_le ?_
    simpa using weight_calm (run_calm ends want (hash_via up_calls (hears_calls ..)) u r hr)
  · split
    · exact idle
    rw [mean_lawWith_seq]
    refine mean_le _ fun r hr => ?_
    rw [law_acts, mean_lawWith_seq]
    refine (mean_mono _ fun y _ => after_tail w i n e (fun a => a.2.base) (side_calm ends want (relays_calm ..).1 y.2)
      (relays_calm ..).2).trans ((takes_weight ends want w i n e _ r.2).trans ?_)
    have := weight_calm (run_calm ends want (up_calls (.inl _)) u r hr)
    simp only [bothChains, Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero] at this
    gcongr
  · exact idle
theorem order_weight (u : Below J h) :
    mean (lawWith (below ends want) (Miss.order (.inr (.reply i n e)) w.sim) u) (fun r => after w i n e r.1.2.2.base r.2) ≤
      weight u.2.1.table u.2.2 + (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
  have idle (a : J.extra.Answer) (m : J.extra.Mem) : mean (lawWith (below ends want) (pure (a, m, w.sim.2)) u)
      (fun r => after w i n e r.1.2.2.base r.2) ≤ weight u.2.1.table u.2.2 + (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
    rw [mean_lawWith_pure, after_idle]; exact le_self_add
  unfold Miss.order Extra.front
  dsimp only
  cases w.sim.1.runs i n with
  | none => exact idle ..
  | some v =>
    dsimp only [Option.elim]
    split
    swap
    · exact idle ..
    generalize (if v.view.len = 0 then J.extra.notes e else v.notes) = notes
    split
    · exact idle ..
    rw [mean_lawWith_seq]
    refine (mean_mono _ fun r _ => ?_).trans (reply_weight ends want w i n e u)
    obtain ⟨⟨_ | ⟨v, _ | y⟩, x⟩, u'⟩ := r
    · exact (mean_lawWith_pure ..).le
    · have k := commits_calm J.X J.matching up_calls down_calls
      exact after_tail w i n e (fun a : J.extra.Answer × J.extra.Mem × J.extra.Sim => a.2.2.base)
        (run_calm ends want (k ..).1.map u') (leaves_map (leaves_mono (k ..).2 fun _ e => e))
    · exact (mean_lawWith_pure ..).le

theorem watch_weight (c : J.extra.Call) (w : J.Inner' h × Flags J) :
    mean (LowerBounds.Exact.law (watch c w)) (fun r => weight r.2.1.desk.table r.2.2) ≤
      weight w.1.desk.table w.2 + (reach c).toNat * (Fintype.card J.E.K.Λ : ℝ≥0∞)⁻¹ := by
  rw [mean_watch]
  by_cases hc : ∃ i n e, c = .inr (.reply i n e)
  · obtain ⟨i, n, e, rfl⟩ := hc
    exact (order_weight _ _ w.1 i n e _).trans (by simp [reach])
  · push Not at hc
    refine mean_le _ fun r hr => ?_
    have top (w' : J.Inner' h) : r.2.2.2.top c w.1 w' = r.2.2.2 := by
      rcases c with c | c
      · rfl
      · cases c with
        | reply i n e => exact absurd rfl (hc i n e)
        | _ => rfl
    dsimp only
    rw [top]
    exact weight_calm (run_calm _ _ (order_calls J.X J.matching up_calls down_calls c hc w.1.sim.1 w.1.sim.2) _ r hr)
end Guess
open Guess

theorem guessRare : GuessRare := fun Γ G J h α E n hn => by
  have calls : E.Calls reach ((n.engine J.E).hashes + (n.engine J.E).steps) :=
    ((hn.1.or hn.2.2.2.2.2.2.2.2.1).of_le fun c => by rcases c with (z | z) | c <;> [skip; skip; cases c] <;> simp [reach]).mono
      (by unfold Extra.Counts.engine; dsimp only; omega)
  have run := mean_lawWith_le_calls (h := (watched J h).answer) (Ψ := fun w : J.Inner' h × Flags J => weight w.1.desk.table w.2)
    (Inv := fun _ _ => True) (c := fun _ => false) (fun _ _ _ _ _ _ _ => trivial) (fun c w _ _ _ => watch_weight c w)
    calls.law (Prog.Calls.none E 0).law (s := first J h) trivial
  have start : weight (first J h).1.desk.table (first J h).2 = 0 := by
    have : waiting (first J h).1.desk.table (first J h).2.tested = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hx.1 rfl
    rw [Guess.weight, this]; simp [first, ind]
  rw [start, zero_add] at run
  refine ((mean_mono _ fun r _ => le_self_add).trans run).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
end ExactSeeds.Robust.Join.Proof
