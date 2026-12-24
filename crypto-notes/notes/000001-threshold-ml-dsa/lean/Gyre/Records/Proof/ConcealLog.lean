import Gyre.Records.Proof.InvHost
import Gyre.Records.Proof.Walk
import Gyre.Keyed.Proof.ConcealRun
/-! # Game 1 with a log of the adversary's guesses -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay count_le mean_tsum)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

/-- The adversary may read the private table at this input. -/
def Mem.Opens (m : Mem p π) : In p π → Prop
  | .kappa _ sid i l | .half _ sid i l | .tagKey _ sid i l | .tag _ sid i l _ | .stream _ sid i l => m.Shown sid i l
  | .pad _ sid _ _ _ i l => m.Shown sid i l ∧ m.Shown sid l i
  | _ => False
def Mem.First (m : Mem p π) : In p π → Prop | .pad _ sid _ _ _ i l => m.Shown sid i l | _ => False
abbrev Log (p : Setup) (π : Primitives) := List (In p π × Prop)
def Mem.note (m : Mem p π) : In p π ⊕ Move p π → Log p π → Log p π
  | .inl x, L => if m.Opens x then L else (x, m.First x) :: L
  | _, L => L
abbrev Run (p : Setup) (π : Primitives) := (Mem p π × Tab₂ p π) × Log p π
def logged (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out)
    (E : Rho → Mat) (x : In p π ⊕ Move p π) (u : Run p π) :
    PMF (Two In.Out (fun _ => Sent p π) x × Run p π) := (hostAt z keys ω enc Γ H E 1 x u.1).map fun r => (r.1, r.2, u.1.1.note x u.2)
theorem strict_one (m : Mem p π) (mv) : strict 1 m mv = mv := if_pos (.inl (by decide))
theorem rest_job (x : Proc p π) (M e links c k) : Leaves (fun y => y.2.job = x.job) (dealRest enc x M e links c k) :=
  lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => rfl
def dealtAt (ω : Coins p) (m : Mem p π) (n : ℕ) (x : Proc p π) (M : Members p) (b : Book p.N π) (u : Party p → Rows p Fq) : Mem p π :=
  { m with book := b, streams := Function.update m.streams n fun l t =>
    x.job.com.at (trim (Batch.rows (x.job, M)) (dealt ω x.job.com n) t) l - gaps (x.job, M) x.party u l t }
theorem kind_cases (mv : Move p π) (s : State p π) : (mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none) ∨
    ∃ n M e a b x, mv = .deal n M e a b ∧ s.procs[n]? = some x := by
  by_cases h : mv.kind ≠ 3 ∨ s.procs[mv.proc]? = none
  · exact .inl h
  · push Not at h
    obtain ⟨n, M, e, a, b, rfl⟩ := Move.of_three h.1
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h.2
    exact .inr ⟨n, M, e, a, b, x, rfl, hx⟩
theorem dealAt_eq (g n) (x : Proc p π) (M e a b) (m : Mem p π) : dealAt g z keys ω enc n x M e a b m =
    sample (unif (Party p → Key)) >>= fun c => inside g z keys m (checkList enc m.state.seeds n x M e a b c) >>= fun r => r.1.elim (pure ({}, { m with book := r.2 })) fun links =>
      sample (unif (Party p → Rows p Fq)) >>= fun u => inside g z keys (dealtAt ω m n x M r.2 u) (dealRest enc x M e links c (keys n)) >>= fun y =>
        pure (y.1.1, { dealtAt ω m n x M r.2 u with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.2 } }) :=
  congrArg (sample _ >>= ·) (funext fun c =>
    congrArg (inside g z keys m (checkList enc m.state.seeds n x M e a b c) >>= ·) (funext fun r => by rcases r with ⟨_ | _, _⟩ <;> rfl))
theorem logged_step {x} {u : Run p π} {r} (h : r ∈ (logged z keys ω enc Γ H E x u).support) :
    (r.1, r.2.1) ∈ (hostAt z keys ω enc Γ H E 1 x u.1).support ∧ r.2.2 = u.1.1.note x u.2 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨hy, rfl⟩
theorem note_sub (m : Mem p π) (x L) : ∀ e ∈ L, e ∈ m.note x L := fun e h => by
  rcases x with x | x
  · simp only [Mem.note]; split <;> simp [h]
  · exact h
theorem note_new {m : Mem p π} {x L e} (h : e ∈ m.note x L) : e ∈ L ∨ ¬ m.Opens e.1 ∧ e.2 = m.First e.1 := by
  rcases x with x | x
  · simp only [Mem.note] at h
    split at h
    · exact .inl h
    · rcases List.mem_cons.1 h with rfl | h; exacts [.inr ⟨‹_›, rfl⟩, .inl h]
  · exact .inl h
theorem logged_length (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) (u : Mem p π × Tab₂ p π) :
    ∀ r ∈ (lawWith (logged z keys ω enc Γ H E) 𝒜 (u, [])).support, r.2.2.length ≤ Q := fun r hr => by
  have := lawWith_grows (μ := fun u : Run p π => u.2.length) (k := 1) (o := Sum.isLeft) (fun x s r hr => by
    rw [(logged_step hr).2]
    rcases x with x | x
    · simp only [Mem.note]; split <;> simp
    · simp [Mem.note]) hQ.law _ r hr
  simpa using this

/-! ## Public entries at honest places are logged -/
def Harmless (z : Seeds p.N π) (keys : ℕ → Party p → Key) (T : Tab₂ p π) : In p π → Prop
  | .pad k sid _ _ _ i l => i ≠ l → ∀ a ∈ drawn keys sid i l, ∀ b ∈ drawn keys sid l i, ∃ u v : Key,
      T (.inr (.half a sid i l)) = some u ∧ T (.inr (.half b sid l i)) = some v ∧ k ≠ u + v
  | .tag k sid i l _ => ∀ a ∈ drawn keys sid i l, ∃ u : Key, T (.inr (.tagKey a sid i l)) = some u ∧ k ≠ u
  | x => ¬ Private z keys T x
def Within (z : Seeds p.N π) (keys : ℕ → Party p → Key) (L : Log p π) (T : Tab₂ p π) : Prop :=
  ∀ x, T (.inl x) ≠ none → (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x
theorem Harmless.grow {T T' : Tab₂ p π} (g : ∀ w v, T w = some v → T' w = some v) {x} (h : Harmless z keys T x) : Harmless z keys T' x := by
  cases x <;> try exact h
  · exact fun a ha => let ⟨u, c, e⟩ := h a ha; ⟨u, g _ _ c, e⟩
  exact fun n a ha b hb => let ⟨u, v, c, d, e⟩ := h n a ha b hb; ⟨u, v, g _ _ c, g _ _ d, e⟩
theorem within_call {L T} (h : Within z keys L T) (y) (ok : ∀ x, y = .inl x → (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x) :
    ∀ r ∈ (ro law₂ y T).support, Within z keys L r.2 := fun r hr x hx => by
  have g := fun w v => table_grows (call y) (T := T) (y := r) (by rwa [lawWith_call]) (w := w) (v := v)
  by_cases e : y = .inl x
  · exact (ok x e).imp_right (.grow g)
  · refine (h x ?_).imp_right (.grow g)
    rw [(mem_ro _ hr).1] at hx
    simpa [Ne.symm e] using hx
theorem within_look {L T} (h : Within z keys L T) (b : Prop) (m : Mem p π) (x) (hx : b ∨ m.Opens x ∨ ∃ c, (x, c) ∈ L) :
    ∀ r ∈ (lawWith (ro law₂) (look 1 z keys b m x) T).support, Within z keys L r.2 := by
  have pb {T} (h : Within z keys L T) (k : (∃ b, (x, b) ∈ L) ∨ Harmless z keys T x) :
      ∀ r ∈ (lawWith (ro law₂) (pub x) T).support, Within z keys L r.2 := by
    rw [pub, lawWith_call]; exact within_call h _ fun _ e => Sum.inl.inj e ▸ k
  have pv {T} (h : Within z keys L T) (x) : ∀ r ∈ (lawWith (ro law₂) (priv x) T).support, Within z keys L r.2 := by
    rw [priv, lawWith_call]; exact within_call h (.inr x) fun _ e => nomatch e
  cases x with
  | deal => exact pb h (.inr id)
  | coin => exact pb h (.inr id)
  | pad k sid V G v i l =>
    simp only [look]
    split
    · exact pb h (.inr fun n => (n ‹_›).elim)
    split
    · next a c ha hc =>
      split
      · intro r hr
        obtain ⟨y1, a1, hr⟩ := mem_lawWith_seq.1 hr
        obtain ⟨y2, a2, hr⟩ := mem_lawWith_seq.1 hr
        have w2 := pv (pv h _ y1 a1) _ y2 a2
        split at hr
        · exact pv w2 _ r hr
        · refine pb w2 (.inr fun _ a' ha' c' hc' => ?_) r hr
          obtain rfl : a = a' := by simpa [ha] using ha'
          obtain rfl : c = c' := by simpa [hc] using hc'
          have e2 := (mem_ro _ (by rwa [priv, lawWith_call] at a2)).1
          exact ⟨y1.1, y2.1, table_grows _ a2 (by simp [(mem_ro _ (by rwa [priv, lawWith_call] at a1)).1]), by simp [e2], ‹_›⟩
      · next hn =>
        refine pb h (.inl ?_)
        simp only [Mem.Opens] at hx
        tauto
    · next hn => exact pb h (.inr fun _ a ha c hc => (hn a c ha hc).elim)
  | tag k sid i l y =>
    simp only [look]
    split
    · next a ha =>
      split
      · intro r hr
        obtain ⟨y1, a1, hr⟩ := mem_lawWith_seq.1 hr
        have w1 := pv h _ y1 a1
        split at hr
        · exact pv w1 (.tag 0 sid i l y) r hr
        · refine pb w1 (.inr fun a' ha' => ?_) r hr
          obtain rfl : a = a' := by simpa [ha] using ha'
          exact ⟨y1.1, by simp [(mem_ro _ (by rwa [priv, lawWith_call] at a1)).1], ‹_›⟩
      · next hn =>
        refine pb h (.inl ?_)
        simp only [Mem.Opens] at hx
        tauto
    · next hn => exact pb h (.inr fun a ha => by simp [hn] at ha)
  | mask | kappa | stream | half | tagKey | give =>
    simp only [look, show (1 : Stage) ≠ 3 by decide, show (1 : Stage) ≠ 0 by decide, false_and, if_false, id_map]
    split
    · exact pv h _
    · refine pb h ?_
      simp only [Harmless, Private, Mem.Opens] at *
      tauto
theorem within_inside {L T} (h : Within z keys L T) (m) (c : Code p π α) :
    ∀ r ∈ (lawWith (ro law₂) (inside 1 z keys m c) T).support, Within z keys L r.2 := by
  refine lawWith_serve_inv (Inv := fun _ T => Within z keys L T) (fun x b T h r hr => ?_) c h
  rcases x with x | x
  · dsimp only at hr
    rw [service_shut, lawWith_closed] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hr
    exact within_look h True m x (.inl trivial) w hw
theorem within_step (x) (u : Run p π) (h : Within z keys u.2 u.1.2) : ∀ r ∈ (logged z keys ω enc Γ H E x u).support,
    Within z keys r.2.2 r.2.1.2 := fun r hr => by
  obtain ⟨a, b⟩ := logged_step hr
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 a
  have h' : Within z keys r.2.2 u.1.2 := fun w hw => (h w hw).imp_left fun ⟨c, d⟩ => ⟨c, b ▸ note_sub _ _ _ _ d⟩
  rw [show r.2.1.2 = y.2 from (congrArg (·.2.2) e).symm]
  rcases x with x | mv
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    refine within_look h' False _ x (.inr ((Classical.em _).imp_right fun o => ⟨u.1.1.First x, ?_⟩)) w hw
    simp [b, Mem.note, o]
  rcases kind_cases mv u.1.1.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain 1 _ hk] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact within_inside h' _ _ w hw
  · simp only [host, Move.proc, hx, dealAt_eq] at hy
    obtain ⟨co, hc, hy⟩ := mem_lawWith_seq.1 hy
    rw [(mem_lawWith_sample.1 hc).2] at hy
    obtain ⟨⟨⟨o, bk⟩, T⟩, h1, hy⟩ := mem_lawWith_seq.1 hy
    have w1 := within_inside h' _ _ _ h1
    rcases o with _ | l
    · cases mem_lawWith_pure.1 hy; exact w1
    · obtain ⟨v, hv, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
      cases mem_lawWith_pure.1 hy
      rw [(mem_lawWith_sample.1 hv).2] at hw
      exact within_inside w1 _ _ w hw

/-! ## Whole runs -/
abbrev runFrom (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out)
    (E : Rho → Mat) (𝒜 : Player p π α) (T : Tab₂ p π) := lawWith (logged z keys ω enc Γ H E) 𝒜 (((Mem.start (p := p) (π := π)).1, T), [])
theorem sound_any (a : z.Apart) (T : Tab₂ p π) : Sound z keys enc ((Mem.start (p := p) (π := π)).1, T) :=
  have g := (sound_start (keys := keys) (enc := enc) a).1
  ⟨{ g with procs := fun _ _ h => by simp [Mem.start] at h }, fun _ _ h => by simp [Mem.start] at h⟩
theorem sum_counts {ι : Type} (tag : In p π × Prop → Option (ι × Key)) (𝒜 : Player p π α) {Q} (hQ : 𝒜.Calls Sum.isLeft Q) (T) :
    ∑' i, mean (runFrom z keys ω enc Γ H E 𝒜 T) (fun r => ∑ a, ind (∃ e ∈ r.2.2, tag e = some (i, a))) ≤ Q := by
  rw [← mean_tsum]
  exact mean_le _ fun r hr => (count_le tag _).trans (by exact_mod_cast logged_length 𝒜 hQ _ r hr)
theorem le_div_of {a : ℝ≥0∞} {Q : ℕ} (h : 2 ^ 256 * a ≤ Q) : a ≤ Q / 2 ^ 256 :=
  (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 (mul_comm a _ ▸ h)
/-- Game 1 with its log, as a program on the tables. -/
def hostLog (x : In p π ⊕ Move p π) (u : Mem p π × Log p π) : Tabs p π (Two In.Out (fun _ => Sent p π) x × Mem p π × Log p π) :=
  (fun r => (r.1, r.2, u.1.note x u.2)) <$> host 1 z keys ω enc Γ H E x u.1
theorem run_prog (𝒜 : Player p π α) (T) (φ : Log p π → Tab₂ p π → ℝ≥0∞) :
    mean (runFrom z keys ω enc Γ H E 𝒜 T) (fun r => φ r.2.2 r.2.1.2) = mean (lawWith (ro law₂) (𝒜.serve (hostLog (z := z) (keys := keys)
      (ω := ω) (enc := enc) (Γ := Γ) (H := H) (E := E)) (Mem.start.1, [])) T) fun r => φ r.1.2.2 r.2 := by
  rw [mean_lawWith_serve]
  exact abs_inv (fun u : Run p π => ((u.1.1, u.2), u.1.2)) (Inv := fun _ => True) (fun x u _ => by
    simp only [logged, under, hostLog, lawWith_map, PMF.map_comp]; rfl) (fun _ _ _ _ _ => trivial) 𝒜 trivial fun r => φ r.2.1.2 r.2.2
/-- The table with two halves set. -/
def preset (y y' : In p π ⊕ In p π) (v : Two In.Out In.Out y) (w : Two In.Out In.Out y') : Tab₂ p π :=
  @update _ _ (fun _ _ => propDecidable _) (@update _ _ (fun _ _ => propDecidable _) (fun _ => none) y (some v)) y' (some w)
theorem early_two (c : Tabs p π α) {y y'} (n : y ≠ y') (F : α → ℝ≥0∞) : mean (lawWith (ro law₂) c fun _ => none) (fun r => F r.1) =
    mean (law₂ y) fun v => mean (law₂ y') fun w => mean (lawWith (ro law₂) c (preset y y' v w)) fun r => F r.1 := by
  rw [ro_early law₂ y c _ rfl fun _ _ _ => rfl]
  exact mean_congr _ fun v _ => ro_early law₂ y' c _ (by simp [n.symm]) fun _ _ _ => rfl
theorem early_read (c : Tabs p π α) {y y'} (n : y ≠ y') (F : α → Two In.Out In.Out y → Two In.Out In.Out y' → Prop) :
    mean (lawWith (ro law₂) c fun _ => none) (fun r => ind (∃ v w, r.2 y = some v ∧ r.2 y' = some w ∧ F r.1 v w)) ≤
      mean (law₂ y) fun v => mean (law₂ y') fun w => mean (lawWith (ro law₂) c (preset y y' v w)) fun r => ind (F r.1 v w) := by
  have both (a : α) (T : Tab₂ p π) (v w) (e : T y = some v) (e' : T y' = some w) : mean (lawWith (ro law₂)
      (call y >>= fun v => call y' >>= fun w => pure (F a v w) : Tabs p π Prop) T) (fun r => ind r.1) = ind (F a v w) := by
    simp only [mean_lawWith_call_seq, ro_some _ e, ro_some _ e', mean_pure, mean_lawWith_pure]
  have := early_two (c >>= fun a => call y >>= fun v => call y' >>= fun w => pure (F a v w)) n ind
  simp only [mean_lawWith_seq _ _ c] at this
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans_le (mean_mono _ fun v _ => mean_mono _ fun w _ => mean_mono _ fun r hr => ?_))
  · by_cases h : ∃ v w, r.2 y = some v ∧ r.2 y' = some w ∧ F r.1 v w
    · obtain ⟨v, w, a, b, c⟩ := h
      rw [both _ _ v w a b, ind_pos c]; exact ind_le_one _
    · rw [ind_neg h]; exact zero_le
  · exact (both _ _ v w (table_grows _ hr (by simp [preset, n])) (table_grows _ hr (by simp [preset]))).le
theorem early_one (c : Tabs p π α) (y) (F : α → Two In.Out In.Out y → Prop) :
    mean (lawWith (ro law₂) c fun _ => none) (fun r => ind (∃ v, r.2 y = some v ∧ F r.1 v)) ≤ mean (law₂ y) fun v =>
      mean (lawWith (ro law₂) c (@update _ _ (fun _ _ => propDecidable _) (fun _ => none) y (some v))) fun r => ind (F r.1 v) := by
  have one (a : α) (T : Tab₂ p π) (v) (e : T y = some v) : mean (lawWith (ro law₂)
      (call y >>= fun v => pure (F a v) : Tabs p π Prop) T) (fun r => ind r.1) = ind (F a v) := by
    simp only [mean_lawWith_call_seq, ro_some _ e, mean_pure, mean_lawWith_pure]
  have := ro_early law₂ y (c >>= fun a => call y >>= fun v => pure (F a v)) (fun _ => none) rfl (φ := fun r => ind r.1) fun _ _ _ => rfl
  simp only [mean_lawWith_seq _ _ c] at this
  refine le_trans (mean_mono _ fun r _ => ?_) (this.trans_le (mean_mono _ fun v _ => mean_mono _ fun r hr => ?_))
  · by_cases h : ∃ v, r.2 y = some v ∧ F r.1 v
    · obtain ⟨v, a, c⟩ := h
      rw [one _ _ v a, ind_pos c]; exact ind_le_one _
    · rw [ind_neg h]; exact zero_le
  · exact (one _ _ v (table_grows _ hr (by simp))).le
theorem wins_eq (g NG N) (𝒜 : Adversary p π) : wins g enc Γ H E NG N 𝒜 = (mean (Env.closed.law (seeds π)) fun z =>
    mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω => mean (lawWith (hostAt z (nth κ) ω enc Γ H E g) (𝒜 z.public) Mem.start)
      fun r => ind (z.Apart ∧ Wins H E NG N r.1 r.2.1.state)).toReal := by
  refine congrArg ENNReal.toReal ?_
  rw [← mean_ind_true, Env.mean_law, Env.mean_law]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq]
  refine mean_congr _ fun ⟨z, _⟩ _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun κ _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun ω _ => ?_
  rw [mean_lawWith_sample_seq, Env.mean_law]
  simp only [mean_lawWith_pure, Env.random, mean_pure]
  exact mean_lawWith_serve (ro law₂) (host g z (nth κ) ω enc Γ H E) (𝒜 z.public) _ _ fun r => ind (z.Apart ∧ Wins H E NG N r.1.1 r.1.2.state)
/-- The uniform link keys may be drawn again. -/
theorem seeds_again {n : ℕ} (F : Seeds n π → ℝ≥0∞) : mean (Env.closed.law (seeds π)) F =
    mean (Env.closed.law (seeds π)) fun z => mean (unif (Tag π.seats → Slot π → Key)) fun u => F { z with uniform := u } := by
  simp only [Env.mean_law, seeds, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]
/-- What each call of the service keeps of the book, each move of each game keeps. -/
theorem host_book {I : Book p.N π → Prop}
    (hI : ∀ x b, I b → Leaves (fun r => I r.2) (service (Q := Empty) (R := Nil) p.C True True z x b)) (g x)
    {u : Mem p π × Tab₂ p π} (h : I u.1.book) {r} (hr : r ∈ (hostAt z keys ω enc Γ H E g x u).support) : I r.2.1.book := by
  have ins {α : Type} (m : Mem p π) (c : Code p π α) (T) (h : I m.book) :
      ∀ y ∈ (lawWith (ro law₂) (inside g z keys m c) T).support, I y.1.2 := fun y hy =>
    lawWith_inv (Inv := fun t : Book p.N π × Tab₂ p π => I t.1) (fun x t h r hr => by
      rcases x with x | x
      · exact Reader.closed_support (hI x _ h) ((readerAt z keys g m).serve x t r hr)
      · exact (show r.2.1 = t.1 from ((readerAt z keys g m).read x t r hr).1) ▸ h) c h _ (runs_inside hy)
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | mv
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
    exact h
  rcases kind_cases mv u.1.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain g _ hk] at hy
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    exact ins _ _ _ (by exact h) w hw
  · simp only [host, Move.proc, hx, dealAt_eq] at hy
    obtain ⟨co, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨⟨⟨o, bk⟩, T⟩, h1, hy⟩ := mem_lawWith_seq.1 hy
    have w1 := ins _ _ _ h _ h1
    rcases o with _ | l
    · cases mem_lawWith_pure.1 hy; exact w1
    · obtain ⟨v, -, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
      cases mem_lawWith_pure.1 hy
      exact ins _ _ _ (by exact w1) w hw
end Gyre.Records
