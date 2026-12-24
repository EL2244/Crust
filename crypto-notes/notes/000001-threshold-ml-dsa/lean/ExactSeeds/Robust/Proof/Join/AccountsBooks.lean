import ExactSeeds.Robust.Proof.Join.AccountsBooksLink
/-! Memory equals description. -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Acc
open Classical Finset Function Common Setup Eng
open RobustTools (Extra Checks)
open Robust.Proof.Acc (front_calls quiet_memory quiet_code quiet_talk)
open SlotRuns.Proof.Hop (quiet_bind quiet_foldlM)
open scoped ENNReal
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {α β : Type} {w : Low J}

/-- All ends of the code on the host below meet the predicate. -/
def Tri (P : α × Low J → Prop) (p : J.Code α) (w : Low J) : Prop := ∀ r ∈ (lawWith (low J) p w).support, P r
section Tri
variable {P : α × Low J → Prop} {P' : β × Low J → Prop}
theorem Tri.pure {y : α} (h : P (y, w)) : Tri P (pure y) w := fun _ hr => mem_lawWith_pure.1 hr ▸ h
theorem Tri.bind {p} {f : α → J.Code β} (h : Tri P p w) (k : ∀ r, P r → Tri P' (f r.1) r.2) : Tri P' (p >>= f) w :=
  fun r hr => let ⟨x, hx, e⟩ := mem_lawWith_seq.1 hr; k x (h x hx) r e
theorem Tri.map {p} {f : α → β} (h : Tri P p w) (k : ∀ r, P r → P' (f r.1, r.2)) : Tri P' (f <$> p) w := by
  rw [← bind_pure_comp]; exact h.bind fun r q => .pure (k r q)
theorem Tri.when {c : Prop} [Decidable c] {p q : J.Code α} (hp : c → Tri P p w) (hq : ¬ c → Tri P q w) : Tri P (if c then p else q) w := by
  split_ifs with h
  exacts [hp h, hq h]
theorem tri_engine {c : J.extra.Call} {Q} (h : Leaves Q (batchFront J c w.1.1)) : Tri (fun r => Q (r.1, r.2.1.1)) (engine c) w := fun r hr => by
  rw [engine, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact lawWith_leaves h _ z hz
/-- The calls of the batches. -/
def batchCall : J.Inner → Bool | .inl (.inl _) => true | _ => false
theorem tri_quiet {p : J.Code α} (hp : p.Calls batchCall 0) {Q} (h : Leaves Q p) : Tri (fun r => Q r.1 ∧ r.2.1 = w.1) p w := fun r hr => by
  refine ⟨lawWith_leaves h _ r hr, ?_⟩
  obtain ⟨_, -, e⟩ := lawWith_inv_calls (h := low J) (Inv := fun n u => n = 0 ∧ u.1 = w.1) (fun x u n c i y hy => by
    obtain ⟨rfl, i⟩ := i
    rcases x with (x | x) | x
    · cases c
    · cases (PMF.mem_support_pure_iff _ _).1 hy; exact ⟨rfl, i⟩
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; exact ⟨rfl, i⟩) hp.law ⟨rfl, rfl⟩ r hr
  exact e
end Tri

theorem quiet_oracle (z) : (oracle (J := J) z).Calls batchCall 0 := .call_zero rfl _
theorem quiet_oracle' (z) : (oracle' (J := J) z).Calls batchCall 0 := .call_zero rfl _
theorem quiet_rules (i reqs y p) : (rules (J := J) H a s i reqs y p).Calls batchCall 0 := (quiet_memory ..).map
theorem quiet_acts (streams) (st : J.State) (i y) : (acts H a s streams st i y).Calls batchCall 0 :=
  ((front_calls (side := side H a s streams st i) (k := 0) (fun z => (quiet_oracle z).mono (Nat.zero_le _)) (fun _ _ => (quiet_rules ..).map)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => .ite (quiet_code (fun _ => quiet_oracle _) _).map trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => (quiet_code (fun _ => quiet_oracle _) _).map) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ _).mono (by simp)).map
theorem quiet_account (pk books n j l) {prove} (h : ∀ g S, (prove g S).Calls batchCall 0) :
    (account (J := J) oracle' pk books n j l prove).Calls batchCall 0 := by
  refine .ite (quiet_bind (quiet_oracle' _) fun g => ?_) trivial
  split
  · trivial
  refine quiet_bind (h ..) fun t => ?_
  split
  exacts [quiet_bind (quiet_oracle' _) fun _ => trivial, trivial]

variable {st : J.State} {i : G.H} {b : ℕ} {B : J.Book}
/-- What holds after an act that names no streams. -/
def After (st : J.State) (w : Low J) (r : (α × J.State) × Low J) : Prop :=
  Link r.1.2 r.2.1.1.1 r.2.1.1.2 ∧ r.1.2.known = st.known ∧ r.2.1.1.2.hid = w.1.1.2.hid ∧ r.2.1.1.2.known = w.1.1.2.known
theorem tri_ends {out} {w₀ : Low J} (k : ∀ p : J.Party, p.books = (st.party i).books.set b { B with out := out } → p.salts = (st.party i).salts →
    Link (st.put i p) w.1.1.1 w.1.1.2) (h : w.1.1.2.hid = w₀.1.1.2.hid ∧ w.1.1.2.known = w₀.1.1.2.known) (y : α) :
    Tri (After st w₀) ((y, ·) <$> ends H a s st i b B out) w := by
  refine Tri.map (P := fun r => After st w₀ ((y, r.1), r.2)) ?_ fun _ q => q
  refine (tri_quiet (quiet_foldlM (fun _ _ => (quiet_rules ..).map) _ _) (Eng.all _)).bind fun r q => .pure ?_
  exact ⟨q.2 ▸ k _ rfl rfl, rfl, q.2 ▸ h⟩
theorem tri_stop (k : Link st w.1.1.1 w.1.1.2) (hB : (st.party i).books[b]? = some B) {w₀ : Low J}
    (h : w.1.1.2.hid = w₀.1.1.2.hid ∧ w.1.1.2.known = w₀.1.1.2.known) (y : α) : Tri (After st w₀) ((y, ·) <$> ends H a s st i b B none) w :=
  tri_ends (fun _ e e' => k.set hB Frame.refl rfl (k.book _ _ _ hB).drop rfl e e') h y

section Step
variable (k : Link st w.1.1.1 w.1.1.2) (hid : G.Streams) (streams : J.State → G.H → G.Streams)
include k
theorem Link.no {y : J.Answer} : Tri (After st w) (pure (y, st)) w := .pure ⟨k, rfl, rfl, rfl⟩
omit k in
theorem still {γ : Type} {p : J.Code (γ × J.State)} (c : p.Calls batchCall 0)
    (h : Leaves (fun r => Link r.2 w.1.1.1 w.1.1.2 ∧ r.2.known = st.known) p) : Tri (After st w) p w :=
  fun r hr => let ⟨q, e⟩ := tri_quiet c h r hr; ⟨e ▸ q.1, q.2, e ▸ rfl, e ▸ rfl⟩
theorem Link.act (i y) : Tri (After st w) (acts H a s streams st i y) w :=
  still (quiet_acts ..) (Eng.any _ fun r => ⟨(k.keep (i := i) (p := { st.party i with mind := r.2.2.1, notes := (st.party i).notes.after i r.2.1 })
    rfl rfl).same rfl fun _ => ⟨rfl, rfl⟩, rfl⟩)
theorem Link.calmly {l n} {c : J.extra.Ask} (h : On (G := J.E) l n c) : Tri (fun r => Link st r.2.1.1.1 r.2.1.1.2 ∧
    r.2.1.1.2.hid = w.1.1.2.hid ∧ r.2.1.1.2.known = w.1.1.2.known) (engine (J := J) (.inr c)) w := fun r hr =>
  let c := tri_engine (Eng.calm h) r hr; ⟨k.calm c, c.hid, c.known⟩
theorem Link.goes (hB : (st.party i).books[b]? = some B) {c : J.extra.Ask} (h : On (G := J.E) (J.holder i) B.run c) :
    Tri (After st w) (engine (J := J) (.inr c) >>= fun y : J.extra.Answer => match y with
      | .stop => ((Setup.Answer.batch .stop : J.Answer), ·) <$> ends H a s st i b B none
      | y => pure (Setup.Answer.batch y, st.put i { st.party i with books := (st.party i).books.set b B })) w :=
  (k.calmly h).bind fun r q => by
    split
    · exact tri_stop q.1 hB q.2 _
    · exact .pure ⟨q.1.set hB Frame.refl rfl (q.1.book _ _ _ hB) rfl rfl rfl, rfl, q.2⟩
theorem step_draw (i) : Tri (After st w) (Setup.host H a s hid streams (.inr (.draw i)) st) w := by
  simp only [Setup.host]
  refine (tri_engine draw).bind ?_
  rintro ⟨y, w'⟩ (⟨rfl, e⟩ | ⟨g, rfl, n, e⟩) <;> dsimp only at e
  · exact .pure ⟨e ▸ k, rfl, e ▸ rfl, e ▸ rfl⟩
  · exact .pure ⟨e ▸ k.draw n g, rfl, e ▸ rfl, e ▸ rfl⟩
theorem step_start (i y) : Tri (After st w) (Setup.host H a s hid streams (.inr (.start i y)) st) w := by
  simp only [Setup.host]
  rcases J.request y _ _ with _ | r
  · exact k.no
  refine (tri_quiet (quiet_rules ..) (Eng.all _)).bind ?_
  rintro ⟨⟨z, mind⟩, w', T⟩ ⟨-, rfl⟩
  split
  swap
  · exact .pure ⟨k, rfl, rfl, rfl⟩
  refine (tri_engine (start y ())).bind ?_
  rintro ⟨y, w'⟩ (⟨rfl, e⟩ | ⟨rid, h, L, rfl, n, f, e⟩)
  · dsimp only at e
    exact .pure ⟨e ▸ k, rfl, e ▸ rfl, e ▸ rfl⟩
  · exact .pure ⟨k.add f n e.1 e.2.1 e.2.2.1 e.2.2.2 rfl rfl, rfl, f.hid, f.known⟩
theorem step_run (i r) : Tri (After st w) (Setup.host H a s hid streams (.inr (.run i r)) st) w := by
  simp only [Setup.host]
  cases own (st.party i).books r
  exacts [k.no, .when (fun _ => k.act _ _ _) fun _ => k.no]
theorem step_audit (i l) : Tri (After st w) (Setup.host H a s hid streams (.inr (.audit i l)) st) w := by
  simp only [Setup.host]
  cases l.mapM (item (st.party i).books)
  exacts [k.no, k.act _ _ _]
theorem step_close (i y) : Tri (After st w) (Setup.host H a s hid streams (.inr (.closeAttempt i y)) st) w := by
  simp only [Setup.host]
  cases item (st.party i).books y
  exacts [k.no, k.act _ _ _]
theorem step_drop (i z y) : Tri (After st w) (Setup.host H a s hid streams (.inr (.drop i z y)) st) w := by
  simp only [Setup.host]
  cases item (st.party i).books y
  exacts [k.no, k.act _ _ _]
theorem step_account (j l) : Tri (After st w) (Setup.host H a s hid streams (.inr (.account j l)) st) w := by
  simp only [Setup.host]
  refine still (Prog.Calls.map (quiet_account _ _ _ _ _ fun g S => ?_))
    (Eng.any _ fun _ => ⟨k.keep rfl rfl, rfl⟩)
  exact .ite (quiet_talk _ (fun _ _ _ => quiet_oracle' _) (fun _ => .pure _ _) ..) trivial
theorem step_answer (l y) : Tri (After st w) (Setup.host H a s hid streams (.inr (.answer l y)) st) w := by
  simp only [Setup.host]
  refine still (.ite (quiet_bind (quiet_oracle' _) fun _ => .ite (quiet_bind (.call_zero rfl _) fun _ => trivial) trivial) trivial) ?_
  exact Eng.when (fun _ => Eng.seq _ fun _ => Eng.when (fun _ => Eng.seq _ fun _ => ⟨k, rfl⟩) fun _ => ⟨k, rfl⟩) fun _ => ⟨k, rfl⟩
theorem step_opens (i b) : Tri (After st w) (Setup.host H a s hid streams (.inr (.opens i b)) st) w := by
  simp only [Setup.host]
  rcases hB : (st.party i).books[b]? with _ | B
  · exact k.no
  refine (k.calmly .open).bind fun r q => ?_
  split
  · split_ifs
    exacts [tri_stop q.1 hB q.2 _, .pure ⟨q.1, rfl, q.2⟩]
  · exact .pure ⟨q.1, rfl, q.2⟩
theorem step_pads (i b r) : Tri (After st w) (Setup.host H a s hid streams (.inr (.pads i b r)) st) w := by
  simp only [Setup.host]
  rcases hB : (st.party i).books[b]? with _ | B
  exacts [k.no, (k.calmly (.pads r)).map fun r q => ⟨q.1, rfl, q.2⟩]
theorem step_entry (i b) : Tri (After st w) (Setup.host H a s hid streams (.inr (.entry i b)) st) w := by
  simp only [Setup.host]
  rcases hB : (st.party i).books[b]? with _ | B
  exacts [k.no, (k.calmly .entry).map fun r q => ⟨q.1, rfl, q.2⟩]
theorem step_root (i b g) : Tri (After st w) (Setup.host H a s hid streams (.inr (.root i b g)) st) w := by
  simp only [Setup.host]
  refine .when (fun _ => ?_) fun _ => k.no
  rcases hB : (st.party i).books[b]? with _ | B
  exacts [k.no, k.goes hB (.root g)]
theorem step_list (i b l) : Tri (After st w) (Setup.host H a s hid streams (.inr (.list i b l)) st) w := by
  simp only [Setup.host]
  refine .when (fun _ => ?_) fun _ => k.no
  rcases hB : (st.party i).books[b]? with _ | B
  exacts [k.no, k.goes hB (.list l)]
theorem step_fail (i b) : Tri (After st w) (Setup.host H a s hid streams (.inr (.fail i b)) st) w := by
  simp only [Setup.host]
  refine .when (fun _ => ?_) fun _ => k.no
  rcases hB : (st.party i).books[b]? with _ | B
  exacts [k.no, tri_stop k hB ⟨rfl, rfl⟩ _]
theorem step_round (i b e) : Tri (After st w) (Setup.host H a s hid streams (.inr (.round i b e)) st) w := by
  simp only [Setup.host]
  refine .when (fun _ => ?_) fun _ => k.no
  rcases hB : (st.party i).books[b]? with _ | B
  · exact k.no
  refine (tri_engine (reply e)).bind ?_
  rintro ⟨y, w'⟩ (⟨n, c⟩ | ⟨n, r, f, d, t⟩)
  · have k' := k.calm c
    have same : B.hears e y = B := by cases y <;> first | rfl | exact (n trivial).elim
    rw [same]
    split
    · exact tri_stop k' hB ⟨c.hid, c.known⟩ _
    · exact .pure ⟨k'.set hB Frame.refl rfl (k'.book _ _ _ hB) rfl rfl rfl, rfl, c.hid, c.known⟩
  · have o := k.book _ _ _ hB
    obtain ⟨L, p, q, v, said, out⟩ := o.live
    obtain ⟨L', p', q', v', μ, rd, st'⟩ := t L p
    have len : B.said.length = L.view.len := by rw [said, List.length_map]; rfl
    have same : B.hears e y = { B with said := L'.view.steps.map (·.1.e) } := by
      cases y <;> first | exact False.elim n | simp only [Book.hears, q, len, rd, st', ← said, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.getD_some]
    rw [same]
    split
    · rename_i q₀
      obtain rfl : y = .stop := q₀
      exact False.elim n
    · exact .pure ⟨k.set (B' := { B with said := L'.view.steps.map (·.1.e) }) hB f d ⟨f.known ▸ o.known, f.count ▸ o.le, fun z => d ▸ o.used (f.count ▸ z), L', p', q' ▸ q, v'.trans v, rfl,
        fun y hy => (r (out y hy).1).elim⟩ rfl rfl rfl, rfl, f.hid, f.known⟩
theorem step_ready (i b pre) : Tri (After st w) (Setup.host H a s hid streams (.inr (.ready i b pre)) st) w := by
  simp only [Setup.host]
  refine .when (fun _ => ?_) fun _ => k.no
  rcases hB : (st.party i).books[b]? with _ | B
  · exact k.no
  refine (tri_engine (ready pre)).bind ?_
  rintro ⟨y, w'⟩ ⟨c, d⟩
  have k' := k.calm c
  split
  swap
  · exact .pure ⟨k', rfl, c.hid, c.known⟩
  rename_i q₀
  obtain ⟨-, r, d⟩ := d q₀
  obtain ⟨L, p, q⟩ := (k.book _ _ _ hB).live
  have o := k'.book _ _ _ hB
  refine (tri_engine (w := w') (c := .inr (.result (J.holder i) B.run)) (Q := fun r : J.extra.Answer × _ =>
    r.1 = .result (w'.1.1.2.out (J.holder i) B.run) ∧ r.2 = w'.1.1) ⟨rfl, rfl⟩).bind ?_
  rintro ⟨z, w''⟩ ⟨e₁, e₂⟩
  dsimp only at e₁ e₂ c d r k' o
  have new : Entry w'.1.1.1 w'.1.1.2 (J.holder i) { B with out := w'.1.1.2.out (J.holder i) B.run } :=
    ⟨o.known, o.le, o.used, L, (d L p).1, q.1, q.2.1, q.2.2.1, fun z hz => ⟨r, by
      rw [(table_eq c.hid c.known).1]; exact Option.some.inj (Eq.trans (Eq.symm hz) (d L p).2)⟩⟩
  subst e₁
  dsimp only
  refine tri_ends (fun p e e' => ?_) (by rw [e₂]; exact ⟨c.hid, c.known⟩) _
  rw [e₂]
  exact k'.set hB Frame.refl rfl new rfl e e'
theorem step (x : J.Calls) (nf : ∀ t m k y, x ≠ .inr (.fix t m k y)) : Tri (After st w) (Setup.host H a s hid streams x st) w := by
  rcases x with (z | z | z) | x
  · exact (tri_engine (Eng.hashes z)).map fun r q => by
      have e : r.2.1.1 = w.1.1 := q
      exact ⟨e ▸ k, rfl, e ▸ rfl, e ▸ rfl⟩
  · exact still (quiet_oracle z).map (Eng.any _ fun _ => ⟨k, rfl⟩)
  · exact still (quiet_oracle' z).map (Eng.any _ fun _ => ⟨k, rfl⟩)
  cases x
  exacts [absurd rfl (nf _ _ _ _), step_draw k _ _ _, step_start k _ _ _ _, step_root k _ _ _ _ _, step_list k _ _ _ _ _, step_round k _ _ _ _ _,
    step_ready k _ _ _ _ _, step_opens k _ _ _ _, step_pads k _ _ _ _ _, step_entry k _ _ _ _, step_fail k _ _ _ _, k.act _ _ _, step_run k _ _ _ _,
    step_audit k _ _ _ _, k.act _ _ _, step_account k _ _ _ _, step_answer k _ _ _ _, k.act _ _ _, step_close k _ _ _ _, step_drop k _ _ _ _ _, k.act _ _ _]
end Step

variable (J H a s) (μ : G.Streams)
theorem books (fit : J.Fits a.2) (_fits : G.Fits) : Books J H a s μ := by
  refine ⟨fun st w => Link st w.1.1.1 w.1.1.2, fun t => ⟨by simp [Setup.State.start, lowStart], fun _ => rfl, fun _ h => (h rfl).elim,
    fun _ _ _ h => by simp [Setup.State.start] at h, fun _ _ _ _ _ h => by simp [Setup.State.start] at h⟩, fun hid x st w k r hr => ?_,
    fun st w j p d T k => k.keep rfl rfl, fun st w k => ⟨k.fixed, k.known, fun j _ _ => k.store fit s μ j⟩⟩
  by_cases nf : ∀ t m k y, x ≠ .inr (.fix t m k y)
  · obtain ⟨q, e, h, h'⟩ := step k hid _ x nf r hr
    exact ⟨q, fun _ => ⟨e, Prod.ext (table_eq h h').1 (table_eq h h').2, h'⟩, fun _ => h'⟩
  push Not at nf
  obtain ⟨t, m, y, z, rfl⟩ := nf
  simp only [Setup.host] at hr
  split_ifs at hr with n
  · refine (tri_engine (w := w) (c := .inr (.fix t m)) (Q := fun r => r.2 = (w.1.1.1, { w.1.1.2 with known := some (w.1.1.2.known.getD (t, m)) }))
      rfl).map (P' := fun r => Link r.1.2 r.2.1.1.1 r.2.1.1.2 ∧ _ ∧ _) (fun r q => ?_) r hr
    dsimp only at q
    exact ⟨q ▸ k.fix n _ _, fun c => (c n).elim, fun c => (c _ _ _ _ rfl).elim⟩
  · cases mem_lawWith_pure.1 hr
    exact ⟨k, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩

variable {H a s} in
/-- The batches with the private oracles are the host below. -/
theorem mean_batches (p : J.Code α) (φ : α → ℝ≥0∞) : mean (J.batches (aside J.laws p)) φ =
    mean (unif (J.E.Table × J.extra.Marks)) fun t => mean (lawWith (low J) p (lowStart J t)) fun r => φ r.1 := by
  rw [Setup.batches, mean_bind]
  refine mean_congr _ fun t _ => ?_
  rw [Env.mean_law]
  simp only [Extra.beside, SeedEngine.Setting.oracle, Env.random, mean_map, mean_pure, mean_lawWith_map, mean_lawWith_serve]
  refine (SlotRuns.Proof.Hop.mean_aside _ _ _ _ fun r => φ r.1).trans ?_
  congr 2
  funext x u
  rcases x with (c | c) | z
  · rfl
  · simp only [SlotRuns.Proof.beside, under, lawWith_pure, PMF.pure_map, low]
    rfl
  · rfl

theorem described : Described := fun H Γ G J a s hid α B fit fits r hr j hj n => by
  obtain ⟨I, start, step, -, use⟩ := books J H a s hid fit fits
  by_contra c
  have zero : mean (J.batches (aside J.laws (do
      let r ← B.serve (Setup.host H a s hid (Setup.reads hid)) (Setup.State.start J)
      (r.2, ·) <$> Setup.tables))) (fun y => ind (y = r)) = 0 := by
    rw [mean_batches]
    refine le_antisymm (mean_le _ fun t _ => mean_le _ fun y hy => (ind_neg ?_).le) zero_le
    rintro rfl
    obtain ⟨u, hu, hy⟩ := mem_lawWith_seq.1 hy
    have k := lawWith_serve_inv (Inv := I) (fun x st w k r hr => (step hid x st w k r hr).1) B (start t) u hu
    rw [lawWith_map, tables, lawWith_call, PMF.mem_support_map_iff] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    cases (PMF.mem_support_pure_iff _ _).1 hv
    exact c ((use _ _ k).2.2 j hj n)
  rw [mean_ind_eq] at zero
  exact hr zero
end ExactSeeds.Robust.Join.Proof.Acc
