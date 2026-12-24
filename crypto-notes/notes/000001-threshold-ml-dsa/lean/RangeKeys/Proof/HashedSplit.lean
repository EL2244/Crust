import RangeKeys.Proof.HashedEuf
import RangeKeys.Proof.ListsSplit
/-! # With digests as names: a win is a forged vouch, a clash of digests, or a win under a vouch of a session on the list -/
noncomputable section
namespace RangeKeys.Hashed
open Common Common.Hop ShortLived RangeKeys.Lists Classical Finset Function
open scoped ENNReal
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {α β : Type}

/-! ## What the records show -/
/-- A record names a list that is not sound, or the session and the place that made it. -/
def Front.Backs (u : Front B) (e : Entry B) : Prop := (e.origin = none → Foreign e.x) ∧ ∀ κ i, e.origin = some (κ, i) →
  ∃ x, u.opened κ = some x ∧ e.x = .inl x.1 ∧ e.terms = x.2.1 ∧ x.1.1 i = some e.j
def Front.Good (u : Front B) : Prop := ∀ e ∈ u.signed, u.Backs e
/-- The string is no vouch, or a record of identity `j` holds it. -/
def Front.May (u : Front B) (j : Fin B.n) (m : Bytes) : Prop := Free B m ∨ ∃ e ∈ u.signed, e.j = j ∧ m = B.str e.lid e.pk e.terms
theorem begin_signed (u : Front B) (κ x) : (u.begin κ x).signed = u.signed := by unfold Front.begin; split <;> rfl
theorem good_begin {u : Front B} (h : u.Good) (κ x) : (u.begin κ x).Good := by
  unfold Front.begin; split
  · rename_i z
    refine fun e he => ⟨(h e he).1, fun k i o => ?_⟩
    obtain ⟨y, h1, h2⟩ := (h e he).2 k i o
    exact ⟨y, by rw [← h1]; exact update_of_ne (by rintro rfl; rw [z.1] at h1; cases h1) _ _, h2⟩
  · exact h
theorem good_cons {u : Front B} (h : u.Good) {e : Entry B} (he : u.Backs e) : Front.Good { u with signed := e :: u.signed } :=
  fun e' m => (List.mem_cons.1 m).elim (fun q => q ▸ he) (h e')
theorem of_bind {u : Front B} {κ : Fin G.U} {i : Party G} {x j} (h : ((u.opened κ).bind fun x => (x.1.1 i).map (x, ·)) = some (x, j)) :
    u.opened κ = some x ∧ x.1.1 i = some j := by
  obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, h3, h4⟩ := Option.map_eq_some_iff.1 h2
  cases h4; exact ⟨h1, h3⟩

section
variable (j : Fin B.n) (sk : G.Γ.SK) (k : Ring B) (a : Rho × Mat)
def Allowed (u : Front B) (log : Log G) : Prop := u.Good ∧ ∀ m ∈ log.map Prod.fst, u.May j m
theorem logged_lots (p : Full.Code (bare G) (bareDealing X) α) (log) :
    Leaves (fun r => r.2 = log) ((lots (B := B) p).serve (logged j sk k) log) := by
  rw [lots, serve_via]
  exact leaves_serve_inv (I := (· = log)) (fun x s hs => by
    rw [serve_call]; exact RangeKeys.leaves_map _ fun _ => hs) p rfl
theorem logged_signs {u : Front B} {log} (h : Allowed j u log) (i x pk terms origin)
    (he : ∀ d, u.Backs ⟨i, x, d, pk, terms, origin⟩) : Leaves (fun r => Allowed j r.1.2 r.2)
      ((signs (fun y => named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m))) u i x pk terms origin).serve (logged j sk k) log) := by
  have more (d) (m) (z : u.May j m) : Front.May { u with signed := ⟨i, x, d, pk, terms, origin⟩ :: u.signed } j m :=
    z.imp_right fun ⟨e, e1, e2⟩ => ⟨e, .tail _ e1, e2⟩
  simp only [signs, named, serve_seq, serve_map, serve_call, logged, bind_map_left]
  refine leaves_any _ fun d => ?_
  split
  · rename_i e
    rw [Functor.map_map]
    refine RangeKeys.leaves_map _ fun σ => ⟨good_cons h.1 (he d), fun m hm => ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact .inr ⟨_, .head _, e, rfl⟩
    · exact more d m (h.2 m hm)
  · rw [Functor.map_map]
    exact RangeKeys.leaves_map _ fun σ => ⟨good_cons h.1 (he d), fun m hm => more d m (h.2 m hm)⟩
theorem logged_step (x : Move B X) (s : State B) (log) (h : Allowed j s.toFront log) :
    Leaves (fun r => Allowed j r.1.2.toFront r.2) ((host a x s).serve (logged j sk k) log) := by
  have upper {β : Type} (p : Full.Code (bare G) (bareDealing X) β) (f : β → x.Reply × State B) (hf : ∀ b, (f b).2.toFront = s.toFront) :
      Leaves (fun r => Allowed j r.1.2.toFront r.2) ((f <$> lots p).serve (logged j sk k) log) := by
    rw [serve_map]; exact RangeKeys.leaves_bind (logged_lots j sk k p log) fun r hr => by
      show Allowed j (f r.1).2.toFront r.2
      rw [hf, hr]; exact h
  cases x with
  | hash x => exact upper _ _ fun _ => rfl
  | commit | draw => exact upper _ _ fun _ => rfl
  | name x => exact fun _ => h
  | «open» x => exact fun _ d => ⟨good_begin h.1 _ _, fun m hm => by
      have := h.2 m hm
      unfold Front.May at this ⊢
      rwa [show (s.begin (B.index d) x).signed = s.signed from begin_signed ..]⟩
  | turn κ S t => simp only [host]; split; exacts [upper _ _ fun _ => rfl, h]
  | vouch κ i pk =>
    simp only [host]; split
    · rename_i x l o
      split
      · rw [serve_map]
        exact RangeKeys.leaves_bind (logged_signs j sk k h _ _ _ _ _ fun d =>
          ⟨nofun, fun κ' i' e => by cases e; exact ⟨x, (of_bind o).1, rfl, rfl, (of_bind o).2⟩⟩) fun _ => id
      · exact h
    · exact h
  | other i x pk terms =>
    simp only [host]; split
    · rename_i z
      rw [serve_map]
      exact RangeKeys.leaves_bind (logged_signs j sk k h _ _ _ _ _ fun d => ⟨fun _ => z, nofun⟩) fun _ => id
    · exact h
  | sign i m =>
    simp only [host]; split
    · rename_i may
      simp only [serve_map, serve_call, logged]; split
      · rw [Functor.map_map]
        refine RangeKeys.leaves_map _ fun σ => ⟨h.1, fun m' hm => ?_⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · exact .inl may
        · exact h.2 m' hm
      · rw [Functor.map_map]; exact RangeKeys.leaves_map _ fun _ => h
    · exact h
theorem logged_run (p : Prog (Move B X) Move.Reply α) :
    Leaves (fun r => Allowed j r.1.2.toFront r.2) ((p.serve (host a) .empty).serve (logged j sk k) []) := by
  rw [serve_serve_pair]
  refine RangeKeys.leaves_bind (leaves_serve_inv (I := fun u : State B × Log G => Allowed j u.1.toFront u.2)
    (fun x u hu => ?_) p ⟨fun _ hm => by simp [State.empty] at hm, fun _ hm => by simp at hm⟩) fun _ => id
  exact RangeKeys.leaves_bind (logged_step j sk k a x u.1 u.2 hu) fun _ => id
end
theorem host_good (a : Rho × Mat) (x : Move B X) {s : State B} (h : s.toFront.Good) : Leaves (fun r => r.2.toFront.Good) (host a x s) := by
  have sg (i x pk terms origin) (he : ∀ d, s.toFront.Backs ⟨i, x, d, pk, terms, origin⟩) : Leaves (fun r => r.2.Good)
      (signs (fun y => named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront i x pk terms origin) :=
    fun d _ => good_cons h (he d)
  cases x with
  | hash | commit | draw | name => exact RangeKeys.leaves_map _ fun _ => h
  | «open» x => exact fun _ _ => good_begin h _ _
  | turn κ S t => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => h, h]
  | vouch κ i pk =>
    simp only [host]; split
    · rename_i x l o
      split
      · exact RangeKeys.leaves_bind (sg _ _ _ _ _ fun d =>
          ⟨nofun, fun κ' i' e => by cases e; exact ⟨x, (of_bind o).1, rfl, rfl, (of_bind o).2⟩⟩) fun _ => id
      · exact h
    · exact h
  | other i x pk terms =>
    simp only [host]; split
    · rename_i z; exact RangeKeys.leaves_bind (sg _ _ _ _ _ fun d => ⟨fun _ => z, nofun⟩) fun _ => id
    · exact h
  | sign i m => simp only [host]; split; exacts [RangeKeys.leaves_map _ fun _ => h, h]

/-! ## The split at the end of a run -/
theorem filled_iff (κ κ' : Fin G.U) (S : Finset (Party G)) (i) : (B.inner κ S).Filled i ↔ (B.inner κ' S).Filled i := by
  rw [Listing.Filled, Listing.Filled, Listing.perm, Listing.perm, bad_mark, bad_mark]
/-- The card holds a vouch of identity `j` on a string that `j` may not sign. -/
def Unvouched (f : Forgery B) (d : Dig) (u : Front B) (j : Fin B.n) : Prop :=
  f.L.1 (f.who (f.slot j)) = some j ∧ ¬ u.May j (B.str d f.pk f.terms)
theorem split_win (h : B.Fit E w) {f : Forgery B} (d : Dig) {u : Front B} (hu : u.Good) (hL : f.L.Sound) :
    (∃ j ∈ (univ : Finset (Fin B.n)), Unvouched f d u j) ∨ (∃ e ∈ u.signed, e.lid = d ∧ e.x ≠ .inl f.L) ∨
      ∃ e ∈ u.signed, u.Fits f e := by
  have fit := pool_fit h fun _ => ∅
  obtain ⟨n, hn⟩ := some_unfilled fit (B.inner (B.index 0) f.L.bad) f.who
  obtain ⟨j, hj⟩ : ∃ j, f.L.1 (f.who n) = some j := Option.ne_none_iff_exists'.1 fun c =>
    hn (turn_bad fit (mark_sound _ hL.1) _ (by rw [bad_mark]; exact mem_filter.2 ⟨mem_univ _, c⟩))
  by_cases may : u.May j (B.str d f.pk f.terms)
  · rcases may with c | ⟨e, he, ej, c⟩
    · exact absurd rfl (c _ _ _)
    obtain ⟨c1, c2, c3⟩ := h.names _ _ _ _ _ _ c
    by_cases q : e.x = .inl f.L
    swap; · exact .inr (.inl ⟨e, he, c1.symm, q⟩)
    obtain ⟨⟨κ, i⟩, o⟩ := Option.ne_none_iff_exists'.1 fun o => (hu e he).1 o _ q hL
    obtain ⟨⟨L, terms, more⟩, x1, x2, x3, x4⟩ := (hu e he).2 κ i o
    obtain rfl : f.L = L := Sum.inl.inj (q.symm.trans x2)
    obtain rfl : f.terms = terms := c3.trans x3
    obtain rfl : i = f.who n := hL.2 _ _ _ (ej ▸ x4) hj
    exact .inr (.inr ⟨e, he, κ, _, more, o, x1, fun z => hn ((filled_iff ..).1 z), c2.symm⟩)
  · have ex : ∃ i, f.L.1 (f.who i) = some j := ⟨n, hj⟩
    exact .inl ⟨j, mem_univ _, by rw [Forgery.slot, dif_pos ex]; exact ex.choose_spec, may⟩

/-! ## At fixed oracles -/
def hashIn (g : (z : Point B X) → z.Ans) : (x : Bytes) → Out := fun x => g (.inl (.h x))
def lidIn (g : (z : Point B X) → z.Ans) (f : Forgery B) : Dig := g (.inr (.list (.inl f.L)))
theorem fixed_onH (g : (z : Point B X) → z.Ans) (p : P α) : fixed g (onH p) = fixed (V := fun _ => Out) (hashIn g) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
theorem mean_lid (g : (z : Point B X) → z.Ans) (f : Forgery B) (φ) :
    mean (fixed g (call (Sum.inr (Name.list (.inl f.L))) : Code B X Dig)) φ = φ (lidIn g f) := mean_pure _ _
section
variable (H : Bytes → Out) (a : Rho × Mat) (pub : Fin B.n → G.Γ.PK) (f : Forgery B) (d : Dig)
/-- The verdicts on the vouches of a card. -/
def verdicts (n : Fin G.D) : PMF Prop := fixed (V := fun _ => Out) H ((f.L.1 (f.who n)).elim (pure True) fun j =>
  G.Γ.verify (pub j) (B.str d f.pk f.terms) (f.vouches n))
def Passed (card : Fin G.D → Prop) : Prop := f.L.Sound ∧ (∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧
  ∀ b ∈ f.sigs.map (Valid H f.pk f.msg), b
theorem mean_passes (φ) : mean (fixed (V := fun _ => Out) H (passes a pub f d)) φ =
    mean (each G.D (verdicts H pub f d)) fun card => φ (Passed H a f card) := by
  rw [passes, mean_fixed_bind, fixed_each']
  refine congrArg _ (funext fun card => ?_)
  rw [mean_fixed_bind, fixed_mapM (φ := Valid H f.pk f.msg) _ (fun _ => rfl), mean_pure]; exact mean_pure _ _
end
/-- The identity keys, the adversary's output and the last state. -/
def middle (a : Rho × Mat) (𝒜 : Adversary B X) : Code B X (Ring B × Forgery B × State B) := do
  let k ← each B.n fun _ => onH G.Γ.keygen
  (k, ·) <$> ((𝒜 (a, fun i => (k i).1)).serve (host a) .empty).via (below fun i => (k i).2)
theorem middle_good (a : Rho × Mat) (𝒜 : Adversary B X) : Leaves (fun r => r.2.2.toFront.Good) (middle a 𝒜) :=
  leaves_any _ fun _ => RangeKeys.leaves_bind (leaves_via (leaves_serve_inv (I := fun s : State B => s.toFront.Good)
    (fun x _ h => host_good a x h) _ fun _ hm => by simp [State.empty] at hm) _) fun _ => id
variable (g : (z : Point B X) → z.Ans) (𝒜 : Adversary B X)
/-- The mean of `φ` over the matrix, the run and the verdicts on the vouches. -/
def overRun (φ : Rho × Mat → Forgery B → State B → (Fin G.D → Prop) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (fixed g (middle a 𝒜)) fun r =>
    mean (each G.D (verdicts (hashIn g) (fun i => (r.1 i).1) r.2.1 (lidIn g r.2.1))) (φ a r.2.1 r.2.2)
theorem over_game : mean (fixed g (game 𝒜)) ind = overRun g 𝒜 fun a f s card =>
    ind ((Passed (hashIn g) a f card ∧ #(s.held a f) < f.sigs.length) ∨ s.clash) := by
  simp only [game, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_onH, mean_passes,
    Hop.fixed_pure, mean_pure]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_lid g _ _)))
theorem over_event (Ev : Ending B → Prop) : mean (fixed g (Ev <$> run 𝒜)) ind = overRun g 𝒜 fun a f s card =>
    ind (Ev ⟨a, f, lidIn g f, Passed (hashIn g) a f card, s⟩) := by
  simp only [run, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_onH, mean_passes,
    Hop.fixed_pure, mean_pure]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => mean_lid g _ _)))
theorem over_euf (j : Fin B.n) : (overRun g 𝒜 fun _ f s card => ind (card (f.slot j) ∧ Unvouched f (lidIn g f) s.toFront j)) ≤
    mean (fixed g (eufGame 𝒜 j)) ind := by
  simp only [eufGame, lidOf, overRun, middle, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_each']
  rw [mean_comm (fixed g (onH G.Γ.keygen))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ j]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun i => (update k j k₀ i).1) = update (fun i => (k i).1) j k₀.1 := funext fun i => by
    by_cases e : i = j
    · subst e; simp
    · simp [e]
  rw [← logged_fst j k k₀ _ [], mean_fixed_map, pub]
  refine mean_mono _ fun r hr => ?_
  have al := (fixed_leaves g (logged_run j k₀.2 k a _) r hr).2
  refine le_of_le_of_eq ?_ (mean_lid g _ _).symm
  rw [mean_coord _ (r.1.1.slot j) fun v => ind (v ∧ Unvouched r.1.1 (lidIn g r.1.1) r.1.2.toFront j), fixed_onH]
  by_cases u : Unvouched r.1.1 (lidIn g r.1.1) r.1.2.toFront j
  · rw [verdicts, u.1, Option.elim_some, update_self]
    exact mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, fun c => u.2 (al _ c)⟩
  · exact (mean_le _ fun v _ => (ind_neg fun h => u h.2).le).trans zero_le
theorem splits : Splits := by
  intro G B X E w h 𝒜
  have key := averaged_sum Point.law univ (game 𝒜) (eufGame 𝒜) ((fun r => r.Clash ∨ r.Kept) <$> run 𝒜) (pure false) fun g => by
    rw [over_game, over_event]
    refine le_trans ?_ (le_add_right (add_le_add (sum_le_sum fun j _ => over_euf g 𝒜 j) le_rfl))
    simp only [overRun, ← mean_sum, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => mean_mono _ fun card _ => ?_
    have hs := fixed_leaves g (middle_good a 𝒜) r hr
    refine (ind_mono fun x => ?_).trans ((ind_or_le ..).trans (add_le_add (ind_exists_mem_le ..) le_rfl))
    rcases x with x | x
    · rcases split_win h (lidIn g r.2.1) hs x.1.1 with ⟨j, hj, u⟩ | v | v
      · exact .inl ⟨j, hj, x.1.2.1 _, u⟩
      · exact .inr (.inl (.inr v))
      · exact .inr (.inr ⟨x.1, v, x.2⟩)
    · exact .inr (.inl (.inl x))
  have ne {α : Type} (p : PMF α) (x) : p x ≠ ⊤ := PMF.apply_ne_top _ _
  have s : ∑ j, lazy Point.law (eufGame 𝒜 j) (fun _ => none) True ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ne _ _
  have z : lazy (Point.law (B := B) (X := X)) (pure false) (fun _ => none) true = 0 := by simp [lazy_pure]
  have both : lazy Point.law ((fun r => r.Clash ∨ r.Kept) <$> run 𝒜) (fun _ => none) True ≤
      lazy Point.law (Ending.Clash <$> run 𝒜) (fun _ => none) True + lazy Point.law (Ending.Kept <$> run 𝒜) (fun _ => none) True := by
    simp only [lazy_map, ← mean_ind_true, mean_map, ← mean_add]
    exact mean_mono _ fun _ _ => ind_or_le ..
  rw [z, add_zero] at key
  have := toReal_le_add s (ENNReal.add_ne_top.2 ⟨ne _ _, ne _ _⟩) (key.trans (add_le_add le_rfl both))
  rw [ENNReal.toReal_sum fun _ _ => ne _ _, ENNReal.toReal_add (ne _ _) (ne _ _), ← add_assoc] at this
  refine this.trans (le_of_eq ?_)
  rw [forged, odds, odds]
  congr 2
  exact sum_congr rfl fun j _ => (euf_eq 𝒜 j).symm
end RangeKeys.Hashed
