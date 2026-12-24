import NunatakCores.Wire.Proof.Frame
/-! # A message of the reduction, beside hidden keys and kept entries -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile} {Γ : Parties} {R : Rings Γ} {C' : Finset Γ.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
variable {k bad : Γ.Party → R.Keys} {s s' : Base p Γ} {M : Notes p R}

/-- The book holds the call behind a message. -/
def Sent (B : Book p Γ) (i : Γ.Party) : Label p → Prop
  | .top a m => B.tops a i = some m
  | .block a b v => B.opens a b i = some v
  | .nonce a v => B.opens a p.slots i = some v
  | .release a .. => i ∈ B.sent a ∧ ∃ m, B.tops a i = some m
def Noted (B : Book p Γ) (M : Notes p R) : Prop := ∀ l i, i ∈ M.who l → Sent B i l
theorem Sent.grows {B B' : Book p Γ} (w : Grows B B') {i} {l : Label p} (h : Sent B i l) : Sent B' i l := by
  cases l with
  | top => exact w.tops _ _ _ h
  | block | nonce => exact w.opens _ _ _ _ h
  | release => exact ⟨w.sent _ h.1, h.2.imp fun _ => w.tops _ _ _⟩
theorem Sent.top (f : Fine Q g key s) {i} {l : Label p} (h : Sent s.1 i l) : s.1.tops l.attempt i ≠ none := by
  cases l with
  | top => exact h.trans_ne nofun
  | block | nonce => exact (f.inv.sound.opens _ _ _ _ h).1.1.trans_ne nofun
  | release => exact h.2.elim fun _ e => e.trans_ne nofun
theorem Sent.crew (f : Fine Q g key s) {i} {l : Label p} (h : Sent s.1 i l) : ∃ r, s.1.At l.attempt.1 r ∧ i ∈ Γ.honest r.crew := by
  obtain ⟨r, a, b, -⟩ := f.inv.sound.joined i l.attempt.1 (by rw [f.inv.sound.tops _ _ (h.top f)]; nofun)
  exact ⟨r, a, b⟩
theorem Sent.mem (f : Fine Q g key s) {i} {l : Label p} (h : Sent s.1 i l) : i ∈ crowd s.1 l := by
  obtain ⟨r, a, b⟩ := h.crew f; rwa [crowd_at a]

variable (R) in
/-- The entries that signers keep while a label is open. -/
abbrev Cells := Name × Told → Γ.Party → Tag R
variable (C' key k s M)
/-- The part of a term that reads the values. -/
def bare (l : Label p) (i : Γ.Party) : l.Msg R :=
  s.1.requests[l.attempt.1]?.elim 0 fun r => term C' r.crew i {} (values key k 0 s l.attempt) l
def truths (a : Name) (c : Chal) : Tagged := trueValues key.2 (topBits s a) (s.2.2.draw s.2.1 a) c
def keptOf (h : Cells R) : Kept R := fun a v j => if j ∈ M.who (.nonce a v) then
  if crowd s.1 (.nonce a v) ⊆ M.who (.nonce a v) then R.tag (k j) (truths key s a v.chal) - (M.excess (.nonce a v)).2 j else h (a, v) j else 0
def lift (K : Kept R) : (l : Label p) → l.Msg R
  | .nonce a v => (0, K a v)
  | _ => 0
/-- The state of the links, from the notes and the hidden values. -/
def hid (h : Cells R) : Gaps p R :=
  ⟨M.who, fun l => M.excess l + lift (keptOf key k s M h) l - ∑ i ∈ M.who l, bare C' key k s l i, keptOf key k s M h⟩
def noted (j : Γ.Party) (l : Label p) (known y : l.Msg R) : Notes p R :=
  ⟨update M.who l (insert j (M.who l)), update M.excess l (M.excess l + y - known)⟩
variable {C' key k s M}

theorem values_keep (f : Fine Q g key s) (w : Keeps s s') {l : Label p} {i} (hi : Sent s.1 i l) : crowd s'.1 l = crowd s.1 l ∧
    s'.2.2.draw s'.2.1 l.attempt = s.2.2.draw s.2.1 l.attempt ∧ topBits s' l.attempt = topBits s l.attempt := by
  have ρ := f.rounded _ _ (hi.top f)
  exact ⟨crowd_stays w.requests (hi.mem f), (w.draw _ ρ).1,
    by rw [topBits, topBits, (w.draw _ ρ).1, (w.draw _ ρ).2, roundOf_congr (w.rounds _ ρ)]⟩
theorem bare_keeps (f : Fine Q g key s) (w : Keeps s s') {l : Label p} {i} (hi : Sent s.1 i l) (j) : bare C' key k s' l j = bare C' key k s l j := by
  obtain ⟨r, a, -⟩ := hi.crew f
  obtain ⟨-, e2, e3⟩ := values_keep f w hi
  rw [bare, bare, show s.1.requests[_]? = _ from a, show s'.1.requests[_]? = _ from w.requests _ _ a]
  exact congrArg (term C' r.crew j {} · l) (show shared _ _ _ (topBits s' _) _ = shared _ _ _ (topBits s _) _ by rw [e2, e3])
theorem hid_keeps (f : Fine Q g key s) (w : Keeps s s') (n : Noted s.1 M) (h) : hid C' key k s' M h = hid C' key k s M h := by
  have kept : keptOf key k s' M h = keptOf key k s M h := by
    funext a v j
    by_cases e : j ∈ M.who (.nonce a v)
    · obtain ⟨e1, e2, e3⟩ := values_keep f w (n _ _ e)
      simp only [Label.attempt] at e2 e3
      simp only [keptOf, e1, truths, e2, e3]
    · simp only [keptOf, if_neg e]
  rw [hid, hid, kept]
  congr 1; funext l; congr 1
  exact sum_congr rfl fun i hi => bare_keeps f w (n l i hi) i
/-- A cell is read only while its label is open. -/
theorem hid_cell {a v} (e : M.who (.nonce a v) = ∅ ∨ crowd s.1 (.nonce a v) ⊆ M.who (.nonce a v)) (h : Cells R) (y) :
    hid C' key k s M (update h (a, v) y) = hid C' key k s M h := by
  have : keptOf key k s M (update h (a, v) y) = keptOf key k s M h := by
    funext a' v' j
    by_cases z : (a', v') = (a, v)
    · cases z; rcases e with e | e <;> simp [keptOf, e]
    · simp only [keptOf, update_of_ne z]
  rw [hid, hid, this]
theorem shown_lift {j} {l : Label p} {K : Kept R} {y : l.Msg R} (h : ∀ a v, l = .nonce a v → K a v j = 0) :
    l.shown j y + lift (l.keep j K y) l = y + lift K l := by
  cases l with
  | nonce a v =>
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases z : i = j
    · subst z; simp [Label.shown, Label.keep, lift, h a v rfl]
    · simp [Label.shown, Label.keep, lift, z]
  | _ => rfl
theorem lift_keep {j} {l l' : Label p} {K : Kept R} {y : l.Msg R} (e : l' ≠ l) : lift (l.keep j K y) l' = lift K l' := by
  cases l' with
  | nonce a' v' =>
    cases l with
    | nonce a v =>
      by_cases z : a' = a
      · subst z; simp only [lift, Label.keep, update_self]; rw [update_of_ne (by rintro rfl; exact e rfl)]
      · simp only [lift, Label.keep, update_of_ne z]
    | _ => rfl
  | _ => rfl
theorem hid_sent {j} {l : Label p} (hj : j ∉ M.who l) {known y : l.Msg R} {h h'}
    (kept : keptOf key k s (noted M j l known (l.shown j y)) h' = l.keep j (keptOf key k s M h) y) :
    hid C' key k s (noted M j l known (l.shown j y)) h' = ⟨update M.who l (insert j (M.who l)),
      update (hid C' key k s M h).gap l ((hid C' key k s M h).gap l + y - (bare C' key k s l j + known)), l.keep j (keptOf key k s M h) y⟩ := by
  rw [hid, kept]
  congr 1; funext l'
  by_cases e : l' = l
  · subst e
    have : l'.shown j y + lift (l'.keep j (keptOf key k s M h) y) l' = y + lift (keptOf key k s M h) l' :=
      shown_lift fun a v e => if_neg (e ▸ hj)
    simp only [noted, hid, update_self, sum_insert hj]
    rw [eq_sub_of_add_eq this]; abel
  · simp only [noted, hid, update_of_ne e, lift_keep e]
theorem keptOf_other {j} {l : Label p} {known y : l.Msg R} {a v} (e : .nonce a v ≠ l) (h) :
    keptOf key k s (noted M j l known y) h a v = keptOf key k s M h a v := by
  funext i; simp only [keptOf, noted, update_of_ne e]
/-- Kept entries after a message on a nonce, from their values under its label. -/
theorem keptOf_nonce {j a v known y} {h h' : Cells R} (out : ∀ c, c ≠ (a, v) → h' c = h c)
    (own : keptOf key k s (noted M j (.nonce a v) known (Label.shown j (.nonce a v) y)) h' a v = update (keptOf key k s M h a v) j (y.2 j)) :
    keptOf key k s (noted M j (.nonce a v) known (Label.shown j (.nonce a v) y)) h' = Label.keep j (keptOf key k s M h) (.nonce a v) y := by
  funext a' v'
  by_cases z : (a', v') = (a, v)
  · cases z; simp only [Label.keep, update_self, own]
  · rw [keptOf_other (by rintro ⟨⟩; exact z rfl)]
    have : Label.keep j (keptOf key k s M h) (.nonce a v) y a' v' = keptOf key k s M h a' v' := by
      by_cases e : a' = a
      · subst e; simp only [Label.keep, update_self]; exact update_of_ne (by rintro rfl; exact z rfl) ..
      · simp only [Label.keep, update_of_ne e]
    rw [this]; funext i; simp only [keptOf, out _ z]

/-- Each cell of a label with a message may be drawn anew. -/
def Fresh (η : PMF (Cells R)) (M : Notes p R) : Prop := ∀ a v, M.who (.nonce a v) ≠ ∅ → again η (a, v) = η
/-- The premises of the claims. -/
structure Given (R : Rings Γ) (C' : Finset Γ.Party) (ε : ℝ) : Prop where (ok : Γ.Ok) (rings : R.Ok ε) (sub : Γ.C ⊆ C') (card : #C' = Γ.f)

theorem send_fake (G : Given R C' ε) (f : Fine Q g key s) (n : Noted s.1 M) {η} (fr : Fresh η M) (N : Named R) {j} {l : Label p}
    (sent : Sent s.1 j l) {z} (hz : ∀ a v ψ, l = .release a v ψ → (∀ i ∈ crowd s.1 l, i ∈ s.1.sent a) → z = (s.2.2.draw s.2.1 a).release) :
    ∃ η', (∀ m ∈ (fake C' bad N s.1 M z j l).support, Noted s.1 m.2 ∧ Fresh η' m.2 ∧ j ∈ m.2.who l ∧ ∀ l', M.who l' ⊆ m.2.who l') ∧
      ∀ k, (∀ i ∈ Γ.C, k i = bad i) → ∀ F, mean η (fun h => mean (postOn Gaps.send C' key k N s (hid C' key k s M h) j l) F) =
        mean (fake C' bad N s.1 M z j l) fun m => mean η' fun h => F (m.1, hid C' key k s m.2 h) := by
  obtain ⟨r, hr, hj⟩ := sent.crew f
  have cr := crowd_at hr
  simp only [fake, postOn, show s.1.requests[_]? = _ from hr, Option.elim, Gaps.send, show ∀ k h, (hid C' key k s M h).who = M.who from fun _ _ => rfl]
  by_cases new : j ∈ M.who l
  · simp only [mem_sdiff, new, not_true, and_false, if_false, mean_pure]
    exact ⟨η, fun m hm => by rw [(PMF.mem_support_pure_iff _ _).1 hm]; exact ⟨n, fr, new, fun _ => le_rfl⟩, fun _ _ _ => rfl⟩
  simp only [if_pos (mem_sdiff.2 ⟨hj, new⟩), mean_map]
  set known := term C' r.crew j N { zeta := -N.theta } l
  have next {η'} (fr' : ∀ y, Fresh η' (noted M j l known y)) (m) (hm : ∃ y, m = ((some ⟨l, y⟩ : Option (Message p R)), noted M j l known y)) :
      Noted s.1 m.2 ∧ Fresh η' m.2 ∧ j ∈ m.2.who l ∧ ∀ l', M.who l' ⊆ m.2.who l' := by
    obtain ⟨y, rfl⟩ := hm
    refine ⟨fun l' i hi => ?_, fr' y, by simp [noted], fun l' => ?_⟩ <;> by_cases e : l' = l
    · subst e; simp only [noted, update_self, mem_insert] at hi; exact hi.elim (· ▸ sent) (n _ _)
    · simp only [noted, update_of_ne e] at hi; exact n _ _ hi
    · subst e; simp only [noted, update_self]; exact subset_insert _ _
    · simp only [noted, update_of_ne e]; exact le_rfl
  have mem {y : l.Msg R → l.Msg R} (m) (hm : m ∈ ((unif (l.Msg R)).map fun u => ((some ⟨l, y u⟩ : Option (Message p R)), noted M j l known (y u))).support) :
      ∃ y, m = ((some ⟨l, y⟩ : Option (Message p R)), noted M j l known y) := by
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm; exact ⟨_, rfl⟩
  have own (k : Γ.Party → R.Keys) (i) : bare C' key k s l i = term C' r.crew i {} (values key k 0 s l.attempt) l := by
    rw [bare, show s.1.requests[_]? = _ from hr]; rfl
  have split (k : Γ.Party → R.Keys) : term C' r.crew j N (values key k N.theta s l.attempt) l = bare C' key k s l j + known := by
    rw [own]; exact term_split ..
  have all (last : (Γ.honest r.crew).erase j ⊆ M.who l) : ∀ i ∈ Γ.honest r.crew, Sent s.1 i l := fun i hi => by
    by_cases e : i = j
    exacts [e ▸ sent, n _ _ (last (mem_erase.2 ⟨e, hi⟩))]
  have full (last : (Γ.honest r.crew).erase j ⊆ M.who l) : insert j (M.who l) = Γ.honest r.crew :=
    Subset.antisymm (insert_subset hj fun i hi => cr ▸ (n _ _ hi).mem f) (subset_insert_iff.2 last)
  have ends (last : (Γ.honest r.crew).erase j ⊆ M.who l) (k : Γ.Party → R.Keys) (h) : bare C' key k s l j + known - (hid C' key k s M h).gap l =
      total r.crew key.2 k (topBits s l.attempt) (s.2.2.draw s.2.1 l.attempt) l + (known - M.excess l) - lift (keptOf key k s M h) l := by
    rw [← sum_terms G.ok G.rings G.sub G.card, ← full last, sum_insert new]
    simp only [hid, own, values, topBits]; abel
  simp only [split]
  have plain (no : ∀ a v, .nonce a v ≠ l) (same : ∀ y (K : Kept R), l.keep j K y = K ∧ lift K l = 0)
      (op : (Γ.honest r.crew).erase j ⊆ M.who l → ∀ (k : Γ.Party → R.Keys) rest u, opened bad s.1 r.crew z l rest u =
        total r.crew key.2 k (topBits s l.attempt) (s.2.2.draw s.2.1 l.attempt) l + rest) (k : Γ.Party → R.Keys) (F : Option (Message p R) × Gaps p R → ℝ≥0∞) :
      mean η (fun h => mean (unif (l.Msg R)) fun u =>
        let y := if (Γ.honest r.crew).erase j ⊆ M.who l then bare C' key k s l j + known - (hid C' key k s M h).gap l else u
        F (some ⟨l, l.shown j y⟩, ⟨update M.who l (insert j (M.who l)),
          update (hid C' key k s M h).gap l ((hid C' key k s M h).gap l + y - (bare C' key k s l j + known)), l.keep j (hid C' key k s M h).kept y⟩)) =
      mean (unif (l.Msg R)) fun u => mean η fun h =>
        let y := l.shown j (if (Γ.honest r.crew).erase j ⊆ M.who l then opened bad s.1 r.crew z l (known - M.excess l) u else u)
        F (some ⟨l, y⟩, hid C' key k s (noted M j l known y) h) := by
    rw [mean_comm]
    refine mean_congr _ fun u _ => mean_congr _ fun h _ => ?_
    have : (if (Γ.honest r.crew).erase j ⊆ M.who l then opened bad s.1 r.crew z l (known - M.excess l) u else u) =
        if (Γ.honest r.crew).erase j ⊆ M.who l then bare C' key k s l j + known - (hid C' key k s M h).gap l else u := by
      split_ifs with last
      · rw [op last k, ends last, (same 0 _).2, sub_zero]
      · rfl
    simp only [this]
    rw [hid_sent new (h := h) (by rw [(same _ _).1]; funext a v; exact keptOf_other (no a v) h)]; rfl
  have still (no : ∀ a v, .nonce a v ≠ l) (y) : Fresh η (noted M j l known y) := fun a v e => fr a v (by simpa only [noted, update_of_ne (no a v)] using e)
  cases l with
  | top a m =>
    exact ⟨η, fun m hm => next (still nofun) m (mem m hm), fun k _ => plain nofun (fun _ _ => ⟨rfl, rfl⟩)
      (fun last k rest u => congrArg (· + rest) (f.top_true hr (all last))) k⟩
  | block a b v =>
    refine ⟨η, fun m hm => next (still nofun) m (mem m hm), fun k _ => plain nofun (fun _ _ => ⟨rfl, rfl⟩)
      (fun last k rest u => congrArg (· + rest) (funext fun i => ?_)) k⟩
    simp only [onSlot, total]; split_ifs with e
    exacts [f.low_true hr G.ok (all last) e _, rfl]
  | release a v ψ =>
    exact ⟨η, fun m hm => next (still nofun) m (mem m hm), fun k _ => plain nofun (fun _ _ => ⟨rfl, rfl⟩)
      (fun last k rest u => by rw [hz a v ψ rfl fun i hi => (all last i (cr ▸ hi)).1]; rfl) k⟩
  | nonce a v =>
    refine ⟨again η (a, v), fun m hm => next (fun y a' v' e => ?_) m (mem m hm), fun k hk F => ?_⟩
    · by_cases z : (a', v') = (a, v)
      · rw [z, again_again]
      · exact again_stays (fr a' v' (by simp only [noted] at e; rwa [update_of_ne (by rintro ⟨⟩; exact z rfl)] at e)) _
    have anew (φ : Gaps p R → ℝ≥0∞) : mean η (fun h => φ (hid C' key k s M h)) =
        mean η fun h => mean (unif (Γ.Party → Tag R)) fun y => φ (hid C' key k s M (update h (a, v) y)) := by
      by_cases e : M.who (.nonce a v) = ∅
      · simp only [hid_cell (.inl e), mean_const]
      · conv_lhs => rw [← fr a v e]
        rw [mean_again]
    refine (anew fun W => mean (unif ((Label.nonce a v).Msg R)) fun u =>
      let y := if (Γ.honest r.crew).erase j ⊆ M.who (.nonce a v) then bare C' key k s (.nonce a v) j + known - W.gap (.nonce a v) else u
      F (some ⟨.nonce a v, Label.shown j (.nonce a v) y⟩, ⟨update M.who (.nonce a v) (insert j (M.who (.nonce a v))),
        update W.gap (.nonce a v) (W.gap (.nonce a v) + y - (bare C' key k s (.nonce a v) j + known)), Label.keep j W.kept (.nonce a v) y⟩)).trans ?_
    simp only [mean_again]
    rw [mean_comm (unif ((Label.nonce a v).Msg R)) η]
    refine mean_congr _ fun h _ => ?_
    have shut : ¬ crowd s.1 (.nonce a v) ⊆ M.who (.nonce a v) := fun e => new (e (cr ▸ hj))
    have old (y i) : keptOf key k s M (update h (a, v) y) a v i = if i ∈ M.who (.nonce a v) then y i else 0 := by
      simp only [keptOf, if_neg shut, update_self]
    let Φ (m : (Label.nonce a v).Msg R) (y : Γ.Party → Tag R) :=
      F (some ⟨.nonce a v, m⟩, hid C' key k s (noted M j (.nonce a v) known m) (update h (a, v) y))
    by_cases last : (Γ.honest r.crew).erase j ⊆ M.who (.nonce a v)
    · simp only [if_pos last, mean_const]
      have closed (m) : crowd s.1 (.nonce a v) ⊆ (noted M j (.nonce a v) known m).who (.nonce a v) := by
        simp only [noted, update_self, full last, cr]; exact le_rfl
      have tr := f.all_true (a := a) hr G.ok (all last)
      let T : Γ.Party → Tag R := fun i => R.tag (k i) (truths key s a v.chal) + (known - M.excess (.nonce a v)).2 i
      have val (y i) : (bare C' key k s (.nonce a v) j + known - (hid C' key k s M (update h (a, v) y)).gap (.nonce a v)).2 i =
          (if i ∈ Γ.signers r.crew then R.tag (k i) (truths key s a v.chal) else 0) + (known - M.excess (.nonce a v)).2 i -
            if i ∈ M.who (.nonce a v) then y i else 0 := by
        rw [ends last, ← old]; rfl
      have shows (y u₁) : Label.shown j (.nonce a v) (bare C' key k s (.nonce a v) j + known - (hid C' key k s M (update h (a, v) y)).gap (.nonce a v)) =
          Label.shown j (.nonce a v) (opened bad s.1 r.crew z (.nonce a v) (known - M.excess (.nonce a v)) (u₁, T - y)) := by
        refine Prod.ext ?_ (funext fun i => ?_)
        · rw [ends last]; simp only [Label.shown, opened, Label.attempt, tr, total, lift, Prod.fst_sub, Prod.fst_add, sub_zero]
        · by_cases e : i = j
          · simp only [Label.shown, e, update_self]
          simp only [Label.shown, update_of_ne e, val, opened, Label.attempt, tr]
          by_cases hi : i ∈ Γ.honest r.crew
          · rw [if_pos hi, if_pos (mem_sdiff.1 hi).1, if_pos (last (mem_erase.2 ⟨e, hi⟩))]; rfl
          · rw [if_neg hi, if_neg (fun x => hi (full last ▸ mem_insert_of_mem x)), sub_zero]
            split_ifs with x
            exacts [by rw [hk i (by simpa [Parties.honest, x] using hi)]; rfl, rfl]
      let Ψ (u : Γ.Party → Tag R) := let m := Label.shown j (.nonce a v) (opened bad s.1 r.crew z (.nonce a v) (known - M.excess (.nonce a v)) (0, u))
        F (some ⟨.nonce a v, m⟩, hid C' key k s (noted M j (.nonce a v) known m) h)
      refine Eq.trans (b := mean (unif (Γ.Party → Tag R)) fun y => Ψ (T - y)) (mean_congr _ fun y _ => ?_) ((mean_flip T Ψ).trans ?_)
      · simp only [Ψ, ← shows y 0]
        rw [← hid_cell (.inr (closed _)) h y, hid_sent new (h := update h (a, v) y) (keptOf_nonce (fun _ _ => rfl) (funext fun i => ?_))]; rfl
        have mine (i) : i ∈ (noted M j (.nonce a v) known (Label.shown j (.nonce a v) (bare C' key k s (.nonce a v) j + known -
          (hid C' key k s M (update h (a, v) y)).gap (.nonce a v)))).who (.nonce a v) ↔ i = j ∨ i ∈ M.who (.nonce a v) := by simp [noted]
        simp only [keptOf, closed, mine, if_true, if_neg shut, update_self]
        by_cases e : i = j
        · subst e
          simp only [true_or, if_true, update_self, noted, Label.shown, val, if_pos (mem_sdiff.1 hj).1, if_neg new, Prod.snd_sub, Prod.snd_add,
            Pi.sub_apply, Pi.add_apply]
          abel
        · rw [update_of_ne e]
          simp only [e, false_or, keptOf, if_neg shut, update_self]
          split_ifs with x
          · simp only [noted, update_self, Label.shown, Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply, update_of_ne e]
            have := val y i
            rw [if_pos (mem_sdiff.1 (cr ▸ (n _ _ x).mem f : i ∈ Γ.honest r.crew)).1, if_pos x] at this
            simp only [Prod.snd_sub, Prod.snd_add, Pi.sub_apply, Pi.add_apply] at this
            rw [this]; abel
          · rfl
      · rw [mean_unif_prod, ← mean_const (unif (Vec 5 Fq)) (mean _ Ψ)]
        refine mean_congr _ fun _ _ => mean_congr _ fun u _ => (mean_const _ _).symm.trans (mean_congr _ fun y _ => ?_)
        exact congrArg (fun W => F (_, W)) (hid_cell (.inr (closed _)) h y).symm
    · simp only [if_neg last]
      have stays (m) : ¬ crowd s.1 (.nonce a v) ⊆ (noted M j (.nonce a v) known m).who (.nonce a v) := fun e =>
        last (subset_insert_iff.1 (by simpa only [noted, update_self, cr] using e))
      have swap := mean_unif_equiv (Involutive.toPerm (fun x : (Γ.Party → Tag R) × (Label.nonce a v).Msg R =>
        (update x.1 j (x.2.2 j), x.2.1, update x.2.2 j (x.1 j))) fun x => by simp) fun x => Φ (Label.shown j (.nonce a v) x.2) x.1
      rw [mean_unif_prod, mean_unif_prod] at swap
      rw [mean_comm (unif ((Label.nonce a v).Msg R))]
      refine Eq.trans (mean_congr _ fun y _ => mean_congr _ fun u _ => ?_) swap
      show _ = Φ (Label.shown j (.nonce a v) (u.1, update u.2 j (y j))) (update y j (u.2 j))
      rw [show Label.shown j (.nonce a v) (u.1, update u.2 j (y j)) = Label.shown j (.nonce a v) u by simp only [Label.shown, update_idem]]
      simp only [Φ]
      rw [hid_sent new (h := update h (a, v) y) (keptOf_nonce (fun c e => by simp only [update_of_ne e]) (funext fun i => ?_))]; rfl
      by_cases e : i = j
      · simp [keptOf, e, stays, show j ∈ (noted M j (.nonce a v) known (Label.shown j (.nonce a v) u)).who (.nonce a v) by simp [noted]]
      · rw [update_of_ne e, old, keptOf, if_neg (stays _)]
        simp only [noted, update_self, mem_insert, e, false_or, update_of_ne e]
end NunatakCores.Wire
