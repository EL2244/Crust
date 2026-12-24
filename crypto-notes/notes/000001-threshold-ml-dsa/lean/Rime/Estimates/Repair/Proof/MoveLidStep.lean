import Rime.Estimates.Repair.Proof.MoveLidCalm
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Twin twin_pure twin_ite)
open scoped ENNReal
variable {G : Setting} {T : Signer G} {ρ α β : Type} [M : Caps]
def rest (n : ℕ) : ℝ≥0∞ := (M.restores - n : ℕ) * unit
theorem rest_succ {n : ℕ} (h : n < M.restores) : rest n = rest (n + 1) + unit := by
  rw [rest, rest, show M.restores - n = M.restores - (n + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
def Tied (g : Fix T) (s : Over G) (t : Still.State T) (m : List Made) (U U' : Tb G) : Prop :=
  Link g s t ∧ Boxes (sdOf t) s.far s.lids s.made m U U'
structure Next (g : Fix T) (F F' : ρ × Over G → Wd T → ℝ≥0∞) : Prop where
  (one : ∀ r u, F r u ≤ 1) (dead : ∀ r u, r.2.lost → F r u = 0)
  (tied : ∀ r s t m X X', Tied g s t m X X' → F (r, s) (t, X) ≤ F' (r, re s m) (t, X') + rest s.takes)
def Keep (s s₁ : Over G) (n : ℕ) : Prop := s₁.lost = s.lost ∧ s₁.params = s.params ∧ s₁.vk = s.vk ∧ s₁.away = s.away ∧
  s₁.count = s.count + n ∧ s₁.near = s.near ∧ s₁.far = s.far ∧ s₁.lids = s.lids ∧ s₁.made = s.made
variable {g : Fix T} {t t₁ : Still.State T} {U U' X X' : Tb G} {d : ℝ≥0∞} {s s₁ : Over G} {m : List Made}
  {F F' : ρ × Over G → Wd T → ℝ≥0∞}
omit M in
theorem Tied.keep (h : Tied g s t m U U') (c : Calm boxy U U' X X') {n} (a : Adds t t₁ n) (k : Keep s s₁ n) : Tied g s₁ t₁ m X X' := by
  obtain ⟨a₁, a₂, a₃, l, a₄, rfl⟩ := a
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := k
  exact h.1.grow h.2 c a₄ (k₁.trans h.1.live) (by rw [a₁, k₂, h.1.params]) (by rw [a₂, k₃, h.1.vk]) (by rw [a₃, k₄]; exact h.1.away)
    k₅ (by rw [k₆, k₇]; exact h.1.apart) (by simp [k₆]) (by simp [k₇]) k₈ k₉
omit M in
theorem adds_refl : Adds t t 0 := adds_none rfl rfl rfl rfl
omit M in
theorem Tied.near (h : Tied g s t m U U') {gid} (f : gid ∉ s.far) (P) : Tied g { s with near := (gid, P) :: s.near } t m U U' :=
  h.1.grow h.2 h.2.calm (List.append_nil _).symm h.1.live h.1.params h.1.vk h.1.away rfl (List.forall_mem_cons.2 ⟨f, h.1.apart⟩)
    (fun _ => List.mem_cons_of_mem _) (fun _ a => a) rfl rfl
omit M in
theorem join_keep (ok h gid i) : Keep s (s.join ok h gid i) (Bool.toNat ok) ∧ (s.join ok h gid i).takes = s.takes ∧
    (re s m).join ok h gid i = re (s.join ok h gid i) m := by
  cases ok <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
omit M in
theorem ite_le {c : Prop} [Decidable c] {p q : Mid T α} {p' q' : Mid T β} {E : α → Wd T → ℝ≥0∞} {E' : β → Wd T → ℝ≥0∞} {w w'}
    (h : c → Hop.val (KL g) E p w ≤ Hop.val (KR g) E' p' w' + d) (h' : ¬ c → Hop.val (KL g) E q w ≤ Hop.val (KR g) E' q' w' + d) :
    Hop.val (KL g) E (if c then p else q) w ≤ Hop.val (KR g) E' (if c then p' else q') w' + d := by split_ifs with e; exacts [h e, h' e]
theorem Next.stay (n : Next g F F') (h : Tied g s t m U U') (r : ρ) :
    Hop.val (KL g) F (pure (r, s)) (t, U) ≤ Hop.val (KR g) F' (pure (r, re s m)) (t, U') + rest s.takes := by
  rw [val_pure, val_pure]; exact n.tied _ _ _ _ _ _ h
theorem Next.calm (n : Next g F F') (h : Tied g s t m U U') {p p' : Mid T (ρ × Over G)}
    (tw : Twin loud (fun r r' => (Keep s r.2 0 ∧ r.2.takes = s.takes) ∧ r' = (r.1, re r.2 m)) p p') :
    Hop.val (KL g) F p (t, U) ≤ Hop.val (KR g) F' p' (t, U') + rest s.takes :=
  calm_le tw h.2.off fun a _ _ _ e c => by rw [e.2, ← e.1.2]; exact n.tied _ _ _ _ _ _ (h.keep c adds_refl e.1.1)
theorem Next.read (n : Next g F F') (h : Tied g s t m U U') {p : Mid T ρ} (tw : Twin loud Eq p p) :
    Hop.val (KL g) F ((·, s) <$> p) (t, U) ≤ Hop.val (KR g) F' ((·, re s m) <$> p) (t, U') + rest s.takes :=
  n.calm h (tw.over fun _ => ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩)
theorem Next.pass {x : Still.Call T} {F F' : x.Reply × Over G → Wd T → ℝ≥0∞} (n : Next g F F') (h : Tied g s t m U U')
    (k : ∀ a o q, x ≠ .spare a o q) (l : Leaves (fun r => Adds t r.2 0) (Still.answer x t)) :
    Hop.val (KL g) F ((·, s) <$> below x) (t, U) ≤ Hop.val (KR g) F' ((·, re s m) <$> below x) (t, U') + rest s.takes := by
  rw [val_map, val_map]
  exact below_le k l fun _ a => n.tied _ _ _ _ _ _ (h.keep h.2.calm a ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
def Step (x : Call T) : Prop := ∀ g s t m U U' (F F' : x.Reply × Over G → Wd T → ℝ≥0∞), Next g F F' → Tied g s t m U U' →
  Hop.val (KL g) F (act 6 x s) (t, U) ≤ Hop.val (KR g) F' (act 7 x (re s m)) (t, U') + rest s.takes
theorem step_ora (z) : Step (T := T) (.ora z) := fun _ _ _ _ _ _ _ _ n h => n.read h (twin_below (.ora z) rfl)
theorem step_start (i) : Step (T := T) (.start i) := fun _ _ _ _ _ _ _ _ n h => Next.pass (x := .start i) n h nofun (adds_start i)
theorem step_step (i r) : Step (T := T) (.step i r) := fun _ _ _ _ _ _ _ _ n h => Next.pass (x := .step i r) n h nofun (adds_step i r)
theorem step_request (a l x) : Step (T := T) (.request a l x) := fun _ s _ _ _ _ _ _ n h => by
  delta act; dsimp only
  rcases s.signers[a]? with _ | y
  · exact n.read h (twin_pure rfl)
  · exact Next.pass (x := .request y.1 l x) n h nofun (adds_request ..)
theorem step_bare (k x) : Step (T := T) (.bare k x) := fun _ _ _ _ _ _ _ _ n h =>
  n.read h (twin_ite (fun _ => twin_text _ _) fun _ => twin_pure rfl)
theorem step_name (p) : Step (T := T) (.name p) := fun _ s t _ _ _ _ _ n h => by
  refine ite_le (fun c => ?_) fun _ => n.stay h _
  rw [val_map, val_map]
  refine below_le (x := .name p) (P := fun r => r.2 = { t with description := some p }) nofun
    (if_pos ⟨h.1.params.trans c.1, fun a => c.2.1 (h.1.away _ a), c.2.2.1, h.1.vk ▸ c.2.2.2⟩) ?_
  rintro ⟨_, _⟩ rfl
  exact n.tied _ { s with params := some p } _ _ _ _ (h.1.grow h.2 h.2.calm (List.append_nil _).symm h.1.live rfl h.1.vk h.1.away rfl
    h.1.apart (fun _ a => a) (fun _ a => a) rfl rfl)
theorem step_away (i x) : Step (T := T) (.away i x) := fun _ s t _ _ _ _ _ n h => by
  delta act; dsimp only; rw [val_map, val_map]
  refine below_le (x := .away i x) nofun (away_state i x) ?_
  rintro ⟨_, _⟩ rfl
  simp only [h.1.params]
  split_ifs
  · refine n.tied _ { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away } _ _ _ _ (h.1.grow h.2 h.2.calm
      (List.append_nil _).symm h.1.live rfl h.1.vk (fun p a => ?_) rfl h.1.apart (fun _ a => a) (fun _ a => a) rfl rfl)
    exact List.mem_append.2 ((List.mem_append.1 a).imp_right (h.1.away p))
  · exact n.tied _ _ _ _ _ _ h
theorem step_recover (i r) : Step (T := T) (.recover i r) := fun _ s t m _ _ _ _ n h => by
  refine ite_le (fun _ => checked_le n.dead (n.tied _ _ _ _ _ _ h) fun p c _ _ f _ => ?_) fun _ => n.stay h _
  rw [val_map, val_map]
  refine below_le (x := .recover i r) nofun (adds_recover i r) fun y a => ?_
  obtain ⟨k, e, e'⟩ := join_keep (s := { s with near := (c.gid, r.publicValues) :: s.near }) (m := m) y.1.1 (.inl i) c.gid i
  rw [e']
  exact (n.tied _ _ _ _ _ _ ((h.near f _).keep h.2.calm a k)).trans (by rw [e])
theorem step_publish (k r q) : Step (T := T) (.publish k r q) := fun _ s t m _ _ _ _ n h => by
  refine ite_le (fun _ => checked_le n.dead (n.tied _ _ _ _ _ _ h) fun p c _ _ f _ => ?_) fun _ => n.stay h _
  dsimp only
  rcases addPair s.pairs (k, c.gid, q) with _ | l
  · exact n.stay (h.near f _) _
  · exact n.calm (h.near f _) (Twin.over ((twin_side rfl).over fun _ => rfl) fun _ =>
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩)
theorem step_give (a q ek) : Step (T := T) (.give a q ek) := fun _ s t m _ _ _ _ n h => by
  have gv (l n' o gid i b k) : Twin loud (fun r r' => (Keep s r.2 0 ∧ r.2.takes = s.takes) ∧ r' = (r.1, re r.2 m))
      (give (T := T) 6 { s with gifts := l } n' o gid i q ek b k) (give 7 (re { s with gifts := l } m) n' o gid i q ek b k) :=
    (twin_give _ _ _ _ _ _ _ _ _ _).mono fun _ _ ⟨_, e, e'⟩ => ⟨by rw [e]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, e'⟩
  delta act; dsimp only
  rcases s.signers[a]? with _ | ⟨n', o, gid, i⟩
  · exact n.stay h _
  refine ite_le (fun _ => ?_) fun _ => n.calm h (gv s.gifts _ _ _ _ _ _)
  rcases addGift s.gifts (o, gid, i, q, ek) with _ | l
  · exact n.stay h _
  rcases s.shown.reverse.find? _ with _ | y
  · exact n.stay h _
  · exact n.calm h (gv _ _ _ _ _ _ _)
end Rime.Estimates.Repair.Moves.Lidded
