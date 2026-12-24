import Graupel.Moves.Quantum.Proof.KeyFreeCall
/-! # Two runs of the world free that differ in the name of one handle -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Free
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type} (F : Prims E L kem.CT) (i : ℕ) {N : Naming L kem} (g : (z : Cell L kem) → z.Ans)

/-- The world free on the tables g. -/
def moves : (c : Visit L kem) → State N → c.Ans × State N
  | .send (.inl _), s => (s.v.keys, s)
  | .send (.inr x), s => pass F i (freely i g s) x s
  | .ask p, s | .look p, s => (freely i g s (s.γ, s.v.shown p.1 p.2, p), s)
theorem ev_free : ev g (free (N := N) F i) = moves F i g := by
  funext c s
  rcases c with (_ | x) | p | p
  · rfl
  · exact (eval_via ..).trans (eval_code ..)
  all_goals exact eval_map ..
theorem freely_eq (s : State N) (c) :
    freely i g s c = (written i s.f s.v.Inner c).getD ((point i ranked s c.2).2 (g (point i ranked s c.2).1)) := by
  unfold freely reader; cases written i s.f s.v.Inner c; exacts [eval_map .., rfl]
variable {F i g} {κ : Pairs L kem} {η : N.H} {s s' : State N} {x : Door L kem} {G : (c : Sight N) → c.Ans} {u b : ℕ}
theorem shut_mono {h : Label L kem.CT} (a : Steady.Shut (i - 1) h) : Steady.Shut i h := by
  rcases h with _ | ⟨_, _ | _⟩ | ⟨_, _ | _, _, _⟩ | _ | _ <;> exact le_trans a (Nat.sub_le ..)
theorem fit_mono {H : Type} {γ : Ghost L kem H} {l l'} (a : Fit i γ l) (m : l ⊆ l') : Fit i γ l' := fun z η c w =>
  (a z η c w).imp fun _ p => ⟨p.1, p.2.imp_right (.imp_left fun ⟨ct, a, b, p, q, tid, lo, hi, r, z₁, z₂, z₃, z₄⟩ =>
    ⟨ct, a, b, p, q, tid, lo, hi, r, z₁, z₂, m z₃, z₄⟩)⟩
theorem live_iff : Live (s.γ.tied η) s.v ↔ ¬ s.Shown η := by simp only [Live, State.Shown, not_exists, not_and, not_or]
/-- The names and inputs whose point is written with the handle η. -/
def Marked (γ : Ghost L kem N.H) (η : N.H) (I : Option Digest → Prop) (h : Label L kem.CT) (y : PrfIn kem.CT) : Prop :=
  ∃ c, γ.W (place I h y).1 = some (η, c)
theorem Marked.form {γ : Ghost L kem N.H} {l I h y} (m : Marked γ η I h y) (f : Fit i γ l) : Form i (γ.tied η) l h y := by
  obtain ⟨c, m⟩ := m
  obtain ⟨p, t, ⟨a, z, z'⟩ | ⟨ct, a, b, p, q, tid, lo, hi, r, z, z'⟩ | ⟨tid, lo, hi, a, b, rid, p, q, c', z, z'⟩⟩ := f _ _ _ m
  · refine ⟨p, t, .inl ?_⟩
    rcases place_cases I h y with w | ⟨_, _, _, w⟩ | ⟨_, _, _, _, _, w⟩ | ⟨_, _, _, _, w⟩ | ⟨_, _, _, rfl, rfl, w⟩ <;> replace z := w.symm.trans z
    · cases z
    · exact absurd z (signed_ne.1 _)
    all_goals cases z
    exact ⟨_, _, _, rfl, rfl, z'⟩
  · obtain ⟨⟨⟩, rfl⟩ := spot_cell (k := 0) (r := some h) z
    exact ⟨_, t, .inr (.inl ⟨_, _, _, _, _, _, _, _, r, rfl, rfl, z'⟩)⟩
  · obtain ⟨⟨⟩, rfl⟩ := spot_cell (k := 0) (r := some h) z
    exact ⟨_, t, .inr (.inr ⟨_, _, _, _, _, _, _, _, c', rfl, rfl, z'⟩)⟩

/-! ## What every call keeps -/
theorem Fresh.go (a : s.Fresh i x) : ¬ s.Stop i := fun z => z.elim a.1 fun ⟨e, t, j, p⟩ => a.2 ⟨e, t, j.trans (List.suffix_append ..), p⟩
theorem Fresh.even (a : s.Fresh i x) : .odd ∉ warned s.l s.v x ++ s.l := fun m =>
  let ⟨p, t, z⟩ := List.append_of_mem m; a.2 ⟨.odd, t, ⟨p, z.symm⟩, fun w => w.2, .inl (.inl rfl)⟩
theorem lost_pass (a : s.Lost) : (pass F i G x s).2.Lost := a.imp .inl (.imp fun _ => .inl)
theorem stop_pass (a : ¬ (s.Fresh i x ∧ s.ρ.Lets x)) : (pass F i G x s).2.Stop i := by
  by_cases l : s.Lost; · exact .inl (lost_pass l)
  by_cases f : s.Fresh i x; · exact .inl (.inl (.inr ⟨f, .inl fun z => a ⟨f, z⟩⟩))
  obtain ⟨e, t, j, p⟩ := not_not.1 fun z => f ⟨l, z⟩
  refine .inr ⟨e, t, j.trans ?_, p⟩
  rw [pass_l, added, List.append_assoc]; exact List.suffix_append ..
theorem shown_pass (w : Laws F i N u b) (a : s.Shown η) : (pass F i G x s).2.Shown η :=
  let ⟨e, m, z⟩ := a; ⟨e, w.stays _ _ _ _ _ _ m, z.imp (fun z => (turn_fallen ..).2 (.inl z)) fun z => (turn_fallen ..).2 (.inl z)⟩
theorem base_pass (w : Laws F i N u b) (a : Base i κ s) (f : s.Fresh i x) (o : s.ρ.Lets x) : Base i κ (pass F i G x s).2 := by
  obtain ⟨⟨Q, a⟩, c⟩ := a
  refine ⟨⟨Q, ?_⟩, fit_mono (w.fit κ Q _ _ _ x _ _ a o.1 (Fresh.even f) c) (pass_l .. ▸ List.subset_append_right ..)⟩
  rw [pass_l]; exact sane_step F _ a o.1
theorem base_begin (w : Laws F i N u b) (m n e f) : Base i κ (begin N m n u κ e f) := ⟨⟨_, .start κ _ m m n⟩, w.fit₀⟩

/-! ## The two runs -/
variable (i κ η s s') in
structure Twin : Prop where
  f : ∀ η' ≠ η, s'.f η' = s.f η'
  γ : s'.γ = s.γ
  ρ : s'.ρ = s.ρ
  low : Low i (s.γ.tied η) s.v s'.v
  base : Base i κ s
  sane : ∃ Q, Sane κ Q s.ρ.room (s'.v, s'.l)
  hidden : ¬ s.Shown η
theorem Twin.rank (t : Twin i κ η s s') (k y) : s'.rank k y = s.rank k y := by
  have e (η') : s'.Shown η' ↔ s.Shown η' := by simp only [State.Shown, t.γ, t.low.fallen]
  refine congrArg card (filter_congr fun η' _ => ?_)
  rw [e]
  exact and_congr_right fun z => by rw [t.f η' fun q => t.hidden (q ▸ z)]
theorem Twin.agree (t : Twin i κ η s s') (one : 1 ≤ i) (γ : Ghost L kem N.H) :
    Agree i (Marked γ η s.v.Inner) (fun ρ => freely i g s (γ, ρ)) fun ρ => freely i g s' (γ, ρ) := by
  have key {z : Spot L kem.CT} {β : Type} (n : ¬ ∃ c, γ.W z = some (η, c)) (φ : Key → Key → Option β) :
      ((γ.W z).bind fun w => φ (s'.f w.1) w.2) = (γ.W z).bind fun w => φ (s.f w.1) w.2 := by
    rcases e : γ.W z with _ | ⟨η', c⟩; · rfl
    simp only [Option.bind_some, t.f η' fun q => n ⟨c, q ▸ e⟩]
  have shut (s : State N) {h k y} (a : Steady.Shut i h) : (point i ranked s (some h, k, y)).2 (g (point i ranked s (some h, k, y)).1) =
      (place s.v.Inner h y).2 (g (.inl (place s.v.Inner h y).1)) := by
    have : point i ranked s (some h, k, y) = ⟨.inl (place s.v.Inner h y).1, (place s.v.Inner h y).2⟩ := by
      unfold point; rw [within_some, if_pos a]; rfl
    rw [this]
  refine ⟨fun h k k' y a n => ?_, fun a k k' c d d' n => ?_, fun r k y a => ?_⟩ <;> simp only [worth, freely_eq]
  · rw [shut s a, shut s' a, t.low.inner]
    congr 1
    simp only [written, within_some]
    split; swap; · rfl
    exact key n fun p q => (keyed (place s.v.Inner h y).1).map fun m => (place s.v.Inner h y).2 (m (xor p q))
  · rw [shut s (h := .hk a) one, shut s' (h := .hk a) one]
    refine congrArg (fun o : Option Key => o.getD (g (.inl (.own (.inr a))))) ?_
    simp only [written, within_some]
    split; swap; · rfl
    exact key n fun p q => some (xor p q)
  · have z : within (i - 1) r = none := by
      rcases r with _ | h; · rfl
      rw [within_some] at a ⊢
      exact if_neg fun z => by rw [if_pos (shut_mono z)] at a; cases a
    have e (s : State N) : point i ranked s (r, k, y) = ⟨.inr (k, y, s.rank k y), id⟩ := by unfold point; rw [a]; rfl
    rw [e, e, t.rank]
    simp only [written, z, Option.bind_none]
theorem Twin.look (t : Twin i κ η s s') (one : 1 ≤ i) (p : Key × PrfIn kem.CT) :
    freely i g s (s.γ, s.v.shown p.1 p.2, p) = freely i g s' (s'.γ, s'.v.shown p.1 p.2, p) :=
  t.γ ▸ (t.low.ask (live_iff.2 t.hidden) (t.agree one s.γ) fun _ _ m => m.form t.base.2).symm
theorem Twin.planted (t : Twin i κ η s s') (w : Laws F i N u b) (one : 1 ≤ i) : planted (freely i g s') x s' = planted (freely i g s) x s := by
  rw [Named.planted, Named.planted, t.γ]
  refine w.blind _ _ _ _ _ _ t.low.like ?_
  rcases x with ⟨a, ek, _ | _ | _ | ⟨r, me, k, tid, got⟩ | _ | _ | _ | _⟩ | _ | _ | _ | _ <;> try exact .inl rfl
  simp only [probe, probed, t.low.sent]
  rcases z : (s.v.ring a).sent r k with _ | y; · exact .inl rfl
  by_cases c : ∃ h, s.v.label a (.got got) = some h ∧ s.γ.W (cell h (half me k tid y.1 got k me)) ≠ none
  · obtain ⟨h, c⟩ := c; exact .inr ⟨a, ek, r, me, k, tid, got, y, h, rfl, z, c⟩
  refine .inl (t.low.peek (u := .got got) (x := half me k tid y.1 got k me) (live_iff.2 t.hidden) (.inl (congrArg (kem.decaps · got) (t.low.dk a)))
    (t.agree one s.γ) (fun _ _ m => m.form t.base.2) fun h m _ ⟨d, q⟩ => c ⟨h, m, ?_⟩)
  obtain ⟨_, _, rfl, -⟩ := got_spec m
  exact q ▸ nofun
theorem pass_eq {γ} (e : Named.planted G x s = γ) :
    pass F i G x s = ((turn F (fun ρ => G (γ, ρ)) x s.v).1, s.after F i x γ (turn F (fun ρ => G (γ, ρ)) x s.v)) := by subst e; rfl
theorem Twin.step (t : Twin i κ η s s') (w : Laws F i N u b) (one : 1 ≤ i) (f : s.Fresh i x) (o : s.ρ.Lets x)
    (n : ¬ (pass F i (freely i g s) x s).2.Shown η) : (pass F i (freely i g s) x s).1 = (pass F i (freely i g s') x s').1 ∧
      Twin i κ η (pass F i (freely i g s) x s).2 (pass F i (freely i g s') x s').2 := by
  obtain ⟨⟨Q, a⟩, c⟩ := t.base
  obtain ⟨Q', a'⟩ := t.sane
  have p := t.planted (g := g) (x := x) w one
  have z := (t.low.mono (e' := (Named.planted (freely i g s) x s).tied η) fun _ m => w.stays _ _ _ _ _ _ m).step (F := F) one
    (t.agree (g := g) one (Named.planted (freely i g s) x s)) (fun _ _ m => m.form (w.fit κ Q _ _ _ x _ _ a o.1 (Fresh.even f) c)) a a' o.1
    (Fresh.even f) (live_iff.2 n)
  refine ⟨z.1.trans (by rw [pass_eq p]), t.f, p, congrArg (·.next x) t.ρ, ?_, base_pass w t.base f o, ⟨Q', ?_⟩, n⟩
  · rw [pass_eq p]; exact z.2
  · rw [pass_l]; exact sane_step F _ a' o.1
theorem Twin.begin (w : Laws F i N u b) (one : 1 ≤ i) (m n e f y) : Twin i κ η (begin N m n u κ e (update f η y)) (begin N m n u κ e f) := by
  have same (z) (c : N.first.tied η ≠ some (endsOf z)) : N.early e f z = N.early e (update f η y) z :=
    (not_not.1 fun q => c (w.start e f η y z q)).symm
  refine ⟨fun _ z => (update_of_ne z ..).symm, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun a p => ?_, fun a z => ?_, .nil⟩,
    base_begin w .., ⟨_, .start κ _ m m n⟩, fun ⟨_, _, z⟩ => by simp [Named.begin, start, Vault.first] at z⟩
  · rcases p with _ | j | _ | _ | _ <;> try exact .inl rfl
    · exact (Classical.em _).symm.imp (same (.inl a)) fun z => .inr ⟨_, rfl, one, _, z, .inl rfl⟩
    by_cases o : a.1 = 0
    swap; · exact .inr (.inl ⟨j, rfl, o⟩)
    refine (Classical.em _).symm.imp (fun z => ?_) fun z : N.first.tied η = some (endsOf (.inr (min a.2 j, max a.2 j))) => .inr ⟨_, rfl, ?_⟩
    · simp only [Named.begin, start, Vault.first, keyAt, ringOf, o, if_true]; exact same _ z
    · obtain ⟨_, a⟩ := a
      cases o
      split
      · subst_vars; exact ⟨one, _, z, .inl (by simp [endsOf, Label.ends])⟩
      · exact ⟨one, _, z, .inl rfl⟩
  · have h := same (.inl a) fun q => (z _ q).1 rfl
    simp only [Named.begin, start, Vault.first, ringOf, h]
    congr 1; funext j
    split; swap; · rfl
    obtain ⟨_, a⟩ := a
    subst_vars
    refine same _ fun q => ?_
    have := z _ q
    rcases le_total a j with o | o <;> simp [endsOf, o] at this
/-- **The left run has the name y at η, and the right run any name.** -/
theorem twin_walks (w : Laws F i N u b) (one : 1 ≤ i) {y : Key} {φ φ' : α → State N → ℝ≥0∞}
    (last : ∀ a s, s.f η = y → ∀ t, ¬ s.blame η → φ a s ≤ φ' a t) (dead : ∀ a s, s.Stop i ∨ s.Shown η → ¬ s.blame η → φ a s = 0)
    (found : ∀ x s t, (∃ r z, (r, y, z) ∈ raws F t.v x ∧ N.may η z) → s.Lost → ∀ p p',
      walks (moves F i g) φ p s ≤ walks (moves F i g) φ' p' (pass F i (freely i g t) x t).2) (p m n e f) :
    walks (moves F i g) φ p (begin N m n u κ e (update f η y)) ≤ walks (moves F i g) φ' p (begin N m n u κ e f) := by
  have ended (s : State N) (d : (s.Stop i ∨ s.Shown η) ∧ ¬ s.blame η) (t p p') : walks (moves F i g) φ p s ≤ walks (moves F i g) φ' p' t := by
    refine (walks_le (fun s => (s.Stop i ∨ s.Shown η) ∧ ¬ s.blame η) (fun c s d => ?_) (fun a s d => (dead a s d.1 d.2).le) p s d).trans zero_le
    rcases c with (_ | x) | _ | _ <;> try exact d
    refine ⟨d.1.imp (fun z => stop_pass fun q => Fresh.go q.1 z) (shown_pass w), fun z => z.elim d.2 fun ⟨q, _, _, _, _, _, _, z, _⟩ => ?_⟩
    exact d.1.elim (Fresh.go q) z
  refine walks_sim (fun s t => Twin i κ η s t ∧ s.f η = y ∧ ¬ s.blame η) (fun a s t r => last a s r.2.1 t r.2.2) (fun c s t r => ?_) p
    ⟨.begin w one m n e f y, by simp [Named.begin], id⟩
  obtain ⟨t', v, z⟩ := r
  rcases c with (_ | x) | p | p
  · exact .inl ⟨t'.low.keys.symm, t', v, z⟩
  · by_cases o : s.Fresh i x ∧ s.ρ.Lets x
    swap; · exact .inr (ended _ ⟨.inl (stop_pass o), fun q => q.elim z fun q => o ⟨q.1, q.2.1⟩⟩ _)
    by_cases c : s.Exposes F i x η
    · obtain ⟨r, k, q, c, c', c₁, rfl, c₂⟩ := c
      refine .inr (found x _ t ⟨r, q, v ▸ t'.low.public (l := s.l) (live_iff.2 t'.hidden) (fun a ek d z p => ?_) c c', c₂⟩
        (.inr ⟨η, .inr ⟨o.1, o.2, r, _, q, c, c', c₁, rfl, c₂⟩⟩))
      exact Fresh.even o.1 (by simp [z, warned, p])
    have z' : ¬ (pass F i (freely i g s) x s).2.blame η := fun q => q.elim z fun q => c q.2.2
    by_cases n : (pass F i (freely i g s) x s).2.Shown η
    · exact .inr (ended _ ⟨.inr n, z'⟩ _)
    exact .inl ⟨(t'.step w one o.1 o.2 n).1, (t'.step w one o.1 o.2 n).2, v, z'⟩
  all_goals exact .inl ⟨t'.look one p, t', v, z⟩
end Graupel.Reshare.Moves.Named.Free
