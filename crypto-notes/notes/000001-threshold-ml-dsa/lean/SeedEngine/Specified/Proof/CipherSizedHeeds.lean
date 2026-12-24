import SeedEngine.Specified.Statement.CipherSized
import SeedEngine.Specified.Proof.CipherSizedHeedsSteps
/-! The solvers that find the program in their table depend only on the blocks that its rules ask for. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Streaming
open SeedEngine.Setting (asks)
open Setup.Setting (Serves Gate Look Draw hiddenSets)
open Setup.Proof.Sets (calls_draws leaves_result leaves_state)
open Keyed (around every fetch)
open Keyed.Proof (Ends.map Ends.map' Ends.via Ends.mono Ends.bind Ends.and)
open Join JoinSets Heeding Names
namespace SizedHeeding

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B α β : Type} {RB : B → Type} (X : E.Profile)

/-- The table gives the name to a request with this program. -/
def Gives (d : Y.Table) (r : E.Dg) (p : E.Program) : Prop := ∃ x y, d (.inl x) = some r ∧ X.parse x = some y ∧ y.prog = p

/-- The mark fits the label: it is the program of each input that the table maps to the name, and none for a label without a seed of a batch. -/
def Fits (d : Y.Table) (o : Option E.Program) : S.short.Label → Prop
  | .inl (.seed r _) => ∀ x, d (.inl x) = some r → o = (X.parse x).map (·.prog)
  | _ => o = none

theorem fits_owner {d d' : Y.Table} (g : Grows d d') (c : ¬ d'.Clash) (l : S.short.Label) : Fits X d (d'.owner X l) l := by
  rcases l with (⟨r, U⟩ | _ | _ | _ | _) | _ <;> try exact rfl
  intro x hx
  have e : ∃ x, d' (.inl x) = some r := ⟨x, g _ _ hx⟩
  have : e.choose = x := by_contra fun n => c ⟨_, _, r, n, e.choose_spec, g _ _ hx⟩
  simp only [Hashing.Table.owner, dif_pos e, this]

variable (L : Form S P) (N : L.Rules)

/-- Answers under a label that agree for a mark that fits. -/
def relAt (d : Y.Table) (z : P.Dg × S.short.Label) (a a' : S.short.Ans z.2) : Prop := ∃ o, Fits X d o z.2 ∧ L.AlikeFor N o z a a'

/-! ## The layers above the parties -/
section Outer
variable (F : S.short.Key → (z : P.Dg × S.short.Label) → S.short.Ans z.2) (C : Finset E.KeyName) (a : E.KeyName)
  (k : E.KeyName → S.short.Key)

/-- A program under the draws of the ideal step, the other keys and the table. -/
abbrev outer (p : Open S P α) (w) (t) (d : Y.Table) :=
  ((p.serve (keeps (Draw.law P)) w).serve (around F (fun z => S.short.keyOf z.2) ∅ C a k) t).serve (L.sizing X) d

theorem sizing_grows (c) (d : Y.Table) : Common.Leaves (fun r => Grows d r.2) (L.sizing X c d) := by
  rcases c with y | z
  · exact noting_grows (Y := fun l : L.Piece => L.π.Z l.1) (.inl y) d
  · simp only [Form.sizing]
    split_ifs
    · exact fun _ _ => id
    · exact Ends.map _ fun _ _ _ => id

theorem sized_grows (p : Solving S P α) (d : Y.Table) : Common.Leaves (fun r => Grows d r.2) (p.serve (L.sizing X) d) :=
  leaves_state (I := Grows d) (fun c s hs => Ends.mono (sizing_grows X L c s) fun _ h _ _ e => h _ _ (hs _ _ e)) p fun _ _ => id

theorem outer_first {y : Y.Raw} {q : Y.Ans y → Open S P α} {Z : Y.Ans y → α → Prop} (h : ∀ r, Common.Leaves (Z r) (q r)) (w t d) :
    Common.Leaves (fun o => ∃ r, Z r o.1.1.1 ∧ o.2 y = some r) (outer X L F C a k (.ask (.inl (.inl y)) q) w t d) := by
  have one : Common.Leaves (fun r => r.2 y = some r.1) (L.sizing X (.inl y) d) := by
    simp only [Form.sizing, noting]
    rcases e : d y with _ | v
    · exact Ends.map _ fun r => by simp
    · exact e
  exact Ends.bind one fun r e => Ends.mono (Ends.and (leaves_result (leaves_result (leaves_result (h r.1) w) t) r.2) (sized_grows X L _ r.2))
    fun o ho => ⟨r.1, ho.1, ho.2 _ _ e⟩

theorem heeds_outer {d₀ d : Y.Table} (g : Grows d₀ d) {p : Open S P α} (hp : Heeds (onLeft (onLabels (relAt X L N d₀))) p) (w t) :
    Heeds N.Unseen (outer X L F C a k p w t d) := by
  rw [N.unseen_eq]
  refine Heeds.serve_inv (same := onLabels (relAt X L N d₀)) (J := Grows d₀) (fun c s hs => ?_)
    (Heeds.serve (same := onLabels (relAt X L N d₀)) (fun c t => ?_) (Heeds.serve (fun c t => ?_) hp w) t) g
  · have post := Ends.mono (sizing_grows X L c s) fun r h => (fun _ _ e => h _ _ (hs _ _ e) : Grows d₀ r.2)
    rcases c with y | z
    · refine Guards.of_heeds ?_ post
      simp only [Form.sizing, noting]
      split
      exacts [trivial, ⟨fun _ _ => False.elim, fun _ => trivial⟩]
    · simp only [Form.sizing]
      split_ifs with c
      · exact Guards.of_heeds trivial hs
      · intro γ f h₁ h₂
        rw [bind_map_left]
        refine guards_every (Y := fun l : L.Piece => L.π.Z l.1) N.agree_refl _ (fun i => (L.π.part z i, Hashing.Table.owner X s z.2)) _ _
          (fun v v' e => h₁ _ _ ⟨⟨_, fits_owner X hs c z.2, fun i => ?_⟩, rfl⟩) fun v _ => h₂ _ hs
        simpa only [Equiv.symm_apply_apply] using e i
  · rcases c with y | l
    · exact Guards.of_heeds ⟨fun _ _ => False.elim, fun _ => trivial⟩ (Heeds.leaves_true _)
    · simp only [around]
      split_ifs
      · exact Guards.ask (R := Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (.inr l) (fun r => (r, t))
          (fun _ _ e => ⟨e, rfl⟩) fun _ => trivial
      · refine Guards.of_heeds ?_ (Heeds.leaves_true _)
        unfold fetch
        split
        exacts [trivial, fun _ => trivial]
      · exact Guards.of_heeds trivial trivial
  · rcases c with y | l
    · exact Guards.ask y (fun r => (r, t)) (fun _ _ e => ⟨e, rfl⟩) fun _ => trivial
    · refine Guards.of_heeds ?_ (Heeds.leaves_true _)
      simp only [keeps]
      split
      exacts [trivial, fun _ => trivial]

/-- A first part whose results are related if the answers are, and a rest that respects this relation. -/
theorem outer_bind {d : Y.Table} {q : Open S P α} {Rel : α → α → Prop} {Z : α → Y.Table → Prop} {w t}
    (hq : Guards (onLeft (onLabels (relAt X L N d))) Rel (fun _ => True) q)
    (hZ : Common.Leaves (fun r => Z r.1.1.1 r.2) (outer X L F C a k q w t d)) {f : α → Open S P β} (h₁ : ∀ v v', Rel v v' → f v = f v')
    (h₂ : ∀ v w t d', Z v d' → Heeds N.Unseen (outer X L F C a k (f v) w t d')) :
    Heeds N.Unseen (outer X L F C a k (q >>= f) w t d) := by
  have e : q >>= f = (Quot.mk Rel <$> q) >>= Quot.lift f h₁ := by rw [bind_map_left]
  have h : Heeds (onLeft (onLabels (relAt X L N d))) (Quot.mk Rel <$> q) :=
    hq _ (fun v => pure (Quot.mk Rel v)) (fun v v' r => congrArg pure (Quot.sound r)) fun _ _ => trivial
  rw [e, outer, serve_seq, serve_seq, serve_seq]
  refine (heeds_outer X L N F C a k (fun _ _ => id) h w t).bind_leaves (Z := fun r => ∃ v, r.1.1.1 = Quot.mk Rel v ∧ Z v r.2) ?_
    fun r ⟨v, c, z⟩ => by rw [c]; exact h₂ v _ _ _ z
  rw [serve_map, serve_map, serve_map]
  exact Ends.map' hZ fun r z => ⟨_, rfl, z⟩
end Outer

/-! ## The parties -/
variable (I : Intake E) (T : Serves E S.short P) (F : P.Dg → S.short.Fn) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets)

/-- The relation on streams that the code between the levels hands up. -/
def belowFor : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Look.Ans) Down.Ans c → Two (Two RB Look.Ans) Down.Ans c → Prop
  | .inr (.stream _ _ a x), r, r' => r.1 = r'.1 ∧ ∃ n κ, L.AlikeFor N none (n, .inr (a, x)) (κ, r.2) (κ, r'.2)
  | _, _, _ => False

variable {L N}

theorem heeds_gated {A : Joint S P B RB α} (hA : Heeds (L.UnreadFor N) A) : Heeds (belowFor (RB := RB) L N) (gated T A) := by
  refine Heeds.map _ (Heeds.serve (fun c t => ?_) hA _)
  by_cases hc : Top.mark isRead c = false
  · refine Guards.of_heeds (Heeds.of_calls (o := mark isRead) ?_ (by simpa [hc] using gate_mark T isRead (fun _ _ _ => rfl) c t))
      (Heeds.leaves_true _)
    rintro (_ | _ | _ | _ | _ | _ | _) e <;> first | exact fun _ _ => False.elim | cases e
  · obtain ⟨i, a, x, rfl⟩ : ∃ i a x, c = .inr (.stream i a x) := by
      rcases c with _ | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd rfl hc
    rcases gate_top (RB := RB) T (c := .stream i a x) nofun t with ⟨_, e⟩ | ⟨d, f, p, e⟩ <;> rw [e]
    · exact Guards.of_heeds trivial trivial
    · cases p
      exact Guards.ask (R := Two (Two RB Look.Ans) Down.Ans) (.inr (.stream i _ a x)) _ (fun _ _ k => ⟨k, rfl⟩) fun _ => trivial

omit X in
theorem guards_request {rel : (z : P.Dg × S.short.Label) → S.short.Ans z.2 → S.short.Ans z.2 → Prop} (s : P.Func) (j m l) :
    Guards (onLeft (onLabels rel)) (fun a a' => ∃ n, rel (n, l) a a') (fun _ => True) (request T F C s j m l) := by
  unfold request
  split_ifs
  · exact Guards.ask (R := Two (Two Y.Ans fun z : P.Dg × S.short.Label => S.short.Ans z.2) (Draw.Ans P)) (.inl (.inr (_, l))) id
      (fun _ _ k => ⟨_, k⟩) fun _ => trivial
  · refine Guards.of_heeds (Heeds.of_calls (o := Sum.elim (fun _ => true) fun _ => false) ?_
      ((Setup.Proof.Gated.calls_fromRun T F (k := 0) (fun _ => calls_draws _ _ 0) (fun _ _ _ => calls_draws _ _ 0) ..).mono (by simp)))
      (Heeds.leaves_true _)
    rintro (_ | _) e
    · cases e
    · exact fun _ _ => False.elim

/-- Each call keeps the tie between names and programs, along the table. -/
theorem tied_both (F' C' a k) (c) (u : (Z.σ × P.Func) × E.Real) (w t) {d : Y.Table} (hs : Tied (Gives X d) u.2) :
    Common.Leaves (fun r => Tied (Gives X r.2) r.1.1.1.2.2) (outer X L F' C' a k (both X I T F opens Z C c u) w t d) := by
  have old {d' : Y.Table} (g : Grows d d') (r p) (h : Gives X d r p) : Gives X d' r p := let ⟨x, y, e, b⟩ := h; ⟨x, y, g _ _ e, b⟩
  have same (h : Common.Leaves (fun r => Tied (Gives X d) r.2.2) (both X I T F opens Z C c u)) :
      Common.Leaves (fun r => Tied (Gives X r.2) r.1.1.1.2.2) (outer X L F' C' a k (both X I T F opens Z C c u) w t d) :=
    Ends.mono (Ends.and (leaves_result (leaves_result (leaves_result h w) t) d) (sized_grows X L _ d)) fun r k => k.1.mono (old k.2)
  rcases c with c | c
  · exact same (Ends.map _ fun _ => hs)
  by_cases hc : ∀ i x priv r, c ≠ .run (.start i x priv) r
  · refine same (Ends.map' (P := fun r => Tied (Gives X d) r.2) ?_ fun _ => id)
    rw [parties_eq]
    exact Ends.via (tied_code X I hc hs) _
  simp only [ne_eq, not_forall, not_not] at hc
  obtain ⟨i, x, priv, runs, rfl⟩ := hc
  have e (g) (hg : step X I S (fun z => (.ask (.inl (.inl z)) .ret : Open S P _))
        (fun j l => (runs j).elim (pure (Classical.arbitrary _)) (request T F C u.1.2 j · l)) (.start i x priv) u.2 =
        (asks X (.start i x priv) u.2).via g) :
      both X I T F opens Z C (.inr (.run (.start i x priv) runs)) u = (fun r => (r.1, u.1, r.2)) <$> (asks X (.start i x priv) u.2).via g := by
    rw [← hg]; rfl
  rcases start_tied X i x priv hs with h | ⟨q, h, m⟩
  · refine same ?_
    rw [e _ rfl, h]
    exact hs
  · refine Ends.mono (Ends.and ?_ (sized_grows X L _ d)) fun r (⟨⟨n, p, b⟩, g⟩ :
      (∃ n : E.Dg, Tied (fun m p => Gives X d m p ∨ m = n ∧ ∃ y, X.parse x = some y ∧ y.prog = p) r.1.1.1.2.2 ∧ r.2 (.inl x) = some n) ∧ _) =>
        p.mono fun m p h => h.elim (old g m p) fun ⟨c, y, z⟩ => ⟨x, y, c ▸ b, z⟩
    rw [e _ rfl, h]
    refine outer_first X L F' C' a k (y := .inl x) (Z := fun (n : E.Dg) (r : Option (E.Dg × (E.H → E.Mac)) × (Z.σ × P.Func) × E.Real) =>
      Tied (fun m p => Gives X d m p ∨ m = n ∧ ∃ y, X.parse x = some y ∧ y.prog = p) r.2.2) (fun n => ?_) w t d
    exact Ends.map' (Ends.via (m n) _) fun _ => id

omit [E.Chosen] in
/-- A label of the engine without a seed has no long part. -/
theorem eq_of_alike {o n} {u : E.Use} (hu : ∀ r U, u ≠ .seed r U) {a a'} (h : L.AlikeFor N o (n, .inl u) a a') : a = a' := by
  refine (L.π.join (n, .inl u)).symm.injective (funext fun i => N.eq_of_agree (l := (_, o)) (fun e => ?_) (h i))
  obtain ⟨U, k⟩ := L.seeds _ i e
  cases u <;> cases k
  exact absurd rfl (hu _ _)

variable {γ₀ : E.Program → ℝ} {γ : S.Other → ℝ} (h : L.SparesFor X N γ₀ γ)
include h

theorem guards_both (c) (u : (Z.σ × P.Func) × E.Real) {d : Y.Table} (hs : Tied (Gives X d) u.2) :
    Guards (onLeft (onLabels (relAt X L N d))) (fun r r' => belowFor L N c r.1 r'.1 ∧ r.2 = r'.2) (fun _ => True)
      (both X I T F opens Z C c u) := by
  have hh (z : Y.Raw) : Heeds (onLeft (onLabels (relAt X L N d))) (.ask (.inl (.inl z)) .ret : Open S P (Y.Ans z)) :=
    ⟨fun _ _ => False.elim, fun _ => trivial⟩
  rcases c with c | c
  · refine Guards.of_heeds (Heeds.map _ (Heeds.of_calls (o := Sum.elim (fun _ => true) fun _ => false) ?_ (calls_draws _ _ 0)))
      (Heeds.leaves_true _)
    rintro (_ | _) e
    · cases e
    · exact fun _ _ => False.elim
  · by_cases hc : ∀ i m a x, c ≠ .stream i m a x
    · refine Guards.of_heeds (Heeds.map _ (heeds_parties X I (rel := fun l a a' => ∃ n, relAt X L N d (n, l) a a') hh
        (fun p w k a a' ⟨n, o, f, q⟩ => ?_) (guards_request T F C _) hc hs)) (Heeds.leaves_true _)
      by_cases e : ∃ r U, w = .seed r U
      · obtain ⟨r, U, rfl⟩ := e
        obtain ⟨x, y, b, hx, rfl⟩ := k r U rfl
        obtain rfl : o = some y.prog := (f x b).trans (by rw [hx]; rfl)
        exact h.read x y hx n _ a a' q
      · obtain rfl := eq_of_alike (fun r U c => e ⟨r, U, c⟩) q
        exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
    · simp only [ne_eq, not_forall, not_not] at hc
      obtain ⟨i, m, a, x, rfl⟩ := hc
      intro δ f h₁ h₂
      simp only [both, parties, bind_map_left]
      exact guards_other (rel := fun l a a' => ∃ n, relAt X L N d (n, l) a a') hh (guards_request T F C _ i m _)
        (fun a a' ⟨n, o, e, k⟩ => h.keys n _ a a' ((show o = none from e) ▸ k)) _ _
        (fun r r' ⟨e, κ, n, o, b, k⟩ => h₁ _ _ ⟨⟨e, n, κ, (show o = none from b) ▸ k⟩, rfl⟩) fun r _ => h₂ _ trivial

theorem heeds_run (F' C' a k) {G : Between S P B RB α} (hG : Heeds (belowFor L N) G) (u : (Z.σ × P.Func) × E.Real) (w t) {d : Y.Table}
    (hs : Tied (Gives X d) u.2) : Heeds N.Unseen (outer X L F' C' a k (G.serve (both X I T F opens Z C) u) w t d) := by
  induction G generalizing u w t d with
  | ret x => trivial
  | draw l f ih => exact fun b => ih b (hG b) u w t hs
  | ask c f ih =>
    exact outer_bind X L N F' C' a k (Z := fun v d' => Tied (Gives X d') v.2.2) (guards_both X I T F opens Z C h c u hs)
      (tied_both X I T F opens Z C F' C' a k c u w t hs) (f := fun r => (f r.1).serve (both X I T F opens Z C) r.2)
      (fun v v' e => by rw [hG.1 _ _ e.1, e.2]) fun v w t d' z => ih v.1 (hG.2 _) v.2 w t z
end SizedHeeding

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type}

/-- The solver that finds the program in its table depends only on blocks that the rules for this program ask for. -/
theorem sized_heeds (T : Serves E S.short P) (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms))
    (Z : P.Simulator B RB) (C : Finset E.Sets) {L : Form S P} {N : L.Rules} {β : E.Program → ℝ} {γ : S.Other → ℝ} (h : L.SparesFor X N β γ)
    {A : Joint S P B RB Prop} (hA : Heeds (L.UnreadFor N) A) (a : E.KeyName) :
    Heeds N.Unseen (Prod.fst <$> (setSolver T X I L.fn opens Z C a A).serve (L.sizing X) fun _ => none) := by
  refine Heeds.map _ fun k => ?_
  show Heeds _ (Prog.serve _ (Prod.fst <$> Prog.serve _ (revealed T X I L.fn opens Z C A) _) _)
  rw [serve_map, revealed_eq]
  refine Heeds.map _ fun s => ?_
  show Heeds _ (Prog.serve _ (Prog.serve _ (aside _ _) _) _)
  rw [aside, serve_map, serve_map, serve_map, serve_map, serve_map]
  refine Heeds.map _ (Heeds.map _ (SizedHeeding.heeds_run X I T L.fn opens Z C h _ _ a k (SizedHeeding.heeds_gated T hA) _ _ _
    ⟨fun _ _ _ g => ?_, fun _ _ _ g => ?_⟩))
  · rcases g with g | g <;> cases g
  · cases g

end SeedEngine.Specified.Proof
