import Ml87.Glaze.Groups.Proof.Engine.HonestTrace
import Ml87.Glaze.Groups.Proof.Engine.Places
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.HonestTail` for keys on small groups.
/-! # A path that passes List passes on each list, toss and view, if the toss of the final check weighs nothing -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical
open Moulin (Fp)
open Moulin.Engine (Setup PartyProg Steps Got Sent Quiet Heard Results Task Var Cell run_lift_bind)
open Moulin.Engine.Hiding (ends_bind ends_true ends_pure ends_iff)
open MoulinUnaided.Engine.Witness.Enter (Stop)
variable {G : Setup} {α β : Type}

theorem hop_send {m : Sent G} {k : Got G → PartyProg G α} {y} (h : Hop₁ (.ask (.send m) k) y) : y = .inr (m, k) := by cases h; rfl
theorem Trace.dead {l} {y : Stop G (Option α)} (h : Trace (.ret none) l y) : y = .inl none := by
  cases h with
  | stop h => cases h; rfl
  | fly h => cases h
theorem Trace.tip {p : PartyProg G α} {l a} (h : Trace p l (.inl a)) : Tip p a := by
  generalize e : (Sum.inl a : Stop G α) = y at h
  induction h with
  | stop h => subst e; exact leaf_next (hops_next h)
  | fly h _ ih => exact leaf_next (hops_next h) _ _ (ih e)
abbrev Closing (G : Setup) := Option Results × Heard G × List (Form × Fp) → Steps G (Ended G)
/-- The code after the program: it keeps shares and outputs, first sends a toss, and passes on each list of opened values if it passes on one. -/
structure Closes (σ : Var → Fp) (K : Closing G) : Prop where
  none : ∀ h seen, K (none, h, seen) = Alternative.failure
  ends : ∀ out h seen l κ, Trace (K (some out, h, seen)).run l (.inl (some κ)) → κ.σ = σ ∧ κ.out = some out
  loose : ∀ out h seen l κ, Trace (K (some out, h, seen)).run l (.inl (some κ)) → (∀ x ∈ l, x.2.coin = (0, 0, 1, 0)) →
    (∀ x ∈ l.head?, x.1.body = {}) ∧ ∀ out' h' seen', ∃ κ', Trace (K (some out', h', seen')).run l (.inl (some κ'))
variable {D : Moulin.Engine.Scene G} {j : Moulin.Engine.Party G} {σ : Var → Fp} {given : Moulin.Engine.Dealt} {K : Closing G}
theorem shows_step (hD : D.t.to = none) (v k h seen) : ∃ m f, (D.shows j σ given (.step false false v k) h seen >>= K).run = .ask (.send m) f ∧ Calm m ∧ m.echo = none ∧ ∀ r : Got G,
    f r = if v.length ≤ r.body.vals.length then (D.shows j σ given (k ⟨h.g, h.y, r.body.vals⟩) ⟨h.g, h.y, r.body.vals⟩ (seen ++ v.zip r.body.vals) >>= K).run else .ret none := by
  simp only [Moulin.Engine.Scene.shows, LawfulMonad.bind_assoc]
  erw [run_lift_bind]
  refine ⟨_, _, rfl, ⟨rfl, nofun, nofun⟩, rfl, fun r => (run_guard ..).trans ?_⟩
  by_cases c : v.length ≤ r.body.vals.length
  · rw [if_pos c]; exact if_pos ⟨c, fun q => nomatch q.1⟩
  · rw [if_neg c]; exact if_neg fun q => c q.1
theorem trace_rounds (hD : D.t.to = none) (q : Request) (cells) {m k} : ∀ (ls : List (List (Fresh × ℕ))) (l : List (Sent G × Got G)) t h seen, l.length = ls.length →
    Trace (D.shows j σ given (q.rounds cells ls t) h seen >>= K).run l (.inr (m, k)) → ∃ t h seen, (D.shows j σ given (q.rounds cells [] t) h seen >>= K).run = .ask (.send m) k
  | [], [], t, h, seen, _, tr => by
    obtain ⟨_, _, e, -⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD [] _ h seen
    cases tr with | stop s => exact ⟨t, h, seen, by erw [e] at s ⊢; cases hop_send s; rfl⟩
  | a :: ls, x :: l, t, h, seen, len, tr => by
    obtain ⟨_, _, e, -, -, n⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD _ _ h seen
    cases tr with
    | fly s tr =>
      erw [e] at s; cases hop_send s
      rw [n] at tr; split at tr
      · exact trace_rounds hD q cells ls l _ _ _ (Nat.succ.inj len) tr
      · cases tr.dead

variable (t : Task G) (j) (L : Moulin.Engine.Layout G)
def Opens (r : Got G) (P : PartyProg G (Option (Ended G))) : Prop := P = .ret none ∨ ∃ (D : Moulin.Engine.Scene G) (σ given : _) (K : Closing G), D.t = t ∧ Closes σ K ∧
  P = (D.shows j σ given (L.run r.body.cells r.g) ⟨r.g, 0, []⟩ [] >>= K).run
variable {t j L}
theorem Opens.guard {r c} [Decidable c] {f : Unit → Steps G (Ended G)} (h : Opens j t L r (f ()).run) : Opens j t L r (guard c >>= f).run := by
  rw [run_guard]; split; exacts [h, .inl rfl]
theorem Trace.map {p : Steps G α} {l a} (g : α → β) (h : Trace p.run l (.inl (some a))) : Trace (g <$> p).run l (.inl (some (g a))) := h.ends (.ret _)
attribute [local irreducible] Moulin.Engine.Hiding.Ends in
theorem Opens.middle {g} (ht : D.t = t) (hL : D.L = L) {lo} {f : _ → Steps G (Ended G)} (hf : ∀ z, Moulin.Engine.Hiding.Ends (· = z.1) (f z).run)
    (swap : ∀ κ κ' D', f (κ', D') = (fun _ => κ') <$> f (κ, D')) : Opens j t L g (D.middle j σ given lo g >>= f).run := by
  subst hL
  unfold Moulin.Engine.Scene.middle
  rw [LawfulMonad.bind_assoc]
  refine .inr ⟨D, σ, given, _, ht, ⟨fun _ _ => rfl, fun out h seen l κ tr => ?_, fun out h seen l κ tr zero => ?_⟩, rfl⟩
  · refine ends_iff.1 (ends_bind (mid := fun z : Ended G × _ => z.1.σ = σ ∧ z.1.out = some out) ?_ fun z hz => ends_iff.2 fun κ l => ends_iff.1 (hf z) κ l ▸ hz) κ tr.tip
    exact ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_pure ⟨rfl, rfl⟩
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Moulin.Engine.toss] at tr ⊢
  erw [run_lift_bind] at tr
  obtain ⟨c, hc, tr⟩ := tr.quiet (Quiet.unif _)
  cases tr with
  | stop s => cases hop_send s
  | @fly _ m k r l _ s tr =>
    cases hop_send s
    refine ⟨fun x e => by cases e; rfl, fun out' h' seen' => ⟨⟨σ, given, out', h', g.body.cells, seen', lo⟩, ?_⟩⟩
    erw [run_lift_bind]
    refine .after hc (.fly (.fly ..) ?_)
    have z : r.coin = (0, 0, 1, 0) := zero _ (.head _)
    have := tr.map (p := f _) fun _ => (⟨σ, given, out', h', g.body.cells, seen', lo⟩ : Ended G)
    rw [← swap] at this
    have w (l y) : r.coin.2.1.2 l y = 0 := by rw [z]; rfl
    simp only [w, zero_smul, Finset.sum_const_zero] at this
    show Trace (f _).run _ _
    simp only [w, zero_smul, Finset.sum_const_zero]
    exact this
variable (t j L) in
def Ahead : ℕ → (Got G → PartyProg G (Option (Ended G))) → Prop
  | 0, k => ∀ r, Opens j t L r (k r)
  | n + 1, k => ∀ r, Then (k r) (Ahead n)
theorem back_swap (F : Moulin.Engine.Front G) (κ x m mw me c) : ({ F with kept := κ } : Moulin.Engine.Front G).back j x m mw me c = (fun _ => κ) <$> F.back j x m mw me c := by
  unfold Moulin.Engine.Front.back
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
attribute [local irreducible] Moulin.Engine.family Moulin.Engine.elt Moulin.Engine.Hiding.Ends Opens Moulin.Engine.Front.back in
theorem ahead_party (D : Moulin.Engine.Scene G) (ht : D.t.to = none) (x) : Then (D.party j x).run (Ahead j D.t D.L 2) := by
  unfold Moulin.Engine.Scene.party Moulin.Engine.Scene.front Moulin.Engine.Scene.products Moulin.Engine.toss
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine .fly (by simp) fun r1 => .guard <| .lift (.family fun _ => .family fun _ => .elt _ (.draw _)) fun ga => .lift (.unif _) fun c => .fly (by simp) fun r2 =>
    .guard <| .guard <| .lift (.unif _) fun u => .lift (.family fun _ => .elt _ (.draw _)) fun pm => .guard <| .fly (by simp [Moulin.Engine.Scene.took, ht]) fun r3 =>
    Opens.guard <| Opens.guard <| Opens.middle (by rfl) (by rfl) (fun z => ends_bind (ends_true _) fun _ _ => ends_back rfl) fun κ κ' D' => ?_
  rw [_root_.map_bind]
  exact bind_congr fun _ => back_swap ⟨D', κ, _, _, _, _, _, _⟩ κ' ..
theorem Then.hop {P : PartyProg G (Option α)} {Q m k} (h : Then P Q) (s : Hop₁ P (.inr (m, k))) : Q k := by
  obtain e | ⟨_, _, e, -, q⟩ := h _ (hops_next s) <;> cases e; exact q

/-- **From List on.** A member's path passes on other replies at List, Toss and Link, with the same shares and formulas. -/
theorem tail_free [Cap] {Γ : Setting} {C} {D : Moulin.Engine.Scene (setup Γ C)} (ht : D.t.to = none) (hL : D.L = layout D.t) {j x pre m₀ r₀ y₁ y₂ post κ}
    (len : pre.length = 3 + (request (order D.t)).R) (tr : Trace (D.party j x).run (pre ++ (m₀, r₀) :: y₁ :: y₂ :: post) (.inl (some κ))) (zero : ∀ y ∈ post, y.2.coin = (0, 0, 1, 0)) :
    (∀ y ∈ post.head?, y.1.body = {}) ∧ ∃ k₀, Trace (D.party j x).run pre (.inr (m₀, k₀)) ∧ ∀ r₀ r₁ r₂ : Got _, (request (order D.t)).A ≤ r₂.body.vals.length →
      ∃ m₁ k₁ m₂ k₂ κ', k₀ r₀ = .ask (.send m₁) k₁ ∧ k₁ r₁ = .ask (.send m₂) k₂ ∧ (Calm m₁ ∧ m₁.echo = none) ∧ (Calm m₂ ∧ m₂.echo = none) ∧
        Trace (k₂ r₂) post (.inl (some κ')) ∧ κ'.σ = κ.σ ∧ κ'.out.map (·.held) = κ.out.map (·.held) := by
  obtain ⟨k₀, t₀, t₁⟩ := tr.split
  rcases pre with _ | ⟨⟨m1, r1⟩, _ | ⟨⟨m2, r2⟩, _ | ⟨⟨m3, r3⟩, pre⟩⟩⟩ <;> try (simp at len; omega)
  have whole := t₀
  cases t₀ with | fly s1 t₀ => ?_
  cases t₀ with | fly s2 t₀ => ?_
  cases t₀ with | fly s3 t₀ => ?_
  obtain e | ⟨D', σ, given, K, hD, cl, e⟩ := (((ahead_party D ht x).hop s1 r1).hop s2 r2).hop s3 r3 <;> rw [e] at t₀
  · cases t₀.dead
  have hD' : D'.t.to = none := hD ▸ ht
  set q := request (order D.t)
  have run : D.L.run r3.body.cells r3.g = q.rounds r3.body.cells q.plan 0 := by
    by_contra ne
    have : D.L.run r3.body.cells r3.g = .done none := by
      rw [hL] at ne ⊢
      rw [show (layout D.t).run r3.body.cells r3.g = if Served D.t then q.program r3.body.cells else .done none from rfl, Request.program] at ne ⊢
      split_ifs at ne ⊢ <;> first | rfl | exact absurd rfl ne
    rw [this, Moulin.Engine.Scene.shows, LawfulMonad.pure_bind, cl.none] at t₀
    cases t₀.dead
  rw [run] at t₀
  obtain ⟨t, h, seen, e₀⟩ := trace_rounds hD' q _ _ _ _ _ _ (by rw [length_plan]; simp only [List.length_cons] at len; omega) t₀
  have walk (r₀ r₁ r₂ : Got _) : ∃ m₁ k₁ m₂ k₂, k₀ r₀ = .ask (.send m₁) k₁ ∧ k₁ r₁ = .ask (.send m₂) k₂ ∧ (Calm m₁ ∧ m₁.echo = none) ∧ (Calm m₂ ∧ m₂.echo = none) ∧
      ∃ h' seen', k₂ r₂ = if q.A ≤ r₂.body.vals.length then (K (some ⟨r₂.body.vals.drop q.A, q.held r3.body.cells t⟩, h', seen')).run else .ret none := by
    obtain ⟨_, _, a₀, -, -, n₀⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' [] _ h seen
    erw [e₀] at a₀; cases a₀
    obtain ⟨m₁, k₁, a₁, c₁, c₁', n₁⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' [] _ ⟨h.g, h.y, r₀.body.vals⟩ (seen ++ ([] : List Form).zip r₀.body.vals)
    obtain ⟨m₂, k₂, a₂, c₂, c₂', n₂⟩ := shows_step (j := j) (σ := σ) (given := given) (K := K) hD' (q.links r3.body.cells t r₁.body.vals)
      (fun h' => .done (some ⟨h'.v.drop q.A, q.held r3.body.cells t⟩)) ⟨h.g, h.y, r₁.body.vals⟩ (seen ++ ([] : List Form).zip r₀.body.vals ++ ([] : List Form).zip r₁.body.vals)
    refine ⟨m₁, k₁, m₂, k₂, ((n₀ r₀).trans (if_pos (Nat.zero_le _))).trans a₁, ((n₁ r₁).trans (if_pos (Nat.zero_le _))).trans a₂, ⟨c₁, c₁'⟩, ⟨c₂, c₂'⟩, ⟨h.g, h.y, r₂.body.vals⟩,
      seen ++ ([] : List Form).zip r₀.body.vals ++ ([] : List Form).zip r₁.body.vals ++ (q.links r3.body.cells t r₁.body.vals).zip r₂.body.vals, (n₂ r₂).trans ?_⟩
    rw [show (q.links r3.body.cells t r₁.body.vals).length = q.A by simp [Request.links], Moulin.Engine.Scene.shows, LawfulMonad.pure_bind]
  obtain ⟨_, _, _, _, a₁, a₂, -, -, h', seen', a₃⟩ := walk r₀ y₁.2 y₂.2
  rw [a₁] at t₁
  cases t₁ with | fly s t₁ => ?_
  cases hop_send s
  rw [a₂] at t₁
  cases t₁ with | fly s t₁ => ?_
  cases hop_send s
  rw [a₃] at t₁
  split at t₁
  swap; · cases t₁.dead
  obtain ⟨body, free⟩ := cl.loose _ _ _ _ _ t₁ zero
  refine ⟨body, k₀, whole, fun r₀ r₁ r₂ long => ?_⟩
  obtain ⟨m₁, k₁, m₂, k₂, b₁, b₂, c₁, c₂, h'', seen'', b₃⟩ := walk r₀ r₁ r₂
  obtain ⟨κ', t'⟩ := free ⟨r₂.body.vals.drop q.A, q.held r3.body.cells t⟩ h'' seen''
  exact ⟨m₁, k₁, m₂, k₂, κ', b₁, b₂, c₁, c₂, by rw [b₃, if_pos long]; exact t', (cl.ends _ _ _ _ _ t').1.trans (cl.ends _ _ _ _ _ t₁).1.symm,
    by rw [(cl.ends _ _ _ _ _ t').2, (cl.ends _ _ _ _ _ t₁).2]; rfl⟩

end Glaze.Game.Joined.OnEngine
