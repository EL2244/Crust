import RangeKeys.Proof.Cells
import Common.Tools.Calls
import Common.Hops.Proof.PassOwn
/-! # Calls of the layers: profiles, own calls, and the reduction as the run of its layer -/
noncomputable section
namespace RangeKeys.Count
open Common Common.Hop ShortLived Classical Finset Function Reshare
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ} {Q Q' Z σ I' α' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## The steps' calls of the hashes -/
/-- The needs that are calls of `H` or `G`. -/
def loud : Need G → Bool | .hash _ | .commit .. | .test .. => true | _ => false
theorem wide (l : Party G) (π : Plan G) : G.D ≤ 2 * G.N * G.Λ := by
  have h1 : 1 ≤ G.Λ := (π.deal.key l).pos
  have h2 : G.D ≤ G.N := by have := l.pos; unfold Setting.D Setting.f; omega
  nlinarith
theorem pads_calls (κ π v ops) : (pads (G := G) κ π v ops).Calls loud G.D :=
  .bind_le (.each fun _ => .call_one _) (fun _ => .pure _ 0) (by simp)
theorem respond_calls (s : State G) (κ l π v c) : (respond s κ l π v c).Calls loud 0 :=
  .ite (.map (.call_zero rfl 0)) (.pure _ 0)
theorem quiet_each {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 :=
  (Prog.Calls.each h).mono (by simp)
theorem act_calls (a : Rho × Mat) (s : State G) (κ l) (x : Ask G) : (act s κ l a x).Calls loud (2 * G.N * G.Λ + 2) := by
  have hh (x) : (needHash x : Step G Out).Calls loud 1 := .call_one _
  cases x with
  | deal =>
    exact .ite (.pure _ _) (.bind_le (quiet_each fun _ => .call_zero rfl 0)
      (fun _ => .bind (quiet_each fun _ => .call_zero rfl 0) fun _ => .pure _ 0) (by omega))
  | take i => exact .ite (.bind_le (quiet_each fun _ => .call_zero rfl 0) (fun _ => .pure _ 0) (by omega)) (.pure _ _)
  | give i cm => exact .pure _ _
  | echoDeal d => exact .pure _ _
  | spares =>
    simp only [act]; split
    · exact .ite (.bind_le (quiet_each fun _ => quiet_each fun _ => .ite (.call_zero rfl 0) (.pure _ 0))
        (fun _ => .pure _ 0) (by omega)) (.pure _ _)
    · exact .pure _ _
  | echoPlan π => exact .pure _ _
  | openKey =>
    simp only [act]; split
    · exact .ite (.map (.call_zero rfl _)) (.pure _ _)
    · exact .pure _ _
  | vouch ops terms =>
    simp only [act]; split
    · rename_i π _
      exact .ite (.bind_le (pads_calls ..) (fun _ => .pure _ 0) (by have := wide l π; omega)) (.pure _ _)
    · exact .pure _ _
  | request v msg sum =>
    simp only [act]; split
    · exact .ite (.bind_le (.digest hh _ _) (fun _ => .pure _ 0) (by omega)) (.pure _ _)
    · exact .pure _ _
  | «open» v =>
    simp only [act]; split
    · exact .ite (.map (.call_zero rfl _)) (.pure _ _)
    · exact .pure _ _
  | answer v ops =>
    simp only [act]; split
    · rename_i π r _ _
      refine .ite ?_ (.pure _ _)
      cases (s.proc κ l).known v with
      | some c => exact (respond_calls ..).mono (by omega)
      | none =>
        refine .bind_le (b := 2) (pads_calls ..) (fun o => ?_) (by have := wide l π; omega)
        cases o with
        | none => exact .pure _ _
        | some pad => exact .bind_le (.challengeOf hh _ _) (fun _ => .ite (respond_calls ..) (.pure _ 0)) (by omega)
    · exact .pure _ _

/-! ## The common frame -/
section Frame
variable (ν : (z : Z) → PMF (V z)) (src : I' → Under R' V (Rho × Mat)) (h : Bytes → Under R' V Out) (start : σ)
  (meet : Meet G R' V σ) (last : Rho × Mat → Keys G → Forgery G → State G → Under R' V α')
/-- A call of a hash that is met with no change of state is answered so by the layer. -/
theorem around_profile {o' : Q' → Bool} {c : ℕ → ℕ}
    (hash : ∀ A x u, ∃ f, meet A (.hash x) u = (·, u) <$> f ∧ ∀ k, Weigh o' k f (c k))
    (commit : ∀ A e op u, ∃ f, meet A (.commit e op) u = (·, u) <$> f ∧ ∀ k, Weigh o' k f (c k)) :
    (around ν src h start meet last).Profile Move.isHash o' c := by
  rintro (x | ⟨e, op⟩ | _ | _) ⟨c, s, u⟩ hx
  · obtain ⟨f, e, hf⟩ := hash c.1.2 x u
    refine ⟨f, ?_, hf⟩
    simp only [around, Law.nest, host, serve_map, serve_call, meetAll, e, Functor.map_map]; rfl
  · obtain ⟨f, e, hf⟩ := commit c.1.2 e op u
    refine ⟨f, ?_, hf⟩
    simp only [around, Law.nest, host, serve_map, serve_call, meetAll, e, Functor.map_map]; rfl
  · exact absurd hx (by simp [Move.isHash])
  · exact absurd hx (by simp [Move.isHash])
/-- Own calls, if a call of `H` and each loud need make at most one marked call and nothing else makes any. -/
theorem around_own (hG : G.Fit E w) {c : Q' ⊕ Z → Bool} (hs : ∀ i, (src i).Calls c 0) (hh : ∀ x, (h x).Calls c 1)
    (hm : ∀ A y u, (meet A y u).Calls c (loud y).toNat) (hl : ∀ a pub f s, (last a pub f s).Calls c 0)
    {𝒜 : Adversary G} {n : ℕ} (m : ℕ) (hA : Sends Move.isHash 𝒜 n) :
    (around ν src h start meet last).Own Move.isHash c 𝒜 (G.extra w n m) := by
  have onH {β : Type} {p : P β} (hp : p.Calls (fun _ => true) w) : (p.via h).Calls c w :=
    (Prog.Calls.via (k := 1) (fun x => hh x) hp).mono (by omega)
  have spend {β : Type} {p : Under R' V β} {k : ℕ} (hp : p.Calls c k) : Law.Spends c p k fun _ _ => True :=
    spends_of hp.law (RangeKeys.leaves_true p)
  have hN : w ≤ G.N * w := Nat.le_mul_of_pos_left _ hG.size.1
  refine (Pass.owns _ _ _ _ _ _ _ _ (around ν src h start meet last) _ c 𝒜 n hA).1 (fun _ => True) _ ⟨fun i => spend ?_, ?_, ?_⟩
  · exact .bind_le (hs i) (fun _ => .bind (.each fun _ => onH hG.calls.1) fun _ => .pure _ 0) (by omega)
  · rintro (x | ⟨e, op⟩ | ⟨κ, l, x⟩ | ⟨i, y⟩) ⟨k, s, u⟩ hx -
    · exact absurd rfl hx
    · exact absurd rfl hx
    · refine spend (.map (.map ?_))
      simp only [host, serve_ite, serve_via, serve_call]
      exact .ite (.pure _ _) ((Prog.Calls.serve (k := 1) (fun y u => (hm _ y u).mono (by simp)) (act_calls ..) u).mono (by omega))
    · refine spend (.map (.map ?_))
      simp only [host, serve_ite, serve_map, serve_call]
      exact .ite (.map (.map ((onH (hG.calls.2.1 _ _)).mono (by omega)))) (.pure _ _)
  · exact fun f u _ => ((hl ..).mono (Nat.zero_le _)).law
end Frame
theorem via_quiet {c : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, (g x).Calls c 0) (p : Prog Q R α) :
    (p.via g).Calls c 0 :=
  (Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun x => (hg x).mono (by simp)) (.none p 0)).mono (by simp)
theorem cellH_quiet (c : Q' → Bool) (x : Bytes) : (cellH x : Under R' (Cell.Ans G) Out).Calls (onBelow c) 0 := .call_zero rfl 0
theorem cell_quiet (c : Q' → Bool) (z : Own G) : (cell z : Under R' (Cell.Ans G) _).Calls (onBelow c) 0 := .call_zero rfl 0
theorem judge_quiet (c : Q' → Bool) (b : Bool) (a pub f) (s : State G) : ((fun x => decide (Core b a f x s)) <$>
    (facts a pub f).via (cellH : Bytes → Under R' (Cell.Ans G) Out)).Calls (onBelow c) 0 := .map (via_quiet (cellH_quiet c) _)

/-! ## The layer on hidden names -/
theorem named_calls (A : Mat) (y : Need G) : (named E A y).Calls (onBelow (· matches .ask ..)) (loud y).toNat := by
  have vec (e l) : (vecAt E e l).Calls (onBelow (· matches .ask ..)) 0 :=
    .bind (cell_quiet _ _) fun _ => .bind (cell_quiet _ _) fun _ => .pure _ 0
  have op (e l) : (opAt E e l).Calls (onBelow (· matches .ask ..)) 0 :=
    .bind (.call_zero rfl 0) fun _ => .bind (cell_quiet _ _) fun _ => .pure _ 0
  have vecs (κ π v l) : (vecsAt E κ π v l).Calls (onBelow (· matches .ask ..)) 0 :=
    .bind (quiet_each fun _ => .ite (.pure _ 0) (vec ..)) fun _ => .pure _ 0
  cases y with
  | hash x => exact .call_one _
  | commit e op => exact .call_one _
  | test e op => exact .map (.call_one _)
  | sealed e => exact .bind (cell_quiet _ _) fun _ => .bind (.call_zero rfl 0) fun _ => .pure _ 0
  | points e => exact .map (cell_quiet _ _)
  | spare e l =>
    exact .bind (.call_zero rfl 0) fun _ => .bind (cell_quiet _ _) fun _ => .bind (vec ..) fun _ =>
      .bind (cell_quiet _ _) fun _ => .pure _ 0
  | openings κ π w l => exact quiet_each fun _ => .ite (.pure _ 0) (op ..)
  | response κ π v l c => exact .bind (vecs ..) fun _ => .bind (vecs ..) fun _ => .pure _ 0

/-! ## The layer on the box of pads by digest -/
theorem route_quiet (c : Q' → Bool) (y : ToSigner G ⊕ Own G) : (route (R' := R') y).Calls (onBelow c) 0 := by
  rcases y with (_ | _ | _ | _) | _
  exacts [cellH_quiet _ _, .pure _ 0, .pure _ 0, .pure _ 0, cell_quiet _ _]
theorem answerF_calls (e : Label G) (op u) : (answerF e op u).Calls (onBelow fun _ => true) 1 := by
  unfold answerF; split
  exacts [.map (.call_one _), .call_one _]
theorem answerF_weigh (e : Label G) (op u k) : Weigh (fun _ => true) k (answerF e op u) (max k 1) := by
  unfold answerF; split
  exacts [weigh_map _ (weigh_side _ (le_max_right ..)), weigh_below rfl (le_max_left ..)]

/-! ## The reduction to one signer -/
/-- Code of the reduction that does not call `H`. -/
structure Quiet (p : Sim G α) : Prop where run : ∀ u, Prog.Calls (onBelow ShortLived.Move.isHash) (p u) 0
namespace Quiet
theorem pure (a : α) : Quiet (Pure.pure a : Sim G α) := ⟨fun _ => .pure _ 0⟩
theorem bind {p : Sim G α} {f : α → Sim G β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  ⟨fun u => .bind (h.run u) fun r => (h' r.1).run r.2⟩
theorem map {p : Sim G α} (f : α → β) (h : Quiet p) : Quiet (f <$> p) := ⟨fun u => .bind (h.run u) fun _ => .pure _ 0⟩
theorem get : Quiet (get : Sim G (Shown G)) := ⟨fun _ => .pure _ 0⟩
theorem modify (f : Shown G → Shown G) : Quiet (modify f : Sim G Unit) := ⟨fun _ => .pure _ 0⟩
theorem draw (p : PMF α) : Quiet (StateT.lift (sample p) : Sim G α) := ⟨fun _ _ => trivial⟩
theorem own (z : Own G) : Quiet (own z) := ⟨fun _ => .bind (.call_zero rfl 0) fun _ => .pure _ 0⟩
theorem signer {m : ToSigner G} (h : m.isHash = false) : Quiet (signer m) :=
  ⟨fun _ => .bind (.call_zero (x := Sum.inl m) h 0) fun _ => .pure _ 0⟩
theorem ite {c : Prop} [Decidable c] {p p' : Sim G α} (h : Quiet p) (h' : Quiet p') : Quiet (if c then p else p') := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Sim G α} (h : ∀ i, Quiet (f i)) : Quiet (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => pure _
theorem display (e : Label G) {c : Sim G (Cover G)} (h : Quiet c) : Quiet (display e c) :=
  bind get fun _ => ite (bind h fun _ => bind (own _) fun _ => bind (draw _) fun _ => modify _) (pure _)
theorem reveal (A : Mat) (e : Label G) : Quiet (reveal A e) := display e (map _ (own _))
theorem opShare (e : Label G) (l) : Quiet (opShare E e l) := bind (own _) fun _ => bind get fun _ => pure _
theorem vecShare (e : Label G) (l) : Quiet (vecShare E e l) := bind (own _) fun _ => bind (own _) fun _ => pure _
theorem rest (κ) (π : Plan G) (v) : Quiet (rest κ π v) :=
  bind (each fun _ => ite (pure _) (ite (own _) (bind get fun _ => pure _))) fun _ => pure _
theorem planted (A κ) (π : Plan G) (v) : Quiet (planted A κ π v) := bind (own _) fun _ => bind (rest ..) fun _ => by
  rcases v with _ | ⟨v, r⟩ <;> exact bind (signer rfl) fun _ => pure _
theorem side (κ) (π : Plan G) (v l) : Quiet (side E κ π v l) :=
  bind (each fun _ => ite (pure _) (vecShare ..)) fun _ => pure _
theorem answerG (e : Label G) (op) : Quiet (answerG e op) := bind get fun _ => by
  split
  exacts [map _ (own _), bind (own _) fun _ => bind (own _) fun _ => pure _]
end Quiet
theorem simulated_calls (A : Mat) (τ) (y : Need G) (u) :
    Prog.Calls (onBelow ShortLived.Move.isHash) (simulated E A τ y u) (loud y).toNat := by
  cases y with
  | hash x => exact .bind (b := 0) (.call_one _) fun _ => .pure _ 0
  | commit e op => exact ((Quiet.answerG e op).run u).mono (Nat.zero_le _)
  | test e op =>
    exact ((Quiet.bind .get fun _ => .ite (.map _ (.answerG ..)) (.pure _)).run u).mono (Nat.zero_le _)
  | sealed e => exact (Quiet.own _).run u
  | points e => exact (Quiet.map _ (.own _)).run u
  | spare e l =>
    exact (Quiet.bind (.reveal ..) fun _ => .bind (.opShare ..) fun _ => .bind (.vecShare ..) fun _ =>
      .bind (.own _) fun _ => .bind .get fun _ => .pure _).run u
  | openings κ π w l =>
    have tail : Quiet (each G.D fun i => if (π.place (w.map (·.1)) i).1 ∈ G.C then pure 0
        else opShare E (κ, π.place (w.map (·.1)) i) l) := .each fun _ => .ite (.pure _) (.opShare ..)
    refine (Quiet.bind (.map _ (.each fun _ => .ite (.pure _) (.reveal ..))) fun _ => ?_).run u
    exact .ite (.bind (.display _ (.planted ..)) fun _ => tail) (.bind (.reveal ..) fun _ => tail)
  | response κ π v l c =>
    have tail (top : Vec 5 Fq) : Quiet (do pure (top + (← side E κ π (some v) l) + scale c (← side E κ π none l)) : Sim G _) :=
      .bind (.side ..) fun _ => .bind (.side ..) fun _ => .pure _
    exact (Quiet.ite (.bind (.signer rfl) fun _ => .bind (.own _) fun _ => .bind (.own _) fun _ => .bind (.pure _) tail)
          (.bind (.vecShare ..) fun _ => .bind (.vecShare ..) fun _ => .bind (.pure _) tail)).run u
/-- A call of `G` reads the lots shown and at most two private cells. -/
theorem answerG_reads (e : Label G) (op : Op) (u : Shown G) : ∃ f : Lower G (Dig × Cover G), answerG e op u = (·, u) <$> f ∧
    ∀ k, Weigh ShortLived.Move.isHash k f (max k 2) := by
  have two (k : ℕ) : 2 ≤ max k 2 := le_max_right ..
  cases h : (u e).filter (·.1 = op) with
  | some y =>
    refine ⟨(fun o : Dig × Cover G => (o.1, y.2)) <$> call (Sum.inr (Own.sealed e)), ?_,
      fun k => weigh_map _ (weigh_side _ (by have := two k; omega))⟩
    show (match (u e).filter (·.1 = op) with | some y => _ | none => _ : Sim G _) u = _
    rw [h]; rfl
  | none =>
    refine ⟨.ask (.inr (.cm e op)) fun d : Dig => .ask (.inr (.pad e d)) fun p : Cover G => .ret (d, p), ?_,
      fun k => ⟨by have := two k; omega, fun _ => ⟨by have := two k; omega, fun _ => trivial⟩⟩⟩
    show (match (u e).filter (·.1 = op) with | some y => _ | none => _ : Sim G _) u = _
    rw [h]; rfl
theorem toOne_eq (𝒜 : Adversary G) (τ) : toOne E 𝒜 τ = (oneLayer E τ).run 𝒜 := by
  funext a
  rw [oneLayer, around_flat, toOne]
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun k => congrArg (fun h => Prog.serve h _ _ >>= _) ?_))
  funext x K
  rcases x with y | y <;> rfl
theorem toOne_leaves {𝒜 : Adversary G} {m : ℕ} (h : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) (τ a) :
    Leaves (·.2.length ≤ m) (toOne E 𝒜 τ a) :=
  RangeKeys.leaves_bind (leaves_serve (P := (·.2.length ≤ m)) (leaves_any _ fun _ => RangeKeys.leaves_bind
    (leaves_serve (leaves_serve (h _) _ _) _ _) fun _ h => by exact h) _ _) fun _ h => by exact h

theorem _root_.RangeKeys.counts : Counts := by
  intro G E w hG 𝒜 n m hA
  refine ⟨⟨around_profile _ _ _ _ _ _ (fun _ x _ => ⟨cellH x, rfl, fun k => weigh_side _ (le_max_right ..)⟩)
      fun _ e op _ => ⟨askAt e op, rfl, fun k => weigh_below rfl (le_max_left ..)⟩,
    around_own _ _ _ _ _ _ hG (fun _ => .sample _ 0) (fun _ => .call_one _) (fun A y _ => .map (named_calls A y))
      (judge_quiet _ _) m hA.1⟩,
    ⟨around_profile _ _ _ _ _ _ (fun _ x _ => ⟨cellH x, rfl, fun k => weigh_side _ (le_max_right ..)⟩)
      fun _ e op u => ⟨answerF e op u, rfl, answerF_weigh e op u⟩,
    around_own _ _ _ _ _ _ hG (fun _ => .sample _ 0) (fun _ => .call_one _) (fun A y u => ?_) (judge_quiet _ _) m hA.1⟩,
    fun τ => ⟨around_profile _ _ _ _ _ _
      (fun _ x _ => ⟨call (Sum.inl (ShortLived.Move.hash x : ToSigner G)), rfl, fun k => weigh_below rfl (le_max_left ..)⟩)
      fun _ e op u => answerG_reads e op u,
    around_own _ _ _ _ _ _ hG (fun _ => .pure _ 0) (fun _ => .call_one _) (fun A y u => simulated_calls A _ y u)
      (fun _ _ _ _ => .pure _ 0) m hA.1, toOne_eq 𝒜 τ, toOne_leaves hA.2 τ⟩⟩
  cases y with
  | commit e op => exact .map (answerF_calls ..)
  | test e op => exact .map (answerF_calls ..)
  | _ => exact (via_quiet (route_quiet _) _).mono (Nat.zero_le _)
end RangeKeys.Count
