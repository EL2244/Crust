import Graupel.Keygen.Joins.Witness.Quiet
/-! # The forger wins each form -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (sure_bind sure_map sure_pure sure_all sure_skip Opens)
open Turns

theorem four : Four := fun _ _ => by
  refine ⟨fun _ _ _ _ => ⟨?_, ?_⟩, fun _ _ _ _ _ _ => ⟨?_, ?_⟩⟩
  iterate 2
    exact ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
    exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩

attribute [local irreducible] signature zero

/-! ## Goals on a log with no step -/
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Config S} {G : (z : O) → RO z} {h : Threshold.Holding τ} {m σ}
  (ok : On G (S.verify w.log.pub h.key m σ) id) (safe : M.Protects w.log true h)
include ok safe
theorem on_forged {P} (new : P w.log ⟨h, m, σ⟩) : On G (M.forged 4 P ⟨h, m, σ⟩ w) id :=
  sure_map.2 (sure_map.2 (ok.mono fun _ v => ⟨⟨v, safe⟩, new⟩))
theorem on_more {budget} (none : budget w.log h m = 0) : On G (M.oneMore budget (h, m, [σ]) w) id :=
  sure_bind.2 (sure_bind.2 (ok.mono fun _ v => ⟨fun _ m => List.mem_singleton.1 m ▸ v, List.nodup_singleton _, safe, none.trans_lt Nat.one_pos⟩))
theorem on_points {β : Type} {r : τ.Sig → Prog O RO β} {f : β → Bytes} {p : Prog O RO (List Bytes)} (none : On G p (· = [])) :
    On G ([σ].mapM (fun s => S.verify w.log.pub h.key m s >>= fun ok => r s >>= fun y => pure (s, ok, f y)) >>= fun l => p >>= fun p =>
      pure (M.Protects w.log true h ∧ ((∃ e ∈ l, e.2.1 ∧ e.2.2 ∉ p) ∨ ∃ e ∈ l, ∃ e' ∈ l, e.2.1 ∧ e'.2.1 ∧ e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2))) id :=
  sure_bind.2 (sure_bind.2 (sure_bind.2 (ok.mono fun _ v => sure_bind.2 (sure_all _ fun _ => none.next
    ⟨safe, .inl ⟨_, .head _, v, List.not_mem_nil⟩⟩))))
end
theorem first_one {H : Type} {n : ℕ} (pos : 0 < n) (h : H) (m σ) : first n (h, m, [σ]) = (h, m, [σ]) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 pos; simp [first]

/-! ## Forms with stages -/
section
variable {E : Evaluator} {Aux Mark O X Y D α : Type} {RO : O → Type} {S : Scheme (Keys.terms Aux Mark) O RO} (P : Form E S X Y α)
  {T N : ℕ} (C : Finset Party) {c : Count} (msg : Bytes) (out : PK → Sig → α)
def Beaten : Prop := Routes P.oracles ∧ ∀ (w : Config S), (∃ s, Opens w.log.pub.pk s) → w.log.events = C.toList.map (Event.corrupt (S := S)) →
  ∀ G (g : (z : Oracle) → z.Ans), (∀ z, On G (P.oracles.up z) (· = g z)) →
    On G (P.win [] (P.out (out w.log.pub.pk (signature (fun x => g (.H x)) w.log.pub.pk msg))) w) id
variable {P C msg out}
theorem form_stores (l : List (Stored D)) : let s := l.foldr (P.signing T N C c D).store (P.signing T N C c D).init
    s.2.1.log.events = C.toList.map (Event.corrupt (S := S)) ∧ s.2.2 = [] ∧ ∀ i ∈ s.1.1, ∃ y ∈ l, y.secrets.id = i := by
  induction l with
  | nil => exact ⟨rfl, rfl, fun _ m => absurd m (notMem_empty _)⟩
  | cons y l ih => exact ⟨ih.1, ih.2.1, fun i m => (mem_insert.1 m).elim (fun e => ⟨y, .head _, e.symm⟩) fun m =>
      (ih.2.2 i m).imp fun _ u => ⟨.tail _ u.1, u.2⟩⟩
theorem Beaten.wins (h : Beaten P C msg out) : Wins (P.later T N C c D) msg out := sure_over h.1 fun t o y l e G g u => by
  subst e
  obtain ⟨a, b, -⟩ := form_stores (P := P) (T := T) (N := N) (C := C) (c := c) l
  generalize List.foldr (P.signing T N C c D).store (P.signing T N C c D).init l = s at a b
  obtain ⟨k, w, r⟩ := s
  cases b
  have := h.2 ⟨{ w.log with pub := y.secrets.table }, update w.state y.secrets.id (P.load y.secrets), w.shared⟩ o a G g u
  refine on_forger (F := P.signing T N C c D) (out := out y.secrets.table.pk) u ?_
  exact sure_map.2 (Graupel.Control.Sure.mono this fun _ => .inr)
theorem Beaten.held (h : Beaten P C msg out) (W : OnRequest.Rule S) : Beaten (P.held W) C msg out := ⟨h.1, fun w o e G g u =>
  h.2 ⟨W.log w.log, _, _⟩ o (by simp [OnRequest.Rule.log, e, List.filterMap_map]) G g u⟩
end

theorem signingWon : SigningWon := fun c E F T N C D msg few => by
  intro W h
  have base (w : Config (scheme F T N)) (o : ∃ s, Opens w.log.pub.pk s) (e : w.log.events = C.toList.map (Event.corrupt (S := scheme F T N)))
      (G) (g : (z : Oracle) → z.Ans)
      (u : ∀ z, On G (Routing.alone.up z) (· = g z)) : let k := h w.log.pub.pk
      On G ((scheme F T N).verify w.log.pub k.key msg (signature (fun x => g (.H x)) w.log.pub.pk msg)) id ∧
      (model F T N).Protects w.log true k ∧ #{c ∈ k.com.parties | ¬ (model F T N).Honest w.log k c} < k.com.T := by
    intro k
    have few : #{c ∈ k.com.parties | ¬ (model F T N).Honest w.log k c} < k.com.T := (card_le_card fun c m =>
      let ⟨i, a, b⟩ := of_not_honest e ⟨c, rfl⟩ (mem_filter.1 m).2; mem_toList.1 ((show i = c from a) ▸ b)).trans_lt few
    exact ⟨on_accepts (fun x => u (.H x)) _ _ o, protects e few rfl few, few⟩
  have a : Beaten (plain F T N C) C msg fun pk σ => ⟨h pk, msg, σ⟩ := ⟨routes_alone, fun w o e G g u =>
    have ⟨v, p, f⟩ := base w o e G g u
    show On G (Release.goal F T N [] _ w) id from on_forged v p fun _ _ => new e f fun _ _ x => let ⟨_, _, s, _⟩ := x; not_started e s⟩
  refine ⟨a.wins, (a.held W).wins, fun form n pos => ?_⟩
  have b : Beaten (lists F T N C form n) C msg fun pk σ => (h pk, msg, [σ]) := ⟨routes_alone, fun w o e G g u => by
    obtain ⟨v, p, f⟩ := base w o e G g u
    refine (congrArg (fun a => On G (Keys.Strong.Plain.goal F T N form [] a w) id) (first_one pos ..)).mpr ?_
    cases form
    · refine on_points v p
        (Graupel.Control.Sure.via (g := Graupel.Control.answers F G fun _ => 0) (fun x => by cases x <;> rfl)
          (sure_skip fun _ => on_events e fun _ => rfl))
    · refine on_more v p ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem ?_)))
      rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, s, _⟩
      exact not_started e s⟩
  exact ⟨b.wins, (b.held W).wins⟩
theorem crewsWon : CrewsWon := fun c E F Z C D msg few more => by
  intro W t
  have base (w : Config (Crew.scheme F Z)) (o : ∃ s, Opens w.log.pub.pk s) (e : w.log.events = C.toList.map (Event.corrupt (S := Crew.scheme F Z)))
      (G) (g : (z : Oracle) → z.Ans) (u : ∀ z, On G (call (R := Crew.Oracle.Ans) (Sum.inl z)) (· = g z)) : let k := Crew.holding Z w.log.pub.pk
      On G ((Crew.scheme F Z).verify w.log.pub k.key msg (signature (fun x => g (.H x)) w.log.pub.pk msg)) id ∧
      (Crew.model F Z).Protects w.log true k ∧ #{c ∈ k.com.parties | ¬ (Crew.model F Z).Honest w.log k c} < k.com.T := by
    intro k
    have few : #{c ∈ k.com.parties | ¬ (Crew.model F Z).Honest w.log k c} ≤ Z.f := (card_le_card fun c m =>
      let ⟨i, a, b⟩ := of_not_honest e ⟨c, rfl⟩ (mem_filter.1 m).2; mem_toList.1 ((show i = c from a) ▸ b)).trans few
    exact ⟨on_accepts (fun x => u (.H x)) _ _ o, protects e (few.trans_lt more) rfl few, few.trans_lt more⟩
  have a : Beaten (crews C F Z) C msg fun pk σ => ⟨Crew.holding Z pk, msg, σ⟩ := ⟨routes_beside _, fun w o e G g u =>
    have ⟨v, p, f⟩ := base w o e G g u
    on_forged (M := Crew.model F Z) v p fun _ _ _ => new e f fun _ _ ⟨⟨_, _, _, _, _, s⟩, _⟩ => no_step e s⟩
  refine ⟨a.wins, (a.held W).wins, fun form n pos => ?_⟩
  have b : Beaten (crewLists C F Z form n) C msg fun pk σ => (Crew.holding Z pk, msg, [σ]) := ⟨routes_beside _, fun w o e G g u => by
    obtain ⟨v, p, f⟩ := base w o e G g u
    refine (congrArg (fun a => On G (Keys.Strong.Zero.goal F Z form [] a w) id) (first_one pos ..)).mpr ?_
    cases form
    · refine on_points v p
        (Graupel.Control.Sure.via (g := Graupel.Control.answers F.toPrimitives (fun z => G (.inl z)) fun _ => 0) (fun x => by cases x <;> rfl)
          (sure_skip fun _ => on_events e fun _ => rfl))
    · refine on_more v p ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem ?_))
      rintro _ ⟨_, _, _, _, x⟩
      exact not_trivial f (fun _ _ ⟨_, ⟨_, _, _, _, _, s⟩, _⟩ => no_step e s) x⟩
  exact ⟨b.wins, (b.held W).wins⟩
theorem tokensWon : TokensWon := fun c E F Z C D msg few more => by
  intro t h
  have base (w : Config (Turns.Whole.scheme F Z)) (o : ∃ s, Opens w.log.pub.pk s)
      (e : w.log.events = C.toList.map (Event.corrupt (S := Turns.Whole.scheme F Z)))
      (G) (g : (z : Oracle) → z.Ans) (u : ∀ z, On G (call (R := Crew.Oracle.Ans) (Sum.inl z)) (· = g z)) : let k := h w.log.pub.pk
      On G ((Turns.Whole.scheme F Z).verify w.log.pub k.key msg (signature (fun x => g (.H x)) w.log.pub.pk msg)) id ∧
      (Turns.Whole.model F Z).Protects w.log true k ∧ #{c ∈ k.com.parties | ¬ (Turns.Whole.model F Z).Honest w.log k c} < k.com.T := by
    intro k
    have few : #{c ∈ k.com.parties | ¬ (Turns.Whole.model F Z).Honest w.log k c} ≤ Z.f := (card_le_card fun c m =>
      let ⟨i, a, b⟩ := of_not_honest e ⟨c, rfl⟩ (mem_filter.1 m).2; mem_toList.1 ((show i = c from a) ▸ b)).trans few
    exact ⟨on_accepts (fun x => u (.H x)) _ _ o, protects e (few.trans_lt more) rfl few, few.trans_lt more⟩
  refine ⟨Beaten.wins ⟨routes_beside _, fun w o e G g u => ?_⟩, fun form n pos => Beaten.wins ⟨routes_beside _, fun w o e G g u => ?_⟩⟩ <;>
    obtain ⟨v, p, f⟩ := base w o e G g u
  · exact show On G (Turns.Whole.Pass.goal F Z [] _ w) id from
      on_forged v p fun _ _ _ => new e f fun _ _ x => let ⟨⟨_, _, _, _, _, s⟩, _⟩ := x; no_step e s
  refine (congrArg (fun a => On G (form.goal F Z [] a w) id) (first_one pos ..)).mpr ?_
  cases form
  · refine on_points v p
      (Graupel.Control.Sure.via (g := fun
        | .oracle z => G (.inl z) | .hash x => F.hash (.inl x) | .prf _ x => F.prf 0 (.inl x)) (fun x => by cases x <;> rfl)
        (sure_skip fun _ => on_events e fun _ => rfl))
  · refine on_more v p ((Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem ?_))
    rintro _ ⟨_, _, _, _, x⟩
    exact not_trivial f (fun _ _ ⟨_, ⟨_, _, _, _, _, s⟩, _⟩ => no_step e s) x

/-! ## The flat form -/
section
open Flat.Tamper.Joins
variable {E : Flat.Evaluator} {F : Flat.Primitives E} {T N : ℕ} {C : Finset Party} {D : Type}
theorem flat_stores (l : List (Stored D)) : let s := l.foldr (signing F T N C D).store (signing F T N C D).init
    s.2.log.events = C.toList.map (Event.corrupt (S := Flat.scheme F T N)) ∧ ∀ i ∈ s.1.1, ∃ y ∈ l, y.secrets.id = i := by
  induction l with
  | nil => exact ⟨rfl, fun _ m => absurd m (notMem_empty _)⟩
  | cons y l ih => exact ⟨ih.1, fun i m => (mem_insert.1 m).elim (fun e => ⟨y, .head _, e.symm⟩) fun m =>
      (ih.2 i m).imp fun _ u => ⟨.tail _ u.1, u.2⟩⟩
theorem flatWon : FlatWon := fun E F T N C D msg few => sure_over (routes_beside _) fun t o y l e G g u => by
  subst e
  have e : ((signing F T N C D).store y (List.foldr (signing F T N C D).store (signing F T N C D).init l)).2.log.events = _ :=
    (flat_stores (F := F) (T := T) (N := N) (C := C) (y :: l)).1
  generalize hs : (signing F T N C D).store y _ = s at e
  have pk : s.2.log.pub.pk = y.secrets.table.pk := hs ▸ rfl
  let G' : (z : Flat.Oracle) → z.Ans := fun
    | .inl (.inr (.expandA ρ)) => G (.inl (.expandA ρ)) | .inl (.inr (.halvesSk s)) => G (.inl (.halvesSk s))
    | .inl (.inr (.halvesOk s)) => G (.inl (.halvesOk s)) | z => G (.inr z)
  let k : Threshold.Holding Flat.types := ⟨y.secrets.table.pk, Flat.committee T N⟩
  have few : #{c ∈ k.com.parties | ¬ (Flat.model F T N).Honest s.2.log k c} < k.com.T := (card_le_card fun c m =>
      let ⟨i, a, b⟩ := of_not_honest e ⟨c, rfl⟩ (mem_filter.1 m).2; mem_toList.1 ((show i = c from a) ▸ b)).trans_lt few
  refine on_signing (F := signing F T N C D) (h := fun x => G' (.inl (Flat.Top.inner (.inl (.H x))))) (fun _ _ h => h) ?_
  refine sure_map.2 (Graupel.Control.Sure.via (g := G') (fun z => ?_) (sure_bind.2 (sure_map.2 ((on_accepts
    (H := fun x => call (R := Flat.Oracle.Ans) (Sum.inl (Flat.Top.inner (.inl (.H x))))) (fun _ => rfl) _ _ o).mono fun _ v =>
    .inr ⟨⟨v, protects e few (congrArg (Threshold.Holding.mk · _) pk.symm) few⟩, fun _ _ => new e few fun _ _ ⟨_, _, _, _, _, _, s, _⟩ => not_started e s⟩))))
  rcases z with (_ | _ | _ | _ | _ | _) | _ <;> rfl
end

/-! ## Resharing -/
section
open Reshare Reshare.Joins
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {Λ : Links.Tools} {c : Count} {α : Type}
  {win : Strong.Win E L kem α} {out : α → α}
theorem line_stores (k) (l : List (Stored Λ.Hist)) : let s := l.foldr (moving F C Λ c win out).store (Board.first F C k)
    s.g.log.events = C.toList.map (Event.corrupt (S := Reshare.scheme F)) ∧ s.record = [] ∧ ∀ i ∈ s.stored, ∃ y ∈ l, y.secrets.id = i := by
  induction l with
  | nil => exact ⟨rfl, rfl, fun _ m => absurd m (notMem_empty _)⟩
  | cons y l ih => exact ⟨ih.1, ih.2.1, fun i m => (mem_insert.1 m).elim (fun e => ⟨y, .head _, e.symm⟩) fun m =>
      (ih.2.2 i m).imp fun _ u => ⟨.tail _ u.1, u.2⟩⟩
theorem drawn_stores {O D α : Type} {RO : O → Type} (F : Later O RO D α) (μ) (l : List (Stored D)) :
    l.foldr (F.drawn μ).store (F.drawn μ).init = .inl l := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.foldr_cons, ih]; rfl
theorem line_wins {msg} {f : PK → Sig → α} (h : ∀ (w : Log (Reshare.scheme F)), (∃ s, Opens w.pub.1.pk s) →
    w.events = C.toList.map (Event.corrupt (S := Reshare.scheme F)) → ∀ G : (z : Oracles) → z.Ans,
      On G (win F [] (out (f w.pub.1.pk (signature (fun x => G (.inl (.H x))) w.pub.1.pk msg))) w) id) :
    Wins (later F C Λ c win out) msg f := sure_over (routes_beside _) fun t o y l e G g u => by
  subst e
  refine on_forger (F := (moving F C Λ c win out).drawn _) u ?_
  rw [drawn_stores]
  intro b m
  obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
  obtain ⟨a, b, -⟩ := line_stores (F := F) (C := C) (c := c) (win := win) (out := out) k l
  obtain rfl : g = fun z => G (.inl z) := funext fun z => (u z).symm
  show On G ((moving F C Λ c win out).last _ ((moving F C Λ c win out).store y (List.foldr _ (Board.first F C k) l))) id
  generalize List.foldr (moving F C Λ c win out).store (Board.first F C k) l = s at a b
  have := h { s.g.log with pub := (y.secrets.table, s.rings.1) } o a G
  rw [← b] at this
  exact sure_map.2 (Graupel.Control.Sure.mono this fun _ => .inr)
variable {w : Log (Reshare.scheme F)} (few : #(bad C 0) < L.t 0) (e : w.events = C.toList.map (Event.corrupt (S := Reshare.scheme F)))
  {G : (z : Oracles) → z.Ans} {msg : Bytes}
include few e
theorem line_few : #{c ∈ (Reshare.committee (L := L) (EK := kem.EK) 0).parties |
    ¬ (Reshare.model F).Honest w ⟨w.pub.1.pk, Reshare.committee 0⟩ c} < L.t 0 := by
  refine (card_le_card_of_injOn (·.2) (fun c m => ?_) fun a m b m' u => ?_).trans_lt few
  · obtain ⟨a, b⟩ := mem_filter.1 m
    refine mem_filter.2 ⟨mem_univ _, c.1, congrArg Fin.val (mem_filter.1 a).2.1, ?_⟩
    obtain ⟨i, a, b⟩ := of_not_honest e ⟨c, rfl⟩ b
    exact mem_toList.1 ((show i = c from a) ▸ b)
  · exact Prod.ext ((mem_filter.1 (mem_filter.1 m).1).2.1.trans (mem_filter.1 (mem_filter.1 m').1).2.1.symm) u
variable (o : ∃ s, Opens w.pub.1.pk s)
include o
omit few e in
theorem line_valid : On G ((Reshare.scheme F).verify w.pub w.pub.1.pk msg (signature (fun x => G (.inl (.H x))) w.pub.1.pk msg)) id :=
  on_accepts (H := fun x => call (R := Oracles.Ans) (Sum.inl (Oracle.H x))) (fun _ => rfl) _ msg o
attribute [local irreducible] Reshare.scheme
theorem line_plain : On G (plainGoal F [] ⟨⟨w.pub.1.pk, Reshare.committee 0⟩, msg, signature (fun x => G (.inl (.H x))) w.pub.1.pk msg⟩ w) id :=
  have f := line_few few e
  sure_bind.2 (sure_map.2 ((line_valid o).mono fun _ v => ⟨⟨v, protects e f (by unfold Reshare.scheme; rfl) f⟩,
    fun _ _ => new e f fun _ _ x => let ⟨_, s, _⟩ := x.2; not_started e s⟩))
theorem line_points : On G (Strong.pointGoal F [] (⟨w.pub.1.pk, Reshare.committee 0⟩, msg, [signature (fun x => G (.inl (.H x))) w.pub.1.pk msg]) w) id :=
  have f := line_few few e
  have none : On G (Strong.picked [] w ⟨w.pub.1.pk, Reshare.committee 0⟩ msg) (· = []) :=
    Graupel.Control.Sure.via (g := fun z => G (.inl z)) (fun _ => rfl)
      (Graupel.Control.Sure.via (g := Graupel.Control.answers F.base (fun z => G (.inl z)) fun _ => 0) (fun x => by cases x <;> rfl)
        (sure_skip fun _ => on_events e fun _ => rfl))
  on_points (S := Reshare.scheme F) (M := Reshare.model F) (w := ⟨w, (Board.first F C (keys L kem).support_nonempty.some).g.state,
    (Board.first F C (keys L kem).support_nonempty.some).g.shared⟩) (line_valid o) (protects e f (by unfold Reshare.scheme; rfl) f) none
end
theorem resharingWon : ResharingWon := fun _ _ _ _ F _ _ _ few => ⟨line_wins fun _ o e _ => line_plain few e o, fun _ pos =>
  line_wins fun w o e G => (congrArg (fun a => On G (Reshare.Strong.pointGoal F [] a w) id) (first_one pos ..)).mpr (line_points few e o)⟩
end Graupel.Keygen.Joins.Control
