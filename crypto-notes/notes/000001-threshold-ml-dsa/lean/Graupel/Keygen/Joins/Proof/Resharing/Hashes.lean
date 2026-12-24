import Graupel.Keygen.Joins.Proof.Resharing.Machine
import Common.Threshold.Proof.Serve
/-! # Resharing after key generation: the searches list group keys with one seed -/
noncomputable section
namespace Graupel.Reshare.Joins
open Classical Finset Function Common Common.Threshold Graupel.Keygen.Joins
open Common (Layer)
open Graupel.Keygen.Links (Trim.Near Trim.Calm)
open Graupel.Keygen.Links.Trim (leaves_seq leaves_via leaves_serve)
open AfterKeygen (playing picking standing seated title Seated)

/-! ## Layers that keep a property -/
section
variable {I Q α I' Q' α' I'' Q'' α'' σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem then_map {β : Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves P p) (e : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_seq h e
theorem serve_kept {G : Q → Prop} {P : α → Prop} {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (keep : ∀ x s, G x → J s → Leaves (J ·.2) (h x s)) {p : Prog Q R α} (near : Trim.Near G P p) :
    ∀ s, J s → Leaves (fun r => P r.1 ∧ J r.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ u => ⟨near, u⟩
  | draw q k ih => exact fun s u b => ih b (near b) s u
  | ask x k ih => exact fun s u => leaves_seq (p := h x s) (keep x s near.1 u) fun r v => ih r.1 (near.2 _) r.2 v
theorem serve_all {J : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (keep : ∀ x s, J s → Leaves (J ·.2) (h x s)) (p : Prog Q R α)
    (s) (u : J s) : Leaves (J ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b s u
  | ask x k ih => exact leaves_seq (p := h x s) (keep x s u) fun r v => ih r.1 r.2 v
theorem leaves_right {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {p : Prog (Q ⊕ Z') (Two R V') α} (h : Leaves P p) :
    Leaves P (right (V₀ := V) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x <;> exact fun r => ih r (h r)
/-- The layer keeps J, and from J it returns a value with P. -/
structure Holds (L : Layer I R α I' R' α') (J : L.σ → Prop) (P : α' → Prop) : Prop where
  (first : ∀ i, Leaves (J ·.2) (L.first i)) (host : ∀ x s, J s → Leaves (J ·.2) (L.host x s)) (last : ∀ a s, J s → Leaves P (L.last a s))
variable {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''}
theorem Holds.run {J P} (h : Holds L J P) (A i) : Leaves P (L.run A i) :=
  then_map (leaves_serve (leaves_seq (h.first i) fun _ u => leaves_seq (serve_all h.host _ _ u) fun _ v => h.last _ _ v) _ _) fun _ => id
theorem Holds.above {J P P'} (h : Holds L J P) (e : ∀ a s, P a → Leaves P' (L'.last a s)) : Holds (L.comp L') (J ·.1) P' :=
  ⟨fun _ => leaves_seq (Keygen.Links.Trim.leaves_all _) fun _ _ => then_map (leaves_serve (h.first _) _ _) fun _ => id,
    fun x s u => then_map (leaves_serve (h.host x s.1 u) _ _) fun _ => id,
    fun a s u => leaves_seq (leaves_serve (h.last a s.1 u) _ _) fun _ v => leaves_right (e _ _ v)⟩
theorem Holds.below {J P} (h : Holds L' J P) : Holds (L.comp L') (J ·.2) P := by
  have inner : ∀ x s, J s → Leaves (J ·.2) (L'.inner L.V x s) := fun
    | .inl x, s, u => leaves_right (h.host x s u) | .inr _, _, u => fun _ => u
  exact ⟨fun i => leaves_seq (leaves_right (h.first i)) fun _ u => then_map (serve_all inner _ _ u) fun _ => id,
    fun x s u => then_map (serve_all inner _ _ u) fun _ => id,
    fun a s u => leaves_seq (serve_all inner _ _ u) fun _ v => leaves_right (h.last _ _ v)⟩
end

/-! ## One seed -/
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK : Type} {u : Key}
variable (u) in
/-- The input is no group key with another seed than u. -/
def Seedy : Hashed E L → Prop | .inr (.group p ..) => p.seed = u | _ => True
variable (u) in
def Asked : Ask E L CT → Prop | .hash x => Seedy u x | _ => True
theorem step_seedy {c : Core E L} (h : c.table.seed = u) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    Trim.Near (Asked u) (fun y => y.2.table.seed = u) (c.step r x) := by
  have tags (o : Role L) (P rid name view) : Trim.Calm (Asked (E := E) (CT := CT) u) (o.tags r P rid name view) :=
    .each fun _ => .ite (fun _ => .map (.call trivial) fun _ => trivial) fun _ => trivial
  have heard (o : Role L) (P rid name view t) : Trim.Calm (Asked (E := E) (CT := CT) u) (o.heard r P rid name view t) :=
    .map (.each fun _ => .ite (fun _ => .map (.call trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
  have some {n : ℕ} (P : Fin n → Prop) {β : Type} (f : Fin n → Reshare.Steps E L CT β) (e : ∀ k, Trim.Calm (Asked u) (f k)) :
      Trim.Calm (Asked u) (whenever P f) := .each fun k => .ite (fun _ => .map (e k) fun _ => trivial) fun _ => trivial
  unfold Core.step
  dsimp only
  split
  · exact h
  · cases c.held
    · exact h
    refine .map (near_via (near_leaves (Keygen.Links.Trim.leaves_all _)) ?_) fun _ => h
    rintro (_ | _ | _) - <;> exact .call trivial
  · refine .ite (fun _ => ?_) fun _ => h
    cases c.role _
    · exact h
    exact near_bind (P := fun y : Reply CT × Core E L => y.2.table.seed = u) (.seq (.sample _) fun _ => .seq (.call trivial) fun _ =>
      .seq (.call trivial) fun _ => .seq (some _ _ fun _ => .call trivial) fun _ => h) fun _ => id
  · refine near_bind (P := fun y : Reply CT × Core E L => y.2.table.seed = u) ?_ fun _ => id
    unfold advance
    dsimp only
    split
    · refine .ite (fun _ => .seq (.call trivial) fun _ => .seq (.each fun k => ?_) fun _ => .map (tags ..) fun _ => h) fun _ => h
      cases ‹Number → Option CT› k; exacts [trivial, .call trivial]
    · refine .ite (fun _ => h) fun _ => .seq (heard ..) fun _ => .ite (fun _ => .seq (.call trivial) fun _ =>
        .seq (some _ _ fun _ => .call trivial) fun _ => ?_) fun _ => h
      first | exact .map (tags ..) fun _ => h | exact h
    · refine .ite (fun _ => ?_) fun _ => h
      try refine .seq (heard ..) fun _ => .ite (fun _ => ?_) fun _ => h
      exact .seq (some _ _ fun _ => .call trivial) fun _ => .seq (.call trivial) fun _ => h
    · exact .ite (fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => .map (tags ..) fun _ => h) fun _ => h
    · exact .seq (heard ..) fun _ => .ite (fun _ => h) fun _ => h
    · exact .ite (fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => .seq (.call h) fun _ =>
        .map (tags ..) fun _ => h) fun _ => h
    · exact h
variable (F : Prims E L kem.CT) (C : Finset (Seat L))
variable (u) in
def Traced (l : Trace E L) : Prop := ∀ x, .inl x ∈ l.runs → Seedy u (.inr x : Hashed E L)
def Seats (s : Σ g, Seated F g) : Prop := ∃ u, Seedy u s.1 ∧ (∀ m, (s.2.2.1.core m).table.seed = u) ∧ Traced u s.2.2.1.trace
theorem seats_first (k κ x) {g} (h : Seedy κ.table.seed g) : Seats F (seated F C k κ x g) := ⟨_, h, fun _ => rfl, fun y m => by
  obtain ⟨r, -, e⟩ := List.mem_map.1 m
  cases e; trivial⟩
theorem players_seedy {p : Players F} (a : ∀ m, (p.core m).table.seed = u) (b : Traced u p.trace) (x) :
    Leaves (fun r => (∀ m, (r.2.core m).table.seed = u) ∧ Traced u r.2.trace) ((players F C fun _ _ => pure ()).host x p) := by
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · exact fun _ => ⟨a, b⟩
  · dsimp only [players]
    split_ifs
    swap; · exact ⟨a, b⟩
    refine then_map (serve_kept (J := Traced u) ?_ (step_seedy (a i) r x) _ b) fun y v => ⟨fun m => ?_, v.2⟩
    · rintro (z | (y | y) | y) l h t
      · exact fun _ => t
      · exact t
      · exact fun v m => (List.mem_cons.1 m).elim (fun e => by cases e; exact h) (t v)
      · rcases y with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;>
          first | exact fun _ => t | exact fun _ v m => t v ((List.mem_cons.1 m).resolve_left nofun)
    · show (update p.core i y.1.2 m).table.seed = u
      rw [update_apply]; split_ifs
      exacts [v.1, a m]
  · exact ⟨a, b⟩
  · exact x.elim
/-- Both inputs of a found pair are no group keys with different seeds. -/
def Found (o : Option (Hashed E L × Hashed E L)) : Prop := ∀ x ∈ o, ∃ u, Seedy u x.1 ∧ Seedy u x.2
theorem holds_players : Holds (playing F C (fun g _ p _ => let l := p.trace.hashed.map (standing g)
    pure ((l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none) (fun s => Seats F s.2.2) Found := by
  refine ⟨fun i => ?_, fun x s h => ?_, fun a s h => ?_⟩
  · exact then_map (P := fun y => Seats F y.2.2.2) (then_map (P := fun y => Seats F y.2.2) (then_map (P := fun y => Seats F y.2)
      (leaves_via (then_map (Keygen.Links.Trim.leaves_all _) fun y _ => seats_first F C i y.1 y.2 (g := title none y.1.table) trivial) _) fun _ => id) fun _ => id) fun _ => id
  · obtain ⟨t, b, n, y, p, l⟩ := s
    rcases x with (x | d) | c
    · simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      any_goals exact h
      refine then_map (P := fun r : _ × Option Bool × Σ n, Seated F n => Seats F r.2.2)
        (then_map (P := fun r : _ × Σ n, Seated F n => Seats F r.2) (leaves_via ?_ _) fun _ k => k) fun _ k => k
      refine then_map (P := fun r : _ × Seated F n => Seats F ⟨n, r.2⟩) ?_ fun _ k => k
      obtain ⟨u, g, a, b⟩ := h
      rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
      exacts [fun _ => ⟨u, g, a, b⟩, then_map (players_seedy _ C a b (.step i r x)) fun _ k => ⟨u, g, k⟩, ⟨u, g, a, b⟩, x.elim]
    · simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      any_goals exact h
      exact fun _ => seats_first F C _ (d.moved y.2.1) _ (g := title d.handle (d.table y.2.1.table)) (by cases d.handle; exacts [trivial, rfl])
    · cases t
      exacts [h, fun _ => h]
  · obtain ⟨t, _ | b, n, y, p, l⟩ := s
    · nofun
    obtain ⟨u, g, -, k⟩ := h
    have all : ∀ x ∈ p.trace.hashed.map (standing n), Seedy u x := by
      intro x m
      obtain ⟨x, m₁, rfl⟩ := List.mem_map.1 m
      rcases List.mem_append.1 m₁ with m₂ | m₂ <;> obtain ⟨x, m₃, rfl⟩ := List.mem_map.1 m₂
      · cases x <;> first | exact g | trivial
      · obtain ⟨_ | _, m₄, e⟩ := List.mem_filterMap.1 m₃ <;> cases e
        exact k _ m₄
    refine then_map (P := Found) (fun x m => ?_) fun o v => by cases b; nofun; exact v
    have := List.mem_product.1 (List.mem_of_find?_eq_some m)
    exact ⟨u, all _ this.1, all _ this.2⟩
theorem holds_search : Holds (AfterKeygen.toCollision F C) (fun s => Seats F s.1.1.2.2) Found :=
  ((holds_players F C).above fun _ _ => id).above fun _ _ => id
variable (u) in
def unspread : Hashed E L → Hashed E L | .inr (.group p T N h) => .inr (.group { p with seed := u } T N h) | x => x
theorem respread_inj {x y : Hashed E L} (a : Seedy u x) (b : Seedy u y) (e : respread x = respread y) : x = y := by
  have back {x : Hashed E L} (a : Seedy u x) : unspread u (respread x) = x := by
    rcases x with x | (_ | _ | _ | _ | _ | _ | _)
    case inr.group => cases a; rfl
    all_goals rfl
  rw [← back a, e, back b]
theorem kept {p : Closed (Option (Hashed E L × Hashed E L))} (h : Leaves Found p) :
    collision (rehashed F) p ≤ collision F (Option.map (Prod.map respread respread) <$> p) := by
  refine le_of_eq (congrArg odds ?_)
  induction p with
  | ret o =>
    rcases o with _ | x
    · exact congrArg Prog.ret (decide_eq_decide.2 ⟨nofun, nofun⟩)
    obtain ⟨u, a, b⟩ := h x rfl
    exact congrArg Prog.ret (decide_eq_decide.2 ⟨fun ⟨_, e, n, v⟩ => by cases e; exact ⟨_, rfl, mt (respread_inj a b) n, v⟩,
      fun ⟨_, e, n, v⟩ => by cases e; exact ⟨_, rfl, mt (congrArg respread) n, v⟩⟩)
  | draw q k ih => exact congrArg _ (funext fun b => ih b (h b))
  | ask z k ih => exact z.elim
attribute [local irreducible] collision AfterKeygen.toCollision Layer.run Leaves Strong.Generated.front in
theorem hashes : Hashes := fun _ _ _ F C => by
  have h := holds_search (rehashed F) C
  refine ⟨by funext b; cases b <;> rfl, fun A => kept F (h.run A ()), fun n A => kept F ?_⟩
  exact (h.below (L := Strong.Generated.front (rehashed F) n)).run A ()
end Graupel.Reshare.Joins
