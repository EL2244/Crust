import Ml87.Glaze.MoulinUnaided.Bytes.Tested.Statement
import Ml87.Glaze.MoulinUnaided.Bytes.Main
-- A copy of `MoulinUnaided.Bytes.Tested.Heard`, with no constant changed.
/-! # Networks in form under hosts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β B σ : Type}
attribute [local irreducible] ZMod

section
variable {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {E : Ear G R} {E' : Ear G R'}
theorem hears_bind {p : Prog Q R α} {f : α → Prog Q R β} {τ S} : E.Hears (p.bind f) τ S ↔ E.Hears p τ fun a τ' => E.Hears (f a) τ' S := by
  induction p generalizing τ with
  | ret a => rfl
  | draw d k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun y => ih y
theorem hears_map {p : Prog Q R α} {f : α → β} {τ S} : E.Hears (f <$> p) τ S ↔ E.Hears p τ fun a τ' => S (f a) τ' := hears_bind
theorem Ear.Hears.mono {p : Prog Q R α} {τ S S'} (h : E.Hears p τ S) (i : ∀ a τ', S a τ' → S' a τ') : E.Hears p τ S' := by
  induction p generalizing τ with
  | ret a => exact i a τ h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
theorem Ear.Hears.serve {p : Prog Q R α} {τ S} (h : E.Hears p τ S) {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (i : ∀ x s τ, E.Fits τ x → E'.Hears (g x s) τ fun r τ' => τ' = E.after τ x r.1) (s) : E'.Hears (p.serve g s) τ fun r τ' => S r.1 τ' := by
  induction p generalizing τ s with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact hears_bind.2 ((i x s τ h.1).mono fun r _ e => e ▸ ih r.1 (h.2 r.1) r.2)
theorem Ear.Hears.via {p : Prog Q R α} {τ S} (h : E.Hears p τ S) {g : (x : Q) → Prog Q' R' (R x)}
    (i : ∀ x τ, E.Fits τ x → E'.Hears (g x) τ fun r τ' => τ' = E.after τ x r) : E'.Hears (p.via g) τ S := by
  induction p generalizing τ with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact hears_bind.2 ((i x τ h.1).mono fun r _ e => e ▸ ih r (h.2 r))
theorem Ear.Hears.keeps {p : Prog (Q ⊕ Z) (Two R V) α} {τ S} (h : E.beside.Hears p τ S) (ν T) : E.Hears (p.serve (keeps ν) T) τ fun r τ' => S r.1 τ' := by
  refine h.serve (fun x T τ fits => ?_) T
  rcases x with x | x
  · exact ⟨fits, fun _ => rfl⟩
  · rw [Common.keeps]; split
    exacts [rfl, fun _ => rfl]
/-- The program tells nothing. -/
def Ear.Mute (E : Ear G R) (p : Prog Q R α) : Prop := ∀ τ, E.Hears p τ fun _ τ' => τ' = τ
theorem Ear.Mute.andThen {p : Prog Q R α} {f : α → Prog Q R β} {τ S} (h : E.Mute p) (g : ∀ a, E.Hears (f a) τ S) : E.Hears (p >>= f) τ S :=
  hears_bind.2 ((h τ).mono fun a _ e => e ▸ g a)
theorem Ear.Mute.map {p : Prog Q R α} (f : α → β) (h : E.Mute p) : E.Mute (f <$> p) := fun _ => h.andThen fun _ => rfl
theorem Ear.Mute.mapM {ι : Type} {f : ι → Prog Q R β} (h : ∀ x, E.Mute (f x)) : ∀ l : List ι, E.Mute (l.mapM f)
  | [] => fun _ => rfl
  | x :: l => by rw [List.mapM_cons]; exact fun _ => (h x).andThen fun _ => (Ear.Mute.mapM h l).andThen fun _ => rfl

/-- The host passes on each call that fits, and answers the others itself. -/
def Ear.Screens (E : Ear G R) (g : (x : Q) → Told G → Prog Q R (R x × Told G)) : Prop :=
  ∀ x τ, E.Fits τ x ∧ (g x τ = .ask x fun y => .ret (y, E.after τ x y)) ∨ ¬ E.Fits τ x ∧ ∃ y, g x τ = .ret (y, τ)
variable {g : (x : Q) → Told G → Prog Q R (R x × Told G)} (h : E.Screens g)
include h
theorem Ear.Screens.passing : (E.beside (V := V)).Screens (passing g) := fun x τ => by
  rcases x with x | x
  · rw [Bytes.passing]
    rcases h x τ with ⟨a, e⟩ | ⟨a, y, e⟩ <;> rw [e]
    exacts [.inl ⟨a, rfl⟩, .inr ⟨a, y, rfl⟩]
  · exact .inl ⟨trivial, rfl⟩
theorem Ear.Screens.hears (p : Prog Q R α) (τ) : E.Hears (Prod.fst <$> p.serve g τ) τ fun _ _ => True := by
  refine hears_map.2 ?_
  induction p generalizing τ with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b τ
  | ask x k ih =>
    rw [Prog.serve]
    rcases h x τ with ⟨a, e⟩ | ⟨-, y, e⟩ <;> rw [e]
    exacts [⟨a, fun y => ih y _⟩, ih y τ]
theorem Ear.Screens.same {p : Prog Q R α} {τ S} (a : E.Hears p τ S) : Prod.fst <$> p.serve g τ = p := by
  induction p generalizing τ with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (a b))
  | ask x k ih =>
    rw [Prog.serve, ((h x τ).resolve_right fun c => c.1 a.1).2]
    exact congrArg (Prog.ask x) (funext fun y => ih y (a.2 y))
theorem Ear.Screens.calls (o) (p : Prog Q R α) (τ n m) (a : p.Calls o n) (le : n ≤ m) : (Prod.fst <$> p.serve g τ).Calls o m := by
  induction p generalizing τ n m with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b τ n m (a b) le
  | ask x k ih =>
    rw [Prog.serve]
    rcases h x τ with ⟨-, e⟩ | ⟨-, y, e⟩ <;> rw [e]
    exacts [⟨a.1.trans le, fun y => ih y _ _ _ (a.2 y) (Nat.sub_le_sub_right le _)⟩, ih y τ _ m (a.2 y) ((Nat.sub_le ..).trans le)]
theorem Ear.Screens.lawCalls (o) (p : Prog Q R α) (τ n m) (a : Law.Calls o p n) (le : n ≤ m) : Law.Calls o (Prod.fst <$> p.serve g τ) m := by
  induction p generalizing τ n m with
  | ret a => trivial
  | draw d k ih => exact fun b u => ih b τ n m (a b u) le
  | ask x k ih =>
    rw [Prog.serve]
    rcases h x τ with ⟨-, e⟩ | ⟨-, y, e⟩ <;> rw [e]
    exacts [⟨a.1.trans le, fun y => ih y _ _ _ (a.2 y) (Nat.sub_le_sub_right le _)⟩, ih y τ _ m (a.2 y) ((Nat.sub_le ..).trans le)]
end

variable {W : Writing G B}
theorem speaks_iff {p : Prog (Move F Γ) Move.Reply α} {τ} : Speaks W p τ ↔ (moves W).Hears p τ fun _ _ => True := by
  induction p generalizing τ with
  | ret a => rfl
  | draw d k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun y => ih y
theorem screens : (moves W).Screens (test (F := F) (Γ := Γ) W) := fun x τ => by
  by_cases c : τ.Fits W x
  · refine .inl ⟨c, ?_⟩
    cases x <;> first | exact if_pos c | rfl
  · refine .inr ⟨c, ?_⟩
    cases x <;> first | exact ⟨_, if_neg c⟩ | exact absurd trivial c
theorem hears_padding (Ψ : Wider Γ) (x : Move F Γ) (b τ) (fits : τ.Fits W x) :
    (moves W).beside.Hears (padding Ψ x b) τ fun r τ' => τ' = τ.after x r.1 := by
  cases x with
  | reply c r held sum tags =>
    have go (held') (b' : Book Γ) : (moves W).beside.Hears ((·, b') <$> pass (.reply c r held' sum tags) : Padding F Γ _) τ
        fun y τ' => τ' = τ.after (.reply (F := F) c r held sum tags) y.1 := ⟨fits, fun y => by cases y <;> rfl⟩
    rw [padding]
    split
    · split_ifs
      · refine (Ear.Mute.map _ (.mapM (fun j => .map _ fun τ => ?_) _)).andThen fun z => go ..
        split_ifs
        exacts [rfl, ⟨trivial, fun _ => rfl⟩]
      · exact go ..
    · exact go ..
  | _ => exact ⟨fits, fun _ => rfl⟩
theorem hears_paddingParts (Ψ : Wider Γ) (x : Move F Γ ⊕ Small Γ) (b τ) (fits : ((moves W).beside (V := Small.Ans)).Fits τ x) :
    (moves W).beside.beside.Hears (paddingParts Ψ x b) τ fun r τ' => τ' = (moves W).beside.after τ x r.1 := by
  rcases x with x | x
  · exact (hears_padding Ψ x b τ fits).via fun | .inl _, _, e => ⟨e, fun _ => rfl⟩ | .inr _, _, _ => ⟨trivial, fun _ => rfl⟩
  · exact ⟨trivial, fun _ => rfl⟩

/-! ## The game by parts -/
theorem safe_serve_bind {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : Q' → Prop} {p : Prog Q R α} {f : α → Prog Q R β}
    {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {s S} : Safe P ((p.bind f).serve g s) S ↔ Safe P (p.serve g s) fun r => Safe P ((f r.1).serve g r.2) S := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => exact forall_congr' fun b => ih b
  | ask x k ih =>
    refine safe_bind.trans (Iff.trans ?_ safe_bind.symm)
    exact ⟨fun h => h.mono fun r e => (ih r.1).1 e, fun h => h.mono fun r e => (ih r.1).2 e⟩
variable {ρ : Rules G} {s : Crs G} {K : After F α}
/-- The calls below the tables. -/
abbrev Under (W : Writing G B) (Γ : Suite G) {Z : Type} : (Z ⊕ Handle G × Input G (Digest G) (Name G)) ⊕ Parts.Call Γ.tables → Prop :=
  Sum.elim (Asked W Γ) fun _ => True
theorem safe_toBase {p : Open K Γ β} {S} (h : Safe (Asked W Γ) p S) : Safe (Under W Γ) (toBase (Γ := Γ) p) S := h.via fun _ e => ⟨e, fun _ => trivial⟩
theorem safe_toTables {Q : Type} {R : Q → Type} {P : Q → Prop} (p : Prog (Parts.Call Γ.tables) (Parts.Call.Ans _) β) :
    Safe (Sum.elim P fun _ => True) (toTables (R := R) p) fun _ => True :=
  (safe_true p).via fun _ _ => And.intro True.intro fun _ => True.intro
theorem safe_parted {Q : Type} {R : Q → Type} {P : Q → Prop} {p : WithTables Γ R β} (h : Safe (Sum.elim P fun _ => True) p fun _ => True) :
    Safe P (parted p) fun _ => True := by
  refine safe_map.2 ((h.serve (I := fun _ => True) (fun x _ e _ => ?_) True.intro).mono fun _ _ => True.intro)
  rcases x with x | x
  exacts [And.intro e fun _ => True.intro, fun _ => True.intro]
theorem safe_constants {Q : Type} {R : Q → Type} (P : Q → Prop) : Safe P (constants : Prog Q R (Crs G)) fun _ => True := by
  have d (p : M (Crs G)) : Safe P (draws p : Prog Q R (Crs G)) fun _ => True :=
    (safe_true (ofCoins p)).via fun x _ => by cases x; exacts [trivial, fun _ => trivial, fun _ => trivial]
  unfold constants
  generalize each 128 (fun _ => matrix) = ν
  generalize (crs : M (Crs G)) = p
  have := d p
  generalize (draws p : Prog Q R (Crs G)) = q at this
  exact (safe_bind (p := q)).2 (this.mono fun _ _ _ => True.intro)
theorem Ok.parts {p : Code F Γ β} {S} {z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan} (h : Ok W p z.1.1.runs S) :
    Safe (Under W Γ) ((p.via (R' := EngineWire.Asked F Γ) fun y => .ask (.inl y) .ret).serve (belowParts ρ s K) z) fun r => S r.1 r.2.1.1.runs := by
  induction p generalizing z with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    have one : Safe (Asked W Γ) (below ρ s K x z) fun r => Ok W (k r.1) r.2.1.1.runs S :=
      safe_bind.1 (Ok.safe (p := .ask x .ret) (S := fun y l => Ok W (k y) l S) (by cases x <;> exact h))
    have base : Safe (Under W Γ) (toBase (below ρ s K x z)) fun r => Safe (Under W Γ)
        (((k r.1).via (R' := EngineWire.Asked F Γ) fun y => .ask (.inl y) .ret).serve (belowParts ρ s K) r.2) fun r => S r.1 r.2.1.1.runs :=
      (safe_toBase one).mono fun r e => ih r.1 e
    refine safe_bind.2 ?_
    rcases x with x | x
    · exact base
    cases x with
    | toss x => exact safe_map.2 ((safe_toTables (Γ := Γ) (Tosses.steps _ _ true x z.2.2)).mono fun r _ => ih r.1 (z := (z.1, z.2.1, r.2)) (h.2 _))
    | _ => exact base
theorem safe_wiring {L W₀} {A : Prog (Move F Γ ⊕ Small Γ) (Two Move.Reply Small.Ans) β} {τ w} {z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan}
    (sp : (moves W).beside.Hears A τ fun _ _ => True) (h : Inv W τ w z.1.1.runs) :
    Safe (Under W Γ) ((A.serve (wiring L W₀) w).serve (belowParts ρ s K) z) fun _ => True := by
  induction A generalizing τ w z with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (sp b) h
  | ask x k ih =>
    refine safe_serve_bind.2 ?_
    rcases x with x | x
    · exact (Ok.parts (ρ := ρ) (s := s) (K := K) (z := z) (ok_wire h x sp.1)).mono fun r e => ih r.1.1 (sp.2 _) e
    · exact ⟨trivial, fun y => ih y (sp.2 y) h⟩
theorem inv_empty {w : Desk G} (e : w.nonces = fun _ => none) : Inv W .empty w [] := ⟨rfl, e.symm, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun⟩
attribute [local irreducible] constants in
theorem safe_partsFrom {L w₀} {A : Asker F Γ α} (start : ∀ s, (w₀ s).nonces = fun _ => none) (sp : ∀ x, (moves W).beside.InForm (A x)) :
    Safe (Asked W Γ) (partsFrom ρ L w₀ K A) fun _ => True := by
  unfold partsFrom
  refine safe_parted (Γ := Γ) ?_
  refine safe_bind.2 ((safe_constants _).mono fun s _ => safe_bind.2 ((safe_toBase (left (K := K) (safe_true K.init))).mono fun ⟨i, k⟩ _ =>
    safe_bind.2 (safe_serve_bind.2 ?_)))
  exact (safe_wiring (sp (i, s)) (inv_empty (start s))).mono fun _ _ => safe_map.2 (safe_toBase (left (K := K) (safe_true _)))
end MoulinUnaided.EngineWire.Bytes
