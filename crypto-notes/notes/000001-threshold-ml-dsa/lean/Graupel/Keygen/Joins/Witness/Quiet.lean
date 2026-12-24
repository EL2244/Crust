import Graupel.Keygen.Joins.Witness.FormsSpec
import Graupel.Witness.RunWon
/-! # A forger after the stores: tables of further oracles, and logs with no step -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (sure_bind sure_map sure_pure sure_all Opens)

/-! ## Fixed answers -/
section
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {P : α → Prop}
abbrev On (g : (z : Z) → V z) (p : Prog Z V α) (P : α → Prop) : Prop := Graupel.Control.Sure g p P
theorem On.support {p : Prog Z V α} (h : On g p P) : ∀ b ∈ (fixed g p).support, P b := by
  induction p with
  | ret a => intro b m; rw [(PMF.mem_support_pure_iff ..).1 m]; exact h
  | draw q k ih => intro b m; obtain ⟨c, hc, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c hc) b m
  | ask z k ih => exact ih _ h
theorem on_of_support {p : Prog Z V α} (h : ∀ b ∈ (fixed g p).support, P b) : On g p P := by
  induction p with
  | ret a => exact h a ((PMF.mem_support_pure_iff ..).2 rfl)
  | draw q k ih => exact fun c hc => ih c fun b m => h b ((PMF.mem_support_bind_iff ..).2 ⟨c, hc, m⟩)
  | ask z k ih => exact ih _ h
def both (g : (z : Z) → V z) (v : (z : Z') → V' z) : (z : Z ⊕ Z') → Two V V' z | .inl z => g z | .inr z => v z
theorem on_keeps (ν : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (t : (z : Z') → Option (V' z))
    (h : ∀ v, (∀ z, ∀ a ∈ t z, v z = a) → On (both g v) p P) : On g (p.serve (keeps ν) t) fun r => P r.1 := by
  induction p generalizing t with
  | ret a => exact h (fun z => (t z).getD (ν z).support_nonempty.some) fun z v e => by rw [Option.mem_def.1 e]; rfl
  | draw q k ih => exact fun b m => ih b t fun v c => h v c b m
  | ask z k ih =>
    rcases z with z | z
    · exact ih _ t h
    refine sure_bind.2 ?_
    rcases e : t z with _ | a <;> simp only [keeps, e]
    · refine fun a _ => ih a _ fun v c => ?_
      have same : v z = a := c z a (update_self (β := fun z => Option (V' z)) z (some a) t)
      refine same ▸ h v fun y b m => c y b ?_
      by_cases u : y = z
      · subst u; rw [e] at m; cases m
      · exact (update_of_ne u ..).trans m
    · exact ih a t fun v c => c z a e ▸ h v c
end

/-! ## A program against a later game on its own oracles -/
section
variable {O D α : Type} {RO : O → Type} (F : Later O RO D α) (ρ : Routing O RO)
def closingOn (up : (z : Oracle) → Prog O RO z.Ans) (p : Prog (F.Q ⊕ Oracle) (Two F.R Oracle.Ans) α) (s : F.S) : Prog O RO Prop := do
  let r ← p.serve (fun | .inl x, s => F.answer x s | .inr z, s => (·, s) <$> up z) s
  F.last r.1 r.2
theorem closing_over (up : ∀ z, (ρ.up z).via ρ.route = call (Sum.inl z)) (p : Closer (F.over ρ)) (s t) :
    closing (F.over ρ) p (s, t) = Prod.fst <$> ((closingOn F ρ.up p s).via ρ.route).serve (keeps ρ.ν) t := by
  induction p generalizing s t with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s t)
  | ask x k ih =>
    rcases x with x | z
    · have l : closingOn F ρ.up (.ask (.inl x) k) s = F.answer x s >>= fun r => closingOn F ρ.up (k r.1) r.2 := LawfulMonad.bind_assoc ..
      refine Eq.trans ?_ (congrArg (fun p => Prod.fst <$> (p.via ρ.route).serve (keeps ρ.ν) t) l).symm
      rw [via_bind, serve_seq, _root_.map_bind]
      exact (LawfulMonad.bind_assoc ..).trans ((bind_map_left ..).trans (congrArg _ (funext fun r => ih _ _ _)))
    · have l : closingOn F ρ.up (.ask (.inr z) k) s = ρ.up z >>= fun r => closingOn F ρ.up (k r) s :=
        (LawfulMonad.bind_assoc ..).trans (bind_map_left ..)
      refine Eq.trans ?_ (congrArg (fun p => Prod.fst <$> (p.via ρ.route).serve (keeps ρ.ν) t) l).symm
      rw [via_bind, up]
      exact congrArg (Prog.ask z) (funext fun r => ih r s t)
theorem stores_over (l : List (Stored D)) : l.foldr (F.over ρ).store (F.over ρ).init = (l.foldr F.store F.init, fun _ => none) := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.foldr_cons, ih]; rfl
/-- Each table of the oracles below gives one of the oracles O. -/
def Routes : Prop := (∀ z, (ρ.up z).via ρ.route = call (Sum.inl z)) ∧
  ∀ g v, ∃ G : (z : O) → RO z, (∀ z, On (both g v) (ρ.route z) (· = G z)) ∧ ∀ z, On G (ρ.up z) (· = g z)
theorem routes_alone : Routes .alone := ⟨fun _ => rfl, fun g _ => ⟨g, fun _ => rfl, fun _ => rfl⟩⟩
theorem routes_beside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Routes (.beside ν) :=
  ⟨fun _ => rfl, fun g v => ⟨both g v, fun _ => rfl, fun _ => rfl⟩⟩
variable {F ρ}
theorem sure_over (r : Routes ρ) {p : Table → Closer (F.over ρ)} (h : ∀ t : Table, (∃ s, Opens t.pk s) → ∀ (y : Stored D) (l : List (Stored D)), y.secrets.table = t →
    ∀ G (g : (z : Oracle) → z.Ans), (∀ z, On G (ρ.up z) (· = g z)) → On G (closingOn F ρ.up (p t) (F.store y (l.foldr F.store F.init))) id) :
    Sure (F.over ρ) p := fun t o l ne same g => by
  obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [stores_over, closing_over F ρ r.1]
  refine On.support (P := id) (sure_map.2 (on_keeps (P := id) _ _ _ fun v _ => ?_))
  obtain ⟨G, a, b⟩ := r.2 g v
  exact Graupel.Control.Sure.via a (h t o y l (same y (.head _)) G g b)
end

/-! ## The signature -/
section
variable {Z : Type} {V : Z → Type} {G : (z : Z) → V z} {H : Bytes → Prog Z V Out} {h : Bytes → Out}
def signature (h : Bytes → Out) (pk : PK) (msg : Bytes) : Sig :=
  let ct := take 48 (h (take 64 (h (take 64 (h pk.encode) ++ msg)) ++ w1Encode 0))
  ⟨ct, scale (sampleInBall (h ct)) (epsilon (Opens pk)), fun _ => false⟩
variable (e : ∀ x, On G (H x) (· = h x)) (pk : PK) (msg : Bytes)
include e
theorem on_digest : On G (digest H pk msg) (· = take 64 (h (take 64 (h pk.encode) ++ msg))) := (e _).next ((e _).next rfl)
theorem on_zero : On G (zero H pk msg) (· = signature h pk msg) := (on_digest e pk msg).next ((e _).next ((e _).next rfl))
theorem on_accepts (o : ∃ s, Opens pk s) : On G (accepts H 55 pk msg (signature h pk msg)) id := by
  have o := epsilon_spec o
  refine sure_bind.2 (sure_bind.2 (sure_bind.2 ((on_digest e pk msg).mono ?_)))
  rintro _ rfl
  refine (e _).next (sure_pure.2 ((e _).next (sure_pure.2 (sure_pure.2 ⟨⟨(size_scale_challenge _ o.1).trans_lt (by decide),
    congrArg (fun v => take 48 (h (_ ++ w1Encode v))) (funext fun i => (Graupel.Control.high_zero ?_).symm)⟩, by simp [signature, weight]⟩))))
  simp only [signature]
  rw [app_scale, ← scale_sub]
  exact size_le_iff.1 (size_scale_challenge _ o.2) i
end
/-- The forger changes nothing, and its signature goes to the last step. -/
theorem on_signing {O D α : Type} {RO : O → Type} {F : Later O RO D α} {up : (z : Oracle) → Prog O RO z.Ans} {G s}
    {H : Bytes → Prog (F.Q ⊕ Oracle) (Two F.R Oracle.Ans) Out} {h : Bytes → Out}
    (one : ∀ x k, On G (closingOn F up (k (h x)) s) id → On G (closingOn F up (H x >>= k) s) id)
    {out : Sig → α} {pk msg} (u : On G (F.last (out (signature h pk msg)) s) id) : On G (closingOn F up (out <$> zero H pk msg) s) id := by
  simp only [zero, digest, _root_.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, map_pure]
  iterate 4 refine one _ _ ?_
  exact u
theorem on_forger {O D α : Type} {RO : O → Type} {F : Later O RO D α} {up : (z : Oracle) → Prog O RO z.Ans} {G} {g : (z : Oracle) → z.Ans}
    (e : ∀ z, On G (up z) (· = g z)) {out : Sig → α} {pk msg s} (h : On G (F.last (out (signature (fun x => g (.H x)) pk msg)) s) id) :
    On G (closingOn F up (out <$> zero (fun x => call (Sum.inr (Oracle.H x))) pk msg) s) id :=
  on_signing (fun x _ h => sure_bind.2 (sure_bind.2 (sure_map.2 ((e (.H x)).mono fun _ u => u ▸ sure_bind.1 h)))) h

/-! ## A log with no step -/
section
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S} {C : List τ.Id}
  (e : w.events = C.map .corrupt) {h : Threshold.Holding τ}
include e
theorem no_step {i run x o n} : Event.step i run x o n ∉ w.events := by simp [e]
theorem not_started {i run t} : ¬ w.Started i run t := fun ⟨_, _, m⟩ => no_step e m
theorem of_not_honest {c} (onto : ∃ i, S.card w.pub i = c) (n : ¬ M.Honest w h c) : ∃ i, S.card w.pub i = c ∧ i ∈ C :=
  not_not.1 fun u => n ⟨onto.imp fun _ a => ⟨a, trivial⟩, fun ⟨i, a, b, _⟩ => u ⟨i, a, by simpa [Log.Corrupt, e] using b⟩⟩
variable (few : #{c ∈ h.com.parties | ¬ M.Honest w h c} < h.com.T)
include few
omit e in
theorem not_enough {P : τ.Card → Prop} (no : ∀ c, ¬ P c) : ¬ M.Enough w h P := fun u =>
  (few.trans_le (u.trans_eq (congrArg card (filter_congr fun c _ => or_iff_right (no c))))).false
theorem protects (given : S.given w.pub h) (fit : M.Fit w h) : M.Protects w true h := by
  refine ⟨.inl given, fun k l => ?_⟩
  suffices k = h from this ▸ fit
  induction l with
  | first => rfl
  | next _ a ih => obtain ⟨_, a⟩ := ih ▸ a; exact (not_enough few (fun _ ⟨_, _, _, s⟩ => not_started e s) a).elim
omit e in
theorem not_trivial {did : τ.Card → Request τ → Prop} (no : ∀ c r, ¬ did c r) {b m} : ¬ M.Trivial w did b h m 4 :=
  fun ⟨r, _, u, _⟩ => not_enough few (no · r) u
theorem new {did : τ.Card → Request τ → Prop} (no : ∀ c r, ¬ did c r) {b m σ} : M.New w did b 4 ⟨h, m, σ⟩ := fun k l => by
  obtain rfl : k = h := by
    cases l with
    | first => rfl
    | next _ _ _ s => obtain ⟨_, _, _, _, s, _⟩ := s; exact (not_started e s).elim
  exact not_trivial few no
omit few in
theorem on_events {Z : Type} {V : Z → Type} {G : (z : Z) → V z} {β : Type} {f : Event S → Prog Z V (List β)} (u : ∀ i, f (.corrupt i) = pure []) :
    On G (List.flatten <$> w.events.mapM f) (· = []) := by
  rw [e]
  refine sure_map.2 ?_
  clear e
  induction C with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.mapM_cons, u]; exact sure_bind.2 (sure_bind.2 (ih.mono fun _ q => q))
end
end Graupel.Keygen.Joins.Control
