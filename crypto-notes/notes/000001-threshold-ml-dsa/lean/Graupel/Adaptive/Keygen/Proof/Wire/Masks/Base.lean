import Graupel.Adaptive.Keygen.Proof.Wire.Masks.Plan
import Graupel.Keygen.Links.Proof.Rates
/-! # The layer hides the secrets of h: shared tools -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Stream Point View honest)
open Graupel.Keygen.Links (Tools Seat Order Steps Ring)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open Graupel.Release (Entry)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P P' : Stand} {C : Finset Party} {α β : Type}
abbrev Base (Λ : Tools) := Over Λ Ask.Ans
abbrev Asked (Λ : Tools) := (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ

/-! ## Code of the layer under the game with one party -/
section
variable {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans)
/-- The oracles are read by ask. -/
def lift : (z : Ask ⊕ Note Λ) → Over Λ R (Two Ask.Ans (Note.Ans Λ) z)
  | .inl z => reading ask (.inl z) | .inr n => note n
theorem note_via (x : Note Λ) : (note x : Base Λ _).via (lift ask) = note x := via_call ..
theorem reading_via (z : Cell Λ) : (reading call z : Base Λ _).via (lift ask) = reading ask z := by
  rcases z with z | z
  · exact via_call (lift ask) (.inl z)
  · exact note_via ..
theorem real_via (w : Vault Λ) (x) : (w.real N call C x : Base Λ _).via (lift ask) = w.real N ask C x := by
  unfold Vault.real running
  rw [via_map, via_serve]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y s => ?_)
  rcases y with (y | y) | y
  · rw [via_map, reading_via]
  · rw [via_map, reading_via]
  · dsimp only
    rw [via_map, via_via]
    refine congrArg (_ <$> Prog.via · _) (funext fun z => ?_)
    rcases z with ((z | z) | z) | z | z <;> exact reading_via ..
theorem guarded_via (x w) : (guarded N h call C e P x w : Base Λ _).via (lift ask) = guarded N h ask C e P x w := by
  rcases x with x | x
  · exact real_via ..
  cases x <;> simp only [guarded, apply_ite (Prog.via (lift ask)), via_map, via_bind, via_pure, via_sample] <;>
    repeat first | erw [real_via] | erw [note_via]
theorem step_via (k : Desk Λ) (i a o) : (k.step T N h loads e call P i a o : Base Λ _).via (lift ask) = k.step T N h loads e ask P i a o := by
  unfold Desk.step
  rw [via_map, via_serve]
  simp only [guarded_via]
theorem keys_via (k : Desk Λ) : (k.keys N h e call : Base Λ _).via (lift ask) = k.keys N h e ask := by
  simp only [Desk.keys, Keygen.Links.among, via_map, via_each, apply_ite (Prog.via (lift ask)), via_pure]
  exact congrArg (_ <$> each 128 ·) (funext fun _ => congrArg _ (funext fun _ => congrArg (ite _ · _) (congrArg _ (guarded_via ..))))
theorem searched_via (b : Seat Λ) : (searched N h b : Base Λ _).via (lift ask) = searched N h b := by
  simp only [searched, Keygen.Links.among, via_map, via_each, apply_ite (Prog.via (lift ask)), via_pure]
  rfl
theorem shows_via (k : Desk Λ) (j x y K) : (k.shows T N h e j x y K : Base Λ _).via (lift ask) = k.shows T N h e j x y K := by
  simp only [Desk.shows, via_bind, via_each, apply_ite (Prog.via (lift ask)), via_pure]
  rfl
end
theorem onOver_pure (a : α) : onOver Λ (pure a) = pure a := rfl
theorem onOver_map (f : α → β) (p : Keygen.Code α) : onOver Λ (f <$> p) = f <$> onOver Λ p := via_map ..
section
variable (n : Bool) (K : Party × Party → Key) (z : Solo) (g : Config (scheme F T N)) (l : List Entry)
theorem serve_solo (x : Solo.Call T N F) : (solo' T N F x : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    (fun r => (r.1, n, K, r.2)) <$> onOver Λ (Solo.answer T N h F K x (z, g, l)) :=
  (serve_call ..).trans ((onOver_map ..).trans ((congrArg _ (onOver_map ..)).trans (Functor.map_map ..)))
theorem serve_list (i) : (solo' T N F (.list i) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    pure (z.list i, n, K, z, g, l) := serve_solo ..
theorem serve_point (i) : (solo' T N F (.point i) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    pure (if i ∈ fallen T N F g then some (z.point i) else none, n, K, z, g, l) := serve_solo ..
theorem serve_change (d) : (solo' T N F (.change d) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    pure ((), if z.Ready N h then (n, K, { z with changed := true }, z.seated T N F K d g, l) else (n, K, z, g, l)) := by
  rw [serve_solo]; simp only [Solo.answer]; split_ifs <;> rfl
theorem serve_reply (x) : (solo' T N F (.reply x) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) =
    (fun y => (y.1, n, K, y.2, g, l)) <$> onOver Λ (z.step T N h (fallen T N F g) x) := by
  rw [serve_solo, Solo.answer, onOver_map, Functor.map_map]
theorem serve_move (x) : (solo' T N F (.move x) : Under T N F Λ _).serve (lifted T N h F c) (n, K, z, g, l) = if z.Open T N h F x then
    (fun r => (r.1, n, K, z, r.2)) <$> onOver Λ (signing T N F x (g, l)) else pure (refusal T N F x, n, K, z, g, l) := by
  rw [serve_solo]; simp only [Solo.answer]; split_ifs
  exacts [by rw [onOver_map, Functor.map_map], rfl]
end
/-- Code on the oracles and the tables passes through the game with one party. -/
theorem serve_lift (p : Base Λ α) (b : Lone T N F) : (p.via (lift (toSolo T N F))).serve (lifted T N h F c) b = (·, b) <$> p := by
  rw [serve_via]
  refine Eq.trans (congrArg (Prog.serve · p b) (funext₂ fun z b => ?_)) ((serve_still call p b).trans (by rw [via_self]))
  obtain ⟨n, K, z', g, l⟩ := b
  rcases z with (z | z) | z
  · exact (serve_move n K z' g l (.oracle z)).trans (if_pos trivial)
  · exact serve_solo n K z' g l (.stream z)
  · exact serve_call ..
theorem serve_step (k : Desk Λ) (i a o) (b : Lone T N F) : (k.step T N h loads e (toSolo T N F) P i a o).serve (lifted T N h F c) b =
    (·, b) <$> k.step T N h loads e call P i a o := by rw [← step_via, serve_lift]
theorem serve_keys (k : Desk Λ) (b : Lone T N F) : (k.keys N h e (toSolo T N F)).serve (lifted T N h F c) b = (·, b) <$> k.keys N h e call := by
  rw [← keys_via, serve_lift]
theorem serve_searched (a : Seat Λ) (b : Lone T N F) : (searched N h a).serve (lifted T N h F c) b = (·, b) <$> searched N h a := by
  rw [← searched_via (toSolo T N F), serve_lift]
theorem serve_shows (k : Desk Λ) (j x y K) (b : Lone T N F) :
    (k.shows T N h e j x y K).serve (lifted T N h F c) b = (·, b) <$> k.shows T N h e j x y K := by rw [← shows_via (toSolo T N F), serve_lift]
theorem serve_note (x : Note Λ) (b : Lone T N F) : (note x).serve (lifted T N h F c) b = (·, b) <$> note x := serve_call ..

/-! ## The tables -/
theorem law_onOver (p : Keygen.Code α) (t : Answers × Notes Λ) :
    lawWith tables (onOver Λ p) t = (lawWith (ro dist) p t.1).map fun r => (r.1, r.2, t.2) := by
  rw [onOver, lawWith_via]
  refine (lawWith_congr (Inv := fun u => u.2 = t.2) (h' := fun z u => (ro dist z u.1).map fun r => (r.1, r.2, t.2))
    (fun z u e => by rw [lawWith_call, ← e]; rfl) (fun z u e r hr => ?_) p rfl).trans
    (lawWith_abs (h := ro dist) (·, t.2) (fun _ _ => rfl) p t.1).symm
  rw [lawWith_call] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact e
theorem law_write (z y) (t : Answers × Notes Λ) : lawWith tables (note (.write z y)) t = .pure ((), t.1, update t.2 z y) := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map]
theorem law_fill (z y) (t : Answers × Notes Λ) : lawWith tables (note (.fill z y)) t =
    .pure ((t.2 (.inr (.inl z))).getD y, t.1, update t.2 (.inr (.inl z)) (some ((t.2 (.inr (.inl z))).getD y))) := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map]
theorem mem_read {z} {t : Answers × Notes Λ} {r} (hr : r ∈ (lawWith tables (note (.read z)) t).support) :
    r.2 = (t.1, update t.2 z (some r.1)) ∧ ∀ y, t.2 z = some y → r.1 = y := by
  simp only [note, lawWith_call, tables, Keygen.Links.both, noting] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
  rcases e : t.2 z with _ | y <;> rw [e] at hv
  · obtain ⟨a, -, rfl⟩ := mem_lawWith_map.1 hv
    exact ⟨rfl, nofun⟩
  · obtain rfl := mem_lawWith_pure.1 hv
    exact ⟨by rw [← e, update_eq_self], fun _ a => Option.some.inj a⟩
/-- The tables t' hold all entries of the tables t. -/
def Holds (t t' : Answers × Notes Λ) : Prop := One.Grows t.1 t'.1 ∧ ∀ z y, t.2 z = some y → t'.2 z = some y
theorem Holds.refl (t : Answers × Notes Λ) : Holds t t := ⟨.refl _, fun _ _ => id⟩
theorem Holds.trans {t t' t'' : Answers × Notes Λ} (a : Holds t t') (b : Holds t' t'') : Holds t t'' :=
  ⟨a.1.trans b.1, fun z y e => b.2 z y (a.2 z y e)⟩
theorem holds_update {t : Answers × Notes Λ} {z y} (e : ∀ y', t.2 z = some y' → y = y') : Holds t (t.1, update t.2 z (some y)) :=
  ⟨.refl _, fun z' y' e' => by
    by_cases m : z' = z
    · subst m; show update t.2 z' (some y) z' = _; rw [update_self, e y' e']
    · exact (update_of_ne m ..).trans e'⟩
/-- A call that is no write. -/
def Reads : Ask ⊕ Note Λ → Prop | .inr (.write ..) => False | _ => True
theorem holds_law {p : Base Λ α} (hp : Calm Reads p) (t) : ∀ r ∈ (lawWith tables p t).support, Holds t r.2 := by
  induction p generalizing t with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .refl _
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) t r hb
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine Holds.trans ?_ (ih y.1 (hp.2 _) y.2 r hb)
    rcases x with x | (z | _ | ⟨z, v⟩ | z)
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ⟨(One.grows_ro hu).1, fun _ _ => id⟩
    · have := mem_read (z := z) (r := y) ((lawWith_call tables (.inr (.read z)) t).symm ▸ hy :)
      exact this.1 ▸ holds_update this.2
    · exact hp.1.elim
    · simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact holds_update fun y' e => by rw [e]; rfl
    · simp only [tables, Keygen.Links.both, noting, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rw [hy]; exact .refl _
section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {G : Q → Prop} {G' : Q' → Prop} {p : Prog Q R α}
theorem calm_serve {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, Calm G' (k x s)) (p : Prog Q R α) (s) : Calm G' (p.serve k s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b s
  | ask x f ih => exact Near.seq (hk x s) fun r => ih r.1 r.2
theorem calm_via {k : (x : Q) → Prog Q' R' (R x)} (hk : ∀ x, Calm G' (k x)) (p : Prog Q R α) : Calm G' (p.via k) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x f ih => exact Near.seq (hk x) ih
theorem calm_map (f : α → β) (hp : Calm G p) : Calm G (f <$> p) := Near.map hp fun _ => trivial
theorem calm_ite {a : Prop} {_ : Decidable a} {q : Prog Q R α} (hp : Calm G p) (hq : Calm G q) : Calm G (ite a p q) :=
  Near.ite (fun _ => hp) fun _ => hq
/-- A host that keeps a value on the calls of G keeps it on programs with such calls. -/
theorem frame {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (φ : σ → β) (hk : ∀ x, G x → ∀ s, Leaves (fun r => φ r.2 = φ s) (k x s))
    (hp : Calm G p) (s) : Leaves (fun r => φ r.2 = φ s) (p.serve k s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact leaves_seq (p := k x s) (hk x hp.1 s) fun r e => e ▸ ih r.1 (hp.2 _) r.2
/-- Two hosts that agree on the calls of G through a map of states. -/
theorem serve_along {τ : Type} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (f : σ → τ)
    (hk : ∀ x, G x → ∀ s, k' x (f s) = (fun r => (r.1, f r.2)) <$> k x s) (hp : Calm G p) (s) :
    p.serve k' (f s) = (fun r => (r.1, f r.2)) <$> p.serve k s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l g ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b) s)
  | ask x g ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call, hk x hp.1, bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 _) r.2)
end
theorem reads_real (w : Vault Λ) (x) : Calm Reads (w.real N call C x : Base Λ _) := by
  have r (z : Cell Λ) : Calm Reads (reading call z : Base Λ _) := by rcases z with z | z <;> exact Near.call trivial
  refine calm_map _ (calm_serve (fun y s => ?_) _ _)
  rcases y with (y | y) | y
  exacts [calm_map _ (r _), calm_map _ (r _), calm_map _ (calm_via (fun z => by rcases z with ((z | z) | z) | z | z <;> exact r _) _)]
theorem reads_guarded (x w) : Calm Reads (guarded N h call C e P x w : Base Λ _) := by
  rcases x with x | x
  · exact reads_real ..
  cases x <;> simp only [guarded] <;> repeat' first
    | exact reads_real .. | trivial | exact Near.sample _ | exact Near.call trivial
    | refine calm_ite ?_ ?_ | refine calm_map _ ?_ | refine Near.seq ?_ fun _ => ?_
theorem reads_serve (p : Steps Λ α) (w) : Calm Reads (p.serve (guarded N h call C e P) w : Base Λ _) := calm_serve reads_guarded p w
theorem reads_keys (k : Desk Λ) : Calm Reads (k.keys N h e call : Base Λ _) :=
  calm_map _ (Near.each fun _ => Near.each fun _ => calm_ite (calm_map _ (reads_guarded ..)) trivial)
theorem reads_searched (b : Seat Λ) : Calm Reads (searched N h b : Base Λ _) :=
  Near.each fun _ => calm_ite (calm_map _ (Near.call trivial)) trivial

/-! ## The key store -/
/-- The calls that read neither the stand-ins nor the recorded points. -/
def Neutral (h : Party) : Asked Λ → Prop
  | .inr (.pad i ..) | .inr (.encrypt i ..) | .inr (.masks i _) | .inr (.errors i _) => i ≠ h
  | .inr (.point i j s _) => i ≠ h ∧ (j ≠ h ∨ s) ∨ j ≠ h ∧ ¬ s
  | .inr (.decrypt _ j ..) => j ≠ h
  | .inr (.stored ..) | .inr (.coinKey ..) => False
  | _ => True
/-- The store with other recorded points. -/
abbrev regive (y : Party → Point) (w : Vault Λ) : Vault Λ := { w with given := y }
theorem real_regive (y) (w : Vault Λ) (x) : ((regive y w).real N call C x : Base Λ _) = (fun r => (r.1, regive y r.2)) <$> w.real N call C x := by
  unfold Vault.real; rw [Functor.map_map]
theorem guarded_neutral (y) (x) (hx : Neutral h x) (w : Vault Λ) : (guarded N h call C e P' x (regive y w) : Base Λ _) =
    (fun r => (r.1, regive y r.2)) <$> guarded N h call C e P x w := by
  rcases x with x | x
  · exact real_regive ..
  cases x <;> simp only [guarded]
  case link | tag | test => all_goals exact real_regive ..
  case pad => rw [if_neg fun a => hx a.1, if_neg fun a => hx a.1]; exact real_regive ..
  case point i j s d =>
    have a : ¬ (j = h ∧ ¬ s) := by rcases hx with ⟨-, a | a⟩ | a <;> simp [a]
    have b : ¬ (i = h ∧ s) := by rcases hx with a | a <;> simp [a]
    have b' : ¬ (i = h ∧ s ∧ j ∉ C) := fun u => b ⟨u.1, u.2.1⟩
    simp only [if_neg a, if_neg b, if_neg b', real_regive, Functor.map_map]
  case encrypt i _ _ _ => rw [if_pos (show i ≠ h from hx), if_pos (show i ≠ h from hx)]; exact real_regive ..
  case decrypt | masks | errors => all_goals rw [if_neg hx, if_neg hx]; exact real_regive ..
  case stored | coinKey => all_goals exact hx.elim
  case vow => split_ifs; exacts [real_regive .., by simp only [real_regive, bind_map_left, _root_.map_bind, map_pure]]
  case reveal => split_ifs; exacts [rfl, real_regive ..]
  case G => simp only [real_regive, Functor.map_map]
/-- Code with such calls runs alike under both stores. -/
theorem serve_neutral {p : Steps Λ α} (hp : Calm (Neutral h) p) (y) (w : Vault Λ) : (p.serve (guarded N h call C e P') (regive y w) : Base Λ _) =
    (fun r => (r.1, regive y r.2)) <$> p.serve (guarded N h call C e P) w := serve_along (regive y) (guarded_neutral y) hp w
theorem leaves_mono {Q : Type} {R : Q → Type} {A B : α → Prop} {p : Prog Q R α} (hp : Leaves A p) (e : ∀ a, A a → B a) : Leaves B p := by
  induction p with
  | ret a => exact e a hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun b => ih b (hp b)
theorem leaves_map {Q : Type} {R : Q → Type} {A : α → Prop} {B : β → Prop} {p : Prog Q R α} {f : α → β} (hp : Leaves A p)
    (e : ∀ a, A a → B (f a)) : Leaves B (f <$> p) := leaves_seq hp e
/-- The names of keys, the named keys and the sets of named peers. -/
def linked (w : Vault Λ) := (w.store.1.names, w.store.1.keys, w.store.2)
/-- The real store moves its own state alone, and only a link moves the names. -/
theorem real_leaves (w : Vault Λ) (x) : Leaves (fun r => r.2 = { w with store := r.2.store } ∧
    ((∀ i a b, x ≠ .inr (.link i a b)) → linked r.2 = linked w)) (w.real N call C x : Base Λ _) := by
  have ring (x : Keygen.Links.Prim Λ) (C) (u : Ring Λ) (hx : ∀ i a b, x ≠ .link i a b) :
      Leaves (fun r => r.2.names = u.names ∧ r.2.keys = u.keys) (Ring.answer N C x u) := by
    cases x <;> simp only [Ring.answer]
    case link => exact absurd rfl (hx _ _ _)
    case vow => split; exacts [⟨rfl, rfl⟩, leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ =>
      leaves_seq (leaves_all _) fun _ _ => ⟨rfl, rfl⟩]
    case reveal => exact ⟨rfl, rfl⟩
    all_goals exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, rfl⟩
  unfold Vault.real running
  rw [serve_call]
  rcases x with (y | y) | y
  · exact fun _ => ⟨rfl, fun _ => rfl⟩
  · exact fun _ => ⟨rfl, fun _ => rfl⟩
  by_cases hx : ∀ i a b, y ≠ .link i a b
  · refine leaves_map (leaves_map (B := fun r => r.2.1.names = w.store.1.names ∧ r.2.1.keys = w.store.1.keys ∧ r.2.2 = w.store.2)
      (Keygen.Links.Trim.leaves_via (ring y _ _ hx) _) fun r e => ⟨e.1, e.2, ?_⟩) fun r e => ⟨rfl, fun _ => Prod.ext e.1 (Prod.ext e.2.1 e.2.2)⟩
    cases y <;> first | rfl | exact absurd rfl (hx _ _ _)
  · exact leaves_seq (leaves_all _) fun _ _ => ⟨rfl, fun a => (hx fun i b d e => a i b d (congrArg _ e)).elim⟩
/-- The parts of the store, and the calls that may change each. -/
inductive Field | names | given | pad | opened
def Moves (h : Party) : Field → Asked Λ → Prop
  | .names, .inr (.link ..) | .opened, .inr (.G _) => True
  | .given, .inr (.point i _ s _) => i = h ∧ s
  | .given, .inr (.encrypt i ..) | .pad, .inr (.vow i ..) => i = h
  | _, _ => False
def Same (w w' : Vault Λ) : Field → Prop
  | .names => linked w' = linked w | .given => w'.given = w.given | .pad => w'.pad = w.pad | .opened => w'.opened = w.opened
theorem guarded_same (n) (x) (hx : ¬ Moves h n x) (w : Vault Λ) : Leaves (fun r => Same w r.2 n) (guarded N h call C e P x w : Base Λ _) := by
  have real (x) (l : n = .names → ∀ i a b, x ≠ .inr (.link i a b)) : Leaves (fun r => Same w r.2 n) (w.real N call C x : Base Λ _) :=
    leaves_mono (real_leaves w x) fun r e => by
      cases n
      · exact e.2 (l rfl)
      all_goals rw [e.1]; rfl
  have still : Same w w n := by cases n <;> rfl
  rcases x with x | x
  · exact real _ fun _ _ _ _ => nofun
  cases x <;> simp only [guarded]
  case link => exact real _ fun a => (hx (a ▸ trivial)).elim
  case pad i ι d x => exact real (.inr (.pad i ι d (if i = h ∧ ¬ P.keep then 0 else x))) fun _ _ _ _ => by rintro ⟨⟩
  case tag | test => all_goals exact real _ fun _ _ _ _ => nofun
  case point i j s d =>
    by_cases a : j = h ∧ ¬ s
    · rw [if_pos a]; exact still
    rw [if_neg a]
    refine leaves_map (A := fun r => Same w r.2 n) ?_ fun r u => ?_
    · split_ifs; exacts [still, real (.inr (.point i j s d)) fun _ _ _ _ => nofun]
    · dsimp only; split_ifs with m
      · cases n; exacts [u, (hx m).elim, u, u]
      · exact u
  case encrypt i j d y =>
    by_cases a : i ≠ h
    · rw [if_pos a]; exact real _ fun _ _ _ _ => nofun
    rw [if_neg a]
    refine leaves_map (A := fun r => Same w r.2 n) ?_ fun r u => ?_
    · by_cases b : j ∈ C
      · rw [if_pos b]; exact real (.inr (.encrypt ..)) fun _ _ _ _ => nofun
      · rw [if_neg b]; exact still
    · cases n; exacts [u, (hx (not_not.1 a)).elim, u, u]
  case vow i d y =>
    split_ifs with a
    · exact real _ fun _ _ _ _ => nofun
    refine leaves_seq (real (.inr (.pad ..)) fun _ _ _ _ => nofun) fun r u _ => ?_
    cases n; exacts [u, u, (hx (not_not.1 a)).elim, u]
  case G =>
    refine leaves_map (real (.inr (.G _)) fun _ _ _ _ => nofun) fun r u => ?_
    cases n; exacts [u, u, u, (hx trivial).elim]
  case stored => split_ifs; exacts [fun _ => still, still]
  case reveal => split_ifs; exacts [fun _ => still, real _ fun _ _ _ _ => nofun]
  case coinKey => exact still
  all_goals split_ifs; exacts [still, real _ fun _ _ _ _ => nofun]
theorem serve_same (n) {p : Steps Λ α} (hp : Calm (¬ Moves h n ·) p) (w : Vault Λ) :
    Leaves (fun r => Same w r.2 n) (p.serve (guarded N h call C e P) w : Base Λ _) := by
  cases n
  exacts [frame linked (guarded_same .names) hp w, frame Vault.given (guarded_same .given) hp w, frame Vault.pad (guarded_same .pad) hp w,
    frame Vault.opened (guarded_same .opened) hp w]
/-- The code that moves a view reads the oracles alone. -/
theorem serve_views (p : Keygen.Whole.Code α) (w : Vault Λ) :
    ((p.via fun z => (.ask (.inl z) .ret : Steps Λ _)).serve (guarded N h call C e P) w : Base Λ _) = (·, w) <$> onOver Λ (onViews p) := by
  rw [serve_via, onOver, onViews, via_via]
  refine Eq.trans (congrArg (Prog.serve · p w) (funext₂ fun z w => ?_)) (serve_still _ p w)
  rcases z with z | z <;> rfl
end Graupel.Adaptive.Keygen.Wire.Hide
