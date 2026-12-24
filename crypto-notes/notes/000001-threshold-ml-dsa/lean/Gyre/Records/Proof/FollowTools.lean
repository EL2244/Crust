import Gyre.Records.Proof.FollowCore
/-! # Tools for the steps of Follows -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type}

theorem coupled_supp {Rel : α → β → Prop} {a : PMF α} {b : PMF β} (c : Coupled Rel 1 0 a b) :
    Coupled (fun x y => Rel x y ∧ x ∈ a.support ∧ y ∈ b.support) 1 0 a b := fun F F' h1 h => by
  have := c (fun x => if x ∈ a.support then F x else 0) (fun y => if y ∈ b.support then F' y else ⊤)
    (fun x => by split; exact h1 x; exact zero_le) fun x y r => by
      split
      · split; exact h x y ⟨r, ‹_›, ‹_›⟩; exact le_top
      · exact zero_le
  calc mean a F ≤ _ := mean_mono a fun x hx => by simp only [hx, if_true]; rfl
    _ ≤ _ := this
    _ ≤ _ := by gcongr; exact mean_mono b fun y hy => by simp only [hy, if_true]; rfl
theorem coupled_bind {R₁ : α → β → Prop} {α' β' : Type} {R₂ : α' → β' → Prop} {a b} {f : α → PMF α'} {f' : β → PMF β'}
    (c : Coupled R₁ 1 0 a b) (h : ∀ x y, R₁ x y → Coupled R₂ 1 0 (f x) (f' y)) : Coupled R₂ 1 0 (a.bind f) (b.bind f') := by
  simpa using c.bind h
theorem coupled_left {P : α → Prop} {Rel : α → β → Prop} {a : PMF α} (b : PMF β) (h : ∀ x ∈ a.support, P x) :
    Coupled (fun x y => P x ∨ Rel x y) 1 0 a b := fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le _ fun x hx => le_mean _ fun y _ => hF x y (.inl (h x hx))

variable {g : Whole p π} {z : Seeds p.N π} {wd : Batch p π → Script p π → ℕ} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
theorem lft_bind (c : Sim p π α) (f : α → Sim p π β) (s) : lft g (c >>= f) s = (lft g c s).bind fun r => lft g (f r.1) r.2 :=
  fixed_bind _ (c s) _
theorem lft_pure (a : α) (s : Shadow p π) : lft g (pure a) s = .pure (a, s) := rfl
theorem lft_get (f : Shadow p π → Sim p π β) (s) : lft g (get >>= f) s = lft g (f s) s := rfl
theorem lft_modify (h : Shadow p π → Shadow p π) (f : Unit → Sim p π β) (s) : lft g (modify h >>= f) s = lft g (f ()) (h s) := rfl
theorem lft_sample (l : PMF α) (f : α → Sim p π β) (s) : lft g (StateT.lift (sample l) >>= f) s = l.bind fun a => lft g (f a) s := rfl
theorem lft_map (c : Sim p π α) (f : α → β) (s) : lft g (f <$> c) s = (lft g c s).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, lft_bind]; rfl
theorem rgt_bind (c : Sim p π α) (f : α → Sim p π β) (u) :
    rgt g ω Γ H E (c >>= f) u = (rgt g ω Γ H E c u).bind fun r => rgt g ω Γ H E (f r.1) r.2 := by
  show fixed g (_ <$> Prog.serve _ (c u.1 >>= fun y => f y.1 y.2) _) = _
  simp only [serve_seq, map_bind, fixed_bind, rgt, right, fixed_map, PMF.bind_map]; rfl
theorem rgt_pure (a : α) (u : Shadow p π × Reshare.State p) : rgt g ω Γ H E (pure a) u = .pure (a, u) := rfl
theorem rgt_get (f : Shadow p π → Sim p π β) (s t) : rgt g ω Γ H E (get >>= f) (s, t) = rgt g ω Γ H E (f s) (s, t) := rfl
theorem rgt_modify (h : Shadow p π → Shadow p π) (f : Unit → Sim p π β) (s t) :
    rgt g ω Γ H E (modify h >>= f) (s, t) = rgt g ω Γ H E (f ()) (h s, t) := rfl
theorem rgt_sample (l : PMF α) (f : α → Sim p π β) (u) :
    rgt g ω Γ H E (StateT.lift (sample l) >>= f) u = l.bind fun a => rgt g ω Γ H E (f a) u := rfl
theorem rgt_map (c : Sim p π α) (f : α → β) (u) : rgt g ω Γ H E (f <$> c) u = (rgt g ω Γ H E c u).map fun r => (f r.1, r.2) := by
  rw [map_eq_pure_bind, rgt_bind]; rfl
theorem fixed_joint {c : Act p Empty Nil α} : fixed g (c.via fun a => joint (V₂ := Two In.Out In.Out) (.inl a)) = fixed (askG g) c := by
  induction c with
  | ret => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with e | x; exact e.elim; exact ih _
theorem noDraw_of_same {a a' : Act p Empty Nil (List Fq × Reshare.State p × Unit)}
    (h : Reshare.Same (fun _ _ _ _ _ v z => pure (v, z)) (fun _ _ _ _ _ v z => pure (v, z)) () () a a') : NoDraw a := by
  induction h with
  | ret => trivial
  | ask x _ ih => exact ih
  | give => trivial
theorem low_move (mv : Reshare.Move p) (t) : fixed g (low (π := π) Γ H E ω (.inl mv) t) = .pure (idealOn g ω Γ H E mv t) := by
  simp only [low, fixed_map, fixed_joint]
  rw [fixed_ev (c := moveOn Γ H E ω mv t) _ (noDraw_of_same (Reshare.answer_same Γ H E ω mv t))]; exact PMF.pure_map _ _
theorem rgt_ideal (mv : Reshare.Move p) (s t) :
    rgt g ω Γ H E (ideal mv) (s, t) = .pure ((idealOn g ω Γ H E mv t).1, s, (idealOn g ω Γ H E mv t).2) := by
  show fixed g (_ <$> ((low Γ H E ω (.inl mv) t) >>= fun r => pure ((r.1, s), r.2))) = _
  rw [fixed_map, fixed_bind, low_move, PMF.pure_bind]; exact PMF.pure_map _ _
theorem rgt_quiet {c : Sim p π α} {s t post} (h : Tri g (Disclosed t) c s post) :
    rgt g ω Γ H E c (s, t) = (lft g c s).map fun y => (y.1, y.2, t) := by
  unfold Tri at h; unfold rgt right lft; dsimp only
  generalize c s = c at h
  induction c with
  | ret a => exact (PMF.pure_map (fun y : α × Shadow p π => (y.1, y.2, t)) a).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (h b))).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    have e : fixed g (low Γ H E ω x t) = .pure (ansG g x, t) := by
      rcases x with mv | x | x
      · rw [low_move]
        cases mv <;> first | exact h.1.elim | skip
        · rfl
        · have := h.1; simp only [idealOn, moveOn, Reshare.answer]; rw [if_pos (by exact this)]; rfl
      · rfl
      · rfl
    show fixed g (_ <$> (low Γ H E ω x t >>= fun r => (k r.1).serve _ r.2)) = _
    rw [map_bind, fixed_bind, e, PMF.pure_bind]; exact ih _ (h.2 _ rfl)

/-- The registry, the log and the book have changed, and nothing else. -/
structure Moved (g : Whole p π) (s u : Shadow p π) : Prop where
  eq : u = { s with entries := u.entries, hashed := u.hashed, book := u.book }
  entries : s.entries <+: u.entries
  hashed : s.hashed <+: u.hashed
  listed : Listed g u
theorem Grown.moved {s u : Shadow p π} (h : Grown g s u) : Moved g s u := ⟨by rw [h.eq], h.entries, h.hashed, h.listed⟩
theorem Moved.trans {a b c : Shadow p π} (h : Moved g a b) (h' : Moved g b c) : Moved g a c :=
  ⟨by rw [h'.eq, h.eq], h.entries.trans h'.entries, h.hashed.trans h'.hashed, h'.listed⟩
theorem Moved.state {a b : Shadow p π} (h : Moved g a b) : b.state = a.state := by rw [h.eq]
theorem Moved.dealer {a b : Shadow p π} (h : Moved g a b) : b.dealer = a.dealer := by rw [h.eq]; rfl
theorem Moved.known {a b : Shadow p π} (h : Moved g a b) : b.known = a.known := by rw [h.eq]
theorem Moved.items {a b : Shadow p π} (h : Moved g a b) : b.items = a.items := by rw [h.eq]
theorem Moved.opened {a b : Shadow p π} (h : Moved g a b) : b.opened = a.opened := by rw [h.eq]
theorem Moved.wider {a b : Shadow p π} (h : Moved g a b) : Wider a b := ⟨h.entries, fun _ _ _ hx => by rw [h.dealer]; exact hx⟩
theorem Shows.moved {D} {s u : Shadow p π} (h : Shows D s) (m : Moved g s u) : Shows D u := fun sid i y hy => by
  rw [m.dealer] at hy; obtain ⟨c, a, ha, k⟩ := h sid i y hy; exact ⟨c, a, m.wider.sid ha, m.known ▸ k⟩
theorem path_closed {Q : Type} {R : Q → Type} {ok ans} (c : Prog Empty Nil α) : Path (Q := Q) (R := R) ok ans (fun _ => True) (closed c) :=
  Path.closed c
def simHost (z : Seeds p.N π) (wd : Batch p π → Script p π → ℕ) : (x : Service p.N π ⊕ In p π) → Sim p π (Two Service.Reply In.Out x)
  | .inl x => fun s => (fun y => (y.1, { s with book := y.2 })) <$> service p.C True True z x s.book
  | .inr x => read z wd True x
theorem run_ask (x k) (s : Shadow p π) : run z wd (.ask x k : Code p π α) s = simHost z wd x s >>= fun r => run z wd (k r.1) r.2 := by
  cases x <;> rfl
theorem tri_run {D} (c : Code p π α) {s : Shadow p π} (L : Listed g s) (K : Shows D s) : Tri g D (run z wd c) s fun _ u => Moved g s u := by
  induction c generalizing s with
  | ret => exact (Grown.refl L).moved
  | draw l k ih => exact fun b => ih b L K
  | ask x k ih =>
    have one : Tri g D (simHost z wd x) s fun _ u => Moved g s u := by
      cases x with
      | inl x =>
        unfold Tri simHost; dsimp only; rw [service_closed]
        exact (path_closed _).map fun _ _ => ⟨rfl, List.prefix_refl _, List.prefix_refl _, L⟩
      | inr x => exact (Tri.read L K True x).imp fun _ _ m => m.moved
    unfold Tri; rw [run_ask]
    exact Path.bind one fun y m => (ih y.1 m.listed (K.moved m)).imp fun _ _ m' => m.trans m'
theorem run_on (c : Code p π α) (s : Shadow p π) (t) (e : Same s.state t) :
    run z wd c (s.on t) = (fun y => (y.1, y.2.on t)) <$> run z wd c s := by
  induction c generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b s e)
  | ask x k ih =>
    cases x with
    | inl x =>
      simp only [run_ask, simHost, bind_map_left, map_bind]
      exact congrArg _ (funext fun y => ih y.1 { s with book := y.2 } e)
    | inr x =>
      obtain ⟨h1, h2⟩ := Blind.read z wd True x s t e
      show (read z wd True x (s.on t) >>= fun r => run z wd (k r.1) r.2) = _ <$> (read z wd True x s >>= fun r => run z wd (k r.1) r.2)
      rw [h1, bind_map_left, map_bind]
      exact leaves_congr h2 fun y hy => ih y.1 y.2 (hy.1 ▸ e)
/-- The code reads no stream, no pad and no gift. -/
def calm : Service p.N π ⊕ In p π → Prop | .inr (.stream ..) | .inr (.pad ..) | .inr (.give ..) => False | _ => True
def Calm (c : Code p π α) : Prop := Path calm (fun _ _ => True) (fun _ => True) c
theorem Calm.run {c : Code p π α} (h : Calm c) : trueRun z wd ω gf c = run z wd c := by
  funext s
  induction c generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have e : (fun r : _ × Shadow p π => trueRun z wd ω gf (k r.1) r.2) = fun r => Records.run z wd (k r.1) r.2 := funext fun r => ih r.1 (h.2 _ trivial) r.2
    rcases x with x | x
    · exact congrArg (Prog.bind _) e
    · cases x <;> first | exact h.1.elim | exact congrArg (Prog.bind _) e
theorem run_map (c : Code p π α) (f : α → β) : run z wd (f <$> c) = f <$> run z wd c := funext fun s => serve_map ..
/-- Blind code of the simulator runs alike on both sides. -/
theorem couple_blind {c : Sim p π α} {s : Shadow p π} {st t post}
    (b : c (s.on st) = (fun y => (y.1, y.2.on st)) <$> c s) (h : Tri g (Disclosed t) c s post) :
    Coupled (fun r r' => r' = (r.1, r.2.on st, t) ∧ post r.1 r.2 ∧ r ∈ (lft g c s).support) 1 0 (lft g c s) (rgt g ω Γ H E c (s.on st, t)) := by
  have h' : Tri g (Disclosed t) c (s.on st) fun _ _ => True := by unfold Tri; rw [b]; exact Path.map h fun _ _ => trivial
  rw [rgt_quiet h', show lft g c (s.on st) = _ from (congrArg _ b).trans (fixed_map ..), PMF.map_comp]
  refine PMF.map_id (lft g c s) ▸ Coupled.map ((coupled_supp (Coupled.refl (lft g c s))).mono ?_ le_rfl le_rfl)
  rintro a b ⟨rfl, ha, -⟩
  exact ⟨rfl, fixed_support h a ha, (PMF.map_id _).symm ▸ ha⟩
/-- Calm code that is the same on both sides up to `φ` and `φ'`. -/
theorem couple_code {α' : Type} {c : Code p π α} {c' : Code p π α'} {φ : α → γ} {φ' : α' → γ} (e : φ <$> c = φ' <$> c') (calm : Calm c)
    {P : α' → Prop} (lv : Leaves P c') {s : Shadow p π} {st t} (L : Listed g s) (K : Shows (Disclosed t) s) (sm : Same s.state st) :
    Coupled (fun r r' => φ r.1 = φ' r'.1 ∧ r'.2 = (r.2.on st, t) ∧ Moved g s r.2 ∧ P r'.1 ∧ (reader g z wd ω gf).Runs c s r.1 r.2) 1 0
      (lft g (trueRun z wd ω gf c) s) (rgt g ω Γ H E (run z wd c') (s.on st, t)) := by
  have := couple_blind (ω := ω) (Γ := Γ) (H := H) (E := E) (run_on (z := z) (wd := wd) (φ <$> c) s st sm) (tri_run (φ <$> c) L K)
  nth_rw 3 [e] at this
  rw [run_map, run_map, rgt_map] at this
  nth_rw 2 [lft_map] at this
  rw [← calm.run (ω := ω) (gf := gf)] at this
  refine (coupled_supp this.of_map).mono ?_ le_rfl le_rfl
  rintro a b ⟨⟨h1, h2, -⟩, ha, hb⟩
  refine ⟨(congrArg Prod.fst h1).symm, congrArg Prod.snd h1, h2, ?_, by rw [lft_trueRun] at ha; exact ha⟩
  exact leaves_fixed (P := fun y => P y.1) (lv_map' (lv_serve (P := fun y : α' × Shadow p π => P y.1) (lv_serve lv _ _) _ _)) b hb
end Gyre.Records
