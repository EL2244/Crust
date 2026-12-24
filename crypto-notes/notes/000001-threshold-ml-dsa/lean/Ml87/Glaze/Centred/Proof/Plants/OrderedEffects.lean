import Ml87.Glaze.Centred.Proof.Plants.OrderedTools
-- A copy of `Glaze.Centred.Proof.Plants.OrderedEffects` at the constants of ML-DSA-87.
/-! # Calls in order: what each call does at the first two levels -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β : Type} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} {U : PieceSet Γ.ρ}
  {n : Numbers} {Qr : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {X : Fin R → Full Γ}

/-! ## Code that writes nothing -/
def Quiet (p : Code π D R α) : Prop := p.Calls isPut 0
namespace Quiet
variable {p : Code π D R α}
theorem pure (a : α) : Quiet (pure a : Code π D R α) := trivial
theorem seq {f : α → Code π D R β} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) := Prog.Calls.bind h hf
theorem map {f : α → β} (h : Quiet p) : Quiet (f <$> p) := Prog.Calls.map h
theorem sample (l : PMF α) : Quiet (sample l : Code π D R α) := Prog.Calls.sample l 0
theorem ite {c : Prop} [Decidable c] {p' : Code π D R α} (h : Quiet p) (h' : Quiet p') : Quiet (if c then p else p') := Prog.Calls.ite h h'
theorem each {k : ℕ} {f : Fin k → Code π D R α} (h : ∀ i, Quiet (f i)) : Quiet (each k f) := Prog.Calls.each h
theorem across {ι : Type} [Fintype ι] {f : ι → Code π D R α} (h : ∀ i, Quiet (f i)) : Quiet (across f) := map (each fun _ => h _)
theorem members {S d} {f : Party Γ.ρ → Code π D R α} (h : ∀ i, Quiet (f i)) : Quiet (forMembers S d f) := each fun i => ite (h i) (pure _)
theorem call {y : Sub π Γ (Ext D R)} (h : isPut y = false) : Quiet (call (R := Sub.Ans Ext.Ans) y) := Prog.Calls.call_zero h 0
theorem pub (y) : Quiet (pub y : Code π D R _) := call rfl
theorem offer (x) : Quiet (offer x : Code π D R _) := call rfl
theorem fetch (i cm y) : Quiet (fetch C i cm y : Code π D R _) := ite (call rfl) (seq (call rfl) fun _ => by cases y <;> exact pub _)
theorem serve {Q σ : Type} {V : Q → Type} {h : (x : Q) → σ → Code π D R (V x × σ)} (hh : ∀ x s, Quiet (h x s)) (p : Prog Q V α) (s) : Quiet (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih => exact seq (hh x s) fun r => ih r.1 r.2
theorem via {Q : Type} {V : Q → Type} {h : (x : Q) → Code π D R (V x)} (hh : ∀ x, Quiet (h x)) (p : Prog Q V α) : Quiet (p.via h) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact seq (hh x) ih
theorem register (c) (x : Ask₅ Γ π) (g) : Quiet (register (· ∈ C) c x g : Code π D R _) := by cases x <;> [trivial; trivial; exact map (sample _)]
end Quiet

/-! ## The levels 0 and 1 -/
variable (test C n Qr z u X) in
abbrev W := under (D := D) test C n Qr 5 z u X
variable (test C U n Qr z u X) in
/-- The two levels agree along the run, while the state is sound. -/
abbrev Ok {α : Type} (p : Prog (Inner π Γ) Inner.Ans α) := Runs (joint (D := D) (R := R) test C U n Qr 0 5 z u X) (joint test C U n Qr 1 5 z u X) (Sound C) p
variable {s : State π D R R₀} {m : Mach π D R} {w : Safe π Γ R₀ × Outer D R} {i : Party Γ.ρ} {run j : ℕ}
theorem ok_call {y : Inner π Γ} {P} {G : y.Ans × Mach π D R → Safe π Γ R₀ × Outer D R → Prop} (neat : Neat C 5 s) (al : s.1.Allows C n Qr y)
    (e : ends (W test C n Qr z u X) (answer test C U 0 z X y s.1) s.2 = ends (W test C n Qr z u X) (answer test C U 1 z X y s.1) s.2)
    (h : Reach (W test C n Qr z u X) (answer test C U 1 z X y s.1) s.2 G)
    (post : ∀ a m w, G (a, m) w → Neat C 5 (m.after C y a, w) → Sound C (m.after C y a, w) → P a (m.after C y a, w)) : Ok test C U n Qr z u X (call y) s P := by
  have e₁ : machine test C U n Qr 1 z X y s.1 = (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U 1 z X y s.1 := if_neg fun c => c.2 al
  refine .call ?_ fun r hr so => ?_
  · have e₀ : machine test C U n Qr 0 z X y s.1 = (fun r => (r.1, r.2.after C y r.1)) <$> answer test C U 0 z X y s.1 := if_neg fun c => by omega
    simp only [joint, atop, e₁, e₀, map_eq_pure_bind, ends_seq, e]
  · have nt := neat.step le_rfl y r hr
    obtain ⟨c, hc, e⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases c with b | c <;> cases e
    rw [e₁] at hc
    obtain ⟨a, m, g, e⟩ := Reach.map (P := fun r w => ∃ a m, G (a, m) w ∧ r = (a, m.after C y a)) (h.mono fun r _ g => ⟨r.1, r.2, g, rfl⟩) c hc
    obtain ⟨c, w⟩ := c; cases e; exact post _ _ _ g nt so
/-- Only register and stored keys change. -/
def Still (m m' : Mach π D R) : Prop := m' = { m with register := m'.register, stored := m'.stored }
variable (test C n Qr z u X) in
abbrev Gives {α : Type} (p : Code π D R (α × Mach π D R)) (w : Safe π Γ R₀ × Outer D R) (G : α × Mach π D R → Table π Γ R₀ → Prop) : Prop :=
  Reach (W test C n Qr z u X) p w fun r w' => Grows w.1.2 w'.1.2 ∧ G r w'.1.2
theorem quiet_reach {p : Code π D R α} (h : Quiet p) : Reach (W test C n Qr z u X) p w fun _ w' => Grows w.1.2 w'.1.2 := grows h w
theorem gives_map {p : Code π D R α} (h : Quiet p) {f : α → β × Mach π D R} {G} (g : ∀ a T, G (f a) T) :
    Gives test C n Qr z u X (f <$> p) w G := .map ((quiet_reach h).mono fun _ _ a => ⟨a, g _ _⟩)
theorem gives_seq {p : Code π D R α} (h : Quiet p) {f : α → Code π D R (β × Mach π D R)} {G} (g : ∀ a w, Gives test C n Qr z u X (f a) w G) :
    Gives test C n Qr z u X (p >>= f) w G := (quiet_reach h).seq fun a w' k => (g a w').mono fun _ _ b => ⟨k.trans b.1, b.2⟩
theorem gives_read (y) {f : Ora₅.Ans y → β × Mach π D R} {G} (g : ∀ a (T : Table π Γ R₀), T (.pub y) = some a → G (f a) T) : Gives test C n Qr z u X (f <$> pub y) w G :=
  .map ((reach_pub y w).mono fun _ _ h => ⟨h.1, g _ _ h.2⟩)
theorem asking_low (hj : j ≤ 1) (c x) : asking C j c x m = (fun r => (r.1, { m with register := r.2 })) <$> register (· ∈ C) c x m.register := by
  cases x <;> simp [asking, show ¬ 6 ≤ j by omega]
theorem serve_still {Q : Type} {V : Q → Type} {h : (x : Q) → Mach π D R → Code π D R (V x × Mach π D R)} {I : Mach π D R → Prop}
    (hh : ∀ x m w, I m → Reach (W test C n Qr z u X) (h x m) w fun r _ => I r.2) (p : Prog Q V α) (m w) (i : I m) :
    Reach (W test C n Qr z u X) (p.serve h m) w fun r _ => I r.2 := by
  induction p generalizing m w with
  | ret a => exact .pure i
  | draw l k ih => exact (Reach.sample (P := fun _ _ => True) fun _ => trivial).seq fun b w _ => ih b m w i
  | ask x k ih => exact (hh x m w i).seq fun r w i => ih r.1 r.2 w i

/-! ## The operations -/
theorem toss_low (hj : j ≤ 1) : acting test C U j z X i run .toss m =
    sample (Common.unif Dig) >>= fun c => (fun cm => (cm, { m with secrets := update m.secrets (i, cm) { coin := c } })) <$> pub (.coin i c) := if_neg (by omega)
theorem numbering_low (hj : j ≤ 1) (sid cms) : numbering C U j X sid cms m = numbering C U 0 X sid cms m := by simp [numbering, show ¬ 3 ≤ j by omega]
theorem coin_low (hj : j ≤ 1) (r) : acting test C U j z X i run (.coin r) m =
    let c := (m.secrets (i, r.cm)).coin; let m := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
    stopIf (m.Full C r.sid r.cms ∧ R ≤ m.count) false >>= fun _ => (c, ·) <$> numbering C U 0 X r.sid r.cms m := by
  simp [acting, show ¬ 2 ≤ j by omega, numbering_low hj]
theorem agreeing_low (hj : j ≤ 1) (r out l) : agreeing C U j X i r out l m =
    (·, m) <$> fetch C i r.cm (.agree r.salt (if out then i else l) (if out then l else i) (commonSum (m.secrets (i, r.cm)).key {i, l})) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals rfl
theorem open_low (hj : j ≤ 1) (r) : acting test C U j z X i run (.open r) m = acting test C U 0 z X i run (.open r) m := by
  simp [acting, fixing, hj, show ¬ 4 ≤ j by omega]
theorem session_low (hj : j ≤ 1) (kid y) : acting test C U j z X i run (.session kid y) m = acting test C U 0 z X i run (.session kid y) m := by
  simp only [acting, show j ≤ 5 by omega, if_true, asking_low hj, asking_low (Nat.zero_le 1), Nat.zero_le]
theorem draw_one {r : Run π Γ.ρ} {coins} (a : w.1.2 (.pub (.toss r.sid coins)) = some (r.a.1, r.salt)) (b : w.1.2 (.pub (.matrix r.a.1)) = some r.a.2) :
    ends (W test C n Qr z u X) (acting test C U 0 z X i run (.draw r coins) m) w = ends (W test C n Qr z u X) (acting test C U 1 z X i run (.draw r coins) m) w := by
  simp only [acting, le_refl, if_true, bind_assoc, pub, safe, ends_pub a, ends_pub b]
  simp [stopIf]
theorem store_one {r : Run π Γ.ρ} {lst kid v t} (a : w.1.2 (.pub (.list r.sid r.coms)) = some lst) (b : w.1.2 (.pub (.id ⟨r.sid, lst, r.salt, r.a.1, v, t⟩)) = some kid) :
    ends (W test C n Qr z u X) (acting test C U 0 z X i run (.store r lst kid v t) m) w =
      ends (W test C n Qr z u X) (acting test C U 1 z X i run (.store r lst kid v t) m) w := by
  simp only [acting, le_refl, if_true, bind_assoc, pub, safe, ends_pub a, ends_pub b]
  simp [stopIf, keyOf]

attribute [local irreducible] across forMembers each fetch Reach Quiet
theorem gives_pub (y) : Gives test C n Qr z u X ((·, m) <$> pub y) w fun r T => r.2 = m ∧ T (.pub y) = some r.1 := gives_read y fun _ _ h => ⟨rfl, h⟩
theorem gives_ask (c x) : Gives test C n Qr z u X (asking C 1 c x m) w fun r _ => Still m r.2 := by
  rw [asking_low le_rfl]; exact gives_map (.register ..) fun _ _ => rfl
theorem gives_toss : Gives test C n Qr z u X (acting test C U 1 z X i run .toss m) w fun r T =>
    ∃ c, r.2 = { m with secrets := update m.secrets (i, r.1) { coin := c } } ∧ T (.pub (.coin i c)) = some r.1 := by
  rw [toss_low le_rfl]
  exact gives_seq (.sample _) fun c _ => gives_read _ fun _ _ h => ⟨c, rfl, h⟩
theorem gives_coin (r : Run π Γ.ρ) : Gives test C n Qr z u X (acting test C U 1 z X i run (.coin r) m) w fun a _ => let c := (m.secrets (i, r.cm)).coin
    let m := { m with opened := update m.opened r.sid (update (m.opened r.sid) i (some (c, r))) }
    a.2 = m ∧ ¬ (m.Full C r.sid r.cms ∧ m.number r.sid = none) ∨ m.number r.sid = none ∧ ∃ (k : Fin R) (coins : Party Γ.ρ → Dig), (∀ l, ∀ y ∈ m.opened r.sid l, coins l = y.1) ∧
      a.2 = { m with count := m.count + 1, number := update m.number r.sid (some k), coins := update m.coins r.sid coins } := by
  rw [coin_low le_rfl]
  dsimp only
  unfold stopIf; split
  · exact (reach_stop (P := fun _ _ => False) _ _).seq fun _ _ => False.elim
  next h =>
  rw [pure_bind, numbering]; split
  · next g =>
    refine .map ((reach_peek w).seq fun T _ e => e.1 ▸ ?_)
    rw [if_neg (by omega)]
    exact .pure ⟨.refl _, .inr ⟨g.2.1, _, _, fun l y hy => by simp only [Option.mem_def.1 hy, Option.elim_some], rfl⟩⟩
  · next g => exact .map (.pure ⟨.refl _, .inl ⟨rfl, fun c => g ⟨c.1, c.2, not_le.1 fun d => h ⟨c.1, d⟩⟩⟩⟩)
theorem gives_draw (r : Run π Γ.ρ) (coins) : Gives test C n Qr z u X (acting test C U 0 z X i run (.draw r coins) m) w fun a _ =>
    ∃ d, a.2 = { m with secrets := update m.secrets (i, r.cm) { m.secrets (i, r.cm) with key := d } } := by
  simp only [acting, Nat.le_zero, one_ne_zero, if_false, Nat.zero_le, if_true, pure_bind, bind_pure_comp]
  refine gives_seq (.across fun V => ?_) fun p w₁ => gives_map (.across fun G => ?_) fun _ _ => ⟨_, rfl⟩
  exacts [.ite (.pure _) (.fetch i r.cm (.piece r.salt V)), .ite (.pure _) (.map (.fetch i r.cm (.noise r.salt G)))]
theorem gives_commit (r : Run π Γ.ρ) : Gives test C n Qr z u X (acting test C U 0 z X i run (.commit r) m) w fun a T =>
    ∃ op, a.2 = { m with secrets := update m.secrets (i, r.cm) { m.secrets (i, r.cm) with op } } ∧ T (.pub (.commit r.sid i op)) = some a.1 := by
  simp only [acting, Nat.le_zero, Nat.zero_le, if_true, show ¬ 4 ≤ 0 by omega, if_false]
  refine gives_seq (.sample _) fun _ _ => gives_seq (.members fun l => ?_) fun _ _ => gives_seq (.sample _) fun _ _ => gives_read (.commit r.sid i _) fun _ _ h => ?_
  exacts [.ite (.pure _) (.fetch i r.cm (.mask r.salt {i, l})), ⟨_, rfl, h⟩]
theorem gives_agreeing (r : Run π Γ.ρ) (out l) : Gives test C n Qr z u X (agreeing C U 1 X i r out l m) w fun a _ => a.2 = m := by
  rw [agreeing_low le_rfl]; exact gives_map (.fetch ..) fun _ _ => rfl
theorem gives_check (r : Run π Γ.ρ) (a) : Gives test C n Qr z u X (acting test C U 1 z X i run (.check r a) m) w fun a _ => a.2 = m :=
  .map ((quiet_reach (.serve (fun _ _ => by rw [agreeing_low le_rfl]; exact .map (.fetch ..)) _ _)).and
    (serve_still (I := (· = m)) (fun _ _ _ e => (gives_agreeing r false _).mono fun _ _ h => h.2.trans e) _ _ _ rfl))
theorem gives_open (r : Run π Γ.ρ) : Gives test C n Qr z u X (acting test C U 0 z X i run (.open r) m) w fun a _ => m.echo r.sid ≠ none ∧ a.2 = m ∨
    m.echo r.sid = none ∧ ∃ op, a.2 = { m with
      echo := update m.echo r.sid (some (r.coms, op))
      parts := update m.parts r.sid (some fun l => let s := m.secrets (l, (m.owner (r.sid, l)).getD 0); (s.op.1, s.op.2.1)) } := by
  simp only [acting, fixing, Nat.zero_le, if_true, show ¬ 4 ≤ 0 by omega, if_false]
  split
  · next e =>
    rw [bind_assoc]
    exact (reach_peek w).seq fun T _ g => g.1 ▸ .pure ⟨.refl _, .inr ⟨e, _, rfl⟩⟩
  · next e => exact .pure ⟨.refl _, .inl ⟨e, rfl⟩⟩
theorem gives_store (r : Run π Γ.ρ) (lst kid v t) : Gives test C n Qr z u X (acting test C U 0 z X i run (.store r lst kid v t) m) w fun a _ => Still m a.2 := by
  simp only [acting, Nat.le_zero, one_ne_zero, if_false, Nat.zero_le, if_true, pure_bind]
  refine gives_map (.each fun l => ?_) fun _ _ => ?_
  exacts [.fetch i r.cm (.pair kid {i, l}), rfl]
theorem gives_session (kid y) : Gives test C n Qr z u X (acting test C U 1 z X i run (.session kid y) m) w fun a _ => Still m a.2 := by
  simp only [acting, show 1 ≤ 5 by omega, if_true]
  cases m.stored i kid
  · exact .pure ⟨.refl _, rfl⟩
  refine .map (((quiet_reach (.serve (fun x _ => ?_) _ _)).and (serve_still (I := Still m) (fun x m' _ e => ?_) _ m _ rfl)).mono fun r _ h => ⟨h.1, by rw [h.2]; rfl⟩)
  · cases x
    · exact .map (.offer _)
    · dsimp only; rw [asking_low le_rfl]; exact .map (.register ..)
  · cases x
    · exact .map (Reach.any.mono fun _ _ _ => e)
    · exact (gives_ask _ _).mono fun _ _ h => by rw [h.2, e]; rfl

end Glaze.Game.Generated.Plants.Order
