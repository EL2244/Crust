import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Witness.Spec
import MoulinMajority.Sealed.Adaptive.Moves.Quantum.Proof.Relayed
import MoulinMajority.Sealed.Adaptive.Keys.Quantum.Witness.Met
/-! # Adversaries that never query a secret of the KEM -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
open Classical Common Common.Threshold Finset Moulin.Proof
open Quantum (Tree Regs)
open _root_.Adaptive.Tables (Box)
open MoulinMajority.Adaptive.OnBytes (RingCall)
open MoulinMajority.Adaptive.OnBytes.Superposed (Book box pairCells)
open MoulinMajority.Adaptive.OnBytes.Superposed.Witness (Only TreeOnly FallRing Outs Reported only_after only_right only_mapM only_each only_any lift_inl reads_zero advantage_le
  report_ok ends_map ends_via ends_aside ends_bind)
open MoulinMajority.Adaptive.Sealed.Keys.Superposed.Witness (Till till_of till_after tree_serve)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs} {ok : Q → Prop} {ok' : Q' → Prop} {W : Gear G} {T : Site} {K : MoulinMajority.Kem}

/-! ## The player never queries the box -/
theorem till_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop} (u : ∀ x s, ok x → Inv s → Till ok' (fun r => Inv r.2) (h x s)) {P : β → Prop} {p : Prog Q R β}
    (v : Till ok P p) {s : σ} (i : Inv s) : Till ok' (fun r => P r.1 ∧ Inv r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact ⟨v, i⟩
  | draw q c ih => exact fun b => ih b (v b) i
  | ask x c ih => exact (u x s v.1 i).bind fun r j => ih r.1 (v.2 _) j
theorem till_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {P : β → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} (h : Till (Sum.elim ok fun _ => True) P p) :
    Till (Sum.elim ok fun _ : Z₀ ⊕ Z => True) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
def CalmMove : Threshold.Move (layered W) → Prop | .step .. | .oracle (.inr (.half ..)) => False | _ => True
def CalmSvc : Svc G → Prop | .wish .. | .more (.half ..) => False | _ => True
theorem only_plain {p : Rings G β} {n} (u : Law.Plain Sum.isRight p n) : Only (Sum.elim FallRing fun _ => True) p := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact u.elim
  | ask y k ih => rcases y with y | z; exacts [absurd u.1 (by simp), ⟨trivial, fun r => ih r (u.2.2 r)⟩]
theorem world_calm {fin : α → Seats W → X Bool} : Adaptive.OnBytes.Superposed.Witness.Tame (worldBy W fin) CalmMove CalmSvc := by
  refine ⟨fun _ => trivial, fun x s u => lift_inl ?_, fun a s => Only.via (fun _ _ => ?_) (only_any _)⟩
  swap; · exact ⟨trivial, fun _ => trivial⟩
  rcases x with ((z | x) | x) | _ | i | ⟨c, j⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩
  · cases x <;> first | exact ⟨trivial, fun _ => trivial⟩ | exact u.elim
  · exact u.elim
  · simp only [moving']; split_ifs
    exacts [trivial, ⟨trivial, fun _ => trivial⟩]
  · simp only [moving']; split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial]
theorem ringing_calm : Adaptive.OnBytes.Superposed.Witness.Tame (ringing W) CalmSvc FallRing := by
  refine ⟨fun _ _ => trivial, fun x s u => ?_, fun _ _ => trivial⟩
  rcases x with z | x | x | z | j | i | _
  · exact ⟨trivial, fun _ => trivial⟩
  · exact (only_plain (single_ask s x)).map _
  · exact (only_plain (single_more s x fun k y e => by subst e; exact u)).map _
  · exact ⟨trivial, fun _ => trivial⟩
  · trivial
  · show Only _ (Rung.answer W (.fall i) s)
    simp only [Rung.answer]; split_ifs
    · trivial
    refine ⟨⟨_, rfl⟩, fun y => Only.bind (p := Moves.Vault.fell s.vault Rung.rd i) (Only.bind (only_mapM (fun _ => ?_) _) fun _ => trivial) fun _ => trivial⟩
    exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  · exact u.elim
theorem upper_calm {fin : α → Seats W → X Bool} (x) (s : (upper W fin).σ) (u : CalmMove x) (e : s.1 = []) :
    Till (Sum.elim FallRing fun _ => True) (fun r => r.2.1 = []) ((upper W fin).host x s) := by
  have t := (world_calm (fin := fin)).comp (ringing_calm (W := W))
  have inner (y) (s) (u : Sum.elim CalmMove (fun _ : Empty => True) y) (_ : True) : Till (Sum.elim FallRing fun _ => True) (fun _ => True)
      (((worldBy W fin).comp (ringing W)).inner Nothing y s) := by
    rcases y with x | z
    exacts [till_of (only_right (t.2.1 x s u)), z.elim]
  refine Till.bind (Till.serve inner (P := fun y : _ × (replayer W α).σ => y.2 = []) ?_ trivial) fun _ v => v
  obtain ⟨_, s⟩ := s
  obtain rfl : _ = [] := e
  rcases x with z | _ | i | _
  · exact ⟨u, fun _ => rfl⟩
  · exact u.elim
  · exact ⟨trivial, fun y => by cases y <;> exact rfl⟩
  · exact ⟨trivial, fun _ => rfl⟩
theorem upper_first {fin : α → Seats W → X Bool} (j) : Till (Sum.elim FallRing fun _ => True) (fun r => r.2.1 = []) ((upper W fin).first j) := fun _ => rfl
variable {fin : α → Seats (gear K G) → X Bool}
theorem till_spread {U : Above T K G α} {P : β → Prop} {p : Prog (RingCall G ⊕ U.Z) (Two RingCall.Reply U.V) β} (h : Till (Sum.elim FallRing fun _ => True) P p) :
    Till (Sum.elim FallRing fun _ => True) P (p.via (spread U)) := by
  induction p with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem player_idle (k : Adaptive.OnBytes.Kit G) (A : Foe T K G α) (n : ℕ) (calm : ∀ i, TreeOnly Calm (A.tree i)) (i) : TreeOnly Adaptive.OnBytes.Superposed.Witness.Idle ((player (above T fin) k A n).tree i) := by
  have inner (y) (s : (upper (gear K G) fin).σ) (u : Sum.elim CalmMove (fun _ : Making.Own G => True) y) (e : s.1 = []) : Till (Sum.elim FallRing fun _ => True) (fun r => r.2.1 = [])
      ((upper (gear K G) fin).inner (Own.Ans G) y s) := by
    rcases y with x | z
    exacts [till_right (upper_calm x s u e), ⟨trivial, fun _ => e⟩]
  have r (j) : TreeOnly (Sum.elim FallRing fun _ => True) ((ringed (above T fin) A n).tree j) := by
    refine TreeOnly.cut _ _ (till_after (P := fun y : _ × (above T fin).σ => y.2.2.1 = []) (till_spread (Till.bind (till_right (upper_first j)) fun y v => ?_)) fun y e =>
      tree_serve (Inv := fun s : (above T fin).σ => s.2.1 = []) (fun x s u e => ?_) (fun a s => (till_spread (till_of (only_right ?_))).only) (calm _) e) _
    · refine Till.bind (till_serve inner (till_of (p := (relay T K G α).first _) ?_) v) fun _ v => v.2
      exact Only.bind (only_each _ _ fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => Only.bind (only_each _ _ fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    · rcases x with z | _ | i | ⟨c, j⟩
      · rw [host_other z s u]; exact ⟨trivial, fun _ => e⟩
      · exact u.elim
      · exact till_spread (Till.bind (till_serve inner (till_of (p := (relay T K G α).host (.corrupt i) s.1) ⟨trivial, fun _ => trivial⟩) e) fun _ v => v.2)
      · exact till_spread (Till.bind (till_serve inner (till_of (p := (relay T K G α).host (.ideal c j) s.1) ⟨trivial, fun _ => trivial⟩) e) fun _ v => v.2)
    · exact only_right (((world_calm (fin := fin)).comp (ringing_calm (W := gear K G))).2.2 ..)
  refine TreeOnly.serve (h := Book.answer) (fin := fun a _ => pure a) (fun x b u => ?_) (fun _ _ => trivial) (r _) _
  rcases x with x | y
  · obtain ⟨j, rfl⟩ := u
    refine ⟨nofun, fun _ => Only.map _ (only_mapM (fun e => ?_) _)⟩
    split_ifs
    exacts [⟨nofun, fun _ => trivial⟩, trivial]
  · exact ⟨nofun, fun _ => trivial⟩

/-! ## The solvers accept on equal secrets alone -/
theorem outs_both {P P' : β → Prop} {t : Tree S Q R β} (h : Outs P t) (h' : Outs P' t) : Outs (fun a => P a ∧ P' a) t := by
  induction t with
  | ret a => exact ⟨h, h'⟩
  | draw q c ih => exact fun b => ih b (h b) (h' b)
  | ask x c ih => exact fun r => ih r (h r) (h' r)
  | act m op c ih => exact fun o => ih o (h o) (h' o)
  | layer l f c ih => exact ih h h'
theorem outs_imp {P P' : β → Prop} {t : Tree S Q R β} (h : Outs P t) (u : ∀ a, P a → P' a) : Outs P' t := by
  induction t with
  | ret a => exact u a h
  | draw q c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun r => ih r (h r)
  | act m op c ih => exact fun o => ih o (h o)
  | layer l f c ih => exact ih h
theorem outs_then {P : γ → Prop} {P' : β → Prop} {p : Prog Q R β} {t : β → Tree S Q R γ} (u : Leaves P' p) (h : ∀ b, P' b → Outs P (t b)) : Outs P (Quantum.after p t) := by
  induction p with
  | ret a => exact h a u
  | draw q c ih => exact fun b => ih b (u b)
  | ask x c ih => exact fun r => ih r (u r)
theorem report_keeps {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → Prop} (u : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (cl hit stop w) (t : Tree S Q R β) {s : σ} (i : Inv s) :
    Outs (fun r => ∀ y ∈ r, Inv y.2) (Quantum.Weak.wreport h cl hit stop w t s) := by
  induction t generalizing s with
  | ret a => exact nofun
  | draw q c ih => exact fun b => ih b i
  | ask x c ih =>
    simp only [Quantum.Weak.wreport]
    split_ifs
    · rintro _ ⟨⟩; exact i
    · exact nofun
    · exact nofun
    · exact outs_then (u x s i) fun r j => ih r.1 j
  | act m op c ih => exact fun o => ih o i
  | layer l f c ih =>
    intro o
    fin_cases o
    · exact ih i
    · rintro o _ ⟨⟩; exact i
theorem law_const {h : (x : Q) → σ → PMF (R x × σ)} {c : β} {p : Prog Q R β} (u : Leaves (· = c) p) (s) : (lawWith h p s).map Prod.fst = .pure c := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map ..).trans (congrArg _ u)
  | draw q k ih => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun b => ih b (u b) s)).trans (PMF.bind_const ..))
  | ask x k ih => exact (PMF.map_bind ..).trans ((congrArg _ (funext fun r : R x × σ => ih r.1 (u _) r.2)).trans (PMF.bind_const ..))
section
variable {Y Z : Type} {V : Z → Type} [Fintype Y] [Nonempty Y] {M : Box Y} (C : M.Cells) (pt) (E : Env Z V) {P : M.Player V β} {φ : M.Cn ≃ Y}
/-- A secret of the cell equals another one, where the cell holds the secrets u and the other places the images of their coins. -/
def Equal (φ : M.Cn ≃ Y) (g : C.Γ) (u : C.In g → Y) (z : M.Coins) : Prop := ∃ e, C.cell e = g ∧ ∃ e' ≠ e, C.patch g u (fun e => φ (z.2 e)) e' = C.patch g u (fun e => φ (z.2 e)) e
theorem solver_leaves (own : ∀ y m, (M.enc y m).2 = φ m) (h : ∀ i, TreeOnly Adaptive.OnBytes.Superposed.Witness.Idle (P.tree i)) (g cl w i) :
    ∃ F, (∀ z, Leaves (· = Equal C φ g i.2.2 z) (F z)) ∧ (C.wins g <$> aside (fun _ => unif M.Y) ((C.solver pt P g cl w).shadow i)) = .draw (unif M.Coins) F := by
  refine ⟨_, fun z => ?_, rfl⟩
  have key : (C.plant g i z).key = C.patch g i.2.2 fun e => φ (z.2 e) := congrArg (C.patch g i.2.2) (funext fun e => own ..)
  have e : C.Clashes g (C.plant g i z) = Equal C φ g i.2.2 z := by rw [Box.Cells.Clashes, key]; rfl
  refine ends_map (P := fun r => C.wins g r = Equal C φ g i.2.2 z) (fun _ u => u) (ends_aside _ (Outs.shadow ?_ _))
  dsimp only
  split_ifs with c
  · exact propext ⟨fun _ => e ▸ c, fun _ => .inl c⟩
  · refine outs_imp (outs_both (report_ok _ _ _ _ _ (h _) _) (report_keeps (Inv := fun s : M.State => s.key = (C.plant g i z).key) (fun x s u => ?_) _ _ _ _ _ rfl)) ?_
    · rcases x with _ | _ | _ | _ | _ <;> simp only [Box.host]
      · split_ifs; exacts [fun _ => u, u]
      · cases Box.pickOne _
        swap; · exact u
        dsimp only [Option.elim]; split_ifs; exacts [fun _ => u, u]
      exacts [u, u, fun _ => u]
    · rintro (_ | ⟨Y, s⟩) ⟨u, v⟩ <;> refine propext ⟨?_, fun v => (c (e ▸ v)).elim⟩
      · exact False.elim
      rintro (w | ⟨x, m, e', -, w⟩)
      · exact (c (by rw [Box.Cells.Clashes] at w ⊢; rwa [← v _ rfl])).elim
      · cases x with
        | hash p x => exact (u _ rfl _ m p x rfl).elim
        | _ => exact w.elim
  · exact propext ⟨False.elim, fun v => c (e ▸ v)⟩
theorem accepts_same (own : ∀ y m, (M.enc y m).2 = φ m) (h : ∀ i, TreeOnly Adaptive.OnBytes.Superposed.Witness.Idle (P.tree i)) (g cl w) : C.advantage pt E P g cl w = 0 := by
  have one (real : Bool) : C.accepts pt E P g cl w real = (((unif (C.In g → Y)).bind fun u => (unif M.Coins).bind fun z => PMF.pure (Equal C φ g u z)) True).toReal := by
    refine congrArg (fun p : PMF Prop => (p True).toReal) ((congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..))
    refine (PMF.map_bind ..).trans ((congrArg _ (funext fun sd => ?_)).trans (PMF.bind_const ..))
    refine (PMF.map_bind ..).trans ((congrArg _ (funext fun cn => (PMF.map_bind ..).trans (congrArg _ (funext fun u =>
      show _ = (unif M.Coins).bind fun z => PMF.pure (Equal C φ g (if real then fun i => φ (cn i) else u) z) from ?_)))).trans ?_)
    · obtain ⟨F, l, e⟩ := solver_leaves C pt own h g cl w ((M.gen sd).1, fun i => (M.enc (M.gen sd).1 (cn i)).1, fun i => if real then (M.enc (M.gen sd).1 (cn i)).2 else u i)
      dsimp only
      rw [e]
      refine (PMF.map_bind ..).trans (congrArg _ (funext fun z => law_const (ends_via _ ?_) s))
      have : (fun i => if real then (M.enc (M.gen sd).1 (cn i)).2 else u i) = if real then fun i => φ (cn i) else u := by cases real; exacts [rfl, funext fun i => own ..]
      exact this ▸ l z
    · cases real
      · simp only [Bool.false_eq_true, if_false, PMF.bind_const]
        exact congrArg (PMF.bind · _) (Adaptive.OnBytes.Superposed.unif_eq ..)
      simp only [if_true, PMF.bind_const]
      rw [← Common.unif_map_equiv (Equiv.piCongrRight fun _ : C.In g => φ), PMF.bind_map]
      exact congrArg (PMF.bind · _) (Adaptive.OnBytes.Superposed.unif_eq ..)
  rw [Box.Cells.advantage, one, one, sub_self]
end
theorem walks : Walks := fun G α T K fin k A q n J s s0 => by
  have card : (Fintype.card (pairCells k).Γ : ℝ) = #k.pairs := by simp
  constructor
  · have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side (above T fin)) (player (above T fin) k A n) g cl w ≤ #k.pairs :=
      (sum_le_sum fun g _ => advantage_le _ _ _ g cl w).trans (by simp)
    have r (pt w) := card ▸ _root_.Adaptive.Tables.Witness.Named.reads_free (pairCells k) pt (side (above T fin)) (player (above T fin) k A n) q n w
    exact ⟨⟨s0, Nat.cast_nonneg _, Nat.cast_nonneg _⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
  · intro own calm
    have i := player_idle (fin := fin) k A n calm
    have a (pt cl w) : ∑ g, (pairCells k).advantage pt (side (above T fin)) (player (above T fin) k A n) g cl w ≤ 0 := by
      simp only [accepts_same (pairCells k) (φ := Equiv.refl _) _ _ own i, sum_const_zero, le_refl]
    have r (pt w) : (pairCells k).Reads pt (side (above T fin)) (player (above T fin) k A n) q n w 0 := by
      simp only [_root_.Adaptive.Tables.Box.Cells.Reads, reads_zero _ _ _ i, sub_self, abs_zero, sum_const_zero, le_refl, and_self]
    exact ⟨⟨s0, le_rfl, le_rfl⟩, ⟨fun _ _ => a .., a ..⟩, ⟨fun _ _ => a .., a ..⟩, a .., ⟨fun _ _ => ⟨r .., r ..⟩, r .., r ..⟩, r ..⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Superposed.Witness
