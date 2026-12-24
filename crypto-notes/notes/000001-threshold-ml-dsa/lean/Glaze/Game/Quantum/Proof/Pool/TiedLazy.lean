import Glaze.Game.Quantum.Proof.Pool.TiedKeep
/-! # Two kits that give the same values give one game -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (leaves_bind leaves_bind' leaves_map leaves_map' leaves_pure)
open Hybrid.Lay (Runs)
variable {Q' σ σ' : Type} {R' : Q' → Type}
theorem simulated_eq {I X C T Y : Type} {RX : X → Type} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T) (h : Host Q R σ)
    (F : Extract.Front RX α C T Y R β) (A : Attacker I X RX α) (i : I) (s : σ) : lawWith h (Extract.simulated mark (F.player A i) A.start) s =
      staged mark h ((A.tree i).serve F.host F.last F.start) ((Extract.empty A.start, ∅), s) := rfl
theorem leaves_all {E : α → Prop} {p : Prog Q R α} (e : ∀ a, E a) : Leaves E p := by
  induction p with
  | ret a => exact e a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem runs_of_leaves {E : α → Prop} {p : Prog Q R α} (hp : Leaves E p) : Runs (fun _ => True) E p := by
  induction p with
  | ret a => exact hp
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨trivial, fun r => ih r (hp r)⟩
/-- One program under two hosts of programs that keep equal states. -/
theorem sim_served {Q₁ ω : Type} {R₁ : Q₁ → Type} {h : Host Q R σ} {h' : Host Q' R' σ'} {k : (x : Q₁) → ω → Prog Q R (R₁ x × ω)}
    {k' : (x : Q₁) → ω → Prog Q' R' (R₁ x × ω)} {I : ω → σ → σ' → Prop}
    (step : ∀ x w s s', I w s s' → Hybrid.Lay.Sim h h' (k x w) s (k' x w) s' fun a s a' s' => a = a' ∧ I a.2 s s') (p : Prog Q₁ R₁ α) {w s s'} (i : I w s s') :
    Hybrid.Lay.Sim h h' (p.serve k w) s (p.serve k' w) s' fun a s a' s' => a = a' ∧ I a.2 s s' := by
  induction p generalizing w s s' with
  | ret a => exact .pure ⟨rfl, i⟩
  | draw l f ih => exact .draw l fun a _ => ih a i
  | ask x f ih => exact .seq (step x w s s' i) fun a s b t e => e.1 ▸ ih a.1 e.2
/-- One query, a known value, or one call below. -/
def Single (f : Work V Γ α) : Prop := (∃ c, ∃ e : Dig → α, f = .ask (.hash c) fun y => .ret (e y)) ∨ (∃ v, f = .ret v) ∨
  ∃ y, ∃ e : Ground V y → α, f = .ask (.other y) fun r => .ret (e r)
theorem single_ground (y) : Single (ground (V := V) (Γ := Γ) y) := .inr (.inr ⟨y, id, rfl⟩)
theorem single_mine (m) : Single (V := V) (Γ := Γ) (lifted (mine₂ m)) := single_ground (.inr (.inr m))
theorem single_commitment (s : Lists Γ) (h x salt) : Single (V := V) (lifted (s.commitment h x salt)) := by
  unfold Lists.commitment
  dsimp only
  generalize Option.filter _ _ = o
  rcases o with _ | y
  · exact .inl ⟨_, id, rfl⟩
  · simp only [Option.elim_some]; split_ifs
    exacts [.inr (.inl ⟨_, rfl⟩), .inl ⟨_, id, rfl⟩]
theorem single_read (s : Lists Γ) (z : Ora₂ Γ) : Single (V := V) (lifted (s.read z)) := by
  cases z <;> simp only [Lists.read] <;> first
    | exact single_commitment ..
    | (rcases s.written _ with _ | v
       · simp only [Option.elim_none]; split_ifs; exacts [single_mine (.inr _), single_mine (.inl (.inr _))]
       · exact .inr (.inl ⟨v, rfl⟩))
theorem single_session (z : Ora Γ) : Single (V := V) (Bureau.session z) := by
  cases z
  case mask => exact single_ground (.inr (.inr (.inl (.inl _))))
  all_goals exact single_ground (.inl (.inr _))
variable (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
/-- The routine of an oracle call, in each kit. -/
def routine : (x : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Z) → Lists Γ → Work V Γ (Two (Hashes₂ Γ) V x)
  | .inl (.inl y), _ => ground (.inl (.inl y)) | .inl (.inr (.inl z)), _ => Bureau.session z | .inl (.inr (.inr z)), s => lifted (s.read z)
  | .inr z, _ => ground (.inr (.inl z))
theorem single_routine (x) (s : Lists Γ) : Single (routine (V := V) x s) := by
  rcases x with (y | z | z) | z
  exacts [single_ground (.inl (.inl y)), single_session z, single_read s z, single_ground (.inr (.inl z))]
namespace Kit
variable (κ : Kit V Γ R)
theorem raise_ground (x) : κ.raise (ground x) = lift (κ.gr x) := via_call ..
theorem raise_map (f : α → β) (p : Work V Γ α) : κ.raise (f <$> p) = f <$> κ.raise p := via_map ..
theorem world_oracle (u : Setup Γ) (y) (s) : (κ.world C Qa Qs Qr u).host (.inl (.oracle y)) s = (·, s) <$> κ.raise (routine (.inl y) s.2.2.2.toLists) := by
  rcases y with y | z | z <;>
    simp only [world, calling, Hybrid.oracles, Hybrid.hash, Hybrid.mid, serve_map, serve_call, middle, through, upper, Hybrid.keyed, coinLayer, serve,
      Bureau.serve, routine, raise_map, Functor.map_map]
  · exact congrArg _ (κ.raise_ground _).symm
  all_goals rfl
theorem world_own (u : Setup Γ) (z) (s) : (κ.world C Qa Qs Qr u).host (.inr z) s = (·, s) <$> κ.raise (routine (.inr z) s.2.2.2.toLists) := by
  exact congrArg ((·, s) <$> ·) (κ.raise_ground (.inr (.inl z))).symm
theorem game_eq {σ : Type} (h : Host Q R σ) (𝒜 : Quantal (scheme₂ Γ) V) (u : Setup Γ) (s : σ) : lawWith h (κ.game C Qa Qs Qr 𝒜 u) s =
    staged mark₂ h ((𝒜.tree (handed C u)).serve (κ.world C Qa Qs Qr u).host (κ.world C Qa Qs Qr u).last (κ.world C Qa Qs Qr u).start)
      ((Extract.empty 𝒜.start, ∅), s) := simulated_eq mark₂ h (κ.world C Qa Qs Qr u) 𝒜 _ s
end Kit
/-- The two kits give equal values on tables that `P` relates. -/
structure Matched (κ : Kit V Γ R) (κ' : Kit V Γ R') (h : Host Q R σ) (h' : Host Q' R' σ') (P : Bureau Γ → σ → σ' → Prop) : Prop where
  gr : ∀ x s s', ∃ v, lawWith h (κ.gr x) s = .pure (v, s) ∧ lawWith h' (κ'.gr x) s' = .pure (v, s')
  even : ∀ b b' s s', b.Even b' → P b s s' → P b' s s'
  hid : ∀ z b s s', P b s s' → Hybrid.Lay.Sim h h' (κ.hid z b) s (κ'.hid z b) s' fun v s v' s' => v = v' ∧ P (b.padded z v) s s'
  msk : ∀ i l ct n b s s', i ≠ l → i ∉ C → l ∉ C → P b s s' →
    Hybrid.Lay.Sim h h' (κ.msk i l ct n b) s (κ'.msk i l ct n b) s' fun v s v' s' => v = v' ∧ P (b.masked i l ct n v) s s'
  slt : ∀ l b s s', P b s s' → Hybrid.Lay.Sim h h' (κ.slt l b) s (κ'.slt l b) s' fun v s v' s' => v = v' ∧ P (b.shown l v) s s'
  com : ∀ e e' l x b s s', P b s s' → Hybrid.Lay.Sim h h' (κ.com e l x b) s (κ'.com e' l x b) s' fun v s v' s' => v = v' ∧ P (b.fixed l x v) s s'
  lag : ∀ i id p x b s s', P b s s' → Hybrid.Lay.Sim h h' (κ.lag i id p x b) s (κ'.lag i id p x b) s' fun _ s _ s' => P b s s'
namespace Matched
variable {C} {κ : Kit V Γ R} {κ' : Kit V Γ R'} {h : Host Q R σ} {h' : Host Q' R' σ'} {P : Bureau Γ → σ → σ' → Prop} (m : Matched C κ κ' h h' P)
  (D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ)
omit m in
theorem sim_lift {p : Prog Q R α} {p' : Prog Q' R' β} {u : τ × σ} {u' : τ × σ'} {Post : α → σ → β → σ' → Prop} (e : u.1 = u'.1)
    (c : Hybrid.Lay.Sim h h' p u.2 p' u'.2 Post) : Hybrid.Lay.Sim (joint D h) (joint D h') (lift p) u (lift p') u' fun a u b u' => u.1 = u'.1 ∧ Post a u.2 b u'.2 :=
  .of_laws (law_lifted D h p u.1 u.2) (law_lifted D h' p' u'.1 u'.2) (Cp.map (Cp.mono c fun _ _ x => ⟨e, x⟩))
include m
theorem twin {f : Work V Γ α} (t : Single f) (s s') : Twin h s h' s' (κ.raise f) (κ'.raise f) := by
  rcases t with ⟨c, e, rfl⟩ | ⟨v, rfl⟩ | ⟨y, e, rfl⟩
  · exact .inl ⟨c, e, rfl, rfl⟩
  · exact .inr ⟨.ret v, .ret v, v, rfl, rfl, rfl, rfl⟩
  · obtain ⟨v, a, a'⟩ := m.gr y s s'
    exact Twin.map (.inr ⟨_, _, v, rfl, rfl, a, a'⟩) e
theorem sim_gr (x) {u : τ × σ} {u' : τ × σ'} (e : u.1 = u'.1) : Hybrid.Lay.Sim (joint D h) (joint D h') (lift (κ.gr x)) u (lift (κ'.gr x)) u'
    fun a w b w' => a = b ∧ w.1 = w'.1 ∧ w.2 = u.2 ∧ w'.2 = u'.2 := by
  obtain ⟨v, a, a'⟩ := m.gr x u.2 u'.2
  exact (sim_lift D (Post := fun a s b s' => a = b ∧ s = u.2 ∧ s' = u'.2) e (.of_laws a a' (Cp.pure ⟨rfl, rfl, rfl⟩))).mono
    fun _ _ _ _ x => ⟨x.2.1, x.1, x.2.2⟩
theorem raised {E : α → Prop} {p : Work V Γ α} (hp : Leaves E p) {u : τ × σ} {u' : τ × σ'} (e : u.1 = u'.1) :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.raise p) u (κ'.raise p) u' fun a w b w' => a = b ∧ E a ∧ w.1 = w'.1 ∧ w.2 = u.2 ∧ w'.2 = u'.2 := by
  refine Hybrid.Lay.Sim.via (Inv := fun (w : τ × σ) (w' : τ × σ') => w.1 = w'.1 ∧ w.2 = u.2 ∧ w'.2 = u'.2) (fun x w w' _ i => ?_) (runs_of_leaves hp) ⟨e, rfl, rfl⟩
  cases x with
  | hash c => exact .of_laws (lawWith_call ..) (lawWith_call ..) (by rw [joint, joint, ← i.1]; exact Cp.maps _ fun _ _ => ⟨rfl, rfl, i.2⟩)
  | extract t => exact .of_laws (lawWith_call ..) (lawWith_call ..) (by rw [joint, joint, ← i.1]; exact Cp.maps _ fun _ _ => ⟨rfl, rfl, i.2⟩)
  | other x => exact (m.sim_gr D x i.1).mono fun _ _ _ _ x => ⟨x.1, x.2.1, x.2.2.1.trans i.2.1, x.2.2.2.trans i.2.2⟩
/-- Equal stores, and related tables. -/
abbrev Level (P : Bureau Γ → σ → σ' → Prop) (b : Bureau Γ) (u : τ × σ) (u' : τ × σ') : Prop := u.1 = u'.1 ∧ P b u.2 u'.2
theorem evenly {b : Bureau Γ} {f : α → Bureau Γ} {p : Work V Γ α} (hp : Leaves (fun a => b.Even (f a)) p) {u : τ × σ} {u' : τ × σ'} (i : Level P b u u') :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.raise p) u (κ'.raise p) u' fun a w a' w' => a = a' ∧ Level P (f a) w w' :=
  (m.raised D hp i.1).mono fun _ _ _ _ x => ⟨x.1, x.2.2.1, by rw [x.2.2.2.1, x.2.2.2.2]; exact m.even _ _ _ _ x.2.1 i.2⟩
theorem pad {b : Bureau Γ} (i l z) {β : Type} (e : ∀ k, (z k : Ora₂ Γ).Ans = β) {u : τ × σ} {u' : τ × σ'} (v : Level P b u u') :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.pad C b i l z e) u (κ'.pad C b i l z e) u' fun a w a' w' => a = a' ∧ Level P a.2 w w' := by
  unfold Kit.pad
  refine .ite Iff.rfl (fun c => .map ((sim_lift D v.1 (m.hid _ b _ _ v.2)).mono fun _ _ _ _ x => ⟨by rw [x.2.1], x.1, x.2.2⟩)) fun c => ?_
  refine m.evenly D ?_ v
  rw [Bureau.pad, if_neg fun x => c x.2]; exact leaves_map fun _ => .refl b
theorem serve (e e' : Ext) (x) (b : Bureau Γ) (u : τ × σ) (u' : τ × σ') (v : Level P b u u') :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.serve C e x b) u (κ'.serve C e' x b) u' fun a w a' w' => a = a' ∧ Level P a.2 w w' := by
  rcases x with ⟨id, i, l, n⟩ | (z | z | ⟨i, l⟩ | ⟨i, l, ct, n⟩ | ⟨id, y, i, l⟩ | ⟨id, i, l, n⟩) | (z | ⟨l, x⟩ | l | _) | (z | _ | _) <;>
    simp only [Kit.serve]
  case inr.inl.mask =>
    refine .ite Iff.rfl (fun c => .map ((sim_lift D v.1 (m.msk _ _ _ _ b _ _ c.1 c.2.1 c.2.2 v.2)).mono
      fun _ _ _ _ x => ⟨by rw [x.2.1], x.1, x.2.2⟩)) fun c => m.evenly D ?_ v
    simp only [Bureau.serve]
    split_ifs with x y
    exacts [.refl b, absurd ⟨x, y.2⟩ c, leaves_map fun _ => .refl b]
  case inr.inr.inl.make => exact .map ((sim_lift D v.1 (m.com _ _ _ _ b _ _ v.2)).mono fun _ _ _ _ x => ⟨by rw [x.2.1], x.1, x.2.2⟩)
  case inr.inr.inl.show => exact .map ((sim_lift D v.1 (m.slt _ b _ _ v.2)).mono fun _ _ _ _ x => ⟨by rw [x.2.1], x.1, x.2.2⟩)
  case inr.inr.inl.ask => exact m.evenly D (leaves_map fun _ => by exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl⟩) v
  all_goals first
    | exact .ite Iff.rfl (fun _ => .pure ⟨rfl, v⟩) fun _ => m.pad D _ _ _ _ v
    | exact m.evenly D (leaves_map fun _ => .refl b) v
    | exact m.evenly D (leaves_pure (.refl b)) v
theorem through (e e' : Ext) (x) (s : Under Γ) (u : τ × σ) (u' : τ × σ') (v : Level P s.2.2 u u') :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.through C Qa Qr e x s) u (κ'.through C Qa Qr e' x s) u' fun a w a' w' => a = a' ∧ Level P a.2.2.2 w w' :=
  .map ((sim_served (m.serve D e e') _ v).mono fun _ _ _ _ x => ⟨by rw [x.1], x.2⟩)
theorem middle (x) (s : Under Γ) (u : τ × σ) (u' : τ × σ') (v : Level P s.2.2 u u') :
    Hybrid.Lay.Sim (joint D h) (joint D h') (κ.middle C Qa Qr x s) u (κ'.middle C Qa Qr x s) u' fun a w a' w' => a = a' ∧ Level P a.2.2.2 w w' := by
  rcases x with x | y
  · have t (e e' c) (b : Bureau Γ) (u u') (v : Level P b u u') := m.through Qa Qr D e e' x (s.1, c, b) u u' v
    cases x
    case ora₂ z => exact .map ((m.evenly D (f := fun _ => s.2.2) (leaves_all fun _ => .refl _) v).mono fun _ _ _ _ x => ⟨by rw [x.1], x.2⟩)
    case pool i tr id x =>
      simp only [Kit.middle]
      cases s.1.seats i id
      · exact .pure ⟨rfl, v⟩
      · cases x <;> simp only [Option.elim_some] <;> (try refine .ite Iff.rfl (fun _ => ?_) fun _ => .pure ⟨rfl, v⟩) <;> try exact .pure ⟨rfl, v⟩
        · refine .seq (m.evenly D (f := fun b => b) (s.2.2.even_hold ..) v) fun b w _ w' e => e.1 ▸
            .seq (m.evenly D (f := fun b => b) (b.even_hold ..) e.2) fun b w _ w' e => e.1 ▸ .seq (t _ _ _ _ _ _ e.2) fun r w _ w' e => e.1 ▸
            .map ((m.evenly D (f := fun b => b) (r.2.2.2.even_tosses ..) e.2).mono fun _ _ _ _ x => ⟨by rw [x.1], x.2⟩)
        · exact t _ _ _ _ _ _ v
        · exact .seq (t _ _ _ _ _ _ v) fun r w _ w' e => e.1 ▸
            .map ((m.evenly D (f := fun b => b) (r.2.2.2.even_checks ..) e.2).mono fun _ _ _ _ x => ⟨by rw [x.1], x.2⟩)
        · exact .seq (sim_lift D v.1 (m.lag _ _ _ _ _ _ _ v.2)) fun _ w _ w' e => t _ _ _ _ _ _ e
        · exact .seq (m.evenly D (f := fun b => b) (s.2.2.even_hold ..) v) fun b w _ w' e => e.1 ▸ t _ _ _ _ _ _ e.2
        · exact t _ _ _ _ _ _ v
    all_goals exact t _ _ _ _ _ _ v
  · exact .map ((m.sim_gr D _ v.1).mono fun _ _ _ _ x => ⟨by rw [x.1], x.2.1, by rw [x.2.2.1, x.2.2.2]; exact v.2⟩)
theorem game_le (𝒜 : Quantal (scheme₂ Γ) V) (u : Setup Γ) {q d n M} (cnt : 𝒜.Counts q d n M) {s s'}
    (st : (world (V := V) C Qa Qs Qr 6 u).start.2.2.2.bad ∨ P (world (V := V) C Qa Qs Qr 6 u).start.2.2.2 s s') :
    mean (lawWith h (κ.game C Qa Qs Qr 𝒜 u) s) (fun r => ind r.1) ≤ mean (lawWith h' (κ'.game C Qa Qs Qr 𝒜 u) s') fun r => ind r.1 := by
  rw [Kit.game_eq, Kit.game_eq]
  rcases st with st | st
  · exact ((mean_ind_eq_zero _ _).2 (staged_lost mark₂ (h := h) (κ.world_keeps C Qa Qs Qr u) (κ.world_fin C Qa Qs Qr u) (𝒜.tree (handed C u)) st
      ((Extract.empty 𝒜.start, ∅), s))).le.trans zero_le
  refine staged_le mark₂ (F := κ.world C Qa Qs Qr u) (F' := κ'.world C Qa Qs Qr u) (Rel := fun w s w' s' => w = w' ∧ P w.2.2.2 s s')
    (ψ := fun r => ind r.1) (fun x w s w' s' o i => ?_) (fun x w s w' s' d o i => ?_) (fun f w s w' s' d i => ?_)
    (κ.world_keeps C Qa Qs Qr u) (κ.world_fin C Qa Qs Qr u) _ (cnt.1.2 (handed C u)) ⟨rfl, st⟩ (Extract.empty 𝒜.start, ∅)
  · obtain ⟨rfl, -⟩ := i
    rcases x with (y | _ | _ | _) | z
    · exact ⟨_, _, m.twin (single_routine _ _) s s', κ.world_oracle .., κ'.world_oracle ..⟩
    all_goals first | exact ⟨_, _, m.twin (single_routine _ _) s s', κ.world_own .., κ'.world_own ..⟩ | cases o
  · obtain ⟨rfl, i⟩ := i
    rcases x with x | z
    · have := Hybrid.Lay.Sim.map (f := fun r => (r.1.1, r.1.2, r.2)) (g := fun r => (r.1.1, r.1.2, r.2))
        (Post := fun a w a' w' => a.2.2.2.2.bad ∨ a.1 = a'.1 ∧ w.1 = w'.1 ∧ a.2 = a'.2 ∧ P a.2.2.2.2 w.2 w'.2)
        ((sim_served (m.middle Qa Qr (store mark₂ 𝒜.S)) (calling C Qa Qs Qr u.key x w.1) (w := w.2) (s := (d, s)) (s' := (d, s')) ⟨rfl, i⟩).mono
          fun _ _ _ _ x => .inr ⟨by rw [x.1], x.2.1, by rw [x.1], x.2.2⟩)
      unfold Hybrid.Lay.Sim Cp at this
      exact this
    · exact (o rfl).elim
  · obtain ⟨rfl, i⟩ := i
    exact Cp.event (Hybrid.Lay.Sim.map (Post := fun a _ a' _ => a = a') ((sim_served (m.middle Qa Qr (store mark₂ 𝒜.S)) _ (w := w.2) (s := (d, s)) (s' := (d, s'))
      ⟨rfl, i⟩).mono fun _ _ _ _ x => by rw [x.1])) fun _ _ e => e ▸ id
end Matched
end Glaze.Game.Quantum.Pool
