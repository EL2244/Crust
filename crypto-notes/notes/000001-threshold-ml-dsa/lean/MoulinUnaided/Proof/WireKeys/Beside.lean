import MoulinUnaided.Statement.Exchanges
import MoulinUnaided.Proof.WireKeys.Alone
/-! # The adversary may answer its own asks -/
noncomputable section
namespace MoulinUnaided.Exchanges
open Classical Function Common Common.Channels Common.Threshold Suite Prog
open WireKeys (square)
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots}
abbrev Wide (O : Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := Opened (O ⊕ Asks κ σ X Γ) Γ
abbrev WideAns (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) : Wide O κ σ X Γ → Type :=
  OpenedAns (Two RO (Asks.Ans κ σ X Γ)) Γ
abbrev oraW : (x : O) → Prog (Wide O κ σ X Γ) (WideAns RO κ σ X Γ) (RO x) := fun x => .ask (.inl (.inl x)) .ret
abbrev WideS (P : Protocol τ O RO ρ) (Γ : Suite ρ) (κ : Capsule K₀) (σ : Slots) (X : Type) := P.onWire Γ (oraW (κ := κ) (σ := σ) (X := X)) openSrc
def lift : (y : Opened O Γ) → Prog (Wide O κ σ X Γ) (WideAns RO κ σ X Γ) (OpenedAns RO Γ y)
  | .inl y => .ask (.inl (.inl y)) .ret
  | .inr y => .ask (.inr y) .ret
def upEv : Event (OpenS P Γ) → Event (WideS P Γ κ σ X) | .step i n x o t => .step i n x o t | .corrupt i => .corrupt i
def upLog (w : Log (OpenS P Γ)) : Log (WideS P Γ κ σ X) := ⟨w.pub, w.events.map upEv⟩
def up (g : Config (OpenS P Γ)) : Config (WideS P Γ κ σ X) := ⟨upLog g.log, g.state, g.shared⟩
theorem plain_up (w : Log (OpenS P Γ)) : plain (upLog (κ := κ) (σ := σ) (X := X) w) = plain w := by
  simp only [plain, upLog, List.map_map]
  congr 2; funext e; cases e <;> rfl
theorem corrupt_up (w : Log (OpenS P Γ)) : (upLog (κ := κ) (σ := σ) (X := X) w).Corrupt = w.Corrupt := by
  funext i
  simp only [Log.Corrupt, upLog, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_up (w : Log (OpenS P Γ)) (i n t) : (upLog (κ := κ) (σ := σ) (X := X) w).Started i n t ↔ w.Started i n t := by
  simp only [Log.Started, upLog, List.mem_map]
  exact ⟨fun ⟨o, m, e, h, c⟩ => by cases e <;> cases c; exact ⟨_, _, h⟩, fun ⟨o, m, h⟩ => ⟨o, m, _, h, rfl⟩⟩
omit [LinearOrder τ.Id] in
theorem via_lift (p : Prog O RO β) : (p.via oraL).via (lift (Γ := Γ) (κ := κ) (σ := σ) (X := X)) = p.via oraW := by rw [via_via]; rfl
theorem ideal_up (bad c y z) : (WideS P Γ κ σ X).ideal bad c y z = ((OpenS P Γ).ideal bad c y z).via lift := by
  rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · simp only [via_map, via_lift]
  · cases c with
    | none => rfl
    | some i => simp only [Suite.serve]; split_ifs <;> rfl
  · simp only [Suite.serve, lookup]; split <;> rfl
  · rfl
def widen : (y : Opened O Γ ⊕ P.Ask ⊕ Γ.Prim) → P.Wired Γ (RO' := WideAns RO κ σ X Γ) (Two (OpenedAns RO Γ) (Two P.Ans (Prim.Ans Γ)) y)
  | .inl y => (lift y).via fun x => .ask (.inl x) .ret
  | .inr y => .ask (.inr y) .ret
theorem step_up (i n x c s) : (WideS P Γ κ σ X).step i n x c s = ((OpenS P Γ).step i n x c s).via widen := by
  have code {β : Type} (p : Γ.Code β) : (P.code Γ (RO' := OpenedAns RO Γ) p).via (widen (κ := κ) (σ := σ) (X := X)) = P.code Γ p := by
    rw [Protocol.code, via_via]; rfl
  have e (ok e) : (fun y t => (P.inStep Γ oraL ok e y t).via (widen (κ := κ) (σ := σ) (X := X))) = P.inStep Γ oraW ok e := by
    funext y t; rcases y with (y | y) | y <;> rfl
  simp only [via_bind, code, via_serve, e, via_pure]
theorem link_up (bad i) (p : P.Wired Γ (RO' := OpenedAns RO Γ) β) (z) :
    (p.via widen).serve ((WideS P Γ κ σ X).link bad i) z = (p.serve ((OpenS P Γ).link bad i) z).via lift := by
  rw [serve_via, via_serve]
  refine congrArg (p.serve · z) (funext₂ fun y z => ?_)
  rcases y with (y | y) | y
  exacts [rfl, rfl, (bind_pure (m := Prog _ _) _).trans (ideal_up ..)]
theorem move_up (M : Model P.onBoard) (x : Move (Real P Γ)) (g : Config (OpenS P Γ)) :
    (carry x).serve (wired (ora := oraW (κ := κ) (σ := σ) (X := X)) (src := openSrc) M).answer (up g) =
      (fun r => (r.1, up r.2)) <$> ((carry x).serve (wired M).answer g).via lift := by
  rcases x with x | ⟨i, n, x⟩ | i | ⟨c, x⟩
  · rfl
  · rw [carry_step, carry_step, Model.answer, Model.answer]
    by_cases h : ¬ g.log.Corrupt i ∧ (wired M).allows g.log i n x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i n t)
    · rw [if_pos h, if_pos (by simpa only [wired, up, plain_up, corrupt_up, started_up] using h), via_bind, via_sample, _root_.map_bind]
      refine congrArg (sample P.coins >>= ·) (funext fun c => ?_)
      rw [step_up, link_up, via_bind, _root_.map_bind]
      simp only [up, corrupt_up]; rfl
    · rw [if_neg h, if_neg (by simpa only [wired, up, plain_up, corrupt_up, started_up] using h)]; rfl
  · rfl
  · rw [carry_ideal, carry_ideal, Model.answer, Model.answer]
    by_cases h : ∀ i ∈ c, g.log.Corrupt i
    · rw [if_pos h, if_pos (by simpa only [up, corrupt_up] using h), ideal_up, via_map, Functor.map_map]
      simp only [up, corrupt_up]
    · rw [if_neg h, if_neg (by simpa only [up, corrupt_up] using h)]; rfl
variable [AddCommGroup Γ.K] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ (Context κ X Γ) → Γ.K) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
def pubOpen : (y : Wide O κ σ X Γ) → Origins κ σ (Context κ X Γ) Γ.K → Prog (Opened O Γ) (OpenedAns RO Γ) (WideAns RO κ σ X Γ y × Origins κ σ (Context κ X Γ) Γ.K)
  | .inl (.inl y), U => .ask (.inl y) fun r => .ret (r, U)
  | .inl (.inr y), U => publicSide F₀ w y U
  | .inr y, U => .ask (.inr y) fun r => .ret (r, U)
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
theorem lift_serve (p : Prog (Opened O Γ) (OpenedAns RO Γ) β) (U) : (p.via lift).serve (pubOpen F₀ w) U = (·, U) <$> p := by
  rw [serve_via, ← (congrArg ((·, U) <$> ·) (via_self p) :), ← serve_still]
  exact congrArg (p.serve · U) (funext₂ fun y _ => by cases y <;> rfl)
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
/-- The public side makes no call. -/
theorem public_serve {Q Q' σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ' → Prog Q' R' (R x × σ')) (y U s) :
    (publicSide (R := R) F₀ w y U).serve h s = (·, s) <$> publicSide (R := R') F₀ w y U := by
  rcases y with (_ | _ | ⟨j, c, x⟩) | _
  any_goals rfl
  simp only [publicSide, byOrigin]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [rfl, lookup_serve ..]
omit [Fintype K₀] [Inhabited K₀] in
theorem open_alone (M : Model P.onBoard) (C win) (A : Starting P Γ κ σ X α) (U) : Prod.fst <$> (leftOpen M C win A).serve (pubOpen F₀ w) U =
    openGame M C win fun x => Prod.fst <$> (A x).serve (passing F₀ w) U := by
  have oraW_serve {β : Type} (p : Prog O RO β) (U) : (p.via oraW).serve (pubOpen F₀ w) U = (·, U) <$> p.via oraL := by
    rw [← via_lift, lift_serve]
  show Prod.fst <$> Prog.serve _ (((_ <$> P.setup.via oraW) >>= _) >>= _) _ = ((_ <$> P.setup.via oraL) >>= _) >>= _
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, oraW_serve, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rw [serve_seq]
  dsimp only
  rw [serve_via, serve_via, serve_map, show (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ : Config (WideS P Γ κ σ X)) =
    up ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ by simp only [up, upLog, List.map_map]; rfl,
    square (g₂ := passing F₀ w) (h₂ := fun x g => (carry x).serve (wired M).answer g) up]
  · rw [bind_map_left, bind_map_left, _root_.map_bind]
    refine congrArg (_ >>= ·) (funext fun u => ?_)
    show Prod.fst <$> Prog.serve _ ((win _ (plain (upLog u.2.log))).via oraW) _ = (win _ (plain u.2.log)).via oraL
    rw [oraW_serve, plain_up, Functor.map_map, id_map']
  · rintro (x | y) g U
    · show Prog.serve _ ((carry x).serve _ _) _ = _ <$> Prog.serve _ (_ <$> call x) _
      rw [move_up, serve_map, lift_serve, serve_map, serve_call, Functor.map_map, Functor.map_map]
    · rw [passing, public_serve, Functor.map_map]
      exact (serve_map _ (call (R := WideAns RO κ σ X Γ) (.inl (.inr y))) (·, up g) U).trans (by rw [serve_call]; rfl)
end MoulinUnaided.Exchanges
