import MoulinUnaided.Statement.WireKeys
import Common.Channels.Proof.Exchanged
import Common.Tools.Same
/-! # The adversary may run the public side of the ideal exchange itself -/
noncomputable section
namespace MoulinUnaided.WireKeys
open Classical Function Common Common.Channels Common.Threshold Suite Prog
theorem square {Q Q₁ Q₂ Q₃ α σ σ' τ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type}
    {g₁ : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {h₁ : (x : Q₁) → τ → Prog Q₃ R₃ (R₁ x × τ)} {g₂ : (x : Q) → τ → Prog Q₂ R₂ (R x × τ)}
    {h₂ : (x : Q₂) → σ' → Prog Q₃ R₃ (R₂ x × σ')} (abs : σ' → σ)
    (e : ∀ x s t, (g₁ x (abs s)).serve h₁ t = (fun r => ((r.1.1, abs r.2), r.1.2)) <$> (g₂ x t).serve h₂ s) (p : Prog Q R α) (s t) :
    (p.serve g₁ (abs s)).serve h₁ t = (fun r => ((r.1.1, abs r.2), r.1.2)) <$> (p.serve g₂ t).serve h₂ s := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
variable {τ : Types} [LinearOrder τ.Id] {O K₀ X α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {κ : Capsule K₀} {σ : Slots}
abbrev Wide (O : Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) := Opened (O ⊕ Public κ σ X) Γ
abbrev WideAns (RO : O → Type) (κ : Capsule K₀) (σ : Slots) (X : Type) (Γ : Suite ρ) : Wide O κ σ X Γ → Type :=
  OpenedAns (Two RO (Public.Ans κ σ Γ.K)) Γ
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
variable [AddCommGroup Γ.K] [Fintype K₀] [Inhabited K₀] (F₀ : K₀ → Half κ σ X → Γ.K) (w : (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀))
def pubOpen : (y : Wide O κ σ X Γ) → Origins κ σ X Γ.K → Prog (Opened O Γ) (OpenedAns RO Γ) (WideAns RO κ σ X Γ y × Origins κ σ X Γ.K)
  | .inl (.inl y), U => .ask (.inl y) fun r => .ret (r, U)
  | .inl (.inr y), U => publicSide F₀ w (.inr y) U
  | .inr y, U => .ask (.inr y) fun r => .ret (r, U)
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
theorem lift_serve (p : Prog (Opened O Γ) (OpenedAns RO Γ) β) (U) : (p.via lift).serve (pubOpen F₀ w) U = (·, U) <$> p := by
  rw [serve_via, ← (congrArg ((·, U) <$> ·) (via_self p) :), ← serve_still]
  exact congrArg (p.serve · U) (funext₂ fun y _ => by cases y <;> rfl)
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
/-- The public side makes no call. -/
theorem public_serve {Q Q' σ' : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ' → Prog Q' R' (R x × σ')) (y U s) :
    (publicSide (R := R) F₀ w (.inr y) U).serve h s = (·, s) <$> publicSide (R := R') F₀ w (.inr y) U := by
  cases y with
  | half j c x =>
    simp only [publicSide, byOrigin]
    cases Channels.slotOf (fun s => (w.2 s).1) j c none; exacts [rfl, lookup_serve ..]
  | _ => rfl
omit [Fintype K₀] [Inhabited K₀] in
theorem open_alone (M : Model P.onBoard) (C win) (A : Keyed P Γ κ σ X α) (U) : Prod.fst <$> (openKeyed M C win A).serve (pubOpen F₀ w) U =
    openGame M C win fun x => Prod.fst <$> (A x).serve (publicSide F₀ w) U := by
  have oraW_serve {β : Type} (p : Prog O RO β) (U) : (p.via oraW).serve (pubOpen F₀ w) U = (·, U) <$> p.via oraL := by
    rw [← via_lift, lift_serve]
  show Prod.fst <$> Prog.serve _ (((_ <$> P.setup.via oraW) >>= _) >>= _) _ = ((_ <$> P.setup.via oraL) >>= _) >>= _
  rw [bind_map_left, bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, serve_seq, oraW_serve, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  rw [serve_seq]
  dsimp only
  rw [serve_via, serve_via, serve_map, show (⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ : Config (WideS P Γ κ σ X)) =
    up ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (r.2.1 i, .init Γ), r.2.2, .init Γ, ()⟩ by simp only [up, upLog, List.map_map]; rfl,
    square (g₂ := publicSide F₀ w) (h₂ := fun x g => (carry x).serve (wired M).answer g) up]
  · rw [bind_map_left, bind_map_left, _root_.map_bind]
    refine congrArg (_ >>= ·) (funext fun u => ?_)
    show Prod.fst <$> Prog.serve _ ((win _ (plain (upLog u.2.log))).via oraW) _ = (win _ (plain u.2.log)).via oraL
    rw [oraW_serve, plain_up, Functor.map_map, id_map']
  · rintro (x | y) g U
    · show Prog.serve _ ((carry x).serve _ _) _ = _ <$> Prog.serve _ (_ <$> call x) _
      rw [move_up, serve_map, lift_serve, serve_map, serve_call, Functor.map_map, Functor.map_map]
    · rw [public_serve, Functor.map_map]
      exact (serve_map _ (call (R := WideAns RO κ σ X Γ) (.inl (.inr y))) (·, up g) U).trans (by rw [serve_call]; rfl)
def keyedHost {O : Type} {RO : O → Type} : (c : Opened O Γ) → (Γ.Handle → Option Γ.K) → Prog O RO (OpenedAns RO Γ c × (Γ.Handle → Option Γ.K))
  | .inl y, T => (·, T) <$> call y
  | .inr y, T => (fun r => (Γ.F r.1 (Γ.hashed y.2), r.2)) <$> lookup T y.1
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
theorem keyed_public (D : OpenGame O RO κ σ X Γ) (T U) : (D.serve keyedHost T).serve (publicSide F₀ w) U =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (D.serve (pubOpen F₀ w) U).serve keyedHost T := by
  refine square (g₁ := keyedHost) id ?_ D T U
  rintro ((y | y) | y) T U
  · rfl
  · rw [pubOpen, public_serve, Functor.map_map]
    exact (serve_map _ (call (R := Two RO (Public.Ans κ σ Γ.K)) (.inr y)) (·, T) U).trans (by rw [serve_call]; rfl)
  · simp only [keyedHost, pubOpen, Prog.serve, lookup, id]; split <;> rfl
omit [LinearOrder τ.Id] [Fintype K₀] [Inhabited K₀] in
theorem beside_law (E : Env O RO) (p : Prog (O ⊕ Public κ σ X) (Two RO (Public.Ans κ σ Γ.K)) Prop) : (besideKeys F₀ E).law p True =
    E.law (do Prod.fst <$> p.serve (publicSide F₀ (← sample drawAll)) fun _ => none) True := by
  rw [Env.law_true, Env.law_true]
  refine (mean_bind drawAll _ _).trans ?_
  simp only [mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_serve]
  rw [mean_comm]
  refine mean_congr _ fun w _ => (mean_map ..).trans (mean_congr _ fun e _ => ?_)
  have := lawWith_abs (h := under E.answer (publicSide F₀ w)) (h' := (besideKeys F₀ E).answer) (fun u => (w, u)) (fun y u => ?_) p (fun _ => none, e)
  · exact (congrArg (mean · _) this.symm).trans (mean_map ..)
  · rcases y with y | _ | _ | _ <;> simp only [under, publicSide, besideKeys, lawWith_map, lawWith_call, PMF.map_comp, lawWith_pure, PMF.pure_map] <;> rfl
theorem game_draw {τ : Types} {O γ : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C win) (d : PMF γ) (B : γ → Adversary S α) :
    (sample d >>= fun w => M.game C win (B w)).Same (M.game C win fun x => sample d >>= fun w => B w x) := by
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc]
  exact Prog.Same.sample_comm d S.setup _
theorem ideal_alone (M : Model P.onBoard) (E : Env O RO) (C win) (A : Keyed P Γ κ σ X α) {slot : Γ.Handle → Option (Fin σ.n)}
    (inj : ∀ h h', ∀ s ∈ slot h, ∀ s' ∈ slot h', min s (σ.back s) = min s' (σ.back s') → h = h') :
    E.Pr (idealKeys F₀ (exchanged slot (openKeyed M C win A))) = (wired M).adv E C win.onWire (alone F₀ A) := by
  have h {O : Type} {RO : O → Type} (D : Prog (Opened O Γ) (OpenedAns RO Γ) Prop) :
      (toPrf D).serve (underKeys Γ.F) (fun _ => none) = D.serve keyedHost fun _ => none := by
    rw [toPrf, serve_via]
    refine congrArg (fun h => D.serve h _) (funext fun y => funext fun T => ?_)
    cases y <;> exact bind_pure (m := Prog _ _) _
  rw [show (wired M).adv E C win.onWire (alone F₀ A) = _ from glueKeys M E C win _, Env.Pr, origin_keys F₀ E inj, beside_law, h, h]
  refine congrArg (fun l : PMF Prop => (l True).toReal) (Prog.Same.env_law ?_ E)
  have swap : (sample drawAll >>= fun w => openGame M C win fun x => Prod.fst <$> (A x).serve (publicSide F₀ w) fun _ => none).Same
      (openGame M C win (alone F₀ A)) := game_draw _ _ _ _ _
  refine .trans (.of_eq ?_) ((swap.serve _ _).map _)
  rw [serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine congrArg (_ >>= ·) (funext fun w => ?_)
  rw [serve_map, keyed_public, ← open_alone, serve_map]
  simp only [Functor.map_map]
omit [Fintype K₀] [Inhabited K₀] in
/-- The adversary that runs the public side makes the same moves. -/
theorem calls_alone {A : Keyed P Γ κ σ X α} {o o' m} (h : ∀ w, (A w).Calls o m) (e : ∀ x, o' x → o (.inl x)) (w) : (alone F₀ A w).Calls o' m := by
  refine .sample_bind fun k => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (h w) _).mono (one_mul m).le)
  rcases y with y | _ | _ | ⟨j, c, x⟩
  · refine ((Prog.Calls.call y).mono ?_).map
    cases a : o' y; exacts [Nat.zero_le _, by simp [e y a]]
  · trivial
  · trivial
  · simp only [publicSide, byOrigin, lookup]
    cases Channels.slotOf (fun s => (k.2 s).1) j c none; · trivial
    simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
end MoulinUnaided.WireKeys
