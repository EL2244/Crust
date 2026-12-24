import MoulinUnaided.Carries.Proof.Active.CutPath
import MoulinUnaided.Carries.Proof.Active.Ties
import MoulinUnaided.Carries.Proof.Played.ValuesCounts
import MoulinUnaided.Carries.Proof.Played.Whole
import MoulinUnaided.Carries.Witness.ActiveStops
import MoulinUnaided.Proof.Active.StopsPath
/-! # On the true ciphertext the key generation passes -/
set_option maxRecDepth 8000
noncomputable section

namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools openedC closedC liftedC)
open OneKey.Played
open EngineWire.Played (nonces sessionC seatedC)
open EngineWire.Apart.Witness (Noted watch walk_wentC)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots} {s : EngineWire.Name G₃} {i : Fin 3}
attribute [local irreducible] layout handed Engine.crs EngineWire.matrix Common.each sessionC

variable (κ σ X s i) in
def watchingC (y : Move (Real (closedC caps T limits 4) T.suite)) (w : Noted G₃) : MovesC T (y.Reply × Noted G₃) :=
  .ask y fun r => .ret (r, notedC (κ := κ) (σ := σ) (X := X) s i (.inl y) r w)
theorem can_watchC {ω : Streams T} {p : EngineWire.Played.Player (rest caps trio {2} 256).face T.engine α} {w c P}
    (h : CanC ω ((p.serve (watch i s) w).via inEngineC) c P) : CanC ω ((p.via inEngineC).serve (watchingC X κ σ s i) w) c P := by
  induction p generalizing w c with
  | ret => exact h
  | draw d k ih =>
    obtain ⟨a, c', m, q⟩ := h
    cases m with | draw b hb m => obtain ⟨a, c', m, q⟩ := ih b ⟨a, c', m, q⟩; exact ⟨a, c', .draw b hb m, q⟩
  | ask x k ih =>
    obtain ⟨a, c', m, q⟩ := h
    replace m : Walk _ ((inEngineC x >>= fun r => ((k r).serve (watch i s) (w.note i s x r)).via inEngineC).serve hostC c) () (a, c') () := m
    rw [inEngineC, LawfulMonad.bind_assoc, serve_seq, resourceC, serve_call] at m
    obtain ⟨⟨o, c₁⟩, _, m₁, m₂⟩ := m.split
    suffices CanC ω ((o.join.elim (sample (idle x)) pure >>= fun r => (k r).via inEngineC).serve (watchingC X κ σ s i) (o.join.elim w (w.note i s x))) c₁ P by
      obtain ⟨a, c', m, q⟩ := this
      refine ⟨a, c', ?_, q⟩
      show Walk _ (((inEngineC x >>= fun r => (k r).via inEngineC).serve (watchingC X κ σ s i) w).serve hostC c) () (a, c') ()
      rw [inEngineC, LawfulMonad.bind_assoc]
      exact m₁.bind m
    dsimp only at m₂
    rcases e : o.join with _ | r <;> rw [e] at m₂
    swap; · exact ih r ⟨a, c', m₂, q⟩
    cases m₂ with | draw b hb m₂ =>
      have : w.note i s x b = w := by
        rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | rfl | (cases (PMF.mem_support_pure_iff ..).1 hb; rfl)
      obtain ⟨a, c', m, q⟩ := ih b (w := w.note i s x b) ⟨a, c', m₂, q⟩
      rw [this] at m
      exact ⟨a, c', .draw b hb m, q⟩
theorem generatesC (g fl) : CanC ⟨table, g, (· = first), fl, fun _ => False⟩ ((·.2.went) <$> (generatingC T).serve
    (watchingC X κ σ (made, nonces made 0) 0) .init) (startC T (Moulin.Proof.Wit.pathString (box trio {2} 256))) fun a _ => a := by
  have V := OneKey.Played.valuesC
  generalize Moulin.Proof.Wit.pathString (box trio {2} 256) = str at V ⊢
  obtain ⟨Idle, i₀, plays⟩ := seatedC G₃ (rest caps trio {2} 256).face T.engine T.wider (rules 4) limits str
  have old_eq : made.old ∪ made.new = Finset.univ := (Finset.union_self _).trans on_eq
  have head : (Engine.honest made.old).head? = some 0 := by
    rw [show made.old = Finset.univ from on_eq, Engine.honest, bad_eq, show Finset.univ \ ({2} : Finset (Fin 3)) = {0, 1} by decide,
      Finset.sort_insert _ (by decide) (by decide)]; rfl
  obtain ⟨a, out, e, w, d, _, seat, -, -, -, hold, -, -, -, walk⟩ := plays g (· = first) .init ∅ 0 made 14 _ (setup_ok trio_ok) made_ok i₀ id
    (fun _ => ⟨by decide, by decide⟩) (show 0 + _ ≤ 4 by rw [old_eq, bad_eq]; decide) rfl (rules_ok 4 _ made_ok) (Joined.Witness.programs made_ok).1
    (fun i hi j hj l => by obtain ⟨rfl, rfl⟩ := both_pair hi hj l; rfl) V.1
  obtain ⟨v, went, walk⟩ := walk_wentC T.wider _ limits str head (seat 0 head) rfl (walk (fun _ => ⟨0, keyOf 0 0, 0, 0⟩) () [])
  have nm : Prep.empty.name caps (· ∈ ({2} : Finset ℕ)) 0 gen N₀ = { Prep.empty with named := update Prep.empty.named 0 (some (gen, N₀)), count := (1, 0, 0) } :=
    if_pos ⟨rfl, fit, by decide⟩
  rw [generatingC, serve_seq, _root_.map_bind]
  refine CanC.then (p := resourceC (.inl .crs) >>= fun r => pure (r, Noted.init)) (P := fun r c => r = (some str, .init) ∧ c = startC T str)
    ((can_resourceC (r := str) (z' := (startC T str).shared) (.ret _ _)).then fun _ _ q => .pure ⟨by rw [q.1], q.2⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  dsimp only
  rw [serve_seq, _root_.map_bind]
  exact (can_watchC (can_sessionC (ok := (· = first)) (fun _ => id) walk (c := startC T str) rfl
    (by rw [hold.1]; erw [task_made]; exact ⟨rfl, by rw [nm]; simp⟩) (PMF.support_nonempty _).some_mem)).then fun _ _ q => .pure (by rw [q.1]; exact went)
theorem goesC (hF : EngineWire.ForgetsC) (hR : Readers) : GoesC := by
  intro T K₀ X κ σ _ _ _ party F₀ Ψ a b ha hb hf
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  let p : MovesC T Prop := (·.2.went) <$> (generatingC T).serve (watchingC X κ σ (made, nonces made 0) 0) .init
  refine Crossed.chance_pos' (π := plan T) (o := table) (s := s) (a := a) (b := b) F₀ Ψ.prf (fun z => by cases z <;> exact mem_unif _) ha hb
    (fun q => by rw [q, hb] at ha; cases ha) (Crossed.right_of a b hf) fun ct G => ⟨2, ?_⟩
  have w := game_walkC (win := (OneKey.loggedC fun a _ => pure a).onWire) origin0
    ((generatesC (T := T) (X := X) (κ := κ) (σ := σ) (fun y => (G false (.inl y.2)).1) fun y => (G false (.inr (T.suite.hashed y.2))).2).mono fun _ _ => Goes.true)
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forgetC (Q := caps) (T := T) (L := limits) (n := 4) (win := loggedC saidC) (win' := OneKey.loggedC fun a _ => pure a) hF hR
    (fun _ _ => rfl) g fun _ => p
  replace w := only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) no_extra
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, true), b, σ.host a, c)) fun _ =>
      .ask (.inr ((s, false), a, σ.host b, c')) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (boardC caps T limits 4) {2} (loggedC saidC) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => p.via upC) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
  · refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun _ => ?_))))
    show Prog.via _ (_ <$> Prog.serve _ (Prog.via _ _) _) = (p.via _).via _
    simp only [p, via_map, via_serve, serve_via]
    refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x _ => ?_)
    rcases x with _ | _ | _ | _ <;> rfl
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact .ask (ct a) 0 (.call ⟨rfl, rfl⟩) (.ask (ct b) 0 (.call ⟨rfl, rfl⟩) (.ask () 1 (.call (.inl ⟨rfl, rfl, rfl⟩))
      (.ask () 2 (.call (.inr ⟨rfl, rfl, rfl⟩)) (.ret _ _))))
  suffices ∃ u, Walk _ _ 2 True u ∧ u = 2 by obtain ⟨_, m, rfl⟩ := this; exact m
  refine w.sim (I := fun _ u => u = 2) ?_ 2 rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, m⟩ <;> refine ⟨2, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ 2 ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, false, congrArg (fun k => (MadeKeys.plan T).root (.inl k)) ok, rfl⟩ (.ret _ _)
  · cases extra
  · cases m with | ask y' _ hy m => exact hy.1.elim
theorem suitsC : SuitsC := by
  refine ⟨by rw [show made.old ∪ made.new = Finset.univ from (Finset.union_self _).trans on_eq, bad_eq]; decide, rfl, fun T K₀ X κ σ => ⟨?_,
    fun c₀ c₁ ne => ⟨fun c => if c = c₀ then c₁ else c₀, fun c => by
      dsimp only; split_ifs with h; exacts [h ▸ ne.symm, Ne.symm h]⟩⟩⟩
  have calls {c : Move (Real (closedC caps T limits 4) T.suite) ⊕ Crossed.Asks (plan T) κ σ X → Bool} (a b m) (le : 70 * a + 264 * b ≤ m)
      (hc : c (.inl (.ideal none (.inl .crs))) = false)
      (ha : ∀ x, (c (.inl (.ideal none (.inl (.engine (.inl x)))))).toNat ≤ if EngineWire.Played.isG x then b else a) :
      ((generatingC T).via fun y => .ask (.inl y) .ret : Prog _ (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) _).Calls c m := by
    refine (Prog.Calls.via (k := 1) (o := fun y => c (.inl y)) (m := m) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
    refine Prog.Calls.bind_le (p := resourceC _) (a := 0) (b := m) ⟨(congrArg Bool.toNat hc).le, fun _ => trivial⟩ (fun r => ?_) (zero_add _).le
    cases r with
    | none => trivial
    | some u =>
      exact Prog.Calls.bind_le (Prog.Calls.via (k := 1) (o := fun y => c (.inl (.ideal none (.inl (.engine y))))) (fun y => Prog.Calls.bind (p := resourceC _)
        (b := 0) ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial])
        (EngineWire.Played.calls_sessionC le_rfl ha ..)) (fun _ => .pure _ 0) (by omega)
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  exact ⟨fun _ => calls 0 0 _ le_rfl rfl fun _ => Nat.zero_le _, fun _ => calls 0 0 _ le_rfl rfl fun _ => Nat.zero_le _,
    fun _ => calls 0 0 _ (Nat.zero_le _) rfl fun _ => Nat.zero_le _,
    fun _ => calls 1 0 _ le_rfl rfl fun x => by cases x <;> first | exact one _ | exact le_rfl,
    fun _ => calls 0 1 _ le_rfl rfl fun x => by cases x <;> first | exact one _ | exact le_rfl,
    fun _ => calls 0 1 _ le_rfl rfl fun x => by cases x <;> first | exact one _ | exact le_rfl,
    fun _ _ => calls 0 0 _ le_rfl rfl fun _ => Nat.zero_le _, Nat.zero_le _, by decide⟩
end MoulinUnaided.Active.Played
