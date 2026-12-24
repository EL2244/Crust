import MoulinUnaided.Witness.ActivePlay
import MoulinUnaided.Proof.Active.Ties
import MoulinUnaided.Proof.Active.ChainPath
import MoulinUnaided.Proof.Played.Whole
import MoulinUnaided.Proof.Played.ValuesCounts
/-! # A path of the open game is a path under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools keyFor opened)
open OneKey.Played (G₃ trio caps limits made Moves Codes relay forger Reaches first stored isStored rel walk_free paths fine0 origin0)
open EngineWire.Played (nonces Plays)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)

section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem unvia {h : Host R' σ} {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R α} {s a s'} (w : Walk h (p.via g) s a s') :
    Walk (fun x s y s' => Walk h (g x) s y s') p s a s' := by
  induction p generalizing s with
  | ret b => cases w; exact .ret _ _
  | draw μ k ih => cases w with | draw c hc r => exact .draw c hc (ih c r)
  | ask x k ih => obtain ⟨y, s₁, r₁, r₂⟩ := Walk.split (p := g x) w; exact .ask y s₁ r₁ (ih _ r₂)
theorem only {h : Host R σ} {bad : Q → Bool} {p : Prog Q R α} {s a s'} (w : Walk h p s a s') (c : p.Calls bad 0) :
    Walk (fun x s y s' => bad x = false ∧ h x s y s') p s a s' := by
  induction w with
  | ret => exact .ret _ _
  | draw b hb _ ih => exact .draw b hb (ih (c b))
  | @ask x k s a s' y s₁ hy _ ih =>
    have m : bad x = false := by have := c.1; cases e : bad x <;> simp_all
    exact .ask y s₁ ⟨m, hy⟩ (ih (by simpa [m] using c.2 y))
end
section
variable {τ : Types} [LinearOrder τ.Id] {O X α β σ : Type} {RO : O → Type} {RX : X → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  {M : Model P.onBoard} {C : Finset τ.Id} {win : LogGoal P α} {A : Adversary (Real P Γ) α}
theorem no_extra : (readGame (RX := RX) M C win fun w => (A w).via fun x => .ask (.inl x) .ret).Calls (· matches .inl (.inr _)) 0 := by
  have left {β : Type} (p : Prog O RO β) : (p.via fun y => .ask (.inl (.inl y)) .ret : Reading RO RX Γ β).Calls (· matches .inl (.inr _)) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine (left _).bind (b := 0) fun u => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => left _
  rw [serve_via]
  refine Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun x g => ?_) (.none _ 0) _
  refine (serve_call (reading M) (Sum.inl x) g).symm ▸ ?_
  exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
/-- Further calls before the first move. -/
theorem read_walk {h : Host (Two (Two RO RX) fun _ : Point Γ => Γ.Stream) σ} {s₀ s₁ s₂} (setup : P.setup.Calls (fun _ => true) 0) {q : Prog X RX β} {b}
    (pre : Walk h (q.via fun y => .ask (.inl (.inr y)) .ret) s₀ b s₁)
    (w : Walk h (readGame (RX := RX) M C win fun w => (A w).via fun x => .ask (.inl x) .ret) s₁ True s₂) :
    Walk h (readGame (RX := RX) M C win fun w => (q.via fun y => .ask (.inr y) .ret) >>= fun _ => (A w).via fun x => .ask (.inl x) .ret) s₀ True s₂ := by
  obtain ⟨u, s, w₁, w₂⟩ := w.split
  obtain ⟨v, s', w₂, w₃⟩ := w₂.split
  have free (t) := walk_free (h' := h) (unvia w₁) setup (fun y => .ask (.inl (.inl y)) .ret) t
  obtain rfl : s = s₁ := by
    have {p : Prog O RO _} (c : p.Calls (fun _ => true) 0) (w : Walk h (p.via fun y => .ask (.inl (.inl y)) .ret) s₁ u s) : s = s₁ := by
      induction p with
      | ret => cases w; rfl
      | draw μ k ih => cases w with | draw c' _ r => exact ih c' (c c') r
      | ask => exact absurd c.1 (by simp)
    exact this setup w₁
  refine (free s₀).bind (Walk.bind (a := v) ?_ w₃)
  rw [serve_seq, serve_via, show (fun y g => (Prog.ask (.inr y) .ret : Prog _ (Two Move.Reply RX) _).serve (reading M) g) =
    fun y g => (·, g) <$> (.ask (.inl (.inr y)) .ret : Reading RO RX Γ _) from rfl, serve_still, bind_map_left]
  exact pre.bind w₂
end
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem active_pos (hF : EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin 3}
    (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0)
    (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win' : Goal (opened caps T limits 4).onBoard α}
    (e : ∀ a w, (logged win a w).via (forget T) = OneKey.logged win' a (across w)) {p : Moves T α}
    (h : Reaches table (OneKey.logged win').onWire p) : 0 < chance party F₀ Ψ win (handing a b p) := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  refine Crossed.chance_pos (π := plan T) (o := table) (s := s) (a := a) (b := b) F₀ Ψ.prf (fun z => by cases z <;> exact mem_unif _) ha hb
    (fun q => by rw [q, hb] at ha; cases ha) (Crossed.right_of a b hf) fun ct G => ⟨2, ?_⟩
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) hF hR e g fun _ => p
  replace w := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) ((hR τ _ _ _ _ _ rounds _ T.suite (board caps T limits 4) {2} _).2 _)) no_extra
  have root {k : OneKey.PairKey T} (q : k = .inl first ∨ k = .inl (stored old)) : (MadeKeys.plan T).root k = some (s, isStored k) := by
    rcases q with rfl | rfl
    exacts [rfl, by show some ((T.name old, _), true) = _; rw [name]; rfl]
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
      .ask (.inr ((s, true), b, σ.host a, c)) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (board caps T limits 4) {2} (logged win) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => p.via up) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
  · refine congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ => congrArg (Prog.ask _) (funext fun _ =>
      congrArg (Prog.ask _) (funext fun _ => ?_))))
    show (p.via _).via _ = (p.via _).via _
    rw [via_via, via_via]
    exact congrArg p.via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact .ask (ct a) 0 (.call ⟨rfl, rfl⟩) (.ask (ct b) 0 (.call ⟨rfl, rfl⟩) (.ask () 1 (.call (.inl ⟨rfl, rfl, rfl⟩))
      (.ask () 2 (.call (.inr ⟨rfl, rfl, rfl⟩)) (.ret _ _))))
  suffices ∃ u, Walk _ _ 2 True u ∧ u = 2 by obtain ⟨_, m, rfl⟩ := this; exact m
  refine w.sim (I := fun _ u => u = 2) ?_ 2 rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨2, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ 2 ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root (ok.imp (congrArg _) (congrArg _)), rfl⟩ (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨ok, rfl⟩ := hy
      exact .ask _ 2 ⟨rfl, rfl, _, root ok, rfl⟩ (.ret _ _)
theorem passes (hF : EngineWire.Forgets) (hR : Readers) (hP : Plays) : Passes := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  ⟨active_pos hF hR F₀ Ψ ha hb hf (fun a w => delivered_eq w a) (paths hP c (fine0 msg) OneKey.Played.values origin0).1.2.1,
    active_pos hF hR F₀ Ψ ha hb hf (fun a w => unanswered_eq w a) ((paths hP c (fine0 msg) OneKey.Played.values origin0).2 rfl)⟩
/-- A KEM whose ciphertext is its secret. It hides nothing, and it meets the premises on failures and on spread. -/
def bare : Capsule (Octets 32) := ⟨Unit, Unit, Octets 32, .pure ((), ()), fun _ => (unif (Octets 32)).map fun k => (k, k), fun _ c => c⟩
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := OneKey.Played.meets
  refine ⟨h₁, h₂, h₃, h₄, h₅, ⟨bare, ⟨2, 2, id, Fin.rev, Fin.rev_rev, by decide⟩, Fin.castLE (by decide), (1 : Fin 2), (0 : Fin 2), Fin.castLE_injective _, rfl, rfl,
    by norm_num, ?_, fun _ k => ?_⟩, fun T num msg K₀ X κ σ a b => ?_⟩
  · refine le_of_eq_of_le ?_ (by positivity)
    refine (congrArg ENNReal.toReal ((PMF.apply_eq_zero_iff _ _).2 fun m => ?_)).trans ENNReal.toReal_zero
    obtain ⟨k, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨c, hc, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact cast ((PMF.mem_support_pure_iff ..).1 m) trivial rfl
  · show (((unif (Octets 32)).map fun k => (k, k)).map (·.2) k).toReal ≤ _
    rw [PMF.map_comp, show ((·.2) ∘ fun k : Octets 32 => (k, k)) = id from rfl, PMF.map_id, PMF.uniformOfFintype_apply, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  · have lift {o : Move (Real (OneKey.closed caps T limits 4) T.suite) → Bool} {m} (h : (forger T num msg).Calls o m) (x) :
        (handing (κ := κ) (X := X) a b (forger T num msg) x).Calls (Sum.elim o fun _ => false) m :=
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
        (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le⟩⟩⟩⟩
    have opens (j) (p : Moves T (Forgery τ)) (x) :
        (handing (κ := κ) (X := X) a b p x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) 2 :=
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
        ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => Prog.Calls.mono (a := 0)
          (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)) (Nat.zero_le _)⟩⟩⟩⟩
    have B := h₆ T num msg
    have w : τ.Pub × (τ.Id → Option (Real (OneKey.closed caps T limits 4) T.suite).State) := ((), fun _ => none)
    exact ⟨lift (B.oracles w), fun x => (lift (B.steps w) x).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id,
      fun x => (lift (B.hashes w) x).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      lift (B.messages w), lift (B.whole w), lift (B.parts w), fun j x => opens j _ x, B.caps⟩
end MoulinUnaided.Active.Played
