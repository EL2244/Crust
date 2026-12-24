import MoulinUnaided.Requests.Proof.Path.Whole
import MoulinUnaided.Requests.Proof.Path.Ties
import MoulinUnaided.Proof.Active.Played
/-! # A path of the open game is a path under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State)
open Active (beneath)
open Active.Played (unvia only no_extra read_walk)
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open Bare (opened)
open OneKey.Played (G₃ trio limits made first stored walk_free fine0 origin0 trio_ok numbers)
open EngineWire.Played (nonces Plays)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (table mem_unif)

section
variable {T : Tools G₃} {c : Move (Real (closed caps T limits 4) T.suite) → Bool} {k s h a b : ℕ}
/-- A relay that may stop makes at most `n` marked moves. -/
def Few {α : Type} (c : Move (Real (closed caps T limits 4) T.suite) → Bool) (p : Net T α) (n : ℕ) : Prop := Prog.Calls c p.run n
theorem Few.bind {α β : Type} {p : Net T α} {f : α → Net T β} (hp : Few c p a) (hf : ∀ x, Few c (f x) b) : Few c (p >>= f) (a + b) :=
  Prog.Calls.bind hp fun | some x => hf x | none => trivial
theorem Few.need {α β : Type} {x : Option α} {f : α → Net T β} (hf : ∀ x, Few c (f x) b) : Few c (need x >>= f) b := by
  cases x; exacts [trivial, hf _]
/-- The calls of the forger and of the relay, by the weight of an oracle call, a step, a call of the hash of commitments, a call of the engine's `G` and
another move in the engine. -/
theorem calls_forger (hk : ∀ z, (c (.oracle z)).toNat ≤ k) (hs : ∀ i n x, (c (.step i n x)).toNat ≤ s) (hh : ∀ y, (c (.ideal none (.inr y))).toNat ≤ h)
    (hc : c (.ideal none (.inl .crs)) = false) (ha : ∀ x, (c (.ideal none (.inl (.engine (.inl x))))).toNat ≤ if EngineWire.Played.isG x then b else a)
    (num msg) : (forger T num msg).Calls c (6 * k + 16 * s + 2 * h + 70 * a + 264 * b) ∧
      ∀ l x, (relay T num msg l x).Calls c (2 * k + 34 * s + 3 * h + 122 * a + 456 * b) := by
  have o (z) : (oracle (T := T) z).Calls c k := ⟨hk z, fun _ => trivial⟩
  have o' (z) : Few c (OptionT.lift (oracle (T := T) z)) k := (o z).bind (b := 0) fun _ => trivial
  have g (i n x e) : Few c (go (T := T) i n x e) s := Prog.Calls.map ⟨hs .., fun _ => trivial⟩
  have r (n x e w) : Few c (round (T := T) n x e w) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => .need fun _ => .need fun _ => trivial
  have e (n x e) : Few c (both (T := T) n x e) (s + s) := (g ..).bind fun _ => (g ..).bind (b := 0) fun _ => trivial
  have v (n x p w) : Few c (vow (T := T) n x p w) (s + (s + (h + (s + s)))) := (g ..).bind fun _ => (g ..).bind fun _ => .need fun _ => .need fun _ =>
    Few.bind (p := .mk (resource _)) ⟨hh _, fun _ => trivial⟩ fun _ => (g ..).bind fun _ => (g ..).bind (b := 0) fun _ =>
      .need fun _ => .need fun _ => trivial
  have kg (sid me) : Few c (keygen (T := T) sid me) (2 * k + 16 * s + 2 * h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (r ..).bind fun _ =>
    (v ..).bind fun _ => (o' _).bind fun _ => (o' _).bind fun _ => (r ..).bind fun _ => (v ..).bind fun _ => .need fun _ => .need fun _ =>
      (e ..).bind (b := 0) fun _ => trivial) (by omega)
  have en (t o u n w) : ((EngineWire.Played.session T.wider t o u (rules 4) n w).via inEngine).Calls c (1 * (7 * a + 12 * b + n * (3 * a + 12 * b))) :=
    Prog.Calls.via (o := fun y => c (.ideal none (.inl (.engine y)))) (fun y => Prog.Calls.bind (p := resource _) (b := 0)
      ⟨(one_mul _).ge, fun _ => trivial⟩ fun r => by cases r.join; exacts [.sample _ _, trivial]) (EngineWire.Played.calls_session le_rfl ha ..)
  have op : Few c (opening T num) (2 * k + 16 * s + 2 * h + 70 * a + 264 * b) := Prog.Calls.mono (Few.bind (p := .mk (resource _)) (a := 0)
    ⟨by rw [hc]; exact le_rfl, fun _ => trivial⟩ fun _ => Few.bind (p := .lift _) ((en ..).bind (b := 0) fun _ => trivial) fun _ =>
      .need fun _ => (kg ..).bind (b := 0) fun _ => trivial) (by omega)
  have ld (key old sid) : Few c (load (T := T) key old sid) (8 * s + h) := Prog.Calls.mono (Few.bind (r ..) fun _ => (v ..).bind fun _ => e ..) (by omega)
  have sg (key sid pub l x) : Few c (sign (T := T) key sid pub msg l x) (10 * s) := Prog.Calls.mono (Few.bind (r ..) fun _ =>
    (r ..).bind fun _ => (r ..).bind fun _ => (r ..).bind fun _ => (g ..).bind fun _ => (g ..).bind (b := 0)
      fun _ => trivial) (by omega)
  refine ⟨Prog.Calls.bind_le op (fun _ => (o _).bind fun _ => (Prog.Calls.via (k := k) (o := fun _ => true) (fun z => (o z).mono (by simp))
      (Prog.Calls.digest (k := 1) (fun _ => Prog.Calls.call_one _) _ _)).bind fun _ => (o _).bind (b := 0) fun _ => trivial) (by omega),
    fun l x => Prog.Calls.map (Prog.Calls.mono (Few.bind (Few.bind op fun _ => Few.bind (p := .lift _) ((en _ _ _ 15 _).bind (b := 0) fun _ => trivial) fun _ =>
      .need fun _ => .need fun _ => (ld ..).bind (b := 0) fun _ => trivial) fun _ => (sg ..).bind (b := 0) fun _ => trivial) (by omega))⟩
/-- The caps on calls that both keep to. -/
def Small {α : Type} (A : Moves T α) : Prop := A.Calls Move.isOracle 8 ∧ A.Calls (· matches .step ..) 64 ∧ A.Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 190) ∧
    A.Calls (realMoves (τ := τ') (fun _ => false) false Want.isMessage) 256 ∧ A.Calls (realMoves (τ := τ') (fun _ => false) false isWhole) 512 ∧
    A.Calls (realMoves (τ := τ') (fun _ => false) false isSmall) 512
theorem small (num msg) : Small (forger T num msg) ∧ ∀ l x, Small (relay T num msg l x) := by
  have one (x : Bool) : x.toNat ≤ 1 := Bool.toNat_le x
  have h₁ := calls_forger (T := T) (c := Move.isOracle) (k := 1) (s := 0) (h := 0) (a := 0) (b := 0) (fun _ => one _) (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl
    (fun _ => Nat.zero_le _) num msg
  have h₂ := calls_forger (T := T) (c := (· matches .step ..)) (k := 0) (s := 1) (h := 0) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => one _) (fun _ => le_rfl) rfl
    (fun _ => Nat.zero_le _) num msg
  have h₃ := calls_forger (T := T) (c := (· matches .ideal _ (.inr (.G ..)))) (k := 0) (s := 0) (h := 1) (a := 0) (b := 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => one _) rfl (fun _ => Nat.zero_le _) num msg
  have h₄ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false Want.isMessage) (k := 0) (s := 0) (h := 0) (a := 1) (b := 0) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  have h₅ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false isWhole) (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  have h₆ := calls_forger (T := T) (c := realMoves (τ := τ') (fun _ => false) false isSmall) (k := 0) (s := 0) (h := 0) (a := 0) (b := 1) (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) (fun _ => le_rfl) rfl (fun x => by cases x <;> first | exact one _ | exact le_rfl) num msg
  exact ⟨⟨h₁.1.mono (by decide), h₂.1.mono (by decide), h₃.1.mono (by norm_num), h₄.1.mono (by decide), h₅.1.mono (by decide), h₆.1.mono (by decide)⟩,
    fun l x => ⟨(h₁.2 l x).mono (by decide), (h₂.2 l x).mono (by decide), (h₃.2 l x).mono (by norm_num), (h₄.2 l x).mono (by decide),
      (h₅.2 l x).mono (by decide), (h₆.2 l x).mono (by decide)⟩⟩
theorem meets₀ : trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ IdealSigner.Range caps.signer 4096 ∧ OneKey.AtCaps caps trio limits 4 0 256 512 512 ∧
    (∃ T num, Codes T num ∧ Nonempty (Storing T)) := by
  obtain ⟨name, num, hn, -⟩ := numbers G₃ 1
  have e : Nonempty (Engine.Piece ≃ Octets 64) := ⟨Fintype.equivOfCardEq (by
    rw [EngineWire.card_piece, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show (256 : ℕ) ^ 64 = (2 ^ 8) ^ 64 from rfl, ← pow_mul])⟩
  exact ⟨trio_ok, ⟨2, by decide⟩, ⟨by decide, by decide, by norm_num, by norm_num⟩, by simp [OneKey.AtCaps, caps, limits],
    ⟨⟨Engine.Piece, .refl _, e.some, 0, fun _ _ => default, name⟩, num, hn, ⟨⟨fun k _ => (default, k), fun _ _ => rfl⟩⟩⟩⟩
end
variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
def isStored : PairKey T → Bool | .inl (.inl _, _) => true | _ => false
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem active_pos (hF : EngineWire.Forgets) (hR : Readers) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin 3}
    (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ) {a b} (ha : party (σ.host a) = 1) (hb : party (σ.host b) = 0)
    (hf : κ.failure < 1 / 2) {win : Goal (heard caps T limits 4).onBoard α} {win' : Goal (opened caps T limits 4).onBoard α}
    (e : ∀ a w, (logged win a w).via (forget T) = Bare.logged win' a (across w)) {p : Moves T α}
    (h : Reaches table (Bare.logged win').onWire p) : 0 < chance party F₀ Ψ win (handing a b p) := by
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  refine Crossed.chance_pos (π := plan T) (o := table) (s := s) (a := a) (b := b) F₀ Ψ.prf (fun z => by cases z <;> exact mem_unif _) ha hb
    (fun q => by rw [q, hb] at ha; cases ha) (Crossed.right_of a b hf) fun ct G => ⟨2, ?_⟩
  obtain ⟨old, name, w⟩ := h (fun y => (G (isStored (T := T) (.inl y.1)) (.inl y.2)).1) fun y => (G (isStored (keyFor T y.1)) (.inr (T.suite.hashed y.2))).2
  replace w := w (fun k => k = first ∨ k = stored old) _ (.inl rfl) (.inr rfl) fun _ => id
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => ct t | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forget (C := {2}) hF hR e g fun _ => p
  replace w := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) w)) ((hR τ' _ _ _ _ _ rounds' _ T.suite (board caps T limits 4) {2} _).2 _)) no_extra
  have root {k : PairKey T} (q : k = .inl first ∨ k = .inl (stored old)) : (keys T).root k = some (s, isStored k) := by
    rcases q with rfl | rfl
    exacts [rfl, by show some ((T.name old, _), true) = _; rw [name]; rfl]
  refine Walk.via ?_
  let q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit :=
    .ask (.inl (.send a)) fun c => .ask (.inl (.send b)) fun c' => .ask (.inr ((s, false), a, σ.host b, c')) fun _ =>
      .ask (.inr ((s, true), b, σ.host a, c)) .ret
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ') (board caps T limits 4) {2} (logged win) A) 0 True 2) (funext fun i => ?_))
    (read_walk (τ := τ') (A := fun _ => p.via up) (q := q) (b := ()) (s₁ := 2) ?_ ?_ ?_)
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
theorem taken_eq (w : Log (heard caps T limits 4).onBoard) (a) : (logged taken a w).via (forget T) = Bare.logged took a (across w) := by
  show Prog.via _ (logged (board caps T limits 4).delivered a w >>= _) = Bare.logged (Bare.board caps T limits 4).delivered a (across w) >>= _
  rw [via_bind, delivered_eq]
  simp only [via_pure, onLog, ← started_eq, ← noted_eq]
theorem despite_eq (w : Log (heard caps T limits 4).onBoard) (a) : (logged despite a w).via (forget T) = Bare.logged spite a (across w) := by
  show Prog.via _ (logged ((board caps T limits 4).bearing.unanswered 4) a.1 w >>= _) =
    Bare.logged ((Bare.board caps T limits 4).bearing.unanswered 4) a.1 (across w) >>= _
  rw [via_bind, unanswered_eq]
  simp only [via_pure, onLog, ← started_eq, ← noted_eq]
theorem passes (hF : EngineWire.Forgets) (hR : Readers) (hP : Plays) : Passes := fun _ _ msg _ _ _ _ _ _ _ _ F₀ Ψ _ _ c ha hb hf =>
  ⟨fun l nd blk a mem => have q := (paths hP c (fine0 msg) values origin0).1 l nd blk a mem
    ⟨active_pos hF hR F₀ Ψ ha hb hf (fun a w => taken_eq w a) q.1, fun m ne => active_pos hF hR F₀ Ψ ha hb hf (fun a w => despite_eq w a) ((q.2 rfl).1 m ne),
      active_pos hF hR F₀ Ψ ha hb hf (fun a w => despite_eq w a) (q.2 rfl).2⟩,
    active_pos hF hR F₀ Ψ ha hb hf (fun a w => unanswered_eq w a) ((paths hP c (fine0 msg) values origin0).2 rfl), fun _ => rfl⟩
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := meets₀
  refine ⟨h₁, h₂, h₃, h₄, h₅, ⟨Active.Played.bare, ⟨2, 2, id, Fin.rev, Fin.rev_rev, by decide⟩, Fin.castLE (by decide), (1 : Fin 2), (0 : Fin 2), Fin.castLE_injective _, rfl, rfl,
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
  · suffices ∀ {α : Type} (A : Moves T α), Small A → Bounded (handing (κ := κ) (X := X) a b A) 8 64 256 512 512 2 from
      ⟨this _ (small num msg).1, fun l c => this _ ((small num msg).2 l c)⟩
    rintro α A ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩
    have lift {o : Move (Real (closed caps T limits 4) T.suite) → Bool} {m} (h : A.Calls o m) (x) :
        (handing (κ := κ) (X := X) a b A x).Calls (Sum.elim o fun _ => false) m :=
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ =>
        (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) h).mono (one_mul _).le⟩⟩⟩⟩
    have opens (j) (p : Moves T α) (x) :
        (handing (κ := κ) (X := X) a b p x).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) 2 :=
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨(Bool.toNat_le _).trans one_le_two, fun _ =>
        ⟨(Bool.toNat_le _).trans (Nat.le_sub_of_add_le (Nat.add_le_add_left (Bool.toNat_le _) 1)), fun _ => Prog.Calls.mono (a := 0)
          (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)) (Nat.zero_le _)⟩⟩⟩⟩
    exact ⟨lift b₁, fun x => (lift b₂ x).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id,
      fun x => (lift b₃ x).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      lift b₄, lift b₅, lift b₆, fun j x => opens j _ x, by norm_num, le_rfl⟩
theorem refuses : Refuses := fun Q Z C R T L n i k h S msg sid l m => by
  refine ⟨fun P => (@ite _ P (propDecidable _) ((fun r => (r.1, r.2, insert k m.2)) <$>
    (Lists.step i k m.1 (.inl (.sign ⟨h, S, msg, .inr (sid, l)⟩))).via (pass Q T.engine)) (pure ((none, []), m))).via raise,
    by rw [heard_step]; simp only [Sum.isRight_inl, Bool.false_eq_true, false_and, if_false]; rfl, congrArg (Prog.via raise) (if_neg id),
    fun q => (congrArg (Prog.via raise) (if_pos trivial)).trans ?_, fun bad z => ?_⟩
  · rw [show Lists.step i k m.1 (.inl (.sign ⟨h, S, msg, .inr (sid, l)⟩)) = pure ((none, []), m.1) from
      dif_neg fun ok => q.elim (· ok.1) fun ⟨a, ha, sp⟩ => ok.2 a ha sp]; rfl
  · exact congrArg (fun P => pure (P ∧ _, z)) (by simp)
end MoulinUnaided.Requests.Played
