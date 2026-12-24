-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Shape`.
import MoulinMajority.Adaptive.Static.Proof.AlgSpread
import MoulinMajority.Adaptive.Static.Proof.Simulation.ShapeDigest
open MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type}

section
variable (t : Task G) (i : Party G)
def upList (s echo : Finset (Party G)) (x : OutputShares → Vals) (step : Step) : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s, step := step }
def spreadSent (n : ℕ × ℕ) (x : OutputShares → Vals) (step : Step) : Outgoing G OutputShares :=
  { echo := t.parties, lists := true, spread := true, step := step, body := fun o =>
    { toCoordinator := cut n (x o), entry := fun j => if j ∈ t.parties then codeword t.f (cut n (x o)) (G.point j) else 0 } }
def blocks (n : ℕ × ℕ) : ℕ × ℕ := (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1))
def restSent (n : ℕ × ℕ) (own : Vals) (more : OutputShares → Vals) : Outgoing G OutputShares :=
  upList i t.parties t.parties (fun o => cat (blocks t n) own (more o)) .other
def restOf (n : ℕ × ℕ) (c : ℕ → Vals) : Vals × Vals := (cut n (ungroup t.f c), skip (blocks t n) (c 0))
def keySent : Outgoing G OutputShares := { body := fun o =>
  { sum := cut (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues o - o .wideMask) + o .pad) } }
def handSent : Outgoing G OutputShares := { body := fun o =>
  { sum := if i ∈ t.parties then cut (2960, 1312) (weightIn t.parties i • handHeld t i o + o .pad) else 0 } }
def fitThen (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) (k : (ℕ → Vals) → PostCommit G β) : PostCommit G β :=
  (fit G.point s f l).elim .fail k
def noPool (p : PostCommit G Unit) : PostCommit G (Option ReadyBatch) := (fun _ => none) <$> p
end

variable (g : Oracles) (C : Crowd G) (i : Party G) (d : Transcript G)
def Crowd.made : KeyInfo := ⟨C.no, C.of, C.t.committee, rhoOf C.ω, reduced fun c => (C.Tz g c).1⟩
def Crowd.T27 : Prop := let y := keyMore (C.W g) C.tot
  (y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (C.Tz g c).1.val < 2 ^ 20 * q
def Crowd.T26 (r : Vals) : Prop := let y := keyMore (C.W g) C.tot
  ∀ l : Fin 21, ((((y (2 + l)).1 - (r (1280 + l)).1).valMinAbs - weigh (C.W g) (fun k => (r k).1.valMinAbs) l : ℤ) : Fq) =
    (y l).2 + (rowsOn (C.W g) r l).2
def Crowd.taken (key : KeyInfo) : List ℕ := (C.live g d key).filter fun τ => (C.acc g d key ((C.live g d key).idxOf τ)).1 = 1
def Crowd.zSent (key : KeyInfo) : Outgoing G OutputShares :=
  { body := fun o => { toCoordinator := ofQ (byAttempt (C.taken g d key) 1280 fun τ => nth (signZ (C.c g d key) o τ)) } }
def Crowd.moved (key : KeyInfo) (ρ : ℕ) : KeyInfo := { key with runNo := C.no, committee := ρ }
inductive Crowd.Does : PostCommit G (Option ReadyBatch) → List Ask → Prop
  | key0 {ρ} : C.t = .keygen ρ → C.at d = 0 → Does (.send (keySent C.t i) fun r _ =>
      noPool (openChecked C.t i (· .seedCoin) >>= keyMid C.t i C.rid C.no C.of r.sum)) []
  | key1 {ρ} : C.t = .keygen ρ → C.at d = 1 → Does (.send (upList i C.t.parties C.t.parties (· .seedCoin) .other) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (keyMid C.t i C.rid C.no C.of (C.rep d 1).sum (c 0))) []
  | key2 {ρ} : C.t = .keygen ρ → C.at d = 2 → Does (.send (spreadSent C.t (1536, 0) (publicVectorShares (C.A g)) .other) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (spreadRest C.t i (1536, 0) (c 0) (keyMore (C.W g)) >>=
        keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g))) [.matrix (rhoOf C.ω), .weights C.rid C.ω]
  | key3 {ρ} : C.t = .keygen ρ → C.at d = 3 →
      Does (.send (restSent C.t i (1536, 0) (codeword C.t.f (C.Tz g) (G.point i)) (keyMore (C.W g))) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g) (restOf C.t (1536, 0) c))) []
  | key4 {ρ} : C.t = .keygen ρ → C.at d = 4 → C.T27 g → C.T26 g (C.rep d 1).sum →
      Does (.send { echo := C.t.parties } fun _ _ => noPool (ask (.report (C.made g)))) [.store (C.made g) (keyStored (C.rep d 1).sum)]
  | key5 {ρ} : C.t = .keygen ρ → C.at d = 5 → Does (.done none) [.report (C.made g)]
  | load0 {S key K} : C.t = .batch S key K → C.at d = 0 →
      Does (.send (spreadSent C.t (2816, 0) (fun o => o .key - o .keyMask) .other) fun _ l => fitThen C.t.parties C.t.f l fun c =>
        some <$> (spreadRest C.t i (2816, 0) (c 0) 0 >>= loadEnd C.t key (C.base.reply 4).word C.told)) []
  | load1 {S key K} : C.t = .batch S key K → C.at d = 1 →
      Does (.send (restSent C.t i (2816, 0) (codeword C.t.f C.diff (G.point i)) 0) fun _ l => fitThen C.t.parties C.t.f l fun c =>
        some <$> loadEnd C.t key (C.base.reply 4).word C.told (restOf C.t (2816, 0) c)) []
  | load2 {S key K} : C.t = .batch S key K → C.at d = 2 → Does (.done (some (C.pool g key))) [.matrix key.rho]
  | wave3 {S key K} : C.t = .batch S key K → C.at d = 3 → Does (.send { echo := C.t.parties } fun _ _ =>
      noPool (openBatched C.t i (0, 1536 * (C.ts d).length) (signW (g (.a key.rho)) (C.ts d)) 0
        (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d))) >>= signGv C.t i (C.pool g key) (C.ts d) (C.mu g d key)))
      [.spend key (g (.a key.rho)) (C.msg d)]
  | wave4 {S key K} : C.t = .batch S key K → C.at d = 4 → Does (.send (spreadSent C.t (0, 1536 * (C.ts d).length)
      (signW (g (.a key.rho)) (C.ts d)) (.w (g (.a key.rho)) ((C.pool g key).on (C.ts d)))) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (spreadRest C.t i (0, 1536 * (C.ts d).length) (c 0) 0 >>=
        signGv C.t i (C.pool g key) (C.ts d) (C.mu g d key))) []
  | wave5 {S key K} : C.t = .batch S key K → C.at d = 5 →
      Does (.send (restSent C.t i (0, 1536 * (C.ts d).length) (codeword C.t.f (C.w g d key) (G.point i)) 0) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (signGv C.t i (C.pool g key) (C.ts d) (C.mu g d key)
        (restOf C.t (0, 1536 * (C.ts d).length) c))) []
  | wave6 {S key K} : C.t = .batch S key K → C.at d = 6 → C.live g d key ≠ [] → Does (.send (upList i C.t.parties C.t.parties
      (gvPoints C.t (C.pool g key).maskedKey (C.c g d key) (C.live g d key)) (.testValue (C.c g d key))) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (signAcc C.t i (C.c g d key) (C.live g d key) (c 0)))
      [.offsets C.t.row (g (.a key.rho)) (C.mu g d key) (tildes (C.pool g key) (C.ts d) (C.w g d key))]
  | wave7 {S key K} : C.t = .batch S key K → C.at d = 7 → Does (.send (upList i C.t.parties C.t.parties
      (accPoints C.t (C.live g d key) (gvOf (C.live g d key) (C.gv g d key))) (.accept (gvOf (C.live g d key) (C.gv g d key))))
      fun _ l => fitThen C.t.parties C.t.f l fun c => noPool (signEnd (C.c g d key) (C.live g d key) (c 0))) []
  | wave8 {S key K} : C.t = .batch S key K → C.at d = 8 → C.taken g d key ≠ [] →
      Does (.send (C.zSent g d key) fun _ _ => .fail) []
  | hand0 {S key ρ} : C.t = .reshare S key ρ → C.at d = 0 →
      Does (.send (handSent C.t i) fun r _ => noPool (handCoin C.t i key ρ C.no r.sum)) []
  | hand1 {S key ρ} : C.t = .reshare S key ρ → C.at d = 1 → Does (.send (upList i C.t.parties C.t.parties (· .checkCoin) .other) fun _ l =>
      fitThen C.t.parties C.t.f l fun c => noPool (handRows C.t i key ρ C.no (C.rep d 1).sum (ResharingField.wide (c 0)))) []
  | hand2 {S key ρ} : C.t = .reshare S key ρ → C.at d = 2 → Does (.send (upList i (C.t.parties ∪ C.t.receivers) (C.t.parties ∪ C.t.receivers)
      (fun o => ResharingField.fitSum (2944, 1280) C.r (handHeld C.t i o)) .other) fun _ l => if i ∈ C.t.receivers then
        fitThen C.t.parties C.t.f l fun x => fitThen C.t.receivers (G.f ρ) l fun y =>
          if ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) C.r (C.rep d 1).sum) then
            noPool (storing C.t.receivers (C.moved key ρ) (handShare (C.rep d 1).sum)) else .fail
      else .fail) []
  | hand3 {S key ρ} : C.t = .reshare S key ρ → C.at d = 3 → Does (.send { echo := C.t.receivers } fun _ _ =>
      noPool (ask (.report (C.moved key ρ)))) [.store (C.moved key ρ) (handShare (C.rep d 1).sum)]
  | hand4 {S key ρ} : C.t = .reshare S key ρ → C.at d = 4 → Does (.done none) [.report (C.moved key ρ)]
  | fail {l} : (∀ x ∈ l, x matches .offsets ..) → Does .fail l

theorem fitted_bind (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) (k : (ℕ → Vals) → PostCommit G β) :
    (fitted s f l).bind k = fitThen s f l k := by unfold fitted fitThen; cases fit G.point s f l <;> rfl
theorem fitThen_bind (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) (k : (ℕ → Vals) → PostCommit G α) (k' : α → PostCommit G β) :
    (fitThen s f l k).bind k' = fitThen s f l fun c => (k c).bind k' := by unfold fitThen; cases fit G.point s f l <;> rfl
theorem require_bind (p : Prop) [Decidable p] (k : Unit → PostCommit G β) : (require p : PostCommit G Unit).bind k = if p then k () else .fail := by
  unfold require; split_ifs <;> rfl
theorem ite_bind (p : Prop) {_ : Decidable p} (x y : PostCommit G α) (k : α → PostCommit G β) :
    (if p then x else y).bind k = if p then x.bind k else y.bind k := by split_ifs <;> rfl
theorem fail_bind (k : α → PostCommit G β) : (PartySteps.fail : PostCommit G α).bind k = .fail := rfl
theorem Crowd.Does.of_eq {p p' : PostCommit G (Option ReadyBatch)} {l : List Ask} (h : C.Does g i d p l) (e : p' = p) : C.Does g i d p' l := e ▸ h
theorem fly_congr {f : Outgoing G OutputShares} {k k' : Broadcast G → (Party G → Vals) → PostCommit G β} (h : ∀ r l, k r l = k' r l) :
    PartySteps.send f k = .send f k' := congrArg _ (funext₂ h)
theorem does_make {ρ} (h : C.t = .keygen ρ) : C.Does g i d ((C.flow g i d).head g) ((C.flow g i d).asks g) := by
  have e : C.flow g i d = (fun _ => none) <$> match C.at d with
    | 0 => keygenFinish C.t i C.rid C.no C.of
    | 1 => openChecked C.t i (· .seedCoin) >>= keyMid C.t i C.rid C.no C.of (C.rep d 1).sum
    | 2 => keyMid C.t i C.rid C.no C.of (C.rep d 1).sum (C.tot .seedCoin)
    | 3 => spreadRest C.t i (1536, 0) (codeword C.t.f (C.Tz g) (G.point i)) (keyMore (C.W g)) >>=
        keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g)
    | 4 => keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g) (C.Tz g, keyMore (C.W g) C.tot)
    | 5 => ask (.report (C.made g))
    | _ => .fail := by
    unfold Crowd.flow Crowd.made; generalize C.t = t at h; subst h; rfl
  rw [e]
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | n
  · exact .key0 h hn
  · exact (Crowd.Does.key1 h hn).of_eq _ _ _ _ (fly_congr fun _ l => by
      show (((fitted _ _ l).bind _).bind _).bind _ = _
      rw [fitted_bind, fitThen_bind, fitThen_bind]; rfl)
  · exact (Crowd.Does.key2 h hn).of_eq _ _ _ _ (fly_congr fun _ l => by
      show (((fitted _ _ l).bind _).bind _).bind _ = _
      rw [fitted_bind, fitThen_bind, fitThen_bind]; rfl)
  · exact (Crowd.Does.key3 h hn).of_eq _ _ _ _ (fly_congr fun _ l => by
      show (((fitted _ _ l).bind _).bind _).bind _ = _
      rw [fitted_bind, fitThen_bind, fitThen_bind]; rfl)
  · have : (fun _ => none) <$> keyEnd C.t C.no C.of (C.rep d 1).sum C.ω (C.W g) (C.Tz g, keyMore (C.W g) C.tot) =
        if C.T27 g then if C.T26 g (C.rep d 1).sum then noPool (storing C.t.parties (C.made g) (keyStored (C.rep d 1).sum))
          else .fail else .fail := by
      show ((require (C.T27 g)).bind fun _ => (require (C.T26 g (C.rep d 1).sum)).bind _).bind _ = _
      simp only [require_bind, ite_bind, fail_bind]; rfl
    show C.Does g i d (PartySteps.head g (_ <$> keyEnd ..)) (PartySteps.asks g (_ <$> keyEnd ..))
    rw [this]; split_ifs with h1 h2
    · exact .key4 h hn h1 h2
    · exact .fail nofun
    · exact .fail nofun
  · exact .key5 h hn
  · exact .fail nofun
theorem does_hand {S key ρ} (h : C.t = .reshare S key ρ) : C.Does g i d ((C.flow g i d).head g) ((C.flow g i d).asks g) := by
  have e : C.flow g i d = (fun _ => none) <$> match C.at d with
    | 0 => resharing C.t i key ρ C.no
    | 1 => handCoin C.t i key ρ C.no (C.rep d 1).sum
    | 2 => handRows C.t i key ρ C.no (C.rep d 1).sum C.r
    | 3 => storing C.t.receivers (C.moved key ρ) (handShare (C.rep d 1).sum)
    | 4 => ask (.report (C.moved key ρ))
    | _ => .fail := by
    unfold Crowd.flow Crowd.moved; generalize C.t = t at h; subst h; rfl
  rw [e]
  rcases hn : C.at d with _ | _ | _ | _ | _ | n
  · exact .hand0 h hn
  · exact (Crowd.Does.hand1 h hn).of_eq _ _ _ _ (fly_congr fun _ l => by
      show ((fitted _ _ l).bind _).bind _ = _
      rw [fitted_bind, fitThen_bind]; rfl)
  · exact (Crowd.Does.hand2 h hn).of_eq _ _ _ _ (fly_congr fun _ l => by
      show ((require (i ∈ C.t.receivers)).bind fun _ => (fitted _ _ l).bind fun x => (fitted _ _ l).bind fun y =>
        (require (ResharingField.wide (x 0 - y 0) = ResharingField.wide (ResharingField.fitSum (2944, 1280) C.r (C.rep d 1).sum))).bind _).bind _ = _
      simp only [require_bind, ite_bind, fail_bind, fitted_bind, fitThen_bind]; rfl)
  · exact .hand3 h hn
  · exact .hand4 h hn
  · exact .fail nofun
theorem does_batch {S key K} (h : C.t = .batch S key K) : C.Does g i d ((C.flow g i d).head g) ((C.flow g i d).asks g) := by
  have e : C.flow g i d = let p := C.pool g key; let ts := C.ts d; let word := (C.base.reply 4).word; let t := C.t
    match C.at d with
    | 0 => some <$> openMaskedKey t i key word C.told
    | 1 => some <$> (spreadRest t i (2816, 0) (codeword t.f C.diff (G.point i)) 0 >>= loadEnd t key word C.told)
    | 2 => some <$> loadEnd t key word C.told (C.diff, 0)
    | n => (fun _ => none) <$> match n with
      | 3 => signing t i p ts (C.msg d)
      | 4 => openBatched t i (0, 1536 * ts.length) (signW p.A ts) 0 (.w p.A (p.on ts)) >>= signGv t i p ts (C.mu g d key)
      | 5 => spreadRest t i (0, 1536 * ts.length) (codeword t.f (C.w g d key) (G.point i)) 0 >>= signGv t i p ts (C.mu g d key)
      | 6 => signGv t i p ts (C.mu g d key) (C.w g d key, 0)
      | 7 => signAcc t i (C.c g d key) (C.live g d key) (C.gv g d key)
      | 8 => signEnd (C.c g d key) (C.live g d key) (C.acc g d key)
      | _ => .fail := by
    unfold Crowd.flow; generalize C.t = t at h; subst h; rfl
  rw [e]
  have k {β γ : Type} {l : Party G → Vals} {a : (ℕ → Vals) → PostCommit G β} {b : β → PostCommit G γ} {c : γ → PostCommit G (Option ReadyBatch)} :
      (((fitted C.t.parties C.t.f l).bind a).bind b).bind c = fitThen C.t.parties C.t.f l fun x => ((a x).bind b).bind c := by
    rw [fitted_bind, fitThen_bind, fitThen_bind]
  rcases hn : C.at d with _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact (Crowd.Does.load0 h hn).of_eq _ _ _ _ (fly_congr fun _ l => k)
  · exact (Crowd.Does.load1 h hn).of_eq _ _ _ _ (fly_congr fun _ l => k)
  · exact .load2 h hn
  · exact .wave3 h hn
  · exact (Crowd.Does.wave4 h hn).of_eq _ _ _ _ (fly_congr fun _ l => k)
  · exact (Crowd.Does.wave5 h hn).of_eq _ _ _ _ (fly_congr fun _ l => k)
  · have : (fun _ => none) <$> signGv C.t i (C.pool g key) (C.ts d) (C.mu g d key) (C.w g d key, 0) = .ask
        (.offsets C.t.row (g (.a key.rho)) (C.mu g d key) (tildes (C.pool g key) (C.ts d) (C.w g d key))) fun pick =>
        let c (τ : ℕ) : Option Shared.Gauss.Chal := (pick τ).map (·.c); let live := (C.ts d).filter (c · ≠ none)
        if live ≠ [] then noPool (openChecked C.t i (gvPoints C.t (C.pool g key).maskedKey c live) (.testValue c) >>= signAcc C.t i c live)
        else .fail := congrArg _ (funext fun pick => by
          show ((require _).bind _).bind _ = _
          simp only [require_bind, ite_bind, fail_bind]; rfl)
    show C.Does g i d (PartySteps.head g (_ <$> signGv ..)) (PartySteps.asks g (_ <$> signGv ..))
    rw [this]
    show C.Does g i d (PartySteps.head g (if C.live g d key ≠ [] then _ else _)) (_ :: PartySteps.asks g (if C.live g d key ≠ [] then _ else _))
    split_ifs with h1
    · exact (Crowd.Does.wave6 h hn h1).of_eq _ _ _ _ (fly_congr fun _ l => k)
    · exact .fail (by simp [PartySteps.asks])
  · exact (Crowd.Does.wave7 h hn).of_eq _ _ _ _ (fly_congr fun _ l => k)
  · have : (fun _ => none) <$> signEnd (C.c g d key) (C.live g d key) (C.acc g d key) =
        if C.taken g d key ≠ [] then (.send (C.zSent g d key) fun _ _ => .fail : PostCommit G (Option ReadyBatch)) else .fail := by
      show ((require (C.taken g d key ≠ [])).bind _).bind _ = _
      simp only [require_bind, ite_bind, fail_bind]; rfl
    show C.Does g i d (PartySteps.head g (_ <$> signEnd ..)) (PartySteps.asks g (_ <$> signEnd ..))
    rw [this]; split_ifs with h1
    · exact .wave8 h hn h1
    · exact .fail nofun
  · exact .fail nofun
theorem Crowd.does : C.Does g i d ((C.flow g i d).head g) ((C.flow g i d).asks g) := by
  rcases h : C.t with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
  exacts [does_make g C i d h, does_batch g C i d h, does_hand g C i d h]
end MoulinMajority.Adaptive
