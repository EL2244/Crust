import Gyre.Async.Quantum.Proof.Attackers.Online
import Gyre.Async.Quantum.Proof.Attackers.SimReal
import Gyre.Async.Quantum.Proof.Attackers.StockIdeal
import Gyre.Async.Quantum.Proof.Attackers.TwoTools
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {G β Q X J Z Y : Type} {RG : G → Type} {R : Q → Type} {W : Z → Type}
theorem beside_map (tr : (x : Ask) → Common.Prog G RG x.Reply) (f : Y → β) (q : Common.Prog (Ask ⊕ Z) (Two Ask.Reply W) Y) :
    routeBeside tr (f <$> q) = f <$> routeBeside tr q := by
  simp only [routeBeside, _root_.Quantum.serve_map, Functor.map_map]
theorem beside_entry [Zero Y] (tr : (x : Ask) → Common.Prog G RG x.Reply) {s : Finset X}
    {get : s → Common.Prog (Ask ⊕ Z) (Two Ask.Reply W) Y} {get'} (h : ∀ z, routeBeside tr (get z) = get' z) (y : X) :
    routeBeside tr (entry s get y) = entry s get' y := by
  unfold entry; split
  exacts [h _, rfl]
theorem beside_pass (hash : Hash RG) (b : Bool) (x : Bytes) :
    routeBeside (passing hash b) (pass askHash false x) = (pass hash b x : Common.Prog (G ⊕ Z) (Two RG W) _) := by
  cases b
  · show Prod.fst <$> (up ((·, ()) <$> hash x)).bind _ = up (hash x)
    simp only [up_map, ← bind_eq, bind_map_left, _root_.map_bind]
    exact bind_ret _
  · rfl
structure Fit (o : Q → Bool) (K : ∀ {G : Type} {RG : G → Type}, X → ℕ → Hash RG → Keeps R RG)
    (sim : X → (Public → Coin.Prog Q R Forgery) → User) (M : ℕ) : Prop where
  via : ∀ S a, ∃ K₀ : Keeps R Ask.Reply, (∀ u, Above K₀ o isK 1 (M * a) (Nat.card K₀.Z) (fun 𝒜 => ∀ u, (𝒜 u).Calls (!o ·) a)
      (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => ofCoins (sim S 𝒜 u)) ∧
    ∀ (G β : Type) (RG : G → Type) (hash : Hash RG) mark n P view (F : (Public → Coin.Prog Q R Forgery) → Common.Prog G RG β),
      BuiltTwo (I := Public) (α := Forgery) (K₀.via (passing hash)) o mark 1 n P view F → BuiltTwo (K S a hash) o mark 1 n P view F
variable {o : Q → Bool} {K : ∀ {G : Type} {RG : G → Type}, X → ℕ → Hash RG → Keeps R RG}
  {sim : X → (Public → Coin.Prog Q R Forgery) → User} {M : ℕ} (Ex : Game.Rho → Arith.Mat)
theorem Fit.solver (h : Fit o K sim M) {hash : Hash RG} (hh : ∀ y, Law.Plain (fun _ => true) (hash y) 1)
    {f c l l' : ℕ} (hc : 1 ≤ c) {F : J → User → Common.Prog G RG β} (hF : ∀ j, RunsInto isK (passing hash) f c l l' (F j)) :
    Solver o K hash fun S j 𝒜 => F j (sim S 𝒜) := by
  refine ⟨f + l + (c + l') * M, fun S j a => ?_⟩
  obtain ⟨K₀, up, via⟩ := h.via S a
  refine via _ _ _ _ _ _ _ _ _ ((below_into up le_rfl (hF j) (plain_passing hh) hc).mono ?_ fun _ v => v)
  nlinarith [Nat.zero_le (f * a), Nat.zero_le (l * a), Nat.zero_le ((c + l') * M)]
theorem plain_hashP (y) : Law.Plain (fun _ => true) (hashP y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
theorem into_routed {hash : Hash RG} {F : (In → Coin.Prog Arith.Call Arith.Call.Reply Forgery) → Common.Prog G RG β}
    (h : RunsInto isC (passC hash) 0 1 0 0 F) (hh : ∀ y, Bills (hash y) 1 fun _ => True) (i : ℕ) :
    RunsInto isK (passing hash) (0 + 1 * 0) (1 * 4) (1 * 0 + 0) (1 * 0) fun 𝒮 : User =>
      F fun u => routed Ex 𝒮 i u.1 u.2.1 u.2.2.1 u.2.2.2 :=
  RunsInto.comp (once_routed Ex i) h le_rfl (by rintro b (x | _ | _) hx; exacts [pays_halting hh b x, trivial, trivial])
    (by rintro b₁ b₂ (x | _ | _ | _ | _ | _) hx
        exacts [route_halting (fun _ _ => rfl) _ _ _, (nomatch hx), (nomatch hx), (nomatch hx), (nomatch hx), (nomatch hx)])
theorem calls_closed {α : Type} (p : Common.Prog Empty (fun _ => Unit) α) (n : ℕ) : p.Calls (fun _ => true) n := by
  induction p with
  | ret a => trivial
  | draw μ k ih => exact ih
  | ask x k ih => exact x.elim
theorem into_drawn (H : Bytes → Common.Out) {Y Y' σ : Type} (μ : PMF Y) (μ' : PMF Y') (pk : Y → Gyre.Online.Key) (s : σ)
    (h : Y → Y' → (x : Up) → σ → Common.Prog Empty (fun _ => Unit) (Down x × σ))
    (g : Y → Y' → (Common.Bytes × Common.Sig) × σ → Common.Prog Empty (fun _ => Unit) β) (E) :
    RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 fun q : In → Coin.Prog Arith.Call Arith.Call.Reply Forgery =>
      back (Common.sample μ >>= fun y => Common.sample μ' >>= fun y' =>
        (toOnline H E (curry q) (pk y)).serve (h y y') s >>= g y y') :=
  into_online H (Common.sample μ >>= fun y => Common.sample μ' >>= fun y' => pure (y, y')) (fun y => pk y.1) s
    (fun y => h y.1 y.2) (fun y => g y.1 y.2) (calls_closed _ _) (fun _ _ _ => calls_closed _ _) (fun _ _ => calls_closed _ _) E
theorem via_eq {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Common.Prog Q' R' (R x))
    (p : Common.Prog Q R α) : p.via g = (pure () >>= fun _ => p.serve (fun x (_ : Unit) => (·, ()) <$> g x) () >>=
      fun r => pure r.1) := by
  rw [pure_bind]
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Common.Prog.draw μ) (funext ih)
  | ask x k ih =>
    change (g x >>= _) = ((_ <$> g x) >>= _ : Common.Prog _ _ _) >>= _
    rw [bind_map_left, LawfulMonad.bind_assoc]
    exact bind_congr ih
attribute [local irreducible] toOnline
theorem into_toStock (H : Bytes → Common.Out) (L : ℕ) (pk : Gyre.Online.Key) :
    RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 fun q : In → Coin.Prog Arith.Call Arith.Call.Reply Forgery =>
      back (Gyre.Online.toStock (.plain H Ex) L (toOnline H Ex (curry q)) pk) := by
  simp only [Gyre.Online.toStock, via_eq]
  refine into_online H (pure ()) (fun _ => pk) () _ (fun _ r => pure r.1) trivial ?_ (fun _ _ => trivial) Ex
  rintro - (y | ⟨d, m⟩) -
  · exact y.elim
  · exact Common.Prog.Calls.map (Common.Prog.Calls.map (Gyre.Online.calls_simulated (o := fun _ => true)
      (hash := fun x => pure (H x)) (fun _ => trivial) L _ _ (Common.Prog.Calls.call_one _) _))
theorem into_toMlwe (H : Bytes → Common.Out) (strong : Bool) (L r : ℕ) (pk : Gyre.Online.Key) :
    RunsInto isC (passC fun x => pure (H x)) 0 1 0 0 fun q : In → Coin.Prog Arith.Call Arith.Call.Reply Forgery =>
      back (Gyre.Online.toMlwe (.plain H Ex) strong L (toOnline H Ex (curry q)) r pk.1 pk.2) := by
  simp only [Gyre.Online.toMlwe, Gyre.Online.play]
  exact into_drawn H _ _ (fun s => (pk.1, Common.image pk.1.2 s)) _ _ _ Ex
theorem Fit.placed (h : Fit o K sim M) (H : Bytes → Common.Out) : Placed Ex H o K sim := fun L =>
  ⟨h.solver (hash := fun x => pure (H x)) (fun _ => trivial) (by omega) fun j : ℕ × Gyre.Online.Key =>
      into_routed Ex (into_toStock Ex H L j.2) (fun _ => trivial) j.1,
    fun strong => h.solver (hash := fun x => pure (H x)) (fun _ => trivial) (by omega) fun j : ℕ × ℕ × Gyre.Online.Key =>
      into_routed Ex (into_toMlwe Ex H strong L j.2.1 j.2.2) (fun _ => trivial) j.1⟩
theorem Fit.forged (h : Fit o K sim M) : Hiders Ex o K sim Game.forged :=
  h.solver plain_hashP (by omega) fun j : ℕ × Com × Vec 6 Fq => hide_forged Ex j.1 j.2.1 j.2.2
theorem Fit.marked (h : Fit o K sim M) : Hiders Ex o K sim Strong.marked :=
  h.solver plain_hashP (by omega) fun j : ℕ × Com × Vec 6 Fq => hide_marked Ex j.1 j.2.1 j.2.2
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out)
namespace Ideal
open Gyre.Async.Digests Gyre.Async.Rule
theorem ans_via (S a) (hash : Hash RG) (t : List (Dealing L) × Bool) (x) :
    (keeps p S a hash).ans t x = ((kept p S a).via (passing hash)).ans t x := by
  rcases x with (x | _ | x | x) | x | _
  · simp only [kept, keeps]
    split <;> first | rfl | (rw [beside_map, beside_entry _ fun _ => rfl]; rfl)
  · rfl
  · exact (beside_pass hash t.2 x).symm
  · rfl
  · simp only [kept, keeps]
    rw [beside_map, beside_entry _ fun _ => rfl]; rfl
  · rfl
theorem fit_sim : Fit oracle (keeps p) (fun S 𝒜 => p.sim H S (wrap p 𝒜)) (1792 + p.NC) :=
  ⟨fun S a => ⟨kept p S a, fun u => above_sim p H S u a, fun _ _ _ hash _ _ _ _ _ b =>
    b.congr id (fun _ v => v) fun t x _ => ans_via p S a hash t x⟩⟩
theorem fit_marker : Fit oracle (keeps p) (fun S 𝒜 => Strong.marker p H S (wrap p 𝒜)) (1792 + p.NC) :=
  ⟨fun S a => ⟨kept p S a, fun u => above_marker p H S u a, fun _ _ _ hash _ _ _ _ _ b =>
    b.congr id (fun _ v => v) fun t x _ => ans_via p S a hash t x⟩⟩
theorem made : Made L := fun p H Ex => ⟨(fit_sim p H).forged Ex, (fit_sim p H).placed Ex H, (fit_marker p H).marked Ex⟩
end Ideal
namespace Real
open Gyre.Async.Hashed hiding Call Adv Inputs
theorem ans_via (S : Hashed.Inputs L) (a) (hash : Hash RG) (t : Unit × Bool) (x) :
    (keeps S a hash).ans t.2 x = ((kept S a).via (passing hash)).ans t x := by
  rcases x with _ | x | x | _
  · simp only [kept, keeps]
    rw [beside_map, beside_entry _ fun _ => rfl]; rfl
  · simp only [kept, keeps]
    rw [beside_entry _ fun _ => rfl]; rfl
  · exact (beside_pass hash t.2 x).symm
  · rfl
theorem fit_sim : Fit oracle keeps (Hashed.sim p H) (1792 + p.NC) :=
  ⟨fun S a => ⟨kept S a, fun u => above_sim p H S u a, fun _ _ _ hash _ _ _ _ _ b =>
    b.congr Prod.snd (fun _ _ => trivial) fun t x _ => ans_via S a hash t x⟩⟩
theorem made : Made L := fun p H Ex => ⟨(fit_sim p H).forged Ex, (fit_sim p H).placed Ex H⟩
end Real
theorem made : Ideal.Made L ∧ Real.Made L := ⟨Ideal.made, Real.made⟩
end Gyre.Async.Quantum
