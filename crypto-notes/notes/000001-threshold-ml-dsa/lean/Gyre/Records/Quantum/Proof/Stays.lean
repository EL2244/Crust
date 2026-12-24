import Gyre.Records.Quantum.Proof.StaysCount
import Gyre.Records.Proof.TypedSame
/-! # The solvers are circuits around the adversary's own -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay Stays Plainly Frugal aside_closed aside_then stays_of maps serve_closed)
open Gyre.Keyed.Typed.Lifted.Busy (closed')
open Gyre.Engine (askOnline aside_beside serve_beside layer_of)
variable {p : Setup} {π : Primitives}

variable [Inhabited π.kem.EK] (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (H : Bytes → Out) (E : Rho → Mat)

/-! ## The layers for any suite, and any call that the hook makes -/
section Any
variable (Γ : Suite) {G : Type} {RG : G → Type} (ask : List Fq × Bytes → Prog G RG (List (List Fq)))
def simOf : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig) :=
  ⟨Seeds p.N π × Mem p π, Side p π, Side.Out, Side.law, fun z => pure (z.public, z, .empty),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> respond s.1 enc mat Γ H E x s.2, fun a _ => pure a⟩
def lateAny (g N : ℕ) : Layer (Seeds p.N π) (RL (kinds p π)) (Digest × Bytes × Sig) Online.Key RG (Bytes × Sig) :=
  ⟨(Online.Key × Public p.N π × Late.Draws (kinds p π)) × Late.State (kinds p π) × Late.Script (kinds p π) × ℕ, Late.In (kinds p π),
    Late.In.Out, Late.In.law,
    fun pk => closed (seeds π) >>= fun z => (fun ω => (z, (pk, z.public, ω), ⟨[], [], [], [], [], []⟩, [], 0)) <$> sample (unif (Late.Draws (kinds p π))),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Late.answer (format mat s.1.2.1) Γ H E (Late.planted Γ H E g N s.1.1.1.1 s.1.1.2 ask) s.1.2.2 x s.2,
    fun a _ => pure a.2⟩
def onlineOf (g N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) Online.Key RG (Bytes × Sig) :=
  let L := (simOf enc mat H E Γ).comp (lateAny mat H E Γ ask g N)
  ⟨L.σ, Both p π ⊕ Column p, Wide.Out, fun | .inl y => L.ν y | .inr _ => unif Long,
    fun pk => gathered (L.first pk), fun x s => gathered (L.host x s), fun a s => gathered (L.last a s)⟩
def clientOf (NG N : ℕ) : Layer (Public p.N π) (RT p π) (Digest × Bytes × Sig) (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop :=
  ⟨Public p.N π × State p π × Prop, In p π, In.Out, In.law, fun k => pure (k, k, ⟨[], [], [], [], []⟩, False),
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Givers.marked enc mat Γ H E s.1 x s.2, fun a s => closed (ruling H E NG N (a, s.2))⟩
/-- The forger that draws the seeds and plays the late game under the simulator. -/
def forgerOf (g N : ℕ) (𝒜 : Adversary p π) (pk : Online.Key) : Prog G RG (Bytes × Sig) := closed (seeds π) >>= fun z =>
  (·.2.1.2) <$> Late.play (format mat z.public) Γ H E (Late.planted Γ H E g N pk.1.1 pk.2 ask) ([], 0) (simulator z enc mat Γ H E 𝒜)
theorem simOf_run (𝒜 : Adversary p π) (z) : (simOf enc mat H E Γ).run 𝒜 z = simulator z enc mat Γ H E 𝒜 :=
  aside_beside Side.law (fun z => respond z enc mat Γ H E) (𝒜 z.public) z .empty id
theorem late_run (g N : ℕ) (B : Seeds p.N π → Late.Adversary (kinds p π)) (pk) :
    (lateAny mat H E Γ ask g N).run B pk = closed (seeds π) >>= fun z =>
      (·.2.1.2) <$> Late.play (format mat z.public) Γ H E (Late.planted Γ H E g N pk.1.1 pk.2 ask) ([], 0) (B z) := by
  unfold Layer.run lateAny
  rw [LawfulMonad.bind_assoc, aside_closed]
  exact congrArg _ (funext fun z => congrArg (Prog.draw (unif (Late.Draws (kinds p π)))) (funext fun ω =>
    (aside_beside Late.In.law (fun k : Online.Key × Public p.N π × Late.Draws (kinds p π) =>
      Late.answer (format mat k.2.1) Γ H E (Late.planted Γ H E g N k.1.1.1 k.1.2 ask) k.2.2) (B z) (pk, z.public, ω) _ (·.2)).trans
    (Functor.map_map (ω, ·) (fun x : Late.Draws (kinds p π) × (Digest × Bytes × Sig) × Late.State (kinds p π) × Late.Script (kinds p π) × ℕ => x.2.1.2) _).symm))
theorem client_run (NG N : ℕ) (𝒜 : Adversary p π) : (clientOf enc mat H E Γ NG N).run 𝒜 = Givers.client enc mat Γ H E NG N 𝒜 := by
  funext k
  unfold Layer.run clientOf Givers.client
  rw [pure_bind, serve_beside, bind_map_left]
  refine (aside_then In.law _ (ruling H E NG N)).trans (congrArg _ (funext fun ⟨⟨a, m, σ⟩, s, b⟩ => ?_))
  dsimp only [ruling]
  generalize List.find? _ s.disk = o
  rcases o with _ | ⟨k, _⟩ <;> rfl
theorem client_point (NG N : ℕ) : Law.Pointwise Sum.isLeft (Sum.elim (fun _ => false) fun _ => true) 1
    (clientOf (p := p) (π := π) enc mat H E Γ NG N).host := by
  rintro (x | x) s hx
  swap; · cases hx
  have one (y : In p π) : Law.Plain (Sum.elim (fun _ => false) fun _ => true) (Typed.ask y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases x
  case nonce => exact ⟨.ret (0 : Digest), trivial, rfl⟩
  all_goals exact ⟨_, one _, rfl⟩
theorem plain_calls {Z γ : Type} {V : Z → Type} {o o' : Z → Bool} {c : Prog Z V γ} {n} (h : Law.Plain o c n) : c.Calls o' n :=
  Gyre.Keyed.Typed.Lifted.Load.plain h
/-- The mark costs no call. -/
theorem marked_calls {o n k x} {s : State p π × Prop} (h : (answer enc mat Γ H E k x s.1).Calls o n) : (Givers.marked enc mat Γ H E k x s).Calls o n :=
  Calls.of_map (Givers.same p π enc mat Γ H E k x s ▸ h)
theorem client_stays (NG N : ℕ) : Stays Sum.isLeft (Givers.client enc mat Γ H E NG N) (clientOf (p := p) (π := π) enc mat H E Γ NG N) 1 (busy p) := by
  refine stays_of (fun 𝒜 k => by rw [client_run]; exact Prog.Same.refl _) (client_point enc mat H E Γ NG N) (fun _ => trivial) (fun x s hx => ?_)
    fun _ _ => closed' _ _
  rcases x with x | mv
  exacts [(hx rfl).elim, .map (marked_calls enc mat H E Γ (busy_drive ..))]
theorem online_frugal (g N : ℕ) :
    Frugal Sum.isLeft (forgerOf enc mat H E Γ ask g N) (onlineOf (p := p) (π := π) enc mat H E Γ ask g N) 5 (spent p) := by
  let L' := lateAny (p := p) (π := π) mat H E Γ ask g N
  let L := (simOf (p := p) (π := π) enc mat H E Γ).comp L'
  have less {γ : Type} {u : Prog (G ⊕ Both p π) (Two RG Both.Out) γ} {n}
      (h : u.Calls Sum.isRight n) (t) : (u.serve cached t).Calls Sum.isRight n := by
    simpa using Calls.serve (k := 1) (by
      rintro (y | y | y) s
      · exact .map (.call_zero rfl _)
      · exact .map (.call_one _)
      · cases y
        case pad => simp only [cached]; generalize Option.filter _ s = o; cases o; exacts [.map (.call_one _), trivial]
        all_goals exact .map (.call_one _)) h t
  have r {γ : Type} {u : Prog (G ⊕ Late.In (kinds p π)) (Two RG Late.In.Out) γ} {n}
      (h : u.Calls Sum.isRight n) : (right (V₀ := Side.Out (p := p) (π := π)) u).Calls Sum.isRight n := by
    induction u generalizing n with
    | ret => trivial
    | draw l k ih => exact fun b => ih b (h b)
    | ask y k ih => rcases y with y | y <;> exact ⟨h.1, fun v => ih v (h.2 v)⟩
  let f (s : L'.σ) : (y : Late.In (kinds p π) ⊕ Side p π) → Prog (G ⊕ Both p π) (Two RG Both.Out)
      (Two Late.In.Out Side.Out y) := fun
    | .inl y => Prod.fst <$> L'.inner Side.Out (.inl (.inl y)) s
    | .inr y => call (R := Two _ Both.Out) (.inr (.inl y))
  have hl (s y) : (f s (.inl y) = call (R := Two _ Both.Out) (.inr (.inr y)) ∨
      ∃ sid d u i l, ∃ _ : y = .pad none sid d u i l, ∀ u, f s (.inl (.pad none sid d u i l)) = pure (0 : Fq)) ∧
      L'.inner Side.Out (.inl (.inl y)) s = (·, s) <$> f s (.inl y) := by
    rcases y with _ | _ | _ | _ | ⟨_ | _, sid, d, u, i, l⟩ <;> try exact ⟨.inl rfl, rfl⟩
    by_cases c : (i, sid) ∈ s.2.1.disclosed ∨ (l, sid) ∈ s.2.1.disclosed
    · simp only [f, L', Layer.inner, lateAny, Late.answer, if_pos c]; exact ⟨.inl rfl, rfl⟩
    · simp only [f, L', Layer.inner, lateAny, Late.answer, if_neg c]; exact ⟨.inr ⟨_, _, _, _, _, rfl, fun _ => by rw [if_neg c]; rfl⟩, rfl⟩
  have e {γ : Type} (s) (c : Tabs p π γ) : (lift c).serve (L'.inner Side.Out) s = (·, s) <$> c.via (f s) := by
    induction c using Prog.induction_do with
    | hp a => rfl
    | hs δ l k ih => exact congrArg (Prog.draw l) (funext ih)
    | hc y k ih =>
      simp only [lift] at ih ⊢
      rw [via_bind, via_call, serve_seq, via_bind, via_call, _root_.map_bind]
      rcases y with y | y
      · erw [serve_call, (hl s y).2, bind_map_left]; exact congrArg _ (funext ih)
      · exact congrArg (Prog.ask _) (funext ih)
  have few {γ : Type} (s t) {c : Tabs p π γ} (h : Few (f s) c 5) : (((lift c).serve (L'.inner Side.Out) s).serve cached t).Calls Sum.isRight 5 := by
    rw [e, Common.serve_map]; exact (plain_calls (h t)).map
  refine ⟨fun 𝒜 pk => ?_, ?_, fun _ => .map (less ?_ _), fun x s hx => ?_, fun _ _ => trivial⟩
  · rw [show forgerOf enc mat H E Γ ask g N 𝒜 pk = L.run 𝒜 pk by rw [Hop.run_comp, late_run]; simp only [simOf_run]; rfl]
    exact gathered_same L.ν (fun _ _ _ _ _ _ => rfl) _ _ _ 𝒜
  · rintro (x | x) s hx
    swap; · cases hx
    refine ⟨Prod.fst <$> ((look s.1.1 0 False False True s.1.2 x).via (f s.2)).serve cached none,
      (plain_map _).2 (few_look (fun _ => rfl) (fun y => (hl s.2 y).1) _ _ _ _ _ _ _ none), ?_⟩
    have e' : L.host (.inl x) s = (·, s) <$> (look s.1.1 0 False False True s.1.2 x).via (f s.2) := by
      show Law.nest _ _ _ _ = _
      simp only [Law.nest, simOf, respond]
      erw [Common.serve_map, Common.serve_map, e]
      exact ((congrArg _ (maps ..)).trans (maps ..)).trans (maps ..)
    refine (congrArg gathered e').trans ?_
    unfold gathered
    erw [Common.serve_map]
    exact (maps ..).trans (maps Prod.fst (·, s) _).symm
  · refine Calls.mono (a := 0) ?_ (Nat.zero_le _)
    exact (r ((closed' _ 0).bind (b := 0) fun _ => .map (.sample _ _))).bind (b := 0) fun _ => trivial
  · rcases x with x | mv
    · exact (hx rfl).elim
    let P : Tariff p π := ⟨_, _, _, _, _, _, Sum.isRight, 7 * Late.Load.whole p (2 ^ 24), L'.inner Side.Out, cached,
      fun mv s t h => less (r (Late.Load.answer_whole _ _ _ _ (by omega) (format_calls mat _) _ _ mv _ h).map) t,
      fun _ _ _ _ _ _ _ s t => few s t (few_look (fun _ => rfl) (fun y => (hl s y).1) _ _ _ _ _ _ _),
      fun _ s t => few s t ((few_side (fun _ => rfl) _).map _).mono⟩
    have w : 7 * Late.Load.whole p (2 ^ 24) * 1 + 5 * (3 * busy p) ≤ spent p := by
      simp only [Late.Load.whole, busy, spent]; nlinarith [Nat.zero_le p.N]
    have := ((Load.mimic (P := P) s.1.1 enc mat Γ H E mv s.1.2).map (f := fun r => (r.1, s.1.1, r.2)) s.2 none).mono w
    refine .map ?_
    erw [Common.serve_map]
    exact this.map
end Any
theorem staysQuantum : StaysQuantum := by
  intro p π _ _ enc mat H E NG N L W
  refine ⟨fun g => (online_frugal enc mat H E gyre askOnline g N).stays, client_stays enc mat H E gyre NG N,
    ((Engine.staysQuantum p H E 0 N).2.2 L).1, ((Engine.staysQuantum p H E 0 N).2.2 L).2, fun i => ?_, fun i l => ?_⟩
  · have e : ∃ (σ : Type) (s₀ : σ) (key : π.sig.PK → Seeds p.N π → Public p.N π)
        (host : π.sig.PK → Seeds p.N π → (x : Service p.N π) → σ → Prog (Empty ⊕ Bytes) (Two Nil fun _ => Option π.sig.Sig) (x.Reply × σ))
        (last : Prop × σ → Prog (Empty ⊕ Bytes) (Two Nil fun _ => Option π.sig.Sig) (Bytes × π.sig.Sig)), ∀ (B : Client p.N π) vk, forger p.C B i vk =
        closed (seeds π) >>= fun z => (B (key vk z)).serve (σ := σ) (host vk z) s₀ >>= last := ⟨_, _, _, _, _, fun _ _ => rfl⟩
    obtain ⟨σ, s₀, key, host, last, e⟩ := e
    obtain ⟨L', z, h⟩ := layer_of (fun vk => (vk, ·) <$> closed (seeds (n := p.N) π)) (fun k => key k.1 k.2) s₀ (fun k => host k.1 k.2) fun _ => last
    exact ⟨L', z, fun B => by rw [h]; funext vk; dsimp only; rw [e, bind_map_left]⟩
  · let X := π.kem.EK × π.kem.CT × Key
    let Y := Tag π.seats → π.kem.CT × Key
    have e : ∃ (key : X → Seeds p.N π → Y → Public p.N π) (host : X → Seeds p.N π → Y → (x : Service p.N π) → Book p.N π →
        Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Key) (x.Reply × Book p.N π)), ∀ (B : Client p.N π) x, distinguisher p.C B i l x =
        closed (seeds π) >>= fun z => closed (each (π.seats * 2) fun _ => π.kem.encaps x.1) >>= fun y =>
          (B (key x z y)).serve (host x z y) Book.empty >>= fun r => pure r.1 := ⟨_, _, fun _ _ => rfl⟩
    obtain ⟨key, host, e⟩ := e
    obtain ⟨L', z, h⟩ := layer_of (fun x : X => closed (seeds (n := p.N) π) >>= fun z => (x, z, ·) <$> closed (each (π.seats * 2) fun _ => π.kem.encaps x.1))
      (fun k => key k.1 k.2.1 k.2.2) Book.empty (fun k => host k.1 k.2.1 k.2.2) fun _ r => pure r.1
    exact ⟨L', z, fun B => by rw [h]; funext x; simp only [e, LawfulMonad.bind_assoc, bind_map_left]⟩
end Gyre.Records.Typed.Lifted
