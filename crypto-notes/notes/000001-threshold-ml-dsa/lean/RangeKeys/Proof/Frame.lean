import RangeKeys.Proof.Plan
import Common.Hops.Proof.On
import Common.Hops.Proof.TableName
import Common.Tools.Prog
/-! # Each game of the plan as one program on needs

All games run `core`, a program whose calls are the needs of the steps and calls of `H`. They differ in the host that
answers these calls. On each path `core` asks for openings and responses only where an honest dealer stands. -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z Z' σ τ α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

abbrev Wants (G : Setting) : Need G ⊕ Bytes → Type := Two Need.Ans fun _ => Out
def wantH (x : Bytes) : Prog _ (Wants G) Out := call (Sum.inr x)
def wants (k : Pairs G) : (x : Need G ⊕ Party G × Bytes) → Prog _ (Wants G) (Below G x)
  | .inl y => call (Sum.inl y)
  | .inr y => (G.Γ.sign (k y.1).2 y.2).via wantH
/-- The run at the matrix `a`, with the verdict `Core`. -/
def core (a : Rho × Mat) (byMu : Bool) (𝒜 : Adversary G) : Prog _ (Wants G) Bool := do
  let k ← each G.N fun _ => G.Γ.keygen.via wantH
  let r ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (wants k)
  (fun x => decide (Core byMu a r.1 x r.2)) <$> (facts a (fun j => (k j).1) r.1).via wantH
def serving (h : Bytes → Under R' V Out) (meet : Meet G R' V σ) (A : Mat) :
    (y : Need G ⊕ Bytes) → σ → Under R' V (Wants G y × σ)
  | .inl y, u => meet A y u
  | .inr x, u => (·, u) <$> h x
theorem serve_wantH (h : Bytes → Under R' V Out) (meet : Meet G R' V σ) (A : Mat) (p : P α) (u : σ) :
    (p.via wantH).serve (serving h meet A) u = (·, u) <$> p.via h := by
  rw [serve_via, ← serve_still]; congr 1; funext x s; exact serve_call ..
theorem serve_keys (h : Bytes → Under R' V Out) (meet : Meet G R' V σ) (A : Mat) (u : σ) :
    (each G.N fun _ => G.Γ.keygen.via wantH).serve (serving h meet A) u = (·, u) <$> each G.N fun _ => G.Γ.keygen.via h := by
  rw [← via_each, serve_wantH, via_each]
theorem judged_run (ν : (z : Z) → PMF (V z)) (h : Bytes → Under R' V Out) (start : σ) (meet : Meet G R' V σ) (byMu : Bool)
    (𝒜 : Adversary G) : (judged ν h start meet byMu).run 𝒜 () = aside ν (sample (unif _) >>= fun a =>
      Prod.fst <$> (core a byMu 𝒜).serve (serving h meet a.2) start) := by
  unfold Layer.run; congr 1
  simp only [core, serve_seq, serve_keys, serve_map, serve_wantH, bind_map_left, _root_.map_bind, Functor.map_map]
  refine (Law.bind_assoc ..).trans (congrArg _ (funext fun a => (Law.bind_assoc ..).trans (congrArg _ (funext fun k => ?_))))
  have e1 : (fun x s => (wants k x).serve (serving h meet a.2) s) = meetAll h meet a.2 k := by
    funext x s; rcases x with y | y
    · exact serve_call ..
    · exact serve_wantH ..
  have e2 := serve_abs (fun s : State G × σ => ((a, k), s)) (h := Law.nest (host a) (meetAll h meet a.2 k))
    (h' := (judged ν h start meet byMu).host) (fun _ _ => rfl) (𝒜 (a, fun j => (k j).1)) (.empty, start)
  rw [serve_via, e1, serve_serve_pair, bind_map_left]
  exact (congrArg (· >>= _) e2.symm).trans (bind_map_left ..)

/-! ## Boxes under private oracles -/
theorem box_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (s : τ) (h : (x : Q') → τ → Prog Z' V' (R' x × τ))
    {B : Caller R'} {p : Under R' V Bool} (e : B () = aside ν p) : (Hop.box ν' s h fun _ => True).chance B =
      (lazy (laws ν ν') (Prod.fst <$> p.serve (Hop.under V h) s) (fun _ => none) true).toReal := by
  let L : Layer Unit Nothing Unit Unit R' Bool :=
    ⟨Bool, Z, V, ν, fun _ => (fun b => ((), b)) <$> p, fun x => x.elim, fun _ b => pure b⟩
  have e' : B = L.run fun _ => pure () := by
    funext u; rw [e]; unfold Layer.run; congr 1
    simp only [L, bind_map_left, serve_pure, pure_bind, bind_pure]
  rw [e', Hop.box, comp_on, chance_on]; congr 3
  simp only [Hop.play, second, L, Common.via_pure, pure_bind, serve_map, Functor.map_map, serve_pure, decide_true,
    Bool.and_true, bind_pure_comp, map_pure]
theorem game_aside (Γ : Game Q R' α) (A) (ν : (z : Z) → PMF (V z)) {p : Under Nothing V Bool} (e : Γ.run A () = aside ν p) :
    Γ.chance A = (lazy ν (raise p) (fun _ => none) true).toReal := by rw [Game.chance, odds, e, fixed_aside]
/-- A bound at each matrix and each fixed table. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) 1 0 fun g => by simpa [Hop.fixed_pure] using h g
  simpa [lazy_pure] using this
theorem fixed_via' (g : (z : Z) → V z) (r : (x : Q) → Prog Z V (R x)) (g' : (x : Q) → R x)
    (e : ∀ x, fixed g (r x) = .pure (g' x)) (p : Prog Q R α) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (Hop.fixed_bind g (r x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_serve' (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (Hop.fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-! ## The calls that a program makes -/
/-- Each call on each path meets `ok`. -/
def Only (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only ok (k b)
  | .ask x k => ok x ∧ ∀ r, Only ok (k r)
variable {ok : Q → Prop} {ok' : Q' → Prop}
theorem only_bind {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only ok p) (l : Leaves P p)
    (hf : ∀ a, P a → Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret a => exact hf a l
  | draw _ k ih => exact fun b => ih b (hp b) (l b)
  | ask _ k ih => exact ⟨hp.1, fun b => ih b (hp.2 b) (l b)⟩
theorem only_seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Only ok p) (hf : ∀ a, Only ok (f a)) : Only ok (p >>= f) :=
  only_bind hp (RangeKeys.leaves_true p) fun a _ => hf a
theorem only_map {p : Prog Q R α} (f : α → β) (hp : Only ok p) : Only ok (f <$> p) := only_seq hp fun _ => trivial
theorem only_call {x : Q} (h : ok x) : Only ok (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem only_each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Only ok (f i)) : Only ok (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_seq (h 0) fun _ => only_seq (ih fun i => h i.succ) fun _ => trivial
theorem only_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (hp : Only ok p) (hr : ∀ x, ok x → Only ok' (r x)) :
    Only ok' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact only_seq (hr x hp.1) fun b => ih b (hp.2 b)
theorem only_true (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask _ k ih => exact ⟨trivial, ih⟩
theorem only_serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (ho : ∀ x s, I s → Only ok' (h x s))
    (hh : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) {s : σ} (hs : I s) : Only ok' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw _ k ih => exact fun b => ih b hs
  | ask x k ih => exact only_bind (ho x s hs) (hh x s hs) fun r hr => ih r.1 hr
/-- Hosts that agree on the calls that a program makes give one run. -/
theorem lawWith_only {h h' : (x : Q) → σ → PMF (R x × σ)} (e : ∀ x s, ok x → h x s = h' x s) {p : Prog Q R α}
    (hp : Only ok p) (s : σ) : lawWith h p s = lawWith h' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b (hp b) s)
  | ask x k ih =>
    show (h x s).bind _ = (h' x s).bind _
    rw [e x s hp.1]; exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)

/-- The key or nonce has a place with an honest dealer. -/
def Plan.Honest (π : Plan G) (w : Option ℕ) : Prop := ∃ i, (π.place w i).1 ∉ G.C
def Need.Valid : Need G → Prop
  | .openings _ π w _ => π.Honest (w.map (·.1))
  | .response _ π v _ _ => π.Honest (some v) ∧ π.Honest none
  | _ => True
variable {E : Fin G.f ↪ Party G} {w : ℕ} {a : Rho × Mat} {s : State G}
theorem Inv.honest (hG : G.Fit E w) (h : Inv a s) {κ l π} (e : (s.proc κ l).plan = some π) (u : Option ℕ) : π.Honest u :=
  hG.some_honest (Plan.dealer_inj (h.plan_ok e).2.1 u)
theorem only_respond {s : State G} {κ l π v c} (h : π.Honest (some v) ∧ π.Honest none) :
    Only Need.Valid (respond s κ l π v c) := by
  unfold respond; split
  · exact only_map _ (only_call h)
  · trivial
theorem only_pads (κ : Fin G.U) (π : Plan G) (u ops) : Only Need.Valid (pads κ π u ops) :=
  only_seq (only_each fun _ => only_call trivial) fun _ => trivial
theorem act_valid (hG : G.Fit E w) (h : Inv a s) (κ l) (x : Ask G) : Only Need.Valid (act s κ l a x) := by
  cases x with
  | deal =>
    simp only [act]; split
    · trivial
    · exact only_seq (only_each fun _ => only_call trivial) fun _ => only_seq (only_each fun _ => only_call trivial) fun _ => trivial
  | take i =>
    simp only [act]; split
    · exact only_seq (only_each fun _ => only_call trivial) fun _ => trivial
    · trivial
  | give i cm => trivial
  | echoDeal d => trivial
  | spares =>
    simp only [act]; split
    · split
      · refine only_seq (only_each fun _ => only_each fun _ => ?_) fun _ => trivial
        split
        · exact only_call trivial
        · trivial
      · trivial
    · trivial
  | echoPlan π => trivial
  | openKey =>
    simp only [act]; split
    · split
      · rename_i e _; exact only_map _ (only_call (h.honest hG e none))
      · trivial
    · trivial
  | vouch ops terms =>
    simp only [act]; split
    · split
      · exact only_seq (only_pads ..) fun _ => trivial
      · trivial
    · trivial
  | request v msg sum =>
    simp only [act]; split
    · split
      · exact only_seq (only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => trivial) fun _ => trivial
      · trivial
    · trivial
  | «open» v =>
    simp only [act]; split
    · split
      · rename_i e _ _; exact only_map _ (only_call (h.honest hG e (some v)))
      · trivial
    · trivial
  | answer v ops =>
    simp only [act]; split
    · split
      · rename_i e _ _
        have ho := And.intro (h.honest hG e (some v)) (h.honest hG e none)
        cases (s.proc κ l).known v with
        | some c => exact only_respond ho
        | none =>
          refine only_seq (only_pads ..) fun o => ?_
          cases o with
          | none => trivial
          | some pad =>
            refine only_seq (only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => trivial) fun c => ?_
            split
            · exact only_respond ho
            · trivial
      · trivial
    · trivial
theorem core_valid (hG : G.Fit E w) (a : Rho × Mat) (byMu : Bool) (𝒜 : Adversary G) :
    Only (Sum.elim Need.Valid fun _ => True) (core a byMu 𝒜) := by
  have hH {α : Type} (p : P α) : Only (Sum.elim Need.Valid fun _ => True) (p.via (wantH (G := G))) :=
    only_via (only_true p) fun _ _ => only_call trivial
  refine only_seq (only_each fun _ => hH _) fun k => only_seq (only_via (ok := Sum.elim Need.Valid fun _ => True)
    (only_serve (I := Inv a) (fun x s hs => ?_) (fun x _ h => leaves_mono (host_inv x h) fun _ => And.left) _ inv_empty)
    fun x hx => ?_) fun _ => only_map _ (hH _)
  · cases x with
    | hash x => exact only_map _ (only_call trivial)
    | commit e op => exact only_map _ (only_call trivial)
    | ask κ l x =>
      simp only [host]; split
      · trivial
      · exact only_via (act_valid hG hs κ l x) fun _ h => only_call h
    | sign i m =>
      simp only [host]; split
      · exact only_map _ (only_call trivial)
      · trivial
  · rcases x with y | y
    · exact only_call hx
    · exact hH _
end RangeKeys
