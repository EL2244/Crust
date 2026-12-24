import Cost.Proof.Flurry.Endings
/-! # Flurry on the machine: the named reductions as programs that play the parties -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Nilas (left aside_beside aside_mid)
open _root_.Flurry.Strong (readingAll)
variable {G : Setting} {F : Form} {Q Z α β κ : Type} {R : Q → Type} {V : Z → Type}

/-- `G` among the further oracles. -/
def owned (V : Z → Type) : (x : Z ⊕ GIn G) → Prog (Z ⊕ Own G) (Two V Own.Ans) (Two V GIn.Ans x)
  | .inl z => call (R := Two V Own.Ans) (.inl z) | .inr x => call (R := Two V Own.Ans) (.inr (.g x))
theorem aside_owned (p : Prog (Z ⊕ GIn G) (Two V GIn.Ans) α) : aside GIn.law p = aside Own.law (p.via (owned V)) := by
  have key (T : (z : Own G) → Option z.Ans) : Prod.fst <$> p.serve (keeps GIn.law) (fun x => T (.g x)) = Prod.fst <$> (p.via (owned V)).serve (keeps Own.law) T := by
    induction p generalizing T with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b T)
    | ask x k ih =>
      cases x with
      | inl z => exact congrArg (Prog.ask z) (funext fun b => ih b T)
      | inr x =>
        change Prod.fst <$> (keeps GIn.law (.inr x) (fun x => T (.g x)) >>= _) = Prod.fst <$> (keeps Own.law (.inr (.g x)) T >>= _)
        simp only [keeps]
        cases e : T (.g x) with
        | some v => exact ih v T
        | none =>
          refine congrArg (Prog.draw _) (funext fun v => .trans (congrArg (fun T' => Prod.fst <$> (k v).serve (keeps GIn.law) T') ?_) (ih v (update T (.g x) (some v))))
          funext y
          change update (fun x => T (.g x)) x (some v) y = update T (.g x) (some v) (.g y)
          by_cases h : y = x
          · subst h; rw [update_self, update_self]
          · rw [update_of_ne h, update_of_ne fun e => h (Own.g.inj e)]
  exact key fun _ => none
theorem reading_checks {σ : Type} {w} (c : _root_.Flurry.Code F.G σ R) (A) (E : (f : Strong.Many F.G w) → Prop → (Fin f.m → Read) → Mem F.G → σ → α) (rho f s) :
    readingAll c A E rho f s = (fun r => (E f (verdict (rho, A) f r.1.1) r.1.2, r.2)) <$> checks c.callH f s := by
  refine .trans (congrArg (Prog.bind _) (funext fun ⟨a, s'⟩ => ?_)) (Cost.bind_bind ..).symm
  refine .trans (congrArg (Prog.bind _) (funext fun ⟨b, s''⟩ => ?_)) (Cost.bind_bind ..).symm
  rfl
theorem checks_via {Q' σ : Type} {R' : Q' → Type} {w} (c : _root_.Flurry.Code F.G σ R) (ρ : (x : Q) → Prog Q' R' (R x)) (f : Strong.Many F.G w) (s) :
    (checks c.callH f s).via ρ = checks (c.via ρ).callH f s := by
  rw [checks_served (γ := 0), checks_served (γ := 0), _root_.Flurry.via_serve]
  exact congrArg (Prog.serve · _ s) (funext₂ fun | .inl y, s => _root_.Flurry.via_map .. | .inr e, _ => e.elim)
/-- The body of `Setup.run`, with its calls made by k. -/
theorem run_via {w} (hash : Bytes → Prog Z V Out) (e : Extra F V) (p : Rho × Mat → Prog _ (Setup.Below F.G (stock F.L) F.kit.kem) (Strong.Many F.G w × Prop × Board F))
    (out : Strong.Many F.G w × Prop × Board F → Prop → Mem F.G → α) : ∃ B, Setup.run hash e p out = aside GIn.law B ∧
    ∀ (Q : Type) (R : Q → Type) (k : (x : Z ⊕ GIn F.G) → Prog Q R (Two V GIn.Ans x)) (lo : Lo F R), (∀ y, (hash y).via (fun z => k (.inl z)) = lo (.inl y)) → (∀ x, k (.inr x) = lo (.inr (.g x))) →
      B.via k = sample (unif (Rho × Mat)) >>= fun a => (p a).serve (srv lo a fun x => (e x).via fun z => k (.inl z)).host (.empty, first true 0) >>= fun r =>
        (fun c => out r.1 (verdict a r.1.1 c.1.1) r.2.1) <$> checks (honest lo a.2).callH r.1.1 r.2.2 := by
  refine ⟨_, rfl, fun Q R k lo h₁ h₂ => congrArg (Prog.draw _) (funext fun a => ?_)⟩
  have up {β : Type} (x : Prog Z V β) : (x.via fun z => call (R := Two V GIn.Ans) (Sum.inl z)).via k = x.via fun z => k (.inl z) :=
    (Common.via_via ..).trans (congrArg (Prog.via · x) (funext fun z => Common.via_call ..))
  have low {β : Type} (L : (x : Bytes ⊕ GIn F.G) → Prog (Z ⊕ GIn F.G) (Two V GIn.Ans) (_root_.Flurry.Low F.G x)) (l₁ : ∀ y, L (.inl y) = (hash y).via fun z => call (R := Two V GIn.Ans) (Sum.inl z))
      (l₂ : ∀ x, L (.inr x) = call (R := Two V GIn.Ans) (Sum.inr x)) (x : Prog _ (_root_.Flurry.Low F.G) β) : (x.via L).via k = x.via (toLow lo) :=
    (Common.via_via ..).trans (congrArg (Prog.via · x) (funext fun
      | .inl y => (congrArg _ (l₁ y)).trans ((up _).trans (h₁ y)) | .inr x => (congrArg _ (l₂ x)).trans ((Common.via_call k _).trans (h₂ x))))
  change Prog.via k (Prog.serve _ (p a) _ >>= _) = Prog.serve _ (p a) _ >>= _
  rw [Common.via_bind, _root_.Flurry.via_serve]
  refine congrArg₂ Prog.bind (congrArg (fun H => Prog.serve H (p a) _) (funext₂ fun x s => ?_)) (funext fun r => ?_)
  · cases x
    exacts [(low _ (fun _ => rfl) (fun _ => rfl) _).trans (step_via ..).symm, (_root_.Flurry.via_map ..).trans (congrArg _ ((Common.via_bind ..).trans
      (congrArg₂ Prog.bind (up _) (funext fun r => (hashed_via ..).trans (congrArg (Ext.hashed · _ r) (by
        funext p h i j; exact (Common.via_call k _).trans ((h₂ _).trans (Common.via_call (toLow lo) (.inr (keyAt p h i j))).symm)))))))]
  refine (Common.via_bind ..).trans ?_
  refine (congrArg (· >>= _) (low _ (fun _ => rfl) (fun _ => rfl) _)).trans ?_
  rw [reading_checks, _root_.Flurry.via_map, checks_via, bind_map_left]; rfl
/-! ## A signing or a decapsulation oracle beside the further oracles -/
def raised (β : Type) (y : Bytes ⊕ Own G) : Prog _ (Beyond G β) (Plain G y) := call (R := Beyond G β) (.inl y)
def shuffle (β : Type) : (x : (Bytes ⊕ Bytes) ⊕ Own G) → Prog _ (Beyond G β) (Two (Two (fun _ => Out) fun _ => Option β) Own.Ans x)
  | .inl (.inl y) => raised β (.inl y) | .inl (.inr m) => call (R := Beyond G β) (.inr m) | .inr x => raised β (.inr x)
theorem euf_aside (L : ℕ) (B : Instance → Prog ((Bytes ⊕ Bytes) ⊕ Own G) (Two (Two (fun _ => Out) fun _ => Option Sig) Own.Ans) (Bytes × Sig)) :
    (stock L).euf World.rom.env (fun pk => aside Own.law (B pk)) = (realm G).euf65 false L fun pk => (B pk).via (shuffle Sig) := by
  have o (sk) : Nilas.beside Own.Ans ((stock L).oracle sk) = fun y s => (shuffle Sig y).serve (((realm G).mldsa false Stock.key L 55).oracle sk) s := by
    funext y s
    rcases y with (y | m) | y
    · rfl
    · exact ((Common.via_map ..).trans (congrArg _ (Common.via_sign' ..))).trans (Common.serve_call (R := Beyond G Sig) (((realm G).mldsa false Stock.key L 55).oracle sk) (.inr m) s).symm
    · rfl
  refine .trans ?_ (Common.Ladder.pr_aside Own.law _).symm
  refine congrArg World.rom.Pr (.trans (aside_beside Own.law (stock L).keygen (fun k => B k.1) (fun k => (stock L).oracle k.2) (fun _ => []) fun k r =>
    (stock L).verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)).symm (congrArg (aside _) (congrArg₂ Prog.bind rfl (funext fun k => ?_))))
  exact congrArg₂ Prog.bind ((congrArg (Prog.serve · _ _) (o _)).trans (Common.serve_via ..).symm)
    (funext fun r => (Common.via_bind ..).trans (congrArg (Prog.bind · _) (Common.via_accepts' ..)))
theorem keeps_via {X M : Type} {Y : X → Type} {N : M → Type} (ν : (z : Z) → PMF (V z)) (h : (x : M) → Prog X Y (N x)) (p : Prog (M ⊕ Z) (Two N V) α) :
    aside ν (p.via (R' := Two Y V) fun | .inl x => (h x).via (left V) | .inr z => call (R := Two Y V) (.inr z)) = (aside ν p).via h := by
  have e := aside_beside ν (pure ()) (fun _ => p) (fun _ x (s : Unit) => (·, s) <$> h x) (fun _ => ()) fun _ r => pure r.1
  have still {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (H) (u : ∀ x, H x () = (·, ()) <$> f x) (p : Prog Q R α) :
      (p.serve H () >>= fun r => pure r.1) = p.via f := by
    induction p with
    | ret _ => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => rw [Prog.serve, u, bind_eq, bind_bind]; exact (Cost.bind_bind ..).trans (congrArg _ (funext ih))
  refine .trans (congrArg (aside ν) ?_) (e.trans (still h _ (fun _ => rfl) _))
  refine (still _ (Nilas.beside V fun x (s : Unit) => (·, s) <$> h x) (fun x => ?_) p).symm
  cases x
  exacts [Common.via_map (left V) _ _, rfl]
theorem aside_first {X : Type} {Y : X → Type} (ν : (z : Z) → PMF (V z)) (p : Prog X Y β) (B : β → Prog (X ⊕ Z) (Two Y V) α) :
    aside ν (p.via (left V) >>= B) = p >>= fun y => aside ν (B y) := by
  have := aside_mid ν p B fun _ r => pure r
  simpa only [Common.via_pure, bind_pure] using this
theorem cca_aside (k : Kit) (B : Challenge → Prog ((Bytes ⊕ Bytes) ⊕ Own G) (Two (Two (fun _ => Out) fun _ => Option PairKey) Own.Ans) Prop) :
    k.kem.cca World.rom.env (fun x => aside Own.law (B x)) = (k.among G).cca (realm G).env fun x => (B x).via (shuffle PairKey) := by
  refine congrArg₂ (· - ·) ?_ ?_ <;>
  · refine .trans (congrArg World.rom.Pr ?_) (Common.Ladder.pr_aside Own.law _).symm
    refine .trans (congrArg _ (funext fun y => ?_)) (aside_first Own.law k.kem.keygen _).symm
    refine .trans (congrArg _ (funext fun c => ?_)) (aside_first Own.law (k.kem.encaps y.1) _).symm
    refine congrArg (Prog.draw _) (funext fun u => (keeps_via Own.law _ _).symm.trans (congrArg (aside _) (.trans ?_ (Common.via_via ..).symm)))
    refine congrArg (Prog.via · _) (funext fun | .inl (.inl _) | .inr _ => rfl | .inl (.inr m) => ?_)
    refine .trans ?_ (Common.via_call (R := Beyond G PairKey) _ (.inr m)).symm
    by_cases h : m = c.1
    exacts [(congrArg (Prog.via _) (if_pos h)).trans (if_pos h).symm, (congrArg (Prog.via _) (if_neg h)).trans ((Common.via_map ..).trans (if_neg h).symm)]
end Cost.Flurry.Honest
namespace Cost.Flurry
open Common Honest Cost.Ladder
theorem worlds_claim : Worlds := fun F => by
  have back (α β : Type) : ∃ f : Prog _ (Beyond F.G β) α → Prog _ _ α, ∀ p, drawing p = aside _root_.Flurry.Own.law (f p) ∧ (f p).via (shuffle β) = p :=
    ⟨_, fun p => ⟨rfl, (Common.via_via ..).trans (.trans (congrArg (Prog.via · p) (funext fun x => by rcases x with (_ | _) | _ <;> rfl)) (Common.via_self p))⟩⟩
  obtain ⟨f, h⟩ := back (Bytes × Sig) Sig; obtain ⟨f', h'⟩ := back Prop _root_.Flurry.PairKey
  refine ⟨fun (B : Instance → _) => ?_, fun (D : Challenge → _) => ?_⟩
  · have e : (fun pk => (f (B pk)).via (shuffle Sig)) = B := funext fun pk => (h _).2
    have := euf_aside F.L fun pk => f (B pk)
    exact (congrArg ((realm F.G).euf65 false F.L) e).symm.trans (this.symm.trans (congrArg ((_root_.Nilas.stock F.L).euf World.rom.env) (funext fun pk => (h (B pk)).1.symm)))
  · have e : (fun c => (f' (D c)).via (shuffle _)) = D := funext fun c => (h' _).2
    have := cca_aside F.kit fun c => f' (D c)
    exact (congrArg ((F.kit.among F.G).cca (realm F.G).env) e).symm.trans (this.symm.trans (congrArg (F.kit.kem.cca World.rom.env) (funext fun c => (h' (D c)).1.symm)))
end Cost.Flurry
