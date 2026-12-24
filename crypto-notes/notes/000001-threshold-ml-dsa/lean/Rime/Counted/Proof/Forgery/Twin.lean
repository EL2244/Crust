import Rime.Counted.Proof.Library.Programs.LawPiece
import Rime.Counted.Proof.Library.Programs.LawValue
import Rime.Counted.Proof.Plan
open Cost Rime.Counted.Library.Programs Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
namespace Rime.Counted.Forgery
open Classical Finset Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs forger chain route pull asked marks spot)
open Cost.Data (code)
open Rime.Counted.Library.Programs (split)
variable (x : Caps) {α : Type}

abbrev Lo := Low x (Signs x.L Bytes)
def sendOff : (p : Piece) → Lo x (p.Ans x.L)
  | .str y => .ask (.inl (.inl (.inr y))) .ret | .xof y => .ask (.inl (.inl (.inl y))) .ret | p => .ask (.inr p) .ret
def low (z : Ora x.T ⊕ Cell x.G) : Lo x (Keygen.Below x.T z) := (boxWay x false z).via (sendOff x)
def full : (c : Shell.Sg x.G ⊕ Ora x.T ⊕ Cell x.G) → Lo x (Two (Signing x.G.W.identity (HonestParty x.G)) (Keygen.Below x.T) c)
  | .inl (_, y, rnd) => .ret (some ((y, rnd), none)) | .inr z => low x z
abbrev Kept := Option (RecoveryData x.G) × Shell.Now x.T
def note : (c : Rime.Call x.T) → c.Reply → Option (RecoveryData x.G) → Option (RecoveryData x.G)
  | .recover _ r, b, s => if b.1 ∧ Whole.Half r.publicValues.rho then s.or (some r) else s | _, _, s => s
def inner : (c : Rime.Call x.T ⊕ _root_.Empty) → Unit × Unit × Kept x → Lo x (Two Rime.Call.Reply Nothing c × Unit × Unit × Kept x)
  | .inl c, s => (fun y => (y.1, (), (), note x c y.1 s.2.2.1, y.2)) <$> (Shell.serve c s.2.2.2).via (full x)
  | .inr e, _ => e.elim

theorem via_map {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (g : (z : Q) → Prog Q' R' (R z)) (f : α → β) (p : Prog Q R α) :
    (f <$> p).via g = f <$> p.via g := _root_.Cost.via_bind g p _
theorem map_map {Q α β γ : Type} {R : Q → Type} (f : α → β) (g : β → γ) (p : Prog Q R α) : g <$> f <$> p = (fun a => g (f a)) <$> p :=
  bind_bind _ _ _
theorem via_right {G Z Z₀ Q β : Type} {RG : G → Type} {V : Z → Type} {V₀ : Z₀ → Type} {R : Q → Type}
    (g : (z : G ⊕ Z₀ ⊕ Z) → Prog Q R (Two RG (Two V₀ V) z)) (p : Prog (G ⊕ Z) (Two RG V) β) :
    (right p).via g = p.via fun | .inl a => g (.inl a) | .inr z => g (.inr (.inr z)) := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask z _ ih => cases z <;> exact congrArg _ (funext ih)
theorem via_each {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (g : (z : Q) → Prog Q' R' (R z)) :
    ∀ {n : ℕ} (p : Fin n → Prog Q R β), (each n p).via g = each n fun i => (p i).via g
  | 0, _ => rfl
  | _ + 1, p => (_root_.Cost.via_bind _ _ _).trans (congrArg _ (funext fun _ => (_root_.Cost.via_bind _ _ _).trans (congrArg (Prog.bind · _) (via_each g _))))
theorem host_ask {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (L : Layer I R α I' R' α')
    (L' : Layer I' R' α' I'' R'' α'') (z : Q) (s : L.σ × L'.σ) (e : Q') (f : R' e → R z × L.σ) (h : L.host z s.1 = .ask (.inl e) fun r => .ret (f r)) :
    (L.comp L').host z s = (fun r => ((f r.1).1, (f r.1).2, r.2)) <$> right (L'.host e s.2) := by
  change _ <$> (L.host z s.1).serve _ _ = _
  rw [h]; exact bind_bind _ _ _
theorem four {G Z Z₁ Z₂ Z₃ Z₄ β β₁ β₂ β₃ : Type} {RG : G → Type} {V : Z → Type} {V₁ : Z₁ → Type} {V₂ : Z₂ → Type} {V₃ : Z₃ → Type}
    {V₄ : Z₄ → Type} (p : Prog (G ⊕ Z) (Two RG V) β) (f₁ : β → β₁) (f₂ : β₁ → β₂) (f₃ : β₂ → β₃) :
    right (V₀ := V₄) (f₃ <$> right (V₀ := V₃) (f₂ <$> right (V₀ := V₂) (f₁ <$> right (V₀ := V₁) p))) =
      (fun a => f₃ (f₂ (f₁ a))) <$> right (right (right (right p))) := by simp only [right_map, map_map]
theorem via_expand {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → Prog Z' V' (V z)) (read : Wide.Spot → Prog Z V Wide.Stream)
    (rho : Key) : (Wide.expandA read rho).via g = Wide.expandA (fun p => (read p).via g) rho := by
  simp only [Wide.expandA, via_each, via_map]
theorem cell_eq (c : Cell x.G) : (cellWay x c).via (sendOff x) = (cellWay x c).via fun p => call (R := Two _ (Piece.Ans x.L)) (Sum.inr p) := by
  cases c with
  | seed i u => cases u <;> rfl
  | _ => rfl
theorem pull_eq (z : Ora x.T) : (pull x.C z).via (through (eufWay x)) = low x (.inl z) := by
  have k : ∀ z : Ora x.T, (∀ rho, z ≠ .a rho) → Shake.text x.C z = (x.C.reading · z) <$> Whole.stream <$> call (Sum.inr (x.C.code z)) →
      eufWay x (.inl z) = (x.C.reading · z) <$> readStr x (.long (_root_.Cost.Data.code (0, z))) → oraWay x false z = (x.C.reading · z) <$>
        readStr x (if x.C.sort (x.C.code z) = z then .str (x.C.code z) else .long (_root_.Cost.Data.code (0, z))) →
      (pull x.C z).via (through (eufWay x)) = low x (.inl z) := fun z h a b c => by
    rw [pull, low, boxWay, c]
    by_cases e : x.C.sort (x.C.code z) = z
    · rw [if_pos (.inr e), if_pos e, a]; rfl
    · rw [if_neg (by simp [e, h]), if_neg e]
      change Prog.bind (Prog.via _ (eufWay x (.inl z))) _ = _
      rw [b]; rfl
  cases z with
  | a rho =>
    rw [pull, if_pos (.inl ⟨rho, rfl⟩)]
    have e : Shake.text x.C (.a rho) = Wide.expandA (fun p => .ask (.inl (spot p)) .ret) rho := Sim.bind_ret _
    rw [e]
    exact ((_root_.Cost.via_via _ _ _).trans (via_expand _ _ _)).trans (via_expand _ _ _).symm
  | _ => exact k _ nofun rfl rfl (by simp [oraWay])
variable {x} (use : Bool) (i : HonestParty x.G)
abbrev way (c) := (Shake.route x.C use c).via (through (eufWay x))
theorem way_full (p : Shell.Full x.T α) : (right (right (right (right p)))).via (way use) = p.via (full x) := by
  refine (via_right _ _).trans ((via_right _ _).trans ((via_right _ _).trans ((via_right _ _).trans (congrArg (Prog.via · p) (funext fun c => ?_)))))
  rcases c with ⟨_, y, rnd⟩ | z | c
  exacts [rfl, pull_eq x z, (Sim.bind_ret _).trans (cell_eq x c).symm]
theorem relay_serve {O O' Q σ : Type} {Rp : O → Type} {Rp' : O' → Type} {R : Q → Type}
    {K : (z : (O ⊕ Send x.ρ x.W) ⊕ _root_.Empty) → σ → Prog Q R (Two (Lower x.ρ x.W Rp) Nothing z × σ)}
    {K' : (z : (O' ⊕ Send x.ρ x.W) ⊕ _root_.Empty) → σ → Prog Q R (Two (Lower x.ρ x.W Rp') Nothing z × σ)}
    (h : ∀ y s, K (.inl (.inr y)) s = K' (.inl (.inr y)) s) (y : Move x.ρ x.W) (l : Links) (s : σ) :
    (relay (Rep := Rp) y l).serve K s = (relay (Rep := Rp') y l).serve K' s := by
  have one : ∀ {β : Type} (y : Send x.ρ x.W) (f : y.Reply → β) (s : σ),
      (f <$> Model.send (Rep := Rp) y).serve K s = (f <$> Model.send (Rep := Rp') y).serve K' s := fun y f s =>
    congrArg (Prog.bind · _) (h y s)
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | ⟨hd, salt⟩ | ⟨hd, S, cms, sum, ctx, msg⟩ | ⟨hd, sd⟩⟩ <;> simp only [relay]
  · split_ifs; exacts [one _ _ _, rfl]
  · exact one _ _ _
  · exact one _ _ _
  · exact one _ _ _
  · exact congrArg _ (funext fun _ => one _ _ _)
  · exact one _ _ _
  · split
    · refine (congrArg (Prog.bind · _) (h _ s)).trans (congrArg _ (funext fun ⟨r, s'⟩ => ?_))
      cases r
      exacts [rfl, congrArg (Prog.bind · _) (h _ s')]
    · rfl
  · split; exacts [one _ _ _, rfl]
  · split; exacts [one _ _ _, rfl]
theorem inner_eq (y : Send x.ρ x.W) (s : Unit × Unit × Kept x) :
    (((toBytes x.C true).comp ((Whole.toTyped x.C true).comp ((Shake.recs x.T use).comp (Shell.toEuf x.T)))).inner Nothing
      (.inl (.inr y)) s).via (way use) = inner x (.inl y.call) s := by
  have a := host_ask (Shake.recs x.T use) (Shell.toEuf x.T) y.call s.2.2 y.call (fun r => (r, note x y.call r s.2.2.1))
    (by cases y <;> rfl)
  have b := host_ask (Whole.toTyped x.C true) ((Shake.recs x.T use).comp (Shell.toEuf x.T)) (.send y.call (y.fair x.C)) s.2 y.call
    (fun r => (r, ())) rfl
  have c := host_ask (toBytes x.C true) ((Whole.toTyped x.C true).comp ((Shake.recs x.T use).comp (Shell.toEuf x.T))) (.inr y) s
    (.send y.call (y.fair x.C)) (fun r => (r, ())) rfl
  rw [b, a] at c
  exact (congrArg (fun p => (right p).via (way use)) c).trans ((congrArg (Prog.via (way use)) (four _ _ _ _)).trans
    ((via_map _ _ _).trans (congrArg _ (way_full use _))))
theorem move_eq (y : Move x.ρ x.W) (s : (forger x.C x.S use i).σ) :
    (split (forger x.C x.S use i) (Piece.law x.L) (eufWay x)).host (.inl (.inr y)) s =
      (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((send x).host (.inr y) s.2.1).serve (inner x) s.2.2 := by
  refine (split_host (L := forger x.C x.S use i) _ _).trans ?_
  change Prog.via _ (_ <$> Prog.via _ (_ <$> Prog.serve _ _ _)) = _ <$> Prog.serve _ (Prog.via _ _) _
  refine (via_map _ _ _).trans ((congrArg _ ((_root_.Cost.via_via _ _ _).trans (via_map _ _ _))).trans ((map_map _ _ _).trans (congrArg _ ?_)))
  exact (Library.Programs.via_serve _ _ _ _).trans ((relay_serve (fun y s => (inner_eq use y s).trans (Sim.bind_ret _).symm) y _ _).trans
    (Library.Programs.serve_via _ _ _ _).symm)
end Rime.Counted.Forgery
