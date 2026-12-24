import Common.Hops.Proof.BoxFactor
import Common.Hops.Proof.On
import Common.OracleGames.Proof.Move
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Stamped.Plan
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Cnt
open Classical Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x))

def _root_.Rime.Mldsa87.Share.Sim.via (m : Sim ρ W R) : Sim ρ W R' :=
  ⟨fun b x => (m.h b x).via r, fun b y => (m.f b y).via r, fun st n => (m.close st n).via r,
    fun g i a c K => (m.plan g i a c K).via r, fun st a b => (m.shown st a b).via r, fun i S a lab v K => (m.mask i S a lab v K).via r⟩
structure Via (p : KS ρ W R α) (p' : KS ρ W R' α) : Prop where run : ∀ K, (p K).via r = p' K
variable {r}
theorem via_pure' (a : α) : Via r (pure a : KS ρ W R α) (pure a) := ⟨fun _ => rfl⟩
theorem via_modify (f : Kept ρ W → Kept ρ W) : Via r (modify f : KS ρ W R Unit) (modify f) := ⟨fun _ => rfl⟩
theorem via_then {p : KS ρ W R α} {p' : KS ρ W R' α} {f : α → KS ρ W R β} {f' : α → KS ρ W R' β} (h : Via r p p')
    (h' : ∀ a, Via r (f a) (f' a)) : Via r (p >>= f) (p' >>= f') :=
  ⟨fun K => (Hop.via_bind r (p K) _).trans (congrArg₂ _ (h.run K) (funext fun x => (h' x.1).run x.2))⟩
theorem via_up {p : Prog Q R α} {p' : Prog Q' R' α} (h : p.via r = p') : Via r (up p : KS ρ W R α) (up p') :=
  ⟨fun _ => h ▸ Hop.via_map r p _⟩
theorem via_ite {b : Prop} {_ : Decidable b} {p q : KS ρ W R α} {p' q' : KS ρ W R' α} (h : Via r p p') (h' : Via r q q') :
    Via r (if b then p else q) (if b then p' else q') := by split_ifs <;> assumption
theorem via_dite {b : Prop} {_ : Decidable b} {p : b → KS ρ W R α} {q : ¬ b → KS ρ W R α} {p' : b → KS ρ W R' α}
    {q' : ¬ b → KS ρ W R' α} (h : ∀ x, Via r (p x) (p' x)) (h' : ∀ x, Via r (q x) (q' x)) : Via r (dite b p q) (dite b p' q') := by
  split_ifs <;> [exact h _; exact h' _]
theorem via_get : Via r (get : KS ρ W R (Kept ρ W)) get := ⟨fun _ => rfl⟩
theorem via_elim {o : Option β} {p : KS ρ W R α} {p' : KS ρ W R' α} {f : β → KS ρ W R α} {f' : β → KS ρ W R' α} (h : Via r p p')
    (h' : ∀ b, Via r (f b) (f' b)) : Via r (o.elim p f) (o.elim p' f') := by cases o <;> [exact h; exact h' _]
theorem via_each {j : ℕ} {f : Fin j → KS ρ W R α} {f' : Fin j → KS ρ W R' α} (h : ∀ i, Via r (f i) (f' i)) :
    Via r (each j f) (each j f') := by
  induction j with
  | zero => exact via_pure' _
  | succ j ih => exact via_then (h 0) fun _ => via_then (ih fun i => h i.succ) fun _ => via_pure' _
variable (m : Sim ρ W R)
theorem via_look (x : Pt ρ W) : Via r (look m x) (look (m.via r) x) := ⟨fun _ => Hop.via_map r _ _⟩
theorem via_onF (p : P α) : Via r (onF m p) (onF (m.via r) p) :=
  ⟨fun K => (Hop.via_serve r _ p K).trans (congrArg (p.serve · K) (funext fun _ => funext fun _ => Hop.via_map r _ _))⟩
theorem via_offer : Via r (offer m) (offer (m.via r)) := by
  unfold offer; exact via_then (via_up rfl) fun _ => via_look m _
theorem via_share (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (a : Tok ρ W) (ct X : Dig)
    (u : Fin 64 → B 8) (j : Fin ρ.K) (d : Digits ρ) (ch : Challenge) :
    Via r (share m i E k a ct X u j d ch) (share (m.via r) i E k a ct X u j d ch) := by
  rw [share, share]
  refine via_ite (via_then (via_look m _) fun lab => ?_) (via_pure' _)
  generalize bare a.body j d ch _ + _ = v
  exact ⟨fun K => Hop.via_bind r (m.mask i a.S (ct, j) lab v K) _⟩
theorem via_answers (g i E k a total D mu ct d) :
    Via r (answers m g i E k a total D mu ct d) (answers (m.via r) g i E k a total D mu ct d) := by
  unfold answers
  refine via_then (via_each fun _ => via_look m _) fun _ => via_then (via_onF m _) fun _ => via_then (via_look m _) fun _ =>
    via_then (via_up rfl) fun _ => via_then (via_each fun _ => via_elim (via_pure' _) fun _ => ?_) fun _ => via_pure' _
  apply via_share
theorem via_step (g i E k room n x l) : Via r (step m g i E k room n x l) (step (m.via r) g i E k room n x l) := by
  cases x with
  | offer => rw [step, step]; exact via_ite (via_then (via_offer m) fun _ => via_pure' _) (via_pure' _)
  | commit u salt S =>
    rw [step, step]
    exact via_dite (fun _ => via_then (via_up rfl) fun _ => via_elim (via_pure' _) fun _ => via_then (via_up rfl) fun _ =>
      via_then (via_modify _) fun _ => via_then (via_offer m) fun _ => via_pure' _) fun _ => via_pure' _
  | bind u cms total =>
    rw [step, step]
    split
    · exact via_ite (via_ite (via_then ⟨fun _ => rfl⟩ fun _ => via_then via_get fun _ => via_then (via_up rfl) fun _ =>
        via_then (via_modify _) fun _ => via_pure' _) (via_pure' _)) (via_pure' _)
    · exact via_pure' _
  | sign u sd ctr ctx M =>
    rw [step, step]
    split
    · refine via_ite (via_then (via_each fun _ => via_ite (via_look m _) (via_pure' _)) fun _ => via_ite ?_ (via_pure' _)) (via_pure' _)
      refine via_then (via_look m _) fun _ => via_then (via_onF m _) fun _ => via_then (via_look m _) fun _ =>
        via_then (via_modify _) fun _ => via_ite ?_ (via_pure' _)
      refine via_then (via_each fun _ => via_look m _) fun _ => via_ite ?_ (via_pure' _)
      exact via_then (via_up rfl) fun _ => via_ite (via_pure' _) (via_then (via_answers m ..) fun _ => via_pure' _)
    · exact via_pure' _
theorem drawn_via {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) :
    (p.via fun z => (sample (ν z) : Prog Q R _)).via r = p.via fun z => sample (ν z) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg _ (funext ih)
theorem answer_via (C' : PieceSet (Gs ρ W)) (x s) : (answer C' m x s).via r = answer C' (m.via r) x s := by
  cases x with
  | request i l free x =>
    rw [answer, answer]
    split
    · exact (Hop.via_map r _ _).trans (congrArg _ ((via_step m ..).run _))
    · rfl
  | s x => exact Hop.via_map r _ _
  | f y => exact Hop.via_map r _ _
  | _ => exact (Hop.via_map r _ _).trans (congrArg _ (drawn_via _ _))
theorem final_via (sharp o s) : (final m sharp o s).via r = final (m.via r) sharp o s := by
  unfold final
  split_ifs
  · rfl
  · cases s.base.group with
    | none => rfl
    | some g => exact (Hop.via_map r _ _).trans (congrArg _ ((via_onF m _).run _))
def whole (C' : PieceSet (Gs ρ W)) (sharp : Bool) (B : Player ρ W) : Prog Q R Bool := play begin (answer C' m) (final m sharp) B
theorem whole_via (C' : PieceSet (Gs ρ W)) (sharp B) : (whole m C' sharp B).via r = whole (m.via r) C' sharp B := by
  unfold whole
  rw [via_play]
  simp only [answer_via, final_via]
  rfl

section Box
variable {G Z Zb I σ : Type} {RG : G → Type} {V : Z → Type} {Vb : Zb → Type} (g : (x : G) → Prog Zb Vb (RG x))
def both : (c : G ⊕ Z) → Prog (Zb ⊕ Z) (Two Vb V) (Two RG V c)
  | .inl x => (g x).via fun z => call (Sum.inl z) | .inr z => call (Sum.inr z)
theorem serve_of_via {A B C : Type} {RA : A → Type} {RB : B → Type} {RC : C → Type} (b : (x : A) → Prog B RB (RA x))
    (k : (y : B) → σ → Prog C RC (RB y × σ)) (p : Prog A RA α) (s : σ) : (p.via b).serve k s = p.serve (fun x s => (b x).serve k s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun x => ih x s)
  | ask x f ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem left_keeps (ν : (z : Z) → PMF (V z)) (p : Prog Zb Vb α) (T) :
    (p.via fun z => (call (Sum.inl z) : Prog (Zb ⊕ Z) (Two Vb V) _)).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem aside_via (ν : (z : Z) → PMF (V z)) (p : Prog (G ⊕ Z) (Two RG V) α) : (aside ν p).via g = aside ν (p.via (both g)) := by
  unfold aside
  rw [Hop.via_map, Hop.via_serve, serve_of_via]
  congr 2
  funext c T
  rcases c with x | z
  · exact (Hop.via_map ..).trans ((congrArg _ (Rule.bind_ret (g x))).trans (left_keeps ν (g x) T).symm)
  · show _ = (keeps ν (.inr z) T).bind _
    simp only [keeps]
    cases T z <;> rfl
theorem box_route (ν : (z : Zb) → PMF (Vb z)) (L : Layer I R α Unit RG Bool) (A : I → Prog Q R α) :
    (Hop.box ν () (fun x u => (·, u) <$> g x) fun _ => True).chance (L.run A) =
      (lazy (laws ν L.ν) ((play (L.first ()) L.host L.last A).via (both g)) (fun _ => none) true).toReal := by
  rw [Hop.box, chance_on, Rule.play_route g _ _ (by simp)]
  erw [Rule.bind_ret]
  show (lazy ν ((aside L.ν (play (L.first ()) L.host L.last A)).via g) _ true).toReal = _
  rw [aside_via, aside, Common.moved]
  congr 3 <;> funext z <;> cases z <;> rfl
end Box
end Rime.Mldsa87.Share.Cnt
