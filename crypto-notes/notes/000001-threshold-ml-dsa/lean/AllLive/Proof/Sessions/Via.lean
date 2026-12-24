import AllLive.Proof.Plan.Stored
import Common.Hops.Main
import Common.Tools.Prog
/-! # Routes through the code of the session games -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x))

/-- The way to answer whose calls take the route `r`. -/
def Sim.via (m : Sim G R) : Sim G R' :=
  ⟨fun b w x => (m.h b w x).via r, fun y => (m.f y).via r, fun b g i n => (m.close b g i n).via r, fun a => (m.shown a).via r,
    fun b g i a lb => (m.test b g i a lb).via r, fun b i s lb k v K => (m.mask b i s lb k v K).via r⟩
structure Via (p : KS G R α) (p' : KS G R' α) : Prop where run : ∀ K, (p K).via r = p' K
variable {r}
namespace Via
theorem pure' (a : α) : Via r (pure a : KS G R α) (pure a) := ⟨fun _ => rfl⟩
theorem modify' (f : Kept G → Kept G) : Via r (modify f : KS G R Unit) (modify f) := ⟨fun _ => rfl⟩
theorem bind {p : KS G R α} {p' : KS G R' α} {f : α → KS G R β} {f' : α → KS G R' β} (h : Via r p p')
    (h' : ∀ a, Via r (f a) (f' a)) : Via r (p >>= f) (p' >>= f') :=
  ⟨fun K => (Common.via_bind r (p K) _).trans (congrArg₂ _ (h.run K) (funext fun x => (h' x.1).run x.2))⟩
theorem map {p : KS G R α} {p' : KS G R' α} (f : α → β) (h : Via r p p') : Via r (f <$> p) (f <$> p') :=
  h.bind fun _ => pure' _
theorem up {p : Prog Q R α} {p' : Prog Q' R' α} (h : p.via r = p') : Via r (up p : KS G R α) (up p') :=
  ⟨fun _ => h ▸ Common.via_map r p _⟩
theorem ite {b : Prop} {_ : Decidable b} {p q : KS G R α} {p' q' : KS G R' α} (h : Via r p p') (h' : Via r q q') :
    Via r (if b then p else q) (if b then p' else q') := by split_ifs <;> assumption
theorem elim {o : Option β} {p : KS G R α} {p' : KS G R' α} {f : β → KS G R α} {f' : β → KS G R' α} (h : Via r p p')
    (h' : ∀ b, Via r (f b) (f' b)) : Via r (o.elim p f) (o.elim p' f') := by cases o <;> [exact h; exact h' _]
theorem each {j : ℕ} {f : Fin j → KS G R α} {f' : Fin j → KS G R' α} (h : ∀ i, Via r (f i) (f' i)) :
    Via r (each j f) (each j f') := by
  induction j with
  | zero => exact pure' _
  | succ j ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => pure' _
variable (m : Sim G R) (b : Fixed G)
theorem ask (x) : Via r (ask m b x) (ask (m.via r) b x) := ⟨fun _ => Common.via_map r _ _⟩
theorem noted (x d) : Via r (noted m b x d) (noted (m.via r) b x d) := ⟨fun _ => Common.via_map r _ _⟩
theorem opens (g j sd) : Via r (opens m b g j sd) (opens (m.via r) b g j sd) := ⟨fun _ => Common.via_map r _ _⟩
theorem onF (p : P α) : Via r (onF m p) (onF (m.via r) p) :=
  ⟨fun K => (Common.via_serve _ r p K).trans (congrArg (p.serve · K) (funext fun _ => funext fun _ => Common.via_map r _ _))⟩
theorem known (i lb k) : Via r (known m b i lb k) (known (m.via r) b i lb k) :=
  bind (each fun _ => ite (map _ (ask m b _)) (pure' _)) fun _ => pure' _
theorem dealing (ek) : Via r (dealing m b ek) (dealing (m.via r) b ek) :=
  bind (each fun _ => bind (up rfl) fun _ => ite (bind (ask m b _) fun _ => bind (ask m b _) fun _ => pure' _) (map _ (up rfl)))
    fun _ => bind (each fun _ => ask m b _) fun _ => pure' _
end Via
theorem steer_via (ρ : Row) (hash : Bytes → Prog Q R Out) (A t mu w) :
    (ρ.steer hash A t mu w).via r = ρ.steer (fun y => (hash y).via r) A t mu w := by
  simp only [Row.steer, Common.via_bind, Common.via_each, Common.via_map, Common.via_pure]
variable (m : Sim G R)
theorem step_via (b x s) : Via r (step m b x s) (step (m.via r) b x s) := by
  cases x with
  | deal ek => rw [step, step]; exact .ite (.pure' _) (.ite (.map _ (.dealing m b _)) (.pure' _))
  | load i p =>
    rw [step, step]; split
    · exact .ite (.map _ (.ask m b _)) (.pure' _)
    · exact .pure' _
  | commit i =>
    rw [step, step]; split
    · exact .ite (.bind (.up rfl) fun _ => .elim (.pure' _) fun _ => .bind (.modify' _) fun _ => .pure' _) (.pure' _)
    · exact .pure' _
  | reveal n ctx msg cms sum =>
    rw [step, step]; split
    · exact .ite (.ite (.bind (.onF m _) fun _ => .bind (.noted m b _ _) fun _ => .bind (.up rfl) fun _ =>
        .bind (.modify' _) fun _ => .pure' _) (.pure' _)) (.pure' _)
    · exact .pure' _
  | flag n sds =>
    rw [step, step]; split
    · refine .bind (.each fun _ => .opens m b _ _ _) fun _ => .ite ?_ (.pure' _)
      exact .bind (.each fun _ => .each fun _ => .ask m b _) fun _ => .bind (.each fun _ => .up (steer_via ..)) fun _ =>
        .bind (.noted m b _ _) fun _ => .bind (.up rfl) fun _ => .elim (.pure' _) fun _ => .bind (.modify' _) fun _ => .pure' _
    · exact .pure' _
  | respond n want =>
    rw [step, step]; split
    · refine .ite (.bind (.each fun k => ?_) fun _ => .pure' _) (.pure' _)
      split
      · exact .ite (.bind (.known m b _ _ _) fun _ => .map _ ⟨fun _ => rfl⟩) (.pure' _)
      · exact .pure' _
    · exact .pure' _
theorem reply_via (x s) : (reply m x s).via r = reply (m.via r) x s := by
  rcases x with (y | x) | x
  · exact Common.via_map r _ _
  · exact Common.via_map r _ _
  · exact (Common.via_map r _ _).trans (congrArg _ ((step_via m ..).run _))
theorem final_via (sharp o s) : (final m sharp o s).via r = final (m.via r) sharp o s :=
  (Common.via_map r _ _).trans (congrArg _ ((Via.onF m _).run _))
/-- The whole run of a game's code. -/
def wholeRun (σ : PMF (Start G.r)) (sharp : Bool) (A : Adversary G) : Prog Q R Bool := play (begin σ) (reply m) (final m sharp) A
theorem wholeRun_via (σ sharp A) : (wholeRun m σ sharp A).via r = wholeRun (m.via r) σ sharp A := by
  unfold wholeRun
  rw [via_play]
  simp only [reply_via, final_via]
  rfl
end AllLive.Proof
