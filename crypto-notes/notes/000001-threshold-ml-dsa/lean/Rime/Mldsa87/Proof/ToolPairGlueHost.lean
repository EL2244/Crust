import Quantum.Proof.WalkCollideTie
import Quantum.Proof.WalkTreeTie
import Rime.Mldsa87.Proof.ToolPairPlan
open Quantum.Range
noncomputable section
namespace Quantum.Deep.Pairs.Glue
open Classical Common Common.Walk
open scoped ENNReal
variable {X α β : Type} {Y : X → Type} {S : Regs}
variable (F : Finset X) {V : Type} (m : (x : X) → V → Y x) (y₀ : (x : X) → Y x)

def host (c : Bit X) (D : Set ((x : X) × Y x)) : Prog F (fun _ => V × Unit) (Bit.Reply Y c × Set ((x : X) × Y x)) :=
  if hx : c.1.point ∈ F then .ask ⟨_, hx⟩ fun v => .ret (m _ v.1, Tie.noted c (m _ v.1) D)
  else .ret (y₀ _, Tie.noted c (y₀ _) D)
def vals (u : F → V) (x : X) : Y x := if hx : x ∈ F then m x (u ⟨x, hx⟩) else y₀ x

theorem law_host (u : F → V) (p : Prog (Bit X) (Bit.Reply Y) β) (D : Set ((x : X) × Y x)) :
    lawWith (table fun c : F => (u c, ())) (p.serve (host F m y₀) D) () =
      (lawWith (Tie.still (vals F m y₀ u)) p D).map fun r => (r, ()) := by
  induction p generalizing D with
  | ret a => simp [Prog.serve, lawWith, PMF.pure_map]
  | draw q k ih =>
    simp only [Prog.serve, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b D)
  | ask c k ih =>
    simp only [Prog.serve, host, lawWith, Tie.still, PMF.pure_bind]
    split_ifs with hx
    · simp only [Prog.bind, lawWith, table, PMF.pure_bind, vals, dif_pos hx]
      exact ih _ _
    · simp only [Prog.bind, vals, dif_neg hx]
      exact ih _ _
theorem stays_host {a : Bit X → Bool} (ha : ∀ c, a c → c.1 matches .ask _) {f : Prog (Bit X) (Bit.Reply Y) β} {J : ℕ}
    (hf : Law.Plain a f J) : Stays (host (V := V) F m y₀) f := by
  refine stays_of_eq fun s => ?_
  induction f generalizing J with
  | ret b => exact ⟨.ret b, rfl⟩
  | draw p k _ => exact hf.elim
  | ask c k ih =>
    choose g hg using fun r => ih r (hf.2.2 r)
    have e (y : Bit.Reply Y c) : Tie.noted c y s = s := Tie.noted_ask (ha c hf.1) y s
    refine ⟨if hx : c.1.point ∈ F then .ask ⟨_, hx⟩ fun v => g (m _ v.1) else g (y₀ _), ?_⟩
    simp only [Prog.serve, host]
    split_ifs with hx
    · simp only [Prog.bind, e]
      exact congrArg _ (funext fun v => hg _)
    · simp only [Prog.bind, e]; exact hg _
theorem plain_host {a : Bit X → Bool} (ha : ∀ c, a c → c.1 matches .ask _) :
    Law.Pointwise a (fun _ => true) 1 (host (V := V) F m y₀) := fun c s hc => by
  have e (y : Bit.Reply Y c) : Tie.noted c y s = s := Tie.noted_ask (ha c hc) y s
  unfold host
  split_ifs with hx
  · exact ⟨.ask ⟨_, hx⟩ fun v => .ret (m _ v.1), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [e]; rfl⟩
  · exact ⟨.ret (y₀ _), trivial, by simp only [e]; rfl⟩
theorem calls_host (c : Bit X) (D : Set ((x : X) × Y x)) : Law.Calls (fun _ => true) (host (V := V) F m y₀ c D) 1 := by
  unfold host
  split_ifs
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial

theorem skel_after {Q : Type} {R : Q → Type} (p : Prog Q R β) (k : β → Tree S Q R α) : (after p k).skel = p.bind fun b => (k b).skel := by
  induction p with
  | ret b => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
theorem skel_serve {Q Q' σ γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (fin : α → σ → Prog Q' R' γ) (t : Tree S Q R α) (s : σ) :
    (t.serve h fin s).skel = (t.skel.serve h s).bind fun r => fin r.1 r.2 := by
  induction t generalizing s with
  | ret a => rw [Tree.serve, skel_after]; exact bind_ret _
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih =>
    rw [Tree.serve, skel_after]
    simp only [Tree.skel, Prog.serve]
    rw [Law.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o s)
  | layer l f k ih => exact ih s
theorem within_skel {Q : Type} {R : Q → Type} {L : (x : Q) → Set (R x)} {G : Finset Q} {t : Tree S Q R α} (h : t.Within L G) :
    Within L G t.skel := by
  induction t with
  | ret a => trivial
  | draw p k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb)⟩
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
  | act n op k ih => exact ⟨Set.toFinite _, fun o _ => ih o (h o)⟩
  | layer l f k ih => exact ih h.2

def Held (w : F → V) (D : Set ((x : X) × Y x)) (Rc : F → Option V) : Prop :=
  ∀ e ∈ D, ∃ c : F, e = ⟨c.1, m c.1 (w c)⟩ ∧ Rc c = some (w c)
theorem held_serve [DecidableEq F] (w : F → V) {L : (c : Bit X) → Set (Bit.Reply Y c)} {G : Finset (Bit X)} (hG : ∀ c ∈ G, c.1.point ∈ F)
    (hL : ∀ (c : Bit X) v, c.1.point ∈ F → m c.1.point v ∈ L c) (p : Prog (Bit X) (Bit.Reply Y) β) (hp : Within L G p) :
    ∀ D Rc, Held F m w D Rc → ∀ r ∈ (lawWith (fun x (D : F → Option V) => PMF.pure ((w x, ()), Function.update D x (some (w x))))
      (p.serve (host F m y₀) D) Rc).support, Held F m w r.1.2 r.2 := by
  induction p with
  | ret a => intro D Rc h r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw q k ih =>
    intro D Rc h r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih b (hp.2 b hb) D Rc h r hr
  | ask c k ih =>
    intro D Rc h r hr
    have hx := hG c hp.1
    simp only [Prog.serve, host, dif_pos hx, Prog.bind, lawWith, PMF.pure_bind] at hr
    refine ih _ (hp.2 _ (hL c _ hx)) _ _ (fun e he => ?_) r hr
    have old (he : e ∈ D) : ∃ z : F, e = ⟨z.1, m z.1 (w z)⟩ ∧ Function.update Rc ⟨_, hx⟩ (some (w ⟨_, hx⟩)) z = some (w z) := by
      obtain ⟨z, e₁, e₂⟩ := h e he
      refine ⟨z, e₁, ?_⟩
      by_cases u : z = ⟨_, hx⟩
      · subst u; exact Function.update_self ..
      · rwa [Function.update_of_ne u]
    unfold Tie.noted at he
    split_ifs at he
    · rcases he with rfl | he
      exacts [⟨⟨_, hx⟩, rfl, Function.update_self ..⟩, old he]
    · exact old he
theorem sound_serve {T : Type} (f : (x : X) → Y x → T) {L : (c : Bit X) → Set (Bit.Reply Y c)} {G : Finset (Bit X)}
    (hG : ∀ c ∈ G, c.1.point ∈ F) (hL : ∀ (c : Bit X) v, c.1.point ∈ F → m c.1.point v ∈ L c)
    {t : Tree S (Bit X) (Bit.Reply Y) α} (ht : t.Within L G) :
    Sound (fun (c : F) v => f c.1 (m c.1 v)) (fun y : α × Set ((x : X) × Y x) => Meet f y.2)
      (t.serve (host F m y₀) (fun a D => .ret (a, D)) ∅).skel := by
  intro w r hr ⟨a, ha, b, hb, ne, e⟩
  rw [skel_serve, show (fun r : α × Set ((x : X) × Y x) => (Prog.ret (r.1, r.2) : Prog F (fun _ => V × Unit) _)) = .ret from rfl,
    bind_ret] at hr
  have held := @held_serve _ _ _ F _ m y₀ (_) w _ _ hG hL t.skel (within_skel ht) ∅ _ (fun _ h => h.elim) r hr
  obtain ⟨c, rfl, hc⟩ := held a ha
  obtain ⟨c', rfl, hc'⟩ := held b hb
  exact ⟨c, c', _, _, fun u => ne (congrArg Subtype.val u), hc, hc', e⟩
theorem caps_host {a : Bit X → Bool} (ha : ∀ c, a c → c.1 matches .ask _) {t : Tree S (Bit X) (Bit.Reply Y) α} {J q d n : ℕ}
    (ht : t.Caps (fun _ => true) (Law.Plain a · J) q d n) (D : Set ((x : X) × Y x)) :
    (t.serve (host (V := V) F m y₀) (fun a D => .ret (a, D)) D).Caps (fun _ => true) (Law.Plain (fun _ => true) · J) q d n := by
  induction t generalizing q d n D with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) D
  | ask x k ih =>
    exact caps_after.2 (Law.spends_of_calls (calls_host F m y₀ x D) ht.1 fun r j hj =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl (by simp at hj ⊢; omega))
  | act n op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) D⟩
  | layer l g k ih =>
    exact ⟨fun x => by simpa using plain_served (plain_host F m y₀ ha) (ht.1 x) D, ht.2.1, ht.2.2.1, ih ht.2.2.2 D⟩
end Quantum.Deep.Pairs.Glue
