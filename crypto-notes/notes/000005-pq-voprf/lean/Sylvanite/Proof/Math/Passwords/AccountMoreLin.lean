import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.InstRogue
/-! The game `more` uses sessions once, and its costs are those of `oblivious`. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Harden

variable {Leak : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

def Crowded (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ A b T, o.Covers More.weights b T A → adv (Γ (more shape false) A) (Γ (more shape true) A) ≤
    o.at' More.weights b T (more shape false) A + o.at' More.weights b T (more shape true) A + δ b.calls (work b)

private def Z (b) : Shaped (oblivious shape b) := ⟨fun F s => Back.map F.k F.st s, fun s => s.shop.held⟩

private theorem back_lin (b) {K S SK} (q) (s : Back K S) (s' T) (h : (Z shape b).Rel (SK := SK) s s' T) :
    Lin (fun o o' T' => o.1 = o'.1 ∧ (Z shape b).Rel (SK := SK) o.2 o'.2 T') T (Back.step shape b q s) (Back.step shape b q s') := by
  cases q
  case load pk kref =>
    obtain ⟨s₀, rfl, rfl, o⟩ := h
    refine .validate _ _ fun r => ?_
    obtain ⟨s₂, e, e₁, e₂⟩ := shop_load s₀.shop r kref
    exact .pure ⟨by cases r <;> rfl, { s₀ with shop := s₂ },
      congrArg (fun x => { Back.map (·.1.1) Prod.fst s₀ with shop := x }) e₁,
      congrArg (fun x => { Back.map (·.1.2) Prod.snd s₀ with shop := x }) e₂, (congrArg (Own T.sts) e).mpr o⟩
  case enrol =>
    exact (Z shape b).step _ (fun F s => by
        refine Nat'.ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
      (fun s => by
        refine Tr.ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
  case rekey =>
    exact (Z shape b).step _ (fun F s => by
        refine Nat'.elim_id _ (.pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
      (fun s => by
        refine Tr.elim _ (.pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
  case verify c t pw =>
    cases t
    case inr =>
      exact (Z shape b).step (.verify c (.inr _) pw) (fun F s => by
        refine Nat'.ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp)
        (fun s => by
        refine Tr.ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]) h
    case inl i =>
      refine (Z shape b).step (.verify c (.inl i) pw) (fun F s => ?_) (fun s => ?_) h
      · change Nat' _ _ (Back.step shape b (.verify c (.inl i) pw) s) (Back.step shape b (.verify c (.inl i) pw) (s.map _ _))
        simp only [Back.step, show (s.map F.k F.st).stored = s.stored from rfl]
        split
        · refine .ite (fun _ => .pure' rfl) fun _ => Nat'.map (nat_shop shape _ ?_ _) fun _ => rfl; simp
        · exact .pure' rfl
      · change Tr _ (Back.step shape b (.verify c (.inl i) pw) s) _
        simp only [Back.step]
        split
        · refine .ite (fun _ => .pure' ?_) fun _ => tr_back shape ?_ _ fun _ => rfl; exacts [.refl _, by simp]
        · exact .pure' (.refl _)
  case finish j r =>
    refine (Z shape b).step (.finish j r) (fun F s => Nat'.map (nat_shop shape (.finish j r) (by simp) _) fun o => ?_)
      (fun s => tr_back shape (q := .finish j r) (by simp) _ fun o => ?_) h
    · simp only [Z, show (Back.map F.k F.st s).jobs = s.jobs from rfl]
      rcases o with ⟨_ | _, _⟩ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl
    · rcases o with ⟨_ | _, _⟩ <;> rcases s.jobs[j]? with _ | ⟨_, _ | _⟩ <;> rfl

private theorem lin_map {K S SK α β γ δ} {Φ : α → β → Tab K S SK → Prop} {Ψ : γ → δ → Tab K S SK → Prop} {T c c'}
    {f : α → γ} {f' : β → δ} (h : Lin Φ T c c') (hf : ∀ a b T', Φ a b T' → Ψ (f a) (f' b) T') :
    Lin Ψ T (f <$> c) (f' <$> c') := h.bind fun a b T' e => .pure (hf a b T' e)

private theorem begin_lin (b) {K S SK} (a pw r c v) (s : Back K S) (s' T) (h : (Z shape b).Rel (SK := SK) s s' T) :
    Lin (fun o o' T' => o.1 = o'.1 ∧ (Z shape b).Rel (SK := SK) o.2 o'.2 T') T
      (s.begin shape (.verify · a pw r) c v false) (s'.begin shape (.verify · a pw r) c v false) := by
  have hn : ∀ {K St SK K' St' SK'} (F : Maps K St SK K' St' SK') (s : Back K St),
      Nat' F (Prod.map id (Back.map F.k F.st)) (s.begin shape (.verify · a pw r) c v false)
        ((s.map F.k F.st).begin shape (.verify · a pw r) c v false) := fun F s =>
    Nat'.map (nat_shop shape _ (by simp) _) fun _ => rfl
  obtain ⟨s₀, rfl, rfl, o⟩ := h
  have ht : Tr s₀.shop.held (s₀.begin (SK := In T.sks) shape (.verify · a pw r) c v false) fun o => o.2.shop.held :=
    tr_back shape (by simp) _ fun _ => rfl
  refine (lin_of (hn _ s₀) (hn _ s₀) (ht.out _ [] (by simpa [Z] using o))).mono ?_
  rintro _ _ _ ⟨p, t', rfl, rfl, rfl, o⟩
  exact ⟨rfl, p.2, rfl, rfl, by simpa [Z] using o⟩

theorem more_linear (b) : (more shape b).Linear := fun K S SK => by
  let R (s : Rear K S) (s' : Rear ℕ ℕ) (T : Tab K S SK) :=
    s.drawn = s'.drawn ∧ (s.hushed, s.got) = (s'.hushed, s'.got) ∧ (Z shape b).Rel s.back s'.back T
  have draw s s' T (h : R s s' T) : Lin R T s.draw s'.draw := by
    obtain ⟨h₁, h₂, s₀, e, e', o⟩ := h
    unfold Rear.draw
    rw [← h₁]
    split
    · exact .pure ⟨h₁, h₂, s₀, e, e', o⟩
    · exact .rand _ fun d => .pure ⟨rfl, h₂, { s₀ with decoy := d }, by rw [e]; rfl, by rw [e']; rfl, o⟩
  refine ⟨R, .pure ⟨rfl, rfl, { decoy := [] }, rfl, rfl, by simp [Z, Own, Shop.held]⟩, ?_, fun _ _ _ _ h => h,
    fun _ _ _ _ _ => rfl⟩
  intro q s s' T h
  refine (draw s s' T h).bind ?_
  rintro ⟨x, d, u, g⟩ ⟨x', _, _, _⟩ T ⟨rfl, ⟨⟩, h⟩
  have e : x.stored = x'.stored ∧ x.jobs = x'.jobs ∧ x.shop.keys.map (·.1) = x'.shop.keys.map (·.1) := by
    obtain ⟨s₀, rfl, rfl, -⟩ := h
    exact ⟨rfl, rfl, by simp [Z, Back.map, Shop.map]⟩
  have op {T} {y : Back K S} {y'} (h : (Z shape b).Rel (SK := SK) y y' T) : y.opened = y'.opened := by
    obtain ⟨s₀, rfl, rfl, -⟩ := h; rfl
  rcases q with _ | q | ⟨c, i, a, pw⟩ | ⟨c, i, pw⟩ | ⟨c, j⟩
  on_goal 5 =>
    simp only [Rear.act]
    cases g.lookup j
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · exact lin_map (back_lin shape b (.rekey c _) x x' T h) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  · exact .pure ⟨rfl, rfl, rfl, h⟩
  · have k := back_lin shape b q _ _ T h
    cases q
    case rekey => exact .pure ⟨rfl, rfl, rfl, h⟩
    case finish => exact lin_map k fun _ _ _ e => ⟨by rw [e.1], rfl, by simp only [show x.opened = x'.opened from op h, op e.2], e.2⟩
    all_goals exact lin_map k fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
  all_goals
    simp only [Rear.act, ← e.1, ← e.2.1, ← e.2.2]
    cases x.stored[i]?
    · exact .pure ⟨rfl, rfl, rfl, h⟩
    · exact lin_map (begin_lin shape b _ _ _ _ _ _ _ T h) fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩

def More.price (a : Price) : More → ℕ
  | .draw => 0
  | .call q => q.cost a
  | .move .. => a.start * 2
  | _ => a.block * 2 + a.start

theorem Rear.act_cost {K St SK} (a : Price) (b q) {s : Rear K St} (h : s.back.shop.Small) :
    Sp a (·.2.back.shop.Small) (Rear.act (SK := SK) shape b q s) (q.price a) := by
  rcases q with _ | q | ⟨c, i, _, pw⟩ | ⟨c, i, pw⟩ | ⟨c, j⟩
  on_goal 5 =>
    simp only [Rear.act]
    cases s.got.lookup j
    · exact h
    · exact (Back.step_cost (SK := SK) (a := a) shape b (.rekey c _) h).map (fun _ e => e) le_rfl
  · exact h
  · have k := Back.step_cost (SK := SK) (a := a) shape b q h
    cases q
    case rekey => exact h
    all_goals exact k.map (fun _ e => e) le_rfl
  all_goals
    simp only [Rear.act, Back.begin]
    cases s.back.stored[i]?
    · exact h
    · exact ((Shop.step_cost shape _ h).map (T := fun o : _ × Back K St => o.2.shop.Small) (fun _ e => e) le_rfl).map (fun _ e => e) le_rfl

def More.cost (a : Price) (q : More) : ℕ := a.rand + q.price a

def more_costed (b) (a : Price) (r) : (more shape b).Costed a r (More.cost a) (fun _ => 0) 0 where
  I _ s := s.back.shop.Small
  init := Comp.SP.pure' ⟨by simp, by simp⟩
  step q _ s h := by
    have draw : Sp a (·.back.shop.Small) (Rear.draw (SK := ℕ) s) a.rand := by
      unfold Rear.draw
      split
      · exact Comp.SP.pure' h
      · exact (Comp.SP.ask _).map (fun _ _ => h) le_rfl
    exact draw.bind (fun o e => by rw [More.cost, Nat.add_sub_cancel_left]; exact Rear.act_cost shape a b q e) (Nat.le_add_right ..)
  tick _ _ _ h := h

def more_covered (b U) : Covered (more shape b) More.weights U where
  v := More.cost
  u _ := 0
  costed a := have C := more_costed shape b a a.rand
    { I := fun _ => C.I 0, init := C.init, step := fun q _ s h => C.step q 0 s h, tick := fun n _ => C.tick n 0 }
  u_le _ := Nat.zero_le _
  none := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  gen := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  eval := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  load := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  start := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  fin := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  corrupt := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]
  block := by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> simp [More.cost, More.price, Blind.cost, More.weights]

end Sylvanite.Pw.Account
