import OutsideTables.Known.Proof.Values

/-! # Hosts under an invariant, and requests that stay filed -/
noncomputable section
namespace OutsideTables.Wire.Known
open Common Common.KeyOnly SeedEngine Finset Function Classical
section General
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := leaves_bind h fun _ h => h
theorem leaves_all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_true (x : Prog Q R α) : Leaves (fun _ => True) x := leaves_all x fun _ => trivial
theorem leaves_mono {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  rw [← bind_pure x]; exact leaves_bind h i
theorem leaves_serve {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b) s
  | ask z _ ih => exact leaves_bind (leaves_true (k z s)) fun r _ => ih r.1 (h r.1) r.2
theorem bind_leaves {P : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact e a h
  | draw q _ ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask z _ ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem map_leaves {P : α → Prop} {x : Prog Q R α} {f g : α → β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) : f <$> x = g <$> x :=
  bind_leaves h fun a ha => congrArg Prog.ret (e a ha)
/-- `serve_abs` on the states that meet an invariant. -/
theorem serve_abs_on (I : σ → Prop) (abs : σ → τ) {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (e : ∀ x s, I s → (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s) ∧ Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    (fun r => (r.1, abs r.2)) <$> p.serve h s = p.serve h' (abs s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih _ s hs]
  | hc x k ih =>
    simp only [serve_seq, serve_call, ← (e x s hs).1, bind_map_left, map_bind]
    exact bind_leaves (e x s hs).2 fun r hr => ih r.1 r.2 hr
end General
variable {p : Profile} {C : Finset p.Helper} {Cs : Finset p.Holder} {cap : ℕ}
theorem list_orders (B : Book p) (j n) (g : Open p → Option (Book p)) (h : ∀ o, ∀ B' ∈ g o, B'.orders = B.orders) : (B.onList j n g).2.orders = B.orders := by
  unfold Book.onList
  rcases B.lists j n with _ | o
  · rfl
  · rcases e : g o with _ | B'
    · simp only [Option.elim, e]; rfl
    · simp only [Option.elim, e]; exact h o B' e
theorem mask_orders (gate : Prop) (k j n i) (B : Book p) : Leaves (fun r => r.2.orders = B.orders) (B.act C Cs cap gate k (.mask j n i)) := by
  simp only [Book.act]
  generalize pick k = q
  rcases B.lists j n with _ | o
  · exact rfl
  rw [Option.elim_some]
  rcases o.seeds with _ | e
  · exact rfl
  dsimp only
  split_ifs
  swap
  · exact rfl
  refine leaves_bind (leaves_true _) fun π _ => ?_
  rcases π with _ | π
  · exact rfl
  dsimp only
  generalize Book.records _ n = r
  rcases r with _ | r
  · exact rfl
  rw [Option.elim_some]
  split_ifs
  · exact leaves_map (leaves_all _ fun _ => rfl)
  · exact rfl
theorem act_orders (gate : Prop) (k) (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (B : Book p) :
    Leaves (fun r => r.2.orders = B.orders) (B.act C Cs cap gate k x) := by
  cases x
  case order b y => exact (hx b y rfl).elim
  case mask => exact mask_orders ..
  case seeds | «open» | answer | respond | «show» =>
    refine list_orders B _ _ _ fun o B' e => ?_
    repeat' split at e
    all_goals cases e
    all_goals rfl
  case ask n i =>
    rw [Book.act]
    rcases B.records n with _ | r
    · exact rfl
    rw [Option.elim_some]
    rcases r.masks i with _ | y
    · exact rfl
    rw [Option.elim_some]
    split
    exacts [leaves_map (leaves_all _ fun _ => rfl), rfl]
  case spend j y =>
    show (Prod.snd (_, _) : Book p).orders = _
    dsimp only; split <;> rfl
  all_goals simp only [Book.act]
  all_goals repeat' split
  all_goals first | exact rfl | exact leaves_map (leaves_all _ fun _ => rfl)
theorem step_orders (gate : Prop) (x : OutsideTables.Call p) (hx : ∀ b y, x ≠ .order b y) (B : Book p) :
    Leaves (fun r => r.2.orders = B.orders) (Book.step C Cs cap gate x B) := by
  unfold Book.step
  split
  · exact act_orders gate _ x hx B
  split
  · split_ifs
    exacts [rfl, leaves_map (leaves_all _ fun _ => rfl)]
  · exact rfl

end OutsideTables.Wire.Known
