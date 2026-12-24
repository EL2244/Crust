import Common.Channels.Proof.Apart.Plan
import Common.Channels.Proof.IdealEmit
/-! # The remade messages are draws alone -/
noncomputable section
namespace Common.Channels.Apart
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O β σ : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop} {i : τ.Id}
  {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))

theorem dropL {α γ δ : Type} {Rel : α → γ → Prop} (q : PMF δ) {f : δ → PMF α} {p : PMF γ} (c : ∀ b, Cp Rel (f b) p) :
    Cp Rel (q.bind f) p := fun F F' h1 hF => by
  rw [one_mul, add_zero, mean_bind]
  exact mean_le q fun b _ => by simpa using c b F F' h1 hF
theorem law_draws (h : (x : Q) → σ → PMF (R x × σ)) (p : Draws β) (s : σ) :
    lawWith h (p.via fun x => x.elim) s = p.law.map (·, s) := by
  induction p with
  | ret a => exact ((congrArg (PMF.map (·, s)) (law_pure a)).trans (PMF.pure_map (·, s) a)).symm
  | draw d k ih =>
    have e : Draws.law (.draw d k) = d.bind fun a => Draws.law (k a) := by
      show PMF.map _ (d.bind _) = _
      rw [PMF.map_bind]; rfl
    rw [e, PMF.map_bind]; exact congrArg _ (funext ih)
  | ask x => exact x.elim
theorem lookup_via {X Y : Type} [Fintype Y] [Nonempty Y] (T : X → Option Y) (x : X) : (lookup T x : Prog Q R _).via g = lookup T x := by
  unfold lookup; split <;> rfl
theorem afresh_via (c : Cut Γ) (a T ts) : (afresh bad c i a T ts : Prog Q R _).via g = afresh bad c i a T ts := by
  unfold afresh
  generalize List.zip _ ts = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mapM_cons, via_bind, via_pure, ih]
    split_ifs <;> rfl
theorem again_via (a r) (l : List (τ.Id × Γ.Tag)) (w) : (again bad i a r l w : Prog Q R _).via g = again bad i a r l w := by
  induction l generalizing w with
  | nil => rfl
  | cons y l ih =>
    simp only [again]
    split_ifs <;> simp only [via_bind, via_pure, via_map, lookup_via, ih]
theorem remake_via (e : Γ.Proof) (w x m) : (remake bad i e w x m : Prog Q R _).via g = remake bad i e w x m := by
  cases x <;> cases m <;> simp only [remake, via_map, via_pure, afresh_via, again_via]
  split_ifs <;> rfl
/-- The law of a remade message. -/
def remade (bad : τ.Id → Prop) (i : τ.Id) (e : Γ.Proof) (w : Extra Γ) (x : Act ρ Unit Unit) (m : Γ.Msg) :
    PMF (Γ.Msg × Extra Γ) := Draws.law (remake bad i e w x m)
theorem law_remake (h : (x : Q) → σ → PMF (R x × σ)) (e : Γ.Proof) (w x m) (s : σ) :
    lawWith h (remake bad i e w x m) s = (remade bad i e w x m).map (·, s) := by
  rw [remade, ← law_draws h, remake_via]
theorem again_cut (a r) (l : List (τ.Id × Γ.Tag)) (w) : Leaves (fun z => z.2.cut = w.cut) (again bad i a r l w : Prog Q R _) := by
  induction l generalizing w with
  | nil => rfl
  | cons y l ih =>
    simp only [again]
    split_ifs <;> exact leaves_bind _ fun z => leaves_bind' (ih _) fun _ h => h
theorem remade_cut (e : Γ.Proof) (w x m) : ∀ r ∈ (remade bad i e w x m).support, r.2.cut = w.cut := by
  have : Leaves (fun z => z.2.cut = w.cut) (remake bad i e w x m : Draws _) := by
    cases x <;> cases m <;> simp only [remake] <;> (try split_ifs) <;>
      first | rfl | exact leaves_bind _ fun _ => rfl | exact leaves_bind' (again_cut ..) fun _ h => h
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_leaves this _ y hy
/-- Only an empty echo reads the reply. -/
theorem remade_reply {e e' : Γ.Proof} (w) (x : Act ρ ρ.V ρ.D) (m) (h : e = e' ∨ ∀ a, x ≠ .passes a) :
    remade bad i e w x.head m = remade bad i e' w x.head m := by
  rcases h with rfl | h
  · rfl
  · cases x with
    | passes a => exact absurd rfl (h a)
    | _ => cases m <;> rfl
theorem screen_cases (c : Cut Γ) (e : Γ.Proof) :
    screen bad c i e = .none ∨ screen bad c i e = e ∧ ∀ a ∈ place e, ¬ Lonely bad c i a := by
  unfold screen; split_ifs with h
  exacts [.inl rfl, .inr ⟨rfl, fun a m l => h ⟨a, m, l⟩⟩]
theorem screen_releases {c : Cut Γ} {e : Γ.Proof} {a} (h : (screen bad c i e).releases = some a) : ¬ Lonely bad c i a := by
  rcases screen_cases (bad := bad) (i := i) c e with k | ⟨k, l⟩ <;> rw [k] at h
  · cases h
  · cases e <;> cases h; exact l _ rfl
theorem hear_none (s : Sim Γ) : Leaves (fun r => ¬ r.1) (s.hear bad i .none) := fun _ => id
theorem Lonely.mono {c : Cut Γ} {a} (h : Lonely bad c i a) (p : Cut Γ) : Lonely bad (c ⊔ p) i a :=
  let ⟨j, m, k⟩ := h; ⟨j, m, k.1, .inl k.2⟩

/-! ## The layer over the ideal host -/
variable (E : Env O RO)
abbrev layered (bad : τ.Id → Prop) (fresh : Bool) := under (beside E (idealCore (Γ := Γ) bad)) (wrap bad fresh)
theorem layered_hear (fresh) (hi : ¬ bad i) (e) (w : Wrap Γ) (u : E.σ) (s : IdealSt Γ) : let e' := screen bad w.1.cut i e
    layered E bad fresh (.inr (.inl (.hear i e))) (w, u, s) = (lawWith (lookH bad) (s.sim.hear bad i e') s.board).map fun r =>
      let o := if verdict bad r.2 e' r.1.1 then some e' else none
      (verdict bad r.2 e' r.1.1, (w.1, update w.2 i o), u, ⟨r.1.2, update s.cur i o, r.2⟩) := by
  intro e'
  show PMF.map _ (PMF.bind (beside E (idealCore bad) (.inr (Core.hear i e')) (u, s)) _) = _
  rw [beside, idealCore, if_neg hi, law_onBoard, PMF.map_comp, PMF.bind_map, PMF.map_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun r => PMF.pure_map ..)
theorem law_emit (hi : ¬ bad i) (n) (x : Act ρ ρ.V ρ.D) (h : Act ρ Unit Unit) (w : Wrap Γ) (u : E.σ) (s : IdealSt Γ) (al : Allowed (s.cur i) (s.sim.loc i) x) :
    lawWith (beside E (idealCore bad)) ((.ask (.inr (.emit i n x)) .ret : Channels.Around O RO Γ Γ.Msg) >>= fun m =>
      (fun r => (r.1, r.2, w.2)) <$> remake bad i ((w.2 i).getD .none) w.1 h m) (u, s) =
    (lawWith (lookH bad) (s.sim.emit bad i n ((s.cur i).getD .none) x.head) (s.board.act bad i x).2).bind fun r =>
      (remade bad i ((w.2 i).getD .none) w.1 h r.1.1).map fun z => ((z.1, z.2, w.2), u, ⟨r.1.2, s.cur, r.2⟩) := by
  rw [lawWith_seq]
  erw [lawWith_call]
  rw [beside, idealCore, if_neg (not_or.2 ⟨hi, not_not.2 al⟩), law_onBoard, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  simp only [comp_apply, lawWith_map, law_remake, PMF.map_comp]; rfl
end Common.Channels.Apart
