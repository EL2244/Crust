import Refine.RangeKeys.Proof.Game.Plays
import Refine.Nilas.Proof.Bridge
import RangeKeys.Witness.Steps
/-! # The moves of the game at fixed tables -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function
open Refine.Nilas (label eval eval_pure eval_bind eval_call bodyBytes padBytes)
open _root_.RangeKeys (Setting Party Label Op Cover Coins Request Ask Need act real Full.poly Full.Point Full.Move Full.host)

section Eval
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
theorem eval_via (g : (x : Q') → R' x) {h : (x : Q) → Prog Q' R' (R x)} {u : (x : Q) → R x} (e : ∀ x, eval g (h x) = some (u x))
    (p : Prog Q R α) : eval g (p.via h) = eval u p := by
  induction p with
  | ret a => rfl
  | draw l k ih => rfl
  | ask x k ih => exact (eval_bind g (h x) _).trans (by rw [e]; exact ih _)
@[simp] theorem eval_map (g : (x : Q) → R x) (f : α → β) (p : Prog Q R α) : eval g (f <$> p) = (eval g p).map f := by
  refine (eval_bind g p fun a => pure (f a)).trans ?_
  cases eval g p <;> rfl
theorem eval_each {g : (x : Q) → R x} {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (h : ∀ i, eval g (f i) = some (v i)) :
    eval g (each n f) = some v := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, eval_bind, h, Option.bind_some, ih fun i => h i.succ, eval_pure]
    exact congrArg some (Fin.cons_self_tail v)
end Eval

variable {F : Frame} (W : World F) (κ : Fin F.G.U) (l : Party F.G)
/-- The tables of the first game, whose coins come from seeds. -/
def lower {G : Setting} {sam : Sampler G} (T : Table sam) : (z : _root_.RangeKeys.Point G) → z.Ans
  | .h x => T (.h x) | .g e op => T (.g e op) | .coins e => coins T e
theorem eval_route {G : Setting} {sam : Sampler G} (T : Table sam) (z) : eval T (_root_.RangeKeys.Full.route z) = some (lower T z) := by
  cases z <;> rfl
/-- The answers to the needs of the steps. -/
abbrev needs : (x : Need F.G) → x.Ans := _root_.RangeKeys.Witness.ans (lower W.T) F.g.a.2
theorem eval_shares (π w) : eval (lower W.T) (_root_.RangeKeys.shares κ l π w) =
    some (_root_.RangeKeys.Witness.shareAt (lower W.T) κ l π w) :=
  eval_each fun i => by unfold _root_.RangeKeys.Witness.shareAt; split <;> rfl
theorem eval_real (x : Need F.G) : eval (lower W.T) (real F.g.a.2 x) = some (needs W x) := by
  cases x with
  | openings κ π w l => simp only [real, eval_map, eval_shares]; rfl
  | response κ π v l c => simp only [real, eval_bind, eval_shares]; rfl
  | _ => rfl
variable {W κ l}
theorem serves (hl : l ∉ F.G.C) {x : Ask F.G} {out} {s : State F.G} {s₁}
    (h : eval (needs W) (act s.1 κ l F.g.a x) = some (out, s₁)) : Serves W κ l x out s (s₁, s.2) := by
  unfold Serves Does
  simp only [Full.host, eval_map, eval_via _ (eval_route W.T), _root_.RangeKeys.host, if_neg hl]
  have : ∀ p : Prog _ _ (Option x.Value × _root_.RangeKeys.State F.G), eval (lower W.T)
      ((p.via fun y => (call (Sum.inl y) : Prog _ (_root_.RangeKeys.Below F.G) _)).via
        (_root_.RangeKeys.below F.g.a.2 W.sk)) = eval (needs W) p := fun p => by
    induction p with
    | ret a => rfl
    | draw l k ih => rfl
    | ask y k ih => exact (eval_bind _ (real F.g.a.2 y) _).trans (by rw [eval_real]; exact ih _)
  rw [this, h]; rfl

/-- A step of party l in session κ changes nothing of other processes, and what is set stays. -/
structure Moved (κ : Fin F.G.U) (l : Party F.G) (s s' : State F.G) : Prop where
  le : s.1.Le s'.1
  other : ∀ κ' l', ¬ (κ' = κ ∧ l' = l) → s'.1.proc κ' l' = s.1.proc κ' l' ∧ (s'.1.dealt κ' l' ↔ s.1.dealt κ' l') ∧
    ((κ', l') ∈ s'.2 ↔ (κ', l') ∈ s.2)
theorem Moved.refl (s : State F.G) : Moved κ l s s := ⟨.refl _, fun _ _ _ => ⟨rfl, .rfl, .rfl⟩⟩
theorem Moved.trans {s s' s'' : State F.G} (h : Moved κ l s s') (h' : Moved κ l s' s'') : Moved κ l s s'' :=
  ⟨⟨fun a b => ⟨fun i x e => (h'.le.proc a b).got i x ((h.le.proc a b).got i x e),
      fun x e => (h'.le.proc a b).deal x ((h.le.proc a b).deal x e), fun x e => (h'.le.proc a b).plan x ((h.le.proc a b).plan x e),
      fun x e => (h'.le.proc a b).t x ((h.le.proc a b).t x e), fun v x e => (h'.le.proc a b).req v x ((h.le.proc a b).req v x e),
      fun v x e => (h'.le.proc a b).known v x ((h.le.proc a b).known v x e)⟩,
    fun a b e => h'.le.dealt a b (h.le.dealt a b e), fun x e => h'.le.vouched x (h.le.vouched x e)⟩,
  fun a b n => ⟨(h'.other a b n).1.trans (h.other a b n).1, (h'.other a b n).2.1.trans (h.other a b n).2.1,
    (h'.other a b n).2.2.trans (h.other a b n).2.2⟩⟩
theorem Moved.of_next {s : State F.G} {s₁} (h : _root_.RangeKeys.Next F.g.a s.1 κ l s₁) : Moved κ l s (s₁, s.2) := by
  refine ⟨h.le, fun κ' l' n => ?_⟩
  have put : ∀ p, (s.1.put κ l p).proc κ' l' = s.1.proc κ' l' := fun p => by rw [_root_.RangeKeys.put_proc, if_neg n]
  cases h with
  | same => exact ⟨rfl, .rfl, .rfl⟩
  | dealt =>
    refine ⟨rfl, ?_, .rfl⟩
    by_cases h1 : κ' = κ
    · subst h1; simp [update_of_ne (fun e : l' = l => n ⟨rfl, e⟩)]
    · simp [h1]
  | _ => exact ⟨put _, .rfl, .rfl⟩

theorem held_after {κ' l'} (n : ¬ (κ' = κ ∧ l' = l)) (x y : Local) : held (W.after κ l x y) κ' l' = held W κ' l' := by
  funext i
  have : (W.after κ l x y).bad κ' l' = W.bad κ' l' ∧ (W.after κ l x y).T = W.T := by
    unfold World.after; split
    · refine ⟨?_, rfl⟩
      by_cases h1 : κ' = κ
      · subst h1; simp [update_of_ne (fun e : l' = l => n ⟨rfl, e⟩)]
      · simp [h1]
    · exact ⟨rfl, rfl⟩
  simp only [held, this.1, this.2]
/-- Other processes stay in step. -/
theorem Plays.frame {W' : World F} {κ' l'} {s s' : State F.G} (m : Moved κ l s s') (n : ¬ (κ' = κ ∧ l' = l))
    (hT : W'.T = W.T) (hh : held W' κ' l' = held W κ' l') {x : Local} (h : Plays W κ' l' s x) : Plays W' κ' l' s' x := by
  obtain ⟨e, e', e''⟩ := m.other κ' l' n
  have un : Unmoved κ' l' s → Unmoved κ' l' s' := by simp only [Unmoved, e, e', e'']; exact id
  have got : ∀ h, Got W κ' l' s h → Got W' κ' l' s' h := by simp only [Got, e, hh]; exact fun _ => id
  have ech : ∀ x d, EchoedIn W κ' l' s x d → EchoedIn W' κ' l' s' x d := fun x d h =>
    ⟨h.1, got _ h.2.1, h.2.2.1, h.2.2.2.1, e ▸ h.2.2.2.2⟩
  have sh : ∀ π, sharesAt W' κ' l' π = sharesAt W κ' l' π := fun π => by funext w j; simp only [sharesAt, hh]
  have su : ∀ π, sumAt W' κ' l' π = sumAt W κ' l' π := fun π => by funext w; simp only [sumAt, sh]
  have non : ∀ π y ns, NoncesIn W κ' l' s π y ns → NoncesIn W' κ' l' s' π y ns := fun π y ns h => by
    refine ⟨h.1, h.2.1, h.2.2.1, e ▸ h.2.2.2.1, fun v hv => ⟨?_, (h.2.2.2.2 v hv).2⟩⟩
    have h1 := (h.2.2.2.2 v hv).1
    simp only [NonceIn, e, sh, su] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    split at h2
    · rename_i c; rw [if_pos c]
      obtain ⟨r, c, a, b⟩ := h2
      exact ⟨r, c, m.le.holdsRequest a, b⟩
    · rename_i c; rw [if_neg c]
      refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_⟩
      have h3 := h2.2.2.2
      split at h3
      · rename_i c; rw [if_pos c]; exact h3
      · rename_i c; rw [if_neg c]
        obtain ⟨r, a, b, c, d⟩ := h3
        exact ⟨r, a, b, c, fun k => m.le.holdsRequest (d k)⟩
  cases x with
  | idle => exact un h
  | greeted x => exact ⟨h.1, un h.2⟩
  | joined x => exact ⟨h.1, h.2.1, un h.2.2⟩
  | dealt x => exact ⟨h.1, got _ h.2.1, by simpa only [e] using h.2.2⟩
  | checked x => exact ⟨h.1, got _ h.2.1, by simpa only [e] using h.2.2⟩
  | echoed x => obtain ⟨d, a, b⟩ := h; exact ⟨d, ech _ _ a, e ▸ b⟩
  | spared x => obtain ⟨d, a, b, c⟩ := h; exact ⟨d, ech _ _ a, m.le.holdsDeal b, e ▸ c⟩
  | planned x => obtain ⟨π, a, b, c, d⟩ := h; exact ⟨π, e ▸ a, ech _ _ b, c, e ▸ d⟩
  | opened x =>
    obtain ⟨π, a, b, c, d, f, g, i, j, k⟩ := h
    exact ⟨π, m.le.holdsPlan a, b, c, e ▸ d, f, g, su π ▸ i, non _ _ _ j, e ▸ k⟩
  | signer x =>
    obtain ⟨π, a, b, c, d, f, g, i, j, k⟩ := h
    exact ⟨π, m.le.holdsPlan a, b, c, d, e ▸ f, hT ▸ g, su π ▸ i, non _ _ _ j, e ▸ k⟩
  | gone => trivial

/-- The requests that the process has echoed after a step. -/
def reqAfter (q : ℕ → Option (Request F.G)) : Local → Call → Local × Told → ℕ → Option (Request F.G)
  | .signer x, .request req _ ctx M, (.signer y, some (.ok _)) => let v := number (req.take 4)
    if x.nonces[v]!.stage = .Fresh then
      update q v (some ⟨Nilas.formatted ctx M, y.nonces[v]!.mu, padFrom F.G.b (req.drop 4)⟩) else q
  | _, _, _ => q
/-- The challenges that the process has charged after a step. -/
def knownAfter (O : Oracles) (g : Group) (q : ℕ → Option (Fin 256 → ℤ)) : Local → Call → Local → ℕ → Option (Fin 256 → ℤ)
  | .signer x, .answer req, y => let v := number (req.take 4); let e := x.nonces[v]!
    if Charges v (.signer x) y then update q v (some (challenge O g e.mu
      (x.layout.opened O x.session.sid v (cut req 5 (51 * (g.f + 1))) (padFrom g.b e.sum)).2).2) else q
  | _, _, _ => q
variable (W κ l)
/-- The step from x on the call c is a chain of moves that keeps the process in step. -/
def Follows (s : State F.G) (O : Oracles) (x : Local) (c : Call) : Prop :=
  let y := step O F.g x c
  ∃ s', Moved κ l s s' ∧ Plays (W.after κ l x y.1) κ l s' y.1 ∧ ((s'.1.proc κ l).req = reqAfter (s.1.proc κ l).req x c y ∧
    (s'.1.proc κ l).known = knownAfter O F.g (s.1.proc κ l).known x c y.1) ∧
    match y.2 with
    | some (.ok reply) => Said W κ l s O s' reply x c y.1
    | _ => Silent W κ l s s' x c y.1

end Refine.RangeKeys.Bridge
