import Pingo.Game.Inner.Secrets.Strip

/-! # Pingo: the true game under other salts -/
noncomputable section
namespace Pingo.Game.Secrets
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family}

/-- The attempts of all signers. -/
abbrev Att (Γ : Family) := Dig × Serial × Serial × Place Γ
/-- The state with the salts `v`. -/
def salted (v : Att Γ → Salt) (s : Truth Γ) : Truth Γ :=
  { s with att := fun p b k j => (s.att p b k j).map fun a => { a with salt := v (p, b, k, j) } }
def resalt {β : Type} (v : Att Γ → Salt) (r : β × Truth Γ) : β × Truth Γ := (r.1, salted v r.2)
theorem salted_put (v : Att Γ → Salt) (s : Truth Γ) (p b k j) (x : Secret Γ) :
    salted v (s.put p b k j x) = (salted v s).put p b k j { x with salt := v (p, b, k, j) } := by
  simp only [salted, Truth.put]
  congr 1; funext p' b' k' j'
  split_ifs with h
  · cases h; rfl
  · rfl
theorem put_salted (v : Att Γ → Salt) (s : Truth Γ) (p b k j) (x : Secret Γ) (u : Salt) :
    (salted (update v (p, b, k, j) u) s).put p b k j x = (salted v s).put p b k j x := by
  simp only [salted, Truth.put]
  congr 1; funext p' b' k' j'
  split_ifs with h
  · rfl
  · rw [update_of_ne h]
theorem salted_nonce (v : Att Γ → Salt) (s : Truth Γ) (p b k j) :
    ((salted v s).att p b k j).elim 0 (·.nonce) = (s.att p b k j).elim 0 (·.nonce) := by
  simp only [salted]; cases s.att p b k j <;> rfl
/-- The calls that read no salt. -/
def Saltless : Inner Γ → Prop
  | .leaf .. | .tryLeaf .. | .prove .. => False
  | _ => True
section
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ) (l : Ledger Γ) (v : Att Γ → Salt)
theorem covering_salted (ct : Dig) (j i : Place Γ) (s : Truth Γ) :
    covering ct j i (salted v s) = resalt v <$> covering ct j i s := by
  simp only [covering, map_elim, map_pure, Functor.map_map]; rfl
theorem truth_salted (x : Inner Γ) (hx : Saltless x) (s : Truth Γ) :
    truth C key part l x (salted v s) = resalt v <$> truth C key part l x s := by
  cases x
  case leaf => exact hx.elim
  case tryLeaf => exact hx.elim
  case prove => exact hx.elim
  case reply ct j known =>
    simp only [truth, map_elim, map_pure]
    congr 1; funext ⟨pid, b, L⟩
    refine foldlM_comm (resalt v) (fun a i => ?_) _ (s.sd pid b j + known, s)
    split_ifs
    · simp only [Functor.map_map, resalt, covering_salted]
    · rfl
  case gate => simp only [truth, map_elim, map_pure, Functor.map_map, covering_salted]; rfl
  case weights => simp only [truth, map_pure, app_elim (resalt _)]; rfl
  case coin => simp only [truth, map_pure, app_elim (resalt _)]; rfl
  case tryKey => simp only [truth, map_pure, app_elim (resalt _), apply_dite (resalt _), apply_ite (resalt _)]; rfl
  case respond => simp only [truth, map_elim, map_pure, map_bind, apply_ite (Functor.map (resalt _)), salted_nonce]; rfl
  case opens => simp only [truth, map_elim, map_pure, map_bind, salted_nonce]; rfl
  case cells pid b k j w =>
    simp only [truth]
    rcases l.layout pid with _ | L
    · rfl
    rcases e : s.att pid b k j with _ | a
    · simp only [salted, e]; rfl
    · have : (salted v s).att pid b k j = some { a with salt := v (pid, b, k, j) } := by simp only [salted, e]; rfl
      simp only [this, Option.bind_some, Option.map_some, Option.elim_some, map_bind, map_pure, resalt]
      congr 1; funext y; congr 1; funext u
      rw [← salted_put v s pid b k j { a with nonce := y.1, held := y.2 }]; rfl
  case score pid b k j w =>
    simp only [truth]
    rcases l.layout pid with _ | L
    · rfl
    rcases e : s.att pid b k j with _ | a
    · simp only [salted, e]; rfl
    · have : (salted v s).att pid b k j = some { a with salt := v (pid, b, k, j) } := by simp only [salted, e]; rfl
      simp only [this, Option.bind_some, Option.map_some, Option.elim_some, map_bind, map_pure, resalt, salted_put]
      rfl
  all_goals (simp only [truth, map_elim, map_pure, map_bind, Functor.map_map]; try rfl)
theorem truth_prove {ct : Dig} {pid b L} (e : l.place ct = some (pid, b, L)) (k : Serial) (j : Place Γ) (s : Truth Γ) :
    truth C key part l (.prove ct k j) (salted v s) =
      (fun r => (r.1.map fun y => (v (pid, b, k, j), y.2), salted v r.2)) <$> truth C key part l (.prove ct k j) s := by
  simp only [truth, e, Option.bind_some]
  rcases e : s.att pid b k j with _ | a
  · simp only [salted, e]; rfl
  have : (salted v s).att pid b k j = some { a with salt := v (pid, b, k, j) } := by simp only [salted, e]; rfl
  rw [this]
  rcases l.twist pid b k j with _ | w
  · rfl
  rcases l.scored pid b k j with _ | ⟨c, o⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.elim_some, map_bind, map_pure]
  congr 1; funext ϱ; congr 1
  rw [app_elim (fun r : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × Truth Γ =>
    (r.1.map fun y => (v (pid, b, k, j), y.2), salted v r.2))]
  congr 1; funext val
  rw [apply_ite (fun r : Option (Salt × (Leaf → ℤ) × (Later → ℤ)) × Truth Γ =>
    (r.1.map fun y => (v (pid, b, k, j), y.2), salted v r.2))]
  rfl
end
end Pingo.Game.Secrets
