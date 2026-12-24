import LargeFew.Proof.Wire.Ends.Relay

/-! # Honest parties read nothing of the records of the functionality -/
noncomputable section
namespace LargeFew.Wire.Ends
open Common Common.KeyOnly Function Classical Finset
variable {p : Profile} {α β : Type} {g : Bytes → Out} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {key : Key} {B B' : Book p}

/-- The book with other records. -/
def ghost (b : Listing p → Option p.Signer) (r : Coin p → Option (Record p)) (B : Book p) : Book p := { B with barred := b, records := r }
def Ghost (B B' : Book p) : Prop := ∃ b r, B' = ghost b r B
/-- The calls whose code reads and writes no record. -/
def Blind : Call p → Prop | .list .. | .void .. | .number .. | .ask _ => False | _ => True
theorem onList_ghost {b r j n} {f f' : View p → Option (Book p)} (h : ∀ v, f' v = (f v).map (ghost b r)) :
    (ghost b r B).onList j n f' = ((B.onList j n f).1, ghost b r (B.onList j n f).2) := by
  unfold Book.onList
  change (B.lists j n).elim _ _ = _
  rcases B.lists j n with _ | v
  · rfl
  · simp only [Option.elim, h]; rcases f v with _ | D <;> rfl
theorem act_ghost {b r} (gate k) {x : Call p} (hx : Blind x) :
    (ghost b r B).act C Cs Q gate k x = (fun o => (o.1, ghost b r o.2)) <$> B.act C Cs Q gate k x := by
  cases x with
  | list | void | number | ask => exact hx.elim
  | key | plus | erase | forget | close | restart => rfl
  | nonce | kit | commit =>
    simp only [Book.act, apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
  | batch | hold | hand | draw | take =>
    simp only [Book.act, map_pure, apply_ite (fun o : _ × Book p => (o.1, ghost b r o.2))]; rfl
  | seeds | respond | «show» =>
    simp only [Book.act, map_pure]
    exact congrArg pure (onList_ghost fun v => by simp only [apply_ite (Option.map _)]; rfl)
  | spend j y =>
    simp only [Book.act, map_pure]
    change pure (True, match B.mark j y with | .listed n | .masked n => _ | _ => _) = _
    rcases B.mark j y with _ | _ | _ | _ <;> rfl
  | step j n numbers count said =>
    simp only [Book.act]
    change (B.lists j n).elim _ _ = _
    rcases B.lists j n with _ | v
    · rfl
    simp only [Option.elim]
    split
    · split_ifs
      · simp only [_root_.map_bind, apply_ite (Functor.map _), map_pure]; rfl
      · rfl
    · rfl
theorem step_ghost {b r} (gate) {x : Call p} (hx : Blind x) :
    (ghost b r B).step C Cs Q gate x = (fun o => (o.1, ghost b r o.2)) <$> B.step C Cs Q gate x := by
  rcases hk : B.key with _ | k
  · have hk' : (ghost b r B).key = none := hk
    unfold Book.step; rw [hk, hk']; dsimp only
    split
    · simp only [apply_ite (Functor.map _), Functor.map_map, map_pure]; rfl
    · rfl
  · rw [step_some hk, step_some (B := ghost b r B) hk, act_ghost gate k hx]
theorem Ghost.note (h : Ghost B B') (r : Record p) : Ghost B (B'.note r) := by obtain ⟨b, r', rfl⟩ := h; exact ⟨b, _, rfl⟩
/-- The calls of the functionality change records alone. -/
theorem Ghost.step (h : Ghost B B') (gate e V) {x : Call p} (hx : ¬ Blind x) (hx' : ¬ IsList x) :
    ∀ o ∈ (lawWith (whole g key e) (B'.step C Cs Q gate x) V).support, Ghost B o.1.2 ∧ o.2 = V := by
  have stay {γ : Type} (a : γ) : ∀ o ∈ (lawWith (whole g key e) (pure (a, B')) V).support, Ghost B o.1.2 ∧ o.2 = V := fun o ho => by
    rw [mem_lawWith_pure.1 ho]; exact ⟨h, rfl⟩
  rcases hk : B'.key with _ | k
  · cases x <;> first | exact (hx trivial).elim | exact (hx' trivial).elim | (simp only [Book.step, hk]; exact stay _)
  rw [step_some hk]
  cases x with
  | void l j =>
    simp only [Book.act]; split_ifs
    · intro o ho; rw [mem_lawWith_pure.1 ho]; obtain ⟨b, r, rfl⟩ := h; exact ⟨⟨_, r, rfl⟩, rfl⟩
    · exact stay _
  | number n i π =>
    simp only [Book.act]
    rcases B'.records n with _ | r
    · exact stay _
    simp only [Option.elim]; split_ifs
    · intro o ho
      simp only [lawWith_map, vault, lawWith_call, whole, Vault.answer, pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho
      rw [ho]; exact ⟨h.note _, rfl⟩
    · exact stay _
  | ask v =>
    simp only [Book.act]
    rcases B'.records v.list.coin with _ | r
    · exact stay _
    simp only [Option.elim]
    rcases r.numbers r.asked with _ | y
    · exact stay _
    dsimp only; split_ifs
    · intro o ho
      simp only [lawWith_map, vault, lawWith_call, whole, Vault.answer, pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho
      rw [ho]; exact ⟨h.note _, rfl⟩
    · exact stay _
  | list => exact (hx' trivial).elim
  | _ => exact (hx trivial).elim
theorem Ghost.afterList (h : Ghost B B') (j l named named' e) : Ghost (afterList Cs B j l named e) (afterList Cs B' j l named' e) := by
  obtain ⟨b, r, rfl⟩ := h
  unfold Ends.afterList
  change Ghost _ (if (B.marked j l).Agreed Cs (base l) then _ else _)
  split_ifs <;> exact ⟨_, _, rfl⟩

end LargeFew.Wire.Ends
