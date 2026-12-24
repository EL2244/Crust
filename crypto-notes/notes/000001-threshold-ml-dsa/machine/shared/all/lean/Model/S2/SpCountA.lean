import Model.S2.SpCountD
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO
open E2E.TR (GK SB Sh hid isVal kst)
variable {K : Kem1} {g g' : Call K → Big} {α : Type}

theorem callG_congr (s : ISt K) {c : Call K} (h : g c = g' c) {f f' : ISt K → Big → KP K α}
    (hf : ∀ s' b, s'.names = s.names → f s' b = f' s' b) : @ISt.callG K ⟨g⟩ s α c f = @ISt.callG K ⟨g'⟩ s α c f' := by
  unfold ISt.callG
  generalize own s c = o
  generalize look s.ro c = l
  rcases o with _ | x
  · rcases l with _ | b
    · show Prog.coin (.pure (g c)) _ = Prog.coin (.pure (g' c)) _
      rw [h]
      refine congrArg (Prog.coin _) (funext fun b => ?_)
      rw [hf _ _ (by unfold record; split <;> rfl)]
    · exact hf _ _ rfl
  · exact congrArg (Prog.coin _) (funext fun r => hf _ _ rfl)
theorem halfG_congr (s : ISt K) (n : KN K) (c : KCall K) (h : ∀ x ∈ valPt n c, g x = g' x) {f f' : ISt K → KN K → KP K α}
    (hf : ∀ s' u, s'.names = s.names → f s' u = f' s' u) : @ISt.halfG K ⟨g⟩ s α n c f = @ISt.halfG K ⟨g'⟩ s α n c f' := by
  cases n with
  | val v => exact callG_congr s (h _ List.mem_cons_self) fun s' b e => hf s' _ e
  | _ => exact hf s _ rfl
theorem compsG_congr (th : Y) (i : Id) (w : Wt) (l : List (Id × KN K)) (s : ISt K)
    (h : ∀ x ∈ l.flatMap fun x => valPt x.2 (.vtag x.1 i th w), g x = g' x) (f : ISt K → List (Id × KN K) → KP K α) :
    @ISt.compsG K ⟨g⟩ α th i w l s f = @ISt.compsG K ⟨g'⟩ α th i w l s f := by
  induction l generalizing s f with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨j, n⟩ := x
    have t : ∀ x ∈ l.flatMap fun x => valPt x.2 (.vtag x.1 i th w), g x = g' x := fun x hx =>
      h x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    cases n with
    | val v => exact callG_congr s (h _ (by rw [List.flatMap_cons]; exact List.mem_append_left _ List.mem_cons_self)) fun s' _ _ => ih s' t _
    | _ => exact ih s t _
theorem boxG_congr (cd : Codec) (kem : Bool) (s : ISt K) (q : BQ K) (h : ∀ x ∈ need s q, g x = g' x) :
    @boxG K ⟨g⟩ cd kem s q = @boxG K ⟨g'⟩ cd kem s q := by
  cases q with
  | ro c =>
    have e : g c = g' c := h c List.mem_cons_self
    have p : @ISt.peek K ⟨g⟩ s c = @ISt.peek K ⟨g'⟩ s c := by
      show (if _ then (look s.ro c).getD (g c) else g c) = if _ then (look s.ro c).getD (g' c) else g' c
      rw [e]
    simp only [boxG]
    rw [p, callG_congr s e fun _ _ _ => rfl]
  | derive a c =>
    simp only [boxG]
    split
    · next v _ e => exact callG_congr s (h _ (by simp only [need, e, valPt]; exact List.mem_cons_self)) fun _ _ _ => rfl
    all_goals rfl
  | pair a b i j cx lo hi =>
    simp only [boxG]
    refine halfG_congr s _ _ (fun x hx => h x (List.mem_append_left _ hx)) fun s' u e => ?_
    have n : s'.name b = s.name b := by unfold ISt.name; rw [e]
    rw [n]
    exact halfG_congr s' _ _ (fun x hx => h x (List.mem_append_right _ hx)) fun _ _ _ => rfl
  | eval a c =>
    simp only [boxG]
    split
    · next v _ e => exact callG_congr s (h _ (by simp only [need, e]; exact List.mem_cons_self)) fun _ _ _ => rfl
    all_goals rfl
  | check a c n tag =>
    simp only [boxG]
    split
    · next v e => exact callG_congr s (h _ (by simp only [need, e, valPt]; exact List.mem_cons_self)) fun _ _ _ => rfl
    · rfl
  | vkey th i w l =>
    simp only [boxG]
    exact compsG_congr th i w _ s (fun x hx => h x (by simp only [need]; rwa [List.flatMap_map] at hx)) _
  | «seal» sk th i w m hs =>
    simp only [boxG]
    split
    · next e =>
      exact congrArg (ISt.exposeAll _ s) (funext fun s' =>
        callG_congr s' (h _ (by simp only [need, e]; exact List.mem_cons_self)) fun _ _ _ => rfl)
    all_goals rfl
  | _ => rfl
theorem kst_congr (cd : Codec) (nk cm : Nat) (x : SB K) (q : BQ K) (h : ∀ c ∈ need x.1 q, g c = g' c) :
    @kst K ⟨g⟩ cd nk cm x q = @kst K ⟨g'⟩ cd nk cm x q := by
  show Prog.wrap (@boxG K ⟨g⟩ cd true) _ x q = Prog.wrap (@boxG K ⟨g'⟩ cd true) _ x q
  unfold Prog.wrap
  rw [boxG_congr cd true x.1 q h]
theorem valPt_len (n : KN K) (c : KCall K) : (valPt n c).length ≤ 1 := by
  cases n <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
theorem need_len (s : ISt K) (q : BQ K) : (need s q).length ≤ q.isCall := by
  cases q with
  | ro c => exact Nat.le_refl 1
  | derive a c => exact valPt_len ..
  | check a c n tag => exact valPt_len ..
  | pair a b i j cx lo hi =>
    have := valPt_len (s.name a) (.pair i j cx lo hi); have := valPt_len (s.name b) (.pair j i cx lo hi)
    simp only [need, List.length_append, BQ.isCall]; omega
  | eval a c => simp only [need, BQ.isCall]; (repeat' split) <;> simp
  | «seal» sk th i w m hs => simp only [need, BQ.isCall]; split <;> simp
  | vkey th i w l =>
    simp only [need, BQ.isCall]
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      have := valPt_len (s.name x.2) (.vtag x.1 i th w)
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; omega
  | _ => exact Nat.zero_le _
theorem need_pre (g₂ : IX K → Big) (x : SB K) (q : BQ K) : need (pre g₂ x q).1 q = need x.1 q := by
  unfold pre
  split
  · split
    · cases q <;> rfl
    · rfl
  · rfl
theorem pre_congr {g₂ g₂' : IX K → Big} (x : SB K) (q : BQ K) (h : ∀ k, wkey x.1 q = some k → g₂ (.inr k) = g₂' (.inr k)) :
    pre g₂ x q = pre g₂' x q := by
  unfold pre
  split
  · next k e => rw [h k e]
  · rfl

end E2E.S2.Sp
