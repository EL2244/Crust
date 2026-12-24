import LargeTables.Proof.Join.Normal.Left

/-! # The code of the second translator, served by the game on messages -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares Item)
open LargeTables.Wire (Stock)
namespace Normal

theorem serve_quiet {Q Q' Q'' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {h' : (x : Q) → σ → Prog Q'' R'' (R x × σ)} {k : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} {w : τ}
    (e : ∀ z t, (h z t).serve k w = (·, w) <$> h' z t) (c : Prog Q R α) (t : σ) : (c.serve h t).serve k w = (·, w) <$> c.serve h' t := by
  induction c using Prog.induction_do generalizing t with
  | hp a => simp
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, e, bind_map_left, map_bind, ih]

variable {p : Profile} {F : Frame p} {α β σ : Type} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key)
variable (F) in
abbrev RV := Two (Two (fun _ : Bytes => Out) (Wire.Turn.Reply (R := F.rings))) (Two (Hash.Ans F.setting) (Two (Table.Val (F := F)) (Wire.Table.Val (R := F.rings))))
/-- The code that answers the translator. -/
def relayCode : (x : (Bytes ⊕ Wire.Turn F.rings) ⊕ F.setting.Hash ⊕ F.Table ⊕ Wire.Table F.rings) → Stock F.rings → O F (RV F x × Stock F.rings)
  | .inl (.inl z), w => (·, w) <$> onHash z
  | .inl (.inr x), w => wiredO C C' N ν key x w
  | .inr (.inl z), w => (·, w) <$> onPrime (call z)
  | .inr (.inr (.inl z)), w => (·, w) <$> onKeys z
  | .inr (.inr (.inr z)), w => (·, w) <$> onSpare z
variable (w : Stock F.rings)
theorem own_serve (x : F.setting.Code α) : (x.via fun z => call (R := RV F) (.inr (.inl z))).serve (relayCode C C' N ν key) w = (·, w) <$> onPrime x := by
  rw [serve_via, onPrime, ← serve_still]; congr 1
theorem wired_serve (x : Wire.Turn F.rings) : (wired x).serve (relayCode C C' N ν key) w = wiredO C C' N ν key x w := by
  rw [wired, serve_call]; rfl
theorem all_serve (l : List (Wire.Turn F.rings)) (g : Wire.Turn F.rings → F.Relay Unit) (hg : ∀ x ∈ l, g x = (fun _ => ()) <$> wired x) :
    (l.forM g).serve (relayCode C C' N ν key) w = (fun w => ((), w)) <$> wiredAll C C' N ν key l w := by
  induction l generalizing w with
  | nil => simp [wiredAll]
  | cons x l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serve_seq, hg x (by simp), serve_map, wired_serve, wiredAll, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih _ fun y hy => hg y (by simp [hy]))
theorem all_append (l l' : List (Wire.Turn F.rings)) :
    wiredAll C C' N ν key (l ++ l') w = wiredAll C C' N ν key l w >>= wiredAll C C' N ν key l' := by
  induction l generalizing w with
  | nil => simp [wiredAll]
  | cons x l ih => simp only [List.cons_append, wiredAll, bind_assoc, ih]
theorem each_serve {ι : Type} (l : List ι) (g : ι → Wire.Turn F.rings) (f : ι → F.Relay Unit) (hf : ∀ i, f i = (fun _ => ()) <$> wired (g i)) :
    (l.forM f).serve (relayCode C C' N ν key) w = (fun w => ((), w)) <$> wiredAll C C' N ν key (l.map g) w := by
  induction l generalizing w with
  | nil => simp [wiredAll]
  | cons x l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serve_seq, hf x, serve_map, wired_serve, List.map_cons, wiredAll, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih _)
theorem flat_serve {ι : Type} (l : List ι) (g : ι → List (Wire.Turn F.rings)) (f : ι → F.Relay Unit)
    (hf : ∀ i w, (f i).serve (relayCode C C' N ν key) w = (fun w => ((), w)) <$> wiredAll C C' N ν key (g i) w) :
    (l.forM f).serve (relayCode C C' N ν key) w = (fun w => ((), w)) <$> wiredAll C C' N ν key (l.flatMap g) w := by
  induction l generalizing w with
  | nil => simp [wiredAll]
  | cons x l ih =>
    rw [List.forM_eq_forM, List.forM_cons, serve_seq, hf x, List.flatMap_cons, all_append, bind_map_left, map_bind]
    exact congrArg _ (funext fun r => ih _)

variable (k : Option Public) (dealer : Bool)
theorem copied_serve (c : F.setting.Both) (f : F.setting.Func) :
    (copied C C' X k c f).serve (relayCode C C' N ν key) w = (·, w) <$> copyBy C C' X (blank C' dealer k).change c f := by
  rcases c with c | c
  · exact own_serve C C' N ν key w _
  · cases c with
    | pass i n e a y =>
      simp only [copied, copyBy, serve_seq, own_serve, bind_map_left, Functor.map_map]
      rw [← bind_pure_comp]
      refine congrArg _ (funext fun r => ?_)
      rcases h : r.2.passed i n with _ | g
      · simp
      · simp only [Over.orderOf]
        have key (o : Option (F.Order × (p.Party → F.Dg) ⊕ Bytes)) (o' : Option F.Order) (e : o' = o.bind (Sum.elim (fun x => some x.1) fun _ => none)) :
            Prog.serve (relayCode C C' N ν key) (match some g, o with
              | some g, some (Sum.inl x) => (pure (if f.made g = none ∧ x.1 = Order.first then ((), blanked C' r.2 g ((k.map (·.1.1)).getD 0)) else r) : F.Relay _)
              | _, _ => pure r) w = pure (if f.made g = none ∧ o' = some Order.first then ((), (blank C' dealer k).change r.2 g) else r, w) := by
          subst e; rcases o with _ | x | x <;> simp [blank]
        exact key _ _ (by rcases (f.joined i n).bind f.records with _ | B <;> rfl)
    | _ => exact own_serve C C' N ν key w _
theorem played_serve (x : Move' F) (s : F.Home × F.setting.Func) :
    (played C C' N X dealer k x s).serve (relayCode C C' N ν key) w = (·, w) <$> playedO C C' N X (blank C' dealer k) x s := by
  rw [played, playedO, serve_map, served_eq, serve_quiet (h' := codeOf (copyBy C C' X (blank C' dealer k).change) onSpare)]
  · simp only [Functor.map_map]; rfl
  · intro z t
    rcases z with ((c | z) | z) | z
    · exact copied_serve C C' N X ν key w k dealer c t
    all_goals simp only [serve_map, serve_call, relayCode, codeOf, Functor.map_map]
theorem relayed_serve (x : Move' F) (s : F.Home × F.setting.Func) :
    (relayed C C' N X dealer (shownKey key) x s).serve (relayCode C C' N ν key) w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> Over.right C C' N X ν key dealer (blank C' dealer (shownKey key)) x (s, w) := by
  have pl (x : Move' F) : (played C C' N X dealer (shownKey key) x s).serve (relayCode C C' N ν key) w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (fun o => (o.1, o.2, w)) <$> playedO C C' N X (blank C' dealer (shownKey key)) x s := by
    rw [played_serve, Functor.map_map]
  have wi (x : Wire.Move F.rings) : ((·, s) <$> wired (.move x)).serve (relayCode C C' N ν key) w =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (fun o => (o.1, s, o.2)) <$> wiredO C C' N ν key (.move x) w := by
    rw [serve_map, wired_serve, Functor.map_map]
  cases x with
  | key => rfl
  | share y r =>
    simp only [relayed, Over.right, serve_seq, map_bind, played_serve, Functor.map_map]
    split_ifs
    · simp only [wired_serve, wiredAll, bind_assoc, pure_bind]
      exact congrArg _ (funext fun o => played_serve C C' N X ν key _ _ dealer _ s)
    · simp only [serve_pure, wiredAll, pure_bind]
      exact played_serve C C' N X ν key _ _ dealer _ s
  | collect j n =>
    simp only [relayed, Over.right, serve_seq, map_bind, played_serve, Functor.map_map, holds]
    split
    · rename_i o g _ h₁ h₂ h₃
      simp only [h₁, h₂, h₃, serve_seq]
      rw [each_serve C C' N ν key w _ Wire.Turn.make _ fun _ => (id_map _).symm, all_append]
      simp only [bind_map_left, bind_assoc]
      refine congrArg _ (funext fun w' => ?_)
      rw [flat_serve C C' N ν key w' _ _ _ fun a w => each_serve C C' N ν key w _ _ _ fun _ => (id_map _).symm, bind_map_left]
      refine congrArg₂ _ ?_ (funext fun o => played_serve C C' N X ν key _ _ dealer _ s)
      congr 2; funext a; congr 1; funext z; cases o <;> rfl
    · rename_i h
      split
      · rename_i o g _ h₁ h₂ h₃; exact (h _ _ _ h₁ h₂ h₃).elim
      · simp only [serve_pure, wiredAll, pure_bind]
        exact played_serve C C' N X ν key _ _ dealer _ s
  | take j a y =>
    simp only [relayed, Over.right, serve_seq, map_bind, Functor.map_map]
    rw [played_serve, bind_map_left]
    refine congrArg _ (funext fun o => ?_)
    split
    · rename_i h₁ h₂
      dsimp only at h₂
      simp only [h₁, h₂, wiredAll, serve_pure, bind_pure_comp, Functor.map_map]
      exact congrArg _ (wired_serve C C' N ν key w _)
    · rename_i h
      split
      · rename_i h₁ h₂; exact (h _ _ _ _ _ h₁ h₂).elim
      · simp only [serve_pure, wiredAll, pure_bind, map_pure]
  | move x =>
    have other (x : Wire.Move F.rings) : (if s.1.desk.book.key = none then played C C' N X dealer (shownKey key) (.move x) s else (·, s) <$> wired (.move x)).serve
        (relayCode C C' N ν key) w = (fun r => ((r.1, r.2.1), r.2.2)) <$> if s.1.desk.book.key = none then
          (fun o => (o.1, o.2, w)) <$> playedO C C' N X (blank C' dealer (shownKey key)) (.move x) s
          else (fun o => (o.1, s, o.2)) <$> wiredO C C' N ν key (.move x) w := by
      split_ifs; exacts [pl _, wi _]
    cases x with
    | hash z => exact wi _
    | late c => cases c <;> first | exact other _ | exact wi _
    | _ => exact other _
  | _ => exact pl _
end Normal
end LargeTables.Run
