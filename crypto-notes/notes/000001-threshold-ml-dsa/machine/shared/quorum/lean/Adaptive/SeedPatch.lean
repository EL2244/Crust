import Adaptive.SeedRel
/-! Under a fixed oracle the coins are known. -/
namespace Threshold.Moulin
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG E2E.AN Fields MM Spec Classical Orc
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size}

variable {C τ α β : Type} {E : Env} {pad : Orc.Pad} (Ω : Pt → Big)
theorem patch_budget {A : AdvA C α} {c : Adaptive C → Nat} {n : Nat} (h : A.Budget c n) : (patch Ω A).Budget c n := by
  induction A generalizing n with
  | ret x => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih _ (h.2 _)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb)
namespace Sp
theorem under_rets {X A : Type} {O : X → A} {p : α → Prop} {T : Prog X A α} (h : LazyTools.Rets p T) {F F' : α → Rat} (e : ∀ a, p a → F a = F' a) :
    (under O T).E F = (under O T).E F' := by
  induction T with
  | ret x => rw [under_ret, under_ret]; exact e x h
  | ask q k ih => rw [under_ask, under_ask]; exact ih _ (h _)
  | coin d k ih => rw [under_coin, under_coin]; exact E_congr_supp fun b hb => ih b (h b hb)
/-- An honest party has a secret if and only if it has a key. -/
def Bare {σ : Type} (W : Num → Com) (w : World σ) : Prop := ∀ p, Honest W p → (w.ek p = none ↔ w.secret p = [])
theorem step_bare {Q σ : Type} (m : Machine Q σ) {w : World σ} (h : Bare W w) {q : Cmd Q} (n : ∀ p, q ≠ .make p) :
    LazyTools.Rets (fun r => Bare W r.2) (step m W w q) := by
  cases q with
  | xof p => exact fun _ => h
  | make p => exact absurd rfl (n p)
  | claim p ek =>
    simp only [step, LazyTools.Rets]; split
    · next c => intro q a; dsimp only; rw [st_upd_ne _ _ fun z : q = p => c.1 (z ▸ a)]; exact h q a
    · exact h
  | copy h' kg => exact h
  | hear p inp => simp only [step]; split; exact LazyTools.rets_map _ fun _ => h; exact h
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ => h; exact h
    · exact h
  | call h' e inp msg =>
    simp only [step]
    split
    · split; exact LazyTools.rets_map _ fun _ => h; exact h
    · exact h
theorem stepP_bare (hR : Refines code room Rep) {w : World Lang.Store} (h : Bare W w) (q : Cmd XQ) {F F' : Threshold.Ans × World Lang.Store → Rat}
    (e : ∀ r, Bare W r.2 → F r = F' r) : (under Ω (stepP code W E pad w q)).E F = (under Ω (stepP code W E pad w q)).E F' := by
  by_cases c : ∃ p, q = .make p
  case neg =>
    have z : stepP code W E pad w q = onto (askE E pad) (step (codeMachine code) W w q) := by
      cases q with
      | make p => exact absurd ⟨p, rfl⟩ c
      | _ => rfl
    rw [z]
    exact under_rets (Blk.rets_onto _ (step_bare _ h fun p y => c ⟨p, y⟩)) e
  obtain ⟨p, rfl⟩ := c
  by_cases c : Honest W p ∧ w.ek p = none
  case neg => simp only [stepP, if_neg c, under_ret]; exact e _ h
  have lc : (bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y).length = 128 := by simp [length_bytesOf]
  have m := hR.make (oracleOf Ω E pad) _ ⟨lc, fun x hx => (List.mem_append.1 hx).elim (Pf.bytesOf_lt _ x) (Pf.bytesOf_lt _ x)⟩
  simp only [List.take_left' (length_bytesOf _), List.drop_left' (length_bytesOf _)] at m
  have rp := replies_noLeak (Lang.trace (oracleOf Ω E pad) (code .make) [[], [], [], [], [], bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y])
  unfold Lang.marks at m; rw [m] at rp
  have g := gives_onto (gives_askE Ω E pad) (Lang.events_gives (oracleOf Ω E pad) (code .make)
    [[], [], [], [], [], bytesOf (Ω (.key (party p))).y ++ bytesOf (Ω (.hedge (party p))).y])
  simp only [stepP, if_pos c, under_ask, under_map, gives_under g]
  refine e _ fun q a => ?_
  dsimp only
  rw [(st_made rp).1, (st_made rp).2]
  by_cases z : q = p
  · subst z
    rw [st_upd_eq, st_upd_eq]
    refine ⟨nofun, fun y => ?_⟩
    have := congrArg List.length y
    simp [secretOf, length_bytesOf] at this
  · rw [st_upd_ne _ _ z, st_upd_ne _ _ z]; exact h q a
theorem corruption_shape {σ X A : Type} (G : Over C σ τ) (st : (Num → Com) → World σ → Cmd XQ → Prog X A (Threshold.Ans × World σ)) (w : World σ) (t : τ) {p : Id}
    (f : Corruptible W p) : ∃ w' : World σ, G.adaptive st (W, w, t) (.corrupt p) = .ret (.inr (w.loot p), corruption W p, w', t) ∧
      ∀ q, q ≠ p → w'.ek q = w.ek q ∧ w'.secret q = w.secret q :=
  ⟨_, Over.corrupted f, fun _ n => by first | exact shed_ne n | exact ⟨rfl, rfl⟩⟩
attribute [local irreducible] stepP in
theorem patch_run (hR : Refines code room Rep) (G : Over C Lang.Store τ) (A : AdvA C α) (F : α × State Lang.Store τ → Rat) :
    ∀ W w t, Bare W w → (under Ω (A.via (G.lateS fun W => stepP code W E pad) (W, w, t))).E F =
      (under Ω ((patch Ω A).via (G.adaptive fun W => stepP code W E pad) (W, w, t))).E F := by
  induction A with
  | ret x => exact fun _ _ _ _ => rfl
  | coin d k ih => intro W w t h; rw [patch, via, via, under_coin, under_coin]; exact E_congr _ fun b => ih b W w t h
  | ask q k ih =>
    intro W w t h
    rw [patch, via, via, under_bind, under_bind]
    cases q with
    | base c =>
      simp only [Over.lateS, Over.adaptive, Over.step]
      split
      · cases G.inn w t c with
        | none => simp only [under_map, under_ret]; exact ih _ W w _ h
        | some q => simp only [under_map]; exact stepP_bare Ω hR h q fun r b => ih _ W r.2 _ b
      · simp only [under_ret]; exact ih _ W w t h
    | corrupt p =>
      rw [Over.lateS]
      by_cases f : Corruptible W p
      · obtain ⟨w', e, z⟩ := corruption_shape G (fun W => stepP code W E pad) w t f
        have b : Bare (corruption W p) w' := fun q a => by
          rw [(z q (honest_corruption.1 a).2).1, (z q (honest_corruption.1 a).2).2]; exact h q (honest_corruption.1 a).1
        rw [e, under_bind, under_ret]
        by_cases c : w.ek p = none
        · rw [if_neg fun y => y.2 c, under_ret, under_map, under_ret]
          refine (ih _ _ _ _ b).trans ?_
          simp only [Sum.map_inr, Loot.pre, if_pos (show (w.loot p).secret = [] from (h p f.1).1 c), List.nil_append]
        · rw [if_pos ⟨f, c⟩, askCoins, under_ask, under_ask, under_ret, under_map, under_ret]
          refine (ih _ _ _ _ b).trans ?_
          simp only [Sum.map_inr, Loot.pre, if_neg (show ¬ (w.loot p).secret = [] from fun y => c ((h p f.1).2 y)), coinsAt]
      · rw [if_neg fun y => f y.1, Over.held f, under_bind, under_ret, under_map, under_ret, under_ret]
        exact ih _ W w t h

def NoCorruption (q : BQA K) : Prop := ∀ p, q ≠ .corruption p
theorem via_same (cd nk cm) {T : AP K α} (h : Asks NoCorruption T) (b : BK) : T.via (boxPS cd nk cm) b = T.via (boxPA cd nk cm) b := by
  induction T generalizing b with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext fun y => ih y (h y) b)
  | ask q k ih =>
    have e : boxPS cd nk cm b q = boxPA cd nk cm b q := by
      cases q with
      | corruption p => exact absurd rfl (h.1 p)
      | _ => rfl
    rw [via, via, e]
    exact congrArg _ (funext fun r => ih _ (h.2 _) _)
theorem asks_up (T : BP K α) : Asks NoCorruption (AX.up T) := by
  induction T with
  | ret x => trivial
  | coin d k ih => exact ih
  | ask q k ih => rw [AX.up]; exact ⟨nofun, fun a => by cases a <;> first | exact ih _ | exact nofun⟩
theorem ctrl_asks (cap np named) (z : ZA K) (x : RCmd K) : Asks NoCorruption (rctrlA cap E np named z (.c x)) := by
  simp only [rctrlA]
  split
  · trivial
  · split
    · exact ⟨nofun, fun a => by cases a <;> first | trivial | exact nofun⟩
    · exact LazyTools.asks_map (asks_up _) _
    · split
      · exact LazyTools.asks_map (asks_up _) _
      · trivial
    · split
      · exact LazyTools.asks_map (asks_up _) _
      · trivial
    · exact LazyTools.asks_map (asks_up _) _
attribute [local irreducible] boxPA in
theorem ctrl_corruption (cd nk cm cap np named) (z : ZA K) (p : Party) (b : BK) (F : (RAnsA K × ZA K) × BK → Rat) :
    (under Ω ((rctrlA cap E np named z (.corrupt p)).via (boxPS cd nk cm) b)).E F =
      (under Ω ((rctrlA cap E np named z (.corrupt p)).via (boxPA cd nk cm) b)).E fun r => F ((withCoins Ω p r.1.1, r.1.2), r.2) := by
  simp only [rctrlA]
  split
  · simp only [via, under_ret, withCoins]
  · split
    · simp only [via, boxPS, under_bind, under_map, askCoins, under_ask, under_ret]
      refine E_congr _ fun r => ?_
      cases r.1 <;> simp only [via, Prog.fail, under_ret, under_coin, E_zero_dist, withCoins, coinsAt]
    · simp only [via, under_ret, withCoins]
attribute [local irreducible] rctrlA boxPS boxPA in
theorem unS_run (T : RCA α) (F : (α × ZA K) × BK → Rat) : ∀ z b,
    (under Ω ((T.via (rctrlA Z.cap E Z.n false) z).via (boxPS codec Z.k Z.r) b)).E F = (under Ω (playA Z E (unS Ω T) z b)).E F := by
  unfold playA
  induction T with
  | ret x => exact fun _ _ => rfl
  | coin d k ih => intro z b; simp only [unS, via, under_coin, ih]
  | ask q k ih =>
    intro z b
    rw [unS, via, via, via_bind, via_bind, under_bind, under_bind]
    cases q with
    | c x => rw [via_same _ _ _ (ctrl_asks ..)]; exact E_congr _ fun r => ih ..
    | corrupt p => rw [ctrl_corruption]; exact E_congr _ fun r => ih ..
end Sp
theorem patch_eq (hR : Refines code room Rep) (G : Over C Lang.Store τ) (t : τ) (A : AdvA C α) (fin : α → State Lang.Store τ → Orc Bool) :
    (under Ω (gamePS G code W t E pad A fin)).E ind = (under Ω (gamePA G code W t E pad (patch Ω A) fin)).E ind := by
  rw [gamePS, gamePA, under_bind, under_bind]
  exact Sp.patch_run Ω hR G A _ W _ t fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
attribute [local irreducible] rctrlA boxPS boxPA playA in
theorem unS_eq (U : Setup) (pr) (fin : EndA K β) (B : RAdvA K β) (F : Bool × BK → Rat) :
    (under Ω ((rprogA U Z.cap Z.n false pr B fin E).via (boxPS codec Z.k Z.r) ({}, {}))).E F =
      (under Ω (endA Z E pr fin (unS Ω (B E)) { U := U } ({}, {}))).E F := by
  rw [rprogA, endA, via_bind, under_bind, under_bind, Sp.unS_run]
  refine E_congr _ fun r => ?_
  rw [Sp.via_same]
  split
  · exact Sp.asks_up _
  · trivial
end Threshold.Moulin
