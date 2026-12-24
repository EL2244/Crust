import Model.S2.Cut
namespace E2E.S2
open MM Fields Classical Skel Skel.Prog Skel.Q E2E.RO E2E.QM E2E.SK
variable {K : Kem1} {R : Reg' K} {α β : Type}

namespace Ct
theorem clk_form (C : Clock) (c : CSt) (q : CCmd K) : (q.isHear = false ∧ ∃ r, clk C c q = .ret r ∧ c.acts ⊆ r.2.acts) ∨
    ∃ (q' : RCmd K) (f : RAns K → RAns K × CSt), clk C c q = .ask q' (fun a => .ret (f a)) ∧ (∀ a, c.acts ⊆ (f a).2.acts) ∧
      q'.isHear = q.isHear ∧ (q.isHear = true → ∀ a, f a = (a, c)) := by
  rcases T.clk_shape C c q with ⟨p, n, x, rfl⟩ | ⟨o, h | ⟨q', f, o', e, h⟩⟩
  · exact .inr ⟨_, fun a => (a, c), rfl, fun _ => List.Subset.refl _, rfl, fun _ _ => rfl⟩
  · exact .inl ⟨o, h⟩
  · exact .inr ⟨q', f, e, h, o'.trans o.symm, fun y => by rw [o] at y; cases y⟩
theorem fix_after (h : Bytes → Y) (P : Prog (RCmd K) (RAns K) β) (k : β → QP2 R (RCmd K) (RAns K) α) :
    (QP2.after P k).fixFst h = (QP.ofProg P).bind fun x => (k x).fixFst h := by
  induction P with
  | ret x => rfl
  | ask q f ih => exact congrArg _ (funext ih)
  | coin d f ih => exact congrArg _ (funext ih)
noncomputable def both (C : Clock) {σ : Type} (impl : σ → RCmd K → BP K (RAns K × σ)) (z : CSt × σ) (q : CCmd K) : BP K (RAns K × CSt × σ) :=
  ((clk C z.1 q).via impl z.2).map fun r => (r.1.1, r.1.2, r.2)
attribute [local irreducible] clk in
theorem play_timed (C : Clock) {σ : Type} (impl : σ → RCmd K → BP K (RAns K × σ)) (h : Bytes → Y) (fin : (α × CSt) × σ → BP K Bool)
    (T : QP2 R (CCmd K) (RAns K) α) (c : CSt) (s : σ) :
    play impl h fin (T.via (clk C) c) s = play (both C impl) h (fun r => fin ((r.1, r.2.1), r.2.2)) T (c, s) := by
  induction T generalizing c s with
  | ret x => rfl
  | coin d k ih => exact congrArg _ (funext fun b => ih b c s)
  | meas I k ih => exact congrArg _ (funext fun b => ih b c s)
  | qry u k ih => exact congrArg _ (funext fun _ => ih c s)
  | qry' u k ih => exact congrArg _ (ih c s)
  | ask q k ih =>
    rw [play_ask, both, Prog.map, QP.ofProg_bind, QP.bind_assoc, QP2.via, play, fix_after, QP.via_bind, QP.via_ofProg, QP.bind_assoc]
    exact congrArg _ (funext fun r => ih _ _ _)
end Ct

attribute [local irreducible] rctrl clk in
theorem cutsQ_timed (C : Clock) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (A : CAdv2 R α) {fin : Env → α → RWorld K → BP K Bool}
    (hf : OnlyH fin) (E : Env) (h : Bytes → Y) : CutsQ (gameT (fun _ => True) U cap c named (timed2 C A) (calmOr C U fin) E h)
      (gameT (fun _ => True) U cap c named (timed2 C fun E => stop2 CCmd.isHear (A E)) (calmOr C U (orCut fin)) E h) := by
  have e : ∀ {γ : Type} (B : CAdv2 R γ) (f : Env → γ × CSt → RWorld K → BP K Bool), gameT (fun _ => True) U cap c named (timed2 C B) f E h =
      Ct.play (Ct.both C (rctrl U cap E c.np named)) h (fun r => f E (r.1, r.2.1) r.2.2) (B E) ({}, {}) := fun B f => by
    rw [← Ct.play_timed C _ h (fun r => f E r.1 r.2)]
    unfold gameT Ct.play timed2
    simp only [if_true]
  rw [e, e]
  refine Ct.cuts_play h (ok := fun z : CSt × RWorld K => (∀ d, Dated.holds .act C (U.com d) d z.1) ∨ Borne U z.2) (fun z q => ?_) (fun _ n => if_neg n)
    (fun z q => ?_) (fun _ _ => rfl) (fun _ y => if_pos y) (fun r => T.onlyH_calmOr C U hf E (r.1, r.2.1) r.2.2) _ _
  all_goals (unfold Ct.both; rcases Ct.clk_form C z.1 q with ⟨_, c', a, b⟩ | ⟨q', f, a, b, x, y⟩ <;> rw [a])
  · exact Or.imp (T.calm_back C b) id
  · exact All.bind (p := fun r => z.1.acts ⊆ r.1.2.acts ∧ (Borne U r.2 → Borne U z.2))
      ((Ct.borne_ctrl U cap E c.np named z.2 q').bind fun r g => ⟨b _, g⟩) fun r g => Or.imp (T.calm_back C g.1) g.2
  · trivial
  · exact (Ct.tail_ctrl U cap E c.np named z.2 q' (c := fun r => (q.isHear && r.1.1.isCut) = true ∧ (r.1.2, r.2) = z) (fun r => (f r.1, r.2))
      fun a u v => by rw [x] at u; dsimp only; rw [y u, u]; exact ⟨v, rfl⟩).map _ fun _ g => g

inductive Stops2 : QP2 R (RCmd K) (RAns K) α → QP2 R (RCmd K) (RAns K) (Option α) → Prop
  | ret (x) : Stops2 (.ret x) (.ret (some x))
  | ask (q) {f g} : (∀ a, (q.isHear && a.isCut) = false → Stops2 (f a) (g a)) → Stops2 (.ask q f) (.ask q g)
  | coin {γ : Type} (d : Dist γ) {f g} : (∀ b, Stops2 (f b) (g b)) → Stops2 (.coin d f) (.coin d g)
  | meas {γ : Type} (I : Ins R.toReg γ) {f g} : (∀ b, Stops2 (f b) (g b)) → Stops2 (.meas I f) (.meas I g)
  | qry (u) {f g} : Stops2 f g → Stops2 (.qry u f) (.qry u g)
  | qry' (u) {f g} : Stops2 f g → Stops2 (.qry' u f) (.qry' u g)
theorem stops2_stop (T : QP2 R (RCmd K) (RAns K) α) : Stops2 T (stop2 RCmd.isHear T) := by
  induction T with
  | ret x => exact .ret x
  | ask q k ih => exact .ask q fun a x => by rw [x]; exact ih a
  | coin d k ih => exact .coin d ih
  | meas I k ih => exact .meas I ih
  | qry u k ih => exact .qry u ih
  | qry' u k ih => exact .qry' u ih
attribute [local irreducible] clk in
theorem stops2_timed (C : Clock) (T : QP2 R (CCmd K) (RAns K) α) (c : CSt) :
    Stops2 ((T.via (clk C) c).map (·.1)) (((stop2 CCmd.isHear T).via (clk C) c).map (·.1)) := by
  induction T generalizing c with
  | ret x => exact .ret x
  | coin d k ih => exact .coin d fun b => ih b c
  | meas I k ih => exact .meas I fun b => ih b c
  | qry u k ih => exact .qry u (ih c)
  | qry' u k ih => exact .qry' u (ih c)
  | ask q k ih =>
    have go : ∀ r : RAns K × CSt, (q.isHear && r.1.isCut) = false → Stops2 (((k r.1).via (clk C) r.2).map (·.1))
        (((if q.isHear && r.1.isCut then .ret none else stop2 CCmd.isHear (k r.1) : QP2 R _ _ _).via (clk C) r.2).map (·.1)) := fun r x => by
      rw [x]; exact ih _ _
    rw [stop2, QP2.via, QP2.via]
    rcases Ct.clk_form C c q with ⟨o, r, a, _⟩ | ⟨q', f, a, _, x, y⟩ <;> rw [a]
    · exact go r (by rw [o]; rfl)
    · refine .ask q' fun u v => go (f u) ?_
      rw [x] at v
      cases e : q.isHear with
      | false => rfl
      | true => rw [y e]; rw [e] at v; exact v
theorem stops_bind (P : Prog (RCmd K) (RAns K) β) {f : β → Prog (RCmd K) (RAns K) α} {g} (h : ∀ x, Stops (f x) (g x)) :
    Stops (P.bind f) (P.bind g) := by
  induction P with
  | ret x => exact h x
  | ask q k ih => exact .ask q fun a _ => ih a
  | coin d k ih => exact .coin d ih
theorem Stops2.born {T : QP2 R (RCmd K) (RAns K) α} {T'} (x : Stops2 T T') (g : Call K → Big) (h : Bytes → Y) (v) :
    Stops ((unf g T).born h v) ((unf g T').born h v) := by
  induction x generalizing v with
  | ret x => exact .ret x
  | ask q _ ih => exact .ask q fun a e => ih a e v
  | coin d _ ih => exact .coin d fun b => ih b v
  | meas I _ ih => exact .coin _ fun b => ih b _
  | qry u _ ih => exact ih _
  | qry' u _ ih =>
    rw [unf, unf, QP.born_ofProg_bind, QP.born_ofProg_bind]
    exact stops_bind _ fun t => .coin _ fun _ => ih _

section
variable {c : RCmd K → Nat} {m : Nat} (hm : ∀ x, c (.ro x) ≤ m)
include hm
theorem read_bud (l : List (Call K)) : Budget c (readRo l) (m * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    have := hm x
    refine ⟨by rw [List.length_cons, Nat.mul_succ]; omega, fun a => ?_⟩
    cases a with
    | big b =>
      exact Budget.mono (Budget.bind (m := 0) (f := fun t => .ret ((x, b) :: t)) ih fun _ => trivial)
        (by rw [List.length_cons, Nat.mul_succ]; omega)
    | _ => exact fun b => b.elim
theorem born_bud (g : Call K → Big) (h : Bytes → Y) {T : QP2 R (RCmd K) (RAns K) α} {n q : Nat} (h1 : T.Budget c 0 0 n)
    (h2 : T.Budget (fun _ => 0) 0 1 q) (v) : Budget c ((unf g T).born h v) (n + m * R.snd.pts.length * q) := by
  induction T generalizing n q v with
  | ret x => trivial
  | ask x k ih => have := h1.1; exact ⟨by omega, fun a => (ih a (h1.2 a) (h2.2 a) v).mono (by rw [Nat.sub_zero]; omega)⟩
  | coin d k ih => exact fun b x => ih b (h1 b x) (h2 b x) v
  | meas I k ih => exact fun b _ => ih b (h1 b) (h2 b) _
  | qry u k ih => exact ih h1.2 h2.2 _
  | qry' u k ih =>
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := h2.1; omega⟩
    rw [unf, QP.born_ofProg_bind]
    have l := Nat.mul_le_mul_left m (List.length_filter_le (fun c => decide ¬ isApart c) R.snd.pts)
    refine Budget.mono (Budget.bind (m := n + m * R.snd.pts.length * q') (read_bud hm _) fun t => ?_) (by rw [Nat.mul_succ]; omega)
    exact fun _ _ => ih (n := n) (q := q') h1.2 h2.2 _
theorem den_bud (h0 : ∀ x, c (.hash x) = 0) (g : Call K → Big) {A : Adv2 R α} {E : Env} {n q : Nat} (h1 : (A E).Budget c 0 0 n)
    (h2 : (A E).Budget (fun _ => 0) 0 1 q) : Budget c ((A.on g).den E) (n + m * R.snd.pts.length * q) := by
  have l : ∀ P : Prog Bytes Y (Bytes → Y), Budget c (QT.liftR P) 0 := fun P => by
    induction P with
    | ret x => trivial
    | ask x k ih =>
      rw [QT.liftR]
      refine ⟨Nat.le_of_eq (h0 x), fun a => ?_⟩
      cases a with
      | y y => exact (ih y).mono (Nat.zero_le _)
      | _ => exact fun b => b.elim
    | coin d k ih => exact fun b _ => ih b
  exact ((l _).bind fun h => born_bud hm g h h1 h2 _).mono (by omega)
end

attribute [local irreducible] rprog in
/-- From the stopped game to the game on the store with early tests. -/
theorem from_cutG (hp : Hops K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (hc : c.np ≤ 2 ^ 120) {A : Adv2 R α} {A' : Adv2 R (Option α)}
    (hs : ∀ E, Stops2 (A E) (A' E)) {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {qH q qR qM qA : Nat}
    (hA : Within2 A' qH q qR qM qA) (g : Call K → Big) :
    rplay U cap c.np false (Borne U) (A'.on g).den (orCut fin) (@boxGSys K ⟨g⟩ cd c.nk c.cm true false) ≤
      rplay U cap c.np false (Borne U) (A.on g).den fin (@boxFSys K ⟨g⟩ cd c.nk c.cm) + (256 * qM : Nat) / 2 ^ 256 := by
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (hp.nocut ⟨g⟩ cd U cap c.np c.nk c.cm false α (A.on g).den (A'.on g).den fin hc
    fun E => stops_bind _ fun h => (hs E).born g h _))
  refine env_le (div_nonneg' (nn _) (Rat.pow_nonneg (by decide))) fun E => hp.early ⟨g⟩ cd c.nk c.cm _ _ ?_
  exact ((hopFair K cd U cap c.np false (Borne U) _ _ _ (T.onlyH_orCut hf)).2 E _ qM _
    (den_bud (m := 1) (fun _ => Nat.le_refl _) (fun _ => rfl) g (hA E).2.2.1 (hA E).2.1)
    ((den_bud (m := 0) (fun _ => Nat.le_refl _) (fun _ => rfl) g (hA E).2.2.2.1 (hA E).2.1).mono (by simp))
    (den_bud (m := 0) (fun _ => Nat.le_refl _) (fun _ => rfl) g (hA E).2.2.2.2 (hA E).2.1)).1

end E2E.S2
