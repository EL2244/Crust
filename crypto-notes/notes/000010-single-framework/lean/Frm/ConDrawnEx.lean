import Frm.ConDrawn
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical
variable {Pt In N Im Rep Msg S Pb HX HY A X : Type}

section hide
variable (L : LPrg Pt In N Im Rep Msg S Pb HX HY) (P : Pol Pt) (uY : List HY)
def mv (p : N → N) (s : LSt Pt In N Rep) : LSt Pt In N Rep := { s with slot := fun a => (s.slot a).map p }
theorem act_mv {p : N → N} {k k' : Pb × S} {i : Pt} (hl : ∀ G, L.law.E (fun n => G (p n)) = L.law.E G) (hi : ∀ n, L.img (p n) = L.img n)
    (hs : ∀ W m n rs, L.step k'.1 i W m (p n) k'.2 rs = L.step k.1 i W m n k.2 rs) (ap s z l τ F) :
    ((act L P.ok i k' ap (mv p s) z).run (loH P uY) (l, τ)).E F =
      ((act L P.ok i k ap s z).run (loH P uY) (l, τ)).E fun r => F ((r.1.1, mv p r.1.2), r.2) := by
  obtain ⟨sl, rn⟩ := s
  cases z with
  | draw a =>
    cases e : sl a with
    | none =>
      simp only [act, mv, e, Option.map_none, if_true, Comp.E_coin, Comp.E_ret]
      refine (hl _).symm.trans (E_congr _ fun n => ?_)
      rw [hi]
      congr 4
      funext b; by_cases c : b = a <;> simp [put, c]
    | some n => simp only [act, mv, e, Option.map_some, reduceCtorEq, if_false, Comp.E_ret]
  | begin a W m r =>
    cases e : sl a <;> cases e' : rn a <;> simp only [act, mv, e, e', Option.map_none, Option.map_some, Comp.E_ret]
    split
    · rw [snd, snd, hs]
    · simp only [Comp.E_ret]
  | reply a r =>
    cases e : sl a <;> cases e' : rn a <;> simp only [act, mv, e, e', Option.map_none, Option.map_some, Comp.E_ret]
    rw [E_run_bind, E_run_bind, gate, gate]
    dsimp only
    split
    · rw [snd, snd, hs]
    · simp only [Comp.E_ret]

variable (Y : Split Pt A X Pb S) (DA' : Dist A)
theorem x_net (u) {q : MQ Pt In Rep A HX} (h : names q = 0) (F) : ((execD L P Y DA' uY).adv ((), u) (.inl q)).E F =
    (mA L P Y uY u q).E fun r => F (.inl r.1, ((), r.2)) := by
  have e : (front (Im := Im) (Msg := Msg) (Pb := Pb) (HY := HY) DA').step () (.inl q) = (call q).map fun c => (.inl c, ()) := by
    rcases q with (_ | _ | _ | _ | _) | _ <;> first | rfl | cases h
  refine (E_wrap (front DA').step _ () u _ F).trans ?_
  rw [e]
  exact (E_run_map _ (call q) _ u _).trans (E_call _ _ _ _)
theorem x_draw (u F) : ((execD L P Y DA' uY).adv ((), u) (.inr ())).E F =
    DA'.E fun a => (mA L P Y uY u (.inl (.name a))).E fun r => F (.inr a, ((), r.2)) :=
  (E_wrap (front DA').step _ () u _ F).trans ((Comp.E_coin _ DA' _ u _).trans (E_congr _ fun a =>
    (E_run_map _ _ _ _ _).trans (E_call _ _ _ _)))
inductive RelH (π : A → Pt → N → N) (x x' : X) : Unit × MS Pt In N Rep A X HX HY → Unit × MS Pt In N Rep A X HX HY → Prop
  | none (g ap lo) : RelH π x x' ((), ⟨none, g, ap, fun _ => {}⟩, lo) ((), ⟨none, g, ap, fun _ => {}⟩, lo)
  | some (a) (h : DA'.Supp a) (g ap st lo) :
      RelH π x x' ((), ⟨some (a, x), g, ap, st⟩, lo) ((), ⟨some (a, x'), g, ap, fun i => mv (π a i) (st i)⟩, lo)
/-- If, for each known part that can be drawn, a renaming of the nonces turns the steps on the secret x into the steps on x',
the machine that draws the known part does not tell x from x'. -/
theorem drawn_hides (x x' : X) (π : A → Pt → N → N) (hp : ∀ a, DA'.Supp a → Y.pub a x' = Y.pub a x)
    (hl : ∀ a, DA'.Supp a → ∀ i G, L.law.E (fun n => G (π a i n)) = L.law.E G) (hi : ∀ a i n, L.img (π a i n) = L.img n)
    (hs : ∀ a, DA'.Supp a → ∀ i W m n rs,
      L.step (Y.pub a x') i W m (π a i n) (Y.sh a x' i) rs = L.step (Y.pub a x) i W m n (Y.sh a x i) rs) :
    Le 0 (execD L P (Y.at x) DA' uY) (execD L P (Y.at x') DA' uY) := by
  refine Le.of_sim (R := execD L P (Y.at x) DA' uY) (R' := execD L P (Y.at x') DA' uY) (RelH DA' π x x')
    (fun f f' hf _ => ?_) (fun s s' q r f f' hf _ => ?_) fun s s' q r f f' hf _ => ?_
  · exact le2 ((E_map _ _ _).trans (Bad.exec_init L P uY _ _)) ((E_map _ _ _).trans (Bad.exec_init L P uY _ _)) (hf _ _ (.none _ _ _))
  · cases r with
    | none g ap lo =>
      refine le2 (on_hon (front DA') (execC L P (Y.at x) uY) () _ q f) (on_hon (front DA') (execC L P (Y.at x') uY) () _ q f') ?_
      cases q with
      | hash y => exact le2 (m_hash L P _ uY _ lo y _) (m_hash L P _ uY _ lo y _) (E_mono _ fun r => hf _ _ _ (.none _ _ _))
      | approve a => exact le2 (m_appr L P _ uY _ lo a _) (m_appr L P _ uY _ lo a _) (hf _ _ _ (.none _ _ _))
      | key i => exact le2 (m_key L P _ uY _ lo i _) (m_key L P _ uY _ lo i _) (hf _ _ _ (.none _ _ _))
    | some a h g ap st lo =>
      refine le2 (on_hon (front DA') (execC L P (Y.at x) uY) () _ q f) (on_hon (front DA') (execC L P (Y.at x') uY) () _ q f') ?_
      cases q with
      | hash y => exact le2 (m_hash L P _ uY _ lo y _) (m_hash L P _ uY _ lo y _) (E_mono _ fun r => hf _ _ _ (.some a h _ _ _ _))
      | approve b => exact le2 (m_appr L P _ uY _ lo b _) (m_appr L P _ uY _ lo b _) (hf _ _ _ (.some a h _ _ _ _))
      | key i =>
        refine le2 (m_key L P _ uY _ lo i _) (m_key L P _ uY _ lo i _) ?_
        show _ ≤ f' (.key (if i ∈ g then some (Y.pub a x') else none), _)
        rw [hp a h]; exact hf _ _ _ (.some a h _ _ _ _)
  · have net : ∀ (y : X) c lo q F, names (HX := HX) (.inl q) = 0 → ((execD L P (Y.at y) DA' uY).adv ((), c, lo) (.inl (.inl q))).E F =
        ((mNet L P (Y.at y) c q).run (loH P uY) lo).E fun r => F (.inl (.inl r.1.1), ((), r.1.2, r.2)) :=
      fun y c lo q F h => (x_net L P uY _ DA' _ h F).trans (e_net L uY P _ c lo q _)
    have low : ∀ (y : X) c lo z F, ((execD L P (Y.at y) DA' uY).adv ((), c, lo) (.inl (.inr z))).E F =
        (loA P uY lo z).E fun r => F (.inl (.inr r.1), ((), c, r.2)) :=
      fun y c lo z F => (x_net L P uY _ DA' _ rfl F).trans (e_low L uY P _ c lo z _)
    have nam : ∀ (y : X) u a F, ((execD L P (Y.at y) DA' uY).adv ((), u) (.inl (.inl (.name a)))).E F = F (.inl (.inl (.pub none)), ((), u)) :=
      fun y u a F => (E_wrap (front DA').step _ () u _ F).trans (Comp.E_ret _ _ _ _)
    cases r with
    | none g ap lo =>
      rcases q with ((_ | a | _ | i | ⟨i, z⟩) | z) | _
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (hf _ _ _ (.none _ _ _))
      · exact le2 (nam _ _ _ _) (nam _ _ _ _) (hf _ _ _ (.none _ _ _))
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (hf _ _ _ (.none _ _ _))
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (hf _ _ _ (.none _ _ _))
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (hf _ _ _ (.none _ _ _))
      · exact le2 (low _ _ _ _ _) (low _ _ _ _ _) (E_mono _ fun r => hf _ _ _ (.none _ _ _))
      · refine le2 (x_draw L P uY _ DA' _ f) (x_draw L P uY _ DA' _ f') (E_mono_supp fun a h => ?_)
        exact le2 ((e_net L uY P _ _ lo _ _).trans ((Comp.E_coin _ _ _ _ _).trans ((E_pure _ _).trans (Comp.E_ret _ _ _ _))))
          ((e_net L uY P _ _ lo _ _).trans ((Comp.E_coin _ _ _ _ _).trans ((E_pure _ _).trans (Comp.E_ret _ _ _ _))))
          (hf _ _ _ (.some a h g ap (fun _ => {}) lo))
    | some a h g ap st lo =>
      have keep := fun o g lo => hf o _ _ (.some a h g ap st lo)
      rcases q with ((_ | b | _ | i | ⟨i, z⟩) | z) | _
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (keep _ _ _)
      · exact le2 (nam _ _ _ _) (nam _ _ _ _) (keep _ _ _)
      · refine le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ?_
        show _ ≤ f' (.inl (.inl (.pub (some (Y.pub a x')))), _)
        rw [hp a h]; exact keep _ _ _
      · exact le2 ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) ((net _ _ _ _ _ rfl).trans (Comp.E_ret _ _ _ _)) (keep _ _ _)
      · refine le2 (net _ _ _ _ _ rfl) (net _ _ _ _ _ rfl) ?_
        by_cases c : P.cor i = false ∧ i ∈ g
        · obtain ⟨l, τ⟩ := lo
          rw [n_act _ _ _ _ i z (a, x) c.1 c.2 rfl, n_act _ _ _ _ i z (a, x') c.1 c.2 rfl, E_run_map, E_run_map]
          refine le2 rfl (act_mv L P uY (k := (Y.pub a x, Y.sh a x i)) (k' := (Y.pub a x', Y.sh a x' i)) (hl a h i) (hi a i) (hs a h i)
            ap (st i) z l τ _) (E_mono _ fun r => ?_)
          have e : put (fun j => mv (π a j) (st j)) i (mv (π a i) r.1.2) = fun j => mv (π a j) (put st i r.1.2 j) :=
            funext fun j => by by_cases d : j = i <;> simp [put, d]
          dsimp only
          rw [e]; exact hf _ _ _ (.some a h g ap _ _)
        · have n : P.cor i = true ∨ i ∉ g ∨ False := by cases e : P.cor i <;> simp_all
          rw [n_no _ _ _ _ i z (n.imp id (Or.imp id False.elim)), n_no _ _ _ _ i z (n.imp id (Or.imp id False.elim))]
          exact le2 (Comp.E_ret _ _ _ _) (Comp.E_ret _ _ _ _) (keep _ _ _)
      · exact le2 (low _ _ _ _ _) (low _ _ _ _ _) (E_mono _ fun r => keep _ _ _)
      · refine le2 (x_draw L P uY _ DA' _ f) (x_draw L P uY _ DA' _ f') (E_mono _ fun b => ?_)
        exact le2 ((e_net L uY P _ _ lo _ _).trans (Comp.E_ret _ _ _ _)) ((e_net L uY P _ _ lo _ _).trans (Comp.E_ret _ _ _ _)) (keep _ _ _)
end hide

section box
/-- One coordinate of local rejection: the nonce k − g is uniform on [−g, g], and the party sends z = k − g plus the sum of its
pieces if |z| ≤ g − b. -/
noncomputable def box (Pt In Pb HX HY : Type) {J : Type} (js : List J) (g b : Nat) :
    LPrg Pt In (Fin (2 * g + 1)) Unit Unit Int (J → Int) Pb HX HY where
  law := Unif.unifT _
  img _ := ()
  echo _ := false
  step _ _ _ _ k sh _ := let z := (k.val : Int) - g + (js.map sh).sum; .ret (if z.natAbs + b ≤ g then some z else none)
def rot {n : Nat} (e : Int) (k : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat _ (if k.val + e < 0 then k.val + e + (n + 1) else if k.val + e ≤ n then k.val + e else k.val + e - (n + 1)).toNat
theorem rot_val {n : Nat} {e : Int} (h : e.natAbs ≤ n) (k : Fin (n + 1)) : ((rot e k).val : Int) =
    if k.val + e < 0 then k.val + e + (n + 1) else if k.val + e ≤ n then k.val + e else k.val + e - (n + 1) := by
  have := k.isLt
  show ((_ % (n + 1) : Nat) : Int) = _
  rw [Nat.mod_eq_of_lt] <;> repeat' split
  all_goals omega
theorem rot_rot {n : Nat} {e : Int} (h : e.natAbs ≤ n) (k : Fin (n + 1)) : rot (-e) (rot e k) = k := by
  have a := rot_val h k; have b := rot_val (show (-e).natAbs ≤ n by omega) (rot e k); have := k.isLt
  refine Fin.ext ?_
  repeat' split at a
  all_goals (repeat' split at b) <;> omega
theorem sum_short {J : Type} {η : Nat} (js : List J) {s : J → Int} (h : ∀ j ∈ js, (s j).natAbs ≤ η) :
    (js.map s).sum.natAbs ≤ js.length * η := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    have a := h j List.mem_cons_self; have b := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega

variable (P : Pol Pt) (uY : List HY) {g b η : Nat} (d : Dist Int) (p : Pb)
/-- **Drawn short pieces are hidden by local rejection.** If pieces have size at most η and b covers the sum of all pieces, the machine
that draws the known pieces does not tell two short secrets under one public key apart, in any number of sessions. -/
theorem box_drawn {J : Type} (js : List J) (has : Pt → J → Bool) (j0 : J) (hd : ∀ y, d.Supp y → y.natAbs ≤ η)
    (hb : js.length * η ≤ b) (hg : b ≤ g) {x x' : Int} (hx : x.natAbs ≤ η) (hx' : x'.natAbs ≤ η) :
    let Y := pieceSplit d 0 (fun _ => p) has j0; let D := prodF (setAt (fun _ => d) j0 (Dist.pure 0)) (fun _ => 0) js
    Le 0 (execD (box Pt In Pb HX HY js g b) P (Y.at x) D uY) (execD (box Pt In Pb HX HY js g b) P (Y.at x') D uY) := by
  intro Y D
  have short : ∀ a, D.Supp a → ∀ i (y : Int), y.natAbs ≤ η → (js.map (Y.sh a y i)).sum.natAbs ≤ b := fun a ha i y hy =>
    Nat.le_trans (sum_short js fun j hj => by
      have := prodF_supp ha j hj
      show (if has i j then setAt a j0 y j else 0).natAbs ≤ η
      split
      · by_cases e : j = j0
        · simpa [setAt, e] using hy
        · simp only [setAt, e, if_false] at this ⊢; exact hd _ this
      · exact Nat.zero_le _) hb
  refine drawn_hides _ P uY Y D x x' (fun a i => rot ((js.map (Y.sh a x i)).sum - (js.map (Y.sh a x' i)).sum)) (fun _ _ => rfl)
    (fun a ha i G => ?_) (fun _ _ _ => rfl) fun a ha i W m n rs => ?_
  all_goals
    have u := short a ha i x hx
    have v := short a ha i x' hx'
    have w : ((js.map (Y.sh a x i)).sum - (js.map (Y.sh a x' i)).sum).natAbs ≤ 2 * g := by omega
  · exact Unif.unifT_bij _ (rot (-_)) (rot_rot w) (fun k => by
      have := rot_rot (show (-((js.map (Y.sh a x i)).sum - (js.map (Y.sh a x' i)).sum)).natAbs ≤ 2 * g by omega) k
      rwa [Int.neg_neg] at this) G
  · have := rot_val w n; have := n.isLt
    simp only [box]
    congr 1
    generalize (js.map (Y.sh a x i)).sum = s at *
    generalize (js.map (Y.sh a x' i)).sum = s' at *
    repeat' split
    all_goals first | rfl | (congr 1; omega) | omega

namespace Bad
/-- It names the piece o, has party i run one session and sees whether i answers. -/
def namePiece (i : Pt) (W : List Pt) (m : In) (o : Int) : Prog (SH Pt In HX ⊕ MQ Pt In Unit (Bool → Int) HX)
    (SB Pb HY ⊕ MC Pt In Unit Int Pb Unit HY) Bool :=
  .ask (.inr (.inl (.name fun _ => o))) fun _ => .ask (.inr (.inl (.give i))) fun _ => .ask (.inl (.approve (i, m, some W))) fun _ =>
  .ask (.inr (.inl (.act i (.draw 0)))) fun _ => .ask (.inr (.inl (.act i (.begin 0 W m ())))) fun z =>
    .ret (match z with | .inr (.inl (.out (.msg (some _)))) => true | _ => false)
theorem namePiece_run {i : Pt} {W : List Pt} (m : In) (ci : P.cor i = false) (ok : P.ok W) (hi : i ∈ W) (has : Pt → Bool → Bool)
    (h : ∀ j, has i j = true) (o x : Int) :
    ((namePiece i W m o).out (execC (box Pt In Pb HX HY [false, true] g b) P ((pieceSplit d 0 (fun _ => p) has true).at x) uY).sys).Pr id =
      (Unif.unifT (Fin (2 * g + 1))).Pr fun k => decide (((k.val : Int) - g + (o + x)).natAbs + b ≤ g) := by
  unfold Pr
  refine (E_out _ _ _).trans ((exec_init _ P uY _ _).trans ?_)
  show (Prog.run (gS uY (box Pt In Pb HX HY [false, true] g b) P _) _ ({}, ([], []))).E _ = _
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ((E_coin _ _ _ _ _).trans ((E_pure _ _).trans ((E_ret _ _ _ _).trans ?_))))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ((E_ret _ _ _ _).trans ?_))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_hon _ _ _ _ _ _ _ _).trans ((m_appr _ _ _ _ _ _ _ _).trans ?_))
  dsimp only
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ?_)
  rw [n_act _ _ _ _ i _ (fun _ => o, x) ci List.mem_cons_self rfl, E_run_map, act_draw _ _ _ rfl]
  refine E_congr _ fun n => ?_
  refine (E_ask _ _ _ _ _).trans ((g_net _ _ _ _ _ _ _ _).trans ?_)
  dsimp only
  rw [n_act _ _ _ _ i _ (fun _ => o, x) ci List.mem_cons_self rfl, E_run_map]
  have ap : Approved [(i, m, some W)] i W m := .inr List.mem_cons_self
  simp only [act, put_self, ok, hi, ap, and_self, if_true]
  rw [snd]
  simp only [box, HP.prog, E_ret, Split.at, pieceSplit, h, if_true, List.map, List.sum_cons, List.sum_nil, setAt, reduceCtorEq, if_false,
    Int.add_zero, id]
  by_cases c : ((n.val : Int) - g + (o + x)).natAbs + b ≤ g
  · rw [if_pos c, decide_eq_true c]; exact E_ret _ _ _ _
  · rw [if_neg c, decide_eq_false c]; exact E_ret _ _ _ _
/-- **A named piece defeats local rejection.** In the machine that takes the known piece from the adversary, the piece 2 g − b makes
the party silent for each secret x > 0 and lets it answer with probability at least 1 / (2 g + 1) for each short x' ≤ 0. -/
theorem named_shows {i : Pt} {W : List Pt} (m : In) (ci : P.cor i = false) (ok : P.ok W) (hi : i ∈ W) (has : Pt → Bool → Bool)
    (h : ∀ j, has i j = true) (hg : 2 * b ≤ g) {x x' : Int} (hx : 0 < x) (hx' : x' ≤ 0) (hs : x'.natAbs ≤ b) :
    let R := fun y => (execC (box Pt In Pb HX HY [false, true] g b) P ((pieceSplit d 0 (fun _ => p) has true).at y) uY).sys
    ((namePiece i W m (2 * g - b)).out (R x)).Pr id = 0 ∧
      1 / ((2 * g + 1 : Nat) : Rat) ≤ ((namePiece i W m (2 * g - b)).out (R x')).Pr id := by
  intro R
  constructor
  · rw [namePiece_run P uY d p m ci ok hi has h]
    exact (E_congr _ fun k => congrArg ind (decide_eq_false (by omega))).trans (E_zero _)
  · rw [namePiece_run P uY d p m ci ok hi has h]
    unfold Pr Unif.unifT
    rw [E_unif, show (Arith.univ (Fin (2 * g + 1))).length = 2 * g + 1 from List.length_finRange, Rat.div_def, Rat.mul_comm]
    refine Rat.mul_le_mul_of_nonneg_left ?_ (natInv_nonneg _)
    refine Rat.le_trans (le_of_eq' ?_) (le_lsum_of_mem (y := 0) (fun _ _ => ind_nonneg _) (List.mem_finRange _))
    exact (congrArg ind (decide_eq_true (by simp only [Fin.val_zero]; omega))).symm
end Bad
end box

end Frm.Con
