import Model.PP.SoundB
import Model.PP.SoundC
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay
open MM.Packed.Layout (isCoin iel)
open E2E.PE (mem_hon tr_inj S_nodup D_nodup)
attribute [local irreducible] Par.task Real.at' Par.opening Par.sendP Par.onS Par.onW Par.onQ view aft

theorem true_and_iff' (p : Prop) : True ∧ p ↔ p := ⟨fun x => x.2, fun x => ⟨trivial, x⟩⟩
section Gen
variable {F E : Type} [Field F] [Field E] (X : Ext F E) (pt : Id → F)
abbrev pe : Id → E := fun j => X.emb (pt j)
def up (G : List Id) (s : Id → Nat → F) (n : Nat) : E → E := interp (pe X pt) G fun j => X.emb (s j n)
def upEl (G : List Id) (s : Id → Nat → F) (o : Nat) : E → E := interp (pe X pt) G fun j => eltAt X (s j) o
variable {pt} {G C : List Id} {f : Nat} (hG : Distinct pt G) (hl : f + 1 ≤ G.length) (hC : C.length ≤ f)
include hG in
theorem up_at (s : Id → Nat → F) (n : Nat) {j : Id} (hj : j ∈ G) : up X pt G s n (pe X pt j) = X.emb (s j n) :=
  interp_pt (X.hom.distinct hG) _ hj
include hG in
theorem upEl_at (s : Id → Nat → F) (o : Nat) {j : Id} (hj : j ∈ G) : upEl X pt G s o (pe X pt j) = eltAt X (s j) o :=
  interp_pt (X.hom.distinct hG) _ hj
include hG hl hC
theorem interp_mv {w w' : Id → E} (e : E) (hw : ∀ j ∈ G, w' j = w j + e * X.emb (ell pt C (pt j))) (x : E) :
    interp (pe X pt) G w' x = interp (pe X pt) G w x + e * ell (pe X pt) C x := by
  rw [interp_congr (w := fun j => w j + e * ell (pe X pt) C (pe X pt j)) (fun j hj => by rw [hw j hj, X.hom.ell]), interp_add,
    interp_smul, interp_poly (X.hom.distinct hG) (ell_isPoly (pe X pt) C) (by omega)]
variable {s s' : Id → Nat → F} {c : Nat → F} (hs : ∀ j ∈ G, ∀ n, s' j n = s j n + c n * ell pt C (pt j))
include hs
theorem up_mv (n : Nat) (x : E) : up X pt G s' n x = up X pt G s n x + X.emb (c n) * ell (pe X pt) C x :=
  interp_mv X hG hl hC _ (fun j hj => by rw [hs j hj, X.hom.add, X.hom.mul]) x
theorem upEl_mv (o : Nat) (x : E) : upEl X pt G s' o x = upEl X pt G s o x + eltAt X c o * ell (pe X pt) C x :=
  interp_mv X hG hl hC _ (fun j hj => by
    unfold eltAt
    rw [X.ofCoords_congr (c' := fun k => s j (o + k) + ell pt C (pt j) * c (o + k)) (fun k _ => by rw [hs j hj]; grind),
      X.ofCoords_add, X.ofCoords_smul]; grind) x
end Gen

abbrev peP := pe XP ptP
abbrev peQ := pe XQ ptQ
section Defs
variable (R : Par) (s : Id → Nat → FP) (u : Id → Nat → Fq)
def aOf : Nat → EP → EP := up XP ptP (R.hon R.places) s
def bOf : Nat → EP → EP := up XP ptP (R.hon R.S) s
def b0Of (n : Nat) : EP → EP :=
  if isCoin R.task n then fun x => bOf R s n x - canon peP (R.hon R.S) R.f (bOf R s n) x else bOf R s n
def blS : EP → EP := upEl XP ptP (R.hon R.places) s (nS R.task)
def blW : EP → EP := upEl XP ptP (R.hon R.S) s (nW R.task)
def coinE (e : Nat) : EP := upEl XP ptP (R.hon R.D) s (iel R.task e 0) 0
def coins : Prog.Coins EP := (((coinE R s 1, coinE R s 0), coinE R s 2), coinE R s 3)
def qOf : Nat → EQ → EQ := up XQ ptQ (R.hon R.S) u
def blQ : EQ → EQ := upEl XQ ptQ (R.hon R.S) u (2816 * R.task.Kc)
def coinQ : EQ := upEl XQ ptQ (R.hon R.D) u (2816 * R.task.Kc + 32) 0
def EvP (s' : Id → Nat → FP) (cs : List Common) (s1 s2 : Nat → EP) : Prop :=
  (R.lay cs).P.False' peP (R.hon R.places) (R.hon R.S) R.task.fb R.f (aOf R s) (b0Of R s') ∧
  Prog.Accept (R.lay cs).P (R.lay []).Φ peP (R.hon R.places) (R.hon R.S) R.task.fb R.f (aOf R s) (b0Of R s') (bOf R s')
    (blS R s) (blW R s') s1 s2 (coins R s')
def EvQ : Prop := (∃ n, n < 2816 * R.task.Kc ∧ ¬ Cons peQ R.f (R.hon R.S) fun j => qOf R u n (peQ j)) ∧
  Cons peQ R.f (R.hon R.S) fun j => Packed.comb (blQ R u) (2816 * R.task.Kc) (qOf R u) (coinQ R u) (peQ j)
def cpOf (δ : Prog.Coins EP) (n : Nat) : FP :=
  if isCoin R.task n then XP.coord (Layout.coinOf δ ((n - oE R.task) / 12)) ((n - oE R.task) % 12) else 0
def cqOf (δ : EQ) (n : Nat) : Fq :=
  if 2816 * R.task.Kc + 32 ≤ n ∧ n < R.task.n2 then XQ.coord δ (n - (2816 * R.task.Kc + 32)) else 0
end Defs

theorem coinOf_1 {δ δ' : Prog.Coins EP} (e : δ.1.1 = δ'.1.1) (x : Nat) (hx : x ≤ 1) : Layout.coinOf δ x = Layout.coinOf δ' x :=
  match x, hx with
  | 0, _ => congrArg Prod.snd e
  | 1, _ => congrArg Prod.fst e
theorem coinOf_2 {δ δ' : Prog.Coins EP} (e : δ.1 = δ'.1) (x : Nat) (hx : x ≤ 2) : Layout.coinOf δ x = Layout.coinOf δ' x :=
  match x, hx with
  | 0, _ => congrArg (·.1.2) e
  | 1, _ => congrArg (·.1.1) e
  | 2, _ => congrArg Prod.snd e
theorem Mv.refl (R : Par) (i : Id) (v : View) : Mv R i (fun _ => 0) (fun _ => 0) v v :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ _ => by grind, fun _ _ _ => by grind⟩
theorem b_diff (R : Par) (s : Id → Nat → FP) (hW : Distinct peP (R.hon R.S)) (n : Nat) :
    Cons peP R.f (R.hon R.S) fun j => bOf R s n (peP j) - b0Of R s n (peP j) := by
  unfold b0Of; split
  · exact ⟨_, canon_isPoly hW R.f (bOf R s n), fun j _ => by grind⟩
  · exact ⟨_, IsPoly.zero _, fun j _ => by grind⟩

section
variable {R : Par} (h : R.Ok) (k : R.pk)
include h k
theorem dists {p : Nat} [FermatPrime p] (hp : 256 < p) : Distinct (placePt : Id → Zp p) (R.hon R.places) ∧
    Distinct (placePt : Id → Zp p) (R.hon R.S) ∧ Distinct (placePt : Id → Zp p) (R.hon R.D) :=
  ⟨dist h k hp ((places_nodup h k).filter _) fun _ x => (mem_hon.1 x).1,
   dist h k hp ((S_nodup h).filter _) fun _ x => S_sub (mem_hon.1 x).1,
   dist h k hp ((D_nodup h).filter _) fun _ x => S_sub (D_subS k (mem_hon.1 x).1)⟩
theorem ell0 {p : Nat} [FermatPrime p] (hp : 256 < p) {E : Type} [Field E] (X : Ext (Zp p) E) : ell (pe X placePt) R.cOld 0 = 1 :=
  ell_zero fun c _ => X.hom.ne_zero (placePt_ne hp c)
variable (adv : Skel.Hist RunIn RunOut → RunIn) (N : Nat)
theorem act_at {cp : Nat → FP} {cq : Nat → Fq} (hp : ∀ n, ¬ isCoin R.task n → cp n = 0)
    (hq : ∀ n, ¬ (2816 * R.task.Kc + 32 ≤ n ∧ n < R.task.n2) → cq n = 0) (ω : Om) :
    let t := aft R 10 adv N ω; let ω' := act R cp cq ω; let t' := aft R 10 adv N ω'
    t'.tr = t.tr ∧ atS R ω' t' = atS R ω t ∧ (∀ j ∈ R.S, ∀ n, atW R ω' t' j n = atW R ω t j n + cp n * ell ptP R.cOld (ptP j)) ∧
      ∀ j ∈ R.S, ∀ n, atQ R ω' t' j n = atQ R ω t j n + cq n * ell ptQ R.cOld (ptQ j) := by
  have m := fun i J => mv h k hp (fun n x => hq n fun y => x y.2) ω i J
  have a := aft_inv adv k (m := 10) (ω := ω) (ω' := act R cp cq ω) (fun i J t ht => send_congr h k (Mv.refl R i _) (m i J) (c := 0)
    (by omega) (fun n x => hp n fun y => x (by unfold isCoin at y; unfold Co; rw [if_pos rfl]; omega)) (fun n x => hq n (by omega)) ht)
    (by omega) (by omega) N
  refine ⟨a.1, funext fun j => ?_, fun j hj n => ?_, fun j hj n => ?_⟩
  · unfold atS Par.viewAt; rw [a.1, a.2]; exact (m j _).onS _
  · unfold atW Par.viewAt; rw [a.1, a.2]; exact (m j _).onW hj _ n
  · unfold atQ Par.viewAt; rw [a.1, a.2]; exact (m j _).onQ hj _ n
theorem later {c : Nat} (h1 : 1 ≤ c) (hc : c ≤ 2) {δ δ' : Prog.Coins EP} (e : ∀ x, x ≤ c → Layout.coinOf δ x = Layout.coinOf δ' x)
    (ω : Om) : (aft R (10 + 2 * c) adv N (act R (cpOf R δ) (fun _ => 0) ω)).tr
      = (aft R (10 + 2 * c) adv N (act R (cpOf R δ') (fun _ => 0) ω)).tr :=
  (aft_inv adv k (fun i J t ht => send_congr h k (mv h k (cp := cpOf R δ') (fun _ x => if_neg x) (fun _ _ => rfl) ω i J)
    (mv h k (cp := cpOf R δ) (fun _ x => if_neg x) (fun _ _ => rfl) ω i J) hc (fun n x => by
      unfold cpOf; split
      · rename_i y
        rw [e _ (by unfold Co at x; unfold isCoin at y; rw [if_neg (by omega)] at x; omega)]
      · rfl) (fun _ _ => rfl) ht) (by omega) (by omega) N).1

theorem boundP : PrOn (fun _ : Om => True) (fun ω => EvP R (atS R ω (aft R 10 adv N ω)) (atW R ω (aft R 10 adv N ω))
    (csAt R 10 (aft R 10 adv N ω).tr) (R.lay (csAt R 12 (aft R 12 adv N ω).tr)).s1 (R.lay (csAt R 14 (aft R 14 adv N ω).tr)).s2)
    4300000 (card EP) := by
  have d := dists h k (p := P) (by decide)
  have l := lens h k
  have c := cnt_le h k
  have z := tk h k
  have o := Layout.oS_lt (T := R.task)
  have b := Layout.baseW_eq (T := R.task)
  have a := fun δ ω => act_at h k adv N (cp := cpOf R δ) (cq := fun _ => 0) (fun _ x => if_neg x) (fun _ _ => rfl) ω
  have aW := fun δ ω j (hj : j ∈ R.hon R.S) => (a δ ω).2.2.1 j (mem_hon.1 hj).1
  have aD := fun δ ω j (hj : j ∈ R.hon R.D) => (a δ ω).2.2.1 j (D_subS k (mem_hon.1 hj).1)
  refine check_sound_moves (P := fun ω => (R.lay (csAt R 10 (aft R 10 adv N ω).tr)).P) (fun ω => (progOk h k _).ok)
    (XP.hom.distinct d.1) (XP.hom.distinct d.2.1) l.1 l.2.1 (fun _ => by show R.task.κ ≤ _; rw [z.κ]; exact l.2.2.2.2.2.2)
    (fun δ => act R (cpOf R δ) fun _ => 0) (fun _ _ _ => tr_inj) _ _ _ _ _ _ _ _ (fun δ ω => ⟨by rw [(a δ ω).1],
      by rw [(a δ ω).2.1], funext fun n => funext fun x => ?_, by rw [(a δ ω).2.1], funext fun x => ?_⟩) (fun δ ω => ?_)
    (fun δ δ' ω e => by rw [later h k adv N (c := 1) (by omega) (by omega) (coinOf_1 e) ω])
    (fun δ δ' ω e => by rw [later h k adv N (c := 2) (by omega) (by omega) (coinOf_2 e) ω])
    (fun ω n _ => b_diff R _ (XP.hom.distinct d.2.1) n) (fun ω => ⟨c.2.2.2.1, c.2.2.2.2.1, ?_⟩) _ fun _ _ => Iff.rfl
  · have u := up_mv XP d.2.1 l.2.1 h.S_cor (aW δ ω) n
    unfold b0Of; split
    · have v := interp_mv XP (G := (R.hon R.S).take (R.f + 1)) (d.2.1.take _) (by rw [List.length_take]; omega) h.S_cor
        (XP.emb (cpOf R δ n)) (fun j _ => (u (peP j)).trans (by rw [XP.hom.ell])) x
      unfold canon bOf; dsimp only
      rw [u x, v]; grind
    · rename_i y
      unfold bOf; rw [u x, cpOf, if_neg y, XP.hom.zero]; grind
  · unfold blW
    rw [upEl_mv XP d.2.1 l.2.1 h.S_cor (aW δ ω), eltAt, XP.ofCoords_congr (c := fun x => cpOf R δ (nW R.task + x)) (c' := fun _ => 0)
      fun x _ => if_neg (by unfold isCoin; omega),
      XP.ofCoords_zero]; grind
  · have key : ∀ e, e < 4 → coinE R (atW R (act R (cpOf R δ) (fun _ => 0) ω) (aft R 10 adv N (act R (cpOf R δ) (fun _ => 0) ω))) e
        = coinE R (atW R ω (aft R 10 adv N ω)) e + Layout.coinOf δ e := fun e he => by
      unfold coinE
      rw [upEl_mv XP d.2.2 l.2.2.1 h.S_cor (aD δ ω), ell0 h k (by decide), eltAt,
        XP.ofCoords_congr (c' := XP.coord (Layout.coinOf δ e)) fun x hx => by
          have hx : x < 12 := Setting.dimP ▸ hx
          unfold cpOf iel
          rw [if_pos (by unfold isCoin; omega), show oE R.task + (12 * e + 0) + x - oE R.task = 12 * e + x by omega,
            Index.divmod_div _ hx, Index.divmod_mod _ hx], XP.ofCoords_coord]; grind
    simp only [coins, cadd, key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega)]
    rfl
  · have := c.2.2.2.2.2
    rw [(progOk h k []).M1]
    show R.task.κ + (R.task.nrel + 648 * R.task.K) + (2 * R.task.M1 - 2) + 2 * R.task.M2 ≤ _
    unfold Index.Task.relPath at this; omega

theorem boundQ : PrOn (fun _ : Om => True) (fun ω => EvQ R (atQ R ω (aft R 10 adv N ω))) 147200 (card EQ) := by
  have d := dists h k (p := q) (by decide)
  have l := lens h k
  have a := fun δ ω => act_at h k adv N (cp := fun _ => 0) (cq := cqOf R δ) (fun _ _ => rfl) (fun _ x => if_neg x) ω
  have aW := fun δ ω j (hj : j ∈ R.hon R.S) => (a δ ω).2.2.2 j (mem_hon.1 hj).1
  have aD := fun δ ω j (hj : j ∈ R.hon R.D) => (a δ ω).2.2.2 j (D_subS k (mem_hon.1 hj).1)
  have dim : XQ.dim = 32 := Setting.dimQ
  refine ((comb_sound_moves (XQ.hom.distinct d.2.1) l.2.1 (2816 * R.task.Kc) (fun δ => act R (fun _ => 0) (cqOf R δ))
    (fun _ _ _ => tr_inj) (fun ω n => if n < 2816 * R.task.Kc then qOf R (atQ R ω (aft R 10 adv N ω)) n else fun _ => 0)
    (fun ω => blQ R (atQ R ω (aft R 10 adv N ω))) (fun ω => coinQ R (atQ R ω (aft R 10 adv N ω)))
    (fun δ ω => ⟨funext fun n => ?_, funext fun x => ?_, ?_⟩) _ fun _ _ => Iff.rfl).weaken card_pos
      (Nat.mul_le_mul_right _ (cnt_le h k).2.2.1)).mono fun ω ⟨⟨n, hn, x⟩, y⟩ => ⟨⟨n, hn, by simp only [hn, if_true]; exact x⟩, ?_⟩
  · split
    · rename_i y
      funext x; unfold qOf; rw [up_mv XQ d.2.1 l.2.1 h.S_cor (aW δ ω), cqOf, if_neg (by omega), XQ.hom.zero]; grind
    · rfl
  · unfold blQ
    rw [upEl_mv XQ d.2.1 l.2.1 h.S_cor (aW δ ω), eltAt, XQ.ofCoords_congr (c := fun x => cqOf R δ (2816 * R.task.Kc + x))
      (c' := fun _ => 0) fun x _ => if_neg (by omega),
      XQ.ofCoords_zero]; grind
  · unfold coinQ
    rw [upEl_mv XQ d.2.2 l.2.2.1 h.S_cor (aD δ ω), ell0 h k (by decide), eltAt, XQ.ofCoords_congr (c' := XQ.coord δ) fun x hx => by
      unfold cqOf; rw [if_pos (by unfold Index.Task.n2; omega), Nat.add_sub_cancel_left], XQ.ofCoords_coord]; grind
  · refine y.congr fun j _ => ?_
    unfold Packed.comb
    exact congrArg (_ + ·) (lsum_congr fun m hm => by dsimp only; rw [if_pos (List.mem_range.1 hm)])

theorem bound : PrLe (fun ω => EvP R (atS R ω (aft R 10 adv N ω)) (atW R ω (aft R 10 adv N ω))
    (csAt R 10 (aft R 10 adv N ω).tr) (R.lay (csAt R 12 (aft R 12 adv N ω).tr)).s1 (R.lay (csAt R 14 (aft R 14 adv N ω).tr)).s2 ∨
    EvQ R (atQ R ω (aft R 10 adv N ω))) 1 (2 ^ 384) := by
  have a := (boundP h k adv N).weaken (a' := 2000) (b' := 2 ^ 395) card_pos (by rw [spec_fields.1.2.2]; decide +kernel)
  have b := (boundQ h k adv N).weaken (a' := 1) (b' := 2 ^ 395) card_pos (by rw [spec_fields.2.1.2.2]; decide +kernel)
  have c := (a.or b).weaken (a' := 1) (b' := 2 ^ 384) (Nat.two_pow_pos _) (by decide +kernel)
  unfold PrOn at c
  rw [cnt_true, cnt_congr fun _ => true_and_iff' _] at c
  exact c
end

end E2E.PP.Snd
