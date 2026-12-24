import Frm.ConRushInst
import Frm.ConBadTwo
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
open Bad (joint act_begin act_draw)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (b : Y → List Pt → In → HX)
  (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y)

/-- **Two nonces with a factor that does not read the images**: ρ = H(pk, W, m). -/
noncomputable def unbound := twoNonce S (fun y W m _ _ => b y W m) lam

namespace Unb
abbrev Q (Pt In Y HX : Type) := SH Pt In HX ⊕ ((Pt × LAct Pt In (Pt → Y × Y)) ⊕ (DA Pt ⊕ (Unit ⊕ HX)))
abbrev An (Pt In X Y HY : Type) := SB Y HY ⊕ (LA (Y × Y) X ⊕ (Option (Y ⊕ X) ⊕ (List (Pt × Ctx Pt In (Pt → Y × Y)) ⊕ HY)))
abbrev Pr (Pt In X Y HX HY α : Type) := Prog (Q Pt In Y HX) (An Pt In X Y HY) α
def hash (x : HX) : Pr Pt In X Y HX HY K := .ask (.inl (.hash x)) fun a => match a with | .inl (.y h) => .ret (S.chal h) | _ => Prog.fail
noncomputable def draws : List Nat → Pr Pt In X Y HX HY (Nat → Y × Y)
  | [] => .ret fun _ => (0, 0)
  | a :: l => .ask (.inr (.inl (A.h, .draw a))) fun o => match o with
    | .inr (.inl (.img r)) => (draws l).map fun R => put R a r
    | _ => Prog.fail
/-- The images of c are chosen after those of h so that the sum with the factor β is t. -/
noncomputable def images (β : K) (r : Y × Y) (t : Y) : Pt → Y × Y := fun j =>
  if j = A.h then r else (t + smul (-1 : K) (r.1 + smul β r.2), 0)
noncomputable def answers (B : Nat → Pt → Y × Y) (ρ : Nat → K) : List Nat → Pr Pt In X Y HX HY X
  | [] => .ret 0
  | a :: l => .ask (.inr (.inl (A.h, .begin a [A.h, A.c] A.m (B a)))) fun o => match o with
    | .inr (.inl (.msg (some z))) => (answers B ρ l).map fun u => smul (ρ a) z + u
    | _ => Prog.fail
noncomputable def combine (y : Y) (x : X) (c : Bool → K) : Pr Pt In X Y HX HY (Pt × In × Y × X) :=
  let ρ a := A.w a * A.inv (c true - c false)
  (hash S (b y [A.h, A.c] A.m)).bind fun β => (draws A A.l).bind fun R =>
    (hash S (S.enc y (msum K A.l fun a => smul (ρ a) ((R a).1 + smul β (R a).2)) A.m')).bind fun e =>
      (answers A (fun a => images A β (R a) (A.t (A.dig (e - ksum A.l fun a => ρ a * c false) a))) ρ A.l).map fun z =>
        (A.h, A.m', msum K A.l fun a => smul (ρ a) ((R a).1 + smul β (R a).2), z + smul (e * lam [A.h, A.c] A.c) x)
/-- The ROS adversary, which learns the factor before it chooses images. Only m is approved. -/
noncomputable def adv : Pr Pt In X Y HX HY (Pt × In × Y × X) :=
  .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl (.give A.h)))) fun _ =>
  .ask (.inl (.approve (A.h, A.m, none))) fun _ =>
  .ask (.inr (.inr (.inl .pub))) fun p => .ask (.inr (.inr (.inl (.show A.c)))) fun s => match p, s with
    | .inr (.inr (.inl (some (.inl y)))), .inr (.inr (.inl (some (.inr x)))) =>
      (hash S (S.enc y (A.t false) A.m)).bind fun c₀ => (hash S (S.enc y (A.t true) A.m)).bind fun c₁ =>
        combine S b lam A y x fun b => if b then c₁ else c₀
    | _, _ => Prog.fail

abbrev Sta (Pt In X Y HX HY : Type) := PS Pt In (X × X) (Pt → Y × Y) × (DS Pt Y X × LoS Pt In (Pt → Y × Y) HX HY)
noncomputable def rS : Step (Sta Pt In X Y HX HY) (Q Pt In Y HX) (An Pt In X Y HY) := (real (unbound S b lam) P D uY).sys.step
noncomputable def nS : Step (List (Appr Pt In) × Sta Pt In X Y HX HY) (Q Pt In Y HX) (An Pt In X Y HY) :=
  wrap Frm.note (rS S b lam P D uY)
section
variable (ps : PS Pt In (X × X) (Pt → Y × Y)) (dl : DS Pt Y X) (log : Log Pt In (Pt → Y × Y)) (τ : Table HX HY)
theorem ro_hash (x G) : (rS S b lam P D uY (ps, (dl, (log, τ))) (.inl (.hash x))).E G =
    (lazy uY τ x).E fun r => G (.inl (.y r.1), (ps, (dl, (log, r.2)))) :=
  (E_map _ _ _).trans ((r_hash _ P D uY ps dl _ x _).trans ((lo_R uY P _ log τ _).trans (E_call _ _ _ _)))
theorem ro_appr (a G) : (rS S b lam P D uY (ps, (dl, (log, τ))) (.inl (.approve a))).E G =
    G (.inl .unit, (put ps a.1 (a :: (ps a.1).1, (ps a.1).2), (dl, (log, τ)))) :=
  (E_map _ _ _).trans (r_appr _ P D uY ps dl _ a _)
theorem ro_key (i G) : (rS S b lam P D uY (ps, (dl, (log, τ))) (.inl (.key i))).E G =
    G (.inl (.key ((held dl i).map (·.1))), (ps, (dl, (log, τ)))) := (E_map _ _ _).trans (r_key _ P D uY ps dl _ i _)
theorem ro_deal (d G) : (rS S b lam P D uY (ps, (dl, (log, τ))) (.inr (.inr (.inl d)))).E G =
    ((dealer D P.cor).adv dl d).E fun r => G (.inr (.inr (.inl r.1)), (ps, (r.2, (log, τ)))) :=
  (E_map _ _ _).trans (r_deal _ P D uY ps dl _ d _)
theorem ro_act {i k} (c : P.cor i = false) (h : held dl i = some k) (x G) :
    (rS S b lam P D uY (ps, (dl, (log, τ))) (.inr (.inl (i, x)))).E G =
      ((act (unbound S b lam) P.ok i k (ps i).1 (ps i).2 x).run (loH P uY) (log, τ)).E fun r =>
        G (.inr (.inl r.1.1), (put ps i ((ps i).1, r.1.2), (dl, r.2))) :=
  (E_map _ _ _).trans (r_act _ P D uY ps dl _ i x k _ (by simp [c]) h)
end

def St (k : Y × (Pt → X)) (σ : LSt Pt In (X × X) (Pt → Y × Y)) (τ : Table HX HY) (s : List (Appr Pt In) × Sta Pt In X Y HX HY) : Prop :=
  ∃ ps log, s = ([(A.h, A.m, none)], (ps, ((some k, [A.h]), (log, τ)))) ∧ ps A.h = ([(A.h, A.m, none)], σ)
variable {k : Y × (Pt → X)} {σ : LSt Pt In (X × X) (Pt → Y × Y)} {τ : Table HX HY} {s}

theorem sure_hash (hY : uY ≠ []) (h : St A k σ τ s) (x) : Always (nS S b lam P D uY) (hash S x) s fun e t =>
    ∃ r, (lazy uY τ x).Supp r ∧ e = S.chal r.1 ∧ St A k σ r.2 t := fun G hG => by
  obtain ⟨ps, log, rfl, h⟩ := h
  unfold hash nS
  rw [E_ask, Ev.E_note, ro_hash]
  refine one_le ?_ fun r hr => ?_
  · unfold lazy; split
    · exact mass_pure _
    · exact (Unif.map_mass _ _).trans (mass_unif hY)
  · dsimp only; rw [E_ret]; exact hG _ _ ⟨r, hr, rfl, ps, log, rfl, h⟩

theorem sure_draws (hX : S.uX ≠ []) (hh : P.cor A.h = false) {l : List Nat} (hn : l.Nodup) (h : St A k σ τ s)
    (e : ∀ a ∈ l, σ.slot a = none) : Always (nS S b lam P D uY) (draws A l) s fun R t =>
      ∃ σ', St A k σ' τ t ∧ σ'.run = σ.run ∧ (∀ a, a ∉ l → σ'.slot a = σ.slot a) ∧
        ∃ n : Nat → X × X, ∀ a ∈ l, σ'.slot a = some (n a) ∧ R a = (S.φ (n a).1, S.φ (n a).2) := by
  induction l generalizing σ s with
  | nil => exact .ret ⟨σ, h, rfl, fun _ _ => rfl, fun _ => (0, 0), nofun⟩
  | cons a l ih =>
    obtain ⟨ps, log, rfl, h⟩ := h
    have hn := List.nodup_cons.1 hn
    intro G hG
    unfold draws
    rw [E_ask, nS, Ev.E_note, ro_act S b lam P D uY ps _ log τ hh (held_h A), h, act_draw uY _ P (e a List.mem_cons_self)]
    refine one_le (mass_bind_supp (mass_unif hX) fun _ _ => (Unif.map_mass _ _).trans (mass_unif hX)) fun n _ => ?_
    refine (ih hn.2 (σ := { σ with slot := put σ.slot a (some n) }) ⟨_, log, rfl, put_self _ _ _⟩ fun b hb => ?_).map ?_ G hG
    · exact (put_ne _ _ fun (c : b = a) => hn.1 (c ▸ hb)).trans (e b (List.mem_cons_of_mem _ hb))
    · rintro R t ⟨σ', h1, h2, h3, n', h4⟩
      refine ⟨σ', h1, h2, fun b hb => (h3 b fun c => hb (List.mem_cons_of_mem _ c)).trans
        (put_ne _ _ fun (c : b = a) => hb (c ▸ List.mem_cons_self)), put n' a n, fun b hb => ?_⟩
      by_cases c : b = a
      · subst c; rw [put_self, put_self, h3 b hn.1]; exact ⟨put_self _ _ _, rfl⟩
      · rw [put_ne _ _ c, put_ne _ _ c]; exact h4 b ((List.mem_cons.1 hb).resolve_left c)

theorem sure_answers (hh : P.cor A.h = false) (ok : P.ok [A.h, A.c]) {l : List Nat} (hn : l.Nodup) {g : HY}
    (hg : look τ (b k.1 [A.h, A.c] A.m) = some g) (B ρ) (n : Nat → X × X) (y : Nat → HY) (h : St A k σ τ s)
    (e : ∀ a ∈ l, σ.slot a = some (n a) ∧ σ.run a = none ∧ B a A.h = (S.φ (n a).1, S.φ (n a).2) ∧
      look τ (S.enc k.1 (joint [A.h, A.c] (B a) (S.chal g)) A.m) = some (y a)) :
    Always (nS S b lam P D uY) (answers A B ρ l) s fun z t => (∃ σ', St A k σ' τ t) ∧
      z = msum K l fun a => smul (ρ a) ((n a).1 + smul (S.chal g) (n a).2 + smul (S.chal (y a) * lam [A.h, A.c] A.h) (k.2 A.h)) := by
  induction l generalizing σ s with
  | nil => exact .ret ⟨⟨σ, h⟩, rfl⟩
  | cons a l ih =>
    obtain ⟨ps, log, rfl, h⟩ := h
    have hn := List.nodup_cons.1 hn
    obtain ⟨e1, e2, e3, e4⟩ := e a List.mem_cons_self
    intro G hG
    unfold answers
    rw [E_ask, nS, Ev.E_note, ro_act S b lam P D uY ps _ log τ hh (held_h A), h]
    refine Rat.le_trans ?_ (le_of_eq' ((act_begin S uY (fun y W m _ => b y W m) lam P hg e1 e2 ok List.mem_cons_self
      (.inl List.mem_cons_self) e3 _).trans (E_lazy_some e4 _)).symm)
    refine (ih hn.2 ⟨_, _, rfl, put_self _ _ _⟩ fun b hb => ?_).map ?_ G hG
    · have c : b ≠ a := fun c => hn.1 (c ▸ hb)
      obtain ⟨f1, f2, f3⟩ := e b (List.mem_cons_of_mem _ hb)
      exact ⟨f1, (put_ne _ _ c).trans f2, f3⟩
    · rintro z t ⟨h1, rfl⟩; exact ⟨h1, rfl⟩

theorem sure_combine (hX : S.uX ≠ []) (hY : uY ≠ []) (hA : A.Ok P) (y : Bool → HY) (c : Bool → K) (hc : ∀ b, c b = S.chal (y b))
    (hy : ∀ b, look τ (S.enc k.1 (A.t b) A.m) = some (y b)) (hi : A.inv (c true - c false) * (c true - c false) = 1)
    (hk : k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) (h : St A k {} τ s) :
    Always (nS S b lam P D uY) (combine S b lam A k.1 (k.2 A.c) c) s fun o t => o.1 = A.h ∧ o.2.1 = A.m' ∧ ∃ σ τ e, St A k σ τ t ∧
      look τ (S.enc k.1 o.2.2.1 A.m') = some e ∧ S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1 := by
  have ne : A.c ≠ A.h := fun e => by have := hA.h; rw [← e, hA.c] at this; cases this
  refine (sure_hash S b lam P D uY A hY h _).bind ?_
  rintro _ t ⟨g, hg, rfl, h⟩
  refine (sure_draws S b lam P D uY A hX hA.h hA.l h fun _ _ => rfl).bind ?_
  rintro R t ⟨σ, h1, h2, -, n, h3⟩
  refine (sure_hash S b lam P D uY A hY h1 _).bind ?_
  rintro _ t ⟨r, hr, rfl, h4⟩
  refine (sure_answers S b lam P D uY A hA.h hA.ok hA.l ((lazy_keep hr).2 _ _ (lazy_keep hg).1) _ _ n
    (fun a => y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a)) h4 fun a ha => ?_).map ?_
  · refine ⟨(h3 a ha).1, congrFun h2 a, (if_pos rfl).trans (h3 a ha).2, (lazy_keep hr).2 _ _ ((lazy_keep hg).2 _ _ ?_)⟩
    have : ∀ (β : K) (u : Y × Y) (t : Y), joint [A.h, A.c] (images A β u t) β = t := fun β u t => by
      show (images A β u t A.h).1 + smul β (images A β u t A.h).2 + ((images A β u t A.c).1 + smul β (images A β u t A.c).2 + 0) = t
      simp only [images, if_pos, if_neg ne]
      generalize u.1 + smul β u.2 = v
      rw [Lss.smul_zero, madd_zero (K := K), madd_zero (K := K), ← Mod.add_assoc (K := K), Mod.add_comm (K := K) v,
        Mod.add_assoc (K := K), Lss.add_neg, madd_zero (K := K)]
    rw [this]; exact hy _
  · rintro _ t ⟨⟨σ', h5⟩, rfl⟩
    refine ⟨rfl, rfl, σ', r.2, r.1, h5, (lazy_keep hr).1, ?_⟩
    have e := ksum_digits A.l A.w (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false)) _ c hi
    rw [hA.dig] at e
    have e' : ksum A.l (fun a => A.w a * A.inv (c true - c false) *
        S.chal (y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a))) = S.chal r.1 := by
      simp only [← hc]; rw [e]; grind
    have := combined S A.l (fun a => A.w a * A.inv (c true - c false))
      (fun a => S.chal (y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a)))
      (fun a => (n a).1 + smul (S.chal g.1) (n a).2) (k.2 A.h) (k.2 A.c) (lam [A.h, A.c] A.h) (lam [A.h, A.c] A.c)
    rw [e', ← hk] at this
    dsimp only
    rw [this]; exact congrArg (· + _) (msum_congr fun a ha => by rw [(h3 a ha).2, S.lin])

noncomputable def won (r : (Pt × In × Y × X) × (List (Appr Pt In) × Sta Pt In X Y HX HY)) : Rat :=
  ((Ev.last P true (fun y => S.vf (Pt := Pt) (.key y)) (r.1, r.2.1)).run (rS S b lam P D uY) r.2.2).E fun b => ind (id b.1)
theorem won_of (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hm : A.m' ≠ A.m) {o : Pt × In × Y × X} {t}
    (h : o.1 = A.h ∧ o.2.1 = A.m' ∧ ∃ σ τ e, St A k σ τ t ∧ look τ (S.enc k.1 o.2.2.1 A.m') = some e ∧
      S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1) : 1 ≤ won S b lam P D uY (o, t) := by
  obtain ⟨i, m, r, z⟩ := o
  obtain ⟨rfl, rfl, σ, τ, e, ⟨ps, log, rfl, -⟩, h1, h2⟩ := h
  have ns : ¬ P.Signed true [(A.h, A.m, none)] A.m' := fun ⟨W, o, g⟩ => by
    obtain ⟨i, a, b⟩ := hP W o
    rcases g i a b with a | a <;> simp [hm] at a
  unfold won Ev.last
  rw [E_ask, ro_key, held_h]
  simp only [Option.map_some, if_neg ns, Sigma.vf, viaHash]
  rw [E_ask, ro_hash, E_lazy_some h1, E_ret, decide_eq_true h2]
  exact Rat.le_refl
end Unb

/-- **The factor must bind the images.** If it does not, then on any dealing whose shares at h and c recover the key the ROS
adversary forges on an input that no party approved whenever two independent challenges have an invertible difference. -/
theorem unbound_forges (hX : S.uX ≠ []) (hA : A.Ok P) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r') (hD : D.mass = 1)
    (hk : ∀ k, D.Supp k → k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) :
    ((unif uY).E fun y₀ => (unif uY).Pr fun y₁ => decide (A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1)) ≤
      forge P true (fun y => S.vf (Pt := Pt) (.key y)) (real (unbound S b lam) P D uY) (Unb.adv S b lam A) := by
  by_cases hY : uY = []
  · subst hY; exact Rat.le_trans (le_of_eq' (by simp [E_unif])) (E_nonneg _ fun _ => ind_nonneg _)
  have w0 : ∀ r, 0 ≤ Unb.won S b lam P D uY r := fun r => E_nonneg _ fun _ => ind_nonneg _
  have e : forge P true (fun y => S.vf (Pt := Pt) (.key y)) (real (unbound S b lam) P D uY) (Unb.adv S b lam A) =
      ((Unb.adv S b lam A).run (Unb.nS S b lam P D uY) ([], (fun _ => ([], {}), ((none, []), ([], []))))).E
        (Unb.won S b lam P D uY) := by
    unfold forge Dist.Pr
    rw [E_out, Ev.game_last]
    refine ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
      ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))))).trans ?_
    exact (E_run_bind (Unb.rS S b lam P D uY) _ _ _ _).trans
      (E_run_via Frm.note (Unb.rS S b lam P D uY) _ [] _ (Unb.won S b lam P D uY))
  rw [e]
  unfold Unb.adv Unb.nS
  rw [E_ask, Ev.E_note, Unb.ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_map (fun k => ((none : Option (Y ⊕ X)), ((some k, []) : DS Pt Y X))) D _).symm)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, hD, Rat.one_mul])) (E_mono_supp (d := D) fun k hs => ?_)
  rw [E_ask, Ev.E_note, Unb.ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, Unb.ro_appr, E_ask, Ev.E_note, Unb.ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, Unb.ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  simp only [hA.c, if_true, Unb.hash, Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, Unb.ro_hash, E_lazy_none rfl]
  refine E_mono _ fun y₀ => ?_
  have ne : S.enc k.1 (A.t false) A.m ≠ S.enc k.1 (A.t true) A.m := fun c => hA.t (he _ _ _ _ c)
  simp only [Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, Unb.ro_hash, E_lazy_none (by simp [look, ne])]
  refine E_mono _ fun y₁ => ?_
  simp only [Prog.bind, Ev.noted]
  by_cases g : A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1
  · rw [decide_eq_true g]
    exact Unb.sure_combine S b lam P D uY A hX hY hA (fun b => if b then y₁ else y₀) _ (fun b => by cases b <;> rfl)
      (fun b => by cases b <;> simp [look, ne.symm]) g (hk k hs) ⟨_, [], rfl, put_self _ _ _⟩ _
      fun o t h => Unb.won_of S b lam P D uY A hP hA.m h
  · rw [decide_eq_false g]; exact E_nonneg _ w0

end Frm.Con
