import Frm.ConHideSes
import Frm.ConRushInst
import Frm.ConWitWin
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
namespace Weak
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (w : Flaw)
  (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y)
variable {k : PK Pt Y × (Pt → X)} {v : Vw Pt In X Y} {τ : Table HX HY} {s : List (Appr Pt In) × WS Pt In X Y HX HY}

theorem at_firsts (hA : A.Ok P) (hX : S.uX ≠ []) {l : List Nat} (hn : l.Nodup) (h : At A k v τ s) (e : ∀ a ∈ l, v.σ (ses A a) = .idle) :
    Always (nS S w early lam P D uY) (firsts A w l) s fun R t => ∃ v', At A k v' τ t ∧
      (∀ a r L, a ∉ l → Rdy S w A a r L v → Rdy S w A a r L v') ∧
        ∃ n : Nat → X, ∀ a ∈ l, Rdy S w A a (n a) (R a).2 v' ∧ (R a).1 = S.φ (n a) := by
  induction l generalizing v s with
  | nil => exact .ret ⟨v, h, fun _ _ _ _ c => c, fun _ => 0, nofun⟩
  | cons a l ih =>
    have hn := List.nodup_cons.1 hn
    refine (at_first S w early lam P D uY A hA hX h (e a List.mem_cons_self)).bind ?_
    rintro o t ⟨v1, r, h1, f, rd, eo⟩
    refine (ih hn.2 h1 fun b hb => (f.σ _ fun (c : ses A b = ses A a) => hn.1 ((show b = a from congrArg Prod.fst c) ▸ hb)).trans
      (e b (List.mem_cons_of_mem _ hb))).map ?_
    rintro R t ⟨v2, h2, keep, n, h3⟩
    refine ⟨v2, h2, fun b r L hb c => keep b r L (fun x => hb (List.mem_cons_of_mem _ x))
      (c.frame S w A (fun x => hb (x ▸ List.mem_cons_self)) f), put n a r, fun b hb => ?_⟩
    by_cases c : b = a
    · subst c; rw [put_self, put_self]; exact ⟨keep _ _ _ hn.1 rd, eo⟩
    · rw [put_ne _ _ c, put_ne _ _ c]; exact h3 b ((List.mem_cons.1 hb).resolve_left c)

theorem at_seconds (hA : A.Ok P) {l : List Nat} (hn : l.Nodup) (L B ρ) (n : Nat → X) (y : Nat → HY) (h : At A k v τ s)
    (e : ∀ a ∈ l, Rdy S w A a (n a) (L a) v ∧ B a A.h = S.φ (n a) ∧ look τ (S.enc k.1.1 (msum K [A.h, A.c] (B a)) A.m) = some (y a)) :
    Always (nS S w early lam P D uY) (seconds A w L B ρ l) s fun z t => (∃ v', At A k v' τ t) ∧
      z = msum K l fun a => smul (ρ a) (n a + smul (S.chal (y a) * lam [A.h, A.c] A.h) (k.2 A.h)) := by
  induction l generalizing v s with
  | nil => exact .ret ⟨⟨v, h⟩, rfl⟩
  | cons a l ih =>
    have hn := List.nodup_cons.1 hn
    obtain ⟨e1, e2, e3⟩ := e a List.mem_cons_self
    refine (at_second S w early lam P D uY A hA h e1 e2 e3).bind ?_
    rintro _ t ⟨rfl, v1, h1, f⟩
    refine (ih hn.2 h1 fun b hb => ?_).map ?_
    · obtain ⟨f1, f2⟩ := e b (List.mem_cons_of_mem _ hb)
      exact ⟨f1.frame S w A (fun (c : b = a) => hn.1 (c ▸ hb)) f, f2⟩
    · rintro z t ⟨h2, rfl⟩; exact ⟨h2, rfl⟩

theorem at_combine (hX : S.uX ≠ []) (hY : uY ≠ []) (hA : A.Ok P) (y : Bool → HY) (c : Bool → K) (hc : ∀ b, c b = S.chal (y b))
    (hy : ∀ b, look τ (S.enc k.1.1 (A.t b) A.m) = some (y b)) (hi : A.inv (c true - c false) * (c true - c false) = 1)
    (hk : k.1.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c)))
    (h : At A k ⟨fun _ => .idle, [], []⟩ τ s) :
    Always (nS S w early lam P D uY) (combine S A w lam k.1.1 (k.2 A.c) c) s fun o t => o.1 = A.h ∧ o.2.1 = A.m' ∧
      ∃ v τ e, At A k v τ t ∧ look τ (S.enc k.1.1 o.2.2.1 A.m') = some e ∧ S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1.1 := by
  have ne := ne_ch P A hA
  refine (at_firsts S w early lam P D uY A hA hX hA.l h fun _ _ => rfl).bind ?_
  rintro R t ⟨v, h1, -, n, h3⟩
  refine (at_hash S w early lam P D uY A hY h1 _).bind ?_
  rintro _ t ⟨r, hr, rfl, h4⟩
  refine (at_seconds S w early lam P D uY A hA hA.l _ _ _ n
    (fun a => y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a)) h4 fun a ha => ?_).map ?_
  · refine ⟨(h3 a ha).1, (if_pos rfl).trans (h3 a ha).2, (lazy_keep hr).2 _ _ ?_⟩
    have : ∀ u t : Y, msum K [A.h, A.c] (A.images u t) = t := fun u t => by
      show A.images u t A.h + (A.images u t A.c + 0) = t
      simp only [Ros.images, if_pos, if_neg ne]
      rw [madd_zero (K := K), ← Mod.add_assoc (K := K), Mod.add_comm (K := K) u, Mod.add_assoc (K := K), Lss.add_neg, madd_zero (K := K)]
    rw [this]; exact hy _
  · rintro _ t ⟨⟨v', h5⟩, rfl⟩
    refine ⟨rfl, rfl, v', r.2, r.1, h5, (lazy_keep hr).1, ?_⟩
    have e := ksum_digits A.l A.w (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false)) _ c hi
    rw [hA.dig] at e
    have e' : ksum A.l (fun a => A.w a * A.inv (c true - c false) *
        S.chal (y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a))) = S.chal r.1 := by
      simp only [← hc]; rw [e]; grind
    have := combined S A.l (fun a => A.w a * A.inv (c true - c false))
      (fun a => S.chal (y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a)))
      n (k.2 A.h) (k.2 A.c) (lam [A.h, A.c] A.h) (lam [A.h, A.c] A.c)
    rw [e', ← hk] at this
    dsimp only
    rw [this]; exact congrArg (· + _) (msum_congr fun a ha => by rw [(h3 a ha).2])

noncomputable def wins (r : (Pt × In × Y × X) × (List (Appr Pt In) × WS Pt In X Y HX HY)) : Rat :=
  ((Ev.last P true S.vf (r.1, r.2.1)).run (wS S w early lam P D uY) r.2.2).E fun b => ind b.1
theorem wins_of (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hm : A.m' ≠ A.m) {o : Pt × In × Y × X} {t}
    (h : o.1 = A.h ∧ o.2.1 = A.m' ∧ ∃ v τ e, At A k v τ t ∧ look τ (S.enc k.1.1 o.2.2.1 A.m') = some e ∧
      S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1.1) : 1 ≤ wins S w early lam P D uY (o, t) := by
  obtain ⟨i, m, r, z⟩ := o
  obtain ⟨rfl, rfl, v, τ, e, ⟨ps, rfl, -⟩, h1, h2⟩ := h
  have ns : ¬ P.Signed true [(A.h, A.m, none)] A.m' := fun ⟨W, o, g⟩ => by
    obtain ⟨i, a, b⟩ := hP W o
    rcases g i a b with a | a <;> simp [hm] at a
  unfold wins Ev.last
  rw [E_ask, w_key, held_at]
  simp only [Option.map_some, if_neg ns, Sigma.vf, viaHash]
  rw [E_ask, w_hash, E_lazy_some h1, E_ret, decide_eq_true h2]
  exact Rat.le_refl
end Weak

variable {K X Y In HX HY Pt : Type}
open Weak in
/-- **Hiding and binding are both needed.** With either flaw, in four rounds or three, on any dealing whose shares at h and c
recover the key, the ROS adversary forges on an input that no party approved whenever two independent challenges have an
invertible difference. -/
theorem weak_forges [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (w : Flaw) (early : Bool) (lam : List Pt → Pt → K)
    (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y) (hX : S.uX ≠ []) (hA : A.Ok P)
    (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r') (hD : D.mass = 1)
    (hk : ∀ k, D.Supp k → k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) :
    ((unif uY).E fun y₀ => (unif uY).Pr fun y₁ => decide (A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1)) ≤
      forge P true S.vf (weakRounds S w early lam P D uY) (Weak.adv S A w lam) := by
  by_cases hY : uY = []
  · subst hY; exact Rat.le_trans (le_of_eq' (by simp [E_unif])) (E_nonneg _ fun _ => ind_nonneg _)
  have w0 : ∀ r, 0 ≤ wins S w early lam P D uY r := fun r => E_nonneg _ fun _ => ind_nonneg _
  have e : forge P true S.vf (weakRounds S w early lam P D uY) (Weak.adv S A w lam) =
      ((Weak.adv S A w lam).run (Weak.nS S w early lam P D uY) ([], (fun _ => ([], fun _ => .idle), ((none, []), ([], ([], [])))))).E
        (wins S w early lam P D uY) := (forge_run _ _ _ _ _).trans (w_init S w early lam P D uY _)
  rw [e]
  unfold Weak.adv Weak.nS
  rw [E_ask, Ev.E_note, w_deal]
  refine Rat.le_trans ?_ (le_of_eq' ((E_map (fun k => ((none : Option (PK Pt Y ⊕ X)), ((some k, []) : DS Pt (PK Pt Y) X)))
    (withImages S D) _).trans (E_map _ D _)).symm)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, hD, Rat.one_mul])) (E_mono_supp (d := D) fun k hs => ?_)
  rw [E_ask, Ev.E_note, w_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, w_appr, E_ask, Ev.E_note, w_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, w_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  simp only [hA.c, if_true, Weak.hash, Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, w_hash, E_lazy_none rfl]
  refine E_mono _ fun y₀ => ?_
  have ne : S.enc k.1 (A.t false) A.m ≠ S.enc k.1 (A.t true) A.m := fun c => hA.t (he _ _ _ _ c)
  simp only [Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, w_hash, E_lazy_none (by simp [look, ne])]
  refine E_mono _ fun y₁ => ?_
  simp only [Prog.bind, Ev.noted]
  by_cases g : A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1
  · rw [decide_eq_true g]
    exact at_combine S w early lam P D uY A (k := ((k.1, fun i => S.φ (k.2 i)), k.2)) hX hY hA (fun b => if b then y₁ else y₀) _
      (fun b => by cases b <;> rfl) (fun b => by cases b <;> simp [look, ne.symm]) g (hk k hs) ⟨_, rfl, put_self _ _ _⟩ _
      fun o t h => wins_of S w early lam P D uY A hP hA.m h
  · rw [decide_eq_false g]; exact E_nonneg _ w0

/-- Over a field, the forgery succeeds except with the largest probability p of one challenge. -/
theorem weak_forges_field [Field K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (w : Flaw) (early : Bool) (lam : List Pt → Pt → K)
    (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y) {p : Rat} (hX : S.uX ≠ []) (hY : uY ≠ [])
    (hA : A.Ok P) (hi : A.inv = (·⁻¹)) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r') (hp : ∀ c, (unif uY).Pr (fun y => decide (S.chal y = c)) ≤ p)
    (hD : D.mass = 1)
    (hk : ∀ k, D.Supp k → k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) :
    1 - p ≤ forge P true S.vf (weakRounds S w early lam P D uY) (Weak.adv S A w lam) := by
  refine Rat.le_trans ?_ (weak_forges S w early lam P D uY A hX hA hP he hD hk)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, mass_unif hY, Rat.one_mul])) (E_mono (unif uY) (f := fun _ => 1 - p) fun y₀ => ?_)
  have h := hp (S.chal y₀)
  have e : (unif uY).Pr (fun y₁ => decide (A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1)) =
      (unif uY).mass - (unif uY).Pr fun y => decide (S.chal y = S.chal y₀) := by
    unfold Pr mass; rw [← E_sub]
    refine E_congr _ fun y => ?_
    dsimp only
    by_cases c : S.chal y = S.chal y₀
    · rw [decide_eq_true c, _root_.decide_eq_false (p := _ * _ = _) (by rw [hi, c]; grind)]; decide +kernel
    · rw [decide_eq_false c, _root_.decide_eq_true (p := _ * _ = _) (by rw [hi]; grind)]; decide +kernel
  rw [e, mass_unif hY]; grind

end Frm.Con
