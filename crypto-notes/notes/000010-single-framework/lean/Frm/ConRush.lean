import Frm.ConRushStep
import Frm.ConRevAlg
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
  (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) (A : Ros Pt In K Y)

def St (k : Y × (Pt → X)) (σ : LSt Pt In X (Pt → Y)) (τ : Table HX HY) (s : List (Appr Pt In) × RoS Pt In X Y HX HY) : Prop :=
  ∃ ps log, s = ([(A.h, A.m, none)], (ps, ((some k, [A.h]), (log, τ)))) ∧ ps A.h = ([(A.h, A.m, none)], σ)
variable {k : Y × (Pt → X)} {σ : LSt Pt In X (Pt → Y)} {τ : Table HX HY} {s}
omit [CommRing K] [Mod K X] [Mod K Y] in
theorem held_h : held ((some k, [A.h]) : DS Pt Y X) A.h = some (k.1, k.2 A.h) := if_pos List.mem_cons_self

theorem sure_hash (hY : uY ≠ []) (h : St A k σ τ s) (x) : Always (nS S lam P D uY) (Ros.hash S x) s fun e t =>
    ∃ r, (lazy uY τ x).Supp r ∧ e = S.chal r.1 ∧ St A k σ r.2 t := fun G hG => by
  obtain ⟨ps, log, rfl, h⟩ := h
  unfold Ros.hash nS
  rw [E_ask, Ev.E_note, ro_hash]
  refine one_le ?_ fun r hr => ?_
  · unfold lazy; split
    · exact mass_pure _
    · exact (Unif.map_mass _ _).trans (mass_unif hY)
  · dsimp only; rw [E_ret]; exact hG _ _ ⟨r, hr, rfl, ps, log, rfl, h⟩

theorem sure_draws (hX : S.uX ≠ []) (hh : P.cor A.h = false) {l : List Nat} (hn : l.Nodup) (h : St A k σ τ s)
    (e : ∀ a ∈ l, σ.slot a = none) : Always (nS S lam P D uY) (A.draws l) s fun R t =>
      ∃ σ', St A k σ' τ t ∧ σ'.run = σ.run ∧ (∀ a, a ∉ l → σ'.slot a = σ.slot a) ∧
        ∃ n : Nat → X, ∀ a ∈ l, σ'.slot a = some (n a) ∧ R a = S.φ (n a) := by
  induction l generalizing σ s with
  | nil => exact .ret ⟨σ, h, rfl, fun _ _ => rfl, fun _ => 0, nofun⟩
  | cons a l ih =>
    obtain ⟨ps, log, rfl, h⟩ := h
    have hn := List.nodup_cons.1 hn
    intro G hG
    unfold Ros.draws
    rw [E_ask, nS, Ev.E_note, ro_act S lam P D uY ps _ log τ hh (held_h A), h, a_draw _ _ _ _ _ _ _ _ _ _ _ _ (e a List.mem_cons_self)]
    refine one_le (mass_unif hX) fun n _ => ?_
    refine (ih hn.2 (σ := { σ with slot := put σ.slot a (some n) }) ⟨_, log, rfl, put_self _ _ _⟩ fun b hb => ?_).map ?_ G hG
    · exact (put_ne _ _ fun (c : b = a) => hn.1 (c ▸ hb)).trans (e b (List.mem_cons_of_mem _ hb))
    · rintro R t ⟨σ', h1, h2, h3, n', h4⟩
      refine ⟨σ', h1, h2, fun b hb => (h3 b fun c => hb (List.mem_cons_of_mem _ c)).trans
        (put_ne _ _ fun (c : b = a) => hb (c ▸ List.mem_cons_self)), put n' a n, fun b hb => ?_⟩
      by_cases c : b = a
      · subst c; rw [put_self, put_self, h3 b hn.1]; exact ⟨put_self _ _ _, rfl⟩
      · rw [put_ne _ _ c, put_ne _ _ c]; exact h4 b ((List.mem_cons.1 hb).resolve_left c)

theorem sure_answers (hh : P.cor A.h = false) (hc : P.cor A.c = true) (ok : P.ok [A.h, A.c]) {l : List Nat} (hn : l.Nodup)
    (B ρ) (n : Nat → X) (y : Nat → HY) (h : St A k σ τ s)
    (e : ∀ a ∈ l, σ.slot a = some (n a) ∧ σ.run a = none ∧ B a A.h = S.φ (n a) ∧
      look τ (S.enc k.1 (msum K [A.h, A.c] (B a)) A.m) = some (y a)) :
    Always (nS S lam P D uY) (A.answers B ρ l) s fun z t => (∃ σ', St A k σ' τ t) ∧
      z = msum K l fun a => smul (ρ a) (n a + smul (S.chal (y a) * lam [A.h, A.c] A.h) (k.2 A.h)) := by
  induction l generalizing σ s with
  | nil => exact .ret ⟨⟨σ, h⟩, rfl⟩
  | cons a l ih =>
    obtain ⟨ps, log, rfl, h⟩ := h
    have hn := List.nodup_cons.1 hn
    obtain ⟨e1, e2, e3, e4⟩ := e a List.mem_cons_self
    intro G hG
    unfold Ros.answers
    rw [E_ask, nS, Ev.E_note, ro_act S lam P D uY ps _ log τ hh (held_h A), h,
      a_begin _ _ _ _ _ _ _ _ _ _ _ _ _ e1 e2 ⟨ok, List.mem_cons_self, .inl List.mem_cons_self⟩]
    dsimp only [Ev.noted]
    rw [E_ask, Ev.E_note, ro_act S lam P D uY _ _ _ τ hh (held_h A), put_self,
      a_reply S lam P uY _ τ _ _ _ _ { σ with run := put σ.run a (some ([A.h, A.c], A.m, [B a])) } a e1 (put_self _ _ _)
        (fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · exact .inr List.mem_cons_self
          · rw [List.mem_singleton.1 hj]; exact .inl hc) e3 e4]
    refine (ih hn.2 ⟨_, _, rfl, put_self _ _ _⟩ fun b hb => ?_).map ?_ G hG
    · have c : b ≠ a := fun c => hn.1 (c ▸ hb)
      obtain ⟨f1, f2, f3⟩ := e b (List.mem_cons_of_mem _ hb)
      exact ⟨f1, (put_ne _ _ c).trans ((put_ne _ _ c).trans f2), f3⟩
    · rintro z t ⟨h1, rfl⟩; exact ⟨h1, rfl⟩

theorem ksum_digits (l : List Nat) (w : Nat → K) (d : Nat → Bool) (δ : K) (c : Bool → K) (h : δ * (c true - c false) = 1) :
    ksum l (fun a => w a * δ * c (d a)) = ksum l (fun a => w a * δ * c false) + ksum l fun a => if d a then w a else 0 := by
  induction l with
  | nil => simp only [ksum, List.foldr_nil]; grind
  | cons a l ih => simp only [ksum, List.foldr_cons] at ih ⊢; rw [ih]; cases d a <;> simp <;> grind
theorem combined (l : List Nat) (ρ c : Nat → K) (n : Nat → X) (u v : X) (a b : K) :
    S.φ ((msum K l fun j => smul (ρ j) (n j + smul (c j * a) u)) + smul (ksum l (fun j => ρ j * c j) * b) v) =
      (msum K l fun j => smul (ρ j) (S.φ (n j))) + smul (ksum l fun j => ρ j * c j) (S.φ (smul a u + smul b v)) := by
  have sm : ∀ (r : K) x, S.φ (smul r x) = smul r (S.φ x) := fun r x => by
    have := S.lin 0 x r; rwa [Mod.zero_add (K := K), Sig.phi_zero, Mod.zero_add (K := K)] at this
  rw [msum_congr (g := fun j => smul (ρ j) (n j) + smul (ρ j * c j) (smul a u)) fun j _ => by
      rw [Mod.smul_add, Mod.mul_smul (c j), Mod.mul_smul (ρ j)],
    msum_add, ← ksum_smul, Mod.mul_smul, Mod.add_assoc (K := K), ← Mod.smul_add, S.lin, ← phi_msum]
  exact congrArg (· + _) (msum_congr fun j _ => sm _ _)

/-- What the attack needs of its parameters. -/
structure Ros.Ok (A : Ros Pt In K Y) (P : Pol Pt) : Prop where
  h : P.cor A.h = false
  c : P.cor A.c = true
  ok : P.ok [A.h, A.c]
  m : A.m' ≠ A.m
  t : A.t false ≠ A.t true
  l : A.l.Nodup
  dig : ∀ e, ksum A.l (fun a => if A.dig e a then A.w a else 0) = e

theorem sure_combine (hX : S.uX ≠ []) (hY : uY ≠ []) (hA : A.Ok P) (y : Bool → HY) (c : Bool → K) (hc : ∀ b, c b = S.chal (y b))
    (hy : ∀ b, look τ (S.enc k.1 (A.t b) A.m) = some (y b)) (hi : A.inv (c true - c false) * (c true - c false) = 1)
    (hk : k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) (h : St A k {} τ s) :
    Always (nS S lam P D uY) (A.combine S lam k.1 (k.2 A.c) c) s fun o t => o.1 = A.h ∧ o.2.1 = A.m' ∧ ∃ σ τ e, St A k σ τ t ∧
      look τ (S.enc k.1 o.2.2.1 A.m') = some e ∧ S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1 := by
  have ne : A.c ≠ A.h := fun e => by have := hA.h; rw [← e, hA.c] at this; cases this
  refine (sure_draws S lam P D uY A hX hA.h hA.l h fun _ _ => rfl).bind ?_
  rintro R t ⟨σ, h1, h2, -, n, h3⟩
  refine (sure_hash S lam P D uY A hY h1 _).bind ?_
  rintro _ t ⟨r, hr, rfl, h4⟩
  refine (sure_answers S lam P D uY A hA.h hA.c hA.ok hA.l _ _ n
    (fun a => y (A.dig (S.chal r.1 - ksum A.l fun a => A.w a * A.inv (c true - c false) * c false) a)) h4 fun a ha => ?_).map ?_
  · refine ⟨(h3 a ha).1, congrFun h2 a, (if_pos rfl).trans (h3 a ha).2, (lazy_keep hr).2 _ _ ?_⟩
    have : ∀ u t : Y, msum K [A.h, A.c] (A.images u t) = t := fun u t => by
      show A.images u t A.h + (A.images u t A.c + 0) = t
      simp only [Ros.images, if_pos, if_neg ne]
      rw [madd_zero (K := K), ← Mod.add_assoc (K := K), Mod.add_comm (K := K) u, Mod.add_assoc (K := K), Lss.add_neg, madd_zero (K := K)]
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
      n (k.2 A.h) (k.2 A.c) (lam [A.h, A.c] A.h) (lam [A.h, A.c] A.c)
    rw [e', ← hk] at this
    dsimp only
    rw [this]; exact congrArg (· + _) (msum_congr fun a ha => by rw [(h3 a ha).2])

noncomputable def rushWon (r : (Pt × In × Y × X) × (List (Appr Pt In) × RoS Pt In X Y HX HY)) : Rat :=
  ((Ev.last P true (fun y => S.vf (Pt := Pt) (.key y)) (r.1, r.2.1)).run (rushS S lam P D uY) r.2.2).E fun b => ind (id b.1)
theorem won_of (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false) (hm : A.m' ≠ A.m) {o : Pt × In × Y × X} {t}
    (h : o.1 = A.h ∧ o.2.1 = A.m' ∧ ∃ σ τ e, St A k σ τ t ∧ look τ (S.enc k.1 o.2.2.1 A.m') = some e ∧
      S.φ o.2.2.2 = o.2.2.1 + smul (S.chal e) k.1) : 1 ≤ rushWon S lam P D uY (o, t) := by
  obtain ⟨i, m, r, z⟩ := o
  obtain ⟨rfl, rfl, σ, τ, e, ⟨ps, log, rfl, -⟩, h1, h2⟩ := h
  have ns : ¬ P.Signed true [(A.h, A.m, none)] A.m' := fun ⟨W, o, g⟩ => by
    obtain ⟨i, a, b⟩ := hP W o
    rcases g i a b with a | a <;> simp [hm] at a
  unfold rushWon Ev.last
  rw [E_ask, ro_key, held_h]
  simp only [Option.map_some, if_neg ns, Sigma.vf, viaHash]
  rw [E_ask, ro_hash, E_lazy_some h1, E_ret, decide_eq_true h2]
  exact Rat.le_refl

/-- **Commitments are needed.** Without them, on any dealing whose shares at h and c recover the key, the ROS adversary forges on
an input that no party approved whenever two independent challenges have an invertible difference. -/
theorem rush_forges (hX : S.uX ≠ []) (hA : A.Ok P) (hP : ∀ W, P.ok W → ∃ i ∈ W, P.cor i = false)
    (he : ∀ y r r' m, S.enc y r m = S.enc y r' m → r = r') (hD : D.mass = 1)
    (hk : ∀ k, D.Supp k → k.1 = S.φ (smul (lam [A.h, A.c] A.h) (k.2 A.h) + smul (lam [A.h, A.c] A.c) (k.2 A.c))) :
    ((unif uY).E fun y₀ => (unif uY).Pr fun y₁ => decide (A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1)) ≤
      forge P true (fun y => S.vf (Pt := Pt) (.key y)) (real (oneNonce S lam) P D uY) (A.adv S lam) := by
  by_cases hY : uY = []
  · subst hY; exact Rat.le_trans (le_of_eq' (by simp [E_unif])) (E_nonneg _ fun _ => ind_nonneg _)
  have w0 : ∀ r, 0 ≤ rushWon S lam P D uY r := fun r => E_nonneg _ fun _ => ind_nonneg _
  have e : forge P true (fun y => S.vf (Pt := Pt) (.key y)) (real (oneNonce S lam) P D uY) (A.adv S lam) =
      ((A.adv S lam).run (nS S lam P D uY) ([], (fun _ => ([], {}), ((none, []), ([], []))))).E (rushWon S lam P D uY) := by
    unfold forge Pr
    rw [E_out, Ev.game_last]
    refine ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_pure _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans
      ((E_pure _ _).trans ((E_map _ _ _).trans (E_pure _ _)))))))).trans ?_
    exact (E_run_bind (rushS S lam P D uY) _ _ _ _).trans (E_run_via Frm.note (rushS S lam P D uY) _ [] _ (rushWon S lam P D uY))
  rw [e]
  unfold Ros.adv nS
  rw [E_ask, Ev.E_note, ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_map (fun k => ((none : Option (Y ⊕ X)), ((some k, []) : DS Pt Y X))) D _).symm)
  refine Rat.le_trans (le_of_eq' (by rw [E_const, hD, Rat.one_mul])) (E_mono_supp (d := D) fun k hs => ?_)
  rw [E_ask, Ev.E_note, ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, ro_appr, E_ask, Ev.E_note, ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  rw [E_ask, Ev.E_note, ro_deal]
  refine Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
  simp only [hA.c, if_true, Ros.hash, Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, ro_hash, E_lazy_none rfl]
  refine E_mono _ fun y₀ => ?_
  have ne : S.enc k.1 (A.t false) A.m ≠ S.enc k.1 (A.t true) A.m := fun c => hA.t (he _ _ _ _ c)
  simp only [Prog.bind, Ev.noted]
  rw [E_ask, Ev.E_note, ro_hash, E_lazy_none (by simp [look, ne])]
  refine E_mono _ fun y₁ => ?_
  simp only [Prog.bind, Ev.noted]
  by_cases g : A.inv (S.chal y₁ - S.chal y₀) * (S.chal y₁ - S.chal y₀) = 1
  · rw [decide_eq_true g]
    exact sure_combine S lam P D uY A hX hY hA (fun b => if b then y₁ else y₀) _ (fun b => by cases b <;> rfl)
      (fun b => by cases b <;> simp [look, ne.symm]) g (hk k hs) ⟨_, [], rfl, put_self _ _ _⟩ _
      fun o t h => won_of S lam P D uY A hP hA.m h
  · rw [decide_eq_false g]; exact E_nonneg _ w0

end Frm.Con
