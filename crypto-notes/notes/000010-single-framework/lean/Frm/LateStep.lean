import Frm.LateReq
namespace Frm.Late
open Skel Skel.Prog Comp
variable {Pt Pb In Sl X O HX HY A C : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {P P' : Pol Pt} {Z : Par Pt} {B : BoxPar Pt X O} {uY : List HY} {S : Src Pt Pb X A C}
  {w : Wd Pt Pb In Sl X O HX HY S.σ}

theorem name_fst (a : Sl) (m : In) : (Γ.name a m).1 = a := rfl
theorem E_next {e : ESt Pt Pb In Sl X O} {s : S.σ} {τ : Table HX HY} {a m p vs φ} (t : Sl × Option In → List O)
    (hp : pubs e.c (Γ.G a) = some p) (ht : (t (Γ.name a m))[vs.length]? = none) (hτ : At τ (Γ.next a p m vs) (some φ))
    (h : e.ph (Γ.name a m) = some (m, vs) ∨ (e.ph (Γ.name a m) = none ∧ vs = [] ∧ e.Ready Γ P' a m)) (F) :
    ((value Γ t (a, m, vs.length + 1)).run (iad Γ P' B uY S) (e, (s, τ))).E F =
      F ((φ (e.c.val B.x0), put t (Γ.name a m) (t (Γ.name a m) ++ [φ (e.c.val B.x0)])),
        ({ e with ph := put e.ph (Γ.name a m) (some (m, vs ++ [φ (e.c.val B.x0)])) }, (s, τ))) := by
  have opn : ∀ (g : Sl × Option In → Option (In × List O)) G, g (Γ.name a m) = some (m, vs) →
      (iad Γ P' B uY S ({ e with ph := g }, (s, τ)) (.inl (.opn a m))).E G = G (.inl (.val (some (φ (e.c.val B.x0)))),
        ({ e with ph := put g (Γ.name a m) (some (m, vs ++ [φ (e.c.val B.x0)])) }, (s, τ))) := fun g G hg => by
    rw [iad_net]; simp only [exec, hg, hp, E_run_map, low_inR, hτ.run]
  rw [value, ht]; simp only []
  rw [E_ask, iad_net]
  rcases h with h | ⟨h, rfl, rdy⟩
  · simp only [exec, h, reduceCtorEq, false_and, if_false, E_ret, E_ask]
    rw [opn e.ph _ h]; exact E_ret _ _ _ _
  · simp only [exec, h, rdy, and_self, if_true, E_ret, E_ask]
    rw [opn _ _ (put_self _ _ _), put_twice]; exact E_ret _ _ _ _

theorem J.step (hc : B.cor = P.cor) (hc' : P'.cor = P.cor) (hB : BoxPar.Reads B) (hM : Meets Γ P Z) (h : Inv Γ P Z B w) {i a W m p vs φ}
    (has : Has Γ w i a p) (go : Go Γ P P' Z w a m vs) (hτ : At w.2.2.2 (Γ.next a p m vs) (some φ)) :
    J Γ P' Z B uY S w (call (.inl (.opn i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩))) fun _ => Post Γ P Z B w fun _ _ => False :=
  J.opn hc i _ (fun _ _ g => .grew hB h g) fun e s g ci ad all => by
    have ex := g.ext (t := w.1) w.2.2.1 s w.2.2.2
    have h' := (Post.grew (s := s) (N := fun _ _ => True) hB h g).1
    have hp : pubs e.c (Γ.G a) = some p := Run.pubs_mono g.c has.1
    have sub : w.1.log ⊆ (i, (⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩ : Req Pt (Lab Sl In) X O), φ (e.c.val B.x0)) :: w.1.log :=
      fun _ x => List.mem_cons_of_mem _ x
    have own : ∀ m' u, e.ph (Γ.name a m) = some (m', u) → m' = m ∧ vs <+: u := fun m' u x => by
      obtain ⟨n, ps, -⟩ := h'.line _ _ _ x
      obtain rfl : m' = m := h'.uniq hM ps go.1 n.symm
      refine ⟨rfl, go.2.2.elim (fun z => z ▸ List.nil_prefix) fun ⟨u', y, z⟩ => ?_⟩
      rw [← g.ph, x] at y; cases y; exact z
    have fin : ∀ vs' ph', (∀ n, vs' n = ((ph' n).map (·.2)).getD []) →
        (∀ n m' u, e.ph n = some (m', u) → ∃ u', ph' n = some (m', u') ∧ u <+: u') →
        (∃ u, ph' (Γ.name a m) = some (m, u) ∧ u[vs.length]? = some (φ (e.c.val B.x0))) →
        (∀ n m' u, ph' n = some (m', u) → e.ph n = some (m', u) ∨ (n = Γ.name a m ∧ m' = m ∧ u = vs ++ [φ (e.c.val B.x0)] ∧
          (vs = [] ∨ e.ph n = some (m, vs)))) →
        Post Γ P Z B w (fun _ _ => False) (logged w.1 i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩ (φ (e.c.val B.x0)) vs'
          { e with ph := ph' } s w.2.2.2) := fun vs' ph' k1 k2 k3 k4 => by
      refine ⟨⟨k1, fun j r v x => ?_, fun j r x => ?_, fun j r v x z => ?_, fun j r v r' v' rj x x' z z' y => ?_,
        fun j r v a' m' k x y => ?_, fun n m' u x => ?_⟩, ⟨sub, g.c, g.held, fun _ _ x => x, ex.appr, fun n m' u x => ?_⟩,
        g.appr, fun j r v x z => ?_⟩
      · rcases List.mem_cons.1 x with x | x
        · cases x; exact ⟨ci, rfl, ad, all⟩
        · exact h'.log j r v x
      · obtain ⟨V, y, z⟩ := h'.allow j r x
        exact ⟨V, y.imp fun _ q => sub q, z.1, z.2.1, z.2.2.1, fun k b c => (z.2.2.2 k b c).imp fun _ q => sub q⟩
      · rcases List.mem_cons.1 x with x | x
        · cases x; cases z
        · exact h'.echo j r v x z
      · rcases List.mem_cons.1 x with x | x
        · cases x; cases z
        · rcases List.mem_cons.1 x' with x' | x'
          · cases x'; cases z'
          · exact h'.one j r v r' v' rj x x' z z' y
      · rcases List.mem_cons.1 x with x | x
        · cases x; cases y; exact k3
        · obtain ⟨u, b, c⟩ := h'.step j r v a' m' k x y
          obtain ⟨u', b', ⟨z, rfl⟩⟩ := k2 _ _ _ b
          exact ⟨_, b', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 c).1]; exact c⟩
      · rcases k4 n m' u x with y | ⟨rfl, rfl, rfl, y⟩
        · obtain ⟨b, c, d⟩ := h'.line n m' u y; exact ⟨b, c.mono sub, d⟩
        · refine ⟨rfl, go.1.mono sub, p, hp, fun k v z => ?_⟩
          by_cases c : k < vs.length
          · rw [List.getElem?_append_left c] at z
            rcases y with rfl | y
            · cases c
            · obtain ⟨-, -, p', b, d⟩ := h'.line _ _ _ y
              obtain rfl : p' = p := Option.some.inj (b.symm.trans hp)
              rw [List.take_append_of_le_length (Nat.le_of_lt c)]; exact d k v z
          · obtain rfl : k = vs.length := by
              have := (List.getElem?_eq_some_iff.1 z).1; simp at this; omega
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at z
            exact ⟨φ, by rw [List.take_left']; exact hτ; rfl, ad, z.symm⟩
      · exact k2 n m' u (by rw [g.ph]; exact x)
      · rcases List.mem_cons.1 x with x | x
        · cases x; cases z
        · exact .inl x
    have hv := h'.vs (Γ.name a m)
    cases hk : (w.1.vs (Γ.name a m))[vs.length]? with
    | some v =>
      cases hx : e.ph (Γ.name a m) with
      | none => simp only [hx, Option.map_none, Option.getD_none] at hv; rw [hv] at hk; cases hk
      | some x =>
        obtain ⟨m', u⟩ := x
        obtain ⟨rfl, z, rfl⟩ := own m' u hx
        simp only [hx, Option.map_some, Option.getD_some] at hv
        obtain ⟨-, -, p', b, d⟩ := h'.line _ _ _ hx
        obtain rfl : p' = p := Option.some.inj (b.symm.trans hp)
        obtain ⟨φ', x1, -, rfl⟩ := d _ v (hv ▸ hk)
        rw [List.take_left'  rfl] at x1
        obtain rfl : φ' = φ := Option.some.inj (x1.uniq hτ)
        refine ⟨w.1.vs, e, rfl, fin w.1.vs e.ph h'.vs (fun n m u x => ⟨u, x, List.prefix_refl _⟩) ⟨_, hx, hv ▸ hk⟩
          fun _ _ _ x => .inl x, fun F => ?_⟩
        rw [value, hk]; exact E_ret _ _ _ _
    | none =>
      have cur : e.ph (Γ.name a m) = some (m, vs) ∨ (e.ph (Γ.name a m) = none ∧ vs = [] ∧ e.Ready Γ P' a m) := by
        cases hx : e.ph (Γ.name a m) with
        | none =>
          obtain ⟨H, hH⟩ := has.2.2
          refine .inr ⟨rfl, go.2.2.elim id fun ⟨u, y, _⟩ => ?_, p, H, hp, hH, signed_mono ex.appr go.2.1, i, hc' ▸ ci,
            fun g' x => g.held (has.2.1 g' x)⟩
          rw [← g.ph, hx] at y; cases y
        | some x =>
          obtain ⟨m', u⟩ := x
          obtain ⟨rfl, z, rfl⟩ := own m' u hx
          simp only [hx, Option.map_some, Option.getD_some] at hv
          rw [hv, List.getElem?_eq_none_iff] at hk
          obtain rfl : z = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hk; omega)
          exact .inl (by rw [List.append_nil])
      have tv : w.1.vs (Γ.name a m) = vs := by
        rcases cur with y | ⟨y, z, -⟩
        · simpa only [y, Option.map_some, Option.getD_some] using hv
        · simpa only [y, z, Option.map_none, Option.getD_none] using hv
      refine ⟨_, { e with ph := put e.ph (Γ.name a m) (some (m, vs ++ [φ (e.c.val B.x0)])) }, rfl,
        fin _ _ (fun n => ?_) (fun n m' u x => ?_) ⟨_, put_self _ _ _, by simp⟩ fun n m' u x => ?_, E_next _ hp hk hτ cur⟩
      · by_cases c : n = Γ.name a m
        · subst c; rw [put_self, put_self, tv]; rfl
        · rw [put_ne _ _ c, put_ne _ _ c]; exact h'.vs n
      · by_cases c : n = Γ.name a m
        · subst c
          rcases cur with y | ⟨y, -⟩
          · rw [y] at x; cases x; exact ⟨_, put_self _ _ _, List.prefix_append _ _⟩
          · rw [y] at x; cases x
        · exact ⟨u, (put_ne _ _ c).trans x, List.prefix_refl _⟩
      · by_cases c : n = Γ.name a m
        · subst c; rw [put_self] at x; cases x
          exact .inr ⟨rfl, rfl, rfl, cur.elim .inr fun y => .inl y.2.1⟩
        · rw [put_ne _ _ c] at x; exact .inl x

end Frm.Late
