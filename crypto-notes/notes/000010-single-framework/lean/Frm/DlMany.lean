import Frm.DlGen
namespace Frm.Dl
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb X A C σ : Type} [CommRing K] [Mod K X]
variable {ini : Dist σ} {hon : Step σ (Pt × Nat) (Option (Pb × X))} {adv : Step σ A C}

/-- Coins by committee. -/
abbrev Coins (X : Type) := Nat → Nat → X
/-- The rows of i in the plain sharing of x for its committee. It reads the matrix only. -/
noncomputable def plainN (S : Par Pt R K) (x : X) (ρ : Coins X) (i : Pt) : R → X :=
  fun k => if k ∈ S.rows i then S.row (S.com i) x (ρ (S.com i)) k else 0
noncomputable def nH (S : Par Pt R K) (hon : Step σ (Pt × Nat) (Option (Pb × X))) :
    Step (σ × (Nat → Option (Coins X))) (Pt × Nat) (Option (Pb × (R → X))) :=
  fun t q => (hon t.1 q).map fun r => (r.1.map fun z => (z.1, plainN S z.2 ((t.2 q.2).getD fun _ _ => 0) q.1), (r.2, t.2))
noncomputable def nA (S : Par Pt R K) (cor : Pt → Bool) (U : Dist (Coins X)) (Z : Born ini hon adv) :
    Step (σ × (Nat → Option (Coins X))) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)
  | t, .inl (g, j) => .pure (.inl (if cor j then (t.2 g).bind fun ρ => (Z.val t.1 g).map fun x => plainN S x ρ j else none), t)
  | t, .inr a => (adv t.1 a).bind fun r => match Z.born a r.1 with
    | some g => if t.2 g = none then U.map fun ρ => (.inr r.1, (r.2, put t.2 g (some ρ))) else .pure (.inr r.1, (r.2, t.2))
    | none => .pure (.inr r.1, (r.2, t.2))
/-- **The dealer for several committees**: it shares a record in each committee, with fresh coins, when the record is created.
Only the view of a corrupt party reads cor. -/
noncomputable def dealerN (S : Par Pt R K) (cor : Pt → Bool) (U : Dist (Coins X)) (Z : Born ini hon adv) :
    Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) :=
  ⟨σ × (Nat → Option (Coins X)), ini.map fun s => (s, fun _ => none), nH S hon, nA S cor U Z⟩
def setAll (g : Nat) (ρ : Coins X) : Nat → Prog (DN Pt X ⊕ A) (Option (R → X) ⊕ C) Unit
  | 0 => .ret ()
  | c + 1 => .ask (.inl (.set g c (ρ c))) fun _ => setAll g ρ c
noncomputable def nS (R : Type) (cor : Pt → Bool) (m : Nat) (U : Dist (Coins X)) (born : A → C → Option Nat) (l : List Nat) :
    (Nat × Pt) ⊕ A → Prog (DN Pt X ⊕ A) (Option (R → X) ⊕ C) ((Option (R → X) ⊕ C) × List Nat)
  | .inl (g, j) => if cor j = true ∧ g ∈ l then .ask (.inl (.peek g j)) fun a => .ret (a, l) else .ret (.inl none, l)
  | .inr a => .ask (.inr a) fun c => match c with
    | .inr c => (match born a c with
      | some g => if g ∈ l then .ret (.inr c, l) else .coin U fun ρ => (setAll g ρ m).map fun _ => (.inr c, g :: l)
      | none => .ret (.inr c, l))
    | _ => Prog.fail
/-- The simulator draws a sharing of 0 for each of m committees when a record is created. -/
noncomputable def simN (R : Type) (cor : Pt → Bool) (m : Nat) (U : Dist (Coins X)) (born : A → C → Option Nat) :
    Simu ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C) (DN Pt X ⊕ A) (Option (R → X) ⊕ C) := ⟨List Nat, [], nS R cor m U born⟩
/-- Independent coins for the committees below m, uniform on the list u. -/
noncomputable def coinsN (S : Par Pt R K) (u : List X) (m : Nat) : Dist (Coins X) :=
  prodF (fun c => coins K (unif u) (S.dim c)) (fun _ _ => 0) (List.range m)

noncomputable def shiftN (S : Par Pt R K) (m : Nat) (x : X) (ρ : Coins X) : Coins X := fun c =>
  if c < m then shift K (S.dim c) (fun j => Mod.smul (S.κ c j) x) (ρ c) else ρ c
theorem coinsN_shift (S : Par Pt R K) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (m : Nat) (x : X) (G : Coins X → Rat) :
    (coinsN S u m).E G = (coinsN S u m).E fun ρ => G (shiftN S m x ρ) :=
  (Comp.Ad.prodF_shift _ _ _ List.nodup_range (fun c ρ => if c < m then shift K (S.dim c) (fun j => Mod.smul (S.κ c j) x) ρ else ρ)
    (fun c hc G => by simp only [List.mem_range.1 hc, if_true]; exact (coins_exact hn hm _ _ G).symm)
    (fun c hc => if_neg fun h => hc (List.mem_range.2 h)) G).symm
def AgreeN (S : Par Pt R K) (m : Nat) (x : X) (ρ : Coins X) (v : Vis X) (g : Nat) : Prop :=
  ∀ c, c < m → ∃ ρ', v (g, c) = some ρ' ∧ ∀ k, S.row c x (ρ c) k = S.row c 0 ρ' k + Mod.smul (S.ell c k) x
structure RelN (S : Par Pt R K) (m : Nat) (Z : Born ini hon adv) (s : σ) (co : Nat → Option (Coins X)) (l : List Nat) (c : Cache Pb X)
    (v : Vis X) : Prop where
  cache : ∀ g z, c g = some z → Z.entry s g = some z
  unset : ∀ g, g ∉ l → co g = none ∧ ∀ k, v (g, k) = none
  set : ∀ g ∈ l, ∃ x ρ, Z.val s g = some x ∧ co g = some ρ ∧ AgreeN S m x ρ v g
  live : ∀ g, Z.Live s g → g ∈ l
  ok : Z.Ok s
variable {S : Par Pt R K} {cor : Pt → Bool} {U : Dist (Coins X)} {Z : Born ini hon adv} {x0 : X} {m : Nat}
theorem E_setAll (g : Nat) (ρ : Coins X) (c : Cache Pb X) (s : σ) (n : Nat) : ∀ (v : Vis X), (∀ k, k < n → v (g, k) = none) → ∀ G,
    ((setAll g ρ n).run (onAdv (dlN Pb S cor x0) hon adv) ((c, v), s)).E G =
      G ((), (c, fun y => if y.1 = g ∧ y.2 < n then some (ρ y.2) else v y), s) := by
  induction n with
  | zero => intro v _ G; simp only [setAll, Prog.run, E_pure, Nat.not_lt_zero, and_false, if_false]
  | succ n ih =>
    intro v h G
    simp only [setAll, Prog.run, E_bind, onAdv, wrap, dlN_set, h n (Nat.lt_succ_self n), if_true, E_map, E_pure]
    rw [← show onAdv (dlN Pb S cor x0) hon adv = _ from rfl]
    refine (ih _ (fun k hk => (put_ne _ _ fun e => Nat.ne_of_lt hk (congrArg Prod.snd e)).trans (h k (by omega))) G).trans ?_
    refine congrArg (fun v => G ((), (c, v), s)) (funext fun ⟨a, b⟩ => ?_)
    by_cases e : (a, b) = (g, n)
    · cases e; simp [put_self]
    · rw [put_ne _ _ e]
      by_cases x : a = g
      · subst x
        have : b ≠ n := fun y => e (y ▸ rfl)
        simp only [true_and, show b < n + 1 ↔ b < n by omega]
      · simp only [x, false_and, if_false]
theorem AgreeN.use {x : X} {ρ v g} (h : AgreeN S m x ρ v g) {i : Pt} (hc : S.com i < m) :
    Vis.fix K v (g, S.com i) = v ∧ S.share (Vis.at K v (g, S.com i)) x i = plainN S x ρ i := by
  obtain ⟨ρ', e, a⟩ := h _ hc
  refine ⟨by unfold Vis.fix Vis.at; rw [e, Option.getD_some, ← e, put_id], funext fun k => ?_⟩
  unfold plainN Par.share Vis.at; rw [e, a k]; rfl

theorem many_hon (hc : ∀ i, S.com i < m) {s co l c v} (h : RelN S m Z s co l c v) (i : Pt) (g : Nat) (f f')
    (hf : ∀ a c', RelN S m Z s co l c' v → f (a, (s, co)) ≤ f' (a, (l, (c', v), s))) :
    (nH S hon (s, co) (i, g)).E f ≤ ((wrap (Lss.dlH S cor x0) hon ((c, v), s) (i, g)).map fun r => (r.1, (l, r.2))).E f' := by
  obtain ⟨o, e, ho⟩ := Z.read s i g h.ok
  simp only [nH, wrap, dH_eq, read1, E_map, E_run_map, Prog.run, E_bind, e, E_pure]
  cases o with
  | none => simp only [Option.map_none, Prog.run, E_pure]; exact hf _ _ h
  | some z =>
    obtain ⟨ez, lv⟩ := ho z rfl
    obtain ⟨x, ρ, e1, e2, e4⟩ := h.set g (h.live g lv)
    obtain rfl : z.2 = x := Option.some.inj ((Z.link s g z ez).symm.trans e1)
    generalize z = y at *
    have k : c.keep g y g = some y := by
      by_cases x : (c g).isSome
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 x
        rw [keep_ext c g y g x, hw]; exact ((h.cache g w hw).symm.trans ez)
      · exact keep_new y x
    have b : (c.keep g y).val x0 g = y.2 := by unfold Cache.val; rw [k]; rfl
    simp only [Prog.run, E_pure, k, Option.map_some, b, e4.use (hc i), e2, Option.getD_some]
    refine hf _ _ ⟨fun g' w e => ?_, h.unset, h.set, h.live, h.ok⟩
    by_cases x : g' = g
    · subst x; rw [k] at e; exact ez.trans e
    · exact h.cache g' w ((keep_ne c y x).symm.trans e)

theorem many_adv (hc : ∀ i, S.com i < m) (hS : S.Hides cor) (hU : ∀ x G, U.E G = U.E fun ρ => G (shiftN S m x ρ)) {s co l c v}
    (h : RelN S m Z s co l c v) (q) (f f')
    (hf : ∀ a s' co' l' v', RelN S m Z s' co' l' c v' → f (a, (s', co')) ≤ f' (a, (l', (c, v'), s'))) :
    (nA S cor U Z (s, co) q).E f ≤ (wrap (nS R cor m U Z.born) (onAdv (dlN Pb S cor x0) hon adv) (l, (c, v), s) q).E f' := by
  rcases q with ⟨g, j⟩ | a
  · by_cases x : cor j = true ∧ g ∈ l
    · obtain ⟨z, ρ, e1, e2, e4⟩ := h.set _ x.2
      have u := e4.use (hc j)
      simp only [nA, nS, wrap, onAdv, dlN_peek, x, and_self, if_true, E_map, Prog.run, E_bind, E_pure, e1, e2, Option.bind_some,
        Option.map_some, u.1, ← u.2, hS.peek x.1]
      exact hf _ _ _ _ _ h
    · have y : (if cor j = true then (co g).bind fun ρ => (Z.val s g).map fun x => plainN S x ρ j else none) = none := by
        split
        · rename_i hj; rw [(h.unset g fun m => x ⟨hj, m⟩).1]; rfl
        · rfl
      simp only [nA, nS, wrap, x, if_false, E_map, Prog.run, E_pure, y]; exact hf _ _ _ _ _ h
  · rw [E_wrap]
    simp only [nA, nS, E_ask, E_bind]
    refine Rat.le_trans (E_mono_supp fun r hr => ?_) (le_of_eq' (E_map _ _ _).symm)
    have mv : (∀ g, Z.born a r.1 = some g → g ∈ l) → RelN S m Z r.2 co l c v := fun k =>
      ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), h.unset, fun g m => by
        obtain ⟨z, ρ, e1, e2⟩ := h.set g m; exact ⟨z, ρ, Z.stay s a r g z hr e1, e2⟩,
        fun g x => (Z.live s a r g hr x).elim (h.live g) (k g), Z.okS s a r hr h.ok⟩
    dsimp only
    cases e : Z.born a r.1 with
    | none => simp only [Prog.run, E_pure]; exact hf _ _ _ _ _ (mv fun g x => by rw [e] at x; cases x)
    | some g =>
      by_cases mem : g ∈ l
      · obtain ⟨_, _, _, e2, _⟩ := h.set g mem
        simp only [e2, mem, if_true, reduceCtorEq, if_false, Prog.run, E_pure, E_map]
        exact hf _ _ _ _ _ (mv fun g' x => by rw [e] at x; cases x; exact mem)
      · have u := h.unset g mem
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 (Z.fixed s a r g hr e)
        simp only [u.1, mem, if_true, if_false, E_coin, E_map, E_run_map, E_setAll g _ c r.2 m v fun k _ => u.2 k]
        rw [hU z]
        refine E_mono _ fun ρ => hf _ _ _ _ _
          ⟨fun g z e => Z.keep s a r g z hr (h.cache g z e), fun g' k => ?_, fun g' k => ?_, fun g' x => ?_, Z.okS s a r hr h.ok⟩
        · have ne : g' ≠ g := fun e => k (e ▸ List.mem_cons_self ..)
          have := h.unset g' fun x => k (List.mem_cons_of_mem _ x)
          exact ⟨(put_ne _ _ ne).trans this.1, fun b => (if_neg fun y => ne y.1).trans (this.2 b)⟩
        · by_cases x : g' = g
          · subst x
            refine ⟨z, _, ez, put_self .., fun b hb => ⟨ρ b, if_pos ⟨rfl, hb⟩, fun k => ?_⟩⟩
            rw [row_ell, shiftN, if_pos hb]
            exact congrArg _ (msum_congr fun j hj => by unfold shift; rw [if_pos (List.mem_range.1 hj)])
          · obtain ⟨y, p, e1, e2, e4⟩ := h.set g' ((List.mem_cons.1 k).resolve_left x)
            exact ⟨y, p, Z.stay s a r g' y hr e1, (put_ne _ _ x).trans e2, fun b hb =>
              let ⟨p', e5, e6⟩ := e4 b hb; ⟨p', (if_neg fun w => x w.1).trans e5, e6⟩⟩
        · exact (Z.live s a r g' hr x).elim (fun w => List.mem_cons_of_mem _ (h.live g' w)) fun w => by
            rw [e] at w; cases w; exact List.mem_cons_self ..

/-- **A dealer of uniform sharings among m committees realizes the dealing**, for values in a finite module listed by u. -/
theorem dealerN_realizes (Y : Src Pt Pb X A C) (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i < m) (hS : S.Hides cor)
    {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    Realizes 0 (dealerN S cor (coinsN S u m) Z) (simN R cor m (coinsN S u m) Z.born) ((deal S cor x0).on Y) := by
  refine Le.of_sim (R := dealerN S cor (coinsN S u m) Z) (R' := (simN R cor m (coinsN S u m) Z.born).on ((deal S cor x0).on Y))
    (fun t u => t.1 = u.2.2 ∧ RelN S m Z t.1 t.2 u.1 u.2.1.1 u.2.1.2) (fun f f' hf _ => ?_) (fun t u q h f f' hf _ => ?_)
    fun t u q h f f' hf _ => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans ?_ (le_of_eq' ((E_map _ _ _).trans (E_map _ _ _)).symm))
    exact E_mono_supp fun s hs => hf _ _ ⟨rfl, nofun, fun _ _ => ⟨rfl, fun _ => rfl⟩, nofun, fun g x => absurd x (Z.start s g hs), Z.ok0 s hs⟩
  · obtain ⟨s, co⟩ := t
    obtain ⟨l, ⟨c, v⟩, s'⟩ := u
    obtain ⟨rfl, h⟩ : s = s' ∧ _ := h
    exact many_hon hc h q.1 q.2 f f' fun a c' r => hf a _ _ ⟨rfl, r⟩
  · obtain ⟨s, co⟩ := t
    obtain ⟨l, ⟨c, v⟩, s'⟩ := u
    obtain ⟨rfl, h⟩ : s = s' ∧ _ := h
    have e : ((deal S cor x0).on Y).adv = onAdv (dlN Pb S cor x0) Y.hon Y.adv := on_adv _ _
    exact Rat.le_trans (many_adv hc hS (coinsN_shift S hn hm m) h q f f' fun a s' co' l' v' r => hf a _ _ ⟨rfl, r⟩)
      (le_of_eq' (by rw [← e]; rfl))

end Frm.Dl
