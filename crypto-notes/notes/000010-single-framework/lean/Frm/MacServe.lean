import Frm.LssServeBase
import Frm.LateCor
namespace Frm.Mac
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Arr
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The opening share and the MAC values that j has sent for r. -/
noncomputable def posted (T : List (Pt × Msg Pt R L X O)) (j : Pt) (r : Req Pt L X O) : Option ((R → O) × Tri Pt R O) :=
  T.findSome? fun x => if x.1 = j ∧ x.2.1 = r then x.2.2.2.map (x.2.2.1, ·) else none
/-- Deliver the opening shares e to each party of the list, with the MAC values toward it. -/
def deliver (r : Req Pt L X O) (e : Pt → (R → O) × Tri Pt R O) : List Pt → Prog (EA Pt R L X O A') (EC Pt R L X O C') Unit
  | [] => .ret ()
  | i :: l => (deliver r e l).bind fun _ => .ask (.inl (i, r, fun j => (e j).1, fun j => (e j).2 i)) fun _ => .ret ()
/-- **An honest network.** On (r, V) it takes the messages of honest members from the tags and those of corrupt members from
the program own, delivers the list to the honest members of V, and returns its value. Calls of the source pass. -/
noncomputable def relay (S : Par Pt R K) (cor : Pt → Bool) (own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O))
    (pass : A → Prog A' C' C) : Simu ((Req Pt L X O × List Pt) ⊕ A) (O ⊕ C) (EA Pt R L X O A') (EC Pt R L X O C') where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl (r, V) => (inR (inR (call ()))).bind fun T => (inR (inL (own r))).bind fun w =>
        let e := fun j => if cor j then w j else (posted T j r).getD (w j)
        match honest cor V with
        | [] => Prog.fail
        | i :: l => (deliver r e (i :: l)).map fun _ => (.inl (S.value (S.com i) r.W fun j => (e j).1), ())
    | .inr a => (inR (inL (pass a))).map fun c => (.inr c, ())

variable {S : Par Pt R K} {B : BoxPar Pt X O} {lam : Nat} {ω : Keys Pt K} {ps : Pt → St Pt R Pb L X O} {c : Cache Pb X}
  {v sv : Fix Pt R K X} {T : List (Pt × Msg Pt R L X O)} {b : BSt Pt Pb L X O} {r : Req Pt L X O}
/-- The list holds the true opening shares, and the MAC values toward honest receivers that were dealt. -/
def True' (S : Par Pt R K) (cor : Pt → Bool) (v : Fix Pt R K X) (r : Req Pt L X O) (y : O) (e : Pt → (R → O) × Tri Pt R O) : Prop :=
  ∀ j ∈ r.W, (cor j = false → (e j).1 = tE S v j r y) ∧ ∀ k ∈ S.rows j, (e j).1 k = tru S v (S.com j) r y k ∧
    ∀ i t, cor i = false → (e j).2 i k t = visM v (S.com j) r j i k t
theorem Inv.posted (h : Inv S B ω ps c v T sv b) {j} (a : b.Asked j r) : ∃ m, posted T j r = some (tE S sv j r (r.fn (c.val B.x0)), m) ∧
    ∀ k ∈ S.rows j, ∀ i t, B.cor i = false → m i k t = visM sv (S.com j) r j i k t := by
  obtain ⟨y, hy⟩ := a
  cases e : Mac.posted T j r with
  | none =>
    have := List.findSome?_eq_none_iff.1 e _ (h.tags ▸ List.mem_flatMap.2 ⟨_, hy, List.mem_cons_self ..⟩)
    simp at this
  | some p =>
    obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some (id e)
    rename_i e0; clear e0
    rw [h.tags] at hx
    obtain ⟨⟨j', r', y'⟩, hz, hx⟩ := List.mem_flatMap.1 hx
    have ey := (h.log _ hz).2.2.2.2
    simp only [sent, List.mem_cons, List.not_mem_nil, or_false] at hx ey
    rcases hx with rfl | rfl
    · split at e
      · next z =>
        obtain ⟨rfl, rfl⟩ := z
        cases e; subst ey
        exact ⟨_, rfl, fun k hk i t o => by simp only [hk, o, if_true, Bool.false_eq_true, if_false]⟩
      · cases e
    · split at e <;> cases e
theorem Inv.simOk (hS : S.Hides B.cor) (hQ : Sets S B.Q) (h : Inv S B ω ps c v T sv b) {e}
    (he : True' S B.cor sv r (r.fn (c.val B.x0)) e) (all : ∀ j ∈ r.W, B.cor j = false → b.Asked j r) {i} (hi : i ∈ r.W)
    (ci : B.cor i = false) : SimOk S B.cor lam sv T (i, r, fun j => (e j).1, fun j => (e j).2 i) := by
  have tag : ∀ j ∈ r.W, B.cor j = false → (j, r, (e j).1, none) ∈ T := fun j m o => by
    obtain ⟨y, hy⟩ := all j m o
    have ey := (h.log _ hy).2.2.2.2
    simp only at ey; subst ey
    rw [h.tags]; exact mem_sent.2 ⟨_, hy, (he j m).1 o⟩
  have lg := (h.of_tag (tag i hi ci)).1
  have lin := (h.log _ lg).1
  obtain ⟨k, hk, -⟩ := hQ _ (h.log _ lg).2.2.1
  simp only at lin hk
  have com : ∀ j ∈ r.W, S.com j = S.com i := fun j m => (hk j m).trans (hk i hi).symm
  refine ⟨tag i hi ci, ⟨r.fn (c.val B.x0), fun n => r.fn fun g => (sv.at (g, S.com i)).1 n + Mod.smul (S.κ (S.com i) n) (c.val B.x0 g),
    fun j m k hk => ?_⟩, fun j m => ?_, fun j m _ k hk => ⟨fun o => ?_, fun t _ => ?_⟩⟩
  · show (e j).1 k = _
    rw [((he j m).2 k hk).1, com j m, tru, visE, ← lin.lin, ← lin_row lin]
    exact congrArg _ (funext fun g => row_ell _ _ _ _)
  · cases o : B.cor j with
    | true => exact .inl rfl
    | false => exact .inr (tag j (List.mem_filter.1 m).1 o)
  · show (e j).1 k = _
    rw [((he j m).2 k hk).1, tru, hS j o k hk, Mod.zero_smul, madd_zero, com j m]
  · show (e j).2 i k t = _
    rw [((he j m).2 k hk).2 i t ci, com j m]

variable {σ : Type} (hon : Step σ ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K))) (ad : Step σ A' C')
theorem E_deliver (hS : S.Hides B.cor) (hQ : Sets S B.Q) {y : σ}
    (key : ∀ j, B.cor j = false → ∀ G, (hon y (.inr j)).E G = G (.inr (ω j), y)) {e}
    (he : True' S B.cor sv r (r.fn (c.val B.x0)) e) (all : ∀ j ∈ r.W, B.cor j = false → b.Asked j r) (h : Inv S B ω ps c v T sv b) :
    ∀ (l : List Pt) (n : Nat), (∀ i ∈ l, i ∈ r.W ∧ B.cor i = false) → ∃ ps', Inv S B ω ps' c v T sv
      { b with allowed := l.map (·, r) ++ b.allowed } ∧ ∀ G, ((deliver r e l).run (onAdv (paN S B lam) (both hon (tgH B.cor))
        (both ad tgA)) ((n + l.length, ps), (y, T))).E G = G ((), ((n, ps'), (y, T)))
  | [], n, _ => ⟨ps, h, fun G => E_ret _ _ _ _⟩
  | i :: l, n, hl => by
    obtain ⟨ps', h', e'⟩ := E_deliver hS hQ key he all h l (n + 1) fun j m => hl j (List.mem_cons_of_mem _ m)
    obtain ⟨hi, ci⟩ := hl i (List.mem_cons_self ..)
    have ok := h'.simOk (lam := lam) hS hQ he all hi ci
    have q1 : B.Q r.W → S.Quorum (fun _ => false) (· = r.W) := fun x _ e => hQ _ (e ▸ x)
    obtain ⟨p1, p2⟩ := h'.passes hS q1 ok
    obtain ⟨r1, r2⟩ := (h'.accept hS q1 fun ⟨⟨p, w⟩, _⟩ =>
      w.2.2.2.2 ((ok.2.2.2 p.1 w.1 w.2.1 p.2 w.2.2.1).1 w.2.2.2.1)).2 ok
    refine ⟨_, h'.take p1.1, fun G => ?_⟩
    have k : ∀ G, ((inR (call i)).run hon y).E G = G (ω i, y) := fun G => by simp only [call, inR, Prog.run, E_bind, key i ci, E_pure]
    rw [deliver, E_run_bind, List.length_cons, show n + (l.length + 1) = n + 1 + l.length by omega, e']
    dsimp only at r1 r2 p2
    simp only [E_ask, onAdv, wrap, paN, Nat.succ_ne_zero, if_false, ci, Bool.false_eq_true, E_map, E_run_map, onList, E_run_bind,
      E_bothL, k, eq_true r1, if_true, E_bothR, E_checkEach, eq_true r2, decide_true, E_ret, p2, Nat.add_sub_cancel]

/-- Y deals true shares and MACs for the records of Z: J links a state of Y to a state of the dealing in the form of Sh. Honest
calls are answered alike, pass makes a call of the source, and own r gives the messages of the corrupt members for r. -/
structure Gives (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) (Z : Src Pt Pb X A C)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A' C')
    (own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O)) (pass : A → Prog A' C' C) where
  J : DS Pt R K Pb X Z.σ → Y.σ → Prop
  init : ∀ (f : Z.σ → Rat) f', (∀ ω v s y, J ((ω, fun _ => none, v), s) y → f s ≤ f' y) → Z.init.E f ≤ Y.init.E f'
  read : ∀ t y q, J t y → ∀ f f', (∀ a t y, J t y → f (a, t) ≤ f' (.inl a, y)) → (∀ r, 0 ≤ f' r) →
    (rdH S cor x0 Z.hon t q).E f ≤ (Y.hon y (.inl q)).E f'
  key : ∀ t y j, J t y → ∀ G, (Y.hon y (.inr j)).E G = G (.inr (t.1.1 j), y)
  pass : ∀ ω c v s y a, J ((ω, c, v), s) y → ∀ (f : C × Z.σ → Rat) f',
    (∀ b v' s y, Ext v.1 v'.1 → (v.2.isSome → v'.2 = v.2) → J ((ω, c, v'), s) y → f (b, s) ≤ f' (b, y)) →
    (Z.adv s a).E f ≤ ((pass a).run Y.adv y).E f'
  own : ∀ ω c v s y r, J ((ω, c, v), s) y → Lin K r.G r.fn → (∀ g ∈ r.G, ∀ j ∈ r.W, (c g).isSome ∧ (v.1 (g, S.com j)).isSome) →
    ∃ w, (∀ G, ((own r).run Y.adv y).E G = G (w, y)) ∧ ∀ j ∈ r.W, cor j = true → ∀ k ∈ S.rows j,
      (w j).1 k = visE S v (S.com j) r k ∧ ∀ i t, cor i = false → (w j).2 i k t = visM v (S.com j) r j i k t

section main
variable {Z : Src Pt Pb X A C} {Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A' C'}
  {own : Req Pt L X O → Prog A' C' (Pt → (R → O) × Tri Pt R O)} {pass : A → Prog A' C' C} (D : Gives S B.cor B.x0 Z Y own pass)
theorem Gives.via {α : Type} (P : Prog (Pt × Nat) (Option (Pb × Hold Pt R X)) α) (F : _ → Rat) (f' : _ → Rat)
    (hf : ∀ x t y, D.J t y → F (x, t) ≤ f' (x, y)) (h0 : ∀ r, 0 ≤ f' r) : ∀ t y, D.J t y →
    (P.run (rdH S B.cor B.x0 Z.hon) t).E F ≤ ((inL P).run Y.hon y).E f' := by
  induction P with
  | ret x => intro t y j; simp only [inL, E_ret]; exact hf x t y j
  | ask q k ih =>
    intro t y j; simp only [inL, E_ask]
    exact D.read t y q j _ _ (fun a t y j => ih a t y j) fun _ => E_nonneg _ h0
  | coin d k ih => intro t y j; simp only [inL, E_coin]; exact E_mono _ fun b => ih b t y j
abbrev YS (Pt R Pb L X O σ : Type) := (Nat × (Pt → St Pt R Pb L X O)) × (σ × List (Pt × Msg Pt R L X O))
def Link (n : Nat) (s : (BSt Pt Pb L X O × Nat) × Z.σ) (s' : YS Pt R Pb L X O Y.σ) : Prop :=
  s'.1.1 + s.1.2 = n ∧ ∃ ω v sv, D.J ((ω, s.1.1.c, v), s.2) s'.2.1 ∧ Inv S B ω s'.1.2 s.1.1.c v s'.2.2 sv s.1.1
theorem serve_hon (hL : Linear K B) {n} (s s') (q : BH Pt L X O) (h : Link D n s s') (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ a t t', Link D n t t' → f (a, t) ≤ f' (a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    (((bxH B s.1.1 q).run Z.hon s.2).E fun r => f (r.1.1, ((r.1.2, s.1.2), r.2))) ≤
      (wrap (paH S B) (both Y.hon (tgH B.cor)) s' q).E f' := by
  obtain ⟨⟨m, ps⟩, y, T⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨e, ω, v, sv, j, h⟩ := h
  dsimp only at e j h ⊢
  cases q with
  | info i g =>
    simp only [wrap, paH, onCall, who, bxH_info, E_map, E_run_map, E_bothL]
    refine Rat.le_trans (Lss.neg_le (read_sim (x0 := B.x0) Z.hon h.core z i g (fun r => -1 * if r.2.1.1 = ω ∧
      Inv S B ω (put ps i { ps i with sh := r.1.2 }) r.2.1.2.1 r.2.1.2.2 T sv { b with c := r.2.1.2.1 } then
        f (.pub r.1.1, ({ b with c := r.2.1.2.1 }, u), r.2.2) else 0) _ fun o a c' v' s' hc e1 e3 _ => ?_))
      (D.via _ _ _ (fun x t y' j' => ?_) (fun _ => h0 _) _ _ j)
    · rw [if_pos ⟨rfl, h.grow hc e1 e3⟩]; exact Rat.le_refl
    · split
      · next w => exact hf _ _ _ ⟨e, ω, _, sv, w.1 ▸ j', w.2⟩
      · exact h0 _
  | opn i r =>
    simp only [wrap, paH, onCall, who, bxH_opn, E_map, E_run_map]
    split
    · rename_i ok
      simp only [E_run_bind, E_run_map, E_bothL]
      refine Rat.le_trans (Lss.neg_le (readAll_sim (x0 := B.x0) Z.hon i r.G h.core z (fun x => -1 * if x.2.1.1 = ω ∧
        Inv S B ω (put ps i { ps i with sh := x.1.2 }) x.2.1.2.1 x.2.1.2.2 T sv { b with c := x.2.1.2.1 } ∧
        (x.1.1 = true → ∀ g ∈ r.G, (x.1.2 g).isSome) then
          f (.bit x.1.1, ({ b with c := x.2.1.2.1, log := if x.1.1 then (i, r, r.fn (x.2.1.2.1.val B.x0)) :: b.log else b.log }, u), x.2.2)
          else 0) _ fun o a c' v' s' hc e1 e3 hx => ?_))
        (D.via _ _ _ (fun x t y' j' => ?_) (fun _ => E_nonneg _ fun _ => h0 _) _ _ j)
      · rw [if_pos ⟨rfl, h.grow hc e1 e3, hx⟩]; exact Rat.le_refl
      · split
        · next w =>
          obtain ⟨o, a⟩ := x
          cases o with
          | false => simp only [Bool.false_eq_true, if_false, E_ret]; exact hf _ _ _ ⟨e, ω, _, sv, w.1 ▸ j', w.2.1⟩
          | true =>
            simp only [if_true, E_run_map, E_bothR, E_run_bind, call, Prog.run, tgH_send, E_bind, E_pure]
            have := w.2.1.send (hL _ _ ok.2.2.2) ok.2.1 ok.2.2.1 (by rw [put_self]; exact w.2.2 rfl) rfl rfl rfl
            rw [put_twice, put_self] at this
            exact hf _ _ _ ⟨e, ω, _, sv, w.1 ▸ j', this⟩
        · exact E_nonneg _ fun _ => h0 _
    · simp only [E_ret, put_id]; exact hf _ _ _ ⟨e, ω, v, sv, j, h⟩
  | get i r =>
    simp only [wrap, paH, onCall, who, bxH_get, E_map, E_run_map, E_ret, put_id, h.got]
    exact hf _ _ _ ⟨e, ω, v, sv, j, h⟩
theorem serve_net (hS : S.Hides B.cor) (hQ : Sets S B.Q) {n} (s s') (q : Req Pt L X O × List Pt) (h : Link D n s s') (f : _ → Rat)
    (f' : _ → Rat) (hf : ∀ a t t', Link D n t t' → f (a, t) ≤ f' (.inl a, t')) (h0 : ∀ r, 0 ≤ f' r) :
    ((((fair (Pb := Pb) B Late.whole (some n)).net s.1 q).run Z.hon s.2).E fun r => f (r.1.1, (r.1.2, r.2))) ≤
      (((relay S B.cor own pass).step () (.inl q)).run (onAdv (paN S B lam) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) s').E
        fun r => f' (r.1.1, r.2) := by
  obtain ⟨⟨m, ps⟩, y, T⟩ := s'
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨r, V⟩ := q
  obtain ⟨e, ω, v, sv, j, h⟩ := h
  dsimp only at e j h
  simp only [fair]
  split
  case isFalse => rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  rename_i ok
  obtain ⟨-, rfl, ne, all, cap⟩ := ok
  have mem : ∀ i, i ∈ honest B.cor r.W ↔ i ∈ r.W ∧ B.cor i = false := fun i => by simp [honest]
  have all' : ∀ i ∈ r.W, B.cor i = false → b.Asked i r := fun i a o => all i ((mem i).2 ⟨a, o⟩)
  cases hV : honest B.cor r.W with
  | nil => exact absurd hV ne
  | cons i l =>
    have hi := (mem i).1 (hV ▸ List.mem_cons_self ..)
    obtain ⟨w0, lg⟩ := all' i hi.1 hi.2
    obtain ⟨lin, -, q, held, -⟩ := h.log _ lg
    obtain ⟨k, hk, -⟩ := hQ _ q
    obtain ⟨w, ew, hw⟩ := D.own ω b.c v z y r j lin fun g hg j' hj' => by
      have := h.core.held i g (held g hg)
      exact ⟨this.1, by rw [hk j' hj', ← hk i hi.1]; exact this.2.1⟩
    have he : True' S B.cor sv r (r.fn (b.c.val B.x0)) fun j => if B.cor j then w j else (posted T j r).getD (w j) := fun j' hj' => by
      cases o : B.cor j' with
      | true =>
        refine ⟨nofun, fun k' hk' => ?_⟩
        simp only [o, if_true, tru, hS j' o k' hk', Mod.zero_smul, madd_zero, visE, visM, ← h.core.link]
        exact hw j' hj' o k' hk'
      | false =>
        obtain ⟨m', e1, e2⟩ := h.posted (all' j' hj' o)
        simp only [o, Bool.false_eq_true, if_false, e1, Option.getD_some]
        exact ⟨fun _ => trivial, fun k' hk' => ⟨by simp only [tE, hk', if_true], e2 k' hk'⟩⟩
    have val := (h.passes hS (fun x _ e => hQ _ (e ▸ x)) (h.simOk (lam := lam) hS hQ he all' hi.1 hi.2)).2
    have := cap n rfl
    rw [hV] at this
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + (i :: l).length := ⟨m - (i :: l).length, by omega⟩
    obtain ⟨ps', h', e'⟩ := E_deliver (lam := lam) Y.hon Y.adv hS hQ (fun i _ => D.key _ y i j) he all' h (i :: l) m'
      fun i a => (mem i).1 (hV ▸ a)
    dsimp only at val
    simp only [relay, E_ret, E_run_bind, E_onAdvR, E_bothR, E_bothL, E_call, tgA, E_pure, ew, hV, E_run_map, e', val]
    exact hf _ _ _ ⟨by dsimp only; omega, ω, v, sv, j, h'⟩

theorem serve_pass {n} (s s') (a : A) (h : Link (L := L) D n s s') (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ a t t', Link D n t t' → f (a, t) ≤ f' (.inr a, t')) :
    ((Z.adv s.2 a).E fun r => f (r.1, (s.1, r.2))) ≤
      (((relay S B.cor own pass).step () (.inr a)).run (onAdv (paN S B lam) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) s').E
        fun r => f' (r.1.1, r.2) := by
  obtain ⟨⟨b, u⟩, z⟩ := s
  obtain ⟨⟨m, ps⟩, y, T⟩ := s'
  obtain ⟨e, ω, v, sv, j, h⟩ := h
  simp only [relay, E_run_map, E_onAdvR, E_bothL]
  exact D.pass ω b.c v z y a j (fun r => f (r.1, (b, u), r.2)) (fun r => f' (.inr r.1, (m, ps), r.2, T)) fun c' v' s y' e1 e2 j' =>
    hf c' ((b, u), s) ((m, ps), y', T) ⟨e, ω, v', v', j', h.vis e1 e2 (fun _ => rfl) rfl (fun _ x => x) fun x => x⟩
include D in
/-- **MAC openings serve.** Below the cap of n deliveries an honest network gets each value that all honest members of a set have
requested and delivers it to them, with any members corrupt. -/
theorem serves (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B) (n : Nat) :
    Realizes 0 ((fair (L := L) B Late.whole (some n)).on Z) (relay S B.cor own pass) (engine S B lam n Y) := by
  have ea : (engine (L := L) S B lam n Y).adv = onAdv (paN S B lam) (both Y.hon (tgH B.cor)) (both Y.adv tgA) := by
    refine (on_adv _ _).trans ?_
    rw [par_hon, par_adv]; rfl
  have eh : (engine (L := L) S B lam n Y).hon = wrap (paH S B) (both Y.hon (tgH B.cor)) := by
    show wrap _ (Y.par _).hon = _
    rw [par_hon]; rfl
  refine Le.of_sim (R' := (relay S B.cor own pass).on (engine S B lam n Y)) (fun s s' => Link D n s s'.2) (fun f f' hf _ => ?_)
    (fun s s' q h f f' hf h0 => ?_) fun s s' q h f f' hf h0 => ?_
  · refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (D.init _ (fun y => f' ((), (n, fun _ => {}), y, []))
      fun ω v s y j => hf _ _ ⟨rfl, ω, v, v, j, Inv.start v⟩) (le_of_eq' (Eq.symm ?_)))
    exact (E_map _ _ _).trans ((E_map _ _ _).trans ((E_bind _ _ _).trans (E_congr _ fun _ => (E_map _ _ _).trans (E_pure _ _))))
  · refine Rat.le_trans (le_of_eq' ((E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _))) (Rat.le_trans ?_ (le_of_eq' (E_map _ _ _).symm))
    rw [eh]
    exact serve_hon D hL s s'.2 q h f _ (fun a t t' k => hf a t ((), t') k) fun _ => h0 _
  · refine Rat.le_trans ?_ (le_of_eq' (E_wrap _ _ _ _ _ _).symm)
    rw [ea]
    cases q with
    | inl q =>
      refine Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_wrap _ _ _ _ _ _))) ?_
      exact serve_net D hS hQ s s'.2 q h (fun r => f (.inl r.1, r.2)) (fun r => f' (r.1, (), r.2))
        (fun a t t' k => hf _ t ((), t') k) fun _ => h0 _
    | inr a =>
      refine Rat.le_trans (le_of_eq' (E_map _ _ _)) ?_
      exact serve_pass D s s'.2 a h (fun r => f (.inr r.1, r.2)) (fun r => f' (r.1, (), r.2)) fun a t t' k => hf _ t ((), t') k
end main

theorem E_callR {σ Q Q₂ B B₂ : Type} (st : Step σ (Q₂ ⊕ Q) (B₂ ⊕ B)) (a : Q) (s : σ) (G : B × σ → Rat) :
    ((inR (call a)).run st s).E G = (st s (.inr a)).E fun r => match r.1 with | .inr c => G (c, r.2) | .inl _ => 0 := by
  simp only [call, inR, E_ask]
  exact E_congr _ fun ⟨b, t⟩ => by cases b <;> simp only [E_ret, E_run_fail]
/-- The messages of all members for r, from the view of the dealing. -/
def fromView (S : Par Pt R K) (look : A') (r : Req Pt L X O) : Prog A' (View Pt R K X ⊕ C) (Pt → (R → O) × Tri Pt R O) :=
  .ask look fun a => match a with
    | .inl (some w) => .ret fun j => (fun k => r.fn fun g => S.row (S.com j) 0 (w.1 (g, S.com j)).1 k,
        fun i k t => r.fn fun g => (w.1 (g, S.com j)).2 j i k t)
    | _ => Prog.fail
variable (S : Par Pt R K) (cor : Pt → Bool) (x0 : X) {Ω : Dist (Keys Pt K)} (hΩ : Ω.mass = 1) (Z : Src Pt Pb X A C)
theorem dM_read (v0) (t : DS Pt R K Pb X Z.σ) (q) (f' : _ × DS Pt R K Pb X Z.σ → Rat) :
    (dH S cor x0 Ω v0 Z t (.inl q)).E f' = (rdH S cor x0 Z.hon t q).E fun r => f' (.inl r.1, r.2) := by
  simp only [dH_inl, rdH, E_map]
  exact E_congr _ fun x => by rcases x with ⟨⟨_ | p, c⟩, z⟩ <;> rfl
theorem dM_key (v0) (t : DS Pt R K Pb X Z.σ) (j) (G : _ × DS Pt R K Pb X Z.σ → Rat) :
    (dH S cor x0 Ω v0 Z t (.inr j)).E G = G (.inr (t.1.1 j), t) := E_pure _ _
theorem dM_pass (v0) (t z a) (G : _ × DS Pt R K Pb X Z.σ → Rat) :
    ((inR (call a)).run (dA S cor x0 Ω v0 Z) (t, z)).E G = (Z.adv z a).E fun r => G (r.1, t, r.2) := by
  simp only [call, inR, E_ask, dA_pass, E_map, E_ret]
theorem dM_own (v0) (ω c v z) (r : Req Pt L X O) (G : _ × DS Pt R K Pb X Z.σ → Rat) :
    ((fromView S (.inl .look) r).run (dA S cor x0 Ω v0 Z) ((ω, c, v), z)).E G =
      G (fun j => (visE S v (S.com j) r, visM v (S.com j) r j), (ω, c, v), z) := by
  simp only [fromView, E_ask, dA_look, E_pure, E_ret]; rfl
include hΩ in
theorem dM_init (v0) (f : Z.σ → Rat) (f' : DS Pt R K Pb X Z.σ → Rat) (h : ∀ ω s, f s ≤ f' ((ω, fun _ => none, v0), s)) :
    Z.init.E f ≤ (Z.init.bind fun z => Ω.map fun ω => (((ω, fun _ => none, v0), z) : DS Pt R K Pb X Z.σ)).E f' := by
  simp only [E_bind, E_map]
  exact E_mono _ fun s => Lss.le_E hΩ fun ω => h ω s
/-- The dealing in the form of Sh deals true shares and MACs. -/
noncomputable def dealMGives (v0 : Fix Pt R K X) : Gives (L := L) (O := O) S cor x0 Z (dealM S cor x0 Ω v0 Z)
    (fromView S (.inl .look)) fun a => inR (call a) where
  J t y := t = y
  init f f' h := dM_init hΩ Z v0 f f' fun ω s => h ω v0 s _ rfl
  read t y q e f f' h _ := by
    subst e; exact Rat.le_trans (E_mono _ fun r => h r.1 r.2 r.2 rfl) (le_of_eq' (dM_read S cor x0 Z v0 t q f').symm)
  key t y j e G := by subst e; exact dM_key S cor x0 Z v0 t j G
  pass ω c v s y a e f f' h := by
    subst e
    exact Rat.le_trans (E_mono _ fun r => h r.1 v r.2 _ (Ext.refl _) (fun _ => rfl) rfl) (le_of_eq' (dM_pass S cor x0 Z v0 _ s a f').symm)
  own ω c v s y r e _ _ := by subst e; exact ⟨_, dM_own S cor x0 Z v0 ω c v s r, fun _ _ _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩⟩
/-- So does the dealer that draws the choices from D. -/
noncomputable def dealtGives {D : Dist (Fix Pt R K X)} (hD : D.mass = 1) : Gives (L := L) (O := O) S cor x0 Z (dealt S cor x0 Ω D Z)
    (fromView S (.inl ())) fun a => inR (call a) where
  J t y := t = y
  init f f' h := Rat.le_trans (Lss.le_E hD fun v => dM_init hΩ Z v f f' fun ω s => h ω v s _ rfl) (le_of_eq' (E_bind _ _ _).symm)
  read := (dealMGives (L := L) (O := O) S cor x0 hΩ Z (fun _ => none, none)).read
  key := (dealMGives (L := L) (O := O) S cor x0 hΩ Z (fun _ => none, none)).key
  pass ω c v s y a e f f' h := by
    subst e
    refine Rat.le_trans (E_mono _ fun r => h r.1 v r.2 _ (Ext.refl _) (fun _ => rfl) rfl) (le_of_eq' ?_)
    refine (dM_pass (Ω := Ω) S cor x0 Z (fun _ => none, none) (ω, c, v) s a f').symm.trans ?_
    exact (E_callR _ _ _ _).trans (E_callR (dealt S cor x0 Ω D Z).adv _ _ _).symm
  own := (dealMGives (L := L) (O := O) S cor x0 hΩ Z (fun _ => none, none)).own
variable {S} {Z} (hS : S.Hides B.cor) (hQ : Sets S B.Q) (hL : Linear K B) (lam n : Nat)
include hΩ hS hQ hL
/-- **MAC openings serve** on the dealer that draws the choices from D, for keys from any distribution of mass 1. -/
theorem serves_dealt {D : Dist (Fix Pt R K X)} (hD : D.mass = 1) : Realizes 0 ((fair (L := L) B Late.whole (some n)).on Z)
    (relay S B.cor (fromView S (.inl ())) fun a => inR (call a)) (engine S B lam n (dealt S B.cor B.x0 Ω D Z)) :=
  serves (dealtGives S B.cor B.x0 hΩ Z hD) hS hQ hL n
end Frm.Mac
