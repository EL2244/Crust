import Frm.KeyReshLive
import Frm.ArrFair
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C K : Type} [CommRing K] [Mod K X] [Mod K O]

abbrev FQ (Pt Pb L X O A : Type) :=
  BH Pt L X O ⊕ ((Pt × RAct Pt Pb X) ⊕ (((Req Pt (RL Pt L X O) X O × List Pt) ⊕ (Pt ⊕ A)) ⊕ Unit))
abbrev FA (Pt Pb X O C : Type) := BB Pb O ⊕ (Bool ⊕ ((O ⊕ (Unit ⊕ C)) ⊕ List (Pt × Tg Pt Pb X)))
/-- **An honest schedule.** W gets the key, W and r.W get the mask, W opens key minus mask and tags it, r.W takes it from the tags
and opens r, and the party i outputs the public data of the key and the value that it receives. -/
def handover (give : Pt → A) (e : Code K X O) (W : List Pt) (r : Req Pt L X O) (i : Pt) :
    Prog (FQ Pt Pb L X O A) (FA Pt Pb X O C) (Option (Pb × O)) :=
  (askAll (fun j => .inr (.inr (.inl (.inr (.inr (give j)))))) W).bind fun _ =>
  (askAll (fun j => .inr (.inr (.inl (.inr (.inl j))))) (W ++ r.W)).bind fun _ =>
  (askAll (fun j => .inr (.inl (j, .deal W))) W).bind fun _ =>
  .ask (.inr (.inr (.inl (.inl (rq e W, W))))) fun _ =>
  (askAll (fun j => .inr (.inl (j, .tell W))) W).bind fun _ =>
  .ask (.inr (.inr (.inr ()))) fun a => match a with
    | .inr (.inr (.inr ((_, _, p, d) :: _))) =>
      (askAll (fun j => .inr (.inl (j, .take W p d))) r.W).bind fun _ =>
      (askAll (fun j => .inl (.opn j r)) r.W).bind fun _ =>
      .ask (.inr (.inr (.inl (.inl (tr true r, r.W))))) fun _ => .ask (.inl (.info i 0)) fun a => .ask (.inl (.get i r)) fun b =>
        .ret (match a, b with | .inl (.pub (some p)), .inl (.val (some v)) => some (p, v) | _, _ => none)
    | _ => .ret none

/-- The call give j makes j a holder of record 0, which is key s in the state s. -/
structure Keyed (S : Src Pt Pb X A C) (give : Pt → A) (key : S.σ → Pb × X) (has : S.σ → Pt → Prop) : Prop where
  read : ∀ s j F, has s j → (S.hon s (j, 0)).E F = F (some (key s), s)
  give : ∀ s j, ∃ c t, (∀ F, (S.adv s (give j)).E F = F (c, t)) ∧ key t = key s ∧ has t j ∧ ∀ j', has s j' → has t j'

attribute [local irreducible] Dist.bind
section sure
variable {Q Y σ α β : Type} (st : Step σ Q Y)
/-- T does not stop and ends in P. -/
def Sure (T : Prog Q Y α) (s : σ) (P : α → σ → Prop) : Prop := ∀ (c : Rat) G, (∀ a t, P a t → c ≤ G (a, t)) → c ≤ (T.run st s).E G
variable {st}
theorem Sure.bind {T : Prog Q Y α} {k : α → Prog Q Y β} {s P P'} (h : Sure st T s P) (hk : ∀ a t, P a t → Sure st (k a) t P') :
    Sure st (T.bind k) s P' := fun c G g => by rw [E_run_bind]; exact h c _ fun a t p => hk a t p c G g
theorem Sure.ask {q : Q} {k : Y → Prog Q Y β} {s P P'} (h : Sure st (call q) s P) (hk : ∀ a t, P a t → Sure st (k a) t P') :
    Sure st (.ask q k) s P' := h.bind hk
theorem Sure.det {q : Q} {s a t} {P : Y → σ → Prop} (h : ∀ G, (st s q).E G = G (a, t)) (p : P a t) : Sure st (call q) s P :=
  fun c G g => by rw [E_call, h]; exact g _ _ p
theorem sure_each {q : Pt → Q} (I : σ → Prop) (D : Pt → σ → Prop) (l : List Pt)
    (h : ∀ j ∈ l, ∀ s, I s → Sure st (call (q j)) s fun _ t => I t ∧ D j t ∧ ∀ j', D j' s → D j' t) :
    ∀ s, I s → Sure st (askAll q l) s fun _ t => I t ∧ (∀ j ∈ l, D j t) ∧ ∀ j', D j' s → D j' t := by
  induction l with
  | nil => exact fun s i c G g => by rw [askAll, E_ret]; exact g _ _ ⟨i, nofun, fun _ => id⟩
  | cons j l ih =>
    refine fun s i => (h j List.mem_cons_self s i).ask fun _ t ⟨a, b, d⟩ c G g => ?_
    refine ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) t a c G fun _ u ⟨x, y, z⟩ => g _ _ ⟨x, fun j' m => ?_, fun j' w => z j' (d j' w)⟩
    exact (List.mem_cons.1 m).elim (fun w => w ▸ z j b) (y j')
end sure

section steps
variable (e : Code K X O) (D : Dist X) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop) (quo : List Pt → List Pt → Prop) (cap : Option Nat)
  (S : Src Pt Pb X A C)
abbrev FS (Pt Pb L X O σ : Type) := ((BSt Pt Pb (RL Pt L X O) X O × Nat) × (Mk Pt X × σ)) × List (Pt × Tg Pt Pb X)
abbrev TS (Pt Pb L X O σ : Type) := (Pt → Option (Pb × X)) × FS Pt Pb L X O σ
noncomputable abbrev foR := (Arr.fair (L := RL Pt L X O) (linBox (O := O) K cor Q) quo cap).on ((masked D p).on S)
noncomputable def foS (K : Type) [CommRing K] [Mod K X] [Mod K O] (D : Dist X) (p : Pb) (cor : Pt → Bool) (Q : List Pt → Prop)
    (quo : List Pt → List Pt → Prop) (cap : Option Nat) (S : Src Pt Pb X A C) :
    Step (FS Pt Pb L X O S.σ) (RQ Pt Pb L X O) (BB Pb O ⊕ Bool) := ((foR (K := K) D p cor Q quo cap S).par (tags cor)).hon
noncomputable def top : Step (TS Pt Pb L X O S.σ) (FQ Pt Pb L X O A) (FA Pt Pb X O C) :=
  (withResh e cor nw Q (foR (K := K) D p cor Q quo cap S)).sys.step
variable (ps : Pt → Option (Pb × X)) (bl : BSt Pt Pb (RL Pt L X O) X O) (n : Nat) (mk : Mk Pt X) (s : S.σ) (tg : List (Pt × Tg Pt Pb X))
theorem fo_inL {α : Type} (P : LP Pt Pb L X O α) (x) (F : α × FS Pt Pb L X O S.σ → Rat) :
    ((inL P).run (foS K D p cor Q quo cap S) (((bl, n), x), tg)).E F =
      (P.run (boxH (linBox K cor Q) (loH D p S)) (bl, x)).E fun r => F (r.1, (((r.2.1, n), r.2.2), tg)) :=
  (par_inL (foR (K := K) D p cor Q quo cap S) (tags cor) P _ tg F).trans
    (Prog.run_map (st := boxH (linBox K cor Q) (loH D p S)) (st' := (foR (K := K) D p cor Q quo cap S).hon) (fun y => ((y.1, n), y.2))
      (fun _ _ _ => (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (Eq.symm ((E_wrap _ _ _ _ _ _).trans rfl)))) P (bl, x) _)
theorem fo_send (y) (x) (F : Bool × FS Pt Pb L X O S.σ → Rat) :
    ((inR (call (.inl y))).run (foS K D p cor Q quo cap S) (x, tg)).E F = F (true, (x, y :: tg)) :=
  (par_callR (foR (K := K) D p cor Q quo cap S) (tags cor) (.inl y) x tg F).trans (E_pure _ _)
theorem fo_check (y) (x) (h : ∀ j ∈ y.1, cor j = true ∨ (j, y.2) ∈ tg) (F : Bool × FS Pt Pb L X O S.σ → Rat) :
    ((inR (call (.inr y))).run (foS K D p cor Q quo cap S) (x, tg)).E F = F (true, (x, tg)) :=
  (par_callR (foR (K := K) D p cor Q quo cap S) (tags cor) (.inr y) x tg F).trans
    ((E_pure _ _).trans (congrArg (fun b => F (b, (x, tg))) (@_root_.decide_eq_true _ (_) h)))
theorem top_hon (q G) : (top e D p cor nw Q quo cap S (ps, (((bl, n), (mk, s)), tg)) (.inl q)).E G =
    ((above K cor nw Q (ps (who q)) q).run (boxH (linBox K cor Q) (loH D p S)) (bl, (mk, s))).E fun r =>
      G (.inl r.1, (ps, (((r.2.1, n), r.2.2), tg))) :=
  (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (fo_inL D p cor Q quo cap S bl n tg _ _ _)))
theorem top_cor {i} (h : cor i = true) (x : FS Pt Pb L X O S.σ) (a G) : (top e D p cor nw Q quo cap S (ps, x) (.inr (.inl (i, a)))).E G =
    G (.inr (.inl false), (ps, x)) :=
  (E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_yes h _ _ _ _ _).trans (E_ret _ _ _ _)))
theorem top_act {i} (h : cor i = false) (x : FS Pt Pb L X O S.σ) (a G) : (top e D p cor nw Q quo cap S (ps, x) (.inr (.inl (i, a)))).E G =
    ((step e nw Q i (ps i) a).run (foS K D p cor Q quo cap S) x).E fun r => G (.inr (.inl r.1.1), (put ps i r.1.2, r.2)) :=
  (E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans
    ((show _ = _ by simp only [reshare]; rw [if_neg (by simp [h])]).trans (E_run_map _ _ _ _ _)))
theorem top_send {r V} (hV : r.W = V) (hq : quo V V) {j} (hj : j ∈ V) (hc : cor j = false) (ha : ∀ j ∈ V, cor j = false → bl.Asked j r)
    (hn : Arr.Within cap (n + (honest cor V).length)) (G) :
    (top e D p cor nw Q quo cap S (ps, (((bl, n), (mk, s)), tg)) (.inr (.inr (.inl (.inl (r, V)))))).E G =
      G (.inr (.inr (.inl (.inl (r.fn (bl.c.val 0))))), (ps, (((⟨bl.c, bl.log, (honest cor V).map (·, r) ++ bl.allowed⟩,
        n + (honest cor V).length), (mk, s)), tg))) := by
  subst hV; exact
  (E_map2 _ _ _ _).trans ((E_map2 _ _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ((E_yes ⟨fun _ => id, hq,
    List.ne_nil_of_mem (List.mem_filter.2 ⟨hj, by simp [linBox, hc]⟩),
    fun j m => ha j (List.mem_filter.1 m).1 (by simpa [linBox] using (List.mem_filter.1 m).2), hn⟩ _ _ _ _ _).trans (E_ret _ _ _ _))))
theorem top_hold (x i G) : (top (L := L) e D p cor nw Q quo cap S (ps, ((x, (mk, s)), tg)) (.inr (.inr (.inl (.inr (.inl i)))))).E G =
    G (.inr (.inr (.inl (.inr (.inl ())))), (ps, ((x, ((mk.1, i :: mk.2), s)), tg))) :=
  (E_map2 _ _ _ _).trans ((E_map2 _ _ _ _).trans ((E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans (E_ret _ _ _ _))))
theorem top_src (x a G) : (top (L := L) e D p cor nw Q quo cap S (ps, ((x, (mk, s)), tg)) (.inr (.inr (.inl (.inr (.inr a)))))).E G =
    (S.adv s a).E fun r => G (.inr (.inr (.inl (.inr (.inr r.1)))), (ps, ((x, (mk, r.2)), tg))) :=
  (E_map2 _ _ _ _).trans ((E_map2 _ _ _ _).trans (E_map _ _ _))
theorem top_tags (x G) : (top (L := L) e D p cor nw Q quo cap S (ps, (x, tg)) (.inr (.inr (.inr ())))).E G =
    G (.inr (.inr (.inr tg)), (ps, (x, tg))) := (E_map2 _ _ _ _).trans ((E_map _ _ _).trans (E_pure _ _))
end steps

section phases
variable {e : Code K X O} {D : Dist X} {p : Pb} {cor nw : Pt → Bool} {Q : List Pt → Prop} {quo : List Pt → List Pt → Prop} {cap : Option Nat} {n₀ : Nat}
  {S : Src Pt Pb X A C} {give key has}
  (hS : Keyed S give key has) {W : List Pt} {y : Pb × X} {x : X}
structure Early (p : Pb) (key : S.σ → Pb × X) (y : Pb × X) (a : TS Pt Pb L X O S.σ) : Prop where
  ps : a.1 = fun _ => none
  tg : a.2.2 = []
  c1 : a.2.1.1.1.c 1 = none ∨ a.2.1.1.1.c 1 = some y
  c0 : a.2.1.1.1.c 0 = a.2.1.2.1.1.map (p, ·)
  k : key a.2.1.2.2 = y
  n : a.2.1.1.2 = 0
/-- Key and mask are read, W holds the key and V holds the mask. -/
structure Fixed (p : Pb) (key : S.σ → Pb × X) (has : S.σ → Pt → Prop) (W V : List Pt) (y : Pb × X) (x : X) (n₀ : Nat)
    (a : TS Pt Pb L X O S.σ) : Prop where
  c1 : a.2.1.1.1.c 1 = some y
  c0 : a.2.1.1.1.c 0 = some (p, x)
  mask : a.2.1.2.1.1 = some x
  has : ∀ j ∈ W, has a.2.1.2.2 j
  held : ∀ j ∈ V, j ∈ a.2.1.2.1.2
  n : a.2.1.1.2 = n₀
theorem keep_or {c : Cache Pb X} {g} (h : c g = none ∨ c g = some y) : c.keep g y g = some y := by
  unfold Cache.keep; rcases h with h | h <;> simp [h, put]

include hS in
theorem do_deal (hD : D.mass = 1) (hQ : Q W) {j} (hj : j ∈ W) (n : cor j = false → nw j = false) {V : List Pt} (hV : j ∈ V) (a : TS Pt Pb L X O S.σ)
    (h : Early p key y a ∧ (∀ j ∈ W, has a.2.1.2.2 j) ∧ ∀ j ∈ V, j ∈ a.2.1.2.1.2) :
    let Dn := fun j (a : TS Pt Pb L X O S.σ) => cor j = false → a.2.1.1.1.Asked j (rq e W) ∧ a.2.1.2.1.1.isSome ∧ a.2.1.1.1.c 1 = some y
    Sure (top e D p cor nw Q quo cap S) (call (.inr (.inl (j, .deal W)))) a fun _ t =>
      (Early p key y t ∧ (∀ j ∈ W, has t.2.1.2.2 j) ∧ ∀ j ∈ V, j ∈ t.2.1.2.1.2) ∧ Dn j t ∧ ∀ j', Dn j' a → Dn j' t := by
  obtain ⟨ps, ⟨⟨bl, nn⟩, ⟨o, hl⟩, s⟩, tg⟩ := a
  intro Dn
  cases hc : cor j with
  | true => exact .det (top_cor e D p cor nw Q quo cap S ps hc _ _) ⟨h, fun z => (by rw [hc] at z; cases z), fun _ => id⟩
  | false =>
    intro c G g
    obtain ⟨⟨h1, h2, h3, h4, h5, h8⟩, h6, h7⟩ := h
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have k1 := keep_or h3
    rw [E_call, top_act e D p cor nw Q quo cap S ps hc]
    simp only [step, n hc, Bool.false_eq_true, if_false, E_run_map, fo_inL, E_call]
    rw [box_opn, if_pos ⟨hc, hj, hQ, rq_lin e W⟩]
    show c ≤ ((readAll j [1, 0] bl.c).run _ _).E _
    rw [E_readAll_cons, lo_src, hS.read _ _ _ (h6 j hj), h5]
    simp only [keepO, k1, Option.map_some, Option.isSome_some, if_true, put_id]
    rw [E_readAll_cons]
    have fin : ∀ x, (o = none ∨ o = some x) → c ≤ G (.inr (.inl true), (ps, (((⟨(bl.c.keep 1 y).keep 0 (p, x),
        (j, rq e W, (rq (L := L) e W).fn (((bl.c.keep 1 y).keep 0 (p, x)).val 0)) :: bl.log, bl.allowed⟩, nn), ((some x, hl), s)), tg))) := fun x ho => by
      have c1 : (bl.c.keep 1 y).keep 0 (p, x) 1 = some y := by rw [Lss.keep_ne _ _ (by decide), k1]
      refine g _ _ ⟨⟨⟨h1, h2, .inr c1, keep_or ?_, h5, h8⟩, h6, h7⟩, fun _ => ⟨⟨_, List.mem_cons_self⟩, rfl, c1⟩,
        fun j' z w => ⟨(z w).1.imp fun _ => List.mem_cons_of_mem _, rfl, c1⟩⟩
      rw [Lss.keep_ne _ _ (by decide), h4]; rcases ho with rfl | rfl <;> simp
    cases o with
    | some x =>
      rw [lo_some D p S j s x hl (h7 j hV)]
      simp only [keepO, Option.isSome_map, keep_some, if_true, readAll, E_ret]; exact fin x (.inr rfl)
    | none =>
      rw [lo_none D p S j s hl (h7 j hV)]
      simp only [keepO, Option.isSome_map, keep_some, if_true, readAll, E_ret]
      refine Rat.le_trans (le_of_eq' ?_) (E_mono D fun x => fin x (.inl rfl))
      rw [E_const, hD, Rat.one_mul]

include hS in
theorem do_tell {j} (hj : j ∈ W) (n : cor j = false → nw j = false) {V} (a : TS Pt Pb L X O S.σ)
    (h : Fixed p key has W V y x n₀ a ∧ a.1 = (fun _ => none) ∧ (∀ j ∈ W, cor j = false → (j, rq e W) ∈ a.2.1.1.1.allowed) ∧
      ∀ t ∈ a.2.2, t.2 = (W, y.1, sub K y.2 x)) :
    let Dn := fun j (a : TS Pt Pb L X O S.σ) => cor j = false → (j, (W, y.1, sub K y.2 x)) ∈ a.2.2
    Sure (top e D p cor nw Q quo cap S) (call (.inr (.inl (j, .tell W)))) a fun _ a' =>
      (Fixed p key has W V y x n₀ a' ∧ a'.1 = (fun _ => none) ∧ (∀ j ∈ W, cor j = false → (j, rq e W) ∈ a'.2.1.1.1.allowed) ∧
      ∀ t ∈ a'.2.2, t.2 = (W, y.1, sub K y.2 x)) ∧ Dn j a' ∧ ∀ j', Dn j' a → Dn j' a' := by
  obtain ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ := a
  intro Dn
  cases hc : cor j with
  | true => exact .det (top_cor e D p cor nw Q quo cap S ps hc _ _) ⟨h, fun z => (by rw [hc] at z; cases z), fun _ => id⟩
  | false =>
    intro c G g
    obtain ⟨f, h1, h2, h3⟩ := h
    have c1 : bl.c 1 = some y := f.c1
    have c0 : bl.c 0 = some (p, x) := f.c0
    rw [E_call, top_act e D p cor nw Q quo cap S ps hc]
    simp only [step, n hc, Bool.false_eq_true, if_false, E_run_bind, fo_inL, E_call]
    rw [box_get, if_pos (h2 j hj hc)]
    simp only [E_run_bind, fo_inL, E_pubOf, E_read1]
    rw [lo_src, hS.read _ _ _ (f.has j hj)]
    simp only [keepO, keep_same _ (show (bl.c 1).isSome by rw [c1]; rfl), c1, Option.map_some, E_run_map, fo_send, put_id, rq,
      Cache.val, c0, Option.getD_some, e.dec_enc]
    exact g _ _ ⟨⟨{ f with }, h1, h2, fun t m => (List.mem_cons.1 m).elim (fun z => z ▸ rfl) (h3 t)⟩, fun _ => List.mem_cons_self,
      fun j' z w => List.mem_cons_of_mem _ (z w)⟩

theorem do_take (hQ : Q W) {j} (n : cor j = false → nw j = true) {V : List Pt} (hV : j ∈ V) {u : Pb × X} (a : TS Pt Pb L X O S.σ)
    (h : Fixed p key has W V y x n₀ a ∧ (∀ j ∈ W, cor j = true ∨ (j, (W, u)) ∈ a.2.2) ∧ ∀ j, a.1 j = none ∨ a.1 j = some u) :
    let Dn := fun j (a : TS Pt Pb L X O S.σ) => cor j = false → a.1 j = some u
    Sure (top e D p cor nw Q quo cap S) (call (.inr (.inl (j, .take W u.1 u.2)))) a fun _ a' =>
      (Fixed p key has W V y x n₀ a' ∧ (∀ j ∈ W, cor j = true ∨ (j, (W, u)) ∈ a'.2.2) ∧ ∀ j, a'.1 j = none ∨ a'.1 j = some u) ∧
      Dn j a' ∧ ∀ j', Dn j' a → Dn j' a' := by
  obtain ⟨ps, ⟨⟨bl, nn⟩, ⟨o, hl⟩, s⟩, tg⟩ := a
  intro Dn
  cases hc : cor j with
  | true => exact .det (top_cor e D p cor nw Q quo cap S ps hc _ _) ⟨h, fun z => (by rw [hc] at z; cases z), fun _ => id⟩
  | false =>
    intro c G g
    obtain ⟨f, h1, h2⟩ := h
    have c0 : bl.c 0 = some (p, x) := f.c0
    obtain rfl : o = some x := f.mask
    rw [E_call, top_act e D p cor nw Q quo cap S ps hc]
    simp only [step]
    rcases h2 j with z | z <;> dsimp only at z
    · rw [if_pos ⟨n hc, z, hQ⟩, E_run_bind, fo_check D p cor Q quo cap S tg _ _ h1]
      simp only [if_true, E_run_map, fo_inL, E_pubOf, E_read1]
      rw [lo_some D p S j s x hl (f.held j hV)]
      simp only [keepO, keep_same _ (show (bl.c 0).isSome by rw [c0]; rfl), c0, Option.map_some, Option.isSome_some, if_true]
      have pt : ∀ j', ps j' = some u → put ps j (some u) j' = some u := fun j' w => by unfold put; split; rfl; exact w
      refine g _ _ ⟨⟨{ f with }, h1, fun j' => ?_⟩, fun _ => if_pos rfl, fun j' z w => pt j' (z w)⟩
      show put ps j (some u) j' = none ∨ put ps j (some u) j' = some u
      unfold put; split; exact .inr rfl; exact h2 j'
    · rw [if_neg (by simp [z]), E_ret]; simp only [put_id]
      exact g _ _ ⟨⟨f, h1, h2⟩, fun _ => z, fun _ => id⟩

theorem do_opn {r : Req Pt L X O} (hQ : Q r.W) (hG : r.G = [0]) (hr : Lin K r.G r.fn) {j} (hj : j ∈ r.W) (n : cor j = false → nw j = true)
    {V : List Pt} (hV : j ∈ V) {u : Pb × X} (a : TS Pt Pb L X O S.σ) (h : Fixed p key has W V y x n₀ a ∧ ∀ j ∈ r.W, cor j = false → a.1 j = some u) :
    let Dn := fun j (a : TS Pt Pb L X O S.σ) => cor j = false → a.2.1.1.1.Asked j (tr true r)
    Sure (top e D p cor nw Q quo cap S) (call (.inl (.opn j r))) a fun _ a' =>
      (Fixed p key has W V y x n₀ a' ∧ ∀ j ∈ r.W, cor j = false → a'.1 j = some u) ∧ Dn j a' ∧ ∀ j', Dn j' a → Dn j' a' := by
  obtain ⟨ps, ⟨⟨bl, nn⟩, ⟨o, hl⟩, s⟩, tg⟩ := a
  intro Dn c G g
  rw [E_call, top_hon]
  dsimp only [who]; simp only [above]
  cases hc : cor j with
  | true => rw [if_neg (by simp), E_ret]; exact g _ _ ⟨h, fun z => (by rw [hc] at z; cases z), fun _ => id⟩
  | false =>
    obtain ⟨f, h1⟩ := h
    have c0 : bl.c 0 = some (p, x) := f.c0
    obtain rfl : o = some x := f.mask
    have z : ps j = some u := h1 j hj hc
    rw [if_pos ⟨rfl, hj, hQ, hr⟩, if_neg (c := nw j = true ∧ ps j = none ∧ 0 ∈ r.G) (by simp [z]), n hc, E_call, box_opn, if_pos ⟨hc, hj, hQ, tr_lin hr⟩,
      show (tr true r).G = [0] by simp [tr, hG, up], E_readAll_cons, lo_some D p S j s x hl (f.held j hV)]
    simp only [keepO, keep_same _ (show (bl.c 0).isSome by rw [c0]; rfl), c0, Option.map_some, Option.isSome_some, if_true, readAll, E_ret]
    exact g _ _ ⟨⟨{ f with }, h1⟩, fun _ => ⟨_, List.mem_cons_self⟩, fun j' z w => (z w).imp fun _ => List.mem_cons_of_mem _⟩

include hS in
theorem handover_sure (hD : D.mass = 1) (hW : Q W) (old : ∀ j ∈ W, cor j = false → nw j = false) (one : ∃ j ∈ W, cor j = false)
    {r : Req Pt L X O} (hQ : Q r.W) (new : ∀ j ∈ r.W, cor j = false → nw j = true) (hG : r.G = [0]) (hr : Lin K r.G r.fn)
    {i} (hi : i ∈ r.W) (hc : cor i = false) (hq : quo W W ∧ quo r.W r.W)
    (hn : Arr.Within cap ((honest cor W).length + (honest cor r.W).length)) (s : S.σ) :
    Sure (top e D p cor nw Q quo cap S) (handover give e W r i) (fun _ => none, (((⟨fun _ => none, [], []⟩, 0), ((none, []), s)), []))
      fun o _ => o = some ((key s).1, r.fn fun _ => (key s).2) := by
  generalize hy : key s = y
  refine (sure_each (Early p key y) (fun j a => has a.2.1.2.2 j) W ?_ _ ⟨rfl, rfl, .inl rfl, rfl, hy, rfl⟩).bind ?_
  · rintro j _ ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ h
    obtain ⟨c, t, u, v, w, z⟩ := hS.give s j
    exact .det (fun G => (top_src e D p cor nw Q quo cap S ps ma s tg _ _ G).trans (u _)) ⟨{ h with k := v.trans h.k }, w, z⟩
  rintro _ a ⟨h, h1, -⟩
  refine (sure_each (fun a => Early p key y a ∧ ∀ j ∈ W, has a.2.1.2.2 j) (fun j a => j ∈ a.2.1.2.1.2) (W ++ r.W)
    (fun j _ ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ h => .det (top_hold e D p cor nw Q quo cap S ps ma s tg _ j)
      ⟨⟨{ h.1 with }, h.2⟩, List.mem_cons_self, fun _ => List.mem_cons_of_mem _⟩) a ⟨h, h1⟩).bind ?_
  rintro _ a ⟨h, h1, -⟩
  refine (sure_each _ _ W (fun j hj => do_deal hS hD hW hj (old j hj) (List.mem_append_left _ hj)) a ⟨h.1, h.2, h1⟩).bind ?_
  rintro _ ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ ⟨⟨h, h1, h2⟩, h3, -⟩
  obtain ⟨j0, m0, c0⟩ := one
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h3 j0 m0 c0).2.1
  obtain rfl : nn = 0 := h.n
  have mem : ∀ {V j} {ρ : Req Pt (RL Pt L X O) X O} {l}, j ∈ V → cor j = false → (j, ρ) ∈ (honest cor V).map (·, ρ) ++ l :=
    fun m c => List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, by simp [c]⟩, rfl⟩)
  intro c G g
  rw [E_ask, top_send e D p cor nw Q quo cap S ps bl 0 ma s tg (r := rq e W) (V := W) rfl hq.1 m0 c0
    (fun j m c => (h3 j m c).1) fun q z => by have := hn q z; show 0 + (honest cor W).length ≤ q; omega]
  refine Sure.bind (sure_each _ _ W (fun j hj => do_tell (e := e) (V := W ++ r.W) (x := x) (n₀ := 0 + (honest cor W).length) hS hj (old j hj))
    (ps, (((⟨bl.c, bl.log, (honest cor W).map (·, rq e W) ++ bl.allowed⟩, 0 + (honest cor W).length), (ma, s)), tg))
    ⟨⟨(h3 j0 m0 c0).2.2, h.c0.trans (by rw [hx]; rfl), hx, h1, h2, rfl⟩, h.ps, fun j => mem, fun t m => by rw [show tg = [] from h.tg] at m; cases m⟩) ?_ c G g
  rintro _ ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ ⟨⟨f, h1, -, h2⟩, h3, -⟩
  refine Sure.ask (.det (P := fun b t => b = .inr (.inr (.inr tg)) ∧ t = (ps, (((bl, nn), (ma, s)), tg)))
    (top_tags e D p cor nw Q quo cap S ps tg _) ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  obtain _ | ⟨⟨j1, t1⟩, tg⟩ := tg
  · exact nomatch h3 j0 m0 c0
  obtain rfl : t1 = _ := h2 _ List.mem_cons_self
  refine (sure_each _ _ r.W (fun j hj => do_take (u := (y.1, sub K y.2 x)) hW (new j hj) (List.mem_append_right _ hj)) _
    ⟨f, fun j m => (Bool.eq_false_or_eq_true (cor j)).imp_right (h3 j m), fun j => .inl (congrFun h1 j)⟩).bind ?_
  rintro _ a ⟨⟨f, -⟩, h1, -⟩
  refine (sure_each _ _ r.W (fun j hj => do_opn hQ hG hr hj (new j hj) (List.mem_append_right _ hj)) a ⟨f, h1⟩).bind ?_
  rintro _ ⟨ps, ⟨⟨bl, nn⟩, ma, s⟩, tg⟩ ⟨⟨f, h1⟩, h2, -⟩ c G g
  have z : ps i = _ := h1 i hi hc
  have c0 : bl.c 0 = some (p, x) := f.c0
  obtain rfl : nn = _ := f.n
  rw [E_ask, top_send e D p cor nw Q quo cap S ps bl _ ma s tg (r := tr true r) (V := r.W) rfl hq.2 hi hc h2 (by rw [Nat.zero_add]; exact hn), E_ask, top_hon]
  dsimp only [who]
  simp only [above, new i hi hc, and_self, if_true, E_ret, z, Option.map_some, E_ask, top_hon, E_run_map, E_call, who]
  rw [box_get, if_pos (mem hi hc)]
  refine g _ _ (congrArg (fun v => some (y.1, v)) ?_)
  show r.fn _ + shiftBy K true _ r = _
  unfold shiftBy
  rw [if_pos ⟨rfl, by simp [hG]⟩, ← Lin.add hr]
  refine hr.reads _ _ fun g m => ?_
  obtain rfl : g = 0 := by simpa [hG] using m
  simp only [Cache.val, up, and_self, if_true, c0, at0, Option.map_some, Option.getD_some]
  exact add_sub' _ _
end phases

variable (e : Code K X O) {D : Dist X} (hD : D.mass = 1) (p : Pb) {cor nw : Pt → Bool} {Q : List Pt → Prop} {W : List Pt} {r : Req Pt L X O}
  {i : Pt} {quo : List Pt → List Pt → Prop} {cap : Option Nat}
/-- W is a set of old parties, and r asks a set of new parties for a linear map of the key. Each has an honest member, and the
network delivers to both. -/
structure Move (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor nw : Pt → Bool) (Q : List Pt → Prop) (quo : List Pt → List Pt → Prop)
    (cap : Option Nat) (W : List Pt) (r : Req Pt L X O) (i : Pt) : Prop where
  ok : Q W ∧ Q r.W
  old : ∀ j ∈ W, cor j = false → nw j = false
  new : ∀ j ∈ r.W, cor j = false → nw j = true
  one : ∃ j ∈ W, cor j = false
  hon : i ∈ r.W ∧ cor i = false
  lin : r.G = [0] ∧ Lin K [0] r.fn
  quo : quo W W ∧ quo r.W r.W
  cap : Arr.Within cap ((honest cor W).length + (honest cor r.W).length)
include hD
/-- **A resharing completes on any MPC layer R that delivers under a network ν**: the new party outputs the public data of the key
and the value of the map on the key. -/
theorem reshare_done {S : Src Pt Pb X A C} {give key has} (hS : Keyed S give key has) (h : Move K cor nw Q quo cap W r i) {A' C' : Type}
    {δ : Rat} {R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A' C'} {ν}
    (hν : Le δ ((Arr.fair (linBox K cor Q) quo cap).on ((masked D p).on S)) (Simu.on ν R)) :
    Close δ (S.init.map fun s => some ((key s).1, r.fn fun _ => (key s).2))
      ((((ν.left _ _).right _ _).absorb (handover give e W r i)).out (withResh e cor nw Q R).sys) := by
  refine ((Close.trans (δ := 0) (fun G _ => ?_) (Realizes.under (reshare e cor nw Q) (Realizes.parL hν (tags cor)) _ _)).congr
    (Eqv.refl _) (out_absorb _ _ _)).mono (le_of_eq' (Rat.zero_add δ))
  rw [Rat.add_zero, E_out, E_map]
  refine le2 rfl ((E_map _ _ _).trans ((E_bind _ _ _).trans ((E_map2 _ _ _ _).trans (E_congr _ fun _ =>
    (E_map _ _ _).trans (E_pure _ _))))) (E_mono _ fun s => ?_)
  exact handover_sure hS hD h.ok.1 h.old h.one h.ok.2 h.new h.lin.1 (h.lin.1 ▸ h.lin.2) h.hon.1 h.hon.2 h.quo h.cap s _ (fun x => G x.1)
    fun _ _ z => z ▸ Rat.le_refl

end Frm.Key
