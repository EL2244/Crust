import Frm.LssTagFit
namespace Frm.Tag
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Z I M Ky T H B A C H' B' N D σ : Type} [CommRing K] [Mod K T]

/-- The number of a message of j with the payload x. -/
noncomputable def pos : List (Pt × Z) → Pt → Z → Nat
  | [], _, _ => 0
  | e :: l, j, x => if e = (j, x) then cnt l j else pos l j x
variable (K) (c : Code Z I M Ky T) (cor : Pt → Bool)
/-- The tag of j for the receiver k on x: computed from the key and value if j is corrupt, and read otherwise. -/
noncomputable def tagOf (l : List (Pt × Z)) (k j : Pt) (x : Z) : Prog (MA Pt I) (MC Pt Z Ky T) (Nat × T) :=
  if cor j then .ask (.key (j, k, c.ix x, 0)) fun a => match a with
    | .key (some y) => .ret (0, c.mac y.1 (c.ms x) + y.2)
    | _ => Prog.fail
  else .ask (.tag j k (pos l j x)) fun a => match a with
    | .tag (some t) => .ret (pos l j x, t)
    | _ => Prog.fail
noncomputable def fetch (l : List (Pt × Z)) (k : Pt) (x : Pt → Z) : List Pt → Prog (MA Pt I) (MC Pt Z Ky T) (Pt → Nat × T)
  | [] => .ret fun _ => (0, 0)
  | j :: js => (tagOf K c cor l k j (x j)).bind fun y => (fetch l k x js).map fun tg => put tg j y
def readLog : Prog (MA Pt I) (MC Pt Z Ky T) (List (Pt × Z)) := .ask .log fun a => match a with | .log l => .ret l | _ => Prog.fail
/-- The receiver is honest and each honest sender has sent its payload. -/
def Ready (s : Shape Pt Z N D) (l : List (Pt × Z)) (q : N) (k : Pt) : Prop :=
  cor k = false ∧ ∀ j ∈ s.snd q, cor j = true ∨ (j, s.pay q j) ∈ l
noncomputable def bringStep (s : Shape Pt Z N D) (A C : Type) (_ : Unit) : N ⊕ (A ⊕ Unit) →
    Prog ((N × (Pt → Nat × T)) ⊕ (A ⊕ MA Pt I)) (D ⊕ (C ⊕ MC Pt Z Ky T)) ((D ⊕ (C ⊕ List (Pt × Z))) × Unit)
  | .inl q => match s.rcv q with
    | none => (inL (call (q, fun _ => (0, 0)))).map fun y => (.inl y, ())
    | some k => (inR (inR readLog)).bind fun l => if Ready cor s l q k then
        (inR (inR (fetch K c cor l k (s.pay q) (s.snd q)))).bind fun tg => (inL (call (q, tg))).map fun y => (.inl y, ())
      else .ret (.inl s.no, ())
  | .inr (.inl a) => (inR (inL (call a))).map fun y => (.inr (.inl y), ())
  | .inr (.inr _) => (inR (inR readLog)).map fun l => (.inr (.inr l), ())
/-- **The network that brings the tags**: it reads those of honest senders, computes those of corrupt senders, and delivers. -/
noncomputable def bring (s : Shape Pt Z N D) (A C : Type) :
    Simu (N ⊕ (A ⊕ Unit)) (D ⊕ (C ⊕ List (Pt × Z))) ((N × (Pt → Nat × T)) ⊕ (A ⊕ MA Pt I)) (D ⊕ (C ⊕ MC Pt Z Ky T)) :=
  ⟨Unit, (), bringStep K c cor s A C⟩
/-- Over ideal tags and the step st, in the states J that π keeps to, π refuses a delivery that is not ready and changes nothing. -/
structure Refuses (π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)) (s : Shape Pt Z N D) (st : Step σ H B) (J : π.τ → Prop) : Prop where
  init : J π.t0
  hon : ∀ t q, J t → Always (fun r => J r.2) (π.hon t q)
  net : ∀ t q, J t → Always (fun r => J r.2) (π.net t q)
  no : ∀ t q y l k, J t → s.rcv q = some k → ¬ Ready cor s l q k → ∀ G,
    ((π.net t q).run (both st (tgH cor)) (y, l)).E G = G ((s.no, t), (y, l))

variable {K c cor} {d : Dist T}
theorem nth_pos {l : List (Pt × Z)} {j x} (h : (j, x) ∈ l) : nth l j (pos l j x) = some x := by
  induction l with
  | nil => cases h
  | cons e l ih =>
    unfold pos
    split
    · rename_i y; subst y; simp only [nth, and_self, if_true]
    · rename_i y
      have := ih ((List.mem_cons.1 h).resolve_left fun z => y z.symm)
      exact (Keeps.cons l e).1 _ _ _ this
def Valid (K : Type) [CommRing K] [Mod K T] (c : Code Z I M Ky T) (a : Keys Pt Ky) (b : Tab Pt I T) (k j : Pt) (x : Z) (y : Nat × T) : Prop :=
  (b (j, k, c.ix x, y.1)).isSome ∧ y.2 = c.mac (a j k) (c.ms x) + Tab.at K b (j, k, c.ix x, y.1)
theorem Valid.ext {a : Keys Pt Ky} {b b' : Tab Pt I T} {k j x y} (h : Valid K c a b k j x y) (e : Ext b b') : Valid K c a b' k j x y :=
  ⟨e.some h.1, by unfold Tab.at; rw [e _ h.1]; exact h.2⟩
theorem le_draw (hd : d.mass = 1) (b : Tab Pt I T) (p) {v : Rat} {G : Tab Pt I T → Rat}
    (h : ∀ b', Ext b b' → (b' p).isSome → v ≤ G b') : v ≤ (draw d b p).E G := by
  have := E_mono_supp (d := draw d b p) (f := fun _ => v) (g := G) fun b' s =>
    h b' (draw_supp s).1 ((draw_supp s).2.1 p (List.mem_singleton.2 rfl))
  rwa [E_const, draw_mass hd, Rat.one_mul] at this
theorem le_fetch (hd : d.mass = 1) (a : Keys Pt Ky) (l : List (Pt × Z)) (k : Pt) (x : Pt → Z) : ∀ (js : List Pt) (b : Tab Pt I T),
    (∀ j ∈ js, cor j = true ∨ (j, x j) ∈ l) → ∀ (v : Rat) (G : _ → Rat),
    (∀ tg b', Ext b b' → (∀ j ∈ js, Valid K c a b' k j (x j) (tg j)) → v ≤ G (tg, (a, b', l))) →
    v ≤ ((fetch K c cor l k x js).run (mA K c cor d) (a, b, l)).E G
  | [], b, _, v, G, h => by rw [fetch, E_ret]; exact h _ b (Ext.refl _) nofun
  | j :: js, b, hj, v, G, h => by
    have rest : ∀ y b1, Ext b b1 → Valid K c a b1 k j (x j) y →
        v ≤ (((fetch K c cor l k x js).map fun tg => put tg j y).run (mA K c cor d) (a, b1, l)).E G := fun y b1 e w => by
      rw [E_run_map]
      refine le_fetch hd a l k x js b1 (fun i m => hj i (List.mem_cons_of_mem _ m)) v _ fun tg b' e' w' => h _ b' (e.trans e') fun i m => ?_
      by_cases z : i = j
      · subst z; rw [put_self]; exact w.ext e'
      · rw [put_ne _ _ z]; exact w' i ((List.mem_cons.1 m).resolve_left z)
    rw [fetch, E_run_bind, tagOf]
    split
    · rename_i o
      simp only [E_ask, mA, o, true_or, if_true, E_map, E_ret]
      exact le_draw hd _ _ fun b1 e w => rest _ b1 e ⟨w, rfl⟩
    · rename_i o
      simp only [E_ask, mA, nth_pos ((hj j (List.mem_cons_self ..)).resolve_left o), E_map, E_ret]
      exact le_draw hd _ _ fun b1 e w => rest _ b1 e ⟨w, rfl⟩
theorem E_verified (a : Keys Pt Ky) (b : Tab Pt I T) (l : List (Pt × Z)) (k : Pt) (x : Pt → Z) (tg : Pt → Nat × T) :
    ∀ js : List Pt, (∀ j ∈ js, Valid K c a b k j (x j) (tg j)) → ∀ G,
      ((verifyEach k x tg js).run (mH K c d) (a, b, l)).E G = G (true, (a, b, l))
  | [], _, G => E_ret ..
  | j :: js, h, G => by
    have w := h j (List.mem_cons_self ..)
    simp only [verifyEach, E_ask, mH, E_map]
    rw [E_draw_some (Option.isSome_iff_ne_none.1 w.1), decide_eq_true w.2]
    exact E_verified a b l k x tg js (fun i m => h i (List.mem_cons_of_mem _ m)) G
theorem E_readLog (s : MS Pt Z I Ky T) (G) : ((readLog (I := I)).run (mA K c cor d) s).E G = G (s.2.2, s) := by
  simp only [readLog, E_ask, mA, E_pure, E_ret]

theorem bring_adv (hd : d.mass = 1) {τ : Type} {s : Shape Pt Z N D} (net : τ → N → Prog (H ⊕ TgH Pt Z) (B ⊕ Bool) (D × τ))
    (st : Step σ H B) (ad : Step σ A C)
    (fit : ∀ t q, Asks (fun y => ∀ j x, y = .inr (.check j x) → s.rcv q ≠ none ∧ j ∈ s.snd q ∧ x = s.pay q j) (net t q))
    {J : τ → Prop} (keep : ∀ t q, J t → Always (fun r => J r.2) (net t q))
    (ref : ∀ t q y l k, J t → s.rcv q = some k → ¬ Ready cor s l q k → ∀ G, ((net t q).run (both st (tgH cor)) (y, l)).E G = G ((s.no, t), (y, l)))
    (net' : τ → N × (Pt → Nat × T) → Prog (H ⊕ MH Pt Z T) (B ⊕ Bool) (D × τ))
    (e : ∀ t q, net' t q = match s.rcv q.1 with
      | none => pass (net t q.1)
      | some k => if cor k then .ret (s.no, t) else
        (inR (verifyEach k (s.pay q.1) q.2 (s.snd q.1))).bind fun b => if b then pass (net t q.1) else .ret (s.no, t))
    (t : τ) (jt : J t) (y : σ) (a : Keys Pt Ky) (b : Tab Pt I T) (l : List (Pt × Z)) (q) (f : _ → Rat) (f' : _ → Rat)
    (hf : ∀ o t y b l, J t → f (o, (t, (y, l))) ≤ f' ((o, ()), (t, (y, (a, b, l))))) :
    (onAdv net (both st (tgH cor)) (both ad tgA) (t, (y, l)) q).E f ≤
      ((bringStep K c cor s A C () q).run (onAdv net' (both st (mH K c d)) (both ad (mA K c cor d))) (t, (y, (a, b, l)))).E f' := by
  rcases q with q | q | q
  · have go : ∀ b tg, (∀ j x, s.rcv q ≠ none ∧ j ∈ s.snd q ∧ x = s.pay q j → cor j = true ∨ (j, x) ∈ l) →
        (∀ G, ((net' t (q, tg)).run (both st (mH K c d)) (y, (a, b, l))).E G = ((pass (net t q)).run (both st (mH K c d)) (y, (a, b, l))).E G) →
        (onAdv net (both st (tgH cor)) (both ad tgA) (t, (y, l)) (.inl q)).E f ≤
        (((inL (call (q, tg))).map fun o => ((.inl o : D ⊕ (C ⊕ List (Pt × Z))), ())).run
          (onAdv net' (both st (mH K c d)) (both ad (mA K c cor d))) (t, (y, (a, b, l)))).E f' := fun b tg ok h => by
      simp only [E_run_map, inL, call, E_ask, onAdv, wrap, E_map, E_ret]
      rw [h, pass_run st a b (l₀ := l) (fun j x w => ok j x (w j x rfl)) _ (fit t q) y l fun _ m => m]
      exact (keep t q jt).mono_run _ _ fun r j => hf _ _ _ _ _ j
    simp only [bringStep]
    cases hr : s.rcv q with
    | none => exact go b _ (fun j x w => absurd hr w.1) fun G => by simp only [e, hr]
    | some k =>
      simp only [E_run_bind, E_onAdvR, E_bothR, E_readLog]
      split
      · rename_i rd
        simp only [E_run_bind, E_onAdvR, E_bothR]
        refine le_fetch hd a l k _ _ b rd.2 _ _ fun tg b' _ w => go b' tg (fun j x z => z.2.2 ▸ rd.2 j z.2.1) fun G => ?_
        simp only [e, hr, rd.1, Bool.false_eq_true, if_false, E_run_bind, E_bothR, E_verified a b' l k _ tg _ w, if_true]
      · rename_i rd
        simp only [onAdv, wrap, E_map, ref t q y l k jt hr rd, E_ret]
        exact hf _ _ _ _ _ jt
  · simp only [bringStep, E_run_map, E_onAdvR, E_bothL, E_call]
    simp only [onAdv, both, E_map]
    exact E_mono _ fun r => hf _ _ _ _ _ jt
  · simp only [bringStep, E_run_map, E_onAdvR, E_bothR, E_readLog]
    simp only [onAdv, both, tgA, E_map, E_pure]
    exact hf _ _ _ _ _ jt

/-- **Tags from dealt keys serve**: with the network that brings the tags, the parties do all that they do over ideal tags. -/
theorem macs_serve {Ω : Dist (Keys Pt Ky)} (hΩ : Ω.mass = 1) (hd : d.mass = 1) {π : Proto H' B' N D (H ⊕ TgH Pt Z) (B ⊕ Bool)}
    {s : Shape Pt Z N D} (hπ : Fits π s) (Y : Res H B A C) {J} (hr : Refuses cor π s Y.hon J) :
    Realizes 0 (π.on (Y.par (tags cor Z))) (bring K c cor s A C) ((withMacs cor π s).on (Y.par (macs K c cor d Ω))) := by
  refine Le.of_sim (R := π.on (Y.par (tags cor Z))) (R' := (bring K c cor s A C).on ((withMacs cor π s).on (Y.par (macs K c cor d Ω))))
    (fun u u' => J u.1 ∧ ∃ a b, u' = ((), (u.1, (u.2.1, (a, b, u.2.2))))) (fun f f' hf _ => ?_) (fun u u' q h f f' hf _ => ?_)
    fun u u' q h f f' hf _ => ?_
  · simp only [E_map, E_bind]
    exact E_mono _ fun y => Rat.le_trans (le_of_eq' (E_pure _ _)) (le_E hΩ fun a => hf _ _ ⟨hr.init, a, _, rfl⟩)
  · obtain ⟨jt, a, b, rfl⟩ := h
    obtain ⟨t, y, l⟩ := u
    refine Rat.le_trans (le_of_eq' (E_wrap ..)) (Rat.le_trans ?_ (le_of_eq' ((E_map ..).trans (E_wrap ..)).symm))
    rw [par_hon, par_hon]
    exact Rat.le_trans ((hr.hon t q jt).mono_run _ _ fun r j => hf _ _ _ ⟨j, a, b, rfl⟩) (le_of_eq' (pass_run (c := c) (cor := cor) (d := d) Y.hon a b (l₀ := l)
      (fun j x w => absurd rfl (w j x)) _ (hπ.hon t q) y l (fun _ m => m) fun r => f' (r.1.1, (), r.1.2, r.2)).symm)
  · obtain ⟨jt, a, b, rfl⟩ := h
    obtain ⟨t, y, l⟩ := u
    refine Rat.le_trans ?_ (le_of_eq' (E_wrap ..).symm)
    rw [on_adv, on_adv, par_hon, par_hon, par_adv, par_adv]
    exact bring_adv hd π.net Y.hon Y.adv hπ.net hr.net hr.no (withMacs cor π s).net (fun _ _ => rfl) t jt y a b l q f _
      fun o t y b l j => hf _ _ _ ⟨j, a, b, rfl⟩

end Frm.Tag
