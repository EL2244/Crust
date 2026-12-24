import Frm.GatMutProd
import Frm.DlLive
import Frm.DlLayers
namespace Frm.Mut
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl
set_option linter.unusedSectionVars false

section
variable {H B A C A' C' K T : Type}
theorem E_before (R : Res H B A C) (P₀ : Prog A C Unit) (pre : Prog H B Unit) (P : Prog A C K) (post : Prog H B (Option K)) :
    (((inR P₀).bind fun _ => guessIn pre P post).out R.sys).E ind = R.init.E fun z => (P₀.run R.adv z).E fun w =>
      (pre.run R.hon w.2).E fun r => (P.run R.adv r.2).E fun y => (post.run R.hon y.2).E fun o => ind (decide (o.1 = some y.1)) := by
  refine (E_out _ _ _).trans (E_congr _ fun z => ?_)
  rw [E_run_bind, run_inR]
  exact E_congr _ fun w => run_guess R pre P post w.2
theorem hidden_before (σ : Simu A' C' A C) (I : Res H B A C) {u : List K} (hn : u.Nodup) (Good : K → T → I.σ → Prop) (k : T → A → C × T)
    (kp : T → T) (s0 : T) {pre : Prog H B Unit} {post : Prog H B (Option K)}
    (h0 : ∀ (F : I.σ → Rat) (g : K → Rat), (∀ x z, Good x s0 z → F z ≤ g x) → I.init.E F ≤ (unif u).E g)
    (h1 : ∀ x s z, Good x s z → ∃ z', Good x (kp s) z' ∧ ∀ G, (pre.run I.hon z).E G = G ((), z'))
    (hA : ∀ x s z a, Good x s z → ∃ z', Good x (k s a).2 z' ∧ ∀ G, (I.adv z a).E G = G ((k s a).1, z'))
    (hP : ∀ x s z y, Good x s z → (post.run I.hon z).E (fun o => ind (decide (o.1 = some y))) ≤ ind (decide (x = y)))
    (P₀ : Prog A' C' Unit) (P : Prog A' C' K) :
    (((inR P₀).bind fun _ => guessIn pre P post).out (σ.on I).sys).E ind ≤ (u.length : Rat)⁻¹ := by
  let st : Step T A C := fun s a => .pure (k s a)
  have step : ∀ x (a : σ.τ × I.σ) (b : σ.τ × T) q, (a.1 = b.1 ∧ Good x b.2 a.2) → ∀ (f : C' × (σ.τ × I.σ) → Rat) (f' : C' × (σ.τ × T) → Rat),
      (∀ c t t', (t.1 = t'.1 ∧ Good x t'.2 t.2) → f (c, t) ≤ f' (c, t')) → (∀ r, 0 ≤ f' r) →
      (wrap σ.step I.adv a q).E f ≤ (wrap σ.step st b q).E f' := fun x ⟨t, z⟩ ⟨_, s⟩ q ⟨e, h⟩ f f' hf h0 => by
    cases e
    rw [E_wrap, E_wrap]
    refine run_sim (fun z s => Good x s z) (fun z s a h f f' hf _ => ?_) _ _ _ h _ _ (fun _ _ _ h => hf _ _ _ ⟨rfl, h⟩) fun _ => h0 _
    obtain ⟨z', g, e⟩ := hA x s z a h
    rw [e]; exact Rat.le_trans (hf _ _ _ g) (le_of_eq' (E_pure _ _).symm)
  rw [E_before]
  refine Rat.le_trans (le_of_eq' (E_map _ _ _)) (Rat.le_trans (h0 _ (fun x => (P₀.run (wrap σ.step st) (σ.t0, s0)).E fun r =>
    (P.run (wrap σ.step st) (r.2.1, kp r.2.2)).E fun y => ind (decide (x = y.1))) fun x z h => ?_) ?_)
  · refine run_sim _ (step x) P₀ (σ.t0, z) (σ.t0, s0) ⟨rfl, h⟩ _ _ (fun _ ⟨t, z⟩ ⟨_, s⟩ ⟨e, h⟩ => ?_)
      fun _ => E_nonneg _ fun _ => ind_nonneg _
    cases e
    obtain ⟨z', g, e⟩ := h1 x s z h
    refine Rat.le_trans (le_of_eq' ((on_hon σ I pre t z _).trans (e _))) ?_
    refine run_sim _ (step x) P (t, z') (t, kp s) ⟨rfl, g⟩ _ _ (fun y ⟨t, z⟩ b h => ?_) fun _ => ind_nonneg _
    exact Rat.le_trans (le_of_eq' (on_hon σ I post t z _)) (hP x _ z y h.2)
  · rw [E_comm]
    refine E_le_const _ (natInv_nonneg _) fun r _ => ?_
    rw [E_comm]
    refine E_le_const _ (natInv_nonneg _) fun y _ => ?_
    have := Rat.mul_le_mul_of_nonneg_left (Mac.point_le hn y.1) (natInv_nonneg u.length)
    rw [E_unif]; rwa [Rat.mul_one] at this
end

variable {Pt K L : Type} [Field K]
abbrev Made (K : Type) := K × (Nat → Bool)
def mH' : Step (Made K) (Pt × Nat) (Option (K × K)) := fun s q => .pure (if s.2 q.2 = true then some (pw s.1 q.2) else none, s)
noncomputable def mA : Step (Made K) Nat Unit := fun s g => .pure ((), (s.1, put s.2 g true))
/-- Record 0 holds a value x, uniform on u, and all other records hold 0. The public data are x. The call g creates record g. -/
noncomputable def made (Pt : Type) (u : List K) : Src Pt K K Nat Unit := ⟨Made K, (unif u).map fun x => (x, fun _ => false), mH', mA⟩
noncomputable def madeBorn (Pt : Type) (u : List K) : Born (made Pt u).init (made Pt u).hon (made Pt u).adv where
  entry (s : Made K) g := some (pw s.1 g)
  val (s : Made K) g := some (pw s.1 g).2
  Live (s : Made K) g := s.2 g = true
  born g _ := some g
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start s g h := by obtain ⟨x, _, rfl⟩ := supp_map h; exact nofun
  read s i g _ := ⟨_, rfl, fun z e => by split at e; exact ⟨e, ‹_›⟩; cases e⟩
  keep s a r g z h e := by cases supp_pure h; exact e
  live s a r g h e := by
    cases supp_pure h
    by_cases k : g = a
    · exact .inr (congrArg some k.symm)
    · exact .inl ((put_ne s.2 true k).symm.trans e)
  link s g z e := by cases e; rfl
  stay s a r g z h e := by cases supp_pure h; exact e
  fixed _ _ _ _ _ _ := rfl

variable (cor : Pt → Bool) (Q' : GReq Pt L K K → Prop) (lab : L) (W : List Pt)
noncomputable def nil (s : (Nat → Bool) × GL Pt L K K) : JA Pt L K K Nat → JC Pt L K K Unit × ((Nat → Bool) × GL Pt L K K)
  | .inl (.inl .log) => (.inl (.inl (.log [])), s)
  | .inl (.inl (.allow ..)) => (.inl (.inl (.bit false)), s)
  | .inl (.inr .log) => (.inl (.inr (.log s.2)), s)
  | .inl (.inr (.look r)) => (.inl (.inr (.val (if AllAsked cor s.2 r then some 0 else none))), s)
  | .inr g => (.inr (), (put s.1 g true, s.2))
theorem nil_adv {x : K} {mk} {b : BSt Pt K L K K} {gl : GL Pt L K K} (m : ∀ y ∈ gl, y.2 = prodSum lab W) (h1 : b.log = [])
    (h : Has (pw x) b.c) (a) (G) :
    (onAdv (gxN (qb cor) Q') mH' mA ((b, gl), (x, mk)) a).E G = G ((nil cor (mk, gl) a).1, ((b, gl), (x, (nil cor (mk, gl) a).2.1))) := by
  rcases a with ((_ | ⟨j, r⟩) | _ | r) | g
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_log, E_run_map, E_ret, h1, nil]
  · simp only [onAdv, E_map, E_wrap, gxN_l, bxN_allow, E_run_map, nil]
    rw [if_neg fun ⟨⟨_, m⟩, _⟩ => (by rw [h1] at m; cases m), E_ret]
  · simp only [onAdv, E_map, E_wrap, gxN_log, E_ret, nil]
  · simp only [onAdv, E_map, E_wrap, gxN_look, E_ret, nil]
    by_cases e : AllAsked cor gl r
    · obtain ⟨j, a⟩ := e.1
      obtain rfl : r = prodSum lab W := m _ a
      have z : b.c.val 0 1 = 0 := by
        unfold Cache.val; cases w : b.c 1 with
        | none => rfl
        | some y => rw [h 1 y w]; rfl
      rw [if_pos ⟨e, nofun⟩, if_pos e, show (prodSum (K := K) lab W).r.fn (b.c.val 0) = 0 by show _ * b.c.val 0 1 = 0; rw [z]; grind]
    · rw [if_neg fun x => e x.1, if_neg e]
  · simp only [onAdv, E_map, mA, E_pure, nil]
theorem made_read {x : K} {c : Cache K K} (h : Has (pw x) c) (mk : Nat → Bool) (i : Pt) (g : Nat) (G) :
    ((read1 c i g).run mH' (x, mk)).E G = G (if mk g = true then (some x, c.keep g (pw x g)) else (none, c), (x, mk)) := by
  cases e : mk g <;> simp only [read1, E_ask, mH', E_pure, e, if_true, Bool.false_eq_true, if_false, E_ret, (h.keep g).2, Option.map_some]
theorem made_asks (x : K) (mk : Nat → Bool) : ∀ (l : List Pt) (b : BSt Pt K L K K) (gl : GL Pt L K K), Has (pw x) b.c →
    ∃ c, Has (pw x) c ∧ ∀ G, ((asks (l.map (·, prodSum lab W))).run (wrap (gxH (qb cor) Q') mH') ((b, gl), (x, mk))).E G =
      G ((), (({ b with c := c }, if mk 0 = true ∧ mk 1 = true then logOf (qb cor) Q' (l.map (·, prodSum lab W)) gl else gl), (x, mk)))
  | [], b, _, h => ⟨b.c, h, fun _ => by simp only [List.map_nil, asks, E_ret, logOf, ite_self]⟩
  | i :: l, b, gl, h => by
    by_cases ok : (qb (K := K) cor).cor i = false ∧ i ∈ (prodSum (K := K) lab W).r.W ∧ Q' (prodSum lab W) ∧ (prodSum (K := K) lab W).Ok (qb cor)
    · obtain ⟨c, a, e⟩ := made_asks x mk l { b with c := if mk 0 = true then (if mk 1 = true then
          (b.c.keep 0 (pw x 0)).keep 1 (pw x 1) else b.c.keep 0 (pw x 0)) else b.c }
        (if mk 0 = true ∧ mk 1 = true then (i, prodSum lab W) :: gl else gl) (by
          dsimp only; split
          · split
            · exact ((h.keep 0).1.keep 1).1
            · exact (h.keep 0).1
          · exact h)
      refine ⟨c, a, fun G => ?_⟩
      replace e := e G
      cases e0 : mk 0 <;> cases e1 : mk 1 <;>
      simp only [List.map_cons, asks, E_ask, E_wrap, gxH_r, logOf, if_pos ok, E_run_map, show (prodSum (K := K) lab W).r.G = [0, 1] from rfl,
        readAll, E_run_bind, made_read h, made_read (h.keep 0).1, e0, e1, Option.isSome_some, Option.isSome_none, if_true, E_ret,
        Bool.false_eq_true, if_false, and_self, and_false, false_and] at e ⊢ <;> exact e
    · obtain ⟨c, a, e⟩ := made_asks x mk l b gl h
      exact ⟨c, a, fun G => by simp only [List.map_cons, asks, E_ask, E_wrap, gxH_r, logOf, if_neg ok, E_ret, e]⟩
theorem made_hides {A' C' : Type} (τ : Simu A' C' _ _) {u : List K} (hn : u.Nodup) (l : List Pt) (h : Pt) (P₀ : Prog A' C' Unit)
    (P : Prog A' C' K) : (((inR P₀).bind fun _ => guessIn (asks (l.map (·, prodSum lab W))) P (reveal h)).out
      (τ.on ((qbox cor (0 : K) Q').on (made Pt u))).sys).E ind ≤ (u.length : Rat)⁻¹ := by
  refine hidden_before τ ((qbox cor (0 : K) Q').on (made Pt u)) hn
    (fun x s z => ∃ b : BSt Pt K L K K, z = ((b, s.2), (x, s.1)) ∧ b.log = [] ∧ Has (pw x) b.c ∧ ∀ y ∈ s.2, y.2 = prodSum lab W) (nil cor)
    (fun s => (s.1, if s.1 0 = true ∧ s.1 1 = true then logOf (qb cor) Q' (l.map (·, prodSum lab W)) s.2 else s.2)) (fun _ => false, [])
    (fun F g k => ?_) ?_ ?_ ?_ P₀ P
  · exact Rat.le_trans (le_of_eq' ((E_map _ _ _).trans (E_map (fun x => ((x, fun _ => false) : Made K)) (unif u) _)))
      (E_mono _ fun x => k x _ ⟨_, rfl, rfl, nofun, nofun⟩)
  · rintro x ⟨mk, gl⟩ _ ⟨b, rfl, h1, h2, h3⟩
    obtain ⟨c, a, e⟩ := made_asks cor Q' lab W x mk l b gl h2
    refine ⟨_, ⟨{ b with c := c }, rfl, h1, a, fun y m => ?_⟩, e⟩
    dsimp only at m; split at m
    · refine (mem_logOf _ _ _ _ y m).elim (fun m => ?_) (h3 y)
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; rfl
    · exact h3 y m
  · rintro x ⟨mk, gl⟩ _ a ⟨b, rfl, h1, h2, h3⟩
    have e : (nil cor (mk, gl) a).2.2 = gl := by rcases a with ((_ | _) | _ | _) | _ <;> rfl
    refine ⟨((b, gl), (x, (nil cor (mk, gl) a).2.1)), ⟨b, by rw [e]; rfl, h1, h2, by rw [e]; exact h3⟩, fun G => ?_⟩
    rw [on_adv]; exact nil_adv cor Q' lab W h3 h1 h2 a G
  · rintro x ⟨mk, gl⟩ _ y ⟨b, rfl, h1, h2, h3⟩
    show ((reveal h).run (wrap (gxH (qb cor) Q') mH') ((b, gl), (x, mk))).E (fun o => ind (decide (o.1 = some y))) ≤ _
    cases e : mk 0 <;>
      simp only [reveal, E_ask, E_wrap, gxH_l, bxH_info, E_run_map, made_read h2, e, E_ret, if_true, Bool.false_eq_true, if_false]
    · exact Mac.ind_imp nofun
    · exact Mac.ind_imp Option.some.inj

abbrev DA (Pt L K : Type) := (Pt × GReq Pt L K K) ⊕ (((Nat × Pt) ⊕ Nat) ⊕ Naming Pt L K K)
abbrev DC (Pt K : Type) := Option K ⊕ ((Option (Pt → K) ⊕ Unit) ⊕ Unit)
/-- Create records 0 and 1. -/
def create : Prog (DA Pt L K) (DC Pt K) Unit := .ask (.inr (.inl (.inr 0))) fun _ => .ask (.inr (.inl (.inr 1))) fun _ => .ret ()
/-- Read the shares of record g from the parties of the list. -/
noncomputable def sharesOf (g : Nat) : List Pt → Prog (DA Pt L K) (DC Pt K) (Pt → K)
  | [] => .ret fun _ => 0
  | c :: l => .ask (.inr (.inl (.inl (g, c)))) fun a => (sharesOf g l).map fun s =>
      put s c (match a with | .inr (.inl (.inl (some e))) => e c | _ => 0)
/-- Read the shares a, b of the parties C and the sum m of the messages of the parties H, and compute φ a b m. -/
noncomputable def factor (H C : List Pt) (r : GReq Pt L K K) (φ : (Pt → K) → (Pt → K) → K → K) : Prog (DA Pt L K) (DC Pt K) K :=
  (sharesOf 0 C).bind fun a => (sharesOf 1 C).bind fun b => (collect r H).map (φ a b)
variable {cor Q' lab W} {f : Nat} {pt inv : Pt → K} {C : List Pt} {co : List Pt → Pt × Pt → K} {u : List K} {U : Dist (Nat → K)} {d : Dist K}
noncomputable def dA (f : Nat) (pt inv : Pt → K) (cor : Pt → Bool) (U : Dist (Nat → K)) (u : List K) :
    Step (Made K × Co K) ((Nat × Pt) ⊕ Nat) (Option (Pt → K) ⊕ Unit) := Dl.gA (sham f pt inv []) cor (fun _ => U) (madeBorn Pt u)
theorem dA_new (x : K) (mk) (cs : Co K) (g : Nat) (n : cs g = none) (G) : (dA f pt inv cor U u ((x, mk), cs) (.inr g)).E G =
    U.E fun ρ => G (.inr (), ((x, put mk g true), put cs g (some ρ))) :=
  (E_bind (Dist.pure ((), ((x, put mk g true) : Made K))) _ _).trans ((E_pure _ _).trans ((E_map _ (ensure U cs g) _).trans (by
    rw [ensure, if_pos n, E_map])))
theorem dA_peek {c : Pt} (hc : cor c = true) (x : K) (mk) (cs : Co K) (g : Nat) {ρ} (n : cs g = some ρ) :
    dA f pt inv cor U u ((x, mk), cs) (.inl (g, c)) = .pure (.inl (some (plain (sham f pt inv []) (pw x g).2 ρ c)), ((x, mk), cs)) := by
  simp only [dA, Dl.gA, hc, if_true, n, Option.bind_some]; rfl
/-- The value at the point of i of the polynomial with constant term y and coefficients ρ. -/
abbrev ev (f : Nat) (pt inv : Pt → K) (y : K) (ρ : Nat → K) (i : Pt) : K := (sham f pt inv []).row 0 y ρ i
theorem plain_ev (y : K) (ρ : Nat → K) (i : Pt) : plain (sham f pt inv []) y ρ i i = ev f pt inv y ρ i :=
  if_pos (List.mem_singleton.2 rfl)
theorem E_sharesOf {τ H B : Type} (net : τ → Pt × GReq Pt L K K → Prog H B (Option K × τ)) (lo) (t : τ) (x : K) (mk) (cs : Co K) (p) (g : Nat) {ρ}
    (n : cs g = some ρ) : ∀ l : List Pt, (∀ j ∈ l, cor j = true) → ∃ s : Pt → K, (∀ j ∈ l, s j = ev f pt inv (pw x g).2 ρ j) ∧ ∀ G,
      ((sharesOf (L := L) g l).run (onAdv net lo (both (dA f pt inv cor U u) adAll)) (t, (((x, mk), cs), p))).E G =
        G (s, (t, (((x, mk), cs), p)))
  | [], _ => ⟨_, nofun, fun _ => E_ret _ _ _ _⟩
  | c :: l, h => by
    obtain ⟨s, a, e⟩ := E_sharesOf net lo t x mk cs p g n l fun j m => h j (List.mem_cons_of_mem _ m)
    refine ⟨put s c (ev f pt inv (pw x g).2 ρ c), fun j m => ?_, fun G => ?_⟩
    · by_cases k : j = c
      · rw [k, put_self]
      · rw [put_ne _ _ k]; exact a j ((List.mem_cons.1 m).resolve_left k)
    · rw [sharesOf, E_ask]
      refine (E_map _ _ _).trans ((E_map _ _ _).trans ?_)
      rw [dA_peek (h c (List.mem_cons_self ..)) x mk cs g n, E_pure, E_run_map, e]
      simp only [plain_ev]
section
variable {σ T : Type} {st : SS σ Pt K (Pt → K)} {z : σ} {w : Pt → Nat → K × (Pt → K)}
theorem read01 (hs : ∀ i g, g < 2 → ∀ G, (st z (i, g)).E G = G (some (w i g), z)) {i : Pt} {c : Cache K (Pt → K)} (h : Has (w i) c)
    {g : Nat} (hg : g < 2) (G) : ((read1 c i g).run st z).E G = G ((some (w i g).1, c.keep g (w i g)), z) := by
  simp only [read1, E_ask, hs i g hg, E_ret, (h.keep g).2, Option.map_some]
theorem still_asks (hs : ∀ i g, g < 2 → ∀ G, (st z (i, g)).E G = G (some (w i g), z)) (q : Q' (prodSum lab W))
    (pa : Step T (Pt × GReq Pt L K K) K) (t : T) :
    ∀ (l : List Pt), (∀ i ∈ l, i ∈ W ∧ cor i = false) → ∀ (sh : Pt → Cache K (Pt → K)) (mr : Pt → Mark Pt L K K), (∀ i, Has (w i) (sh i)) →
      ∃ sh' mr', (∀ i, Has (w i) (sh' i)) ∧ (∀ i, (mr' i).sent = (mr i).sent) ∧
      (∀ i, ((mr i).asked (prodSum lab W) = true ∧ (sh i 0).isSome ∧ (sh i 1).isSome) ∨ i ∈ l →
        (mr' i).asked (prodSum lab W) = true ∧ (sh' i 0).isSome ∧ (sh' i 1).isSome) ∧
      ∀ G, ((asks (l.map (·, prodSum lab W))).run (wrap (quadH cor Q') (both st pa)) ((sh, mr), (z, t))).E G = G ((), ((sh', mr'), (z, t)))
  | [], _, sh, mr, h => ⟨sh, mr, h, fun _ => rfl, fun _ o => o.resolve_right nofun, fun _ => E_ret _ _ _ _⟩
  | i :: l, m, sh, mr, h => by
    have m0 := m _ (List.mem_cons_self ..)
    obtain ⟨sh', mr', a2, a3, a4, a5⟩ := still_asks hs q pa t l (fun e he => m e (List.mem_cons_of_mem _ he))
      (put sh i (((sh i).keep 0 (w i 0)).keep 1 (w i 1)))
      (put mr i { mr i with asked := put (mr i).asked (prodSum lab W) true }) fun j => by
        by_cases k : j = i
        · subst k; rw [put_self]; exact (((h j).keep 0).1.keep 1).1
        · rw [put_ne _ _ k]; exact h j
    refine ⟨sh', mr', a2, fun j => (a3 j).trans (put_keep Mark.sent mr i (by rfl) j), fun j o => a4 j ?_, fun G => ?_⟩
    · by_cases k : j = i
      · subst k
        simp only [put_self]
        exact .inl ⟨trivial, (Lss.keep_ext _ _ _).some (keep_some _ _ _), keep_some _ _ _⟩
      · simp only [put_ne _ _ k]
        exact o.imp_right fun he => (List.mem_cons.1 he).resolve_left k
    · have ok : cor i = false ∧ i ∈ (prodSum (K := K) lab W).r.W ∧ Q' (prodSum lab W) := ⟨m0.2, m0.1, q⟩
      simp only [List.map_cons, asks, E_ask, E_wrap, E_run_map, quadH, if_pos ok, E_bothL,
        show (prodSum (K := K) lab W).r.G = [0, 1] from rfl, readAll, E_run_bind, read01 hs (h i) Nat.two_pos,
        read01 hs ((h i).keep 0).1 Nat.one_lt_two, Option.isSome_some, if_true, E_ret]
      exact a5 G
end
theorem factor_run (hd : d.mass = 1) (hW : W.Nodup) (h0 : W.filter (fun i => !cor i) ≠ []) (hC : ∀ j ∈ C, cor j = true) (q : Q' (prodSum lab W))
    (φ : (Pt → K) → (Pt → K) → K → K) (x : K) (ρ ρ' : Nat → K) (h : Pt)
    (hφ : ∀ a b, (∀ j ∈ C, a j = ev f pt inv x ρ j) → (∀ j ∈ C, b j = ev f pt inv 0 ρ' j) →
      φ a b (ksum (W.filter fun i => !cor i) fun i => co W (i, i) * (ev f pt inv x ρ i * ev f pt inv 0 ρ' i)) = x) :
    let lo := both (Dl.gH (sham f pt inv []) (mH' (K := K))) (paAll (L := L) K cor d)
    let s : Made K × Co K := ((x, put (put (fun _ => false) 0 true) 1 true), put (put (fun _ => none) 0 (some ρ)) 1 (some ρ'))
    ((asks ((W.filter fun i => !cor i).map (·, prodSum lab W))).run (wrap (quadH cor Q') lo)
      ((fun _ _ => none, fun _ => {}), (s, (fun _ _ => 0, fun _ => [])))).E (fun r =>
      ((factor (W.filter fun i => !cor i) C (prodSum lab W) φ).run (onAdv (quadN (K := K) (locP (sham f pt inv []) co)) lo
        (both (dA f pt inv cor U u) adAll)) r.2).E
        fun z => ((reveal h).run (wrap (quadH cor Q') lo) z.2).E fun o => ind (decide (o.1 = some z.1))) = 1 := by
  intro lo s
  have hm : ∀ {j}, j ∈ W.filter (fun i => !cor i) ↔ j ∈ W ∧ cor j = false := by simp
  have n01 : (0 : Nat) ≠ 1 := nofun
  let w : Pt → Nat → K × (Pt → K) := fun i g => (x, plain (sham f pt inv []) (pw x g).2 (if g = 0 then ρ else ρ') i)
  have hs : ∀ i g, g < 2 → ∀ G, (Dl.gH (sham f pt inv []) (mH' (K := K)) s (i, g)).E G = G (some (w i g), s) := fun i g hg G => by
    match g, hg with
    | 0, _ => simp only [s, Dl.gH, mH', E_map, E_pure, put_self, put_ne _ _ n01, if_true, Option.map_some, Option.getD_some, w]
    | 1, _ => simp only [s, Dl.gH, mH', E_map, E_pure, put_self, if_true, Option.map_some, Option.getD_some, w, if_neg n01.symm]
  obtain ⟨sh, mr, a2, a3, a4, a5⟩ := still_asks hs q (paAll K cor d) (fun _ _ => 0, fun _ => []) _ (fun _ m => hm.1 m)
    (fun _ _ => none) (fun _ => {}) fun _ => nofun
  obtain ⟨a, ha, e0⟩ := E_sharesOf (f := f) (pt := pt) (inv := inv) (U := U) (u := u) (quadN (K := K) (locP (sham f pt inv []) co)) lo (sh, mr) x s.1.2 s.2
    (fun _ _ => 0, fun _ => []) 0 (ρ := ρ) (by simp only [s, put_ne _ _ n01, put_self]) C hC
  obtain ⟨b, hb, e1⟩ := E_sharesOf (f := f) (pt := pt) (inv := inv) (U := U) (u := u) (quadN (K := K) (locP (sham f pt inv []) co)) lo (sh, mr) x s.1.2 s.2
    (fun _ _ => 0, fun _ => []) 1 (ρ := ρ') (by simp only [s, put_self]) C hC
  refine (a5 _).trans ((E_run_bind ..).trans ((e0 _).trans ((E_run_bind ..).trans ((e1 _).trans ((E_run_map ..).trans ?_)))))
  refine E_collect hd _ _ _ sh _ _ _ mr _ h0 (hW.filter _)
    (fun j a => ⟨(a4 j (.inr a)).1, by rw [a3], List.not_mem_nil, hm.1 a⟩) (fun j w o => .inl (hm.2 ⟨w, o⟩)) _ fun mr1 pd1 _ _ => ?_
  have e := read01 hs (a2 h) Nat.two_pos
  simp only [s] at e
  simp only [lo, s, reveal, E_ask, E_wrap, E_run_map, quadH, E_bothL, e, E_ret]
  refine congrArg ind (_root_.decide_eq_true (congrArg some ((hφ a b ha hb).symm.trans (congrArg (φ a b) ?_))))
  rw [show corSum K cor (fun _ _ => (0 : K)) (prodSum lab W) = 0 from msum_zero (K := K) _]
  refine Eq.trans (ksum_congr fun j m => ?_) ((by intro y; grind : ∀ y : K, y = y - 0 - 0) _)
  obtain ⟨w0, e0⟩ := Option.isSome_iff_exists.1 (a4 j (.inr m)).2.1
  obtain ⟨w1, e1⟩ := Option.isSome_iff_exists.1 (a4 j (.inr m)).2.2
  rw [← plain_ev, ← plain_ev]
  simp only [locP, piece, prodSum, Cache.val]
  show _ = co W (j, j) * (_ * _) + 0
  simp only [e0, e1, a2 j 0 w0 e0, a2 j 1 w1 e1, Option.map_some, Option.getD_some, w, if_true, if_neg n01.symm]
  grind
theorem ev_zero (ρ : Nat → K) (i : Pt) : ev f pt inv 0 ρ i = ksum (List.range f) fun j => pt i ^ (j + 1) * ρ j := by
  show 1 * 0 + ksum (List.range f) (fun j => pt i ^ (j + 1) * ρ j) = _
  grind
/-- The shares of f parties fix all shares, up to a known multiple of the value. -/
theorem from_few (iv : ∀ i, inv i * pt i = 1) (pd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hC : C.Nodup) (hl : C.length = f) :
    ∃ a : Pt → Pt → K, ∀ y ρ i, ev f pt inv y ρ i =
      ksum C (fun b => a i b * ev f pt inv y ρ b) + (sham f pt inv C).ell 0 i * y := by
  have ex := fun i => weights pt (pt i) C hC fun i _ j _ => pd i j
  refine ⟨fun i b => pt i * choose (ex i) b * inv b, fun y ρ i => ?_⟩
  let ρ₀ : Nat → K := fun j => ρ j - (sham f pt inv C).κ 0 j * y
  have s : ∀ k, ev f pt inv y ρ k = ev f pt inv 0 ρ₀ k + (sham f pt inv C).ell 0 k * y := fun k => by
    refine Eq.trans ?_ (row_ell (S := sham f pt inv C) 0 y ρ₀ k).symm
    refine congrArg (fun r => ev f pt inv y r k) (funext fun j => ?_)
    show ρ j = ρ j - _ * y + _ * y
    grind
  rw [s i, ksum_congr (l := C) (g := fun b => ksum (List.range f) fun j => pt i * ρ₀ j * (choose (ex i) b * pt b ^ j)) fun b m => ?_]
  · rw [ev_zero, show ksum C (fun b => ksum (List.range f) fun j => pt i * ρ₀ j * (choose (ex i) b * pt b ^ j)) = _ from
      msum_swap (K := K) C (List.range f) _]
    refine congrArg (· + _) (ksum_congr fun j m => ?_)
    have := choose_spec (ex i) j (hl ▸ List.mem_range.1 m)
    refine Eq.trans ?_ (smul_msum (K := K) (pt i * ρ₀ j) C fun b => choose (ex i) b * pt b ^ j)
    show _ = pt i * ρ₀ j * ksum C _
    rw [this, Semiring.pow_succ]; grind
  · have z : (sham f pt inv C).ell 0 b = 0 := (coef_spec inv _ _ _ (Nat.le_of_eq hl)).2.trans (vanish_mem m (iv b))
    rw [s b, z, ev_zero, show 0 * y = 0 by grind, Semiring.add_zero]
    refine (smul_msum (K := K) _ (List.range f) _).trans (ksum_congr fun j _ => ?_)
    show _ * (pt b ^ (j + 1) * ρ₀ j) = _
    have := iv b
    rw [Semiring.pow_succ]; grind
/-- A map of the coins that a shift moves by any amount is 0 with probability at most 1/|K|. -/
theorem rarely_zero (hn : u.Nodup) (hu : ∀ x, x ∈ u) (g : (Nat → K) → K) (a : K → Nat → K) (h : ∀ t ρ, g (Dl.shift K f (a t) ρ) = g ρ - t) :
    (coins K (unif u) f).E (fun ρ => ind (decide (g ρ = 0))) ≤ (u.length : Rat)⁻¹ := by
  have m := mass_unif (List.ne_nil_of_mem (hu 0))
  have e : (coins K (unif u) f).E (fun ρ => ind (decide (g ρ = 0))) =
      (unif u).E fun t => (coins K (unif u) f).E fun ρ => ind (decide (t = g ρ)) := by
    refine Eq.trans (by rw [E_const, m, Rat.one_mul]) (E_congr (unif u) (f := fun _ => _) fun t => ?_)
    rw [coins_exact hn hu (a t)]
    exact E_congr _ fun ρ => congrArg ind (decide_eq_decide.2 (by rw [h]; grind))
  rw [e, E_comm]
  refine E_le_const _ (natInv_nonneg _) fun ρ _ => ?_
  have := Rat.mul_le_mul_of_nonneg_left (Mac.point_le hn (g ρ)) (natInv_nonneg u.length)
  rw [E_unif]; rwa [Rat.mul_one] at this
/-- **Products among 2f parties on the ordinary dealer.** Shamir shares of degree f with uniform coefficients over a finite field,
f corrupt parties C, and a set W of at least f + 1 parties with at most f honest members: the messages for the product of a value
and 0, with the shares of C, reveal the value. Every simulator errs by at least 1 − 2/|K|. -/
theorem mult_needed_dealer (h : Few f pt inv C cor) (hC : C.Nodup) (hf : C.length = f) (hc : ∀ j ∈ C, cor j = true) (hW : W.Nodup)
    (hl : f + 1 ≤ W.length) (hh : (W.filter fun i => !cor i).length ≤ f) (hn : u.Nodup) (hu : ∀ x, x ∈ u) (lab : L) {δ : Rat} (τ) :
    Realizes δ (quadEngineAll K (locP (sham f pt inv []) (coOf (sham f pt inv []))) cor (· = prodSum lab W) (unif u)
        (ordinary f pt inv cor u (madeBorn Pt u))) τ ((qbox cor (0 : K) (· = prodSum lab W)).on (made Pt u)) →
      1 - 2 * (u.length : Rat)⁻¹ ≤ δ := by
  intro k
  obtain ⟨-, -, c, hcm, re⟩ := shamir_sums (L := L) (X := K) (O := K) (com := fun _ => 0) (deg := fun _ => f) (pt := pt) (inv := inv)
    (bad := fun _ => C) (fun i j e _ => h.dif i j e) (Q' := (· = prodSum lab W))
    (fun _ e => by subst e; exact ⟨rfl, hW, 0, fun _ _ => rfl, hl⟩) _ rfl
  have ws : msum K (W.filter fun i => !cor i) (weight (sham f pt inv C) (coOf (sham f pt inv [])) W) = 1 := weights_sum h.hides hcm re
  generalize coOf (sham f pt inv []) = co at k ws
  have h0 : W.filter (fun i => !cor i) ≠ [] := fun e => by rw [e] at ws; exact Field.zero_ne_one ws
  obtain ⟨i, -⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨a, ha⟩ := from_few h.inv h.dif hC hf
  generalize e : W.filter (fun i => !cor i) = H at ws hh h0
  let ell := (sham f pt inv C).ell 0
  let lam : (Pt → K) → K := fun r => ksum H fun i => co W (i, i) * ell i * r i
  let sp : (Pt → K) → Pt → K := fun s i => ksum C fun b => a i b * s b
  let φ : (Pt → K) → (Pt → K) → K → K := fun s r m => (m - ksum H fun i => co W (i, i) * sp s i * sp r i) * (lam (sp r))⁻¹
  have rare := rarely_zero (f := f) hn hu (fun ρ => lam (ev f pt inv 0 ρ)) (fun t j => t * coef inv H j) fun t ρ => by
    have s : ∀ i ∈ H, ev f pt inv 0 (Dl.shift K f (fun j => t * coef inv H j) ρ) i = ev f pt inv 0 ρ i - t := fun i m => by
      have := (coef_spec inv H (pt i) f hh).2.trans (vanish_mem m (h.inv i))
      have l := ksum_lin (List.range f) (fun j => pt i ^ (j + 1) * ρ j) (fun j => pt i ^ (j + 1) * coef inv H j) 1 t
      rw [ev_zero, ev_zero, ksum_congr (g := fun j => 1 * (pt i ^ (j + 1) * ρ j) + t * (pt i ^ (j + 1) * coef inv H j)) fun j m => ?_, l]
      · grind
      · unfold Dl.shift; rw [if_pos (List.mem_range.1 m)]
        show _ * (ρ j + t * coef inv H j) = _
        grind
    have l := ksum_lin H (fun i => co W (i, i) * ell i * ev f pt inv 0 ρ i) (weight (sham f pt inv C) co W) 1 (-t)
    rw [show ksum H (weight (sham f pt inv C) co W) = 1 from ws] at l
    refine (ksum_congr fun i m => ?_).trans (l.trans (by simp only [lam]; grind))
    rw [s i m]
    show _ = 1 * _ + -t * (co W (i, i) * ell i + 0)
    grind
  have ideal := made_hides cor (· = prodSum lab W) lab W τ hn H i create (factor H C (prodSum lab W) φ)
  have m := mass_unif (List.ne_nil_of_mem (hu 0))
  have mU := unif_coins_mass (K := K) hu f
  have real : 1 - (u.length : Rat)⁻¹ ≤ ((((inR create).bind fun _ => guessIn (asks (H.map (·, prodSum lab W)))
      (factor H C (prodSum lab W) φ) (reveal i)).out (quadEngineAll K (locP (sham f pt inv []) co) cor (· = prodSum lab W) (unif u)
        (ordinary f pt inv cor u (madeBorn Pt u))).sys).E ind) := by
    rw [E_before]
    unfold quadEngineAll
    rw [on_init, par_init]
    refine Rat.le_trans ?_ (le_of_eq' ((E_map (fun s => (s, fun _ => none)) (made Pt u).init _).trans
      (E_map (fun x => ((x, fun _ => false) : Made K)) (unif u) _)).symm)
    refine Lss.le_E m fun x => Rat.le_trans ?_ (le_of_eq' (E_pure _ _).symm)
    rw [on_adv, par_adv, par_hon]
    refine Rat.le_trans ?_ (le_of_eq' (Eq.symm ((E_ask _ _ _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans
      (dA_new (f := f) (pt := pt) (inv := inv) (cor := cor) (U := coins K (unif u) f) (u := u) x _ _ 0 rfl _))))))
    refine Lss.le_E mU fun ρ => Rat.le_trans ?_ (le_of_eq' (Eq.symm ((E_ask _ _ _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans
      (dA_new (f := f) (pt := pt) (inv := inv) (cor := cor) (U := coins K (unif u) f) (u := u) x _ _ 1
        (put_ne _ _ (show (1 : Nat) ≠ 0 from nofun)) _))))))
    refine Rat.le_trans (b := (coins K (unif u) f).E fun ρ' => 1 - ind (decide (lam (ev f pt inv 0 ρ') = 0))) ?_ (E_mono _ fun ρ' => ?_)
    · rw [E_sub, show (coins K (unif u) f).E (fun _ => 1) = 1 from mU]; grind
    · by_cases z : lam (ev f pt inv 0 ρ') = 0
      · rw [decide_eq_true z, ind_true]
        exact Rat.le_trans (le_of_eq' (by grind)) (E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _)
      · subst e
        refine Rat.le_trans ?_ (le_of_eq' ((E_ret _ _ _ _).trans
          (factor_run (Q' := (· = prodSum lab W)) (lab := lab) (f := f) (pt := pt) (inv := inv) (co := co) (U := coins K (unif u) f) (u := u) m hW h0 hc rfl φ x ρ ρ' i fun s r hs hr => ?_)).symm)
        · rw [decide_eq_false z, ind_false]; grind
        · have er : sp r = ev f pt inv 0 ρ' := funext fun j => by
            rw [ha 0 ρ' j, show ∀ y : K, y * 0 = 0 by grind, Semiring.add_zero]
            exact ksum_congr fun b mb => by rw [hr b mb]
          have es : ∀ j, ev f pt inv x ρ j = sp s j + ell j * x := fun j => by
            rw [ha x ρ j]; exact congrArg (· + _) (ksum_congr fun b mb => by rw [hs b mb])
          have l := ksum_lin (W.filter fun i => !cor i) (fun i => co W (i, i) * sp s i * ev f pt inv 0 ρ' i)
            (fun i => co W (i, i) * ell i * ev f pt inv 0 ρ' i) 1 x
          have := Field.mul_inv_cancel z
          simp only [φ, er]
          rw [ksum_congr (g := fun i => 1 * (co W (i, i) * sp s i * ev f pt inv 0 ρ' i) + x * (co W (i, i) * ell i * ev f pt inv 0 ρ' i))
            fun j _ => by rw [es j]; grind, l]
          show (1 * _ + x * lam (ev f pt inv 0 ρ') - _) * _ = x
          grind
  have := k Bool _ ind (fun b => by cases b <;> decide) |> Rat.le_trans real
  have := Rat.le_trans this (Rat.add_le_add_right.2 ideal)
  grind
/-- The same request is a product in the sense of quad_ordinary, which covers it among 2f + 1 parties. -/
theorem prodSum_quad (lab : L) (W : List Pt) : Quad K (prodSum (K := K) lab W).r.G (prodSum (K := K) lab W).r.fn :=
  ⟨fun _ => 0, (· * ·), 0, 1, ⟨fun _ _ r => by show (0 : K) = 0 + r * 0; grind, fun _ _ _ => rfl⟩,
    fun y a b r => by show (a + r * b) * y = a * y + r * (b * y); grind, fun y a b r => by show y * (a + r * b) = y * a + r * (y * b); grind,
    List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), funext fun v => by show v 0 * v 1 = 0 + v 0 * v 1; grind⟩

end Frm.Mut
