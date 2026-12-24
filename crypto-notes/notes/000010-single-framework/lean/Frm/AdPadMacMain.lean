import Frm.AdPadKey
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
open Frm.Mod (smul)
open Frm.Ad.Mv (AllN Guess Fresh cancel vA vH vA_who vA_log vA_src vA_allow E_look vH_box)
open Frm.Ad.Sum (Par Done)
set_option linter.unusedSectionVars false
variable {K Pt Pb L N X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {m : Nat}
variable [IntModule N] [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)]
variable {B : BoxPar Pt X O} (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)) (fit : List Pt → Prop)
  {S : Src Pt Pb X A C} {val : S.σ → Nat → X} (hS : Fixed S val) (d : Nat)
/-- A sum on a request is among its set and opens its map on the values and on the MACs toward each receiver. -/
def Opens (K : Type) [CommRing K] [Mod K X] (P : Par Pt (Rq L B) N (Vals m Pt X) (Option Pt → O)) : Prop :=
  ∀ l, P.W l = l.1.W ∧ ∀ x, P.φ l x = fun o => l.1.fn (ext K (x · o))
/-- The distribution of the MACs does not change under translations. -/
def Even (K : Type) [CommRing K] [Mod K X] (DM : Dist (Fin m → Pt → X)) : Prop :=
  ∀ (v : Fin m → Pt → X) F, DM.E F = DM.E fun M => F fun g j => M g j + v g j

theorem done_iff (hP : Opens K P) {c} {l : List (Pt × Req Pt L X O)} {r : Rq L B} : Done P c (adm B l) r ↔ AllN c l r.1 := by
  simp only [Done, AllN, (hP r).1, mem_adm]
omit [IntModule (Vals m Pt X)] [IntModule (Option Pt → O)] in
theorem Tidy.fn (hL : Below K B m) {b : BSt Pt Pb L X O} {v} (h : Tidy B b v) {j r} (a : (j, r) ∈ Mac.Vs.names b) :
    r.fn (b.c.val B.x0) = r.fn v := by
  obtain ⟨y, hy⟩ := Mac.Vs.mem_names.1 a
  refine (hL _ _ (h.2 _ hy).1.2).1.reads _ _ fun g hg => ?_
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((h.2 _ hy).2 g hg)
  simp only [Cache.val, hz, Option.map_some, Option.getD_some, h.1 _ _ hz]
theorem bh_allowed (c) (b : BSt Pt Pb L X O) (al q σ) (hq : ∀ i r, q ≠ .get i r) (F : (BB Pb O × BSt Pt Pb L X O) × S.σ → Rat) :
    ((bh B c { b with allowed := al } q).run S.hon σ).E F =
      ((bh B c b q).run S.hon σ).E fun r => F ((r.1.1, { r.1.2 with allowed := al }), r.2) := by
  cases q with
  | info i g => simp only [bh, box, E_run_map]
  | get i r => exact absurd rfl (hq i r)
  | opn i r => simp only [bh, box]; split <;> simp only [E_run_map, E_ret]

variable (val) in
def Rl (s : List Pt × (Pt → K) × MS L O S m) (t : MT m K Pt L X O × VS S L O) : Prop :=
  ∃ al, t = ((s.2.1, fun g j => beta S val m (s.2.1 j) s.2.2 j g, s.2.2.n, s.2.2.acc), (s.1, ({ s.2.2.b with allowed := al }, s.2.2.s))) ∧
    Tidy B s.2.2.b (val s.2.2.s) ∧ al = s.2.2.acc.map (fun x => (x.1, x.2.1)) ∧
    ∀ x ∈ s.2.2.acc, (x.1, x.2.1) ∈ Mac.Vs.names s.2.2.b ∧ x.2.2 = x.2.1.fn (val s.2.2.s)
variable (DK : Dist (Pt → K)) (DM : Dist (Fin m → Pt → X)) (Ps : List Pt)
noncomputable def rH : Step (List Pt × (Pt → K) × MS L O S m) (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) :=
  (sums P fit (host B m d hS DK DM Ps)).hon
noncomputable def rA : Step (List Pt × (Pt → K) × MS L O S m) ((Sum.IA (Rq L B) ⊕ MA Pt L X O A) ⊕ Unit)
    ((Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ MC m K Pt L X O C) ⊕ List Pt) := (sums P fit (host B m d hS DK DM Ps)).adv
theorem rH_box (c α s q G) : (rH P fit hS d DK DM Ps (c, α, s) (.inl q)).E G =
    (hon B S m c s q).E fun r => G (.inl r.1, (c, α, r.2)) := by
  show (((hon B S m c s q).map fun r => (r.1, (α, r.2))).map fun r => ((.inl r.1 : _ ⊕ Unit), (c, r.2))).E G = _
  simp only [E_map]
theorem rA_own (c α s q G) : (rA P fit hS d DK DM Ps (c, α, s) (.inl (.inr q))).E G =
    (adv B S val m d Ps α c s q).E fun r => G (.inl (.inr r.1), (c, α, r.2)) := by
  show ((((adv B S val m d Ps α c s q).map fun r => (r.1, (α, r.2))).map
    fun r => ((.inr r.1 : Sum.IC Pt (Rq L B) (Option Pt → O) ⊕ _), r.2)).map fun r => ((.inl r.1 : _ ⊕ List Pt), (c, r.2))).E G = _
  simp only [E_map]
theorem rA_log (c α s G) : (rA P fit hS d DK DM Ps (c, α, s) (.inl (.inl .log))).E G =
    G (.inl (.inl (.log (adm B (Mac.Vs.names s.b)))), (c, α, s)) := (E_map _ _ _).trans (E_pure _ _)
theorem rA_look (c α s l G) : (rA P fit hS d DK DM Ps (c, α, s) (.inl (.inl (.look l)))).E G =
    G (.inl (.inl (.val (if Done P c (adm B (Mac.Vs.names s.b)) l then some (P.φ l (vals S val m s)) else none))), (c, α, s)) :=
  (E_map _ _ _).trans (E_pure _ _)
theorem rA_who (s u G) : (rA P fit hS d DK DM Ps s (.inr u)).E G = G (.inr s.1, s) := E_pure _ _

theorem rl_hon (hL : Below K B m) (s t q) (h : Rl (B := B) val s t) (f f')
    (k : ∀ a s' t', Rl (B := B) val s' t' → f (a, s') ≤ f' (a, t')) :
    (rH P fit hS d DK DM Ps s q).E f ≤ ((vH fit B S t.2 q).map fun r => (r.1, (t.1, r.2))).E f' := by
  obtain ⟨c, α, M, n, acc, b, σ⟩ := s
  obtain ⟨al, rfl, g, ha, hl⟩ := h
  dsimp only at g ha hl
  have old : ∀ q, (∀ i r, q ≠ .get i r) → ((((box (par B c)).on S).hon (b, σ) q).map fun r =>
      (r.1, (⟨M, n, acc, r.2.1, r.2.2⟩ : MS L O S m))).E (fun r => f (.inl r.1, (c, α, r.2))) ≤
      ((vH fit B S (c, ({ b with allowed := al }, σ)) (.inl q)).map fun r =>
        (r.1, ((α, fun g j => beta S val m (α j) (⟨M, n, acc, b, σ⟩ : MS L O S m) j g, n, acc), r.2))).E f' := fun q hq => by
    simp only [E_map, vH_box, bh_allowed c b al q σ hq]
    refine Rat.le_trans (le_of_eq' (E_map _ ((bh B c b q).run S.hon σ) _)) (E_mono_supp fun r hr => ?_)
    have a := box_supp hS hr
    refine k _ _ _ ⟨al, ?_, a.1 ▸ a.2.2 g, ha, fun x hx => ⟨List.map_subset _ a.2.1 (hl x hx).1, a.1 ▸ (hl x hx).2⟩⟩
    simp only [beta, a.1]
  rcases q with (⟨i, x⟩ | ⟨i, r⟩ | ⟨i, r⟩) | i
  · rw [rH_box]; exact old _ fun _ _ e => nomatch e
  · rw [rH_box]; exact old _ fun _ _ e => nomatch e
  · simp only [rH_box, hon, E_map, E_pure, vH_box, bh, box, E_ret]
    have : (acc.find? fun x => x.1 = i ∧ x.2.1 = r).map (·.2.2) = if (i, r) ∈ al then some (r.fn (b.c.val (par B c).x0)) else none := by
      cases e : acc.find? fun x => x.1 = i ∧ x.2.1 = r with
      | none =>
        rw [if_neg]; rfl
        rw [ha]; intro z
        obtain ⟨y, hy, ey⟩ := List.mem_map.1 z
        exact absurd (List.find?_eq_none.1 e _ hy) (by cases ey; simp)
      | some y =>
        have z := List.find?_some e
        have w := List.mem_of_find?_eq_some e
        simp only [decide_eq_true_eq] at z
        rw [if_pos (by rw [ha, ← z.1, ← z.2]; exact List.mem_map.2 ⟨y, w, rfl⟩), ← z.2]
        exact congrArg some ((hl y w).2.trans (g.fn hL (hl y w).1).symm)
    rw [this]; exact k _ _ _ ⟨al, rfl, g, ha, hl⟩
  · show (if fit (i :: c) then Dist.pure ((.inr () : BB Pb O ⊕ Unit), (i :: c, α, (⟨M, n, acc, b, σ⟩ : MS L O S m))) else .zero).E f ≤
      ((if fit (i :: c) then Dist.pure ((.inr () : BB Pb O ⊕ Unit), (i :: c, ({ b with allowed := al }, σ))) else .zero).map
        fun r => (r.1, ((α, fun g j => beta S val m (α j) (⟨M, n, acc, b, σ⟩ : MS L O S m) j g, n, acc), r.2))).E f'
    simp only [E_map]; split
    · simp only [E_pure]; exact k _ _ _ ⟨al, rfl, g, ha, hl⟩
    · simp only [E_zero_dist]; exact Rat.le_refl
theorem rl_adv (hL : Below K B m) (hP : Opens K P) (hPs : ∀ j, j ∈ Ps) (s t q) (h : Rl (B := B) val s t) (f f')
    (k : ∀ a s' t', Rl (B := B) val s' t' → f (a, s') ≤ f' (a, t')) :
    (rA P fit hS d DK DM Ps s q).E f ≤ (wrap (macStep B m d) (vA fit B S) t q).E f' := by
  obtain ⟨c, α, M, n, acc, b, σ⟩ := s
  obtain ⟨al, rfl, g, ha, hl⟩ := h
  dsimp only at g ha hl
  have same := fun a => k a (c, α, ⟨M, n, acc, b, σ⟩) _ ⟨al, rfl, g, ha, hl⟩
  have nm : Mac.Vs.names { b with allowed := al } = Mac.Vs.names b := rfl
  have tru : ∀ {r}, AllN c (Mac.Vs.names b) r → r.fn (b.c.val B.x0) = r.fn (val σ) := fun a =>
    let ⟨j, hj, x⟩ := a.2; g.fn hL (a.1 j hj x)
  rw [E_wrap]
  simp only [macStep, E_ask, vA_who, vA_log, nm]
  rcases q with ((_ | r) | (⟨j, r, y, u⟩ | j | j | a)) | _
  · simp only [rA_log, macAct, E_ret]; exact same _
  · simp only [rA_look, macAct, E_look, E_ret, nm, done_iff P hP]
    split
    · next a =>
      have : P.φ r (vals S val m (⟨M, n, acc, b, σ⟩ : MS L O S m)) = fun p => match p with
          | none => r.1.fn (b.c.val B.x0)
          | some j => smul (α j) (r.1.fn (b.c.val B.x0)) + r.1.fn (ext K fun g => beta S val m (α j) (⟨M, n, acc, b, σ⟩ : MS L O S m) j g) := by
        rw [(hP r).2, tru a]; funext p
        cases p with
        | none => exact fn_cut (hL _ _ r.2.2) _
        | some j => exact ((congrArg _ (fn_ext (hL _ _ r.2.2) _ _ _)).trans (cancel _ _ _)).symm
      rw [this]; exact same _
    · exact same _
  · simp only [rA_own, adv, macAct]
    split
    · next a =>
      rw [E_look, nm, if_pos a.2.2.1, tru a.2.2.1]
      simp only [hPs j, forall_const, Option.some.injEq, eq_comm (b := y)]
      split
      · next p =>
        rw [E_pure, E_ask, vA_allow fit B S c { b with allowed := al } σ j r _ ⟨a.2.1, a.2.2.1⟩, E_ret]
        refine k _ _ _ ⟨(j, r) :: al, rfl, g, by rw [ha]; rfl, fun z w => ?_⟩
        rcases List.mem_cons.1 w with rfl | w
        · exact ⟨a.2.1, p.2⟩
        · exact hl z w
      · rw [E_pure, E_ret]; exact k _ _ _ ⟨al, rfl, g, ha, hl⟩
    · simp only [E_pure, E_ret]; exact same _
  · simp only [rA_own, adv, macAct, E_pure, E_ret]; exact same _
  · simp only [rA_own, adv, macAct, E_pure, E_ret]; exact same _
  · simp only [rA_own, adv, macAct, E_map, E_ask, vA_src, E_ret]
    refine E_mono_supp fun r hr => ?_
    have e := hS.adv _ _ _ hr
    refine k _ _ _ ⟨al, ?_, e ▸ g, ha, fun x hx => ⟨(hl x hx).1, e ▸ (hl x hx).2⟩⟩
    simp only [beta, e]
  · simp only [rA_who, macAct, E_ret]; exact same _

/-- **Sums of the values and of their MACs, with tags and tests, realize verified sums under adaptive corruptions.** A corruption shows
the key and all values β of the party at once. The error is ε for each of d tests. -/
theorem mac_realizes (hL : Below K B m) (hP : Opens K P) (hM : Even K DM) {u : Dist K} {ε : Rat} (hu : Guess O u ε)
    (h1 : DK.mass = 1) (hPs : ∀ j, j ∈ Ps) (hK : Fresh DK u Ps) :
    Realizes (d * ε) (sums P fit (host B m d hS DK DM [])) (macSim B m d DK DM L A C) (vboxA fit B S) := by
  refine ((keys_all P fit hS d DK DM hL hu h1 hPs hK).trans0 ?_).trans0 (Mv.draw_le _ (macStep B m d) (vboxA fit B S))
  refine Le.of_sim (Rl (B := B) val) (fun f f' h _ => ?_) (fun s t q h f f' k _ => rl_hon P fit hS d DK DM Ps hL s t q h f f' k)
    fun s t q h f f' k _ => rl_adv P fit hS d DK DM Ps hL hP hPs s t q h f f' k
  have i1 : ∀ G : List Pt × (Pt → K) × MS L O S m → Rat, (sums P fit (host B m d hS DK DM Ps)).init.E G =
      S.init.E fun σ => DK.E fun α => DM.E fun M => G ([], α, { M := M, s := σ }) := fun G => by
    show ((S.init.bind fun s => DK.bind fun α => DM.map fun M => ((α, { M := M, s := s }) : (Pt → K) × MS L O S m)).map
      fun s => (([] : List Pt), s)).E G = _
    simp only [E_bind, E_map]
  have i2 : ∀ G : MT m K Pt L X O × VS S L O → Rat, (Mv.eager (DK.bind fun α => DM.map fun β => ((α, β, 0, []) : MT m K Pt L X O))
      (macStep B m d) (vboxA fit B S)).init.E G = S.init.E fun σ => DK.E fun α => DM.E fun β =>
      G ((α, β, 0, []), ([], (⟨fun _ => none, [], []⟩, σ))) := fun G => by
    show (((S.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).bind fun s =>
      (DK.bind fun α => DM.map fun β => ((α, β, 0, []) : MT m K Pt L X O)).map (·, s)).E G = _
    simp only [E_bind, E_map]
  refine Rat.le_trans (le_of_eq' (i1 f)) (Rat.le_trans (E_mono _ fun σ => E_mono _ fun α => ?_) (le_of_eq' (i2 f').symm))
  exact Rat.le_trans (E_mono _ fun M => h _ _ ⟨[], rfl, ⟨fun _ _ x => (nomatch x), fun _ x => nomatch x⟩, rfl, fun _ x => nomatch x⟩)
    (le_of_eq' (hM (fun g j => smul (-α j) (val σ g)) fun β => f' ((α, β, 0, []), ([], (⟨fun _ => none, [], []⟩, σ)))).symm)

end Frm.Ad.Pad
