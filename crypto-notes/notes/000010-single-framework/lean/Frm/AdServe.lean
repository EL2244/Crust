import Frm.AdPlainMain
import Frm.AdPlainLive
import Frm.AdWallMain
namespace Frm.Ad.Eng
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
set_option linter.unusedSectionVars false
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- A scheduler asks for the delivery of a request to a party, calls the source, or reads the corrupt set. -/
abbrev NQ (Pt L X O A : Type) := ((Pt × Req Pt L X O) ⊕ A) ⊕ Unit
abbrev ND (Pt O C : Type) := (Option O ⊕ C) ⊕ List Pt
noncomputable def found (l : List (Ent Pt L X O)) (i : Pt) (r : Req Pt L X O) : Option O :=
  (l.find? fun x => x.1 = i ∧ x.2.1 = r).map (·.2.2)
/-- F_open as a scheduler uses it: deliveries to parties that are not corrupted, each with the value that opens. -/
@[reducible] noncomputable def sched (Pt L X O A C : Type) :
    Simu (NQ Pt L X O A) (ND Pt O C) ((BN Pt L X O ⊕ A) ⊕ Unit) ((BD Pt L X O ⊕ C) ⊕ List Pt) :=
  ⟨Unit, (), fun _ q => .ask (.inr ()) fun a => match a, q with
    | .inr c, .inl (.inl (i, r)) => if i ∈ c then .ret (.inl (.inl none), ()) else .ask (.inl (.inl (.allow i r))) fun b => match b with
      | .inl (.inl (.bit true)) => .ask (.inl (.inl .log)) fun l => match l with
        | .inl (.inl (.log l)) => .ret (.inl (.inl (found l i r)), ())
        | _ => Prog.fail
      | _ => .ret (.inl (.inl none), ())
    | .inr _, .inl (.inr a) => .ask (.inl (.inr a)) fun b => match b with | .inl (.inr y) => .ret (.inl (.inr y), ()) | _ => Prog.fail
    | .inr c, .inr _ => .ret (.inr c, ())
    | _, _ => Prog.fail⟩
abbrev EP (Pt L X O A C α : Type) := Prog ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) α
/-- Read the listed shares. -/
noncomputable def grab (K : Type) [CommRing K] [Mod K X] : List (Nat × Pt) → EP Pt L X O A C (Hid Pt X)
  | [] => .ret fun _ _ => 0
  | p :: l => .ask (.inl (.inl (.peek p.1 p.2))) fun a => match a with
    | .inl (.inl (.share (some s))) => (grab K l).map fun u g j => if (g, j) = p then s else u g j
    | _ => Prog.fail
/-- The opening shares that were sent, and those that the shares u of the corrupted parties give. -/
noncomputable def listOf (K : Type) [CommRing K] [Mod K O] (c : List Pt) (T : List (Ent Pt L X O)) (u : Hid Pt X) (r : Req Pt L X O) (j : Pt) : O :=
  if j ∈ c then r.fn (u · j) else (found T j r).getD 0
/-- **A network that delivers.** It passes on the opening shares that were sent, and the corrupted parties follow the protocol. -/
@[reducible] noncomputable def relay (S : Sch K Pt X O) (L A C : Type) :
    Simu (NQ Pt L X O A) (ND Pt O C) ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) :=
  ⟨Unit, (), fun _ q => .ask (.inr ()) fun a => match a, q with
    | .inr c, .inl (.inl (i, r)) => .ask (.inl (.inl .tags)) fun t => match t with
      | .inl (.inl (.tags T)) => (grab K (r.G.flatMap fun g => c.map (g, ·))).bind fun u =>
        .ask (.inl (.inl (.take i r (listOf K c T u r)))) fun b => match b with
          | .inl (.inl (.bit true)) => .ret (.inl (.inl (some (S.value r.W (listOf K c T u r)))), ())
          | _ => .ret (.inl (.inl none), ())
      | _ => Prog.fail
    | .inr _, .inl (.inr a) => .ask (.inl (.inr a)) fun b => match b with | .inl (.inr y) => .ret (.inl (.inr y), ()) | _ => Prog.fail
    | .inr c, .inr _ => .ret (.inr c, ())
    | _, _ => Prog.fail⟩

variable {S : Sch K Pt X O} {B : BoxPar Pt X O} {D : Dist (Hid Pt X)} (R : Src Pt Pb X A C) {val : R.σ → Nat → X}
noncomputable def pA (S : Sch K Pt X O) (B : BoxPar Pt X O) : Step (List Pt × (PZ Pt Pb L X O × R.σ)) ((EN Pt L X O ⊕ A) ⊕ Unit)
    ((ED Pt L X O ⊕ C) ⊕ List Pt) := (plain S B .zero R fun _ _ => 0).adv
noncomputable def pH (S : Sch K Pt X O) (B : BoxPar Pt X O) : Step (List Pt × (PZ Pt Pb L X O × R.σ)) (BH Pt L X O ⊕ Pt)
    (BB Pb O ⊕ Unit) := (plain S B .zero R fun _ _ => 0).hon
theorem pA_who (x) : pA (L := L) R S B x (.inr ()) = .pure (.inr x.1, x) := rfl
theorem pA_net (c z s q G) : (pA (L := L) R S B (c, (z, s)) (.inl (.inl q))).E G =
    G (.inl (.inl (ans S c z.sh z.tags z.got q).1), (c, ({ z with got := (ans S c z.sh z.tags z.got q).2 }, s))) :=
  (E_map _ _ _).trans ((E_map _ _ _).trans ((E_map _ _ _).trans (E_pure _ _)))
theorem pA_src (c z s a G) : (pA (L := L) R S B (c, (z, s)) (.inl (.inr a))).E G =
    (R.adv s a).E fun r => G (.inl (.inr r.1), (c, (z, r.2))) := by
  show (((R.adv s a).map fun r => ((.inr r.1 : ED Pt L X O ⊕ C), (z, r.2))).map
    fun r => ((.inl r.1 : (ED Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).E G = _
  simp only [E_map]
theorem pH_inl (c z s q G) : (pH (L := L) R S B (c, (z, s)) (.inl q)).E G =
    ((plainH B c z q).run R.hon s).E fun r => G (.inl r.1.1, (c, (r.1.2, r.2))) := by
  show ((((plainH B c z q).run R.hon s).map fun r => (r.1.1, (r.1.2, r.2))).map
    fun r => ((.inl r.1 : BB Pb O ⊕ Unit), (c, r.2))).E G = _
  simp only [E_map]
theorem pH_inr (c x i) : pH (L := L) R S B (c, x) (.inr i) = if S.fit (i :: c) then Dist.pure (.inr (), (i :: c, x)) else .zero := rfl
theorem E_grab (c z s) : ∀ (l : List (Nat × Pt)), (∀ p ∈ l, p.2 ∈ c) → ∀ G, ((grab K l).run (pA (L := L) R S B) (c, (z, s))).E G =
    G (fun g j => if (g, j) ∈ l then z.sh g j else 0, (c, (z, s)))
  | [], _, G => by simp only [grab, E_ret, List.not_mem_nil, if_false]
  | p :: l, h, G => by
    rw [grab, E_ask, pA_net]
    simp only [ans, h p List.mem_cons_self, if_true, E_run_map]
    rw [E_grab c z s l fun q m => h q (List.mem_cons_of_mem _ m)]
    congr 2; funext g j
    by_cases e : (g, j) = p
    · subst e; simp
    · simp [e]
theorem dA_bit (c b s i r G) : (dA (L := L) R S B (c, (b, s)) (.inl (.inl (.allow i r)))).E G =
    G (.inl (.inl (.bit (decide (b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r)))), (c, (allow c b i r, s))) := by
  show ((((Prog.run R.hon (if b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r then
    Prog.ret ((.bit true : BD Pt L X O), { b with allowed := (i, r) :: b.allowed }) else .ret (.bit false, b)) s).map
    fun r => (r.1.1, (r.1.2, r.2))).map fun r => ((.inl r.1 : BD Pt L X O ⊕ C), r.2)).map
    fun r => ((.inl r.1 : (BD Pt L X O ⊕ C) ⊕ List Pt), (c, r.2))).E G = _
  by_cases h : b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r
  · simp only [allow, eq_true h, if_true, Prog.run, E_map, E_pure, decide_true]
  · simp only [allow, eq_false h, if_false, Prog.run, E_map, E_pure, decide_false]
theorem found_eq {l : List (Ent Pt L X O)} {i r v} (m : (i, r, v) ∈ l) (h : ∀ y, (i, r, y) ∈ l → y = v) : found l i r = some v := by
  unfold found
  cases e : l.find? fun x => x.1 = i ∧ x.2.1 = r with
  | none => exact absurd (by simp) (List.find?_eq_none.1 e _ m)
  | some y =>
    have p := List.find?_some e
    simp only [decide_eq_true_eq] at p
    obtain ⟨_, _, y⟩ := y
    obtain ⟨rfl, rfl⟩ := p
    exact congrArg some (h y (List.mem_of_find?_eq_some e))
theorem InvP.found {x z w} {b : BSt Pt Pb L X O} {c} (h : InvP S B x z w b c) {j r} (a : b.Asked j r) :
    (found z.tags j r).getD 0 = r.fn (z.sh · j) ∧ (j, r, r.fn (z.sh · j)) ∈ z.tags := by
  obtain ⟨v, hv⟩ := a
  have m : (j, r, r.fn (z.sh · j)) ∈ z.tags := by rw [h.tags]; exact List.mem_map.2 ⟨_, hv, rfl⟩
  refine ⟨congrArg (Option.getD · 0) (found_eq m fun y q => ?_), m⟩
  rw [h.tags] at q
  obtain ⟨t, _, e⟩ := List.mem_map.1 q
  cases e; rfl
theorem InvP.relay {x z w} {b : BSt Pt Pb L X O} {c} (hS : S.Ok B) (h : InvP S B x z w b c) {i r} (hi : i ∉ c) (a : b.Asked i r)
    (all : ∀ j ∈ r.W, mem c j = false → b.Asked j r) : Passes S c z.tags i r
      (listOf K c z.tags (fun g j => if (g, j) ∈ r.G.flatMap fun g => c.map (g, ·) then z.sh g j else 0) r) := by
  obtain ⟨v, hv⟩ := a
  have ad := (hS.adm _ _ (h.log _ hv).2.1).1
  refine ⟨hi, ?_, ⟨v, _, hS.push c h.fit _ _ ad w v h.zero, fun j hj => ?_⟩, fun j hj => (Classical.em (j ∈ c)).imp id fun n => ?_⟩
  · simp only [listOf, hi, if_false, (h.found ⟨v, hv⟩).1]; exact (h.found ⟨v, hv⟩).2
  · refine Eq.trans ?_ (h.tru hS hv j)
    by_cases n : j ∈ c
    · simp only [listOf, n, if_true]
      exact ad.reads _ _ fun g hg => if_pos (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨j, n, rfl⟩⟩)
    · simp only [listOf, n, if_false]; exact (h.found (all j hj (decide_eq_false n))).1
  · have := h.found (all j hj (decide_eq_false n))
    simp only [listOf, n, if_false, this.1]; exact this.2

/-- **Completeness of the MPC layer on an ordinary dealer.** Behind the network relay it gives every run that a scheduler gets from F_open
with adaptive corruptions, with the same values at the parties. -/
theorem plain_serves (hS : S.Ok B) (hD : S.Fair D) (mD : D.mass = 1) (hR : Fixed R val) :
    Le 0 ((sched Pt L X O A C).on (boxA S.fit B R)) ((relay S L A C).on (plain S B D R val)) := by
  refine Le.of_sim (fun (x : Unit × BX Pt Pb L X O R.σ) (y : Unit × (List Pt × (PZ Pt Pb L X O × R.σ))) =>
    x.2.1 = y.2.1 ∧ x.2.2.2 = y.2.2.2 ∧ ∃ w, InvP S B (val x.2.2.2) y.2.2.1 w x.2.2.1 x.2.1) (fun (f : Unit × BX Pt Pb L X O R.σ → Rat) (f' : Unit × (List Pt × (PZ Pt Pb L X O × R.σ)) → Rat) h h0 => ?_)
    (fun ⟨(_ : Unit), (c : List Pt), (b : BSt Pt Pb L X O), (s : R.σ)⟩ ⟨(_ : Unit), (c' : List Pt), (z : PZ Pt Pb L X O), (s' : R.σ)⟩ q ⟨e1, e2, w, h⟩
      (f : _ × (Unit × BX Pt Pb L X O R.σ) → Rat) (f' : _ × (Unit × (List Pt × (PZ Pt Pb L X O × R.σ))) → Rat) hf h0 => ?_)
    fun ⟨(_ : Unit), (c : List Pt), (b : BSt Pt Pb L X O), (s : R.σ)⟩ ⟨(_ : Unit), (c' : List Pt), (z : PZ Pt Pb L X O), (s' : R.σ)⟩ q ⟨e1, e2, w, h⟩
      (f : _ × (Unit × BX Pt Pb L X O R.σ) → Rat) (f' : _ × (Unit × (List Pt × (PZ Pt Pb L X O × R.σ))) → Rat) hf h0 => ?_
  · show (((R.init.map fun s => ((⟨fun _ => none, [], []⟩ : BSt Pt Pb L X O), s)).map fun s => (([] : List Pt), s)).map
      fun s => ((), s)).E f ≤ (((D.bind fun u => R.init.map fun s => (({ sh := S.deal (val s) u } : PZ Pt Pb L X O), s)).map
      fun s => (([] : List Pt), s)).map fun s => ((), s)).E f'
    simp only [E_map, E_bind]
    refine Rat.le_trans (le_of_eq' ?_) (E_mono_supp (d := D) fun u hu => E_mono _ fun s => h ((), ([], (⟨fun _ => none, [], []⟩, s))) _
      ⟨rfl, rfl, u, InvP.start hS (hD.zero u hu)⟩)
    rw [E_const, mD]; first | exact (Rat.mul_one _).symm | exact (Rat.one_mul _).symm
  · simp only at e1 e2 h; subst e1 e2
    have hc := h.cache
    have ag : Agree (val s) z.c := hc ▸ h.agree
    show ((dH R S B (c, (b, s)) q).map fun r => (r.1, ((), r.2))).E f ≤ ((pH R S B (c, (z, s)) q).map fun r => (r.1, ((), r.2))).E f'
    rw [E_map, E_map]
    rcases q with q | i
    · rw [dH_inl, E_map, pH_inl]
      cases q with
      | info i g =>
        rw [bH_info, plainH, E_run_map, hc]
        exact read1_le hR ag fun r e _ v a => hf _ _ _ ⟨rfl, rfl, w, v ▸ h.ext hS e a⟩
      | get i r => rw [bH_get, plainH, ← h.got, E_ret]; exact hf _ _ _ ⟨rfl, rfl, w, h⟩
      | opn i r =>
        rw [bH_opn, plainH]
        split
        · rename_i ok
          rw [E_run_map, hc]
          refine readAll_le hR _ _ _ _ ag fun x e t v a => hf _ _ _ ⟨rfl, rfl, w, ?_⟩
          simp only [v]
          cases hx : x.1.1 with
          | false => exact h.ext hS e a
          | true => exact (h.ext hS e a).opn ok.2.2.1 ok.2.2.2 (t hx)
        · rw [E_ret]; exact hf _ _ _ ⟨rfl, rfl, w, h⟩
    · rw [dH_inr, pH_inr]
      split
      · rename_i hi; rw [E_pure, E_pure]; exact hf _ _ _ ⟨rfl, rfl, _, h.fall hS hi⟩
      · rw [E_zero_dist, E_zero_dist]; exact Rat.le_refl
  · simp only at e1 e2 h; subst e1 e2
    show (wrap (sched Pt L X O A C).step (dA R S B) ((), (c, (b, s))) q).E f ≤
      (wrap (relay S L A C).step (pA R S B) ((), (c, (z, s))) q).E f'
    rw [E_wrap, E_wrap]
    rcases q with (⟨i, r⟩ | a) | _
    · simp only [sched, relay, E_ask, dA_who, pA_who, E_pure, pA_net, ans, E_run_bind]
      rw [E_grab R c z s _ fun p m => by
        obtain ⟨g, _, m⟩ := List.mem_flatMap.1 m; obtain ⟨j, n, rfl⟩ := List.mem_map.1 m; exact n]
      simp only [pA_net, ans]
      by_cases hi : i ∈ c
      · rw [if_pos hi, if_neg fun p => p.1 hi, E_ret, E_ret]; exact hf _ _ _ ⟨rfl, rfl, w, h⟩
      · rw [if_neg hi, E_ask, dA_bit]
        by_cases k : b.Asked i r ∧ ∀ j ∈ r.W, mem c j = false → b.Asked j r
        · have p := h.relay hS hi k.1 k.2
          obtain ⟨v, hv⟩ := k.1
          have e : found b.log i r = some (r.fn (b.c.val B.x0)) :=
            found_eq ((h.log _ hv).2.2.2 ▸ hv) fun y q => (h.log _ q).2.2.2
          rw [if_pos p]
          simp only [allow, eq_true k, decide_true, if_true, E_ret, E_ask, dA_log, (h.passes hS p).2, e]
          exact hf _ _ _ ⟨rfl, rfl, w, h.take k.1⟩
        · rw [if_neg fun p => k (h.passes hS p).1]
          simp only [allow, eq_false k, decide_false, if_false, E_ret]
          exact hf _ _ _ ⟨rfl, rfl, w, h⟩
    · simp only [sched, relay, E_ask, dA_who, pA_who, E_pure, dA_src, pA_src, E_ret]
      exact E_mono_supp fun r hr => hf _ _ _ ⟨rfl, rfl, w, hR.adv _ _ _ hr ▸ h⟩
    · simp only [sched, relay, E_ask, dA_who, pA_who, E_pure, E_ret]; exact hf _ _ _ ⟨rfl, rfl, w, h⟩

/-- The same for a program on the layer. -/
theorem scheme_serves {In Sl HX HY : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (uY : List HY) (hS : S.Ok B)
    (hD : S.Fair D) (mD : D.mass = 1) (hR : Fixed R val) :
    Le 0 (schemeA Γ ok uY ((sched Pt _ X O A C).on (boxA S.fit B R))) (schemeA Γ ok uY ((relay S _ A C).on (plain S B D R val))) :=
  ((plain_serves R hS hD mD hR).parL (oracle uY)).proto _

end Frm.Ad.Eng
