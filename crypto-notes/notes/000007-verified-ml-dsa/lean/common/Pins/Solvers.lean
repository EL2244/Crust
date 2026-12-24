import Pins.SolverDef
import Pins.Problems
import Quant.Pin
import Signer.AloneDef
/-! The standard forms of the quantum solvers, stated on paths. -/
namespace MlDsa.Pins
open Skel Skel.Q Skel.Dist Signer Quant Problems Classical

section
variable {X X' Q Q' α : Type} {R : Reg X Y} {R' : Reg X' Y}
theorem length_iff (T : QP R Q Y α) (c) : T.Budget (fun _ => 1) 1 c ↔ ∀ l, Path false T l → l.length ≤ c := by
  have e : ∀ l : List (Q ⊕ Table X Y), (l.map (Sum.elim (fun _ => 1) fun _ => 1)).sum = l.length := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simp only [List.map_cons, List.sum_cons, Sum.elim_inl, Sum.elim_inr, ih, List.length_cons] <;> omega
  haveI : Nonempty Y := ⟨fun _ => 0⟩
  simp only [Pin.budget_iff, e]
theorem shorter_iff (T' : QP R' Q' Y α) (T : QP R Q Y α) :
    (∀ c, T.Budget (fun _ => 1) 1 c → T'.Budget (fun _ => 1) 1 c) ↔ Shorter T' T := by
  simp only [length_iff]
  refine ⟨fun h l' p => byContradiction fun n => ?_, fun h c b l' p => have ⟨l, q, z⟩ := h l' p; Nat.le_trans z (b l q)⟩
  have a : ∀ l, Path false T l → l.length < l'.length := fun l q => Nat.not_le.1 fun z => n ⟨l, q, z⟩
  have b := h (l'.length - 1) (fun l q => by have := a l q; omega) l' p
  have := a [] (.stop _)
  omega
theorem asks_iff {A : Type} [Nonempty A] (p : Q → Prop) (T : QP R Q A α) : QAsks p T ↔ ∀ l, Path false T l → ∀ x, .inl x ∈ l → p x := by
  refine ⟨fun h l w => ?_, fun h => ?_⟩
  · induction w with
    | stop T => exact fun _ m => nomatch m
    | ask q k a l _ ih => exact fun x m => (List.mem_cons.1 m).elim (fun e => Sum.inl.inj e ▸ h.1) (ih (h.2 a) x)
    | coin d k b l s _ ih => exact ih (h b (s.resolve_left Bool.false_ne_true))
    | meas I k o l _ ih => exact ih (h o)
    | qry u k l _ ih => exact fun x m => ih h x ((List.mem_cons.1 m).resolve_left nofun)
  · induction T with
    | ret x => trivial
    | ask q k ih =>
      exact ⟨h _ (.ask q k Classical.ofNonempty [] (.stop _)) q List.mem_cons_self,
        fun a => ih a fun l w x m => h _ (.ask q k a l w) x (List.mem_cons_of_mem _ m)⟩
    | coin d k ih => exact fun b s => ih b fun l w => h l (.coin d k b l (.inr s) w)
    | meas I k ih => exact fun o => ih o fun l w => h l (.meas I k o l w)
    | qry u k ih => exact ih fun l w x m => h _ (.qry u k l w) x (List.mem_cons_of_mem _ m)

variable (inH : X → Option Bytes)
theorem spare_born [DecidableEq X] (h : X → Y) {T : QP R X Y α} (a : QAsks (fun p => (inH p).isSome) T) (v : R.V) :
    Cover.Rets (·.2 = []) ((T.born h v).via (spare inH) []) := by
  induction T generalizing v with
  | ret x => exact rfl
  | ask q k ih =>
    obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 a.1
    simp only [QP.born, Prog.via, spare, e, Prog.bind]
    exact fun y => ih y (a.2 y) v
  | coin d k ih => exact fun b s => ih b (a b s) v
  | meas I k ih => exact fun o _ => ih o (a o) _
  | qry u k ih => exact ih a _
theorem spare_read [DecidableEq X] (y0 : Y) (l : List X) (a : ∀ x ∈ l, (inH x).isSome) (K : (X → Y) → Prog X Y α)
    (b : ∀ h, Cover.Rets (·.2 = []) ((K h).via (spare inH) [])) :
    Cover.Rets (·.2 = []) (((readAll y0 l).bind K).via (spare inH) []) := by
  have assoc : ∀ {β γ : Type} (P : Prog X Y β) (f : β → γ) (K : γ → Prog X Y α), (P.map f).bind K = P.bind fun x => K (f x) := fun P f K => by
    induction P with
    | ret x => rfl
    | ask q k ih => exact congrArg (Prog.ask q) (funext ih)
    | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
  induction l generalizing K with
  | nil => exact b _
  | cons x l ih =>
    obtain ⟨m, e⟩ := Option.isSome_iff_exists.1 (a x List.mem_cons_self)
    simp only [readAll, Prog.via, spare, e, Prog.bind, assoc]
    exact fun y => ih (fun z hz => a z (List.mem_cons_of_mem _ hz)) _ fun h => b _
end

theorem xor_eq (y a : Y) : xorY y a = fun i => y i ^^^ a i := funext fun i => Fin.ext (by
  show (y i).val ^^^ (a i).val = ((y i).val ^^^ (a i).val) % 256
  exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (y i).isLt (a i).isLt)).symm)
theorem split_iff (G : Reg XQ Y) : Nonempty (Split G) ↔ ∃ (C : Type) (_ : FinSum.FinT C) (p : C → XQ) (e : C × Y → G.B),
    (∀ b, ∃ x, e x = b) ∧ (∀ x x', e x = e x' → x = x') ∧
    ∀ c y a, G.pt (e (c, y)) = p c ∧ G.act a (e (c, y)) = e (c, fun i => y i ^^^ a i) :=
  ⟨fun ⟨S⟩ => ⟨S.C, S.fin, S.p, fun x => S.join x.1 x.2, fun b => ⟨S.part b, S.join_part b⟩,
      fun x x' h => (S.part_join x.1 x.2).symm.trans ((congrArg S.part h).trans (S.part_join ..)),
      fun c y a => ⟨S.pt_join c y, xor_eq y a ▸ S.act_join c y a⟩⟩,
    fun ⟨C, _, p, e, on, inj, h⟩ => ⟨{
      C, p
      join c y := e (c, y)
      part b := choose (on b)
      part_join c y := inj _ _ (choose_spec (on _))
      join_part b := choose_spec (on b)
      pt_join c y := (h c y y).1
      act_join c y a := xor_eq y a ▸ (h c y a).2 }⟩⟩
theorem split_moves {G : Reg XQ Y} (S : Split G) (a b) (h : G.act a b = b) : a = fun _ => 0 := by
  rw [← S.join_part b, S.act_join] at h
  have e := (Prod.mk.inj ((S.part_join ..).symm.trans ((congrArg S.part h).trans (S.part_join ..)))).2
  refine funext fun i => Fin.ext ?_
  have z : ((S.part b).2 i).val ^^^ (a i).val = ((S.part b).2 i).val := congrArg (fun f => (f i).val) e
  have := congrArg (((S.part b).2 i).val ^^^ ·) z
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact this
theorem held_unsplit (G : Reg XQ Y) (h : ∃ b, held (G.pt b)) : ¬ Nonempty (Split (reg G)) := fun ⟨S⟩ =>
  have ⟨b, z⟩ := h
  absurd (congrFun (split_moves S (fun _ => 1) b (if_pos z)) 0) (by decide)
theorem wide_split {G : Reg XQ Y} (S : Split G) : Nonempty (Split S.wide) := ⟨{
  C := S.C × Y
  join c y := (c.1, y, c.2)
  part b := ((b.1, b.2.2), b.2.1)
  part_join _ _ := rfl
  join_part _ := rfl
  p c := S.p c.1
  pt_join _ _ := rfl
  act_join _ _ _ := rfl }⟩

attribute [local irreducible] advMLWE succSTM succMSIS in
theorem standard_iff (B B' : Signer.QRed) : Standard B B' ↔
    advMLWE B'.den.dist = advMLWE B.den.dist ∧ succSTM B'.den.solve = succSTM B.den.solve ∧ succMSIS B'.den.short = succMSIS B.den.short ∧
    ∀ sb M t, (Unwritten (B'.dist M t) ∧ Unwritten (B'.solve sb M t) ∧ Unwritten (B'.short M)) ∧
      Shorter (B'.dist M t) (B.dist M t) ∧ Shorter (B'.solve sb M t) (B.solve sb M t) ∧ Shorter (B'.short M) (B.short M) := by
  simp only [Unwritten, ← Pin.plain_iff, ← shorter_iff, Standard]
  generalize B.den = D, B'.den = D'
  exact ⟨fun ⟨p, ⟨a, b, c⟩, n⟩ => ⟨a, b, c, fun sb M t => ⟨⟨((p M).2 t).1, ((p M).2 t).2 sb, (p M).1⟩,
      fun c => ((n c M).2 t).1, fun c => ((n c M).2 t).2 sb, fun c => (n c M).1⟩⟩,
    fun ⟨a, b, c, h⟩ => have s : Sb := fun _ _ => 0
      ⟨fun M => ⟨(h s M []).1.2.2, fun t => ⟨(h s M t).1.1, fun sb => (h sb M t).1.2.1⟩⟩, ⟨a, b, c⟩,
        fun c M => ⟨(h s M []).2.2.2 c, fun t => ⟨(h s M t).2.1 c, fun sb => (h sb M t).2.2.1 c⟩⟩⟩⟩
theorem standard_cases (G : Reg XQ Y) : let I := idle G
    let calling (u : Table XQ Y) : Signer.QRed := { I with short _ := .qry u (.ofProg .fail) }
    Standard I I ∧ Standard (calling []) I ∧ ¬ Standard I (calling []) ∧ (∀ u, u ≠ [] → ¬ Standard (calling u) (calling u)) ∧
      ¬ Standard { I with dist M t := .ret (∃ s, Lattice.Small Params.η (256 * (Params.l + Params.k)) s ∧ t = Lattice.sample M s) } I := by
  intro I calling
  have p : ∀ {α : Type}, Plain (.ofProg .fail : QP G XQ Y α) := Pin.calls_plain 0
  have b : ∀ {α : Type} c, (.ofProg .fail : QP G XQ Y α).Budget (fun _ => 1) 1 c := fun _ e => e.elim
  have M₀ : Mat := fun _ _ => 0
  refine ⟨⟨fun _ => ⟨p, fun _ => ⟨p, fun _ => p⟩⟩, ⟨rfl, rfl, rfl⟩, fun _ _ => ⟨id, fun _ => ⟨id, fun _ => id⟩⟩⟩,
    ⟨fun _ => ⟨p, fun _ => ⟨p, fun _ => p⟩⟩, ⟨rfl, rfl, ?_⟩, fun _ _ => ⟨fun _ => b _, fun _ => ⟨id, fun _ => id⟩⟩⟩,
    fun h => absurd ((h.2.2 0 M₀).1 (b _)).1 (by decide), fun u n h => n (h.1 M₀).1.1, fun h => ?_⟩
  · refine congrArg succMSIS (funext fun M => ?_)
    simp only [I, calling, idle, Signer.QRed.den, QP.den, QP.born]
    congr 2
    funext h
    exact (@QP.born_ofProg _ _ _ _ _ _ (_) ..).trans (@QP.born_ofProg _ _ _ _ _ _ (_) ..).symm
  · have z : advMLWE I.den.dist = 0 := learning.2.1 fun M => I.den.dist M []
    have w := learning.2.2
    refine absurd (Rat.le_trans w (le_of_eq' (Eq.trans ?_ (h.2.1.1.symm.trans z)))) (by decide +kernel)
    have e : ∀ x : Bool, ((@QP.den _ _ G _ _ _ (fun a b => propDecidable (a = b)) id (.ret x)).out
        ⟨_, .pure [], @lazy _ _ (fun a b => propDecidable (a = b)) (FinSum.univ Y)⟩).Pr id = (Dist.pure x).Pr id := fun x =>
      (Pin.out_ofProg _ _ (.ret x) _).trans (by simp only [Prog.out, Prog.run, E_map, E_bind, E_pure, Dist.Pr])
    unfold advMLWE
    exact congr (congrArg (· - ·) (E_congr _ fun M => E_congr _ fun s => (e _).symm)) (E_congr _ fun M => E_congr _ fun t => (e _).symm)

attribute [local irreducible] succSTM in
theorem alone_iff (B B' : Quant.QRed) : Alone B B' ↔ succSTM B'.den.solve = succSTM B.den.solve ∧ (∀ x ∈ B'.R.pts, ∃ m, B'.inH x = some m) ∧
    ∀ sb M t, Unwritten (B'.solve sb M t) ∧ Shorter (B'.solve sb M t) (B.solve sb M t) ∧
      ∀ l, Path false (B'.solve sb M t) l → ∀ x, .inl x ∈ l → ∃ m, B'.inH x = some m := by
  haveI : Nonempty Y := ⟨fun _ => 0⟩
  simp only [Unwritten, ← Pin.plain_iff, ← shorter_iff, ← asks_iff, ← Option.isSome_iff_exists, Alone]
  generalize B.den = D, B'.den = D'
  exact ⟨fun ⟨r, a, h⟩ => ⟨a, fun x m => have ⟨b, _, e⟩ := List.mem_map.1 m; e ▸ r b,
      fun sb M t => ⟨(h sb M t).1, (h sb M t).2.2, (h sb M t).2.1⟩⟩,
    fun ⟨a, r, h⟩ => ⟨fun b => r _ (List.mem_map.2 ⟨b, B'.R.all b, rfl⟩), a, fun sb M t => ⟨(h sb M t).1, (h sb M t).2.2, (h sb M t).2.1⟩⟩⟩
theorem alone_spare (B B' : Quant.QRed) (h : Alone B B') (sb M t) :
    Cover.Rets (·.2 = []) (((B'.solve sb M t).den id).via (spare B'.inH) []) :=
  spare_read _ _ _ (fun x m => have ⟨b, _, e⟩ := List.mem_map.1 m; e ▸ h.1 b) _ fun f => spare_born _ f (h.2.2 sb M t).2.1 _
theorem alone_cases (G : Reg XQ Y) :
    let asking (x : XQ) : Quant.QRed := ⟨XQ, inH, G, fun _ _ => .ret false, fun _ _ _ => .ask x fun _ => .ofProg .fail⟩
    ∀ x, Alone (asking x) (asking x) ↔ ∀ x' ∈ x :: G.pts, ∃ m, x' = hpt m := by
  intro asking x
  have e : ∀ x, (inH x).isSome ↔ ∃ m, x = hpt m := fun x => by simp only [Option.isSome_iff_exists, Pin.inH_iff]
  refine ⟨fun h x' m => (e _).1 ((List.mem_cons.1 m).elim (fun z => z ▸ (h.2.2 (fun _ _ => 0) (fun _ _ => 0) []).2.1.1)
      fun m => have ⟨b, _, z⟩ := List.mem_map.1 m; z ▸ h.1 b),
    fun h => ⟨fun b => (e _).2 (h _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨b, G.all b, rfl⟩))), rfl,
      fun _ _ _ => ⟨fun _ b => b.elim, ⟨(e _).2 (h _ List.mem_cons_self), fun _ b => b.elim⟩, fun _ => id⟩⟩⟩
end MlDsa.Pins
