import Frm.LssServeRead
import Frm.PadsAll
namespace Frm.Sum
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Lss
set_option linter.unusedSectionVars false
variable {Pt R K Pb L X O A C A₂ C₂ : Type} [CommRing K] [Mod K X] [Mod K O]

/-- P gives pads that add up to zero. I links a state to the lists of pads given to honest members. Once all of them have one,
the program rest of the adversary returns a value that brings the sum of those pads to zero. -/
structure Zeros (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (P : Res (Pt × GReq Pt L X O) O A₂ C₂) where
  I : P.σ → Msgs Pt L X O → Prop
  rest : GReq Pt L X O → Prog A₂ C₂ O
  init : ∀ c f, (∀ s, I s (fun _ => []) → c ≤ f s) → c ≤ P.init.E f
  step : ∀ s pd i x, I s pd → i ∉ keys (pd x) → ∀ c f,
    (∀ p t, I t (put pd x ((i, p) :: pd x)) → c ≤ f (p, t)) → c ≤ (P.hon s (i, x)).E f
  last : ∀ s pd x, I s pd → pd x ≠ [] → (keys (pd x)).Perm (honest cor x.r.W) → ∀ c f,
    (∀ u t, I t pd → msum K (pd x) (·.2) + u = 0 → c ≤ f (u, t)) → c ≤ ((rest x).run P.adv s).E f

def Closed (K : Type) [CommRing K] [Mod K O] (cor : Pt → Bool) (pd : Msgs Pt L X O) : Prop :=
  ∀ x, pd x ≠ [] → (∀ j ∈ x.r.W, cor j = false → j ∈ keys (pd x)) → msum K (pd x) (·.2) = 0
theorem Closed.put {cor : Pt → Bool} {pd : Msgs Pt L X O} (h : Closed K cor pd) {i x p}
    (e : Last cor (pd x) x.r.W i → p = neg K (msum K (pd x) (·.2))) : Closed K cor (put pd x ((i, p) :: pd x)) := fun y n all => by
  by_cases w : y = x
  · subst w
    rw [put_self] at all ⊢
    rw [msum_cons, e fun j a b c => (List.mem_cons.1 (all j a b)).resolve_left c, Mod.add_comm (K := K)]
    exact add_neg _
  · rw [put_ne _ _ w] at n all ⊢; exact h y n all
theorem le_pad {d : Dist O} (hd : d.mass = 1) (q : Prop) (a : O) {c : Rat} {f : O → Rat} (h : ∀ p, (q → p = a) → c ≤ f p) :
    c ≤ (if q then Dist.pure a else d).E f := by
  split
  · rw [E_pure]; exact h _ fun _ => rfl
  · next n => exact le_E hd fun p => h p fun x => absurd x n
/-- Pads over all of W, when the adversary names none: the pads of corrupt members are 0. -/
noncomputable def padsAllZero (cor : Pt → Bool) {d : Dist O} (hd : d.mass = 1) : Zeros K cor (padsAll (L := L) (X := X) K cor d) where
  I s pd := s = (fun _ _ => (0 : O), pd) ∧ Closed K cor pd
  rest _ := .ret 0
  init c f h := Rat.le_trans (h _ ⟨rfl, fun _ n => absurd rfl n⟩) (le_of_eq' (E_pure _ f).symm)
  step := fun _ s i x ⟨e, hI⟩ n c f h => by
    subst e
    change _ × PadSt Pt L X O → Rat at f
    show _ ≤ (paAll K cor d (fun _ _ => (0 : O), s) (i, x)).E f
    rw [paAll_new n, E_map]
    refine le_pad hd _ _ fun p e => h p _ ⟨rfl, hI.put fun l => ?_⟩
    rw [e l, corSum, msum_zero, neg, neg, smul_zero, madd_zero]
  last s pd x hI n all c f h := Rat.le_trans (h 0 s hI (by rw [hI.2 x n fun j a b => all.mem_iff.2 (mem_honest.2 ⟨a, b⟩), madd_zero]))
    (le_of_eq' (E_ret _ _ _ _).symm)

section relay
variable {Q B : Type} (K) (cor : Pt → Bool) (loc : Loc Pt R L X O) (ask : Pt × GReq Pt L X O → Q) (ans : B → Option O)
  (pk : Nat × Pt → Q) (pa : B → Option (R → X)) (rest : GReq Pt L X O → Prog Q B O) (pass : A → Prog Q B C)
/-- Activate the listed parties and add their messages. -/
def collect (x : GReq Pt L X O) : List Pt → Prog Q B O
  | [] => .ret 0
  | i :: l => .ask (ask (i, x)) fun b => (collect x l).map fun u => (ans b).getD 0 + u
/-- The messages of the honest members, the pieces of the corrupt members from their shares, and their pads. -/
noncomputable def addUp (x : GReq Pt L X O) : Prog Q B O :=
  (collect K ask ans x (honest cor x.r.W)).bind fun u => (peeks (K := K) pk pa (corShares cor x.r.G x.r.W)).bind fun y =>
    (rest x).map fun w => u + msum K (x.r.W.filter cor) (fun j => loc x j fun g => y (g, j)) + w
/-- **The coordinator that adds**, with corrupt members that follow the protocol. -/
noncomputable def adder : Simu (GReq Pt L X O ⊕ A) (O ⊕ C) Q B :=
  ⟨Unit, (), fun _ q => match q with
    | .inl x => (addUp K cor loc ask ans pk pa rest x).map fun v => (.inl v, ())
    | .inr a => (pass a).map fun c => (.inr c, ())⟩

variable {K cor loc ask ans pk pa rest} {σ : Type} {st : Step σ Q B} {P : Res (Pt × GReq Pt L X O) O A₂ C₂} (Zs : Zeros K cor P)
  (mk : (Pt → Mark Pt L X O) → P.σ → σ) {x : GReq Pt L X O} {val : Pt → O}
theorem adder_l (s : σ) (G : (O ⊕ C) × (Unit × σ) → Rat) : (wrap (adder K cor loc ask ans pk pa rest pass).step st ((), s) (.inl x)).E G =
    ((addUp K cor loc ask ans pk pa rest x).run st s).E fun r => G (.inl r.1, ((), r.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
theorem adder_r (s : σ) (a : A) (G : (O ⊕ C) × (Unit × σ) → Rat) : (wrap (adder K cor loc ask ans pk pa rest pass).step st ((), s) (.inr a)).E G =
    ((pass a).run st s).E fun r => G (.inr r.1, ((), r.2)) :=
  (E_wrap _ _ _ _ _ _).trans (E_run_map _ _ _ _ _)
def Sends (st : Step σ Q B) (ask : Pt × GReq Pt L X O → Q) (ans : B → Option O) (mk : (Pt → Mark Pt L X O) → P.σ → σ)
    (x : GReq Pt L X O) (val : Pt → O) : Prop :=
  ∀ m p i, (m i).asked x = true → (m i).sent x = false → ∃ b : O → B, (∀ o, ans (b o) = some o) ∧ ∀ G, (st (mk m p) (ask (i, x))).E G =
    (P.hon p (i, x)).E fun r => G (b (val i + r.1), mk (put m i { m i with sent := put (m i).sent x true }) r.2)
def Frame (x : GReq Pt L X O) (m m' : Pt → Mark Pt L X O) (pd pd' : Msgs Pt L X O) : Prop :=
  (∀ j, (m' j).asked = (m j).asked) ∧ ∀ y, y ≠ x → pd' y = pd y ∧ ∀ j, (m' j).sent y = (m j).sent y
theorem le_collect (hs : Sends (K := K) st ask ans mk x val) : ∀ (l : List Pt) m p pd, Zs.I p pd → l.Nodup →
    (∀ i ∈ l, (m i).asked x = true ∧ (m i).sent x = false ∧ i ∉ keys (pd x)) → ∀ c f,
    (∀ u m' p' pd', Zs.I p' pd' → Frame x m m' pd pd' → keys (pd' x) = l.reverse ++ keys (pd x) →
      u + msum K (pd x) (·.2) = msum K l val + msum K (pd' x) (·.2) → c ≤ f (u, mk m' p')) →
    c ≤ ((collect K ask ans x l).run st (mk m p)).E f
  | [], m, p, pd, hI, _, _, c, f, h => by
    rw [collect, E_ret]; exact h _ _ _ _ hI ⟨fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩ rfl rfl
  | i :: l, m, p, pd, hI, n, a, c, f, h => by
    obtain ⟨a3, a4, a5⟩ := a i (List.mem_cons_self ..)
    obtain ⟨b, hb, e⟩ := hs m p i a3 a4
    have n' := List.nodup_cons.1 n
    rw [collect, E_ask, e]
    refine Zs.step p pd i x hI a5 _ _ fun o t hI' => ?_
    simp only [E_run_map, hb, Option.getD_some]
    refine le_collect hs l _ t _ hI' n'.2 (fun j w => ?_) _ _ fun u m' p' pd' hI'' fr k s =>
      h _ m' p' pd' hI'' ⟨fun j => ?_, fun y w => ?_⟩ ?_ ?_
    · have ne : j ≠ i := fun z => n'.1 (z ▸ w)
      obtain ⟨b3, b4, b5⟩ := a j (List.mem_cons_of_mem _ w)
      rw [put_ne _ _ ne, put_self]
      exact ⟨b3, b4, fun z => (List.mem_cons.1 z).elim ne b5⟩
    · rw [fr.1, put_keep Mark.asked m i ?_]; rfl
    · refine ⟨by rw [(fr.2 y w).1, put_ne _ _ w], fun j => ?_⟩
      rw [(fr.2 y w).2, put_keep (fun z : Mark Pt L X O => z.sent y) m i (put_ne _ _ w)]
    · rw [k, put_self, List.reverse_cons, List.append_assoc]; rfl
    · rw [put_self, msum_cons] at s
      rw [msum_cons, Mod.add_assoc (K := K) (val i) (msum K l val), ← s, Mod.add_assoc (K := K), Mod.add_assoc (K := K),
        ← Mod.add_assoc (K := K) o, Mod.add_comm (K := K) o u, Mod.add_assoc (K := K) u]

theorem le_addUp {S : Par Pt R K} {Q' : GReq Pt L X O → Prop} (hA : Adds S loc Q') {x0 : X} {sh : Pt → Cache Pb (R → X)}
    {c : Cache Pb X} {v sv : Vis X} (hc : Lss.Core S x0 sh c v sv) (q : Q' x)
    (hs : Sends (K := K) st ask ans mk x fun j => loc x j ((sh j).val fun _ => (0 : X)))
    (hp : ∀ m p g j, cor j = true → (c g).isSome → (v (g, S.com j)).isSome → ∃ b,
      pa b = some (S.share (v.at K (g, S.com j)) (c.val x0 g) j) ∧ ∀ G, (st (mk m p) (pk (g, j))).E G = G (b, mk m p))
    (hr : ∀ m p G, ((rest x).run st (mk m p)).E G = ((Zs.rest x).run P.adv p).E fun r => G (r.1, mk m r.2))
    {m p pd} (hI : Zs.I p pd) (new : pd x = []) {i} (hi : i ∈ honest cor x.r.W)
    (all : ∀ j ∈ honest cor x.r.W, (m j).asked x = true ∧ (m j).sent x = false ∧ ∀ g ∈ x.r.G, (sh j g).isSome) (r f)
    (h : ∀ m' p' pd', Zs.I p' pd' → Frame x m m' pd pd' → r ≤ f (x.r.fn (c.val x0), mk m' p')) :
    r ≤ ((addUp K cor loc ask ans pk pa rest x).run st (mk m p)).E f := by
  obtain ⟨-, nd, ⟨k, hk⟩, rd, add⟩ := hA x q
  have nh : (honest cor x.r.W).Nodup := nd.sublist List.filter_sublist
  rw [addUp, E_run_bind]
  refine le_collect Zs mk hs _ m p pd hI nh (fun j w => ⟨(all j w).1, (all j w).2.1, by rw [new]; nofun⟩) _ _
    fun u m' p' pd' hI' fr ks s => ?_
  rw [new] at ks s
  obtain ⟨y, hy, e⟩ := E_peeks (K := K) pk pa (st := st) (s := mk m' p') (fun z => S.share (v.at K (z.1, S.com z.2)) (c.val x0 z.1) z.2)
    (corShares cor x.r.G x.r.W) fun ⟨g, j⟩ w => by
      obtain ⟨w1, w2, w3⟩ := mem_corShares.1 w
      obtain ⟨h1, h2, -⟩ := hc.held i g ((all i hi).2.2 g w1)
      exact hp m' p' g j w3 h1 (by rw [hk j w2, ← hk i (mem_honest.1 hi).1]; exact h2)
  simp only [E_run_bind, e, E_run_map, hr]
  have ks' : keys (pd' x) = (honest cor x.r.W).reverse := ks.trans (List.append_nil _)
  refine Zs.last p' pd' x hI' (fun z => ?_) (ks' ▸ List.reverse_perm _) _ _ fun w t hI'' z => ?_
  · have : i ∈ keys (pd' x) := by rw [ks', List.mem_reverse]; exact hi
    rw [z] at this; cases this
  · have : u + msum K (x.r.W.filter cor) (fun j => loc x j fun g => y (g, j)) + w = x.r.fn (c.val x0) := by
      rw [show u = _ from (madd_zero (K := K) u).symm.trans s, Mod.add_assoc (K := K), add4 (K := K), z, madd_zero,
        ← add (c.val x0) fun g => v.at K (g, k), msum_split (K := K) x.r.W cor]
      congr 1
      · refine msum_congr fun j w => rd j _ _ fun g hg => ?_
        obtain ⟨h1, -, h3⟩ := hc.held j g ((all j w).2.2 g hg)
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 h1
        simp only [Cache.val, h3, ez, Option.map_some, Option.getD_some, hk j (mem_honest.1 w).1]
      · refine msum_congr fun j w => rd j _ _ fun g hg => ?_
        have w' := List.mem_filter.1 w
        rw [hy (g, j) (mem_corShares.2 ⟨hg, w'.1, w'.2⟩), hk j w'.1]
    dsimp only; rw [this]
    exact h m' t pd' hI'' fr
end relay

/-- Who has asked holds the records, and nothing is sent on a sum that has not been added yet. -/
structure Pending (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (sh : Pt → Cache Pb (R → X)) (m : Pt → Mark Pt L X O)
    (pd : Msgs Pt L X O) (gl : List (Pt × GReq Pt L X O)) (done : List (GReq Pt L X O)) : Prop where
  ok : ∀ i x, (i, x) ∈ gl → (m i).asked x = true ∧ cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ ∀ g ∈ x.r.G, (sh i g).isSome
  new : ∀ x, x ∉ done → pd x = [] ∧ ∀ i, (m i).sent x = false
section
variable {cor : Pt → Bool} {Q' : GReq Pt L X O → Prop} {sh : Pt → Cache Pb (R → X)} {m m' : Pt → Mark Pt L X O}
  {pd pd' : Msgs Pt L X O} {gl : List (Pt × GReq Pt L X O)} {done : List (GReq Pt L X O)} (h : Pending cor Q' sh m pd gl done)
include h
theorem Pending.grow {i a} (e : Ext (sh i) a) : Pending cor Q' (put sh i a) m pd gl done :=
  ⟨fun j x w => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.ok j x w
    refine ⟨a1, a2, a3, a4, fun g hg => ?_⟩
    by_cases z : j = i
    · subst z; rw [put_self]; exact e.some (a5 g hg)
    · rw [put_ne _ _ z]; exact a5 g hg, h.new⟩
theorem Pending.ask {i x} (o : cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ ∀ g ∈ x.r.G, (sh i g).isSome) :
    Pending cor Q' sh (put m i { m i with asked := put (m i).asked x true }) pd ((i, x) :: gl) done := by
  refine ⟨fun j y w => ?_, fun y n => ⟨(h.new y n).1, fun j => ?_⟩⟩
  · rcases List.mem_cons.1 w with e | w'
    · cases e; exact ⟨by simp only [put_self], o⟩
    · have w2 := (h.ok j y w').1
      refine ⟨?_, (h.ok j y w').2⟩
      by_cases z : j = i
      · subst z; rw [put_self]
        by_cases z' : y = x
        · subst z'; simp only [put_self]
        · simp only [put_ne _ _ z']; exact w2
      · rw [put_ne _ _ z]; exact w2
  · rw [put_keep Mark.sent m i ?_]
    · exact (h.new y n).2 j
    · rfl
theorem Pending.add {x} (fr : Frame x m m' pd pd') : Pending cor Q' sh m' pd' gl (x :: done) :=
  ⟨fun i y w => by rw [fr.1]; exact h.ok i y w, fun y n => by
    have := not_or.1 fun z => n (List.mem_cons.2 z)
    exact ⟨(fr.2 y this.1).1.trans (h.new y this.2).1, fun i => ((fr.2 y this.1).2 i).trans ((h.new y this.2).2 i)⟩⟩
theorem Pending.ready {x} (n : x ∉ done) (all : AllAsked cor gl x) : Q' x ∧ pd x = [] ∧ (∃ i, i ∈ honest cor x.r.W) ∧
    ∀ j ∈ honest cor x.r.W, (m j).asked x = true ∧ (m j).sent x = false ∧ ∀ g ∈ x.r.G, (sh j g).isSome := by
  obtain ⟨⟨i, w⟩, a⟩ := all
  have o := h.ok i x w
  refine ⟨o.2.2.2.1, (h.new x n).1, ⟨i, mem_honest.2 ⟨o.2.2.1, o.2.1⟩⟩, fun j w => ?_⟩
  have := h.ok j x (a j (mem_honest.1 w).1 (mem_honest.1 w).2)
  exact ⟨this.1, (h.new x n).2 j, this.2.2.2.2⟩
end
end Frm.Sum
