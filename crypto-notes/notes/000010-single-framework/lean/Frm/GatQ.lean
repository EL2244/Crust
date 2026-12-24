import Frm.GatCov
import Frm.GatMain
namespace Frm.Sum
open Skel Comp Classical Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
abbrev Loc (Pt R L X O : Type) := GReq Pt L X O → Pt → (Nat → R → X) → O
/-- Each member computes a piece from its rows of the named records, and the pieces add up to the value. -/
def Adds (S : Par Pt R K) (loc : Loc Pt R L X O) (Q' : GReq Pt L X O → Prop) : Prop :=
  ∀ x, Q' x → x.gate = false ∧ x.r.W.Nodup ∧ (∃ c, ∀ j ∈ x.r.W, S.com j = c) ∧
    (∀ j a b, (∀ g ∈ x.r.G, a g = b g) → loc x j a = loc x j b) ∧
    ∀ (val : Nat → X) (ρ : Nat → Nat → X), msum K x.r.W (fun j => loc x j fun g => S.share (ρ g) (val g) j) = x.r.fn val
abbrev QSt (Pt R Pb L X O : Type) := (Pt → Cache Pb (R → X)) × (Pt → Mark Pt L X O)
abbrev QH (Pt L X O : Type) := (Pt × Nat) ⊕ (Pt × GReq Pt L X O)
variable (S : Par Pt R K) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop)
noncomputable def quadH (s : QSt Pt R Pb L X O) :
    GH Pt L X O → Prog (QH Pt L X O) (Option (Pb × (R → X)) ⊕ O) (BB Pb O × QSt Pt R Pb L X O)
  | .inl (.info i g) => (inL (read1 (s.1 i) i g)).map fun y => (.pub y.1, (put s.1 i y.2, s.2))
  | .inl (.opn _ _) => .ret (.bit false, s)
  | .inl (.get _ _) => .ret (.val none, s)
  | .inr (i, x) => if cor i = false ∧ i ∈ x.r.W ∧ Q' x then (inL (readAll i x.r.G (s.1 i))).map fun y =>
      (.bit y.1, (put s.1 i y.2, if y.1 then put s.2 i { s.2 i with asked := put (s.2 i).asked x true } else s.2))
    else .ret (.bit false, s)
noncomputable def quadN (s : QSt Pt R Pb L X O) (q : Pt × GReq Pt L X O) :
    Prog (QH Pt L X O) (Option (Pb × (R → X)) ⊕ O) (Option O × QSt Pt R Pb L X O) :=
  if (s.2 q.1).asked q.2 = true ∧ (s.2 q.1).sent q.2 = false then (inR (call q)).map fun p =>
    (some (loc q.2 q.1 ((s.1 q.1).val fun _ => 0) + p), (s.1, put s.2 q.1 { s.2 q.1 with sent := put (s.2 q.1).sent q.2 true }))
  else .ret (none, s)
noncomputable def quads : Proto (GH Pt L X O) (BB Pb O) (Pt × GReq Pt L X O) (Option O) (QH Pt L X O) (Option (Pb × (R → X)) ⊕ O) :=
  ⟨QSt Pt R Pb L X O, (fun _ _ => none, fun _ => {}), quadH cor Q', quadN (K := K) loc⟩
/-- **The MPC layer** on a source of shares Y and pads. -/
noncomputable def quadEngine (K : Type) [CommRing K] [Mod K X] [Mod K O] (loc : Loc Pt R L X O) (cor : Pt → Bool)
    (Q' : GReq Pt L X O → Prop) (d : Dist O) (Y : Src Pt Pb (R → X) A C) := (quads (K := K) loc cor Q').on (Y.par (pads K cor d))
noncomputable def knownQ (v : Vis X) (x : GReq Pt L X O) : O :=
  msum K (x.r.W.filter cor) fun j => loc x j fun g => S.share (v.at K (g, S.com j)) 0 j
abbrev QA (Pt L X O A : Type) := (Pt × GReq Pt L X O) ⊕ ((DN Pt X ⊕ A) ⊕ Empty)
abbrev QC (R X O C : Type) := Option O ⊕ ((Option (R → X) ⊕ C) ⊕ Empty)
noncomputable def quadStep (d : Dist O) (A C : Type) (s : Vis X × Msgs Pt L X O) :
    QA Pt L X O A → Prog (JA Pt L X O A) (JC Pt L X O C) (QC R X O C × (Vis X × Msgs Pt L X O))
  | .inl (i, x) => gLog.bind fun l =>
      if (i, x) ∈ l ∧ i ∉ keys (s.2 x) then
        (if Last cor (s.2 x) x.r.W i then (.ask (.inl (.inr (.look x))) fun b => match b with
            | .inl (.inr (.val (some v))) => .ret (v + neg K (knownQ S loc cor s.1 x) + neg K (msum K (s.2 x) (·.2)))
            | _ => Prog.fail : Prog (JA Pt L X O A) (JC Pt L X O C) O)
          else .coin d .ret).map fun y => (.inl (some y), (s.1, put s.2 x ((i, y) :: s.2 x)))
      else .ret (.inl none, s)
  | .inr (.inl (.inl (.set g c ρ))) =>
      if s.1 (g, c) = none then .ret (.inr (.inl (.inl none)), (put s.1 (g, c) (some ρ), s.2)) else Prog.fail
  | .inr (.inl (.inl (.peek g j))) => if cor j then
      .ret (.inr (.inl (.inl (some (S.share (s.1.at K (g, S.com j)) 0 j)))), (s.1.fix K (g, S.com j), s.2))
      else .ret (.inr (.inl (.inl none)), s)
  | .inr (.inl (.inr a)) => (inR (call a)).map fun c => (.inr (.inl (.inr c)), s)
  | .inr (.inr e) => e.elim
noncomputable def quadSim (d : Dist O) (A C : Type) : Simu (QA Pt L X O A) (QC R X O C) (JA Pt L X O A) (JC Pt L X O C) :=
  ⟨Vis X × Msgs Pt L X O, (fun _ => none, fun _ => []), quadStep S loc cor d A C⟩

structure Ey (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (sh : Pt → Cache Pb (R → X))
    (mk : Pt → Mark Pt L X O) (pd ms : Msgs Pt L X O) (gl : GL Pt L X O) : Prop where
  asked : ∀ i x, (mk i).asked x = true ↔ (i, x) ∈ gl
  ok : ∀ i x, (i, x) ∈ gl → cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ ∀ g ∈ x.r.G, (sh i g).isSome
  sent : ∀ i x, (mk i).sent x = true ↔ i ∈ keys (pd x)
  sub : ∀ x, ∀ i ∈ keys (pd x), (i, x) ∈ gl
  nd : ∀ x, (keys (pd x)).Nodup
  ms : ∀ x, ms x = (pd x).map fun e => (e.1, (Mod.toAdd (K := K)).add (loc x e.1 ((sh e.1).val fun _ => 0)) e.2)
variable {S loc cor Q'} {sh : Pt → Cache Pb (R → X)} {mk : Pt → Mark Pt L X O} {pd ms : Msgs Pt L X O} {gl : GL Pt L X O}
theorem Ey.keys_ms (h : Ey (K := K) loc cor Q' sh mk pd ms gl) (x) : keys (ms x) = keys (pd x) := by
  rw [h.ms, keys, keys, List.map_map]; rfl
theorem Ey.grow (hA : Adds S loc Q') (h : Ey (K := K) loc cor Q' sh mk pd ms gl) {i a} (g : Ext (sh i) a) :
    Ey (K := K) loc cor Q' (put sh i a) mk pd ms gl := by
  have G : ∀ j, Ext (sh j) (put sh i a j) := fun j => by
    by_cases e : j = i
    · subst e; rw [put_self]; exact g
    · rw [put_ne _ _ e]; exact Ext.refl _
  refine ⟨h.asked, fun i x m => ?_, h.sent, h.sub, h.nd, fun x => ?_⟩
  · obtain ⟨a, b, c, e⟩ := h.ok i x m
    exact ⟨a, b, c, fun k hk => (G i).some (e k hk)⟩
  · rw [h.ms]; refine List.map_congr_left fun e he => ?_
    obtain ⟨-, -, q, f⟩ := h.ok e.1 x (h.sub x _ (List.mem_map.2 ⟨e, he, rfl⟩))
    rw [(hA x q).2.2.2.1 e.1 _ _ fun a ha => ((G e.1).val _ (f a ha)).symm]
theorem Ey.ask (h : Ey (K := K) loc cor Q' sh mk pd ms gl) {i x} (o : cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ ∀ g ∈ x.r.G, (sh i g).isSome) :
    Ey (K := K) loc cor Q' sh (put mk i { mk i with asked := put (mk i).asked x true }) pd ms ((i, x) :: gl) := by
  refine ⟨fun j y => ?_, fun j y m => ?_, fun j y => ?_, fun y j m => List.mem_cons_of_mem _ (h.sub y j m), h.nd, h.ms⟩
  · by_cases e : j = i
    · subst e; rw [put_self]
      by_cases e' : y = x
      · subst e'; simp [put_self]
      · simp only [put_ne _ _ e', h.asked, List.mem_cons, Prod.mk.injEq, e', and_false, false_or]
    · simp only [put_ne _ _ e, h.asked, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
  · rcases List.mem_cons.1 m with e | m
    · cases e; exact o
    · exact h.ok j y m
  · rw [put_keep Mark.sent mk i ?_]
    · exact h.sent j y
    · rfl
theorem Ey.send (h : Ey (K := K) loc cor Q' sh mk pd ms gl) {i x} (a : (i, x) ∈ gl) (n : i ∉ keys (pd x)) (p : O) :
    Ey (K := K) loc cor Q' sh (put mk i { mk i with sent := put (mk i).sent x true }) (put pd x ((i, p) :: pd x))
      (put ms x ((i, loc x i ((sh i).val fun _ => 0) + p) :: ms x)) gl := by
  refine ⟨fun j y => ?_, h.ok, fun j y => ?_, fun y j m => ?_, fun y => ?_, fun y => ?_⟩
  · rw [put_keep Mark.asked mk i ?_]
    · exact h.asked j y
    · rfl
  · by_cases e' : y = x
    · subst e'; rw [put_self]
      by_cases e : j = i
      · subst e; simp [put_self, keys]
      · rw [put_ne _ _ e, h.sent]; simp only [keys, List.map_cons, List.mem_cons, e, false_or]
    · rw [put_ne pd _ e', ← h.sent]
      by_cases e : j = i
      · subst e; simp only [put_self, put_ne _ _ e']
      · rw [put_ne _ _ e]
  · by_cases e' : y = x
    · subst e'; rw [put_self] at m
      rcases List.mem_cons.1 m with e | m
      · cases e; exact a
      · exact h.sub _ j m
    · rw [put_ne _ _ e'] at m; exact h.sub y j m
  · by_cases e' : y = x
    · subst e'; rw [put_self]; exact List.nodup_cons.2 ⟨n, h.nd _⟩
    · rw [put_ne _ _ e']; exact h.nd y
  · by_cases e' : y = x
    · subst e'; rw [put_self, put_self, h.ms]; rfl
    · rw [put_ne _ _ e', put_ne _ _ e']; exact h.ms y
theorem Ey.total (h : Ey (K := K) loc cor Q' sh mk pd ms gl) (hS : S.Hides cor) (hA : Adds S loc Q') {x0 : X} {c : Cache Pb X}
    {v sv : Vis X} (hc : Core S x0 sh c v sv) {i x} (a : (i, x) ∈ gl) (n : i ∉ keys (pd x)) (l : Last cor (pd x) x.r.W i) :
    loc x i ((sh i).val fun _ => 0) + msum K (pd x) (fun e => loc x e.1 ((sh e.1).val fun _ => 0)) + knownQ S loc cor sv x =
      x.r.fn (c.val x0) := by
  obtain ⟨hi, hW, q, -⟩ := h.ok i x a
  obtain ⟨-, nd, ⟨k, hk⟩, rd, add⟩ := hA x q
  have mem : ∀ j, j ∈ i :: keys (pd x) ↔ j ∈ x.r.W.filter fun j => !cor j := fun j => by
    simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (rfl | m)
      · exact ⟨hW, hi⟩
      · exact ⟨(h.ok j x (h.sub x j m)).2.1, (h.ok j x (h.sub x j m)).1⟩
    · rintro ⟨m, o⟩
      by_cases e : j = i
      · exact .inl e
      · exact .inr (l j m o e)
  have e1 : loc x i ((sh i).val fun _ => 0) + msum K (pd x) (fun e => loc x e.1 ((sh e.1).val fun _ => 0)) =
      msum K (i :: keys (pd x)) fun j => loc x j ((sh j).val fun _ => 0) := by rw [msum_cons, keys, msum_map]
  rw [e1, ← add (c.val x0) fun g => v.at K (g, k), msum_split (K := K) x.r.W cor,
    ← msum_perm ((List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨n, h.nd x⟩) (nd.sublist List.filter_sublist)).2 mem)]
  congr 1
  · refine msum_congr fun j m => ?_
    obtain ⟨-, w, -, g⟩ := h.ok j x ((List.mem_cons.1 m).elim (fun e => e ▸ a) (h.sub x j))
    refine rd j _ _ fun b hb => ?_
    obtain ⟨h1, -, h3⟩ := hc.held j b (g b hb)
    cases hy : c b with
    | none => rw [hy] at h1; cases h1
    | some y => simp only [Cache.val, h3, hy, Option.map_some, Option.getD_some, hk j w]
  · refine msum_congr fun j m => ?_
    obtain ⟨w, o⟩ := List.mem_filter.1 m
    simp only [hS.peek o, hk j w, hc.link]

end Frm.Sum
