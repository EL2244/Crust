import Frm.GatAlg
namespace Frm.Sum
open Lean.Grind Frm.Lss
variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O]
  {S : Par Pt R K} {co : List Pt → Pt × R → K} {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop}

noncomputable def pc (S : Par Pt R K) (co : List Pt → Pt × R → K) (ps : Pt → St Pt R Pb L X O) (x : GReq Pt L X O) (j : Pt) : O :=
  piece S co x.r.W j (S.ent j x.r ((ps j).sh.val fun _ => 0))
structure Ex (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (ps : Pt → St Pt R Pb L X O) (mk : Pt → Mark Pt L X O) (pd ms : Msgs Pt L X O) (gl : List (Pt × GReq Pt L X O)) : Prop where
  asked : ∀ i x, (mk i).asked x = true ↔ (i, x) ∈ gl
  ok : ∀ i x, (i, x) ∈ gl → B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ Lin K x.r.G x.r.fn ∧ ∀ g ∈ x.r.G, ((ps i).sh g).isSome
  sent : ∀ i x, (mk i).sent x = true ↔ i ∈ keys (pd x)
  sub : ∀ x, ∀ i ∈ keys (pd x), (i, x) ∈ gl
  nd : ∀ x, (keys (pd x)).Nodup
  ms : ∀ x, ms x = (pd x).map fun e => (e.1, pc S co ps x e.1 + e.2)
variable {ps ps' : Pt → St Pt R Pb L X O} {mk : Pt → Mark Pt L X O} {pd ms : Msgs Pt L X O} {gl : List (Pt × GReq Pt L X O)}

theorem Ex.keys_ms (h : Ex S co B Q' ps mk pd ms gl) (x) : keys (ms x) = keys (pd x) := by
  rw [h.ms, keys, keys, List.map_map]; rfl
theorem Ex.grow (h : Ex S co B Q' ps mk pd ms gl) (g : Grows ps ps') : Ex S co B Q' ps' mk pd ms gl := by
  refine ⟨h.asked, fun i x m => ?_, h.sent, h.sub, h.nd, fun x => ?_⟩
  · obtain ⟨a, b, c, d, e⟩ := h.ok i x m
    exact ⟨a, b, c, d, fun k hk => (g i).some (e k hk)⟩
  · rw [h.ms]; refine List.map_congr_left fun e he => ?_
    obtain ⟨-, -, -, d, f⟩ := h.ok e.1 x (h.sub x _ (List.mem_map.2 ⟨e, he, rfl⟩))
    have : S.ent e.1 x.r ((ps' e.1).sh.val fun _ => 0) = S.ent e.1 x.r ((ps e.1).sh.val fun _ => 0) := funext fun k => by
      unfold Par.ent; split
      · exact d.reads _ _ fun a ha => by rw [(g e.1).val _ (f a ha)]
      · rfl
    simp only [pc, this]
theorem Ex.ask (h : Ex S co B Q' ps mk pd ms gl) {i x}
    (o : B.cor i = false ∧ i ∈ x.r.W ∧ Q' x ∧ Lin K x.r.G x.r.fn ∧ ∀ g ∈ x.r.G, ((ps i).sh g).isSome) :
    Ex S co B Q' ps (put mk i { mk i with asked := put (mk i).asked x true }) pd ms ((i, x) :: gl) := by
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
theorem Ex.send (h : Ex S co B Q' ps mk pd ms gl) {i x} (a : (i, x) ∈ gl) (n : i ∉ keys (pd x)) (p : O) :
    Ex S co B Q' ps (put mk i { mk i with sent := put (mk i).sent x true }) (put pd x ((i, p) :: pd x))
      (put ms x ((i, pc S co ps x i + p) :: ms x)) gl := by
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

theorem Ex.total (h : Ex S co B Q' ps mk pd ms gl) (hS : S.Hides B.cor) (hQ : SumSets S co Q') {c : Cache Pb X} {v sv : Vis X}
    (hc : Core S B.x0 (fun i => (ps i).sh) c v sv) {i x} (a : (i, x) ∈ gl) (n : i ∉ keys (pd x))
    (l : Last B.cor (pd x) x.r.W i) :
    pc S co ps x i + msum K (pd x) (fun e => pc S co ps x e.1) + known S co B.cor sv x.r = x.r.fn (c.val B.x0) := by
  obtain ⟨hi, hW, q, lin, -⟩ := h.ok i x a
  obtain ⟨-, nd, k, hk, rec⟩ := hQ x q
  let ρ : Nat → O := fun j => x.r.fn fun g => v.at K (g, k) j + Mod.smul (S.κ k j) (c.val B.x0 g)
  have full : ∀ r, (x.r.fn fun g => S.row k 0 (v.at K (g, k)) r + Mod.smul (S.ell k r) (c.val B.x0 g)) =
      S.row k (x.r.fn (c.val B.x0)) ρ r := fun r => by simp only [row_ell]; exact lin_row lin _ _ _ _
  have mem : ∀ j, j ∈ i :: keys (pd x) ↔ j ∈ x.r.W.filter fun j => !B.cor j := fun j => by
    simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (rfl | m)
      · exact ⟨hW, hi⟩
      · exact ⟨(h.ok j x (h.sub x j m)).2.1, (h.ok j x (h.sub x j m)).1⟩
    · rintro ⟨m, o⟩
      by_cases e : j = i
      · exact .inl e
      · exact .inr (l j m o e)
  have asked : ∀ j ∈ i :: keys (pd x), (j, x) ∈ gl := fun j m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact a
    · exact h.sub x j m
  have e1 : pc S co ps x i + msum K (pd x) (fun e => pc S co ps x e.1) = msum K (i :: keys (pd x)) (pc S co ps x) := by
    rw [msum_cons, keys, msum_map]
  rw [e1, ← rec.row (x.r.fn (c.val B.x0)) ρ, allRows, msum_flat, msum_split (K := K) x.r.W B.cor,
    ← msum_perm ((List.perm_ext_iff_of_nodup (List.nodup_cons.2 ⟨n, h.nd x⟩) (nd.sublist List.filter_sublist)).2 mem)]
  congr 1
  · refine msum_congr fun j m => ?_
    obtain ⟨-, w, -, -, g⟩ := h.ok j x (asked j m)
    rw [msum_map]
    refine msum_congr fun r hr => ?_
    simp only [Par.ent, hr, if_true]
    rw [hc.row lin g hr, hk j w, full]
  · refine msum_congr fun j m => ?_
    obtain ⟨w, o⟩ := List.mem_filter.1 m
    rw [msum_map]
    refine msum_congr fun r hr => ?_
    have z := hS j o r hr
    rw [hk j w] at z
    simp only [hk j w, ← full, z, Mod.zero_smul, madd_zero, hc.link]

end Frm.Sum
