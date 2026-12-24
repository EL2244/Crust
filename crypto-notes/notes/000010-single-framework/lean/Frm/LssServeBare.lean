import Frm.LssServeInst
import Frm.LssBare
import Frm.GatAlg
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sum
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The honest members that get the value: all of them if the request passes V, and none if it is opened unchecked. -/
noncomputable def getters (cor : Pt → Bool) (V : Req Pt L X O → Prop) (r : Req Pt L X O) : List Pt := if V r then honest cor r.W else []
noncomputable def mixN (Pb : Type) (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (s : BSt Pt Pb L X O × Nat) (r : Req Pt L X O) :
    SP Pt Pb X (O × (BSt Pt Pb L X O × Nat)) :=
  if honest B.cor r.W ≠ [] ∧ ∀ j ∈ honest B.cor r.W, s.1.Asked j r then
    .ret (r.fn (s.1.c.val B.x0), ({ s.1 with allowed := (getters B.cor V r).map (·, r) ++ s.1.allowed }, s.2))
  else Prog.fail
/-- Openings behind a network that delivers the requests in V and only learns the value of the others. -/
noncomputable def fairMixed (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) :
    Proto (BH Pt L X O) (BB Pb O) (Req Pt L X O) O (Pt × Nat) (Option (Pb × X)) :=
  ⟨_, (⟨fun _ => none, [], []⟩, 0), fairH B, mixN Pb B V⟩
noncomputable def combineStep (S : Par Pt R K) (co : List Pt → Pt × R → K) (cor : Pt → Bool) (V : Req Pt L X O → Prop) (A C : Type)
    (_ : Unit) : Req Pt L X O ⊕ A → RP Pt R L X O A C (Dlv Pt R L X O) ((O ⊕ C) × Unit)
  | .inl r => .ask (.inr (.inr ())) fun a => match a with
    | .inr (.inr T) => (peeks (K := K) (fun q => .inr (.inl (.inl q))) shown (corShares cor r.G r.W)).bind fun y =>
        (hand (fun i => (i, r, S.list cor T y r)) (getters cor V r)).map fun _ =>
          (.inl (msum K (allRows S r.W) fun b => Mod.smul (co r.W b) (S.list cor T y r b.1 b.2)), ())
    | _ => Prog.fail
  | .inr a => (inR (inL (inR (call a)))).map fun c => (.inr c, ())
/-- The network hands over the lists of the checked requests, and combines all opening shares with the public weights co. -/
noncomputable def combiner (S : Par Pt R K) (co : List Pt → Pt × R → K) (cor : Pt → Bool) (V : Req Pt L X O → Prop) (A C : Type) :
    Simu (Req Pt L X O ⊕ A) (O ⊕ C) (RQ Pt A (Dlv Pt R L X O)) (EC Pt R L X O (Option (R → X) ⊕ C)) :=
  ⟨Unit, (), combineStep S co cor V A C⟩

variable {S : Par Pt R K} {B : BoxPar Pt X O} {co : List Pt → Pt × R → K} {V : Req Pt L X O → Prop} {Z : Src Pt Pb X A C}
  {Y : Src Pt Pb (R → X) ((Nat × Pt) ⊕ A) (Option (R → X) ⊕ C)}
/-- **Completeness of the layer with unchecked openings.** Checked requests are delivered, and the true opening shares of any
request combine to its value, among sets whose rows, corrupt or not, determine the secret. -/
theorem mixed_serves (D : Deals S B.cor B.x0 Z Y) (hQ : ∀ r, V r → S.Quorum B.cor (· = r.W)) (hL : Linear K B)
    (hco : ∀ W, B.Q W → ∃ c, (∀ j ∈ W, S.com j = c) ∧ S.Recovers c (allRows S W) (co W)) :
    Realizes 0 ((fairMixed B V).on Z) (combiner S co B.cor V A C) (engineV S B V Y) := by
  refine served D (net := paV S B V) hL (mixN Pb B V) _ fun ps c v T sv s y n b j h q f f' hf h0 => ?_
  rw [E_wrap]
  rcases q with r | a
  · simp only [onAdv, wrap, mixN, E_map]
    split
    · next ok =>
      obtain ⟨i, mi⟩ := List.exists_mem_of_ne_nil _ ok.1
      obtain ⟨w, hw⟩ := ok.2 i mi
      obtain ⟨hr, -, hq, -, -⟩ := h.log _ hw
      dsimp only at hr hq
      obtain ⟨k, hk, rec⟩ := hco _ hq
      obtain ⟨u, tl, eu⟩ := E_list D (net := paV S B V) j h mi ok.2 hk
      have mem : ∀ z ∈ allRows S r.W, z.1 ∈ r.W ∧ z.2 ∈ S.rows z.1 := fun z m => by
        obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 m
        obtain ⟨_, mb, rfl⟩ := List.mem_map.1 m
        exact ⟨ma, mb⟩
      have val : (msum K (allRows S r.W) fun z => Mod.smul (co r.W z) (S.list B.cor T u r z.1 z.2)) = r.fn (c.val B.x0) := by
        rw [← bare_combine S hr (fun z m => ⟨hk _ (mem z m).1, (mem z m).2⟩) rec (fun g => v.at K (g, k)) (c.val B.x0)]
        exact msum_congr fun z m => by rw [(tl _ (mem z m).1).1]; rfl
      have : ∃ ps', Inv S B ps' c v T sv { b with allowed := (getters B.cor V r).map (·, r) ++ b.allowed } ∧ ∀ G,
          ((hand (fun i => (i, r, S.list B.cor T u r)) (getters B.cor V r)).run
            (onAdv (paV S B V) (both Y.hon (tgH B.cor)) (both Y.adv tgA)) (ps, (y, T))).E G = G ((), (ps', (y, T))) := by
        unfold getters; split
        · next hv =>
          refine E_hand (quo := fun W U => W = r.W ∧ U = r.W) (mk := fun i r _ e => (i, r, e)) (V := r.W) Y.hon Y.adv
            (fun ps i U e T ci o ts tg σ st s G => ?_) (fun U ⟨_, _, e⟩ => hQ r hv U e.2) y (fun j m => (tl j m).2) _ h fun i m => ?_
          · obtain rfl : U = r.W := ts.2.2.1.2
            simp only [paV, hv, paN, ci, Bool.false_eq_true, if_false, onList, o, ts.2.2.2, and_self, if_true, E_run_map, E_bothR,
              E_checkEach, eq_true tg, decide_true]
          · obtain ⟨m1, m2⟩ := List.mem_filter.1 m
            obtain ⟨ρ, hρ⟩ := code_true S hr hk (fun g => v.at K (g, k)) (c.val B.x0)
            exact ⟨by simpa using m2, m1, fun _ x => x, ⟨rfl, rfl⟩, _, ρ, fun j mj a ha => by
              rw [(tl j mj).1, hk i m1]; exact hρ j mj a ha⟩
        · exact ⟨ps, h, fun _ => E_ret _ _ _ _⟩
      obtain ⟨ps', h', e'⟩ := this
      simp only [combineStep, E_ask, E_tags, E_run_bind, eu, E_run_map, e', val, E_ret, ← h.cache]
      exact hf _ _ ((), ps', y, T) ⟨c, v, sv, j, h'⟩
    · rw [E_run_fail]; exact E_nonneg _ fun _ => h0 _
  · exact serve_pass D j h a f _ (fun x t t' k => hf _ _ _ k) fun _ => h0 _
end Frm.Lss
