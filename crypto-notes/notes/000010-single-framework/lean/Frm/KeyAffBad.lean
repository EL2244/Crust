import Frm.KeyAff
import Frm.PubBad
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Std Frm.Pub
variable {Pt Pb L X O A C : Type} (K : Type) [CommRing K] [Mod K X] [Mod K O]

/-- The linear part under the label of the request alone. -/
def lowBare (r : Req Pt L X O) : Req Pt L X O := ⟨r.lab, r.W, r.G, linPart K r.fn⟩
/-- The parties of affine, but the label does not hold the constant. -/
def affineBare : Proto (BH Pt L X O) (BB Pb O) Empty Empty (BH Pt L X O) (BB Pb O) where
  τ := Unit
  t0 := ()
  hon _ q := match q with
    | .info i g => (call (.info i g)).map fun a => (a, ())
    | .opn i r => (call (.opn i (lowBare K r))).map fun a => (a, ())
    | .get i r => (call (.get i (lowBare K r))).map fun a =>
        (match a with | .val o => .val (o.map (· + r.fn fun _ => 0)) | a => a, ())
  net _ q := q.elim
/-- i requests r and j requests r'. Test that i receives a value. -/
def mixed (g : Nat) (r r' : Req Pt L X O) (i j : Pt) :
    Prog (BH Pt L X O ⊕ (Empty ⊕ (BN Pt L X O ⊕ SA Pt))) (BB Pb O ⊕ (Empty ⊕ (BD Pt L X O ⊕ (Pb ⊕ Bool)))) Bool :=
  (inR (inR (inR (prep g r.W)))).bind fun _ => .ask (.inl (.opn i r)) fun _ => .ask (.inl (.opn j r')) fun _ =>
    .ask (.inr (.inr (.inl (.allow i (lowBare K r))))) fun _ => .ask (.inl (.get i r)) fun a =>
      .ret (match a with | .inl (.val (some _)) => true | _ => false)

attribute [local irreducible] Dist.bind
theorem not_allowed (B : BoxPar Pt X O) (S : Src Pt Pb X A C) {r : Req Pt L X O} {i j : Pt} (hj : j ∈ r.W) (cj : B.cor j = false) :
    let J := fun s : ((box B).on S).σ => ¬ s.1.Asked j r ∧ (i, r) ∉ s.1.allowed
    (∀ a, Keeps ((box B).on S).adv J a) ∧ ∀ k r', (k, r') ≠ (j, r) → Keeps ((box B).on S).hon J (.opn k r') := by
  refine ⟨fun a ⟨t, s⟩ h f f' k => ?_, fun k r' ne ⟨t, s⟩ h f f' z => ?_⟩
  · rcases a with (_ | ⟨i', r'⟩) | a
    · exact le2 ((E_map _ _ _).trans (box_log B _ t s _)) ((E_map _ _ _).trans (box_log B _ t s _)) (k _ (t, s) h)
    · refine le2 ((E_map _ _ _).trans (box_allow B _ t s i' r' _)) ((E_map _ _ _).trans (box_allow B _ t s i' r' _)) ?_
      split
      · next c =>
        exact k _ (⟨t.c, _, _⟩, s) ⟨h.1, fun m => (List.mem_cons.1 m).elim (fun e => by cases e; exact h.1 (c.2 j hj cj)) h.2⟩
      · exact k _ (t, s) h
    · exact le2 (E_map _ _ _) (E_map _ _ _) (E_mono _ fun r => k _ (t, r.2) h)
  · refine le2 (box_opn B _ t s k r' _) (box_opn B _ t s k r' _) ?_
    split
    · refine E_mono _ fun x => z _ (⟨_, _, _⟩, x.2) ⟨fun ⟨v, m⟩ => ?_, h.2⟩
      dsimp only at m; split at m
      · exact (List.mem_cons.1 m).elim (fun e => by cases e; exact ne rfl) fun m => h.1 ⟨v, m⟩
      · exact h.1 ⟨v, m⟩
    · exact z _ (t, s) h

/-- **The label must hold the whole request.** If it omits the constant, an honest member receives a value although the other
honest member requested another affine map, and every simulator errs by 1, for F_open on any source. -/
theorem label_needed {δ : Rat} {cor : Pt → Bool} {Q : List Pt → Prop} {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb}
    {n g : Nat} (hg : g < n) (h1 : gen.mass = 1) (hD : ∀ k, gen.Supp k → (D k).mass = 1) {r r' : Req Pt L X O} (ne : r' ≠ r)
    (e : lowBare K r' = lowBare K r) (hG : ∀ d ∈ r.G, d = 0 ∨ d = g + 1) (ha : Aff K r.G r.fn) (hQ : Q r.W) {i j : Pt} (ij : i ≠ j)
    (hi : i ∈ r.W) (hj : j ∈ r.W) (ci : cor i = false) (cj : cor j = false) (two : ∀ k ∈ r.W, cor k = false → k = i ∨ k = j)
    (S : Src Pt Pb X A C) (σ) (h : Realizes δ ((affineBare (L := L) K).on ((box (linBox (O := O) K cor Q)).on (stdSrc gen pub D mk n))) σ
      ((box (affBox (O := O) K cor Q)).on S)) : 1 ≤ δ := by
  have k := h Bool (mixed K g r r' i j) ind fun b => by cases b <;> decide
  have real : ((mixed K g r r' i j).out ((affineBare K).on ((box (linBox K cor Q)).on (stdSrc gen pub D mk n))).sys).E ind = 1 := by
    refine (out_stp _ _ _).trans ((E_map _ _ _).trans ((E_map2 _ _ _ _).trans ((E_congr_supp fun k hk => ?_).trans h1)))
    rw [mixed, E_run_bind, stp_inR]
    refine (on_inR _ _ _ _ _ _).trans ((on_inR _ _ _ _ _ _).trans ((prep_run (H := fun _ => 1) hg k fun x s d => ?_).trans (hD k hk)))
    obtain ⟨a, t, e1, p⟩ := opn_det (B := linBox K cor Q) (st := Dl.sH gen pub D mk n) (r := lowBare K r) hQ ha hi
      (fun e he => d.read hi (hG e he)) (d := []) (t := ⟨fun _ => none, [], []⟩) ⟨fun _ => .inl rfl, nofun⟩
    obtain ⟨a', t', e2, p'⟩ := opn_det (B := linBox K cor Q) (st := Dl.sH gen pub D mk n) (r := lowBare K r) hQ ha hj
      (fun e he => d.read hj (hG e he)) p
    refine (E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((e1 _).trans ?_))))
    rw [← e] at e2
    refine (E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((e2 _).trans ?_))))
    refine (E_ask _ _ _ _ _).trans ((on_low _ _ _ _ _ _).trans ((E_map _ _ _).trans ((box_allow _ _ t' s i _ _).trans ?_)))
    refine (if_pos ⟨(p'.ask i (by simp) ci).1, fun k hk c => (p'.ask k (by rcases two k hk c with rfl | rfl <;> simp) c).1⟩).trans ?_
    refine (E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
      ((box_get _ _ _ s i _ _).trans ?_))))
    simp only [List.mem_cons_self, if_true, Option.map_some]; exact E_ret _ _ _ _
  rw [real] at k
  suffices z : ((mixed K g r r' i j).out (σ.on ((box (affBox K cor Q)).on S)).sys).E ind ≤ 0 by grind
  obtain ⟨ka, kh⟩ := not_allowed (affBox K cor Q) S (i := i) hj cj
  rw [out_stp]
  refine le2 (E_map2 _ _ _ _) rfl (E_le_const _ Rat.le_refl fun s _ => ?_)
  rw [mixed, E_run_bind, stp_inR]
  refine Rat.le_trans (run_keeps (J := fun s => ¬ s.2.1.Asked j r ∧ (i, r) ∉ s.2.1.allowed) (fun a ⟨t, s⟩ w f f' k =>
    le2 (E_wrap _ _ _ _ _ _) (E_wrap _ _ _ _ _ _) (run_keeps ka _ s w _ _ fun a u w => k _ (a.2, u) w)) _ _
    ⟨fun ⟨_, m⟩ => (nomatch m), List.not_mem_nil⟩ _ (fun _ => 0) fun _ s w => ?_) (le_of_eq' (E_zero _))
  refine le2 (E_ask _ _ _ _ _) rfl (((kh i r fun x => ij (congrArg Prod.fst x)).hon σ).le w Rat.le_refl fun _ s w => ?_)
  refine le2 (E_ask _ _ _ _ _) rfl (((kh j r' fun x => ne (congrArg Prod.snd x)).hon σ).le w Rat.le_refl fun _ s w => ?_)
  refine le2 (E_ask _ _ _ _ _) rfl ((Keeps.sim ka σ _).le w Rat.le_refl fun _ ⟨u, t, s⟩ w => ?_)
  refine le_of_eq' ((E_ask _ _ _ _ _).trans ((sim_hon σ ((box (affBox K cor Q)).on S) u _ _ _).trans ((box_get _ _ t s i r _).trans ?_)))
  rw [if_neg w.2]; exact E_ret _ _ _ _

end Frm.Key
