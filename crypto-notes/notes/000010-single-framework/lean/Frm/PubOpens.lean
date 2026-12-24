import Frm.PubFair
import Frm.PubPreInst
import Frm.PubSeed
import Frm.KeyEcdsa
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Frm.Std Frm.Arr Lean.Grind

section opens
variable {Pt Pb L X O A' C' : Type} {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat}
  {quo : List Pt → List Pt → Prop} {cap : Option Nat} {δ : Rat}
attribute [local irreducible] Dist.bind
/-- Deal slot g to r.W, open the published map and let all members take it, then open r, and let i read the record and the
value of r. -/
def pubOpen (Z : Par X O) (g : Nat) (φ : (Nat → X) → O) (r : Req Pt L X O) (i : Pt) :
    Prog (BH Pt L X O ⊕ ((Pt × Act Pt) ⊕ ((Req Pt (L ⊕ Nat) X O × List Pt) ⊕ SA Pt)))
      (BB (Pb × Option O) O ⊕ (Unit ⊕ (O ⊕ (Pb ⊕ Bool)))) ((Pb ⊕ Bool) × List (BB (Pb × Option O) O ⊕ (Unit ⊕ (O ⊕ (Pb ⊕ Bool))))) :=
  (inR (inR (inR (prep g r.W)))).bind fun y => (askAll (fun j => .inr (.inl (j, .ask (g + 1) r.W))) r.W).bind fun _ =>
    .ask (.inr (.inr (.inl (rq Z (g + 1) r.W φ, r.W)))) fun _ => (askAll (fun j => .inr (.inl (j, .take (g + 1) r.W))) r.W).bind fun _ =>
      (askAll (fun j => .inl (.opn j r)) r.W).bind fun _ => .ask (.inr (.inr (.inl (tr r, r.W)))) fun _ =>
        .ask (.inl (.info i (g + 1))) fun a => .ask (.inl (.get i r)) fun b => .ret (y, [a, b])
theorem opens_fair (Z : Par X O) (B : BoxPar Pt X O) (hB : B.Reads) (hg : g < n) {φ} (h0 : Z.ψ 0 = none) (hφ : Z.ψ (g + 1) = some φ)
    (hG : ∀ d ∈ Z.D (g + 1), d = 0 ∨ d = g + 1) (ha : B.adm (Z.D (g + 1)) φ) {r : Req Pt L X O} (hr : ∀ d ∈ r.G, d = 0 ∨ d = g + 1)
    (ar : B.adm r.G r.fn) (hQ : B.Q r.W) (hq : quo r.W r.W) {i} (hi : i ∈ honest B.cor r.W)
    (hc : Within cap ((honest B.cor r.W).length + (honest B.cor r.W).length)) (G) :
    ((pubOpen Z g φ r i).out ((publish Z B).on ((fair B quo cap).on (stdSrc gen pub D mk n))).sys).E G =
      gen.E fun k => (D k).E fun x =>
        G (.inl (pub k), [.inl (.pub (some (mk r.W, some (φ (two k x))))), .inl (.val (some (r.fn (two k x))))]) := by
  refine (out_stp _ _ _).trans ((E_map _ _ _).trans ((E_map2 _ _ _ _).trans (E_congr _ fun k => ?_)))
  rw [pubOpen, E_run_bind, stp_inR]
  refine (on_inR _ _ _ _ _ _).trans ((on_inR _ _ _ _ _ _).trans (prep_run hg k fun x s0 h => ?_))
  dsimp only; rw [E_run_bind]
  obtain ⟨iV, ci⟩ := mem_honest.1 hi
  refine each_run (fun d u => u.2.2 = s0 ∧ u.2.1.2 = 0 ∧ Asked B (recs pub mk r.W k x) (rq Z (g + 1) r.W φ) d u.2.1.1) r.W
    (fun j m d ⟨got, ⟨t, c⟩, s⟩ ⟨e, e', p⟩ => ?_) r.W [] _ (fun _ m => m) ⟨rfl, rfl, fun _ => .inl rfl, nofun⟩
    fun d ⟨got, ⟨t, c⟩, s⟩ ⟨e, e', p⟩ m => ?_ <;> cases e <;> cases e'
  · obtain ⟨a, t', e, p'⟩ := opn_det (st := Dl.sH gen pub D mk n) (r := rq Z (g + 1) r.W φ) hQ ha m (fun e he => h.read m (hG e he)) p
    refine ⟨.inr (.inl ()), (got, (t', 0), s), fun G => (on_net _ _ _ _ _ _).trans ?_, rfl, rfl, p'⟩
    have u : puN (Pb := Pb) (L := L) Z B got (j, .ask (g + 1) r.W) = (call (.opn j (rq Z (g + 1) r.W φ))).map fun _ => ((), got) := by
      simp only [puN, publish, hφ]
    exact (congrArg (fun z => Dist.E (Prog.run _ z _) _) u).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
      ((fair_hon B quo cap _ t 0 s _ _).trans (e _))))
  refine (E_ask _ _ _ _ _).trans ((on_low _ _ _ _ _ _).trans ((E_map _ _ _).trans ((fair_net B quo cap _ t 0 s _ _ _).trans ?_)))
  refine (if_pos ⟨fun _ x => x, hq, List.ne_nil_of_mem hi, fun j hj => (p.ask j (m j (.inl (mem_honest.1 hj).1)) (mem_honest.1 hj).2).1,
    fun q e => Nat.le_trans (by show 0 + (honest B.cor r.W).length ≤ _; omega) (hc q e)⟩).trans ?_
  have v : (rq (L := L) Z (g + 1) r.W φ).fn (t.c.val B.x0) = φ (two k x) := p.val hB ha (m i (.inl iV)) ci
  generalize e1 : ({ t with allowed := (honest B.cor r.W).map (·, rq Z (g + 1) r.W φ) ++ t.allowed } : BSt Pt Pb (L ⊕ Nat) X O) = t1
  have c1 : t1.c = t.c := e1 ▸ rfl
  have al : ∀ j ∈ r.W, B.cor j = false → (j, rq (L := L) Z (g + 1) r.W φ) ∈ t1.allowed := fun j a b =>
    e1 ▸ List.mem_append_left _ (List.mem_map.2 ⟨j, mem_honest.2 ⟨a, b⟩, rfl⟩)
  refine Eq.trans (E_run_bind _ _ _ _ _) (each_run (fun d u => ∃ got : Got Pt O, u = (got, (t1, 0 + (honest B.cor r.W).length), s) ∧
    ∀ j ∈ d, B.cor j = false → got j (g + 1) = some (φ (two k x))) r.W (fun j m d u ⟨got, e, p⟩ => ?_) r.W [] _ (fun _ m => m)
    ⟨_, rfl, nofun⟩ fun d u ⟨got, e, tk⟩ m => ?_) <;> subst e
  · have u : puN (Pb := Pb) (L := L) Z B got (j, .take (g + 1) r.W) = (call (.get j (rq Z (g + 1) r.W φ))).map fun a => match a with
        | .val (some v) => ((), put got j (put (got j) (g + 1) (some v))) | _ => ((), got) := by simp only [puN, publish, hφ]; rfl
    by_cases c : (j, rq (L := L) Z (g + 1) r.W φ) ∈ t1.allowed
    · refine ⟨.inr (.inl ()), _, fun G => (on_net _ _ _ _ _ _).trans ?_, put got j (put (got j) (g + 1) (some (φ (two k x)))), rfl,
        fun a ma ca => ?_⟩
      · refine (congrArg (fun z => Dist.E (Prog.run _ z _) _) u).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
          ((fair_hon B quo cap _ _ _ s _ _).trans ((Key.box_get B _ _ s j _ _).trans ?_))))
        rw [c1, v, if_pos c]; rfl
      · by_cases e : a = j
        · subst e; simp only [put, if_true]
        · rw [show put got j _ a = got a from if_neg e]; exact p a ((List.mem_cons.1 ma).resolve_left e) ca
    · refine ⟨.inr (.inl ()), _, fun G => (on_net _ _ _ _ _ _).trans ?_, got, rfl,
        fun a ma ca => p a ((List.mem_cons.1 ma).resolve_left fun e => c (al j m (e ▸ ca))) ca⟩
      refine (congrArg (fun z => Dist.E (Prog.run _ z _) _) u).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
        ((fair_hon B quo cap _ _ _ s _ _).trans ((Key.box_get B _ _ s j _ _).trans ?_))))
      rw [if_neg c]; rfl
  have cl : ∀ j ∈ r.W, B.cor j = false → r.G.all (clear Z (got j)) = true := fun j a b => List.all_eq_true.2 fun e he => by
    rcases hr e he with rfl | rfl
    · simp [clear, h0]
    · simp only [clear, tk j (m j (.inl a)) b, Option.isSome_some, Bool.or_true]
  refine Eq.trans (E_run_bind _ _ _ _ _) (each_run (fun d u => ∃ t2, u = (got, (t2, 0 + (honest B.cor r.W).length), s) ∧
    Asked B (recs pub mk r.W k x) (tr r) d t2) r.W (fun j m d u ⟨t2, e, p⟩ => ?_) r.W [] _ (fun _ m => m)
    ⟨_, rfl, c1 ▸ p.agree, nofun⟩ fun d u ⟨t2, e, p⟩ m' => ?_) <;> subst e
  · by_cases c : r.G.all (clear Z (got j)) = true
    · obtain ⟨a, t', e, p'⟩ := opn_det (st := Dl.sH gen pub D mk n) (r := tr r) hQ ar m (fun e he => h.read m (hr e he)) p
      refine ⟨.inl (up a none), _, fun G => (on_hon _ _ _ _ _ _).trans ?_, t', rfl, p'⟩
      have w : puH (Pb := Pb) Z B got (.opn j r) = _ := if_pos c
      exact (congrArg (fun z => Dist.E (Prog.run _ z _) _) w).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
        ((fair_hon B quo cap _ t2 _ s _ _).trans (e _))))
    · have b : ¬ B.cor j = false := fun b => c (cl j m b)
      refine ⟨.inl (.bit false), _, fun G => (on_hon _ _ _ _ _ _).trans ?_, t2, rfl, p.agree, fun a ma ca =>
        p.ask a ((List.mem_cons.1 ma).resolve_left fun e => b (e ▸ ca)) ca⟩
      have w : puH (Pb := Pb) Z B got (.opn j r) = _ := (if_neg c).trans (if_neg fun z => b z.1)
      exact (congrArg (fun z => Dist.E (Prog.run _ z _) _) w).trans (E_ret _ _ _ _)
  refine (E_ask _ _ _ _ _).trans ((on_low _ _ _ _ _ _).trans ((E_map _ _ _).trans ((fair_net B quo cap _ t2 _ s _ _ _).trans ?_)))
  refine (if_pos ⟨fun _ x => x, hq, List.ne_nil_of_mem hi, fun j hj => (p.ask j (m' j (.inl (mem_honest.1 hj).1)) (mem_honest.1 hj).2).1,
    by rwa [Nat.zero_add]⟩).trans ((E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ?_))
  have gi : got i (g + 1) = some (φ (two k x)) := tk i (m i (.inl iV)) ci
  have w : puH (Pb := Pb) (L := L) Z B got (.info i (g + 1)) = _ := if_pos (by simp [clear, gi])
  refine (congrArg (fun z => Dist.E (Prog.run _ z _) _) w).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_))
  refine (fair_hon B quo cap _ _ _ s _ _).trans ((Key.box_info B _ _ s i _ _).trans ((Key.E_read1 _ _ _ _ _ _).trans
    ((h.read iV (.inr rfl) _).trans ?_)))
  obtain ⟨a1, z, a3⟩ := p.agree.keep (g + 1)
  have z : t2.c.keep (g + 1) (mk r.W, x) (g + 1) = some (mk r.W, x) := z
  have p' : Asked B (recs pub mk r.W k x) (tr r) [i] ⟨t2.c.keep (g + 1) (mk r.W, x), t2.log, []⟩ :=
    ⟨a1, fun j mj cj => by
      obtain rfl := List.mem_singleton.1 mj
      exact ⟨(p.ask j (m' j (.inl iV)) cj).1, fun e he => a3 e ((p.ask j (m' j (.inl iV)) cj).2 e he)⟩⟩
  have v' : r.fn ((t2.c.keep (g + 1) (mk r.W, x)).val B.x0) = r.fn (two k x) := Asked.val (r := tr r) hB ar p' List.mem_cons_self ci
  simp only [Key.keepO, z, up, recs, Option.map_some, gi]
  refine (E_ask _ _ _ _ _).trans ((on_hon _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans
    ((fair_hon B quo cap _ _ _ s _ _).trans ((Key.box_get B _ _ s i _ _).trans ?_)))))
  have al' : (i, tr r) ∈ (honest B.cor r.W).map (·, tr r) ++ t2.allowed := List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)
  simp only [if_pos al', up, show (tr r).fn = r.fn from rfl, v']; exact E_ret _ _ _ _
/-- **Openings on a published record complete**: on every layer that delivers, once the members of the set have taken the
published value, an honest member reads it in the public data and receives the value of an admitted map on the key and the record. -/
theorem publish_opens (Z : Par X O) (B : BoxPar Pt X O) (hB : B.Reads) (hg : g < n) {φ} (h0 : Z.ψ 0 = none) (hφ : Z.ψ (g + 1) = some φ)
    (hG : ∀ d ∈ Z.D (g + 1), d = 0 ∨ d = g + 1) (ha : B.adm (Z.D (g + 1)) φ) {r : Req Pt L X O} (hr : ∀ d ∈ r.G, d = 0 ∨ d = g + 1)
    (ar : B.adm r.G r.fn) (hQ : B.Q r.W) (hq : quo r.W r.W) {i} (hi : i ∈ honest B.cor r.W)
    (hc : Within cap ((honest B.cor r.W).length + (honest B.cor r.W).length)) {R : Res (BH Pt (L ⊕ Nat) X O) (BB Pb O) A' C'} {ν}
    (h : Realizes δ ((fair B quo cap).on (stdSrc gen pub D mk n)) ν R) :
    Close δ (gen.bind fun k => (D k).map fun x =>
        (.inl (pub k), [.inl (.pub (some (mk r.W, some (φ (two k x))))), .inl (.val (some (r.fn (two k x))))]))
      (((ν.right _ _).absorb (pubOpen Z g φ r i)).out ((publish Z B).on R).sys) := fun G t => by
  have := runs_on h (publish Z B) (pubOpen Z g φ r i) G t
  rw [opens_fair Z B hB hg h0 hφ hG ha hr ar hQ hq hi hc G] at this
  simpa only [E_bind, E_map] using this
end opens

open Frm.Key
open Frm.Mod (smul)
variable {K X Y Z In HX HY Pt : Type}
section ring
variable [CommRing K] [Mod K X] [Mod K Y] [Mod K Z] (S : Sig.Sigma K X Y In HX HY) (enc₂ : Y → Y → Y → In → HX)
theorem image_lin (ρ : X → Y) (h : ∀ a b (r : K), ρ (a + smul r b) = ρ a + smul r (ρ b)) (g : Nat) {φ}
    (e : (slotPar false fun _ x => ((ρ x, 0) : Y × Z)).ψ g = some φ) : Lin K ((slotPar false fun _ x => ((ρ x, 0) : Y × Z)).D g) φ := by
  cases g with
  | zero => cases e
  | succ g => cases e; exact ⟨fun _ _ r => Prod.ext (h _ _ r) (Sig.zero_lin r), fun _ _ e => by rw [e _ List.mem_cons_self]⟩
/-- The layer of published_pair admits the published maps and the maps of the program. -/
theorem pair_admitted : (∀ g φ, (pairZ S).ψ g = some φ → Lin K ((pairZ S).D g) φ) ∧ Maps (Sig.pair (Pt := Pt) S enc₂) (Lin K) := by
  refine ⟨fun g _ e => image_lin (fun k : X × X => (S.φ k.1, S.φ k.2)) (fun _ _ r => Prod.ext (S.lin _ _ r) (S.lin _ _ r)) g e,
    fun a p m vs => ?_⟩
  simp only [Sig.pair]; split
  · intro ρ h φ e; cases e
    refine ⟨fun u v r => ?_, fun _ _ e => by rw [e (a + 1) (by simp), e 0 (by simp)]⟩
    show _ + _ + smul _ (_ + _) + smul _ (_ + _) = _
    simp only [Mod.smul_add]
    rw [Lss.add4 (K := K) (u (a + 1)).1, Lss.add4 (K := K)]
    have c : ∀ (s : K) (x : X), smul s (smul r x) = smul r (smul s x) := fun s x => by
      rw [← Mod.mul_smul, ← Mod.mul_smul, show s * r = r * s by grind]
    exact congrArg _ (congr (congrArg _ (congrArg _ (c _ _))) (c _ _))
  · intro φ e; cases e
/-- A layer for linear maps admits the published maps and the maps of the program with a seed. -/
theorem seeded_admitted : (∀ g φ, (nonces S).ψ g = some φ → Lin K ((nonces S).D g) φ) ∧ Maps (Sig.seeded (Pt := Pt) S) (Lin K) := by
  refine ⟨fun g φ h => ?_, fun a p m vs => ?_⟩
  · cases g with
    | zero => cases h
    | succ g =>
      simp only [nonces] at h; split at h <;> cases h
      exact ⟨fun _ _ r => Prod.ext (S.lin _ _ r) (Sig.zero_lin r), fun _ _ h => by rw [h (g + 1) (by simp [nonces])]⟩
  · simp only [Sig.seeded]; split
    · intro φ e; cases e; exact ⟨fun _ _ r => Prod.ext (Sig.zero_lin r) rfl, fun _ _ e => by rw [e (2 * a + 2) (by simp)]⟩
    · intro h φ e; cases e; exact Sig.lin_resp' a _
    · intro φ e; cases e
end ring
section ecdsa
open Frm.Inv
variable {G : Type} [Field K] [Mod K G] (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
/-- The layers of published_ecdsa and of Key.Ecdsa.reshared allow the published maps and the maps of the programs. -/
theorem ecdsa_admitted : (∀ j φ, (ecdsaZ (K := K) g).ψ j = some φ → Lin K ((ecdsaZ (K := K) g).D j) φ) ∧
    Maps (ecdsaP (Pt := Pt) conv pt hs) (Lin K) ∧ Maps (Ecdsa.prg (Pt := Pt) g conv pt hs) (Lin K) := by
  refine ⟨fun j _ e => image_lin (fun k : K × K × K => smul k.1 g) (fun _ _ r => Ev.smul_lin g _ _ r) j e,
    fun a p m vs => ?_, fun a p m vs => ?_⟩
  · simp only [ecdsaP]; split
    · intro h φ e; cases e
      refine ⟨fun u v r => ?_, fun _ _ e => by rw [e (a + 1) (by simp)]⟩
      show _ * (_ + r * _) + _ * (_ + r * _) = _ + _ + r * (_ + _)
      grind
    · intro φ e; cases e
  · simp only [Ecdsa.prg]; split
    · intro φ h; cases h; exact form_lin _ _ _ _ a
    · intro _ φ h; cases h; exact form_lin _ _ _ _ a
    · intro φ h; cases h
end ecdsa
end Frm.Pub
