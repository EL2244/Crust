import Frm.DlInv
import Frm.PubTop
import Frm.KeyMod
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Frm.Std
variable {Pt Pb L X O A C Q Y σ α β : Type}

/-- If ν over R realizes I up to δ, the output of T against π over I is δ-close to that of T with ν absorbed against π over R. -/
theorem runs_on {H B H' B' N D A' C' : Type} {δ : Rat} {I : Res H B A C} {ν : Simu A C A' C'} {R : Res H B A' C'}
    (h : Realizes δ I ν R) (π : Proto H' B' N D H B) (T : Prog (H' ⊕ (N ⊕ A)) (B' ⊕ (D ⊕ C)) α) :
    Close δ (T.out (π.on I).sys) (((ν.right N D).absorb T).out (π.on R).sys) :=
  (h.under π α T).congr (Eqv.refl _) (out_absorb _ _ _)

theorem each_run {st : Step σ Q Y} {f : β → Q} (P : List β → σ → Prop) (l0 : List β)
    (h : ∀ j ∈ l0, ∀ d s, P d s → ∃ a s', (∀ G, (st s (f j)).E G = G (a, s')) ∧ P (j :: d) s') {G : Unit × σ → Rat} {c : Rat} :
    ∀ l d s, (∀ j ∈ l, j ∈ l0) → P d s → (∀ d' s', P d' s' → (∀ j, j ∈ l ∨ j ∈ d → j ∈ d') → G ((), s') = c) →
      ((askAll f l).run st s).E G = c
  | [], d, s, _, p, k => (E_ret _ _ _ _).trans (k d s p fun _ x => x.resolve_left nofun)
  | j :: l, d, s, m, p, k => by
    obtain ⟨a, s', e, p'⟩ := h j (m j List.mem_cons_self) d s p
    rw [askAll, E_ask, e]
    exact each_run P l0 h l (j :: d) s' (fun x hx => m x (List.mem_cons_of_mem _ hx)) p' fun d' t q r => k d' t q fun x hx =>
      r x (by simp only [List.mem_cons] at hx ⊢; grind)

/-- See the public key, draw slot g for the set W, and give the key and the slot to its members. -/
def prep (g : Nat) (W : List Pt) : Prog (SA Pt) (Pb ⊕ Bool) (Pb ⊕ Bool) :=
  .ask .pub fun y => .ask (.new g W) fun _ => (askAll .give W).bind fun _ => (askAll (.hand g) W).map fun _ => y
structure Dealt (g : Nat) (W : List Pt) (k x : X) (s : SSt Pt X) : Prop where
  k : s.k = k
  slot : s.slot g = some (W, x)
  given : ∀ j ∈ W, j ∈ s.given
  handed : ∀ j ∈ W, (g, j) ∈ s.handed
variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat} {W : List Pt}
theorem prep_run (hg : g < n) (k : X) {G : (Pb ⊕ Bool) × SSt Pt X → Rat} {H : X → Rat}
    (h : ∀ x s, Dealt g W k x s → G (.inl (pub k), s) = H x) :
    ((prep g W).run (Dl.sA gen pub D mk n) { k := k }).E G = (D k).E H := by
  rw [prep, E_ask]
  refine (E_pure _ _).trans ((E_ask _ _ _ _ _).trans ?_)
  refine (congrArg (Dist.E · _) (if_pos ⟨hg, rfl⟩)).trans ((E_map _ _ _).trans (E_congr _ fun x => ?_))
  dsimp only; rw [E_run_bind]
  refine each_run (fun d (s : SSt Pt X) => s.k = k ∧ s.slot g = some (W, x) ∧ ∀ j ∈ d, j ∈ s.given) W
    (fun j _ d s p => ⟨.inr true, { s with given := j :: s.given }, fun G => E_pure _ _, p.1, p.2.1, fun i hi => ?_⟩) W [] _ (fun _ m => m) ?_
    fun d s p r => ?_
  · exact (List.mem_cons.1 hi).elim (fun e => e ▸ List.mem_cons_self) fun e => List.mem_cons_of_mem _ (p.2.2 i e)
  · exact ⟨rfl, if_pos rfl, nofun⟩
  · rw [E_run_map]
    refine each_run (fun d (s : SSt Pt X) => s.k = k ∧ s.slot g = some (W, x) ∧ (∀ j ∈ W, j ∈ s.given) ∧ ∀ j ∈ d, (g, j) ∈ s.handed) W
      (fun j m d s p => ⟨.inr true, { s with handed := (g, j) :: s.handed }, fun G => ?_, p.1, p.2.1, p.2.2.1, fun i hi => ?_⟩) W [] _
      (fun _ m => m) ⟨p.1, p.2.1, fun j m => p.2.2 j (r j (.inl m)), nofun⟩ fun d s p r =>
        h x s ⟨p.1, p.2.1, p.2.2.1, fun j m => p.2.2.2 j (r j (.inl m))⟩
    · exact (congrArg (Dist.E · _) (if_pos ⟨_, p.2.1, m⟩)).trans (E_pure _ _)
    · exact (List.mem_cons.1 hi).elim (fun e => e ▸ List.mem_cons_self) fun e => List.mem_cons_of_mem _ (p.2.2.2 i e)

def recs (pub : X → Pb) (mk : List Pt → Pb) (W : List Pt) (k x : X) : Nat → Pb × X | 0 => (pub k, k) | _ + 1 => (mk W, x)
theorem Dealt.read {k x s} (h : Dealt g W k x s) {j} (hj : j ∈ W) {d} (hd : d = 0 ∨ d = g + 1) (G) :
    (Dl.sH gen pub D mk n s (j, d)).E G = G (some (recs pub mk W k x d), s) := by
  refine (E_pure _ _).trans ?_
  rcases hd with rfl | rfl
  · simp only [if_pos (h.given j hj), h.k, recs]
  · simp only [if_pos (h.handed j hj), h.slot, recs, Option.map_some]

def Agree (c : Cache Pb X) (y : Nat → Pb × X) : Prop := ∀ d, c d = none ∨ c d = some (y d)
theorem Agree.keep {c : Cache Pb X} {y} (h : Agree c y) (d : Nat) :
    Agree (c.keep d (y d)) y ∧ c.keep d (y d) d = some (y d) ∧ ∀ e, c e = some (y e) → c.keep d (y d) e = some (y e) := by
  unfold Cache.keep
  rcases h d with z | z <;> simp only [z, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true]
  · refine ⟨fun e => ?_, by simp [put], fun e w => ?_⟩ <;> unfold put <;> split
    · next q => exact .inr (q ▸ rfl)
    · exact h e
    · next q => exact q ▸ rfl
    · exact w
  · exact ⟨h, trivial, fun _ w => w⟩
theorem readAll_det {st : Step σ (Pt × Nat) (Option (Pb × X))} {s : σ} {i : Pt} {y : Nat → Pb × X} : ∀ (l : List Nat) (c : Cache Pb X),
    (∀ d ∈ l, ∀ G, (st s (i, d)).E G = G (some (y d), s)) → Agree c y → ∃ c', Agree c' y ∧ (∀ d, d ∈ l ∨ c d = some (y d) → c' d = some (y d)) ∧
      ∀ G, ((readAll i l c).run st s).E G = G ((true, c'), s)
  | [], c, _, a => ⟨c, a, fun _ x => x.resolve_left nofun, fun _ => E_ret _ _ _ _⟩
  | d :: l, c, h, a => by
    obtain ⟨a1, a2, a3⟩ := a.keep d
    obtain ⟨c', b1, b2, b3⟩ := readAll_det l (c.keep d (y d)) (fun e m => h e (List.mem_cons_of_mem _ m)) a1
    refine ⟨c', b1, fun e m => b2 e ?_, fun G => ?_⟩
    · rcases m with m | m
      · exact (List.mem_cons.1 m).elim (fun q => .inr (q ▸ a2)) .inl
      · exact .inr (a3 e m)
    · rw [Key.E_readAll_cons, h d List.mem_cons_self]
      simp only [Key.keepO, a2, Option.map_some, Option.isSome_some, if_true, b3]

/-- The members in d that are honest have made the request r, and the records of r are loaded if one has. -/
structure Asked (B : BoxPar Pt X O) (y : Nat → Pb × X) (r : Req Pt L X O) (d : List Pt) (t : BSt Pt Pb L X O) : Prop where
  agree : Agree t.c y
  ask : ∀ j ∈ d, B.cor j = false → t.Asked j r ∧ ∀ e ∈ r.G, t.c e = some (y e)
theorem opn_det {B : BoxPar Pt X O} {st : Step σ (Pt × Nat) (Option (Pb × X))} {s : σ} {y : Nat → Pb × X} {r : Req Pt L X O}
    (hQ : B.Q r.W) (ha : B.adm r.G r.fn) {j} (hj : j ∈ r.W) (h : ∀ e ∈ r.G, ∀ G, (st s (j, e)).E G = G (some (y e), s)) {d t}
    (p : Asked B y r d t) : ∃ a t', (∀ G, (Key.boxH B st (t, s) (.opn j r)).E G = G (a, (t', s))) ∧ Asked B y r (j :: d) t' := by
  by_cases c : B.cor j = false
  · obtain ⟨c', b1, b2, b3⟩ := readAll_det r.G t.c h p.agree
    refine ⟨_, _, fun G => by rw [Key.box_opn, if_pos ⟨c, hj, hQ, ha⟩, b3], b1, fun i hi hc => ⟨?_, fun e m => b2 e (.inl m)⟩⟩
    rcases List.mem_cons.1 hi with rfl | m
    · exact ⟨_, List.mem_cons_self⟩
    · obtain ⟨v, hv⟩ := (p.ask i m hc).1; exact ⟨v, List.mem_cons_of_mem _ hv⟩
  · exact ⟨_, _, fun G => by rw [Key.box_opn, if_neg fun x => c x.1], p.agree, fun i hi hc =>
      (List.mem_cons.1 hi).elim (fun e => absurd (e ▸ hc) c) fun m => p.ask i m hc⟩
theorem Asked.val {B : BoxPar Pt X O} (hB : B.Reads) {k x : X} {r : Req Pt L X O} (ha : B.adm r.G r.fn) {d t}
    (p : Asked B (recs pub mk W k x) r d t) {i} (hi : i ∈ d) (hc : B.cor i = false) : r.fn (t.c.val B.x0) = r.fn (two k x) :=
  hB _ _ ha _ _ fun e m => by unfold Cache.val; rw [(p.ask i hi hc).2 e m]; cases e <;> rfl

theorem on_inR {H B H' B' N D : Type} (π : Proto H' B' N D H B) (R : Res H B A C) (P : Prog A C α) (t : π.τ) (s : R.σ) (G) :
    ((inR P).run (π.on R).adv (t, s)).E G = (P.run R.adv s).E fun r => G (r.1, (t, r.2)) :=
  E_inR (st := (π.on R).adv) (s1 := R.adv) (fun s => (t, s)) (fun _ _ _ => E_map _ _ _) P s G

end Frm.Pub
