import Adaptive.SeedRel
import Adaptive.SeedUnboxB
/-! The store over Pt and the store with seeds, step by step. -/
namespace Threshold.Moulin.Sd
open Skel Skel.Dist Skel.Prog E2E E2E.RO E2E.AN Fields MM Classical
theorem gen_eq : seedsK.gen = (Orc.octets 64).map fun x => ((Kem.keyGen x).1, x) := rfl
theorem gen_E (G : Bytes × Bytes → Rat) : seedsK.gen.E G = (Orc.octets 64).E fun x => G ((Kem.keyGen x).1, x) :=
  (congrArg (Dist.E · G) gen_eq).trans (E_map (fun x => ((Kem.keyGen x).1, x)) (Orc.octets 64) G)
theorem dk_eq (x : Bytes) : seedsK.dk x = (Kem.keyGen x).2 := rfl
attribute [local irreducible] unifT seedsK Orc.octets Kem.keyGen Kem.decaps

abbrev KS := KT seedsK
noncomputable def seedOf (b : Big) : Bytes × Bytes := ((keysOf b).1, bytesOf b.y)
theorem seedOf_fst (b : Big) : (seedOf b).1 = (keysOf b).1 := by rw [seedOf]
structure TabS (s : BK) (τ : Table Pt Big) (k : KS) : Prop where
  tab : Tab s τ
  key : ∀ p, k.keys p = (look τ (.key p)).map seedOf
  nk : k.nk = s.2.nk
  made : k.made = []
theorem tabS_nil : TabS ({}, {}) [] {} := ⟨tab_nil, fun _ => rfl, rfl, rfl⟩
variable {s : BK} {τ : Table Pt Big} {k : KS}
theorem TabS.set (h : TabS s τ k) (v c) : TabS ({ s.1 with vals := v, cnt := c }, s.2) τ k :=
  ⟨⟨h.tab.h, h.tab.ro, h.tab.hedge, h.tab.key, h.tab.made⟩, h.key, h.nk, h.made⟩
theorem TabS.ro (h : TabS s τ k) (c a) : TabS ({ s.1 with ro := (c, a) :: s.1.ro }, s.2) ((.ro c, a) :: τ) k :=
  ⟨⟨fun x => by simpa [look] using h.tab.h x, fun x => by simp only [look, Pt.ro.injEq, h.tab.ro],
    fun x => by simpa [look] using h.tab.hedge x, fun x => by simpa [look] using h.tab.key x, h.tab.made⟩,
    fun x => by simpa [look] using h.key x, h.nk, h.made⟩
theorem TabS.hash (h : TabS s τ k) (x) (a : Big) : TabS ({ s.1 with τ := (x, a.y) :: s.1.τ }, s.2) ((.h x, a) :: τ) k := by
  refine ⟨⟨fun z => ?_, fun z => by simpa [look] using h.tab.ro z, fun z => by simpa [look] using h.tab.hedge z,
    fun z => by simpa [look] using h.tab.key z, h.tab.made⟩, fun x => by simpa [look] using h.key x, h.nk, h.made⟩
  by_cases c : x = z
  · subst c; simp [look]
  · simpa [look, c] using h.tab.h z
theorem TabS.hedge (h : TabS s τ k) (p) (a : Big) : TabS ({ s.1 with hedges := (p, a.y) :: s.1.hedges }, s.2) ((.hedge p, a) :: τ) k := by
  refine ⟨⟨fun z => by simpa [look] using h.tab.h z, fun z => by simpa [look] using h.tab.ro z, fun z => ?_,
    fun z => by simpa [look] using h.tab.key z, h.tab.made⟩, fun x => by simpa [look] using h.key x, h.nk, h.made⟩
  by_cases c : p = z
  · subst c; simp [look]
  · simpa [look, c] using h.tab.hedge z
theorem TabS.new (h : TabS s τ k) (p b) : TabS (s.1, { s.2 with keys := E2E.upd s.2.keys p (some (keysOf b)), nk := s.2.nk + 1 }) ((.key p, b) :: τ)
    { k with keys := E2E.upd k.keys p (some (seedOf b)), nk := k.nk + 1 } := by
  refine ⟨⟨fun x => by simpa [look] using h.tab.h x, fun x => by simpa [look] using h.tab.ro x, fun x => by simpa [look] using h.tab.hedge x,
    fun x => ?_, h.tab.made⟩, fun x => ?_, congrArg (· + 1) h.nk, h.made⟩ <;> by_cases c : x = p
  · subst c; simp [look, E2E.upd]
  · have c' : ¬ p = x := fun z => c z.symm
    simpa [look, E2E.upd, c, c'] using h.tab.key x
  · subst c; simp [look, E2E.upd]
  · have c' : ¬ p = x := fun z => c z.symm
    simpa [look, E2E.upd, c, c'] using h.key x
theorem look_self {X A : Type} [DecidableEq X] (x : X) (a : A) (l : Table X A) : look ((x, a) :: l) x = some a := if_pos rfl
theorem key_sm {nk : Nat} (h : TabS s τ k) (p : Party) {α β : Type} {F : BK → Bytes × Bytes → PP α} {f : α × Table Pt Big → Rat}
    {D : KS → Bytes × Bytes → Dist β} {g : β → Rat}
    (hF : ∀ u k' b τ', TabS (s.1, u) τ' k' → look τ' (.key p) = some b → ((F (s.1, u) (keysOf b)).run (lazy (univ Big)) τ').E f = (D k' (seedOf b)).E g) :
    ((keyP nk s p F).run (lazy (univ Big)) τ).E f = (withKey mlkemS.toKem nk k p D).E g := by
  unfold keyP withKey
  have e1 := h.tab.key p; have e2 := h.key p
  cases n : look τ (.key p) with
  | some b => rw [n] at e1 e2; rw [e1, e2]; exact hF s.2 k b τ h n
  | none =>
    rw [n] at e1 e2; rw [e1, e2]
    dsimp only [Option.map]
    by_cases c : nk ≤ s.2.nk
    · rw [if_pos c, if_pos (h.nk ▸ c), E_run_fail, E_zero_dist]
    · rw [if_neg c, if_neg (h.nk ▸ c), run, E_bind, E_bind, E_lazy_none n]
      refine Eq.trans ?_ (gen_E fun x => (D { k with keys := E2E.upd k.keys p (some x), nk := k.nk + 1 } x).E g).symm
      have z := fun b => hF _ _ b _ (h.new p b) (look_self (Pt.key p) b τ)
      refine Eq.trans (E_congr _ z) ?_
      refine (E_bigY fun y => (D { k with keys := E2E.upd k.keys p (some ((Kem.keyGen (bytesOf y)).1, bytesOf y)), nk := k.nk + 1 }
        ((Kem.keyGen (bytesOf y)).1, bytesOf y)).E g).trans ?_
      rw [← y_unif]
      exact Orc.unifT_bytes 64 fun z => (D { k with keys := E2E.upd k.keys p (some ((Kem.keyGen z).1, z)), nk := k.nk + 1 }
        ((Kem.keyGen z).1, z)).E g

variable (nk : Nat) (f : (BA K × BK) × Table Pt Big → Rat) (f' : (BA K × BSt K) × KS → Rat)
def Sm (x : PP (BA K × BK)) (τ : Table Pt Big) (y : KP K (BA K × BSt K)) (k : KS) : Prop :=
  (x.run (lazy (univ Big)) τ).E f = (y.run (kT seedsK nk) k).E f'
variable {nk f f'}
theorem ro_sm (h : TabS s τ k) (c : RCall) {F : BK → Big → PP (BA K × BK)} {G : BSt K → Big → KP K (BA K × BSt K)}
    (hF : ∀ (t : BSt K) b τ', TabS (t, s.2) τ' k → Sm nk f f' (F (t, s.2) b) τ' (G t b) k) : Sm nk f f' (roP s c F) τ (roAt s.1 c G) k := by
  unfold Sm roP roAt
  simp only [run, E_bind]
  refine lazy_pair (φ := id) (fun _ => rfl) ((h.tab.ro c).trans (Option.map_id_apply ..).symm) (fun a _ e => ?_) fun e a => ?_
  · dsimp only; rw [keep_some e]; exact hF s.1 a τ h
  · dsimp only; rw [keep_none e]; exact hF _ a _ (h.ro c a)
theorem tags_sm (th : Y) (i : Place) (w : Wt) (l : List (Place × Nat)) {u} {t : BSt K} (h : TabS (t, u) τ k)
    {F : BK → List Bytes → PP (BA K × BK)} {G : BSt K → List Bytes → KP K (BA K × BSt K)}
    (hF : ∀ (t : BSt K) b τ', TabS (t, u) τ' k → Sm nk f f' (F (t, u) b) τ' (G t b) k) :
    Sm nk f f' (tagsP th i w l (t, u) F) τ (tagsAt th i w l t G) k := by
  induction l generalizing t τ F G with
  | nil => exact hF t [] τ h
  | cons x l ih => exact ro_sm (s := (t, u)) h _ fun t a τ h => ih h fun t r τ h => hF t _ τ h
variable (hf : ∀ a s τ k, TabS s τ k → f ((a, s), τ) = f' ((a, s.1), k))
include hf
theorem ret_sm (h : TabS s τ k) (a : BA K) : Sm nk f f' (.ret (a, s)) τ (.ret (a, s.1)) k := by
  unfold Sm; simp only [run, E_pure]; exact hf a s τ k h
theorem give_sm (h : TabS s τ k) (v : Bytes) : Sm nk f f' (giveP s v) τ (s.1.give v) k := ret_sm hf (h.set (s.1.vals ++ [v]) s.1.cnt) _
theorem enc_sm (h : TabS s τ k) (sv : Nat) (tk : Tk) (i j : Place) (e : Bytes) :
    Sm nk f f' (encP' s sv tk i j e) τ (encOn s.1 sv tk i j e) k :=
  ro_sm h _ fun t b _ h => ret_sm hf (h.set (t.vals ++ [bytesOf (encI e (coinsOf b)).2]) t.cnt) _
theorem box_sm (cd : Codec) (cm : Nat) (h : TabS s τ k) (q : BQ K) : Sm nk f f' (boxP cd nk cm s q) τ (box cd cm s.1 q) k := by
  cases q with
  | hash x =>
    unfold Sm boxP box
    simp only [run, E_bind, E_pure]
    refine lazy_pair E_bigY (h.tab.h x) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact hf _ s τ k h
    · dsimp only; rw [keep_none e]; exact hf _ _ _ k (h.hash x a)
  | hedge p =>
    unfold Sm boxP box
    simp only [run, E_bind]
    refine lazy_pair E_bigY (h.tab.hedge p) (fun a _ e => ?_) fun e a => ?_
    · dsimp only; rw [keep_some e]; exact give_sm (nk := nk) hf h _
    · dsimp only; rw [keep_none e]; exact give_sm (nk := nk) hf (h.hedge p a) _
  | ek p =>
    unfold Sm boxP box
    simp only [run, E_bind, kT_ek]
    exact key_sm h p fun u k b τ h _ => by rw [E_pure, seedOf_fst]; exact ret_sm (nk := nk) hf h _
  | dec p ct =>
    unfold Sm boxP box
    simp only [run, E_bind, kT_dec]
    refine key_sm h p fun u k b τ h _ => ?_
    rw [E_pure, dk_eq]; exact give_sm (nk := nk) hf h _
  | enc sv tk i j p =>
    unfold Sm boxP box
    simp only [run, E_bind, kT_ek]
    refine key_sm h p fun u k b τ h _ => ?_
    rw [E_pure, seedOf_fst]
    dsimp only
    split
    · exact enc_sm (nk := nk) hf h ..
    · split
      · rw [E_run_fail, E_run_fail]
      · exact enc_sm (nk := nk) hf (h.set s.1.vals (E2E.upd s.1.cnt p (s.1.cnt p + 1))) ..
  | ro c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm hf h _
  | derive x c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact give_sm hf h _
  | encTo sv tk i j e => exact enc_sm hf h ..
  | pair a b i j cx lo hi =>
    unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_
    refine ro_sm (s := (t, s.2)) h _ fun t _ _ h => ?_
    exact give_sm hf h _
  | eval x c => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm hf h _
  | check x c n tag => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm hf h _
  | vkey th i w l => exact tags_sm th i w l (u := s.2) (t := s.1) h fun t _ _ h => give_sm hf h _
  | «seal» sk th i w m hs => unfold boxP box; refine ro_sm h _ fun t _ _ h => ?_; exact ret_sm hf h _
  | sum sk b => exact ret_sm hf h _
  | mention y | tell y => exact ret_sm hf h _
end Threshold.Moulin.Sd
