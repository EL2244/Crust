import TowerProofs.TowerAcceptance
import TowerProofs.TwoLeafLayouts
/-! A leaf format on the hash layout with n public words (the first words of step 0) and ANY reference (evs, cks). -/
open Classical
namespace TowerProofs
def IOP.All {M C S α : Type} (Ψ : α → Prop) : IOP M C S α → Prop
  | .ret a => Ψ a
  | .rej => True
  | .send _ k => ∀ m, All Ψ (k m)
  | .commit _ k => All Ψ k
  | .coin _ k => ∀ c, All Ψ (k c)
  | .read _ _ k => ∀ s, All Ψ (k s)
theorem FamilyFormats.Ex.all {π B α} {N : FamilyFormats.KFm π} {f} {Ψ : α → Prop} {p st zs rts a} (x : FamilyFormats.Ex B N f p st zs rts a) (h : p.All Ψ) : Ψ a ∨ ∀ b, FamilyFormats.Ex B N f p st zs rts b := by
  induction x with
  | ret => exact .inl h
  | free m _ ih => exact (ih (h m)).imp_right fun y b => .free m (y b)
  | read a b c d _ ih => exact (ih (h _)).imp_right fun y z => .read a b c d (y z)
  | @step _ _ _ _ k' _ _ _ z _ s j m e _ ih =>
    have u : ∀ c, (k' c).All Ψ := by have := h z; rw [e] at this; split at this <;> exact this
    exact or_iff_not_imp_left.2 fun n b => .step s j m e fun c g => (ih c g (u c)).resolve_left n b
namespace KeccakPrograms
open SlotProgramsModel FamilyFormats
section
variable {V : Type} [Cst V]
def pbs (c : List V) : List Nat → PG V → PG V
  | [], k => k
  | i :: l, k => pb c i (pbs c l k)
/-- start (.cap a :: p), and the first n words read are the public words -/
def startN (kf : Bool) (tl n : Nat) (cid : List Q) (a : List (Option Q)) (p : List HI) : PG V :=
  fill a (cid.map cst) [] fun x w => kc kf x fun d _ => pbs w (List.range n) (interp kf tl p #[] ⟨d, d, w⟩)
variable {W : Type} [Cst W] {f : V → W} (hf : ∀ c, f (cst c) = cst c)
include hf
theorem startN_sim (kf tl n cid a p) : SlotProgramsModel.Sim f (startN kf tl n cid a p) (startN kf tl n cid a p) := by
  have := fill_sim hf (k := fun x w => kc kf x fun d _ => pbs w (List.range n) (interp kf tl p #[] ⟨d, d, w⟩)) (k' := fun x w => kc kf x fun d _ => pbs w (List.range n) (interp kf tl p #[] ⟨d, d, w⟩))
    (fun x w => kc_sim hf _ _ fun d _ => by
      induction List.range n with
      | nil => simpa [pbs] using interp_sim hf kf tl p #[] ⟨d, d, w⟩
      | cons i l ih => exact pb_sim hf _ _ ih) a (cid.map cst) []
  simpa only [startN, List.map_map, Function.comp_def, hf, List.map_nil] using this
end
def hdOk (n : Nat) : List HI → Bool
  | .cap _ :: p => hdOk n p
  | .stm m :: _ => n ≤ m
  | _ => false
variable {π : FamilyFormats.Par} {B : FamilyFormats.St × FamilyFormats.St → Prop} {VT : Array (Array Q)} {x0 : Nat → Q}
theorem tail_pre' {E} : ∀ p (v : Array Q), tail VT p v = some E → v.toList <+: E.toList
  | .ar i :: p, v, h => by
    have ap : ∀ y : List Q, tail VT p (v ++ y) = some E → v.toList <+: E.toList := fun y h => (List.prefix_append _ y).trans (by simpa using tail_pre' p _ h)
    cases i <;> simp only [tail] at h <;> first | exact ap _ h | (split at h; exact ap _ h; cases h)
  | [], _, h | .cap _ :: _, _, h | .stm _ :: _, _, h | .step .. :: _, _, h | .seed _ :: _, _, h | .qry .. :: _, _, h => by cases h; exact List.prefix_refl _
theorem iop_pre {X nc} : ∀ p (v : Array Q) nz cap sj (sd : Bn π), X <+: v.toList ∨ v = #[] ∧ X <+: cap ∧ hdOk X.length p = true → (iop VT nc p v nz cap sj sd).All (X <+: ·.2) := by
  intro p; induction p with
  | nil => exact fun _ _ _ _ _ h => h.elim id nofun
  | cons i p ih =>
    intro v nz cap sj sd h
    have ap : ∀ (y : List Q) nz cap sj (sd : Bn π), X <+: v.toList → (iop VT nc p (v ++ y) nz cap sj sd).All (X <+: ·.2) := fun y _ _ _ _ u => ih _ _ _ _ _ (.inl (u.trans (by simp)))
    cases i with
    | cap a => intro z; dsimp only; split <;> exact fun c => ih _ _ _ _ _ (h.imp_right fun u => ⟨u.1, u.2.1.trans (List.prefix_append ..), u.2.2⟩)
    | stm n =>
      rw [iop]; split; trivial
      exact h.elim (ap _ _ _ _ _) fun ⟨u, w, y⟩ => ih _ _ _ _ _ (.inl (by subst u; simpa using List.prefix_take_iff.2 ⟨w, of_decide_eq_true y⟩))
    | step => exact fun z c => ih _ _ _ _ _ (.inl ((h.elim id nofun).trans (by simp)))
    | seed => exact ap _ _ _ _ _ (h.elim id nofun)
    | qry => intro w; dsimp only; split; trivial; exact ap _ _ _ _ _ (h.elim id nofun)
    | ar i =>
      replace h := h.elim id nofun
      cases i
      case inp => rw [iop]; split; exact h.trans (tail_pre' _ _ ‹_›); trivial
      case mux => exact ap _ _ _ _ _ h
      all_goals simp only [iop]; split; exact ap _ _ _ _ _ h; trivial
theorem pbs_inv {c k p a} : ∀ l, Rn B VT x0 (pbs c l k) p a → (∀ i ∈ l, g c i = x0 (i + 1)) ∧ Rn B VT x0 k p a
  | [], h => ⟨nofun, h⟩
  | i :: l, h => by
    obtain ⟨u, h⟩ := enf_inv (c := x0 (i + 1)) h
    simp only [dotV, cst, id, one_mul, CharTwo.add_eq_zero] at u
    exact ⟨List.forall_mem_cons.2 ⟨u, (pbs_inv l h).1⟩, (pbs_inv l h).2⟩
variable {N : KFm π} {f : N.X} {hh nb : Nat} (hN : ∀ i, N.ix f i = i ∧ N.hh f i = hh + 1 ∧ N.nb f i = nb)
include hN
/-- leaf_ex with n public words: they are the first registers -/
theorem leafN {σ P ln pub val n l p} {A : Adv σ} {t} (h : check P A t (startN π.kf (TL π) n ((N.cid f).l.map e) l p) = true) (o : okK P.VT π.kf (TL π) (N.ncap f) hh nb π.J π.hd (.cap l :: p) 0 0 0 false = true)
    (hd : hdOk n p = true ∧ n ≤ l.countP (· = none)) (s : P.Sat ln pub val) (hB : ∀ c < P.ncall, B (gate ln c)) (sd) :
    ∃ a, Ex B N f (iop P.VT (N.ncap f) (.cap l :: p) #[] 0 [] 0 sd) (some (N.cid f)) [] [] a ∧ (List.range n).map (fun i => e (pub i)) <+: a.2 := by
  simp only [check, Bool.and_eq_true, Option.isSome_iff_exists, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨wf, a, u⟩ := h
  have i0 : ∀ x, ap P.mp 0 x = x := fun x => (Q.apl_congr x _ wf).trans (Q.apl_id x)
  have r := sym_ok i0 s hB (startN_sim (fun c => by simp [cst, SlotProgramsModel.ev, atom]) ..) t a.1 a.2 u
  have h1 : ∀ b, vw P.VT 1 (e b) = SlotProgramsModel.q2 0 b := fun b => by simpa [lv, SlotProgramsModel.ev, atom, place, xs, e] using lv1 (P := P) (ln := fun _ => b) (pub := pub) (val := val) i0 [0]
  rw [startN, show List.map cst _ = _ from List.map_id _] at r
  simp only [okK, Bool.and_eq_true, decide_eq_true_eq] at o
  obtain ⟨⟨⟨o1, -, o4, o5⟩, o6⟩, o⟩ := o
  obtain ⟨z, y, tp, z1, z2, z3, m, h⟩ := step_inv (tg := none) (k := fun w d _ => pbs w (List.range n) (interp π.kf (TL π) p #[] ⟨d, d, w⟩)) o6 r
  obtain ⟨w, h⟩ := pbs_inv _ h
  have q := rdz_ok (FamilyFormats.ln z) l 4; have t' := tl_eq (π := π)
  obtain ⟨b, -, x⟩ := body_ex h1 hN o1 p _ _ _ _ 0 false [z] [z] _ _ (by simpa [q.1] using o) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun i c => by
    rw [q.1] at c
    exact ⟨z, by rw [Nat.div_eq_of_lt (by omega)]; rfl, z1.2, by rw [Nat.mod_eq_of_lt (by omega), q.2 _ o5 _ c]⟩) (fun _ => rfl) nofun h
  have pre : (List.range n).map (fun i => e (pub i)) <+: rdz (FamilyFormats.ln z) l 4 := List.prefix_iff_eq_take.2 (List.ext_getElem (by simp; omega) fun i u v => by
    have u : i < n := by simpa using u
    have := w i (List.mem_range.2 u); rw [g, List.getD_eq_getElem _ _ (by omega)] at this
    simpa [e] using this.symm)
  have fin : ∀ a, (∀ c, Agree π B z y c → Ex B N f (iop P.VT (N.ncap f) p #[] 1 (rdz (FamilyFormats.ln z) l 4) 0 c.2) (some (dig π z y)) [z] (if 1 < N.ncap f then [] else [[z]]) a) →
      Ex B N f (iop P.VT (N.ncap f) (.cap l :: p) #[] 0 [] 0 sd) (some (N.cid f)) [] [] a := fun a k => z3 ▸ .step z1 z2 m rfl fun c g => by
    have := k c g
    simp only [List.nil_append, List.length_nil, Nat.zero_add]; split
    · rwa [if_neg (by omega)] at this
    · rwa [if_pos (by omega)] at this
  by_cases v : (List.range n).map (fun i => e (pub i)) <+: b
  · exact ⟨_, fin _ fun c g => x c.2 fun _ => g.2, v⟩
  · exact ⟨([], _), fin _ fun c g => ((x c.2 fun _ => g.2).all (iop_pre _ _ _ _ _ _ (.inr ⟨rfl, pre, by simpa using hd.1⟩))).resolve_left v _, List.prefix_rfl⟩
end KeccakPrograms
namespace ReferenceVerifier
open SlotProgramsModel FamilyFormats
open KeccakPrograms (e tail)
/-- agreeK_sound with the output named -/
theorem agreeK_out {π B} {N : KFm π} {f VB VT vid ptr body evs nh cks nc st a} (h : agreeK VB VT vid ptr body evs nh cks = true) (x : Ex B N f (KeccakPrograms.iop VB nc body #[] 0 [] 0 default) st [] [] a) :
    ∀ s ∈ strip evs body 0, Ex B N f (treeK nc evs nh cks) st [] [] (a.1, a.2.take s.2) := by
  rintro ⟨p, m⟩ (s : _ = _)
  simp only [agreeK, s, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine strip_ok (fun v nz cap sj sd st zs rts z l x => ?_) _ _ #[] _ _ _ _ _ _ _ s nofun nofun x
  obtain ⟨E, t, rfl⟩ := iop_tail _ _ h3 x
  have LO : ∀ u, ap VT 128 (e u) = e u := fun u => (Q.apl_congr _ _ fun i c => of_decide_eq_true (List.all_eq_true.1 h2 i (List.mem_range.2 c))).trans ((KeccakPrograms.apl_lo (fun i => Q.of (2 ^ i)) u).trans (Q.apl_id _))
  have pr := tail_pre _ _ h3 t
  have hX : ((List.range m).map lane).map (SlotProgramsModel.ev (atom VT (E.toList.getD · 0))) = v.toList := List.ext_getElem (by simp [z]) fun i a b => by
    obtain ⟨u, y⟩ := l _ (List.getElem_mem b); obtain ⟨r, q⟩ := pr
    simp only [List.getElem_map, List.getElem_range, lane, SlotProgramsModel.ev, one_mul, add_zero, y]
    exact lane_at LO (by rw [← q, List.getD_append _ _ _ _ b, ← y]; exact List.getD_eq_getElem _ _ b)
  obtain ⟨K, n⟩ := walkK_ok (vid := vid) (fr_ok h1) LO p v ((List.range m).map lane).toArray [] {} h3 t hX (fun _ m => by simp at m) nofun
  obtain ⟨hs, y⟩ := n.ex
  rw [finK, if_pos, ← z]; exact congrArg (fun l => IOP.ret (_, l)) (List.prefix_iff_eq_take.1 pr)
  refine ⟨hs, by simpa [h4] using congrArg List.length y, ?_⟩
  have := al_holds (fr_ok h1) (fun _ _ _ _ => rfl) K _ _ h5 (fun _ m => by simp at m) h6
  rw [y, ← hX, ← List.map_append]; convert this using 2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?, List.getElem?_toArray]; cases (_ ++ _ : List Fm)[(_ : Nat)]? <;> rfl
end ReferenceVerifier
namespace SlotPrograms
open ReferenceVerifier SliceQuantum
/-- a format: cid, steps of the cap, 4-ary levels less one, places before the tops, the reference -/
structure Rw where
  cid : Rows.D
  (ncap hh hd : ℕ)
  evs : List KeccakPrograms.HI
  cks : List Ins
namespace Rw
variable (l : Rw)
abbrev κ : FamilyFormats.Par := ⟨false, 63, {l.cid}, l.hd⟩
@[reducible] def N : FamilyFormats.KFm l.κ := ⟨Unit, fun _ => l.cid, fun _ _ _ => rfl, fun _ => Finset.mem_singleton_self _, fun _ => l.ncap, fun _ i => i, fun _ _ => l.hh + 1, fun _ _ => 0⟩
noncomputable def tree : TK l.κ := treeK l.ncap l.evs 0 l.cks
variable {τ ρ : Type} (P : KeccakPrograms.Prog) (kv : List KeccakPrograms.HI) (a : AdL τ ρ)
/-- THE TEST: the program P follows the layout and implements the reference on 16 public words; kv, a are advice -/
def parts : List (Unit → Bool) := [fun _ => (strip l.evs kv 0).any (16 ≤ ·.2) && agreeK P.VT a.VK a.vidK a.ptr kv l.evs 0 l.cks,
  fun _ => match kv with
    | .cap c :: p => let y := a.AK (); (KeccakPrograms.hdOk 16 p && 16 ≤ c.countP (· = none) && KeccakPrograms.okK P.VT false 20 l.ncap l.hh 0 63 l.hd kv 0 0 0 false) && KeccakPrograms.check P y.1 y.2 (KeccakPrograms.startN false 20 16 (l.cid.l.map KeccakPrograms.e) c p)
    | _ => false]
/-- rows that hold, on calls in B, give a run of the tree whose first registers are the public words -/
def ImplN (n : ℕ) : Prop := ∀ B ln pub val, P.Sat ln pub val → (∀ c < P.ncall, B (KeccakPrograms.gate ln c)) → ∃ o, FamilyFormats.Ex B l.N () l.tree (some l.cid) [] [] o ∧ o.2.take n = (List.range n).map fun i => KeccakPrograms.e (pub i)
abbrev Impl := l.ImplN P 12
variable {l P kv a}
theorem ImplN.le {n m} (h : l.ImplN P n) (u : m ≤ n) : l.ImplN P m := fun B ln pub val s c => (h B ln pub val s c).imp fun o x => ⟨x.1, by rw [← min_eq_left u, ← List.take_take, x.2, ← List.map_take, List.take_range]⟩
attribute [local irreducible] agreeK KeccakPrograms.check KeccakPrograms.okK strip in
theorem impl (h : ∀ f ∈ l.parts P kv a, f () = true) : l.ImplN P 16 := fun B ln pub val s c => by
  simp only [parts, List.forall_mem_cons, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨m, u, v⟩, w⟩, h, -⟩ := h
  split at h; swap; cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨o, x, y⟩ := KeccakPrograms.leafN (N := l.N) (f := ()) (fun _ => ⟨rfl, rfl, rfl⟩) h.2 h.1.2 h.1.1 s c default
  exact ⟨_, agreeK_out w x m u, by rw [List.take_take, min_eq_left v]; simpa using (List.prefix_iff_eq_take.1 y).symm⟩
#print axioms impl
end Rw
end SlotPrograms
end TowerProofs
