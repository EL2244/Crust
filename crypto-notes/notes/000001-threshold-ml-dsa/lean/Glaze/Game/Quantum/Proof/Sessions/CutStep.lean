import Glaze.Game.Quantum.Proof.Sessions.CutBase
import Glaze.Game.Proof.Sessions.StepsOuter
import Common.Hops.Proof.On
import Common.KeyOnly.Proof.Fixed
/-! # Sessions against quantum calls: the parties over the first desk are the real layer -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (Runs OnHashes link)
variable {Γ : Setting} {α : Type}

section General
variable {Q Q' Q'' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {h : (x : Q') → τ → Prog Q'' R'' (R' x × τ)} {t : τ}
theorem still_via {r : (y : Q'') → Prog Q' R' (R'' y)} (e : ∀ y, (r y).serve h t = (·, t) <$> call y) (p : Prog Q'' R'' α) :
    (p.via r).serve h t = (·, t) <$> p := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih => simp only [via_bind, via_sample, serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [via_bind, via_call, serve_seq, e, bind_map_left, _root_.map_bind, ih]
theorem still_serve {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {g' : (x : Q) → σ → Prog Q'' R'' (R x × σ)}
    (e : ∀ x s, (g x s).serve h t = (·, t) <$> g' x s) (p : Prog Q R α) (s : σ) : (p.serve g s).serve h t = (·, t) <$> p.serve g' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
theorem still_each {n : ℕ} {f : Fin n → Prog Q' R' α} {f' : Fin n → Prog Q'' R'' α} (e : ∀ j, (f j).serve h t = (·, t) <$> f' j) :
    (each n f).serve h t = (·, t) <$> each n f' := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, ih fun j => e j.succ, bind_map_left, _root_.map_bind, serve_pure, map_pure]
theorem still_masks {f : Party Γ.ρ → Prog Q' R' Response} {f' : Party Γ.ρ → Prog Q'' R'' Response} {S i}
    (e : ∀ l ≠ i, (f l).serve h t = (·, t) <$> f' l) : (masks f S i).serve h t = (·, t) <$> masks f' S i := by
  have := still_each (h := h) (t := t) (f := fun l => if l ∈ S.erase i then f l else pure 0)
    (f' := fun l => if l ∈ S.erase i then f' l else pure 0) fun l => by
      split_ifs with c; exacts [e l (ne_of_mem_erase c), rfl]
  simp only [masks, forMembers, serve_seq, this, bind_map_left, _root_.map_bind, serve_pure, map_pure]
theorem still_accepts {f : Bytes → Prog Q' R' Out} {f' : Bytes → Prog Q'' R'' Out} (e : ∀ x, (f x).serve h t = (·, t) <$> f' x) (ω pk m sg) :
    (accepts f ω pk m sg).serve h t = (·, t) <$> accepts f' ω pk m sg := by
  simp only [accepts, verify, recompute, digest, serve_seq, e, serve_pure, bind_map_left, _root_.map_bind, map_pure, LawfulMonad.bind_assoc, pure_bind]
variable (G : (x : Q'') → R'' x)
theorem fixed_values {n : ℕ} {f : Fin n → Prog Q'' R'' α} {v : Fin n → α} (e : ∀ j, fixed G (f j) = .pure (v j)) :
    fixed G (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih => simp only [each_succ, fixed_bind, e, ih fun j => e j.succ, PMF.pure_bind, fixed_pure]; exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_loops {n : ℕ} {f f' : Fin n → Prog Q' R' α} (e : ∀ j t, fixed G ((f j).serve h t) = fixed G ((f' j).serve h t)) (t : τ) :
    fixed G ((each n f).serve h t) = fixed G ((each n f').serve h t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, fixed_bind, e, ih fun j => e j.succ]
/-- Under fixed oracles, a host may be read through a map of states that commutes with its answers to the calls that occur. -/
theorem fixed_abs {g : (x : Q) → σ → Prog Q'' R'' (R x × σ)} {g' : (x : Q) → τ → Prog Q'' R'' (R x × τ)} (abs : σ → τ) {ok : Q → Prop}
    (e : ∀ x s, ok x → fixed G ((fun r => (r.1, abs r.2)) <$> g x s) = fixed G (g' x (abs s))) {p : Prog Q R α} {P} (hp : Runs ok P p)
    (s : σ) : fixed G ((fun r => (r.1, abs r.2)) <$> p.serve g s) = fixed G (p.serve g' (abs s)) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, fixed_bind, fun b => ih b (hp b)]
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, fixed_bind, fun r => ih r (hp.2 r), ← e x s hp.1]
    rw [fixed_map, PMF.bind_map]; rfl
end General

abbrev Seeds (Γ : Setting) := Sess.Keys Γ × (Site Γ → B32)
variable (U : Finset (Party Γ.ρ))
/-- The host of the first desk. -/
def firstHost : (x : Desk Γ) → Seeds Γ → Prog (Ora Γ) Ora.Ans (x.Ans × Seeds Γ)
  | .ask z, s | .look z, s => (·, s) <$> call z
  | .seal a, s => do
    let sd ← sample (Common.unif B32); let cm ← call (R := Ora.Ans) (.padCommit a.1 a.2.2 a.2.1 sd)
    let pads ← each Γ.ρ.K fun k => call (R := Ora.Ans) (.cellPad a.1 a.2.2 a.2.1 sd k)
    pure ((cm, pads), s.1, update s.2 a sd)
  | .open a, s => pure (s.2 a, s)
  | .pair i l ct n, s => if i ∉ U ∧ l ∉ U ∧ i ≠ l then (·, s) <$> call (R := Ora.Ans) (.mask (s.1 (min i l) (max i l)) ct n) else pure (0, s)
  | .list .., s => pure ((), s)
theorem first_eq : first U = .on (V := Ora.Ans) Ora.law ((fun K => ((), K, fun _ => 0)) <$> sample (Common.unif (Sess.Keys Γ)))
    (firstHost U) fun b _ => pure b := by
  unfold first; congr 1
/-- The desk and the hash, over the oracles of the game. -/
def below : (y : Desk Γ ⊕ Bytes) → Seeds Γ → OnHashes Γ (Two Desk.Ans (fun _ => Out) y × Seeds Γ) := Hop.under (fun _ => Out) (firstHost U)
variable (t : Seeds Γ) (i : Party Γ.ρ) (k : Public)
theorem below_checked (c x z) : (checked c x z).serve (below U) t = (·, t) <$> check c x z :=
  still_via (fun y => by cases y <;> rfl) _
theorem below_hand (p : Calls Γ α) (z) : (p.serve (hand i) z).serve (below U) t = (·, t) <$> p.serve (link i) z :=
  still_serve (fun x z => by rcases x with (x | x) | x; exacts [rfl, rfl, below_checked ..]) p z
/-- The vault with the seeds and the keys of hidden pairs from the desk. -/
def dressed (v : Vault Γ) : Vault Γ :=
  { v with pair := fun l => if i ∉ U ∧ l ∉ U then t.1 (min i l) (max i l) else v.pair l, seed := fun x => t.2 (x.1, x.2, i) }
def shown (u : Sess.Real Γ × Seeds Γ) : Sess.Real Γ := ⟨fun i => dressed U u.2 i (u.1.vault i), u.1.pools⟩
theorem shown_update (f : Party Γ.ρ → Vault Γ) (v z) :
    shown U (⟨update f i v, z⟩, t) = ⟨update (fun l => dressed U t l (f l)) i (dressed U t i v), z⟩ :=
  congrArg (Sess.Real.mk · z) (funext fun l => by
    by_cases e : l = i
    · subst e; simp only [update_self]
    · simp only [update_of_ne e])
theorem operate_dressed {x : Op Γ} (h : Direct x) (v : Vault Γ) :
    operate k i x (dressed U t i v) = (fun r => (r.1, dressed U t i r.2)) <$> operate k i x v := by
  cases x with
  | join id S B =>
    simp only [operate, _root_.map_bind]
    refine congrArg _ (funext fun ok => ?_)
    split_ifs
    · simp only [_root_.map_bind]
      refine congrArg _ (funext fun d => ?_)
      split_ifs <;> rfl
    · rfl
  | score id S n c =>
    simp only [operate, _root_.map_bind]
    refine congrArg _ (funext fun E => ?_)
    show (match E, v.listed (id, n), v.drawn (id, n) with | some E, some p, some d => _ | _, _, _ => _) = _
    generalize v.listed (id, n) = a; generalize v.drawn (id, n) = d
    cases E <;> cases a <;> cases d <;> rfl
  | _ => first | exact h.elim | rfl
/-- The parties over the desk, as one host. -/
def low : (y : Sess.Inner Γ) → Sess.Real Γ × Seeds Γ → OnHashes Γ (y.Ans × Sess.Real Γ × Seeds Γ) := Law.nest (parties U k) (below U)
variable (G : (x : Bytes ⊕ Ora Γ) → Hashes Γ x)
theorem fixed_seal (a : Site Γ) : fixed G (below U (.inl (.seal a)) t) = (Common.unif B32).map fun sd =>
    ((G (.inr (.padCommit a.1 a.2.2 a.2.1 sd)), fun n => G (.inr (.cellPad a.1 a.2.2 a.2.1 sd n))), t.1, update t.2 a sd) := by
  refine congrArg (PMF.bind _) (funext fun sd => ?_)
  show fixed G (Hop.second (each _ _ >>= _)) = _
  rw [Hop.second, via_bind, via_each, fixed_bind, fixed_values G (v := fun n => G (.inr (.cellPad a.1 a.2.2 a.2.1 sd n))) fun _ => rfl,
    PMF.pure_bind]
  rfl
theorem fixed_drawing (v : Vault Γ) (id S b sd z) :
    fixed G ((drawing k i v id S b fun n => ora (.cellPad id i b sd n)).serve (link i) z) =
      fixed G ((drawing k i v id S b fun n => pure (G (.inr (.cellPad id i b sd n)))).serve (link i) z) := by
  refine fixed_loops G (fun n z => ?_) z
  simp only [serve_seq, fixed_bind]
  refine congrArg _ (funext fun r => ?_)
  split <;> rfl
theorem low_step (V : PieceSet Γ.ρ) (y : Sess.Inner Γ) (u : Sess.Real Γ × Seeds Γ) (fair : y.Fair V) :
    fixed G ((fun r => (r.1, shown V.1 r.2)) <$> low V.1 k y u) = fixed G (Sess.real k y (shown V.1 u)) := by
  obtain ⟨s, t⟩ := u
  rcases y with y | y | ⟨c, x⟩ | ⟨i, x⟩
  · rfl
  · rfl
  · simp only [low, Law.nest, parties, serve_map, below_checked, Functor.map_map]; rfl
  by_cases h : Direct x
  · simp only [low, Law.nest, parties_direct _ _ _ _ h, serve_map, below_hand, Functor.map_map, Sess.real, shown_update]
    simp only [shown, operate_dressed _ _ _ _ h, serve_map, Functor.map_map]
  cases x with
  | commit id S b =>
    simp only [low, Law.nest, parties_commit, serve_seq, desk, serve_call, below_hand, _root_.map_bind, bind_map_left, serve_pure, map_pure, Sess.real,
      operate_commit, serve_sample, fixed_bind, fixed_sample, fixed_drawing, shown_update]
    refine (congrArg (PMF.bind · _) (fixed_seal _ t G _)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun sd => ?_)))
    refine Eq.trans ?_ (PMF.pure_bind ..).symm
    refine congrArg (PMF.bind _) (funext fun r => congrArg (fun f => PMF.pure (_, Sess.Real.mk f r.2)) (funext fun l => ?_))
    by_cases e : l = i
    · subst e; simp only [Sess.update_on]
      refine congrArg (Vault.mk _ _ _ _) (funext fun x => ?_)
      by_cases c : x = (id, b)
      · subst c; simp only [Sess.update_on]
      · rw [Sess.update_off c]; exact Sess.update_off fun c' => c (Prod.ext (Prod.ext_iff.1 c').1 (Prod.ext_iff.1 (Prod.ext_iff.1 c').2).1)
    · simp only [Sess.update_off e]
      exact congrArg (Vault.mk _ _ _ _) (funext fun x => Sess.update_off fun c => e (Prod.ext_iff.1 (Prod.ext_iff.1 c).2).2)
  | «open» id b v =>
    have e := still_each (h := below V.1) (t := t) (f := fun l => desk (.list (id, b, l) (v.cms l))) (f' := fun _ => pure ()) fun _ => rfl
    simp only [low, Law.nest, parties, serve_seq, e, each_pure, map_pure, pure_bind, Sess.real, operate, serve_pure, update_eq_self]
    rfl
  | respond id S n ct c os =>
    let F (key : B32) : OnHashes Γ Response := call (R := Hashes Γ) (.inr (.mask key ct n))
    let f (l) := F ((dressed V.1 t i (s.vault i)).pair l)
    have e := still_masks (h := below V.1) (t := t) (f' := f) (S := S) (i := i) (f := fun l =>
        if l ∈ V.1 then desk (.look (.mask ((s.vault i).pair l) ct n)) else desk (.pair i l ct n)) fun l ne => by
      by_cases c : l ∈ V.1
      · rw [if_pos c, show f l = F ((s.vault i).pair l) from congrArg F (if_neg fun h => h.2 c)]; rfl
      · rw [if_neg c, show f l = F (t.1 (min i l) (max i l)) from congrArg F (if_pos ⟨fair, c⟩), desk, serve_call]
        exact congrArg Hop.second (if_pos ⟨fair, c, ne.symm⟩)
    have e' := still_masks (h := link i) (t := s.pools) (f' := f) (S := S) (i := i)
      (f := fun l => ora (.mask ((dressed V.1 t i (s.vault i)).pair l) ct n)) fun _ _ => rfl
    simp only [low, Law.nest, parties, serve_seq, e, Sess.real, operate, shown, e', serve_pure, bind_map_left, _root_.map_bind, map_pure,
      update_eq_self]
    rfl
  | _ => exact absurd trivial h

end Glaze.Game.Quantum.Sessions.Cutting
