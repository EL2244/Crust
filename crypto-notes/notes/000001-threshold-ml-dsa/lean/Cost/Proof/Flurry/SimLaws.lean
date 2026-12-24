import Cost.Proof.Flurry.Plan
import Cost.Proof.Leak.Interface
import Flurry.Proof.Clock
import Common.Regularity.Proof.CellsBall
import Common.Tools.GaussVec
/-! # The simulator with samplers: laws -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open _root_.Flurry.Sampled (redraw_bind)
variable {F : Form} {G : Setting} {Q Z σ α β : Type} {R : Q → Type} {V : Z → Type} {f : Sampler}

/-! ## Redrawn steps -/
theorem redraw_map (g : α → β) (p : Prog Q R α) : redraw f (g <$> p) = g <$> redraw f p := redraw_bind p _
theorem morph_redraw : Morph (σ := σ) (R := R) fun _ p => redrawAct f p := ⟨fun _ _ => rfl, fun _ _ p k => funext fun s => by
  refine (congrArg (redraw f) (act_run_bind s p k)).trans ((redraw_bind ..).trans (Eq.symm ((act_run_bind s _ _).trans ?_)))
  congr 1; funext r; rcases r with ⟨_ | a, s'⟩ <;> rfl⟩
theorem redraw_readG (x : GIn G) (K : Kept G) : redraw f (readG (V := V) x K) = readG x K := by
  cases x with
  | commit st sd => show redraw f ((K.cells (st, sd)).elim _ _) = (K.cells (st, sd)).elim _ _; cases K.cells (st, sd) <;> rfl
  | _ => rfl
theorem redraw_readH {h : Bytes → Prog Q R Out} (e : ∀ y, redraw f (h y) = h y) (y) (K : Kept G) : redraw f (readH h y K) = readH h y K := by
  unfold readH; cases K.set y; exacts [e y, rfl]
theorem redrawn_guard (c : _root_.Flurry.Code F.G σ R) : redrawn f (_root_.Flurry.guard c) = _root_.Flurry.guard (redrawn f c) := by
  have e := morph_redraw (σ := σ) (R := R) (f := f)
  simp only [redrawn, _root_.Flurry.guard, e.bind, e.test, e.pure]
theorem redraw_step {c : _root_.Flurry.Code F.G σ R} (hg : ∀ x s, redraw f (c.g x s) = c.g x s) (hh : ∀ y s, redraw f (c.h y s) = c.h y s) (rho A x s) :
    redraw f ((_root_.Flurry.step c rho A x).run s) = (_root_.Flurry.step (redrawn f c) rho A x).run s := by
  have k : Carried (fun _ p => redrawAct f p) c (redrawn f c) s.1 :=
    ⟨fun x => ⟨funext fun s => (redraw_map ..).trans (congrArg _ (hg x s)), funext fun s => (redraw_map ..).trans (congrArg _ ((redraw_map ..).trans (congrArg _ (hg x s))))⟩,
      fun y => ⟨funext fun s => (congrArg (redraw f) (lift_run s (c.callH y))).trans ((redraw_map ..).trans ((congrArg _ ((redraw_map ..).trans (congrArg _ (hh y s)))).trans
        (lift_run s ((redrawn f c).callH y)).symm)), funext fun s => (redraw_map ..).trans (congrArg _ ((redraw_map ..).trans (congrArg _ (hh y s))))⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  rw [show s = (s.1, s.2) from rfl, step_run, step_run, redraw_map, ← morph_redraw.inner k]; rfl

/-! ## The nonces put off, and small calls -/
/-- No more nonces of a request are put off than parties have bound it. -/
def Counted' (m : Mem G) (K : Kept G) : Prop := ∀ ct D, K.off (ct, D) ≤ #{j | m.Bound ct j}
theorem bound_mono {m m' : Mem G} (h : m.revealed <:+ m'.revealed) {ct j} : m.Bound ct j → m'.Bound ct j :=
  fun ⟨r, msg, e⟩ => ⟨r, msg, h.subset e⟩
theorem Counted'.mono {m m' : Mem G} {K : Kept G} (c : Counted' m K) (h : m.revealed <:+ m'.revealed) : Counted' m' K :=
  fun ct D => (c ct D).trans (card_le_card fun j => by simpa using bound_mono h)
theorem Counted'.lt {m : Mem G} {K : Kept G} (c : Counted' m K) {ct i} (h : ¬ m.Bound ct i) (D) : K.off (ct, D) + 1 ≤ G.N :=
  (Nat.succ_le_succ (c ct D)).trans ((card_lt_card (Finset.ssubset_univ_iff.2 fun e => h (by have := mem_univ i; rw [← e] at this; simpa using this))).trans_eq (by simp))
theorem Counted'.early {m m' : Mem G} {K K' : Kept G} (c : Counted' m K) (h : m.revealed <:+ m'.revealed) {ct i D} (n : ¬ m.Bound ct i) (y : m'.Bound ct i)
    (e : K'.off = update K.off (ct, D) (K.off (ct, D) + 1)) : Counted' m' K' := fun ct' D' => by
  rw [e]
  by_cases u : (ct', D') = (ct, D)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 u
    rw [update_self]
    refine (Nat.succ_le_succ (c ct' D')).trans (card_lt_card ⟨fun j => by simpa using bound_mono h, fun s => n ?_⟩)
    simpa using s (show i ∈ ({j | m'.Bound ct' j} : Finset _) by simpa using y)
  · rw [update_of_ne u]; exact c.mono h ct' D'
theorem Counted'.reset {m : Mem G} {K K' : Kept G} (c : Counted' m K) {x} (e : K'.off = update K.off x 0) : Counted' m K' := fun ct D => by
  rw [e]
  by_cases u : (ct, D) = x
  · subst u; rw [update_self]; exact Nat.zero_le _
  · rw [update_of_ne u]; exact c ct D
theorem clip_small (o : Out) (i) : |G.clip (sampleInBall o) i| ≤ 1 := by
  unfold Setting.clip; split_ifs; exacts [Regularity.abs_sampleInBall_le o i, by simp]
def Unmoved (n : ℕ) (α : Type) (p : Act (Kept G) R α) : Prop := n = 0 → ∀ K, Leaves (fun r => r.2.off = K.off) (p.run K)
theorem graded_unmoved : Graded (σ := Kept G) (R := R) Unmoved := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ p g a b hp hg e K => ?_, fun _ _ _ _ h l e => h (by omega)⟩
  rw [act_run_bind]
  refine leaves_bind' (hp (by omega) K) ?_
  rintro ⟨_ | x, K'⟩ h; exacts [h, leaves_mono (hg x (by omega) K') fun _ u => u.trans h]
theorem unmoved_parts (A : Mat) (τ t) (M : Mem G) : _root_.Flurry.Parts Unmoved (sim A (leaking A τ t)) ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ M := by
  let W := Over G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair)
  have H := graded_unmoved (G := G) (R := W)
  have u {α} (p : Prog _ W α) : Unmoved (G := G) 0 α (up p) := fun _ K => leaves_map' p fun _ => rfl
  have e {k α} {g : Fin k → Act (Kept G) W α} (h : ∀ i, Unmoved 0 α (g i)) : Unmoved 0 _ (each k g) := H.each h
  have m (g : Kept G → Kept G) (h : ∀ K, (g K).off = K.off) : Unmoved (R := W) 0 _ (modify g) := fun _ K => h K
  have get' : Unmoved (G := G) (R := W) 0 _ get := fun _ _ => rfl
  have base (k g sum) : Unmoved (R := W) 0 _ (baseOf M k g sum) := H.front (e fun _ => Graded.ite _ (u _) (H.pure _)) fun _ => H.pure _
  have nt (x d) (K : Kept G) : ((sim A (leaking A τ t)).note x d K).off = K.off := rfl
  exact {
    h := fun x => ⟨fun _ K => leaves_map' _ fun v => by cases mark x v <;> rfl, fun _ K => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => rfl⟩
    f := fun y => ⟨fun _ K => by rw [lift_run, Code.callH, Functor.map_map]; exact leaves_map' _ fun _ => rfl,
      fun _ K => by rw [act_act_run, Functor.map_map]; exact leaves_map' _ fun _ => rfl⟩
    offer := fun grp i => H.front (u _) fun _ => H.front (e fun j => Graded.ite _ (u _) (u _)) fun _ => H.front (m _ fun _ => rfl) fun _ => H.pure _
    «open» := fun _ _ => H.front (u _) fun _ => Graded.ite _ (H.front (H.map (u _) _) fun _ => H.front get' fun _ =>
      H.front (e fun _ => Graded.ite _ (u _) (H.pure _)) fun _ => H.front (fun _ K => by
        rw [act_act_run]; dsimp only [leaking]; split_ifs; exacts [rfl, fun _ _ => rfl]) fun _ => H.front (m _ fun _ => rfl) fun _ => H.pure _)
      (H.front (u _) fun _ => H.front (m _ fun _ => rfl) fun _ => H.pure _)
    keep := fun _ _ _ _ _ => H.front (base _ _ _) fun _ => H.front (m _ fun _ => rfl) fun _ => u _
    enter := fun _ _ _ _ _ _ => H.front (base _ _ _) fun _ => H.front get' fun _ => H.front (u _) fun _ =>
      H.front (H.need _ _) fun _ => H.front (m _ fun _ => rfl) fun _ => u _
    commit := fun _ => H.front (u _) fun _ => H.front (m _ fun _ => rfl) fun _ => H.pure _
    reveal := fun _ _ _ _ => nofun
    answer := fun _ _ _ _ _ _ _ => H.front get' fun _ => H.front (H.need _ _) fun _ => H.front
      (e fun _ => Graded.ite _ (u _) (H.pure _)) fun _ => H.front (H.map (u _) _) fun _ _ K => by
        rw [act_run_bind, get_run, pure_bind]; dsimp only; split_ifs; exacts [rfl, fun _ => rfl]
    give := fun _ _ _ => u _
    take := fun _ _ _ _ => H.back (u _) _ }
abbrev wild : (Bytes ⊕ Ask) ⊕ Own G → Bool := Sum.elim (Sum.elim (fun _ => false) fun x => decide (¬ Leak.Small x)) fun _ => false
/-- No wild call, and each result meets `P`. -/
def Safe {R : (Bytes ⊕ Ask) ⊕ Own G → Type} (P : α → Prop) (p : Prog _ R α) : Prop := Law.Spends wild p 0 fun a _ => P a
theorem Safe.bind {R : (Bytes ⊕ Ask) ⊕ Own G → Type} {P : α → Prop} {P' : β → Prop} {k : α → Prog _ R β} (h' : ∀ a, P a → Safe P' (k a)) :
    ∀ {p : Prog _ R α}, Safe P p → Safe P' (p >>= k)
  | .ret a, h => h' a h | .draw _ _, h => fun b hb => Safe.bind h' (h b hb)
  | .ask x _, h => ⟨h.1, fun r => by have := h.2 r; rw [Nat.zero_sub] at this ⊢; exact Safe.bind h' this⟩
theorem Safe.of {R : (Bytes ⊕ Ask) ⊕ Own G → Type} {P : α → Prop} : ∀ {p : Prog _ R α}, Law.Calls ToPool.asks p 0 → Leaves P p → Safe P p
  | .ret _, _, h => h | .draw _ _, c, h => fun b hb => Safe.of (c b hb) (h b)
  | .ask x _, c, h => ⟨by have := c.1; rcases x with (_ | _) | _ <;> simp_all, fun r => by
      have := c.2 r; rw [Nat.zero_sub] at this ⊢; exact Safe.of this (h r)⟩
theorem Safe.act {R : (Bytes ⊕ Ask) ⊕ Own G → Type} {P : Option β × Kept G → Prop} {p : Act (Kept G) R α} {k : α → Act (Kept G) R β} {K : Kept G} {o}
    (c : ACalls ToPool.asks p 0) (u : Unmoved 0 α p) (e : K.off = o) (h : ∀ a K', K'.off = o → Safe P ((k a).run K')) (h' : ∀ K', K'.off = o → P (none, K')) :
    Safe P ((p >>= k).run K) := by
  rw [act_run_bind]
  refine Safe.bind ?_ (Safe.of (c K) (u rfl K))
  rintro ⟨_ | a, K'⟩ w; exacts [h' K' (w.trans e), h a K' (w.trans e)]
theorem leaves_both {P P' : α → Prop} : ∀ {p : Prog Q R α}, Leaves P p → Leaves P' p → Leaves (fun a => P a ∧ P' a) p
  | .ret _, h, h' => ⟨h, h'⟩ | .draw _ _, h, h' => fun b => leaves_both (h b) (h' b) | .ask _ _, h, h' => fun b => leaves_both (h b) (h' b)
theorem reveal_safe (hN : G.N ≤ 128) (A : Mat) (τ t) (m : Mem G) (n k a ct) (K : Kept G) (c : Counted' m K) (nb : ¬ m.Bound ct k.i) :
    Safe (fun r => ∀ m', m.revealed <:+ m'.revealed → (r.1.isSome → m'.Bound ct k.i) → Counted' m' r.2) (((sim A (leaking A τ t)).reveal m n k a ct).run K) := by
  let W := Over G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair)
  have H := graded_unmoved (G := G) (R := W)
  have u {α} (p : Prog _ W α) : Unmoved (G := G) 0 α (up p) := fun _ K => leaves_map' p fun _ => rfl
  have same {K' : Kept G} (e : K'.off = K.off) : Counted' m K' := fun ct D => e ▸ c ct D
  have no (K' : Kept G) (e : K'.off = K.off) : ∀ m', m.revealed <:+ m'.revealed → ((none : Option Seed).isSome → m'.Bound ct k.i) → Counted' m' K' :=
    fun _ h _ => (same e).mono h
  refine .act (.sample _) (u _) rfl (fun sd K₁ e₁ => .act (ToPool.spins_none _) (H.map (u _) _) e₁ (fun g K₂ e₂ => ?_) no) no
  dsimp only
  split_ifs
  · refine .act (.test _) (H.need _ _) e₂ (fun _ K₃ e₃ => .act .get (fun _ _ => rfl) e₃ (fun _ K₄ e₄ => .act (.need _) (H.need _ _) e₄ (fun p K₅ e₅ =>
      .act (ToPool.each_none fun _ => .ite _ (.up (ToPool.own_none _)) (ToPool.front .get fun _ => .pure _))
        (H.each (k := 0) fun _ => Graded.ite _ (u _) (H.front (fun _ _ => rfl) fun _ => H.pure _)) e₅ (fun _ K₆ e₆ => .act (.sample _) (u _) e₆ (fun out K₇ e₇ =>
      .act .get (fun _ _ => rfl) e₇ (fun _ K₈ e₈ => .act (.up (ToPool.hash_none _ _)) (u _) e₈ (fun o K₉ e₉ => ?_) no) no) no) no) no) no) no
    rw [act_run_bind, act_act_run, bind_map_left]
    refine Safe.bind (P := fun r => Counted' m r.2) (fun r hr => ?_) ?_
    · rcases r with ⟨_ | x, K'⟩ <;> exact fun _ h _ => Counted'.mono (K := _) hr h
    · dsimp only [leaking]
      split_ifs
      · have := (same e₉).lt nb #k.D
        have s : Leak.Small ⟨#k.D, K₉.off (ct, #k.D) + 1, G.clip (sampleInBall o)⟩ := ⟨(card_le_univ _).trans (by simpa using hN), by simp only; omega, clip_small o⟩
        exact ⟨by simp [s], fun _ => (same e₉).reset rfl⟩
      · exact fun _ _ => (same e₉).reset rfl
  · exact fun _ _ m' h y => (same e₂).early h nb (y rfl) rfl
theorem step_safe (hN : G.N ≤ 128) (A : Mat) (τ t rho) (x : Call G) (m : Mem G) (K : Kept G) (c : Counted' m K) :
    Safe (fun r => Counted' r.2.1 r.2.2) ((_root_.Flurry.step (_root_.Flurry.guard (sim A (leaking A τ t))) rho A x).run (m, K)) := by
  rw [step_run]
  have P₁ := (ToPool.ask_parts (A := A) (τ₀ := τ) (t := t) m).guard (graded_calls _)
  have P₂ := (unmoved_parts A τ t m).guard graded_unmoved
  have ref : (m.refused x).revealed = m.revealed := by cases x <;> first | rfl | (simp only [Mem.refused]; split_ifs <;> rfl)
  refine Law.spends_map.2 (Law.Spends.imp (P := fun (r : Option (x.Value × Mem G) × Kept G) _ => ∀ m', r.1.elim (m.revealed = m'.revealed) (·.2 = m') → Counted' m' r.2) ?_
    fun r _ h => h _ (by cases r.1 <;> simp [ref]))
  change Safe _ _
  by_cases hx : x.isReveal
  · obtain _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨κ, n, salt, S, L, sum, msg⟩ | _ | _ | _ | _ := x <;> try cases hx
    have no (K' : Kept G) (e : K'.off = K.off) : ∀ m' : Mem G, m.revealed = m'.revealed → Counted' m' K' :=
      fun _ h => Counted'.mono (m := m) (fun ct D => e ▸ c ct D) (h ▸ List.suffix_rfl)
    have H := graded_unmoved (G := G) (R := Over G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair))
    refine .act (.need _) (H.need _ _) rfl (fun k K₁ e₁ => .act (.need _) (H.need _ _) e₁ (fun d K₂ e₂ => .act (.need _) (H.need _ _) e₂ (fun a K₃ e₃ =>
      .act (.test _) (H.need _ _) e₃ (fun _ K₄ e₄ => .act ?_ ?_ e₄ (fun mu K₅ e₅ => ?_) no) no) no) no) no
    · rw [lift_muOf]; exact ToPool.front (P₁.f _).1 fun _ => ToPool.front (P₁.f _).1 fun _ => .pure _
    · rw [lift_muOf]; exact H.front (P₂.f _).1 fun _ => H.front (P₂.f _).1 fun _ => H.pure _
    · rw [act_run_bind]
      dsimp only [_root_.Flurry.guard]
      rw [act_run_bind, test_run, pure_bind]
      split_ifs with nb
      · exact no _ e₅
      · refine Safe.bind ?_ (reveal_safe hN A τ t m n k a _ K₅ (fun ct D => e₅ ▸ c ct D) nb)
        rintro ⟨_ | sd, K'⟩ h
        · exact fun m' e => h m' (e ▸ List.suffix_rfl) nofun
        · rintro _ rfl; exact h _ (List.suffix_cons _ _) fun _ => ⟨_, _, List.mem_cons_self⟩
  · have z : (⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ : Costs).step x = 0 := by cases x <;> simp_all [Costs.step, Call.isReveal]
    have keep : Leaves (fun r => ∀ y ∈ r.1, y.2.revealed = m.revealed) ((inner (_root_.Flurry.guard (sim A (leaking A τ t))) rho A m x).run K) := by
      have tail {α β} (p : Act (Kept G) (Over G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair)) α) (k : α → Act (Kept G) _ (β × Mem G))
          (h : ∀ a, ALeaves (fun _ => True) (k a) fun r _ => ∀ y ∈ r, y.2.revealed = m.revealed) :
          ALeaves (fun _ => True) (p >>= k) fun r _ => ∀ y ∈ r, y.2.revealed = m.revealed := (ALeaves.any p).bind h fun _ _ => nofun
      have fin {β} (y : β × Mem G) (h : y.2.revealed = m.revealed) : ALeaves (σ := Kept G) (R := Over G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair))
          (fun _ => True) (pure y) fun r _ => ∀ y ∈ r, y.2.revealed = m.revealed := .pure _ fun _ _ => by rintro _ ⟨⟩; exact h
      refine (?_ : ALeaves (fun _ => True) _ fun (r : Option (x.Value × Mem G)) _ => ∀ y ∈ r, y.2.revealed = m.revealed) K trivial
      cases x with
      | g x => rw [inner_h]; exact tail _ _ fun _ => fin _ rfl
      | h y => rw [inner_f]; exact tail _ _ fun _ => fin _ rfl
      | reveal => exact absurd rfl hx
      | finish κ sp sum =>
        refine tail _ _ fun k => ?_
        cases k.done; exacts [tail _ _ fun _ => tail _ _ fun _ => tail _ _ fun _ => fin _ rfl, fin _ rfl]
      | _ => repeat' first | exact fin _ rfl | refine tail _ _ fun _ => ?_
    refine Safe.of (z ▸ (graded_calls _).inner P₁ rho A x K) (leaves_mono (leaves_both keep (graded_unmoved.inner P₂ rho A x z K)) ?_)
    rintro ⟨_ | y, K'⟩ ⟨h, e⟩ m' u
    · exact Counted'.mono (m := m) (fun ct D => (show K'.off = K.off from e) ▸ c ct D) (u ▸ List.suffix_rfl)
    · obtain rfl : y.2 = m' := u
      exact Counted'.mono (m := m) (fun ct D => (show K'.off = K.off from e) ▸ c ct D) (h y rfl ▸ List.suffix_rfl)
theorem serve_safe {R' : (Bytes ⊕ Ask) ⊕ Own G → Type} {I : σ → Prop} {h : (x : Q) → σ → Prog _ R' (R x × σ)} (e : ∀ x s, I s → Safe (fun r => I r.2) (h x s)) :
    ∀ (p : Prog Q R α) s, I s → Safe (fun _ => True) (p.serve h s)
  | .ret _, _, _ => trivial | .draw _ k, s, u => fun b _ => serve_safe e (k b) s u
  | .ask x k, s, u => Safe.bind (fun r v => serve_safe e (k r.1) r.2 v) (e x s u)
theorem simLaws [h : Fine F] : SimLaws F := by
  refine ⟨fun f Z V A core e rho x s => redraw_step (fun x s => redraw_readG x s) (fun y s => redraw_readH e y s) rho A x s,
    fun E 𝒜 qS qD v τ hs A t => ⟨ToPool.ask_calls 𝒜 v fun rho A => (hs rho A).2.2, ToPool.aside_calls fun rho _ => ?_⟩⟩
  show Law.Calls wild ((𝒜 rho A).serve _ _ >>= _) 0
  refine Law.calls_iff.2 (Safe.bind (P' := fun _ => True) (fun r _ => Safe.of ?_ (leaves_true' _))
    (serve_safe (I := fun s : Mem F.G × Kept F.G => Counted' s.1 s.2) (fun x s u => step_safe h.out.2.2.1 A τ t rho x s.1 s.2 u) _ _ fun _ _ => Nat.zero_le _))
  exact calls_add (a := 7 * 0) (b := 0) (reading_calls (c := sim A (leaking A τ t)) ToPool.hash_none A _ rho r.1 r.2.2) fun _ => trivial

/-! ## The sampler -/
abbrev bell (n : ℕ × ℕ) : PMF Pair := gauss₂ (64 / 5 * √n.1) (64 / 5 * √n.2)
def InRange (n : ℕ × ℕ) : Prop := 10 ≤ n.1 ∧ n.1 ≤ 2 ^ 30 ∧ 10 ≤ n.2 ∧ n.2 ≤ 2 ^ 30
def drawer : Sampler := fun β χ => if h : ∃ n, InRange n ∧ β = Pair ∧ HEq χ (bell n) then
  cast (congrArg PMF h.choose_spec.2.1.symm) (Leak.gaussPair h.choose.1 h.choose.2) else χ
theorem width_pos {n : ℕ} (h : 10 ≤ n) : (64 / 5 * √n : ℝ) ≠ 0 := (mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n)))).ne'
theorem ratio {k : ℕ} (s : ℝ) (hs : s ≠ 0) (j : Fin k) : ∏ i : Fin k, gauss s 0 ((Pi.single j 1 : Fin k → ℤ) i) =
    ENNReal.ofReal (Gauss.rho s 1) * ∏ i : Fin k, gauss s 0 ((0 : Fin k → ℤ) i) := by
  rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ (fun i => gauss s 0 ((0 : Fin k → ℤ) i)) (mem_univ j), ← mul_assoc,
    Finset.prod_congr rfl fun i hi => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hi), ← Pi.zero_apply (i := i) (M := fun _ => ℤ)]]
  congr 1
  rw [Pi.single_eq_same, Pi.zero_apply, Gauss.gauss_apply hs, Gauss.gauss_apply hs, ← ENNReal.ofReal_mul (Gauss.rho_pos _ _).le]
  simp [Gauss.rho, div_eq_mul_inv]
theorem rho_inj {n n' : ℕ} (h : 10 ≤ n) (h' : 10 ≤ n') (e : ENNReal.ofReal (Gauss.rho (64 / 5 * √n) 1) = ENNReal.ofReal (Gauss.rho (64 / 5 * √n') 1)) : n = n' := by
  have := Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Gauss.rho_pos _ _).le (Gauss.rho_pos _ _).le).1 e)
  have a : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a' : (0 : ℝ) < n' := by exact_mod_cast (by omega : 0 < n')
  rw [mul_pow, mul_pow, Real.sq_sqrt a.le, Real.sq_sqrt a'.le] at this
  field_simp at this
  exact_mod_cast (by linarith : (n : ℝ) = n')
theorem bell_inj {n n' : ℕ × ℕ} (h : InRange n) (h' : InRange n') (e : bell n = bell n') : n = n' := by
  have z : bell n' 0 ≠ 0 := by
    rw [Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (width_pos h'.1) _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (width_pos h'.2.2.1) _ _).ne')
  have one (m : ℕ × ℕ) (u : InRange m) : bell m (Pi.single 0 1, 0) = ENNReal.ofReal (Gauss.rho (64 / 5 * √m.1) 1) * bell m 0 := by
    rw [Gauss.gauss₂_apply, Gauss.gauss₂_apply, ratio _ (width_pos u.1), mul_assoc]; rfl
  have two (m : ℕ × ℕ) (u : InRange m) : bell m (0, Pi.single 0 1) = ENNReal.ofReal (Gauss.rho (64 / 5 * √m.2) 1) * bell m 0 := by
    rw [Gauss.gauss₂_apply, Gauss.gauss₂_apply, ratio _ (width_pos u.2.2.1), mul_left_comm]; rfl
  have a := one n h; have b := two n h
  rw [e, one n' h'] at a; rw [e, two n' h'] at b
  exact Prod.ext (rho_inj h.1 h'.1 ((ENNReal.mul_left_inj z (PMF.apply_ne_top _ _)).1 a).symm)
    (rho_inj h.2.2.1 h'.2.2.1 ((ENNReal.mul_left_inj z (PMF.apply_ne_top _ _)).1 b).symm)
theorem drawer_bell {n : ℕ × ℕ} (h : InRange n) : drawer _ (bell n) = Leak.gaussPair n.1 n.2 := by
  have e : ∃ m, InRange m ∧ Pair = Pair ∧ HEq (bell n) (bell m) := ⟨n, h, rfl, .rfl⟩
  rw [drawer, dif_pos e, ← bell_inj h e.choose_spec.1 (eq_of_heq e.choose_spec.2.2)]; rfl
theorem drawer_finite [Finite β] (χ : PMF β) : drawer β χ = χ :=
  dif_neg fun ⟨_, _, e, _⟩ => by subst e; exact not_finite Pair
theorem drawer_near (h : Leak.GaussNear) : drawer.Near (1 / 2 ^ 512) := fun β χ => by
  by_cases e : ∃ n, InRange n ∧ β = Pair ∧ HEq χ (bell n)
  · obtain ⟨n, u, rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    rw [drawer_bell u]
    refine ⟨h n.1 n.2 u.1 u.2.1 u.2.2.1 u.2.2.2, fun x _ => (PMF.mem_support_iff _ _).2 ?_⟩
    rw [Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (width_pos u.1) _ _).ne') (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (width_pos u.2.2.1) _ _).ne')
  · rw [drawer, dif_neg e, statDist_self]; exact ⟨by positivity, subset_rfl⟩
end Cost.Flurry
