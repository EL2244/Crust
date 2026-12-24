import Rime.Proof.Bound.Fit
import Rime.Proof.Sessions.Eval
import Rime.Proof.Sessions.DrawBase
import Rime.Proof.Sessions.SplitBirth
import Rime.Turns.Proof.Gates.Top
/-! # Rime in turns: the game of turns is a caller of the real box -/
open Common Common.Hop
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open Rime.Masked (setting Wraps Session)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {α : Type}

section Tables
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}
theorem fixed_via (g : (z : Z) → V z) {r : (z : Z') → Prog Z V (V' z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) :
    fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _)
theorem fixed_off {c : Z → Bool} {g g' : (z : Z) → V z} (h : ∀ z, c z = false → g z = g' z) {p : Prog Z V α}
    (hp : Law.Calls c p 0) : fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_on fun b hb => ih b (hp b hb)
  | ask z k ih =>
    have e : c z = false := by have := hp.1; cases e : c z <;> simp_all
    rw [fixed, fixed, h z e]; exact ih _ (Law.calls_mono (hp.2 _) (Nat.sub_le ..))
end Tables

def asksTag {P : Type} : Ask (setting ρ W) P → Bool | .pair _ (.tag ..) => true | _ => false
section
open Rime.Masked Rime.Bound
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
theorem tagless_values (u s) : Law.Calls asksTag (values g a u s) 0 :=
  none_bind (none_call rfl) fun _ => none_bind (none_each fun _ => none_bind (none_call rfl) fun _ => none_map (none_call rfl)) fun _ =>
    none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun _ => trivial
theorem tagless_share (S v X k ch) : Law.Calls asksTag (share a S v X k ch) 0 := by
  unfold share
  refine none_bind (none_call rfl) fun _ => none_bind (none_call rfl) fun u => ?_
  generalize accept _ _ _ _ _ _ _ = b
  cases b
  · trivial
  · exact none_bind (none_call rfl) fun _ => none_bind (none_bind (none_each fun j => calls_ite (none_map (none_call rfl)) trivial)
      fun _ => trivial) fun _ => trivial
theorem tagless (room x l) : Law.Calls asksTag (Masked.step g a room x l) 0 := by
  have o : Law.Calls asksTag (offer (ρ := ρ) (W := W)) 0 := none_bind (calls_sample _) fun _ => none_call rfl
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (none_bind o fun _ => trivial) trivial
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (none_bind (tagless_values g a _ _) fun _ => calls_ite (none_bind o fun _ => trivial) trivial) trivial
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (tagless_values g a _ _) fun _ => calls_ite (none_bind (none_digest (fun _ => none_call rfl) _ _) fun _ =>
        none_bind (none_call rfl) fun _ => trivial) trivial) trivial
    · trivial
  | sign u sd =>
    rw [Masked.step]; split
    · exact calls_ite (none_bind (none_each fun _ => calls_ite (none_call rfl) trivial) fun _ => calls_ite
        (none_bind (none_each fun _ => none_steer (fun _ => none_call rfl) _ _ _ _ _) fun _ => calls_ite
          (none_bind (none_call rfl) fun _ => none_bind (tagless_values g a _ _) fun _ => none_bind
            (none_each fun _ => none_elim trivial fun _ => tagless_share a _ _ _ _ _) fun _ => trivial) trivial) trivial) trivial
    · trivial
end

variable {form : Form} {q : Bool}
abbrev High (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (q : Bool) := Dealt.Ora (Tq ρ W T form q)
abbrev Big (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (q : Bool) : High ρ W T form q ⊕ Both ρ W T → Type := Two Dealt.Ora.Ans Both.Ans
/-- The cell of the key of p for i. -/
def keyCell (p i : Fin ρ.n) (ap : Dig) : High ρ W T form q := .pair (min p i) (max p i) (.tag (4 + number (G := setting ρ W) p) ap)
def seat : Both ρ W T → High ρ W T form q ⊕ Both ρ W T
  | .inl (.s x) => .inl (.s (.base x)) | .inl (.f y) => .inl (.f y) | .inl (.own i u) => .inl (.own i u)
  | .inl (.pair i j u) => if asksTag (P := Unit) (W := W) (.pair j u) then .inr (.inl (.pair i j u)) else .inl (.pair i j u)
  | .inr (.ap gid mu) => .inl (.s (.approval gid mu)) | .inr (.gate x) => .inl (.s (.gate x)) | .inr (.shade x) => .inr (.inr (.shade x))
  | .inr (.key p i ap) => .inl (keyCell p i ap)
def unseat : (z : Both ρ W T) → Big ρ W T form q (seat z) → z.Ans
  | .inl (.s _), v | .inl (.f _), v | .inl (.own ..), v | .inr (.ap ..), v | .inr (.gate _), v | .inr (.shade _), v => v
  | .inr (.key ..), v => B.take 32 (v : B 80)
  | .inl (.pair _ _ (.id ..)), v | .inl (.pair _ _ (.nonce _)), v | .inl (.pair _ _ (.mask ..)), v | .inl (.pair _ _ (.sd _)), v
  | .inl (.pair _ _ (.rnd _)), v | .inl (.pair _ _ (.coins _)), v | .inl (.pair _ _ (.piece _)), v | .inl (.pair _ _ (.seeds _)), v
  | .inl (.pair _ _ (.dither _)), v | .inl (.pair _ _ (.tag ..)), v => v
theorem keyCell_inj {p i p' i' : Fin ρ.n} {ap ap'} (h : keyCell (T := T) (W := W) (form := form) (q := q) p i ap = keyCell p' i' ap') :
    p = p' ∧ i = i' ∧ ap = ap' := by
  simp only [keyCell, Dealt.Ora.pair.injEq, Use.tag.injEq, number] at h
  obtain ⟨a, b, c, d⟩ := h
  have e : p = p' := Fin.ext (by omega)
  subst e
  refine ⟨rfl, ?_, d⟩
  rcases le_total p i with u | u <;> rcases le_total p i' with v | v <;> simp_all only [min_eq_left, max_eq_right, min_eq_right, max_eq_left]
theorem seat_inj : Injective (seat (ρ := ρ) (W := W) (T := T) (form := form) (q := q)) := by
  rintro ((x | y | ⟨i, u⟩ | ⟨i, j, u⟩) | (_ | _ | _ | ⟨p, i, ap⟩)) ((x' | y' | ⟨i', u'⟩ | ⟨i', j', u'⟩) | (_ | _ | _ | ⟨p', i', ap'⟩)) h <;>
    simp only [seat] at h <;> (try split_ifs at h) <;> try (first | (cases h; rfl) | (cases h; done))
  all_goals first
    | (obtain ⟨rfl, rfl, rfl⟩ := keyCell_inj (Sum.inl.inj h); rfl)
    | (simp only [keyCell, Sum.inl.injEq, Dealt.Ora.pair.injEq] at h; done)
    | (simp only [keyCell, Sum.inl.injEq, Dealt.Ora.pair.injEq] at h; obtain ⟨-, -, rfl⟩ := h; simp_all [asksTag])
theorem take_law : (unif (B 80)).map (B.take 32) = unif Key := by
  have e : (B.take 32 : B 80 → Key) = (· ∘ Fin.castLE (by decide : 32 ≤ 80)) := by
    funext x i; simp only [B.take, B.slice, comp]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp)
  rw [e]; exact Share.Draw.unif_restrict (Fin.castLE_injective _)
theorem unseat_law (z : Both ρ W T) : (laws (Dealt.Ora.law (T := Tq ρ W T form q)) (laws Dealt.Ora.law Side.law) (seat z)).map (unseat z) =
    laws (Dealt.Ora.law (T := Masked.signer ρ W)) Side.law z := by
  rcases z with (x | y | ⟨i, u⟩ | ⟨i, j, u⟩) | (_ | _ | _ | _)
  case inr.key => exact take_law
  case inl.pair => cases u <;> exact PMF.map_id _
  all_goals exact PMF.map_id _
instance boxCountable2 (u : Use) : Countable u.Ans := by cases u <;> infer_instance
instance boxCountable3 (x : Masked.Point ρ W) : Countable x.Ans := by cases x <;> infer_instance
instance boxCountable4 (x : Point ρ W T) : Countable x.Ans := by cases x <;> infer_instance
instance boxCountable5 (z : Low ρ W) : Countable z.Ans := by cases z <;> infer_instance
instance boxCountable6 (z : High ρ W T form q) : Countable z.Ans := by cases z <;> infer_instance
instance boxCountable7 (z : Both ρ W T) : Countable z.Ans := by cases z <;> infer_instance
instance boxCountable8 (z : High ρ W T form q ⊕ Both ρ W T) : Countable (Big ρ W T form q z) := by cases z <;> infer_instance

variable (t : (z : High ρ W T form q ⊕ Both ρ W T) → Big ρ W T form q z)
def highAt : (z : High ρ W T form q) → z.Ans := fun z => t (.inl z)
def bothAt : (z : Both ρ W T) → z.Ans := fun z => unseat z (t (seat z))
def sideOf : Gates.Table ρ W T := fun z => bothAt t (.inr z)
/-- The answers that a caller of the real box gets. -/
def boxAt : (c : Gates.Call ρ W T ⊕ Low ρ W) → Two Gates.Reply Dealt.Ora.Ans c
  | .inl c => (eval (sideOf t) (Gates.realHost c ())).1 | .inr z => bothAt t (.inl z)
variable (i : Fin ρ.n) (k : Fin ρ.n → Key)
theorem serves_noDraw {G : Setting} {S : Signer G} (i k x) : NoDraw (Dealt.serves (T := S) i k x) := by
  cases x <;> first | exact noDraw_call _ | (show NoDraw (ite _ _ _); split_ifs; exacts [noDraw_call _, trivial])
def askAt : (x : Ask (setting ρ W) (Point ρ W T)) → x.Reply Point.Ans := fun x => eval (highAt t) (Dealt.serves (T := Tq ρ W T form q) i k x)
variable {i k} {g : Group (setting ρ W)} {a : Share (setting ρ W)} {room : Room}
theorem rime_eq (x : Masked.Req ρ W) (s : Link ρ W T) :
    fixed (askAt t a.i k) (rime g a room x s) = fixed (boxAt t) (midRime g a k room x s) := by
  rw [rime, midRime, fixed_map, fixed_map, fixed_via _ (fun x => by cases x <;> exact noDraw_call _), fixed_via _ (r := low) fun _ => noDraw_call _,
    fixed_via _ (serves_noDraw _ _)]
  refine congrArg _ (fixed_off (fun y e => ?_) (tagless g a room x s.base))
  cases y with
  | pair j u =>
    simp only [lift, eval_call, askAt, Dealt.serves]
    split_ifs
    · cases u <;> first | rfl | cases e
    · rfl
  | _ => rfl
theorem key_honest {j p r : Fin ρ.n} (hj : j ∉ W.C) (ne : j ≠ i) (e : min i j = min p r ∧ max i j = max p r) (ap : Dig) :
    eval (askAt t i k) (key j p ap) = sideOf t (.key p r ap) := by
  simp only [key, eval_map, eval_call, askAt, Dealt.serves]
  rw [if_pos ⟨trivial, ne, hj⟩, e.1, e.2]; rfl
theorem key_corrupt {j p : Fin ρ.n} (hj : j ∈ W.C) (ap : Dig) : eval (askAt t i k) (key j p ap) = known W k j p ap := by
  simp only [key, eval_map, eval_call, askAt, Dealt.serves]
  rw [if_neg fun h => h.2.2 hj]; rfl
theorem noDraw_key (j p : Fin ρ.n) (ap : Dig) : NoDraw (key (T := T) (W := W) j p ap) := noDraw_map _ (noDraw_call _)
theorem noDraw_derived (S : Signers ρ T) (c : Session ρ W) : NoDraw (derived g a S c) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => by split_ifs; exacts [noDraw_key _ _ _, trivial]) fun _ => trivial
theorem needs_iff {x : Gate ρ W T} (h : x.i ∉ W.C) {p : Fin ρ.n} : p ∈ x.needs ↔ p ∈ x.S.1 \ x.Wk.1 ∧ p ≠ x.i ∧ p ∉ W.C := by
  simp only [Gate.needs, if_neg h, mem_sdiff, mem_erase]; tauto
theorem eval_derived (h : a.i ∉ W.C) (S : Signers ρ T) (c : Session ρ W) : eval (askAt t a.i k) (derived g a S c) =
    Gates.trueAt (sideOf t) (blank g a k S c (sideOf t (.ap g.gid c.mu))) := by
  simp only [derived, eval_bind, eval_each, eval_pure, Gates.trueAt, Gate.fill, blank]
  congr 1; funext p
  have m := needs_iff (x := ⟨g.gid, c.mu, c.ssid, a.i, S, c.S, fun p => if p.1 ∈ W.C then known W k p p (sideOf t (.ap g.gid c.mu)) else 0⟩) h (p := p.1)
  by_cases e : p.1 = a.i
  · rw [if_neg fun u => (mem_erase.1 u).1 e, if_neg fun u => (m.1 u).2.1 e, if_neg (e ▸ h)]; rfl
  · rw [if_pos (mem_erase.2 ⟨e, p.2⟩)]
    by_cases c : p.1 ∈ W.C
    · rw [if_neg fun u => (m.1 u).2.2 c, if_pos c]; exact key_corrupt t c _
    · rw [if_pos (m.2 ⟨p.2, e, c⟩)]; exact key_honest t c e ⟨min_comm .., max_comm ..⟩ _
theorem test_iff (x : Gate ρ W T) (z : ∀ p : ↥(x.S.1 \ x.Wk.1), p.1 ∈ x.needs → x.keys p = 0) (k ak : Fin ρ.n → Key) :
    (∀ p : ↥(x.S.1 \ x.Wk.1), ak p = (x.fill k).keys p) ↔
      ({ x with keys := (ak ·) } : Gate ρ W T).fill 0 = x ∧ ({ x with keys := (ak ·) } : Gate ρ W T).fill k = { x with keys := (ak ·) } := by
  rw [Gate.fill_eq]
  have e : ({ x with keys := (ak ·) } : Gate ρ W T).fill 0 = x ↔ ∀ p : ↥(x.S.1 \ x.Wk.1), (if p.1 ∈ x.needs then 0 else ak p) = x.keys p := by
    obtain ⟨a, b, c, d, e, f, g⟩ := x
    simp only [Gate.fill, Gate.mk.injEq, true_and, heq_eq_eq, funext_iff]; rfl
  rw [e, ← forall_and]
  refine forall_congr' fun p => ?_
  show ak p = (if p.1 ∈ x.needs then k p else x.keys p) ↔ _ ∧ (p.1 ∈ x.needs → k p = ak p)
  split_ifs with h
  · simp [h, z p h, eq_comm]
  · simp [h]
theorem pure_fst {Z Z' β : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z) (a : α) (b : β) :
    fixed g (pure a) = (fixed g' (pure (a, b))).map Prod.fst := (PMF.pure_map Prod.fst (a, b)).symm
theorem step_eq (h : a.i ∉ W.C) (x : Req ρ W T) (s : Link ρ W T) :
    fixed (askAt t a.i k) (step form g a room x s) = (fixed (boxAt t) (midStep form g a k room x s)).map Prod.fst := by
  have nf : ∀ y, NoDraw (fips (ρ := ρ) (W := W) (T := T) y) := fun _ => noDraw_call _
  have nl : ∀ y, NoDraw (lowF (ρ := ρ) (W := W) (T := T) y) := fun _ => noDraw_call _
  cases x with
  | offer => rw [step, midStep, fixed_map, PMF.map_comp, rime_eq]; exact (PMF.map_id _).symm
  | commit u salt =>
    rw [step, midStep]; split_ifs
    · exact pure_fst _ _ _ _
    · rw [fixed_map, fixed_map, PMF.map_comp, rime_eq]; rfl
  | approve Wk ctx M =>
    rw [step, midStep]; split_ifs with c
    swap; · exact pure_fst _ _ _ _
    rw [fixed_eval, fixed_eval, PMF.pure_map]
    · simp only [eval_bind, eval_pure, eval_each]
      congr 3; funext j
      split_ifs with m e
      · exact key_corrupt t e _
      · exact key_honest t e (fun u : j = a.i => c.1 (u ▸ m)) ⟨rfl, rfl⟩ _
      · rfl
    · exact noDraw_bind (noDraw_map _ (nl _)) fun _ => noDraw_bind (Share.noDraw_digest nl _ _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
        noDraw_bind (noDraw_each fun _ => by split_ifs; exacts [trivial, noDraw_call _, trivial]) fun _ => trivial
    · exact noDraw_bind (Share.noDraw_digest nf _ _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
        noDraw_bind (noDraw_each fun _ => by split_ifs; exacts [noDraw_key _ _ _, trivial]) fun _ => trivial
  | reveal u S Wk cms sum ctx M =>
    rw [step, midStep]
    by_cases c : Wk.1 ⊆ S.1
    swap; · rw [if_neg c, if_neg c]; exact pure_fst _ _ _ _
    rw [if_pos c, if_pos c, fixed_bind, fixed_bind, rime_eq, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    split
    · next sd _ c e₁ e₂ =>
      simp only [e₁, e₂]
      cases form
      · simp only [if_true]
        rw [fixed_eval, fixed_eval, PMF.pure_map]
        · simp only [eval_bind, eval_pure]
          rw [eval_derived t h]
          congr 4
          show _ = (eval (sideOf t) ((·, ()) <$> (Gates.true_ _ >>= fun x => call (Side.gate x)))).1
          rw [eval_map, eval_bind, Gates.eval_true]; rfl
        · exact noDraw_bind (noDraw_map _ (nl _)) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
        · exact noDraw_bind (noDraw_bind (noDraw_derived _ _) fun _ => noDraw_call _) fun _ => trivial
      · simp only [reduceCtorEq, if_false]; exact pure_fst _ (boxAt t) _ _
    · next n =>
      split
      · next e₁ e₂ => exact (n _ _ _ e₁ e₂).elim
      · exact pure_fst _ _ _ _
  | sign u sd ak =>
    unfold step midStep
    dsimp only
    rw [fixed_map, PMF.map_comp]
    refine Eq.trans ?_ (PMF.map_id _).symm
    obtain ⟨⟨o, other⟩, used, S⟩ := s
    cases form
    · exact rime_eq t _ _
    rcases other with _ | ⟨h', _ | c⟩
    · exact rime_eq t _ _
    · exact rime_eq t _ _
    rcases S with _ | S
    · exact rime_eq t _ _
    · dsimp only
      split_ifs
      swap; · rfl
      rw [fixed_bind, fixed_eval _ (noDraw_derived _ _), PMF.pure_bind, eval_derived t h]
      have test (y : Gate ρ W T) : boxAt t (.inl (.look (.test y))) = true ↔ Gates.trueAt (sideOf t) y = y := by
        show (eval (sideOf t) ((·, ()) <$> ((fun x' => decide (x' = y)) <$> Gates.true_ y))).1 = true ↔ _
        rw [eval_map, eval_map, Gates.eval_true, decide_eq_true_eq]
      show _ = fixed (boxAt t) (if _ ∧ boxAt t (.inl (.look (.test _))) = true then _ else _)
      simp only [test]
      have z := test_iff (blank g a k S c (sideOf t (.ap g.gid c.mu))) (fun p hp => if_neg ((needs_iff h).1 hp).2.2)
        (fun p => sideOf t (.key p a.i (sideOf t (.ap g.gid c.mu)))) ak
      split_ifs with b b' b'
      · exact rime_eq t _ _
      · exact (b' (z.1 b)).elim
      · exact (b (z.2 b')).elim
      · rfl
def Fair (s : Dealt.State (Tq ρ W T form q)) : Prop := ∀ i, (s.shares i).isSome → i ∉ W.C
theorem fair_answer (C' : PieceSet (setting ρ W)) (x) {s : Dealt.State (Tq ρ W T form q)} (h : Fair s) :
    Leaves (fun r => Fair r.2) (Dealt.answer C' x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => h
  | f x => exact leaves_map _ fun _ => h
  | tries => rw [Dealt.answer]; split_ifs; exacts [leaves_map _ fun _ => h, h]
  | deal img => show Fair (Prod.snd _); split <;> exact h
  | load i E k =>
    show Fair (Prod.snd _); split
    · by_cases a : Honest (G := setting ρ W) i ∧ s.shares i = none
      swap; · rw [if_neg a]; exact h
      rw [if_pos a]
      show Fair (Prod.snd (ite _ _ _))
      rw [apply_ite Prod.snd, apply_ite Fair]
      refine (ite_prop_iff_and ..).2 ⟨fun _ j hj => ?_, fun _ => h⟩
      by_cases e : j = i
      · exact e ▸ a.1
      · exact h j (by simpa only [update_of_ne e] using hj)
    · exact h
  | name gid vs => show Fair _; split <;> [(split_ifs <;> exact h); exact h]
  | request i l free x => rw [Dealt.answer]; split; exacts [leaves_map _ fun _ => h, h]
variable (t : (z : High ρ W T form true ⊕ Both ρ W T) → Big ρ W T form true z) (C' : PieceSet (setting ρ W))
theorem drawn_eq {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) (g' : (z : Z') → V' z) (ν : (z : Z) → PMF (V z))
    {p : Prog Z V α} (h : Law.Calls (fun _ => true) p 0) : fixed g p = fixed g' (p.via fun z => sample (ν z)) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact bind_congr_on fun b hb => ih b (h b hb)
  | ask z k ih => exact absurd h.1 (by simp)
theorem host_eq (x) (s : Mid ρ W T form) (h : Fair s.1) :
    fixed (highAt t) (Dealt.answer C' x s.1) = (fixed (boxAt t) (midHost form C' x s)).map fun r => (r.1, r.2.1) := by
  obtain ⟨s, pts⟩ := s
  have plain (x) (e : midHost form C' x (s, pts) = (fun r => (r.1, r.2, pts)) <$> (Dealt.answer C' x s).via fun z => sample z.law)
      (c : Law.Calls (fun _ => true) (Dealt.answer C' x s) 0) :
      fixed (highAt t) (Dealt.answer C' x s) = (fixed (boxAt t) (midHost form C' x (s, pts))).map fun r => (r.1, r.2.1) := by
    rw [e, fixed_map, PMF.map_comp, ← drawn_eq (highAt t) _ _ c]; exact (PMF.map_id _).symm
  rcases x with (_ | _ | _) | y | _ | img | ⟨i, E, k⟩ | ⟨gid, vs⟩ | ⟨i, l, free, x⟩
  · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
  · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
  · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
  · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
  · exact plain _ rfl (calls_ite (Law.calls_map.2 (calls_sample _)) trivial)
  · exact plain _ rfl trivial
  · exact plain _ rfl trivial
  · exact plain _ rfl trivial
  · rw [Dealt.answer, midHost]
    rcases hg : s.group with _ | g
    · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
    rcases hs : s.shares i with _ | ⟨E, k⟩
    · exact (PMF.pure_map (fun r : _ × Mid ρ W T form => (r.1, r.2.1)) (_, s, pts)).symm
    dsimp only
    rw [fixed_map, fixed_map, fixed_via _ (serves_noDraw _ _), PMF.map_comp]
    refine (congrArg _ (step_eq t (a := ⟨i, s.ks i, E⟩) (h i (by simp [hs])) x _)).trans ?_
    rw [PMF.map_comp]; rfl
theorem verdict_routed {G : Setting} (S : Signer G) {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c k l ctx M a b) :
    verdict S c hash k l ctx M a b = (verdict S c call k l ctx M a b : P Bool).via hash := by
  have point (msg y) : pointOf hash k msg y = (pointOf call k msg y : P _).via hash := by
    unfold pointOf
    cases Strong.sigDecode y <;> simp [verify, recompute, digest]
  simp only [verdict, point, Hop.via_bind, Hop.via_pure]
theorem midLast_via {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (o s) :
    midLast (ρ := ρ) (W := W) (T := T) form hash o s = (midLast form call o s : P Bool).via hash := by
  unfold midLast; split_ifs; · rfl
  cases s.1.group; · rfl
  rw [Option.elim_some, Option.elim_some, verdict_routed]
theorem under_real (p : M ρ W T α) : fixed (bothAt t) (p.serve (Hop.under Dealt.Ora.Ans Gates.realHost) ()) = (fixed (boxAt t) p).map (·, ()) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, ()) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    rcases c with c | z
    · have n : NoDraw (Gates.realHost c ()) := by
        rcases c with (_ | _ | x) | (_ | _ | x) | (_ | _ | x) <;> first | exact noDraw_map _ (noDraw_call _) | skip
        · exact noDraw_map _ (noDraw_bind (Gates.noDraw_true x) fun _ => noDraw_call _)
        all_goals exact noDraw_map _ (noDraw_map _ (Gates.noDraw_true x))
      refine (fixed_bind _ (second (Gates.realHost c ())) _).trans ?_
      rw [second, fixed_via _ fun _ => noDraw_call _, fixed_eval _ n, PMF.pure_bind]
      exact ih _
    · exact ih _
def lastReal (o : Dealt.Output) (s : Mid ρ W T form × Unit) : Prog (Both ρ W T) Both.Ans Bool :=
  (midLast form lowF o s.1).serve (Hop.under Dealt.Ora.Ans Gates.realHost) s.2 >>= fun r => second (pure (r.1 && decide True))
def hostReal (x : Dealt.Call (Tq ρ W T form true)) (s : Mid ρ W T form × Unit) : Prog (Both ρ W T) Both.Ans (x.Reply × Mid ρ W T form × Unit) :=
  Law.nest (midHost form C') (Hop.under Dealt.Ora.Ans Gates.realHost) x s
def lastHigh (o : Dealt.Output) (s : Dealt.State (Tq ρ W T form true)) : Prog (High ρ W T form true) Dealt.Ora.Ans Bool :=
  midLast form (fun y => call (Dealt.Ora.f y)) o (s, [])
theorem last_eq (o) (s : Mid ρ W T form) : fixed (highAt t) (lastHigh o s.1) = fixed (bothAt t) (lastReal o (s, ())) := by
  rw [lastReal, lastHigh, fixed_bind, under_real, PMF.bind_map, midLast_via, midLast_via lowF, fixed_via _ fun _ => noDraw_call _,
    fixed_via _ (r := lowF) fun _ => noDraw_call _]
  simp only [comp_def, decide_true, Bool.and_true]
  exact (PMF.bind_pure _).symm
theorem run_le (p : Prog (Dealt.Call (Tq ρ W T form true)) Dealt.Call.Reply Dealt.Output) (s : Mid ρ W T form) (h : Fair s.1) :
    fixed (highAt t) (p.serve (Dealt.answer C') s.1 >>= fun r => lastHigh r.1 r.2) true ≤
      fixed (bothAt t) (p.serve (hostReal C') (s, ()) >>= fun r => lastReal r.1 r.2) true := by
  rw [fixed_run, fixed_run]
  refine val_le_rel (fun s (u : Mid ρ W T form × Unit) => u.1.1 = s ∧ Fair s) (fun o s u r => le_of_eq ?_) (fun x s u F F' r le => ?_) _ _ _ ⟨rfl, h⟩
  · obtain ⟨u, ⟨⟩⟩ := u
    obtain ⟨rfl, -⟩ := r
    exact congrArg (· true) (last_eq t o u)
  · obtain ⟨u, ⟨⟩⟩ := u
    obtain ⟨rfl, h⟩ := r
    have l := Share.leaves_support (highAt t) (fair_answer C' x h)
    rw [host_eq t C' x u h] at l ⊢
    show _ ≤ avg (fixed (bothAt t) (_ <$> (midHost form C' x u).serve _ ())) F'
    rw [fixed_map, under_real, avg_map, avg_map, avg_map]
    exact avg_le_avg fun r hr => le _ _ _ ⟨rfl, l _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)⟩
theorem first_eq {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    (fun r => (r.1.1, r.1.2, r.2)) <$> (midFirst (ρ := ρ) (W := W) (T := T) form).serve h s = (fun r => (r.1, r.2, s)) <$> midFirst form := by
  simp only [midFirst, serve_seq, serve_sample, serve_pure, _root_.map_bind, map_pure, _root_.bind_map_left]
theorem boxed : Boxed := fun ρ W T form C' _ _ B => by
  let ν := laws (Dealt.Ora.law (T := Tq ρ W T form true)) (laws (Dealt.Ora.law (T := Masked.signer ρ W)) (Side.law (ρ := ρ) (W := W) (T := T)))
  have e : (dealtGame (Tq ρ W T form true) .released C').chance B = (Game.on Dealt.Ora.law
    ((fun r => (r.1, r.2.1)) <$> midFirst (ρ := ρ) (W := W) (T := T) form) (Dealt.answer C') lastHigh).chance B := rfl
  have e' : Gates.real.chance ((toBox form C').run B) = (Game.on (V := Both.Ans) (laws Dealt.Ora.law Side.law)
    ((fun r => (r.1, r.2, ())) <$> midFirst (ρ := ρ) (W := W) (T := T) form) (hostReal C') lastReal).chance B :=
    by
    rw [Gates.real, Hop.box, comp_on]
    congr 2
    funext a s; unfold lastReal toBox; simp only [decide_true]
  rw [e, e', chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← Hop.tables.1 _ _ _ _ _ Dealt.Ora.law ν Sum.inl (fun _ v => v) _ Sum.inl_injective fun _ => PMF.map_id _,
    ← Hop.tables.1 _ _ _ _ _ _ ν seat unseat _ seat_inj unseat_law, ← avg_true, ← avg_true]
  refine averaged _ _ _ _ ν _ _ indB indB fun t => ?_
  change avg _ indB ≤ avg _ indB
  rw [avg_true, avg_true, fixed_via t (r := fun z => (fun v => v) <$> call (Sum.inl z)) fun _ => noDraw_map _ (noDraw_call _),
    fixed_via t (r := fun z => unseat z <$> call (seat z)) fun _ => noDraw_map _ (noDraw_call _)]
  change fixed (highAt t) _ true ≤ fixed (bothAt t) _ true
  simp only [play, midFirst, LawfulMonad.bind_assoc, _root_.map_bind, map_pure, pure_bind]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun rho _ => ?_) (bind_true ..).symm)
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun A _ => ?_) (bind_true ..).symm)
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun ks _ => ?_) (bind_true ..).symm)
  exact run_le t C' _ (_, []) fun _ h => by cases h
end Rime.Turns
