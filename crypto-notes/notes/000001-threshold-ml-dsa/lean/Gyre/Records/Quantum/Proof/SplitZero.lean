import Gyre.Records.Quantum.Proof.SplitGuess
import Gyre.Records.Quantum.Proof.SplitReal
import Gyre.Records.Quantum.Proof.SplitSeeds
import Gyre.Records.Quantum.Proof.SplitMark
import Gyre.Records.Quantum.Proof.FollowBase
import Gyre.Records.Quantum.Proof.Lazy
/-! # Splits: on fixed tables the real parties are those of game 0 until a clash, a hit or a touch

The real parties carry the mark. Where it is set, the shares that game 0 has noted disagree. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open Gyre.Engine (leaves_mono leaves_bind_all leaves_via)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

section General
variable {Q σ τ : Type} {R : Q → Type}
theorem coupled_right {R : α → β → Prop} {S : β → Prop} {l : PMF α} {l' : PMF β} (h : Coupled R 1 0 l l') (hS : ∀ b ∈ l'.support, S b) :
    Coupled (fun a b => R a b ∧ S b) 1 0 l l' := fun F F' h1 hF => by
  have := h F (fun b => if S b then F' b else 1) h1 fun a b r => by split; exacts [hF a b ⟨r, ‹_›⟩, h1 a]
  rwa [mean_congr _ fun b hb => if_pos (hS b hb)] at this
/-- Two hosts that stay related until the first is bad or the second has won. -/
theorem coupled_either {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop} {Won : τ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (stays' : ∀ x t, Won t → ∀ r ∈ (h' x t).support, Won r.2)
    (hh : ∀ x s t, Inv s t → ¬ Bad s → ¬ Won t → Coupled (fun r r' => (Bad r.2 ∨ Won r'.2) ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => (Bad r.2 ∨ Won r'.2) ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have out (c c' : Prog Q R α) (s t) (hb : Bad s ∨ Won t) :
      Coupled (fun r r' => (Bad r.2 ∨ Won r'.2) ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c' t) := fun F F' _ hF => by
    rw [one_mul, add_zero]
    exact mean_le _ fun a ha => le_mean _ fun b hb' => hF a b (.inl (hb.imp (fun k => lawWith_inv (Inv := Bad) stays c k a ha)
      fun k => lawWith_inv (Inv := Won) stays' c' k b hb'))
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    by_cases hb : Bad s ∨ Won t
    · exact out _ _ _ _ hb
    simpa [lawWith] using (hh x s t hs (fun a => hb (.inl a)) fun a => hb (.inr a)).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact out _ _ _ _ e
        · have := ih r.1 e2; rwa [e1] at this ⊢
theorem cp_leaves {γ δ : Type} {P : γ → δ → Prop} {S : α → Prop} {c : Shut α} (hc : Leaves S c) {f : α → Shut γ} {f' : α → Shut δ}
    (hf : ∀ a, S a → Cp P (f a) (f' a)) : Cp P (c >>= f) (c >>= f') :=
  Cp.bind (P := fun a b => a = b ∧ S b) (coupled_right (Coupled.refl _) (fixed_leaves' _ (leaves_via _ hc))) fun _ _ e => e.1 ▸ hf _ (e.1 ▸ e.2)
end General

variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {m : Mem p π} {b : Book p.N π}
instance countableCell (x : Late.In (kinds p π) ⊕ Side p π) : Countable (Two Late.In.Out Side.Out x) := by
  rcases x with x | x | x | a
  exacts [by cases x <;> infer_instance, countableRead x, countableRead x, inferInstance]
abbrev No : Prop := (0 : Stage) = 3
theorem no_false : No = False := eq_false (by decide)
/-- The value that a reader gets who sees the private table at every drawn key. -/
def rdAll (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (x : In p π) : x.Out := evalT T (look z ν False True False .empty x)
def rowsOf (T : Table p π) (a : Site) : Row p := T (.inr (.inr (.inr a.address)))
def halves (T : Table p π) (z : Seeds p.N π) (b : Bool) (k : Key) (sid : Digest) (i l : ℕ) : Key :=
  if b then rdAll T z 0 (.half k sid i l) else rdAll T z 0 (.tagKey k sid i l)
theorem evalT_ite [Inhabited α] (c : Prop) [Decidable c] (a b : Tabs p π α) : evalT T (if c then a else b) = if c then evalT T a else evalT T b :=
  apply_ite _ _ _ _
theorem evalT_drawn [Inhabited α] (a) (f : _ → Tabs p π α) : evalT T (drawn a >>= f) = evalT T (f (T.keys a)) := rfl
theorem evalT_priv [Inhabited α] (x : In p π) (f : _ → Tabs p π α) : evalT T (priv x >>= f) = evalT T (f (T (.inr (.inr (.inl x))))) := rfl
theorem halves_eq {l : ℕ} (hl : l ≤ p.T) (sid i) : halves T z true (T.keys (sid, i) l) sid i l = T (.inr (.inr (.inl (.half (T.keys (sid, i) l) sid i l)))) ∧
    halves T z false (T.keys (sid, i) l) sid i l = T (.inr (.inr (.inl (.tagKey (T.keys (sid, i) l) sid i l)))) := by
  simp only [halves, rdAll, look, hl, if_false, true_or, and_self, if_true, evalT_drawn, Bool.false_eq_true]
  exact ⟨rfl, rfl⟩
theorem agree_of_miss {D : List Address} (hD : ∀ sid i, m.Dealt sid i ↔ (sid, i) ∈ D) {x : In p π} (h : ¬ Hits (rowsOf T) (halves T z) (D, x)) :
    rdAll T z ν x = rd T z ν No m x := by
  have row {sid : Digest} {i : ℕ} (hi : ¬ q ≤ i) : nth (rowsOf T (sid, i)) = T.keys (sid, i) := by rw [rowsOf, site_address hi]; rfl
  rw [no_false]
  cases x
  case kappa k sid i l | stream k sid i l | half k sid i l | tagKey k sid i l =>
    simp only [Hits, readEnds, judge, not_or] at h
    rw [row h.1] at h
    simp only [rdAll, rd, look, if_false, if_true, true_or, and_true, hD, evalT_ite, evalT_drawn]
    by_cases c : (sid, i) ∈ D
    · simp only [c, and_true]
    · simp only [c, and_false, if_false]
      split
      · rw [if_neg fun e => h.2.2 ⟨‹_›, c, e⟩]
      · rfl
  case tag k sid i l y =>
    simp only [Hits, readEnds, judge, not_or] at h
    rw [row h.1] at h
    simp only [rdAll, rd, look, if_false, if_true, true_or, and_true, hD, evalT_ite, evalT_drawn, evalT_priv]
    by_cases c : (sid, i) ∈ D
    · simp only [c, and_true]
    · simp only [c, and_false, if_false]
      split
      · exact (evalT_priv ..).trans (by rw [if_neg fun e => h.2.2 ⟨‹_›, c, Eq.trans e (halves_eq ‹_› ..).2.symm⟩])
      · rfl
  case pad k sid i l d b =>
    simp only [Hits, readEnds, judge, not_or] at h
    rw [row h.1, row h.2.1] at h
    simp only [rdAll, rd, look, if_false, if_true, true_or, and_true, hD]
    by_cases c : (sid, i) ∈ D ∧ (sid, l) ∈ D
    · simp only [c.1, c.2, and_true]
    · rw [dif_neg (c := _ ∧ _ ∧ (_ ∧ _) ∧ _) fun e => c ⟨e.2.2.1.2, e.2.2.2.2⟩]
      split
      · rename_i e
        rw [evalT_drawn, evalT_priv, evalT_drawn, evalT_priv, if_neg fun a => h.2.2 ⟨e.2.1, e.2.2.1, e.2.2.2, not_and_or.1 c, by
          rw [(halves_eq e.2.2.1 ..).1, (halves_eq e.2.2.2 ..).1]; exact a⟩]
      · rfl
  all_goals simp only [rdAll, rd, look, if_false, true_or, or_true]
theorem agree_of_dealt {A : Set Address} (hA : ∀ a ∈ A, m.Dealt a.1 a.2) {x : In p π} (h : odd (some A) (.inr x) = false) :
    rdAll T z ν x = rd T z ν No m x := by
  rw [no_false]
  cases x
  case kappa k sid i l | stream k sid i l =>
    have : m.Dealt sid i := hA (sid, i) (by simp only [odd] at h; simp at h; exact h.2.2)
    simp only [rdAll, rd, look, if_false, if_true, true_or, this]
  case half | tagKey | tag | pad => simp [odd] at h
  all_goals simp only [rdAll, rd, look, if_false, true_or, or_true]
/-- The ideal service and given values of reads, with the list of digests. -/
def hostR (T : Table p π) (z : Seeds p.N π) (r : (x : In p π) → x.Out) :
    (x : Service p.N π ⊕ In p π) → Book p.N π × Log p π → Prog Empty Nil (Two Service.Reply In.Out x × Book p.N π × Log p π)
  | .inl x, s => (fun y => (y.1, y.2, s.2)) <$> service p.C True True z x s.1
  | .inr x, s => pure (r x, s.1, match x with | .hash y => (y, T.hash y) :: s.2 | _ => s.2)
def entered (T : Table p π) (l : Log p π) : In p π → Log p π | .hash y => (y, T.hash y) :: l | _ => l
theorem hostR_read (r) (x : In p π) (s) : hostR T z r (.inr x) s = pure (r x, s.1, entered T s.2 x) := by cases x <;> rfl
theorem walk_eq (I) (c : Code p π α) (b l) : walk T z ν I m c b l = c.serve (hostR T z (rd T z ν I m)) (b, l) := by
  unfold walk; congr 1
theorem onT_spread {x : In p π} (h : isNonce (.inr x) = false) : onT T (spread' z (.inl x)) = pure (rdAll T z ν x) := by
  have : spread' z (.inl x) = look z ν False True False .empty x := by cases x <;> first | rfl | cases h
  rw [this]; exact onT_noDraw T (noDraw_look ..)
theorem hand_walk (c : Code p π α) (s) : onT T (c.serve (hand z (fun x => spread' z (.inl x)) fun n _ _ _ => pure (ν n)) s) =
    c.serve (hostR T z (rdAll T z ν)) s := by
  unfold onT
  rw [via_hand]; congr 1; funext x s
  rcases x with x | x
  · rfl
  · have (y : In p π) (hy : isNonce (.inr y) = false) := onT_spread (T := T) (z := z) (ν := ν) hy
    unfold onT at this
    cases x <;> first | rfl | (simp only [hand]; rw [this _ rfl]; rfl)
theorem calm_walk {A : Set Address} (hA : ∀ a ∈ A, m.Dealt a.1 a.2) {c : Code p π α} (h : c.Calls (odd (some A)) 0) (b l) :
    c.serve (hostR T z (rdAll T z ν)) (b, l) = walk T z ν No m c b l := by
  rw [walk_eq]
  generalize (b, l) = s
  induction c generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun a => ih a (h a) s)
  | ask x k ih =>
    have e : odd (some A) x = false := by simpa using h.1
    have : hostR T z (rdAll T z ν) x s = hostR T z (rd T z ν No m) x s := by
      rcases x with x | x
      exacts [rfl, by simp only [hostR, agree_of_dealt hA e]]
    show hostR T z _ x s >>= _ = hostR T z _ x s >>= _
    rw [this]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using h.2 r.1) r.2)
theorem traced_grows (c : Code p π α) (w) : Leaves (fun y => w ⊆ y.2) (traced c w) := by
  induction c generalizing w with
  | ret a => exact List.Subset.refl _
  | draw l k ih => exact fun b => ih b w
  | ask x k ih =>
    rcases x with x | x
    exacts [fun v => ih v w, fun v => leaves_mono (fun _ h => List.Subset.trans (List.subset_cons_self _ _) h) (ih v (x :: w))]
theorem traced_walk (r r' : (x : In p π) → x.Out) (c : Code p π α) (w s) :
    Cp (fun y y' => (∃ x ∈ y.1.2, r x ≠ r' x) ∨ y.1.1 = y'.1 ∧ y.2 = y'.2) ((traced c w).serve (hostR T z r) s) (c.serve (hostR T z r') s) := by
  induction c generalizing w s with
  | ret a => exact .pure (.inr ⟨rfl, rfl⟩)
  | draw l k ih => exact Cp.same (sample l) fun a => ih a w s
  | ask x k ih =>
    rcases x with x | x
    · exact Cp.same (hostR T z r (.inl x) s) fun y => ih y.1 w y.2
    · by_cases e : r x = r' x
      · show Cp _ (hostR T z r (.inr x) s >>= fun y => (traced (k y.1) (x :: w)).serve _ y.2) (hostR T z r' (.inr x) s >>= fun y => (k y.1).serve _ y.2)
        rw [hostR_read, hostR_read, e]
        exact ih (r' x) (x :: w) _
      · exact Cp.of_leaves _ (leaves_served (traced_grows (k (r x)) (x :: w)) _ _) fun y _ h => .inl ⟨x, h (.head _), e⟩
/-- The code gives `a` and changes neither the book nor the list. -/
def Mute (T : Table p π) (z : Seeds p.N π) (ν : ℕ → Digest) (m : Mem p π) (b : Book p.N π) (c : Code p π α) (a : α) : Prop :=
  ∀ l, walk T z ν No m c b l = pure (a, b, l)
theorem Mute.step {c : Code p π α} {a} (h : Mute T z ν m b c a) (f : α → Code p π β) (l) : walk T z ν No m (c >>= f) b l = walk T z ν No m (f a) b l := by
  have := h l
  unfold walk at this ⊢; rw [serve_seq, this, pure_bind]
theorem Mute.ask (x : In p π) (h : ∀ y, x ≠ .hash y := by simp) : Mute T z ν m b (ask x) (rd T z ν No m x) := fun l => by
  cases x <;> first | rfl | exact (h _ rfl).elim
theorem Mute.map {c : Code p π α} {a} (h : Mute T z ν m b c a) (f : α → β) : Mute T z ν m b (f <$> c) (f a) := fun l => h.step _ l
theorem Mute.ite {c : Code p π α} {a v} (h : Mute T z ν m b c a) (q : Prop) [Decidable q] :
    Mute T z ν m b (if q then c else pure v) (if q then a else v) := by split; exacts [h, fun _ => rfl]
theorem Mute.each {n} {f : Fin n → Code p π α} {a} (h : ∀ i, Mute T z ν m b (f i) (a i)) : Mute T z ν m b (each n f) a := by
  induction n with
  | zero => rw [Subsingleton.elim a Fin.elim0]; exact fun _ => rfl
  | succ n ih =>
    intro l
    rw [each_succ, (h 0).step, (ih fun i => h i.succ).step]
    exact congrArg (fun a : Fin (n + 1) → α => (Pure.pure (a, b, l) : Shut _)) (Fin.cons_self_tail a)
variable (enc : Use × Digest → Bytes)
theorem rest_eq (x : Proc p π) (M o sid links k l) : walk T z ν No m (dealRest enc x M o sid links k) b l = walk T z ν No m (do
    let s ← each p.N fun l => if (M l).isSome then spread (x.duty.rows M) <$> ask (.stream (k.1 l) sid (x.num x.party) (x.num l)) else pure 0
    let q : Rows p (Poly p) := fun t => through x.duty.who.com (listed M) x.party (s · t)
    let (w, d) ← parcels x sid M o links k fun l t => x.duty.who.com.at (q t) l - s l t
    let h : Head p := ⟨d, values x.duty.who.com (listed M) x.party (header (x.duty.rows M) q (← gamma sid (x.num x.party) d)).sigma⟩
    let σ ← signOn enc x.party .header (.head sid (x.num x.party) (h.lines x.duty.who.com))
    pure (({ head := some (h, w), sigs := fun _ => σ } : Sent p π), ({ x with
      batch := some ⟨sid, M, {y | (o y.1 y.2).isSome}⟩, out := k.1, coins := k.2, own := some (h, w)
      mine := fun t => x.duty.who.com.at (q t) x.party } : Proc p π))) b l := by
  have st := Mute.each (T := T) (z := z) (ν := ν) (m := m) (b := b) fun l =>
    ((Mute.ask (.stream (k.1 l) sid (x.num x.party) (x.num l))).map (spread (p := p) (x.duty.rows M))).ite (v := 0) (M l).isSome
  unfold dealRest parcels
  dsimp only
  rw [(Mute.each fun l => (Mute.ask (.kappa (k.1 l) sid (x.num x.party) (x.num l))).ite (M l).isSome).step, st.step, st.step, LawfulMonad.bind_assoc]
  generalize (fun l => if (M l).isSome then spread (p := p) (x.duty.rows M) (rd T z ν No m (.stream (k.1 l) sid (x.num x.party) (x.num l))) else 0) = s
  let W := parcelV T z ν No m x sid M o links k fun l t => x.duty.who.com.at (through x.duty.who.com (listed M) x.party (s · t)) l - s l t
  rw [(Mute.each (a := W) fun l => ?_).step, (Mute.each (a := W) fun l => ?_).step, bind_map_left]
  all_goals unfold W parcelV
  all_goals rcases hM : M l with _ | a
  all_goals try exact fun _ => rfl
  all_goals by_cases e : l = x.party
  all_goals simp only [e, Option.filter, ne_eq, not_true, not_false_eq_true, decide_false, decide_true, if_true, Bool.false_eq_true, if_false, Option.bind,
    Option.elim]
  all_goals try exact fun _ => rfl
  · cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else links l) with
    | none => exact fun _ => rfl
    | some e => exact fun l' => ((Mute.ask (.kappa (k.1 l) sid _ _)).step _ _).trans (((Mute.ask (.mask _ e.2 e.1 sid _ _ _)).map _).step _ _)
  · have : mended x M o k.2 l (links l) = if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else links l := by
      unfold mended; rw [hM]; cases o l x.party <;> rfl
    simp only [hM, this, Option.isSome_some, if_true]
    cases (if (o l x.party).isSome then some (π.wrap a.2 (k.2 l)) else links l) with
    | none => exact fun _ => rfl
    | some e => exact ((Mute.ask (.mask _ e.2 e.1 sid _ _ _)).map _).map _
variable (T z) (ω : Late.Draws (kinds p π)) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
def Near₀ (u : Real p π × Trace p π) (v : Mem p π × Log p π) : Prop :=
  v.1.state = u.1.1.toState ∧ v.1.book = u.1.2.1 ∧ v.2 = u.1.2.2 ∧ ∀ sid i, v.1.Dealt sid i ↔ (sid, i) ∈ u.2.1
/-- A clash, or an honest read that has met a drawn key. -/
def Strays (u : Real p π × Trace p π) : Prop := Clash u.1.2.2 ∨ ∃ e ∈ u.2.2, Hits (rowsOf T) (halves T z) e
theorem hand_grows {X : Type} {Y : X → Type} (rd non) (c : Code p π α) (s) :
    Leaves (fun y => s.2 ⊆ y.2.2) (c.serve (hand (X := X) (Y := Y) z rd non) s) :=
  Gyre.Late.leaves_serve (I := fun t : Book p.N π × Log p π => s.2 ⊆ t.2) (fun x t h => by
    rcases x with x | x
    · exact leaves_bind_all _ fun _ => h
    · cases x <;> exact leaves_bind_all _ fun _ => by first | exact h | exact List.Subset.trans h (List.subset_cons_self _ _)) c (List.Subset.refl _)
theorem noted_only (m : Mem p π) (mv) : ∃ g, noted z Γ H E m mv = { m with gifts := g } := by
  unfold noted
  split
  · split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
variable [Inhabited π.kem.EK]
theorem open_log {X : Type} {Y : X → Type} (rd non key) (x) (u : Real p π × Trace p π) : Leaves (fun r => u.1.2.2 ⊆ r.2.1.2.2)
    (hostOpen (X := X) (Y := Y) z enc mat Γ H E rd non key x u) := by
  rcases x with x | mv
  · cases x <;> first | exact List.Subset.refl _ | exact leaves_bind_all _ fun _ => List.Subset.refl _
  rcases deal_cases mv u.1.1.toState with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  · simp only [hostOpen, moveG_deal _ _ _ _ _ _ _ _ _ hx]
    refine Gyre.Late.leaves_seq (hand_grows z rd non _ _) fun r hr => ?_
    cases r.1 with
    | none => exact hr
    | some y => exact leaves_bind_all _ fun _ => Gyre.Late.leaves_seq (hand_grows z rd non _ _) fun _ h => List.Subset.trans hr h
  · simp only [hostOpen, moveG_other _ _ _ _ _ _ _ _ _ hd]
    exact Gyre.Late.leaves_seq (hand_grows z rd non _ _) fun _ h => h
/-- The parties on the split tables, with the nonces `ν`. -/
def hostZ (ν : Fin p.procs → Digest) := hostOpen z enc mat Γ H E (fun x => spread' z (.inl x)) (fun n _ _ _ => pure (nth ν n))
  (keyFrom fun a => spread' z (.inr a))
theorem move_zero (he : Injective enc) (hω : Injective ω.2) (hz : Apart z) (mv) (u : Real p π × Trace p π) (v : Mem p π × Log p π) (h : Near₀ u v)
    (S : Sound T z (nth ω.2) No enc v.1 v.2) :
    Cp (fun r r' => Strays T z r.2 ∨ r.1 = r'.1 ∧ Near₀ r.2 r'.2 ∧ (r.2.1.1.mark → u.1.1.mark ∨ Split z v.1 v.2))
      (onT T (hostZ z enc mat Γ H E ω.2 (.inr mv) u)) (onT T (moveAt 0 z ω enc mat Γ H E mv v.1 v.2)) := by
  obtain ⟨⟨⟨s, mark⟩, b, lr⟩, D, R⟩ := u
  obtain ⟨m, l⟩ := v
  obtain ⟨rfl, rfl, rfl, hD⟩ : m.state = s ∧ m.book = b ∧ l = lr ∧ ∀ sid i, m.Dealt sid i ↔ (sid, i) ∈ D := h
  simp only [hostZ, hostOpen]
  rcases deal_cases mv m.state with ⟨n, M, a, o, x, rfl, hx⟩ | hd
  swap
  · obtain ⟨g, hg⟩ := noted_only z Γ H E m mv
    have : ∃ f : _ → List Address, moveAt 0 z ω enc mat Γ H E mv m l =
        (fun y => (y.1.1.1, { m with state := y.1.1.2, book := y.2, opened := f y, gifts := g }, y.1.2)) <$>
        inside z (nth ω.2) No { m with gifts := g } (logged (drive enc mat Γ H E z.public mv m.state) l) := by
      unfold moveAt
      split
      · rename_i hx; simp [Move.proc, hd _ _ _ _ rfl] at hx
      · rw [hg]; exact ⟨_, rfl⟩
    obtain ⟨f, this⟩ := this
    have w := w_mark S he hz mat Γ H E mv mark
    rw [hg, W, walk_eq] at w
    rw [this, moveG_other _ _ _ _ _ _ _ _ _ hd, onT_map, onT_map, hand_walk, onT_inside, walk_eq, Functor.map_map,
      ← driveM_drive enc mat Γ H E z.public mv ⟨m.state, mark⟩, serve_map, Functor.map_map]
    refine Cp.bind (coupled_right (traced_walk _ _ _ _ _) (fixed_leaves' _ (leaves_via _ w))) fun y y' e => .pure ?_
    rcases e with ⟨⟨x, hx, e⟩ | ⟨e₁, e₂⟩, k⟩
    · exact .inl (.inr ⟨(D, x), List.mem_append_left _ (List.mem_map_of_mem hx), by_contra fun c => e (agree_of_miss (m := { m with gifts := g }) hD c)⟩)
    · rw [← e₁, ← e₂] at k
      exact k.elim (fun k => .inl (.inl k)) fun k => .inr ⟨congrArg Prod.fst e₁, ⟨(congrArg (·.2.toState) e₁).symm, (congrArg Prod.fst e₂).symm,
        (congrArg Prod.snd e₂).symm, hD⟩, k⟩
  have F := S.procs n x hx
  rw [moveG_deal _ _ _ _ _ _ _ _ _ hx, onT_bind, hand_walk, calm_walk (m := m) (A := ∅) (by simp) (calm_check ..).1]
  simp only [moveAt, Move.proc, hx, dealAt]
  rw [onT_bind, onT_inside, bind_map_left]
  refine cp_leaves (w_checkList enc m.state.seeds x M a o l) ?_
  rintro ⟨_ | ⟨sid, links⟩, b, l₁⟩ ⟨-, af, ok⟩
  · exact .pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, hD⟩, .inl⟩)
  obtain ⟨⟨hb, hM, hm, -⟩, hs, -⟩ := ok _ rfl
  show Cp _ (onT T (keyFrom _ _ _ _ _ >>= _)) (onT T (keysAt _ _ _ >>= _))
  by_cases hu : (sid, x.num x.party) ∈ D
  · have hc : Clash l₁ := by
      by_contra hc
      have hc₀ : ¬ Clash l := fun a => hc (a.mono af.1.subset)
      obtain ⟨y, hy, ey⟩ := S.dealt_at.1 ((hD ..).2 hu)
      obtain ⟨b₀, hb₀, e⟩ := hy.batch
      obtain ⟨n', hn', F'⟩ := S.fine hy.1
      obtain ⟨e₁, e₂, -⟩ := Node.list.inj (same hc (af.1.subset (F'.listed b₀ hb₀).1)
        (by rw [show b₀.sid = sid from e, show sid = _ from hs]; exact af.2.1 _ (Set.mem_insert _ _)))
      have k := S.job_eq hc₀ hy.1 (List.mem_of_getElem? hx) e₁
      rw [k.who] at e₂
      have h₂ := (F'.listed b₀ hb₀).2.1
      rw [Reading.hellos_inj F.ok (k.who ▸ F'.within b₀ hb₀) hm e₂,
        F.num_inj (k.who ▸ F'.member) F.member ((congrFun k.num _).symm.trans ey), hM] at h₂
      cases apart_of hω n n' F.honest.2.1 F'.honest.2.1 (by rw [← F.honest.2.2, ← F'.honest.2.2]; exact (Prod.mk.inj (Option.some.inj h₂)).1)
      cases hx.symm.trans hn'; rw [hb] at hb₀; cases hb₀
    refine Cp.of_leaves _ (Q := fun r => Clash r.2.1.2.2) (leaves_via _ (leaves_bind_all _ fun k => ?_)) fun _ _ h => .inl (.inl h)
    exact Gyre.Late.leaves_seq (hand_grows z _ _ _ _) fun _ h => hc.mono h
  · have : keyFrom (fun a => spread' z (.inr a)) D x sid M = keysAt x sid M :=
      if_neg (not_or.2 ⟨hu, not_not.2 ⟨fun l h => F.num_le (hm l h), fun l l' h h' => F.num_inj (hm l h) (hm l' h')⟩⟩)
    rw [this, onT_bind, onT_bind]
    refine Cp.same _ fun k => ?_
    rw [onT_bind]
    refine Cp.right _ fun w => ?_
    rw [onT_bind, onT_inside, onT_map, hand_walk, calm_walk (A := {(sid, x.num x.party)}) ?_ (calm_rest ..).1, rest_eq enc, bind_map_left]
    · refine Cp.same _ fun y => .pure (.inr ⟨rfl, ⟨rfl, rfl, rfl, fun sid' i => ?_⟩, .inl⟩)
      simp only [Mem.Dealt, Mem.deals, List.mem_cons, exists_eq_or_imp, ← hD, eq_comm]
    · rintro _ rfl; exact ⟨_, .head _, rfl⟩
theorem zero_le_game (he : Injective enc) (hω : Injective ω.2) (hz : Apart z) (𝒜 : Adversary p π) (NG N : ℕ) :
    mean (fixed T ((𝒜 z.public).serve (hostZ z enc mat Γ H E ω.2) (.start, [], [])))
        (fun y => Common.ind (RealWins H E NG N y.1 y.2.1.1 ∧ ¬ Strays T z y.2)) ≤
      mean (fixed T ((𝒜 z.public).serve (host 0 z ω enc mat Γ H E) (.empty, []))) fun y => Common.ind (Wins 0 z H E NG N y.1 y.2) := by
  rw [fixed_serve, fixed_serve]
  have K (x v) := fixed_leaves' T (kept p π 0 z ω enc mat Γ H E T x v he hω hz)
  have c := coupled_either (h := fun x u => fixed T (hostZ z enc mat Γ H E ω.2 x u)) (h' := fun x v => fixed T (host 0 z ω enc mat Γ H E x v))
    (Inv := fun u v => (Near₀ u v ∧ (u.1.1.mark → Split z v.1 v.2)) ∧ Sound T z (nth ω.2) No enc v.1 v.2) (Bad := Strays T z) (Won := fun v => Touch z v.1.book ∧ ¬ Clash v.2)
    (fun x u hu r hr => ?_) (fun x v hv r hr => by rw [(K x v r hr).2.1 (.inr hv.1)]; exact hv)
    (fun x u v ⟨⟨hn, hk⟩, S⟩ hc hw => ?_) (𝒜 z.public) (s := (.start, [], [])) (t := (.empty, []))
    ⟨⟨⟨rfl, rfl, rfl, by simp [Mem.Dealt, Mem.empty]⟩, False.elim⟩, sound_empty T z _ _ enc⟩
  · have := c (fun y => Common.ind (RealWins H E NG N y.1 y.2.1.1 ∧ ¬ Strays T z y.2)) (fun y => Common.ind (Wins 0 z H E NG N y.1 y.2))
      (fun _ => ind_le_one _) fun r r' h => by
        rcases h with (h | h) | ⟨e, ⟨⟨e₁, -, e₂, -⟩, k⟩, -⟩
        · rw [ind_neg fun w => w.2 h]; exact zero_le
        · exact ind_mono fun _ => ⟨h.2, by rw [if_pos h.1]; decide⟩
        · refine ind_mono fun w => ⟨fun a => w.2 (.inl (e₂ ▸ a)), ?_⟩
          split
          · decide
          · rw [← e, e₁]; exact w.1.imp_right k
    simpa only [one_mul, add_zero] using this
  · refine hu.imp (fun h => h.mono (fixed_leaves' T (leaves_via _ (open_log z enc mat Γ H E _ _ _ x u)) r hr)) fun ⟨e, he, h⟩ => ⟨e, ?_, h⟩
    obtain ⟨w, a, -⟩ := fixed_leaves' T (leaves_via _ (open_adds z enc mat Γ H E _ _ _ x u)) r hr
    rw [a]; exact List.mem_append_right _ he
  · have hv : ¬ Clash v.2 := fun a => hc (.inl (hn.2.2.1 ▸ a))
    have ht : ¬ (Clash v.2 ∨ Touch z v.1.book) := fun a => a.elim hv fun a => hw ⟨a, hv⟩
    have out {u : Real p π × Trace p π} {v : Mem p π × Log p π} (hn : Near₀ u v) (h : Clash v.2 ∨ Touch z v.1.book) :
        Strays T z u ∨ Touch z v.1.book ∧ ¬ Clash v.2 :=
      (Classical.em (Clash v.2)).elim (fun a => .inl (.inl (hn.2.2.1 ▸ a))) fun a => .inr ⟨h.resolve_left a, a⟩
    refine (coupled_right (R := fun r r' => (Strays T z r.2 ∨ Touch z r'.2.1.book ∧ ¬ Clash r'.2.2) ∨ r.1 = r'.1 ∧ Near₀ r.2 r'.2 ∧
      (r.2.1.1.mark → Split z r'.2.1 r'.2.2)) ?_ fun r hr => (K x v r hr).2.2 S).mono ?_ le_rfl le_rfl
    · rw [fixed_onT, fixed_onT]
      rcases x with x | mv
      · cases e : isNonce (.inr x)
        · have a : hostZ z enc mat Γ H E ω.2 (.inl x) u = (·, u) <$> spread' z (.inl x) := by cases x <;> first | rfl | cases e
          have b : host 0 z ω enc mat Γ H E (.inl x) v = (·, v) <$> look z 0 False ((0 : Stage) = 0) No v.1 x := by cases x <;> first | rfl | cases e
          have c : look z 0 False ((0 : Stage) = 0) No v.1 x = spread' z (.inl x) := by
            rw [no_false, eq_self]
            cases x <;> first | (cases e; done) | simp only [look, spread', true_or, if_false]
          rw [a, b, c, onT_map, onT_map]
          exact Cp.same _ fun _ => .pure (.inr ⟨rfl, hn, hk⟩)
        · cases x <;> first | (cases e; done) | exact Cp.pure (.inr ⟨rfl, hn, hk⟩)
      · simp only [host, if_neg ht]
        rw [onT_map, ← bind_pure (onT T (hostZ ..))]
        refine Cp.bind (coupled_right (move_zero T z enc ω mat Γ H E he hω hz mv u v hn S) (fixed_leaves' _ (leaves_via _
          (leaves_both (move_after mat Γ H E mv) (move_kept S he (apart_of hω) hz hv mat Γ H E mv))))) fun r r' h => .pure ?_
        rcases h with ⟨h | ⟨e, h, k⟩, sub, G⟩
        · exact .inl (.inl h)
        · dsimp only
          split
          · exact .inl (out (v := r'.2) h ‹_›)
          · rename_i go
            exact .inr ⟨e, h, fun a => ((k a).elim hk id).grow (G.resolve_left fun c => go (.inl c)).1 sub.subset⟩
    · rintro r r' ⟨h | ⟨e, h⟩, h'⟩
      · exact .inl h
      · rcases h' with h' | h' | h'
        exacts [.inl (out h.1 (.inl h')), .inl (out h.1 (.inr h')), .inr ⟨e, h, h'⟩]
theorem rows_le_game (he : Injective enc) (hω : Injective ω.2) (hz : Apart z) (𝒜 : Adversary p π) (NG N a : ℕ)
    (ha : Law.Calls Sum.isRight (𝒜 z.public) a) :
    mean (lazy law₁ (onRows z enc mat Γ H E (𝒜 z.public) ω.2) fun _ => none) (fun r => Common.ind (RealWins H E NG N r.1 r.2.1.1 ∧ ¬ Clash r.2.1.2.2)) ≤
      winsAt 0 z ω enc mat Γ H E NG N 𝒜 + busy p * a / 2 ^ 248 := by
  rw [← lazy_tail _ _ fun r => anyAim r.2.2.2]
  refine (mean_mono _ (g' := fun r => Common.ind ((RealWins H E NG N r.1.1 r.1.2.1.1 ∧ ¬ Clash r.1.2.1.2.2) ∧ ¬ r.2) + Common.ind r.2) fun r _ =>
    (ind_mono fun w => (Classical.em r.2).symm.imp_left (⟨w, ·⟩)).trans (ind_or_le _ _)).trans ((mean_add _ _ _).trans_le
      (add_le_add ((route z _ _).trans (Gyre.Late.averaged' law₂ _ _ _ _ fun T => ?_)) (hit_le z enc mat Γ H E _ a ha ω.2)))
  refine le_trans (le_of_eq ?_) (zero_le_game T z enc ω mat Γ H E he hω hz 𝒜 NG N)
  have e (R) : onT T ((anyAim R).via (spread' z)) = pure (∃ e ∈ R, Hits (rowsOf T) (halves T z) e) := by
    rw [onT, via_via]
    exact anyAim_via _ _ _ (fun _ => rfl) (fun k sid i l _ _ => onT_spread (ν := 0) rfl) (fun k sid i l _ _ => onT_spread (ν := 0) rfl) R
  rw [via_bind, onRows_via, fixed_onT, fixed_onT, onT_bind]
  simp only [via_map, onT_map, e, map_pure, lawC_bind, mean_bind]
  exact congrArg _ (funext fun r => (mean_pure _ _).trans (congrArg Common.ind (by simp only [Strays, not_or, and_assoc])))
omit [Inhabited π.kem.EK]
theorem card_digest' : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem twins_le (n : ℕ) : mean (unif (Fin n → Digest)) (fun ν => Common.ind (¬ Injective ν)) ≤ (n : ℝ≥0∞) ^ 2 / 2 ^ 512 := by
  have one (i j : Fin n) : mean (unif (Fin n → Digest)) (fun ν => Common.ind (i ≠ j ∧ ν i = ν j)) ≤ (2 ^ 512)⁻¹ := by
    refine Eq.trans_le (by convert Gyre.Late.Chain.resample (V := fun _ : Fin n => Digest) i _) ?_
    rw [mean_comm]
    refine mean_le _ fun g _ => ?_
    by_cases e : i = j
    · simp [e, ind_neg]
    · refine le_trans (mean_mono _ fun v _ => ind_mono (p' := v = g j) fun h => by simpa [update_apply, Ne.symm e] using h.2) ?_
      rw [← card_digest', mean_ind_eq]; simp [unif]
  calc _ ≤ mean (unif (Fin n → Digest)) fun ν => Common.ind (∃ a ∈ (univ : Finset (Fin n × Fin n)), a.1 ≠ a.2 ∧ ν a.1 = ν a.2) :=
        mean_ind_mono _ fun ν _ h => let ⟨i, j, e, ne⟩ := not_injective_iff.1 h; ⟨(i, j), mem_univ _, ne, e⟩
    _ ≤ ∑ _a : Fin n × Fin n, (2 ^ 512 : ℝ≥0∞)⁻¹ := (mean_ind_exists_le _ _ _).trans (sum_le_sum fun a _ => one a.1 a.2)
    _ = _ := by simp [sq, div_eq_mul_inv]
theorem splits : Splits := by
  intro p π _ enc mat Γ _ H E 𝒜 NG N a fair ha e h₀ rule
  rw [unfolds, wins]
  let W (z : Seeds p.N π) := mean (unif (Late.Draws (kinds p π))) fun ω => Common.ind (Apart z ∧ Injective ω.2) * winsAt 0 z ω enc mat Γ H E NG N 𝒜
  have fin : mean (Env.closed.law (seeds (n := p.N) π)) W ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun z _ => mean_le _ fun ω _ => mul_le_one' (ind_le_one _) (mean_le _ fun _ _ => ind_le_one _))
  have key (z : Seeds p.N π) : realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y.1 y.2.1)) ≤
      W z + (.ofReal e + (p.procs : ℝ≥0∞) ^ 2 / 2 ^ 512 + busy p * a / 2 ^ 248) + Common.ind (¬ Apart z) := by
    by_cases hz : Apart z
    swap; · exact ((mean_le _ fun _ _ => ind_le_one _).trans (ind_pos hz).ge).trans le_add_self
    refine le_trans ?_ le_self_add
    have s : realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y.1 y.2.1)) ≤
        realAt z enc mat Γ H E 𝒜 (fun y => Common.ind (RealWins H E NG N y.1 y.2.1 ∧ ¬ Clash y.2.2.2)) +
          realAt z enc mat Γ H E 𝒜 fun y => Common.ind (Clash y.2.2.2) := by
      unfold realAt; rw [← mean_add]
      exact mean_mono _ fun y _ => (ind_mono fun w => (Classical.em (Clash y.2.2.2)).symm.imp_left (⟨w, ·⟩)).trans (ind_or_le _ _)
    refine (s.trans (add_le_add (b := W z + busy p * a / 2 ^ 248 + (p.procs : ℝ≥0∞) ^ 2 / 2 ^ 512) ?_
      (collides p π z enc mat Γ H E 𝒜 a e h₀ (ha _) (rule _)))).trans_eq (by ring)
    rw [realAt, real_rows]
    simp only [W]
    rw [mean_unif_prod, mean_comm, ← mean_const (unif (Fin p.procs → Digest)) (busy p * a / 2 ^ 248), ← mean_add]
    refine le_trans (mean_mono _ fun ν _ => ?_) ((mean_add _ _ _).trans_le (add_le_add le_rfl (twins_le p.procs)))
    by_cases hν : Injective ν
    · refine le_trans ?_ le_self_add
      rw [← mean_const (unif (Engine.Coins p)) (mean _ _), ← mean_const (unif (Engine.Coins p)) (busy p * a / 2 ^ 248), ← mean_add]
      refine mean_mono _ fun c _ => ?_
      rw [ind_pos ⟨hz, hν⟩, one_mul]
      exact rows_le_game z enc (c, ν) mat Γ H E fair.2.2.2 hν hz 𝒜 NG N a (ha _)
    · exact ((mean_le _ fun _ _ => ind_le_one _).trans (ind_pos hν).ge).trans le_add_self
  have all := mean_mono (Env.closed.law (seeds (n := p.N) π)) fun z _ => key z
  rw [mean_add, mean_add, mean_const] at all
  replace all := all.trans (add_le_add le_rfl (apart_le p π))
  have c₁ : 0 ≤ π.slots ^ 2 * π.clash := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have c₂ : 0 ≤ linked π ^ 2 * cross π := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  refine (ENNReal.toReal_mono (by finiteness) all).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal h₀,
    ENNReal.toReal_ofReal c₁, ENNReal.toReal_ofReal c₂]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  ring
end Gyre.Records.Typed.Lifted
