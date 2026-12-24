import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.RingRoute
/-! # From hidden coins to true keys in the game of the KEM -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Halves (mz)
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem} {a b : Party G → Dig} {m : ℕ}

namespace To
abbrev cz (i : Party G) (s : Source) (t : Deal G) (j : Party G) : WideAt G := .inr (.coins i s t j)
def Free : WideAt G → Prop | .inl (.inl (.inr (.made ..))) | .inr (.coins ..) => False | _ => True
/-- The answer c to a call of send to j on the coins y. -/
def Gave (K : MoulinMajority.Kem) (x : Party G → Dig) (j : Party G) (y : Short) (c : Ct) : Prop :=
  if j ∈ G.corrupt then c = pad y else c = (encaps K (K.gen (x j)).1 y).1 ∧ ¬ Fails K (x j) y
/-- The tables agree beside the coins. The left side has read the coins of each ciphertext in the list of the right side, and they do not fail. -/
structure Tabs (K : MoulinMajority.Kem) (x : Party G → Dig) (s : Ringed G) (T T' : Tab (Wide G)) : Prop where
  same : ∀ z, Free z → T z = T' z
  old : ∀ i u t j c, s.1.sent.lookup (i, u, t, j) = some c → ∃ y, T (cz i u t j) = some y ∧ Gave K x j y c
  new : ∀ i u t j, s.1.sent.lookup (i, u, t, j) = none → T (cz i u t j) = none
  made : ∀ j y v, T (mz j y) = some v → v = pad y
variable {x : Party G → Dig} {s : Ringed G}
theorem Tabs.keep (T T' : Tab (Wide G)) (z v) (p : Free z) (h : Tabs K x s T T') : Tabs K x s (put T z v) (put T' z v) := by
  have n {y : WideAt G} (u : ¬ Free y) : y ≠ z := fun e => u (e ▸ p)
  refine ⟨fun y u => ?_, fun i u t j c e => by rw [put_ne _ _ (n id)]; exact h.old _ _ _ _ _ e, fun i u t j e => by rw [put_ne _ _ (n id)]; exact h.new _ _ _ _ e,
    fun j y w e => h.made _ _ _ (by rwa [put_ne _ _ (n id)] at e)⟩
  by_cases c : y = z
  · subst c; rw [put_self, put_self]
  · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y u
theorem Tabs.padded {T T' : Tab (Wide G)} (h : Tabs K x s T T') (j y) : Tabs K x s (put T (mz j y) (pad y)) T' := by
  refine ⟨fun z p => by rw [put_ne _ _ fun e => by subst e; exact p]; exact h.same z p, fun i u t j c e => by rw [put_ne _ _ (by nofun)]; exact h.old _ _ _ _ _ e,
    fun i u t j e => by rw [put_ne _ _ (by nofun)]; exact h.new _ _ _ _ e, fun j' y' w e => ?_⟩
  by_cases c : mz j' y' = mz j y
  · cases c; rw [put_self] at e; exact (Option.some.inj e).symm
  · rw [put_ne _ _ c] at e; exact h.made _ _ _ e
theorem Tabs.add {T T' : Tab (Wide G)} (h : Tabs K x s T T') (i u t j y l) {ct} (n : Gave K x j y ct) :
    Tabs K x (s.sent (i, u, t, j) ct l) (put T (cz i u t j) y) T' := by
  refine ⟨fun z p => by rw [put_ne _ _ fun e => by subst e; exact p]; exact h.same z p, fun i' u' t' j' c e => ?_, fun i' u' t' j' e => ?_,
    fun j' y' w e => h.made _ _ _ (by rwa [put_ne _ _ (by nofun)] at e)⟩
  all_goals rw [lookup_sent] at e; split_ifs at e with v
  · cases v; cases e; exact ⟨y, put_self .., n⟩
  · rw [put_ne _ _ fun c => v (by cases c; rfl)]; exact h.old _ _ _ _ _ e
  · rw [put_ne _ _ fun c => v (by cases c; rfl)]; exact h.new _ _ _ _ e
theorem read_made {T : Tab (Wide G)} (h : ∀ j y v, T (mz j y) = some v → v = pad y) (j y) (k : Ct → Wides G Bool) :
    lazy (@wideLaw padData G) (.ask (mz j y) k) T true = lazy (@wideLaw padData G) (k (pad y)) (put T (mz j y) (pad y)) true := by
  rcases e : T (mz j y) with _ | v
  · rw [lazy_new _ e]; exact avg_pure ..
  · obtain rfl := h j y v e
    rw [lazy_ask_some _ e, put_same e]
variable (K a b m)
def left (z : Prim G) (s : (Party G → Dig) × Bool) : Wides G (z.Ans × (Party G → Dig) × Bool) := (opening'' K z s).via (direct 3)
def right (z : Prim G) (s : Ringed G) : Wides G (z.Ans × Ringed G) := (ringHost K false m true z s).via (route'' false fun _ _ => 0)
def Rel (n : ℕ) (l : (Party G → Dig) × Bool) (T : Tab (Wide G)) (s : Ringed G) (T' : Tab (Wide G)) : Prop :=
  True' K a b s ∧ s.2.2.length + n ≤ m ∧ l = (mixed a b, false) ∧ Tabs K (mixed a b) s T T'
variable {K a b m}
theorem route_base (k i j h) : route'' (G := G) false (fun _ _ => 0) (.inl (.inl (.inr (.half k i j h)))) = atExtra (.base (.half k i j h)) := by
  rw [route_half, if_neg fun c => Bool.false_ne_true c.1]
theorem via_half (tr : True' K a b s) (i j h) : (ringHalf K s i j h).via (route'' false fun _ _ => 0) = (halfBy K (mixed a b) i j h).via (direct 3) := by
  rw [ringHalf, tr.secret]
  show route'' false (fun _ _ => 0) (.inl (.inl (.inr (.half _ i j h)))) >>= pure = _
  rw [bind_pure, route_base]; rfl
theorem step (z : Sized K) (x : Prim G) (n l T s T') (W : x.Ans × (Party G → Dig) × Bool → Wides G Bool) (W' : x.Ans × Ringed G → Wides G Bool) (d : ℝ≥0∞) (no : ¬ Prim.kems x)
    (r : Rel K a b m (n + x.sends.toNat) l T s T') (u : ∀ y l T s T', Rel K a b m n l T s T' →
      lazy (@wideLaw padData G) (W (y, l)) T true ≤ lazy (@wideLaw padData G) (W' (y, s)) T' true + d) :
    lazy (@wideLaw padData G) (left K x l >>= W) T true ≤ lazy (@wideLaw padData G) (right K m x s >>= W') T' true + (d + x.sends.toNat * fails K (mixed a b)) := by
  obtain ⟨tr, len, rfl, tb⟩ := r
  have same (q : Wides G x.Ans) (o : Only Free q) (e : left K x (mixed a b, false) = (·, mixed a b, false) <$> q) (e' : right K m x s = (·, s) <$> q) :
      lazy (@wideLaw padData G) (left K x (mixed a b, false) >>= W) T true ≤
        lazy (@wideLaw padData G) (right K m x s >>= W') T' true + (d + x.sends.toNat * fails K (mixed a b)) := by
    rw [e, e']
    exact (same_step (fun T T' y p (h : Tabs K (mixed a b) s T T') => h.same y p) Tabs.keep o (fun y T T' h => u y _ T s T' ⟨tr, by omega, rfl, h⟩) tb).trans
      (add_le_add le_rfl (add_le_add le_rfl (by simp)))
  have one (w : WideAt G) (p : Free w) : Only Free (.ask w .ret : Wides G _) := ⟨p, fun _ => trivial⟩
  cases x with
  | ora y | side y => exact same _ (one (.inl (.inr y)) trivial) rfl rfl
  | ask y => exact same _ (one (.inl (.inl (.inl (.base y)))) trivial) rfl rfl
  | nonce i y => exact same _ (one (.inl (.inl (.inl (.nonce i y)))) trivial) rfl rfl
  | seeds i y th => exact same _ (one (.inl (.inl (.inl (.seeds i y th)))) trivial) rfl rfl
  | encaps | reveal => exact absurd rfl no
  | more y =>
    cases y with
    | half k i j h =>
      refine same _ (one (.inl (.inl (.inr (.base (.half k i j h))))) trivial) rfl ?_
      show route'' false (fun _ _ => 0) (.inl (.inl (.inr (.half k i j h)))) >>= (fun y => pure (y, s)) = _
      rw [route_base]; rfl
    | source c => exact same _ (one (.inl (.inl (.inr (.base (.source c))))) trivial) rfl rfl
    | pad k rid n => exact same _ (one (.inl (.inl (.inr (.base (.pad k rid n))))) trivial) rfl rfl
    | context ps ρ ρ' => exact same _ (one (.inl (.inl (.inr (.base (.context ps ρ ρ'))))) trivial) rfl rfl
    | coins v t i j => exact same _ (one (.inl (.inl (.inr (.base (.coins v t i j))))) trivial) rfl rfl
    | wide v => exact same _ (one (.inl (.inl (.inr (.base (.wide v))))) trivial) rfl rfl
    | cohort v ρ => exact same _ (one (.inl (.inl (.inr (.base (.cohort v ρ))))) trivial) rfl rfl
  | half i j h =>
    refine same ((halfBy K (mixed a b) i j h).via (direct 3)) ⟨trivial, fun _ => trivial⟩ rfl ?_
    rw [right, ring_half, Hop.via_map, via_half tr]
  | eval h v R =>
    cases h with
    | none => rcases v with (_ | _ | _) | _ <;> exact same (direct 3 (.eval none _ R)) ⟨trivial, fun _ => one _ trivial⟩ rfl rfl
    | some h =>
      refine same (do
        let p ← (halfBy K (mixed a b) v.pair.1 v.pair.2 h).via (direct 3); let q ← (halfBy K (mixed a b) v.pair.2 v.pair.1 h).via (direct 3)
        cellAt' (fun n => p n ^^^ q n) (some h) R v) (by rcases v with (_ | _ | _) | _ <;> exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩) (by rcases v with (_ | _ | _) | _ <;> rfl) ?_
      rw [right, ring_open, Hop.via_map, Hop.via_bind, via_half tr]
      refine congrArg _ (congrArg _ (funext fun p => ?_))
      rw [Hop.via_bind, via_half tr]; rcases v with (_ | _ | _) | _ <;> rfl
  | send i y t j =>
    let x := mixed a b
    let out (c : Ct) : Ct × (Party G → Dig) × Bool := if j ∈ G.corrupt then (pad (head c), x, false) else
      ((encaps K (K.gen (x j)).1 (head c)).1, x, false || decide (decaps K (x j) (encaps K (K.gen (x j)).1 (head c)).1 ≠ (encaps K (K.gen (x j)).1 (head c)).2))
    have hl : left K (.send i y t j) (x, false) >>= W = .ask (cz i y t j) fun v => .ask (mz j v) fun c => W (out c) := rfl
    have go (v) (T₁ : Tab (Wide G)) (md : ∀ j y v, T₁ (mz j y) = some v → v = pad y) {ct} (nf : Gave K x j v ct) :
        lazy (@wideLaw padData G) (.ask (mz j v) fun c => W (out c)) T₁ true = lazy (@wideLaw padData G) (W (ct, x, false)) (put T₁ (mz j v) (pad v)) true := by
      rw [read_made md]; unfold Gave at nf; simp only [out, head_pad]; split_ifs at nf ⊢
      · rw [nf]
      · rw [decide_eq_false (show ¬ (_ ≠ _) from nf.2), nf.1]; rfl
    rw [hl]
    rcases e : s.1.sent.lookup (i, y, t, j) with _ | c
    swap
    · obtain ⟨v, e₁, nf⟩ := tb.old _ _ _ _ _ e
      rw [right, ring_again K s e, lazy_ask_some _ e₁, go v T tb.made nf, ← add_assoc]
      exact le_add_right (u _ _ _ s T' ⟨tr, by omega, rfl, tb.padded ..⟩)
    rw [lazy_new _ (tb.new _ _ _ _ e)]
    replace len : s.2.2.length + (n + 1) ≤ m := len
    by_cases c : j ∈ G.corrupt
    · rw [right, ring_corrupt K s e c]
      refine le_trans ?_ (add_le_add (lazy_drawn ..).ge le_rfl)
      refine avg_fail (d := x j) (fun v => lazy_le_one ..) (fun v _ => ?_) (failAt_le_fails (K := K) x j)
      have nf : Gave K x j v (pad v) := (if_pos c).mpr rfl
      have w := tb.add i y t j v [] nf
      rw [go v _ w.made nf]
      refine u _ _ _ _ T' ⟨tr.add _ _ nofun, ?_, rfl, w.padded ..⟩
      show (s.2.2 ++ []).length + n ≤ m
      rw [List.append_nil]; omega
    · have ej : x j = a j := if_neg c
      rw [right, ring_challenge K s e c (by omega), tr.ring, ← ej]
      refine le_trans ?_ (add_le_add (lazy_drawn ..).ge le_rfl)
      rw [Shared.Gauss.Tool.Hyb.avg_prod]
      refine avg_fail (d := x j) (fun v => lazy_le_one ..) (fun v nf => ?_) (failAt_le_fails (K := K) x j)
      have nf' : Gave K x j v (encaps K (K.gen (x j)).1 v).1 := (if_neg c).mpr ⟨rfl, nf⟩
      have w := tb.add i y t j v [(j, (K.enc (K.gen (x j)).1 v).1, List.ofFn (K.enc (K.gen (x j)).1 v).2)] nf'
      rw [go v _ w.made nf']
      refine le_trans (u _ _ _ _ T' ⟨tr.add _ _ fun q mq => ?_, ?_, rfl, w.padded ..⟩) (add_le_add (avg_const ..).ge le_rfl)
      · rw [List.mem_singleton.1 mq]; exact ej ▸ good_of z nf
      · show (s.2.2 ++ [_]).length + n ≤ m
        rw [List.length_append, List.length_singleton]; omega
theorem opened_eq (C : View G → Prims G Bool) : (@primed padData G 3).chance ((opener K G).run C) = (avg (unif (Party G → Dig)) fun x =>
    lazy (@wideLaw padData G) ((C (view K x)).serve (left K) (x, false) >>= fun r => pure (r.1 || r.2.2)) (fun _ => none) true).toReal := by
  have e : (opener K G).run C () = .draw (unif (Party G → Dig)) fun x => (C (view K x)).serve (opening'' K) (x, false) >>= fun r => pure (r.1 || r.2.2) := by
    refine Eq.trans ?_ (aside_alone (opener K G).ν (Hop.play (.draw (unif (Party G → Dig)) fun x => .ret (view K x, x, false)) (opening'' K) (fun b s => pure (b || s.2)) C))
    rw [alone, via_play]; rfl
  unfold primed
  rw [chance_on]
  refine congrArg ENNReal.toReal ?_
  show lazy _ (((opener K G).run C ()).serve _ () >>= (fun r => pure r.1)) _ true = _
  rw [serve_plain, bind_map_left, e]
  refine (congrArg (fun p => lazy _ p _ true) (bind_pure _)).trans ((lazy_drawn ..).trans (congrArg _ (funext fun x => ?_)))
  rw [Hop.via_bind, Hop.via_serve]; rfl
end To
theorem toRing : ToRing := fun G K C m e f z P => by
  rw [ring_eq, To.opened_eq]
  refine real_le z (avg_one _ fun _ => avg_one _ fun _ => lazy_le_one ..) ?_
  rw [← KemHyb.avg_mul_left', ← avg_mixed, ← avg_mixed fun x => m * fails K x, ← avg_sum]
  refine avg_le_avg fun a _ => ?_
  rw [← avg_sum]
  refine avg_le_avg fun b _ => ?_
  rw [← @lazy_route G false (fun _ _ => 0) padData, Hop.via_bind, Hop.via_serve]
  exact counted_budget (l := fun b s => b || s.2) (l' := fun b _ => b) (Rel := To.Rel K a b m) (To.step z) (fun _ _ _ _ _ _ r => by rw [r.2.2.1, Bool.or_false]) _ m _ _ _ _
    (P.sends _) (P.kems _) ⟨⟨rfl, rfl, nofun⟩, (Nat.zero_add m).le, rfl, fun _ _ => rfl, nofun, fun _ _ _ _ _ => rfl, nofun⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
