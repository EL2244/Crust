import MoulinMajority.Sealed.Identify.Proof.FindHitBase
import MoulinMajority.Sealed.Proof.CountsWorld
/-! # A layer that stops the machines at one salt -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold Common.Hop
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {V α : Type} {D : Form G V}

abbrev Mark' (G : Setup) := ℕ × Option (Shot G)
abbrev Ans (D : Form G V) : Threshold.Move (layered D) ⊕ Shot G → Type := Two Threshold.Move.Reply fun _ => Dig
/-- Calls pass up to salt number k. Then steps get no answer. -/
def cutHost (k : ℕ) : (x : Threshold.Move (layered D) ⊕ Shot G) → Mark' G → Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Ans D x × Mark' G)
  | .inl (.oracle z), s => .ask (.oracle z) fun y => .ret (y, s)
  | .inl (.step i r x), s => if s.2.isSome then .ret (none, s) else .ask (.step i r x) fun y => .ret (y, s)
  | .inl (.corrupt i), s => if s.2.isSome then .ret (none, s) else .ask (.corrupt i) fun y => .ret (y, s)
  | .inl (.ideal _ x), _ => x.elim
  | .inr u, s => .draw (unif Dig) fun v => .ret (v, s.1 + 1, if s.1 = k then some u else s.2)
def cutAt (D : Form G V) (α : Type) (k : ℕ) : Common.Layer (Start D) (Ans D) α (Start D) (Threshold.Move.Reply (S := layered D)) (Option (Shot G)) where
  σ := Mark' G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first z := alone (pure (z, 0, none))
  host x s := alone (cutHost k x s)
  last _ s := alone (pure s.2)
variable {k : ℕ} {A : Start D → Split.Opened D α}
theorem alone_bind {Q β γ : Type} {R : Q → Type} (p : Prog Q R β) (f : β → Prog Q R γ) : alone (p >>= f) = alone p >>= fun a => alone (f a) := Hop.via_bind ..
theorem alone_serve {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R β) (s) :
    p.serve (fun x s => alone (h x s)) s = alone (p.serve h s) := (Hop.via_serve ..).symm
theorem cut_run (z) : (cutAt D α k).run A z = (·.2.2) <$> (A z).serve (cutHost k) (0, none) := by
  rw [← alone_aside (cutAt D α k).ν (_ <$> _)]
  refine congrArg (aside _) ?_
  show (A z).serve (fun x s => alone (cutHost k x s)) (0, none) >>= (fun r => alone (pure r.2.2)) = _
  rw [alone_serve, ← alone_bind, bind_pure_comp]
theorem cut_sends {M} (h : Common.Sends marked A M) : Common.Sends Threshold.Move.isOracle ((cutAt D α k).run A) M := fun z => by
  rw [cut_run, Law.calls_map]
  have go (p : Split.Opened D α) : ∀ s M, Law.Calls (!marked ·) p M → Law.Calls (!Threshold.Move.isOracle ·) (p.serve (cutHost k) s) M := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw q f ih => exact fun s M u b m => ih b s M (u b m)
    | ask x f ih =>
      intro s M u
      rcases x with (x | ⟨i, r, x⟩ | i | ⟨_, x⟩) | x
      · exact ⟨u.1, fun y => ih y s _ (u.2 y)⟩
      · show Law.Calls _ ((ite _ _ _ : Prog _ _ _).bind _) _; split_ifs
        exacts [Law.calls_mono (ih _ s _ (u.2 none)) (Nat.sub_le ..), ⟨u.1, fun y => ih y s _ (u.2 y)⟩]
      · show Law.Calls _ ((ite _ _ _ : Prog _ _ _).bind _) _; split_ifs
        exacts [Law.calls_mono (ih _ s _ (u.2 none)) (Nat.sub_le ..), ⟨u.1, fun y => ih y s _ (u.2 y)⟩]
      · exact x.elim
      · exact fun v _ => Law.calls_mono (ih v _ _ (u.2 v)) (Nat.sub_le ..)
  exact go _ _ _ (h z)
theorem cut_gains {v : Gains} (hv : v.Bounds marked A) : v.Bounds Threshold.Move.isOracle ((cutAt D α k).run A) := by
  have mine (p : Split.Opened D α) : ∀ s, (cutAt D α k).Mine marked (onBelow Threshold.Move.isOracle) p s 0 := by
    induction p with
    | ret a => exact fun _ => trivial
    | draw q f ih => exact fun s b _ => ih b s
    | ask x f ih =>
      intro s
      rcases x with (x | ⟨i, r, x⟩ | i | ⟨_, x⟩) | x
      · exact fun r => ih r s
      · show Law.Spends _ (alone (ite _ _ _)) _ _
        cases e : s.2.isSome
        exacts [⟨le_rfl, fun y => ih y s⟩, ih _ s]
      · show Law.Spends _ (alone (ite _ _ _)) _ _
        cases e : s.2.isSome
        exacts [⟨le_rfl, fun y => ih y s⟩, ih _ s]
      · exact x.elim
      · exact fun v _ => ih v _
  rw [← under_id v]
  refine (tools.passes _ _ _ _ _ _ _ _ (cutAt D α k) _ _ id fun x s u => ?_).1 ⟨(0, none)⟩ A v 0 (fun z => mine _ _) hv
  rcases x with (x | _ | _ | _) | _
  exacts [⟨.ask (.inl (.oracle x)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u), (nomatch u)]

/-! ## The run that notes its states, against the run that stops -/
variable (o : Table G) (Φ : Shot G → Config (layered D) → Prop)
def seen (k : ℕ) (z : Traced D) : ℝ≥0∞ := if ∃ x ∈ z.2.reverse[k]?, Φ x.1 x.2 then 1 else 0
def kept (z : Mark' G × Config (layered D)) : ℝ≥0∞ := if ∃ u ∈ z.1.2, Φ u z.2 then 1 else 0
abbrev left (x) (z : Traced D) := fixed o (tracing x z)
abbrev right (k : ℕ) (x) (z : Mark' G × Config (layered D)) := fixed o (Law.nest (cutHost k) (model D).answer x z)
variable {o Φ}
theorem left_grows (x) (z : Traced D) : ∀ r ∈ (left o x z).support, ∃ l, r.2.2 = l ++ z.2 := by
  rcases x with x | x <;> intro r m <;> simp only [left, tracing, fixed_map, PMF.mem_support_map_iff] at m <;> obtain ⟨y, -, rfl⟩ := m
  exacts [⟨[], rfl⟩, ⟨[_], rfl⟩]
theorem left_after (p : Split.Opened D α) : ∀ z : Traced D, k < z.2.length → val (left o) (fun _ => seen Φ k) p z ≤ seen Φ k z := by
  induction p with
  | ret a => exact fun z _ => (val_ret ..).le
  | draw q f ih => exact fun z u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b z u).trans_eq (avg_const ..))
  | ask x f ih =>
    refine fun z u => (val_ask ..).trans_le ((avg_le_avg fun r m => ?_).trans_eq (avg_const ..))
    obtain ⟨l, e⟩ := left_grows x z r m
    refine (ih r.1 r.2 (by rw [e, List.length_append]; omega)).trans_eq ?_
    simp only [seen, e, List.reverse_append, List.getElem?_append_left (show k < z.2.reverse.length by simpa using u)]
theorem right_stays (x) (z : Mark' G × Config (layered D)) (u : z.1.2.isSome) (l : k < z.1.1) :
    ∀ r ∈ (right o k x z).support, r.2.2 = z.2 ∧ r.2.1.2 = z.1.2 ∧ k < r.2.1.1 := by
  rcases x with (x | ⟨i, r, x⟩ | i | ⟨_, x⟩) | x
  · intro r m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, rfl, l⟩
  · intro r m; simp only [right, Law.nest, cutHost, if_pos u] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, rfl, l⟩
  · intro r m; simp only [right, Law.nest, cutHost, if_pos u] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, rfl, l⟩
  · exact x.elim
  · intro r m
    obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m
    exact ⟨rfl, if_neg (by omega), Nat.lt_succ_of_lt l⟩
theorem right_after (p : Split.Opened D α) : ∀ z : Mark' G × Config (layered D), z.1.2.isSome → k < z.1.1 → kept Φ z ≤ val (right o k) (fun _ => kept Φ) p z := by
  induction p with
  | ret a => exact fun z _ _ => (Eq.ge (val_ret ..))
  | draw q f ih => exact fun z u l => (avg_const ..).ge.trans ((avg_le_avg fun b _ => ih b z u l).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    refine fun z u l => (avg_const ..).ge.trans ((avg_le_avg fun r m => ?_).trans_eq (val_ask ..).symm)
    obtain ⟨a, b, c⟩ := right_stays x z u l r m
    refine le_of_eq_of_le ?_ (ih r.1 r.2 (b ▸ u) c)
    simp only [kept, a, b]
theorem serve_one {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : τ) (g : σ) :
    (Prog.ask x fun y => .ret (y, s)).serve h g = (fun r => ((r.1, s), r.2)) <$> h x g := bind_pure_comp (fun r : R x × σ => ((r.1, s), r.2)) (h x g)
theorem right_move (x : Threshold.Move (layered D)) (n : ℕ) (g : Config (layered D)) :
    right o k (.inl x) ((n, none), g) = (fixed o ((model D).answer x g)).map fun r => (r.1, (n, none), r.2) := by
  rw [← fixed_map]
  refine congrArg (fixed o) ?_
  rcases x with x | ⟨i, r, x⟩ | i | ⟨_, x⟩
  · rfl
  · simp only [Law.nest, cutHost, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [serve_one, Functor.map_map]
  · simp only [Law.nest, cutHost, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [serve_one, Functor.map_map]
  · exact x.elim
theorem before (p : Split.Opened D α) : ∀ z : Traced D, z.2.length ≤ k →
    val (left o) (fun _ => seen Φ k) p z ≤ val (right o k) (fun _ => kept Φ) p ((z.2.length, none), z.1) := by
  induction p with
  | ret a => exact fun z u => (val_ret ..).trans_le (le_of_eq_of_le (if_neg (by simp [List.getElem?_eq_none (show z.2.reverse.length ≤ k by simpa using u)])) zero_le)
  | draw q f ih => exact fun z u => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b z u).trans_eq (val_draw ..).symm)
  | ask x f ih =>
    intro z u
    rw [val_ask, val_ask]
    rcases x with x | x
    · rw [right_move, left, tracing, fixed_map, avg_map, avg_map]
      exact avg_le_avg fun r _ => ih r.1 (r.2, z.2) u
    · have e : right o k (.inr x) ((z.2.length, none), z.1) = (unif Dig).map fun v => (v, (z.2.length + 1, if z.2.length = k then some x else none), z.1) := rfl
      have e' : left o (.inr x) z = (unif Dig).map fun v => (v, z.1, (x, z.1) :: z.2) := rfl
      rw [e, e', avg_map, avg_map]
      refine avg_le_avg fun v _ => ?_
      rcases u.eq_or_lt with c | c
      · refine (left_after _ _ (by simp [c])).trans (le_of_eq_of_le ?_ (right_after _ _ (by simp [c]) (by simp [c])))
        simp [seen, kept, ← c]
      · simpa only [comp, if_neg c.ne, List.length_cons] using ih v (z.1, (x, z.1) :: z.2) c
end MoulinMajority.Sealed.Identify.Hit
