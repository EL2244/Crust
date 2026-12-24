import Moulin.IdealSigner.Proof.Strong.Swap
/-! # The third simulator over the box that redraws points -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure under Redraw.Call Redraw.Call.Reply Redraw.write)
open Moulin.Proof.Chain (eCell swapped)
open Released (opening opened joint Both drop laid Fine balls picked fixed_sample fixed_mu' fixed_ball fixed_pick fixed_each
  around_le point_rare one_le_swapped)
open scoped ENNReal
attribute [local irreducible] ranked offsetBy firstPassing pick digest
variable (C : Caps)

/-! ## Commitments -/
abbrev Opened := Vec 6 Fq × (Vec 5 Fq × Vec 6 Fq) × Option Pick × Table
/-- The response and w, given the drawn challenges. -/
def drawn (A : Mat) (t : Vec 6 Fq) (ν : PMF Pair) (c : Fin 16 → Poly) : PMF (Pair × Vec 6 Fq) :=
  ν.bind fun z => ((firstPassing c).elim (unif _) fun l => .pure (image A z - scale (c l) t)).map (z, ·)
def finish (T : Table) (A : Mat) (mu : Bytes) (rest : Fin 768 → Fp) (pub : Digits) (o : Values) (c : Fin 16 → Poly) (u : Pair × Vec 6 Fq) :
    Code Opened :=
  each 16 (fun l => T.read (hashPoint A mu (rounded u.2 rest pub) l)) >>= fun o' =>
    each 16 (fun l => sampleInBall <$> T.read (take 48 (o' l))) >>= fun c' => sample (unif Bool) >>= fun heads =>
      pure (u.2, (modq u.1.1, modq u.1.2),
        (firstPassing c).map fun l => ⟨ranked A (rounded u.2 rest pub) (rank heads l (firstPassing c')), take 48 (o l), c l⟩,
        put T (hashPoint A mu (rounded u.2 rest pub)) (writes heads o (firstPassing c) (firstPassing c')))
def refuse (T : Table) (A : Mat) (mu : Bytes) (rest : Fin 768 → Fp) (pub : Digits) (τ : Attempt) (w : Vec 6 Fq) : Code Opened :=
  (fun p => (w, τ.y, p, T)) <$> pick T.read A mu (rounded w rest pub)
theorem fixed_commit (g : Fixed) (i sd no j m r p σ T D) : fixed g (simulate C i sd (.commit no j m r p) ((σ, T), D)) =
    (opening C σ no j).elim (.pure (none, (σ, T), D)) fun x => (joint no.2).bind fun y =>
      let mu := muAt (seenH g T) x.1 m
      (if y.2 then (unif Values).bind fun o => (drawn x.1.A x.2.1 (x.2.2.around no.2) (balls (seenH g T) o)).bind fun u =>
          fixed g (finish T x.1.A mu r p o (balls (seenH g T) o) u)
        else (unif (Vec 6 Fq)).bind fun w => fixed g (refuse T x.1.A mu r p x.2.2 w)).map fun z =>
        (some z.1, (opened σ no j { x.2.2 with y := z.2.1 } m mu z.2.2.1, z.2.2.2), update D (no, j) y) := by
  simp only [simulate, opening]
  rcases σ.key with _ | ⟨pk, t⟩ <;> rcases σ.attempt no j with _ | ⟨x, E, r, a, e, y, _ | _ | _ | _⟩ <;> try rfl
  dsimp only; split_ifs
  swap; · rfl
  simp only [Option.elim, joint, fixed_bind, fixed_sample, fixed_mu' (read_at g T), PMF.pure_bind, PMF.bind_bind, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun v => congrArg _ (funext fun b => ?_))
  cases b
  · simp only [Bool.false_eq_true, if_false, fixed_bind, fixed_sample, refuse, fixed_map, fixed_pick (read_at g T), PMF.pure_bind, fixed_pure,
      PMF.pure_map, PMF.map_bind, PMF.bind_bind]; rfl
  · simp only [if_true, fixed_bind, fixed_sample, fixed_ball (read_at g T), PMF.pure_bind, drawn, finish, PMF.bind_bind, PMF.map_bind,
      PMF.bind_map, comp_def, fixed_pure, PMF.pure_map]
    refine congrArg _ (funext fun o => congrArg _ (funext fun z => ?_))
    cases firstPassing (balls (seenH g T) o) <;> simp only [Option.elim, fixed_sample, fixed_pure] <;> rfl
theorem first_eq (H o) : firstPassing (balls H o) = first H o := by unfold first; rfl
theorem mean_finish (g : Fixed) (T A mu r p o c u) (Φ) : mean (fixed g (finish T A mu r p o c u)) Φ =
    mean (unif Bool) fun heads => let x := hashPoint A mu (rounded u.2 r p); let l' := first (seenH g T) fun l => seenH g T (x l)
      Φ (u.2, (modq u.1.1, modq u.1.2), (firstPassing c).map fun l => ⟨ranked A (rounded u.2 r p) (rank heads l l'), take 48 (o l), c l⟩,
        put T x (writes heads o (firstPassing c) l')) := by
  simp only [finish, fixed_bind, fixed_each _ _ fun l => read_at g T _, fixed_ball (read_at g T), PMF.pure_bind, fixed_sample, fixed_pure,
    mean_bind, mean_pure, first_eq]
theorem drawn_le {A : Mat} (G : Fine A) (t) (τ : Attempt) (k c) (ψ : Vec 6 Fq → ℝ≥0∞) :
    mean (drawn A t (τ.around k) c) (fun u => ψ u.2) ≤ .ofReal swapped * mean (unif _) ψ := by
  simp only [drawn, mean_bind, mean_map]
  cases firstPassing c
  · simp only [Option.elim, mean_const]; exact le_mul_of_one_le_left' one_le_swapped
  · simp only [Option.elim, mean_pure]; exact around_le G τ k _ ψ

/-! ## The layer -/
abbrev Lower := Prog (Redraw.Call Bytes (Pair × Vec 6 Fq) ⊕ Oracle) (Two (Redraw.Call.Reply Out) Oracle.Answer)
def route : (z : Bytes ⊕ Oracle) → Lower (Side z) | .inl x => .ask (.inl (.ask x)) .ret | .inr z => .ask (.inr z) .ret
def listed (A : Mat) (mu : Bytes) (rest : Fin 768 → Fp) (pub : Digits) (q : PMF (Pair × Vec 6 Fq)) : PMF (List Bytes × Pair × Vec 6 Fq) :=
  q.map fun u => ((List.finRange 16).map (hashPoint A mu (rounded u.2 rest pub)), u)
def lowHost : (x : Call) → Kept → Lower (x.Reply × Kept)
  | .commit no j m r p, (i, (σ, T), D) => (opening C σ no j).elim (pure (none, i, (σ, T), D)) fun x => sample (joint no.2) >>= fun y =>
      (digest T.read x.1 m).via route >>= fun mu =>
      (fun z : Opened => (some z.1, i, (opened σ no j { x.2.2 with y := z.2.1 } m mu z.2.2.1, z.2.2.2), update D (no, j) y)) <$>
        if y.2 then sample (unif Values) >>= fun o => (each 16 fun l => sampleInBall <$> T.read (take 48 (o l))).via route >>= fun c =>
          .ask (.inl (.set (listed x.1.A mu r p (drawn x.1.A x.2.1 (x.2.2.around no.2) c)))) fun z =>
            (finish T x.1.A mu r p o c (z.elim 0 Prod.snd)).via route
        else .ask (.inl (.set (listed x.1.A mu r p ((unif _).map (0, ·))))) fun z => (refuse T x.1.A mu r p x.2.2 (z.elim 0 (·.2.2))).via route
  | x, u => (spareHost C x u).via route
def lowLast (o : Output × Sig) (u : Kept) : Code Bool := (fun b => b && decide (Fine u.1.1.1.2)) <$> free o u
def lower : Layer Unit Call.Reply (Output × Sig) Unit (Redraw.Call.Reply (X := Bytes) (S := Pair × Vec 6 Fq) Out) Bool :=
  ⟨Kept, Oracle, Oracle.Answer, Oracle.law, fun _ => (Released.spareStart real).via route, lowHost C, fun o u => (lowLast o u).via route⟩
theorem low_other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u) : lowHost C x u = (Released.spareHost C x u).via route := by
  cases x <;> first | rfl | exact (hx _ _ _ _ _ rfl).elim

/-! ## Its code on fixed oracles -/
variable (new : Bool) (G : Both) {α β : Type}
def down (p : Lower α) (t : ℕ × Table) : PMF (α × ℕ × Table) :=
  fixed G (p.serve (under Oracle.Answer (Shared.Gauss.Core.Anew.low C.attempts (2 * eCell) new)) t)
theorem down_bind (p : Lower α) (f : α → Lower β) (t) :
    down C new G (p >>= f) t = (down C new G p t).bind fun r => down C new G (f r.1) r.2 := by
  rw [down, serve_seq, fixed_bind]; rfl
theorem down_map (f : α → β) (p : Lower α) (t) : down C new G (f <$> p) t = (down C new G p t).map fun r => (f r.1, r.2) :=
  down_bind C new G p _ t
theorem down_pure (a : α) (t) : down C new G (pure a : Lower α) t = .pure (a, t) := rfl
theorem down_sample (p : PMF α) (t) : down C new G (sample p : Lower α) t = p.map (·, t) := rfl
theorem down_ask (x) (k : Redraw.Call.Reply Out x → Lower α) (t) : down C new G (.ask (.inl x) k) t =
    (fixed (fun y => G (.inr y)) (Shared.Gauss.Core.Anew.low C.attempts (2 * eCell) new x t)).bind fun r => down C new G (k r.1) r.2 :=
  (fixed_bind ..).trans (congrArg (PMF.bind · _) (Proof.OneKey.fixed_second' ..))
theorem down_via (p : Code α) (t) : down C new G (p.via route) t = (fixed (laid (drop G) t.2) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    have e : down C new G (route y) t = .pure (laid (drop G) t.2 y, t) := by
      rcases y with y | z
      · obtain ⟨n, T⟩ := t
        refine (down_ask ..).trans ?_
        simp only [Shared.Gauss.Core.Anew.low, laid, seenH]
        cases T y <;> exact PMF.pure_bind ..
      · rfl
    exact (down_bind C new G (route y) _ t).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem mean_set {A mu r p q} {n T₀} (hn : n < C.attempts)
    (room : ∀ x, mean q (fun u => ind (∃ j, hashPoint A mu (rounded u.2 r p) j = x)) ≤ .ofReal (2 * eCell))
    (k : Option (List Bytes × Pair × Vec 6 Fq) → Lower α) (Φ) :
    mean (down C new G (.ask (.inl (.set (listed A mu r p q))) k) (n, T₀)) Φ = mean q fun u => mean (unif Values) fun o =>
      mean (down C new G (k (some ((List.finRange 16).map (hashPoint A mu (rounded u.2 r p)), u)))
        (n + 1, if new then T₀.write (hashPoint A mu (rounded u.2 r p)) o else T₀)) Φ := by
  have ok : n < C.attempts ∧ ∀ x, ((listed A mu r p q).map fun z => x ∈ z.1) True ≤ .ofReal (2 * eCell) := ⟨hn, fun x => by
    refine le_trans (le_of_eq ?_) (room x)
    rw [listed, PMF.map_comp, ← mean_ind_true, mean_map]
    exact congrArg _ (funext fun w => ind_congr (by simp only [comp, List.mem_map, List.mem_finRange, true_and]))⟩
  rw [down_ask, Shared.Gauss.Core.Anew.low, if_pos ok]
  refine (mean_bind ..).trans ((mean_bind ..).trans ((mean_map ..).trans (congrArg _ (funext fun u => (mean_bind ..).trans ?_))))
  generalize hashPoint A mu (rounded u.2 r p) = y
  refine (congrArg _ (funext fun _ => mean_pure ..)).trans ?_
  cases new
  · simp only [Bool.false_eq_true, if_false, mean_const]
  · simp only [if_true]
    exact (mean_map _ (Redraw.write T₀ _) fun T₁ : Table => mean (down C true G (k (some (_, u))) (n + 1, T₁)) Φ).symm.trans
      ((congrArg (mean · _) (Proof.Chain.SetAt.unif_write T₀ y)).trans (mean_map ..))
abbrev Mid := Kept × ℕ × Table
def mid (x : Call) (s : Mid) : PMF (x.Reply × Mid) := (down C new G (lowHost C x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem mid_other {x : Call} (hx : ∀ no j m r p, x ≠ .commit no j m r p) (u n T₀) :
    mid C new G x (u, n, T₀) = (fixed (laid (drop G) T₀) (Released.spareHost C x u)).map fun y => (y.1, y.2, n, T₀) := by
  rw [mid, low_other C hx, down_via, PMF.map_comp]; rfl
theorem mid_refused {σ no j} (h : opening C σ no j = none) (m r p i T D t) :
    mid C new G (.commit no j m r p) ((i, (σ, T), D), t) = .pure (none, (i, (σ, T), D), t) := by
  simp only [mid, lowHost, h, Option.elim, down_pure, PMF.pure_map]
theorem twice : .ofReal swapped * .ofReal eCell ≤ ENNReal.ofReal (2 * eCell) := by
  rw [ENNReal.ofReal_mul zero_le_two]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((pow_one _).ge.trans ((Proof.Chain.swapped_le (by norm_num)).trans (by norm_num)))) _
theorem mean_mid_commit {σ no j pk t τ n} (h : opening C σ no j = some (pk, t, τ)) (hn : n < C.attempts) (fine : Fine pk.A) (m r p i T D T₀) (F) :
    mean (mid C new G (.commit no j m r p) ((i, (σ, T), D), n, T₀)) F = mean (joint no.2) fun y =>
      let H := seenH (laid (drop G) T₀) T; let mu := muAt H pk m
      let T₁ (w) (o : Values) := if new then T₀.write (hashPoint pk.A mu (rounded w r p)) o else T₀
      let Φ (T₁) (z : Opened) := F (some z.1, (i, (opened σ no j { τ with y := z.2.1 } m mu z.2.2.1, z.2.2.2), update D (no, j) y), n + 1, T₁)
      if y.2 then mean (unif Values) fun o => mean (drawn pk.A t (τ.around no.2) (balls H o)) fun u => mean (unif Values) fun o' =>
          mean (fixed (laid (drop G) (T₁ u.2 o')) (finish T pk.A mu r p o (balls H o) u)) (Φ (T₁ u.2 o'))
      else mean (unif (Vec 6 Fq)) fun w => mean (unif Values) fun o' =>
        mean (fixed (laid (drop G) (T₁ w o')) (refuse T pk.A mu r p τ w)) (Φ (T₁ w o')) := by
  simp only [mid, lowHost, h, Option.elim, down_bind, down_sample, mean_map, mean_bind, down_map, down_via, fixed_mu' (read_at _ T),
    PMF.pure_map, mean_pure]
  refine congrArg _ (funext fun ⟨v, b⟩ => ?_)
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [mean_set C new G hn fun x => by
      rw [mean_map]; exact (point_rare ..).trans ((le_mul_of_one_le_left' one_le_swapped).trans twice)]
    simp only [mean_map, down_via, Option.elim]
  · simp only [if_true, down_bind, down_sample, down_via, mean_bind, mean_map, fixed_ball (read_at _ T), PMF.pure_map, mean_pure]
    refine congrArg _ (funext fun o => ?_)
    rw [mean_set C new G hn fun x => (drawn_le fine _ _ _ _ fun w => ind (∃ j, hashPoint pk.A _ (rounded w r p) j = x)).trans
      ((mul_le_mul_right (point_rare ..) _).trans twice)]
    simp only [mean_map, down_via, Option.elim]
end Moulin.IdealSigner.Strong
