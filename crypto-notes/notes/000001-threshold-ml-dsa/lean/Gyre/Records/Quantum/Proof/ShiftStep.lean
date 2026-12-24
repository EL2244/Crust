import Gyre.Records.Quantum.Proof.ShiftParts
/-! # One step of a process in the two runs

Each step reads hidden values only through tags, checks of tags, shares of pads, a test, the mask of an answer, or gifts. An answer
to an honest member never passes its check unless the list clashes, and a disclosure of moved keys opens the address. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column
variable {δ : Shift p π} {z₀ : Seeds p.N π} {T : Table p π} {u : LinkKeys π} {f : π.kem.CT → ℕ → Prop} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l₀ : Log p π}

theorem Shift.state_set (δ : Shift p π) (s : State p π) (n : ℕ) (dk fs) {y' y : Proc p π} (h : y' = δ.proc y) :
    ({ δ.state s with procs := (δ.state s).procs.set n y', disk := dk, first := fs } : State p π) =
      δ.state { s with procs := s.procs.set n y, disk := dk, first := fs } := by
  subst h; simp only [Shift.state, List.map_set]
theorem Shift.state_ite (δ : Shift p π) (c : Prop) {d d' : Decidable c} {a' b' a b : State p π} (ha : a' = δ.state a) (hb : b' = δ.state b) :
    @ite _ c d' a' b' = δ.state (@ite _ c d a b) := by
  by_cases h : c
  · rw [if_pos h, if_pos h, ha]
  · rw [if_neg h, if_neg h, hb]
theorem Sim.ite₂ {T' : Table p π} {z z' : Seeds p.N π} {m' : Mem p π} {P : Book p.N π → Log p π → Prop}
    {Q : β → α → Book p.N π → Log p π → Prop} {c : Prop} {d' d : Decidable c} {x' y' : Code p π β} {x y : Code p π α}
    (hx : c → Sim T T' z z' ν inlaid m m' P x' x Q) (hy : ¬ c → Sim T T' z z' ν inlaid m m' P y' y Q) :
    Sim T T' z z' ν inlaid m m' P (@_root_.ite _ c d' x' y') (@_root_.ite _ c d x y) Q := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact hx h
  · rw [if_neg h, if_neg h]; exact hy h
theorem PlainC.sharing (locked : Bool) (shown : ℕ) (sid V : Digest) (v : List Fq) : PlainC (sharing (p := p) (π := π) locked shown sid V v) :=
  (PlainC.hash _).bind fun _ => PlainC.hash _
theorem PlainC.signGifts (i : Party p) (d : Duty p π) (sid V : Digest) (w : Party p → Option (Gift π)) : PlainC (signGifts enc i d sid V w) :=
  (PlainC.mapM (fun _ => .elim _ (.pure _) fun _ => .hash _) _).bind fun _ => (PlainC.signOn ..).bind fun _ => .pure _
theorem PlainC.allowed (c : Record p π) (approved : Option Digest) (key : Digest × Digest) (t : Bytes) (σ : Option (Sigs p π)) :
    PlainC (allowed enc c approved key t σ) := by
  cases σ with
  | none => exact (PlainC.hash _).map _
  | some σ => exact (PlainC.hash _).bind fun _ => (PlainC.each fun _ => PlainC.check ..).map _
attribute [local irreducible] signGifts tagsOn valid part test sharing allowed
variable (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) [Inhabited π.kem.EK]
set_option maxHeartbeats 400000 in
theorem sim_step (he : Function.Injective enc) (hA : Apart z₀) (hin : ¬ inlaid) (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hL : δ.Live m)
    {n : ℕ} {x : Proc p π} {b : Batch p π} (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (mv : Move p π) (hn : mv.proc = n)
    (ht : ∀ k D h w t a, mv = .test k D h w t a → SimS δ z₀ T u f ν inlaid m (fun bk l => bk = m.book ∧ l₀ <:+ l)
      (test enc mat (δ.proc x) b D h w t a) (test enc mat x b D h w t a) fun r' r _ _ => r'.1 = r.1 ∧ r'.2 = δ.proc r.2)
    (hf : ∀ k a cs, mv = .release k → x.duty.job = .reshare a cs → ∀ j ∈ x.duty.next.com.members, ∀ ct,
      f ct (num x.duty.next.com j) ↔ Finds m.state.seeds x.duty.purpose (x.duty.next.keys j)) :
    SimS δ z₀ T u f ν inlaid m (fun bk l => bk = m.book ∧ l₀ <:+ l)
      (step enc mat Γ H E n (δ.proc x) b mv (δ.state m.state)) (step enc mat Γ H E n x b mv m.state)
      fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r.1) := by
  by_cases hc : Clash l₀
  · exact Sim.dead fun _ _ e => clash_of_suffix e.2 hc
  have tg := fun y => sim_tagsOn (δ := δ) (f := f) (P := Any) S hc hL hx hb y
  have vd := fun y τ => sim_valid (δ := δ) (f := f) (P := Any) S hL hx hb y τ
  have pt := fun G hG k hk d a => sim_part (δ := δ) (f := f) S hc hL hx hb (G := G) hG (k := k) hk d a
  have rc := sim_reach (δ := δ) (T := T) (u := u) (f := f) (ν := ν) (inlaid := inlaid) (m := m) (P := Any) hA m.state.seeds x
  have F := S.procs n x hx
  have sn := F.seen
  have ob := fun l t bk l₁ hl => S.answer_objects hx hb he hL l t bk l₁ hl
  have same {P} (o : Sent p π) : SimS δ z₀ T u f ν inlaid m P
      (pure (o, δ.state m.state)) (pure (o, m.state)) fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r.1) :=
    Sim.pure fun _ _ _ => ⟨rfl, .inl rfl⟩
  have go {P} {g' g : Digest → Proc p π} (y : Node p π) (h : ∀ d, g' d = δ.proc (g d)) : SimS δ z₀ T u f ν inlaid m P
        ((fun y => (({} : Sent p π), ({ δ.state m.state with procs := (δ.state m.state).procs.set n y } : State p π))) <$> g' <$> hash y)
        ((fun y => (({} : Sent p π), ({ m.state with procs := m.state.procs.set n y } : State p π))) <$> g <$> hash y)
        fun r' r _ _ => r'.2 = δ.state r.2 ∧ (r'.1 = r.1 ∨ δ.Discloses m mv r.1) :=
    Sim.map (Q := fun y' y _ _ => y' = δ.proc y) (eqM (plainE (PlainC.hash y)) fun d _ _ => h d)
      fun _ _ _ _ q => ⟨δ.state_set _ _ _ _ q, .inl rfl⟩
  have hp : place Γ H E (δ.proc x) = place Γ H E x := δ.place_proc Γ H E x
  have hpl : (δ.proc x).plan Γ H E b = x.plan Γ H E b := by rw [δ.proc_of_some hb]; rfl
  clear F
  obtain ⟨j, duty, slot, s1, nonce, spare, batch, out, coins, own, mine, objected, keys, points, seen, halted, said, approved⟩ := x
  obtain rfl : batch = some b := hb
  dsimp only [Shift.proc, Proc.num] at tg vd pt sn ob ht hf hp hpl ⊢
  unfold step
  rw [hp, hpl]
  clear hp hpl
  generalize place Γ H E _ = pl
  generalize Proc.plan Γ H E _ b = pn
  obtain ⟨cc, locked⟩ := pl
  cases mv with
  | answer k l t =>
    dsimp only [Proc.num]
    generalize own.bind (·.2 l) = ow
    cases hbm : b.M l with
    | none => cases ow <;> exact same _
    | some a =>
      cases ow with
      | none => exact same _
      | some w =>
        dsimp only
        rw [if_pos (show (some a).isSome = true from rfl)]
        by_cases hD : δ.D b.sid (num duty.who.com j) (num duty.who.com l) = 0
        · rw [hD, add_zero]
          refine eqB (plainE (PlainC.signed ..)) fun ok => Sim.ite₂ (fun _ => same _) fun _ => ?_
          exact eqB (P' := Any) (eqM (askR (x' := .mask true _ _ _ _ _ _) (x := .mask true _ _ _ _ _ _) (R := fun a' a => a' = a ∧ True)
            trivial trivial ⟨rd_move_spare, trivial⟩) fun _ _ _ => ⟨rfl, trivial⟩) fun k => same _
        · exact Sim.bind_plain (PlainC.signed ..) (R := fun ok _ l' => ok → Clash l') (fun bk l₁ hp => ob l t bk l₁ hp (by rw [hbm]; rfl) hD)
            fun ok bk l' q => Sim.ite₂ (fun _ => same _) fun h => Sim.dead fun _ _ e => e.2 ▸ q (not_not.1 h)
  | attest k y =>
    dsimp only
    exact Sim.ite₂ (fun _ => eqM (plainE (PlainC.use (by trivial))) fun _ _ _ => ⟨rfl, .inl rfl⟩) fun _ => same _
  | vote k =>
    dsimp only
    exact eqB (plainE (PlainC.hash _)) fun y => Sim.ite₂ (fun _ => same _) fun _ =>
      eqM (tg y) fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
  | disclose k τ =>
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => eqB (vd _ _) fun A => Sim.pure fun _ _ _ => ⟨rfl, ?_⟩
    dsimp only
    split
    swap
    · exact .inl rfl
    by_cases hd : ∃ l, δ.D b.sid (num duty.who.com j) l ≠ 0
    · obtain ⟨l, hl⟩ := hd
      refine .inr ⟨⟨k, τ, rfl⟩, fun e => ?_, _, b, hn ▸ hx, rfl, l, by exact hl⟩
      have := j.pos
      have := congrArg List.length e
      simp only [List.length_append, List.length_ofFn, List.length_nil] at this
      omega
    · have e (l) : δ.D b.sid (num duty.who.com j) l = 0 := not_not.1 fun h => hd ⟨l, h⟩
      simp only [e, ite_self, add_zero, true_or]
  | test k D h w t a =>
    dsimp only
    exact Sim.ite₂ (fun _ => same _) fun _ => (ht k D h w t a rfl).map fun _ _ _ _ q => ⟨δ.state_set _ _ _ _ q.2, .inl q.1⟩
  | parts k g =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    rename_i V
    refine eqB (plainE (PlainC.mapM (fun k => ?_) _)) fun d => ?_
    · cases g k
      · exact PlainC.pure _
      · exact PlainC.hash _
    cases cc with
    | sum v kk =>
      refine Sim.ite₂ (fun _ => same _) fun h => ?_
      obtain ⟨-, h⟩ := not_not.1 h
      refine eqB (P' := Any) ((Sim.dmapM (R := Eq) _ fun k hk => ?_).mono (fun _ _ h => h)
        fun _ _ _ _ q => ⟨List.forall₂_eq_eq_eq ▸ q.1, q.2⟩) fun o => same _
      have hk := List.mem_range.1 hk
      cases hg : g k with
      | none => exact Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
      | some G =>
        refine Sim.ite₂ (fun _ => pt G (fun i hi ne => ?_) k ?_ _ _) fun _ => Sim.pure fun _ _ _ => ⟨rfl, trivial⟩
        · exact Option.isSome_iff_exists.1 ((sn V rfl i ((h k hk G hg).1 hi)).resolve_left ne)
        · have := V.D.card_le_univ
          rw [Fintype.card_fin] at this
          omega
    | _ => exact same _
  | sums k o =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    cases cc with
    | sum v kk => exact Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | coin k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    cases cc with
    | coin kk => exact eqB (plainE (PlainC.ask (by trivial))) fun _ => go _ fun _ => rfl
    | _ => exact same _
  | vouch k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => ?_
    cases cc with
    | echo kk => exact eqM (tg y) fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
    | _ => exact same _
  | pass k τ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.hash _)) fun y => ?_
    cases cc with
    | echo kk => exact eqB (vd _ _) fun A => Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | message k t σ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.allowed ..)) fun ok => ?_
    cases cc with
    | ask kk => exact Sim.ite₂ (fun _ => go _ fun _ => rfl) fun _ => same _
    | _ => exact same _
  | release k =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.sharing ..)) fun y => ?_
    cases cc with
    | «show» v note kk => exact eqB (tg y) fun _ => Sim.pure fun _ _ _ =>
        ⟨δ.state_ite _ (δ.state_set _ _ _ _ (by rfl)) (δ.state_set _ _ _ _ (by rfl)), .inl rfl⟩
    | tell vv kk =>
      generalize hj : duty.job = job
      cases job with
      | reshare name =>
        refine relB rc ?_
        rintro _ _ (⟨rfl, rfl⟩ | ⟨v', v, rfl, rfl, q⟩)
        · exact same _
        refine eqB (sim_gifts (g := fun l ct w => some (ct, fun k : Fin (5 * 256) => (slice vv l).getD k 0 + nth w k)) hin (fun l => (q l).1)
          fun l hl => hf k name _ rfl hj l ((q l).2 hl)) fun w => ?_
        simp only [bind_map_left]
        exact eqB (plainE (PlainC.hash _)) fun _ => eqB (plainE (PlainC.signGifts ..)) fun _ => Sim.pure fun _ _ _ =>
          ⟨δ.state_ite _ (δ.state_set _ _ _ _ (by rfl)) (δ.state_set _ _ _ _ (by rfl)), .inl rfl⟩
      | _ =>
        simp only [bind_map_left]
        exact eqB (plainE (PlainC.hash _)) fun _ => Sim.pure fun _ _ _ =>
          ⟨δ.state_ite _ (δ.state_set _ _ _ _ (by rfl)) (δ.state_set _ _ _ _ (by rfl)), .inl rfl⟩
    | _ => exact same _
  | take k P τ =>
    (cases halted <;> cases seen) <;> [exact same _; skip; exact same _; exact same _]
    dsimp only
    refine eqB (plainE (PlainC.each fun _ => PlainC.sharing ..)) fun y => ?_
    cases cc with
    | «show» v note kk =>
      refine eqB (vd _ _) fun A => Sim.ite₂ (fun _ => same _) fun _ => ?_
      simp only [bind_map_left]
      refine eqB (plainE (PlainC.hash _)) fun d => ?_
      generalize kk (P.map (· 0)) = ko
      cases ko with
      | store rho t s => exact eqB (plainE (PlainC.hash _)) fun _ => eqB (plainE (PlainC.hash _)) fun _ => Sim.pure fun _ _ _ =>
          ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
      | _ => exact Sim.pure fun _ _ _ => ⟨δ.state_set _ _ _ _ (by rfl), .inl rfl⟩
    | _ => exact same _
  | _ => cases halted <;> cases seen <;> exact same _
/-- Each step of a process that has dealt runs alike on both tables. -/
theorem stepSim (ht : TestSim) : StepSim := fun p π _ δ z₀ T u ω enc mat Γ H E m l₀ mv x b hF hA S hL hx hb => by
  refine sim_step (f := linkedAt z₀ m.state mv) mat Γ H E hF.2.2.2 hA (by decide) S hL hx hb mv rfl ?_ ?_
  · rintro k D h w t a rfl
    exact ht p π δ z₀ T u ω enc mat m l₀ k x b D h w t a hF hA S hL hx hb
  · rintro k a cs rfl hj j hm ct
    refine ⟨?_, fun h => ⟨x, hx, j, hm, rfl, h⟩⟩
    rintro ⟨y, hy, i, hi, e, h⟩
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    have J := (S.procs _ x hx).task.job
    rw [hj] at J
    obtain ⟨⟨_, _, -, N⟩, -⟩ := J
    exact num_injOn N.ok hi hm e ▸ h
end Gyre.Records.Typed.Lifted
