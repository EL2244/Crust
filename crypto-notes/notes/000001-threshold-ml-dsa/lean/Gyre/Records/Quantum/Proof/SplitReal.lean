import Gyre.Records.Quantum.Proof.SplitDraw
import Gyre.Records.Quantum.Proof.Count
import Gyre.Late.Proof.Sum
import Gyre.Engine.Proof.Luck
/-! # The client as a run on one table, and a clash as a collision among looks -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid leaves_bind_all closed_law_bind accepts_eq own_of)
open Gyre.Keyed.Typed.Lifted (Route split_off)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

theorem fixed_closed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prog Empty Nil α) :
    fixed g (closed c) = (lawWith Gyre.Late.nil c ()).map Prod.fst := by
  induction c with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x => exact x.elim
theorem fst_logged (c : Code p π α) (l : Log p π) : Prod.fst <$> logged c l = c := by
  unfold logged
  induction c using Prog.induction_do generalizing l with
  | hp a => rfl
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => rcases x with x | x; swap; cases x; all_goals simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, ih]; rfl
def plainly (z : Seeds p.N π) : (x : Service p.N π ⊕ In p π) → Book p.N π → Prog (In p π) In.Out (Two Service.Reply In.Out x × Book p.N π)
  | .inl x, b => service p.C True True z x b
  | .inr x, b => (·, b) <$> call x
theorem within_eq (z : Seeds p.N π) (c : Code p π α) (b l) : within z c b l = (logged c l).serve (plainly z) b := by
  unfold within; congr 1
instance countableRead (x : In p π) : Countable x.Out := by cases x <;> infer_instance
theorem unfolds : Unfolds := by
  intro p π _ enc mat Γ H E 𝒜 NG N
  rw [chance, Env.Pr, ← mean_ind_true, closed_law_bind, mean_bind]
  refine congrArg _ (mean_congr _ fun z _ => ?_)
  rw [Gyre.Late.closed_mean, mean_lawWith_map, mean_lawWith_serve, Givers.client, mean_lawWith_seq, Gyre.Late.aside_lazy, realAt]
  have key (g : (x : In p π) → x.Out) : mean (fixed g (((𝒜 z.public).serve (Givers.marked enc mat Γ H E z.public) (⟨[], [], [], [], []⟩, False)).serve
      (Gyre.Late.drawing (under Gyre.Late.nil (service p.C True True z))) (.empty, ())))
        (fun r => Common.ind (RealWins H E NG N r.1.1 ⟨r.1.2.1, r.1.2.2⟩)) =
      mean (fixed g ((𝒜 z.public).serve (realHost z enc mat Γ H E) .start)) fun y => Common.ind (RealWins H E NG N y.1 y.2.1) := by
    have e₁ := lawWith_abs (h := Gyre.Late.fixedly g (under Gyre.Late.nil (service p.C True True z))) Prod.fst (h' := fun x b => fixed g (plainly z x b))
      (fun x s => by
        rcases x with x | x
        · show ((lawWith Gyre.Late.nil (service p.C True True z x s.1) ()).map _).map _ = fixed g (service p.C True True z x s.1)
          rw [service_closed (Q := In p π), fixed_closed, PMF.map_comp]; rfl
        · exact PMF.pure_map _ _) ((𝒜 z.public).serve (Givers.marked enc mat Γ H E z.public) (⟨[], [], [], [], []⟩, False)) (.empty, ())
    have e₂ := serve_abs (fun u : Real p π => ((u.1.toState, u.1.mark), u.2.1)) (h := realHost z enc mat Γ H E)
      (h' := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (Givers.marked enc mat Γ H E z.public x u.1).serve (plainly z) u.2) (fun x u => by
        rcases x with x | mv
        · cases x <;> rfl
        · have back : Givers.marked enc mat Γ H E z.public (.inr mv) (u.1.toState, u.1.mark) =
              (fun y => (y.1, y.2.toState, y.2.mark)) <$> Prod.fst <$> logged (driveM enc mat Γ H E z.public mv u.1) u.2.2 := by
            rw [fst_logged, driveM, Functor.map_map]; exact (id_map _).symm
          show _ <$> _ <$> within z _ _ _ = _ <$> (Givers.marked enc mat Γ H E z.public (.inr mv) (u.1.toState, u.1.mark)).serve _ _
          rw [within_eq, back, serve_map, serve_map, Functor.map_map, Functor.map_map, Functor.map_map])
      (𝒜 z.public) .start
    have e₃ := congrArg (mean · fun r => Common.ind (RealWins H E NG N r.1.1 ⟨r.1.2.1, r.1.2.2⟩)) e₁
    rw [mean_map] at e₃
    rw [Gyre.Late.fixed_drawing]
    refine e₃.trans ?_
    rw [← fixed_serve, serve_serve_pair]
    erw [← e₂]
    rw [Gyre.Late.Chain.fixed_map, Gyre.Late.Chain.fixed_map, mean_map, mean_map]
  refine Eq.trans (mean_congr _ fun r _ => ?_) (le_antisymm (Gyre.Late.averaged' _ _ _ _ _ fun g => (key g).le) (Gyre.Late.averaged' _ _ _ _ _ fun g => (key g).ge))
  obtain ⟨⟨⟨name, m, σ⟩, s, mark⟩, t⟩ := r
  dsimp only [RealWins]
  cases s.disk.find? (·.1.name = name) with
  | none => simp [Common.ind]
  | some k =>
    have := accepts_eq H (k.1.rho, E k.1.rho) k.1.t m σ
    dsimp only
    erw [this]; simp [closed]

/-! ## The relay into the game Collide -/
abbrev Spot (p : Setup) (π : Primitives) := Option (In p π)
abbrev Spot.Out : Spot p π → Type | none => Digest | some x => x.Out
instance countableSpot (x : Spot p π) : Countable x.Out := by cases x <;> infer_instance
def Spot.law : (x : Spot p π) → PMF x.Out | none => unif Digest | some x => x.law
def mark : (x : Spot p π) → x.Out → Digest ⊕ In p π
  | none, v => .inl v | some (.hash _), v => .inl v | some x, _ => .inr x
theorem unif_one (d : Digest ⊕ In p π) : (unif Digest).toOuterMeasure {y | Sum.inl y = d} ≤ .ofReal (1 / 2 ^ 512) := by
  rw [← mean_ind]
  refine (mean_unif_set {y | Sum.inl y = d} 1 (Set.encard_le_one_iff.2 fun a b ha hb => Sum.inl.inj (ha.trans hb.symm))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  have c : Fintype.card Digest = 2 ^ 512 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [c, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
theorem spread_mark : Collide.Spread (W := Unit) Spot.law (fun _ => mark (p := p) (π := π)) (1 / 2 ^ 512) := by
  intro _ x x' y' ne
  have none' (x : In p π) (h : ∀ y, mark (some x) y = .inr x) (ne : some x ≠ x') :
      (Spot.law (some x)).toOuterMeasure {y | mark (some x) y = mark x' y'} ≤ .ofReal (1 / 2 ^ 512) := by
    have : {y | mark (some x) y = mark x' y'} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
      rw [Set.mem_setOf, h] at hy
      rcases x' with _ | x'
      · cases hy
      · cases x' <;> cases hy <;> exact ne rfl
    rw [this]; simp
  rcases x with _ | x
  · exact unif_one _
  · cases x with
    | hash => exact unif_one _
    | _ => exact none' _ (fun _ => rfl) ne
/-- A read through any family of calls: a digest is the difference of two values. -/
def shifted {G : Type} {RG : G → Type} (f : (x : Spot p π) → Prog G RG x.Out) : (x : In p π) → Prog G RG x.Out
  | .hash y => do let a : Digest ← f (some (.hash y)); let s : Digest ← f none; pure (a - s)
  | x => f (some x)
theorem shifted_via {G G' : Type} {RG : G → Type} {RG' : G' → Type} (f : (x : Spot p π) → Prog G RG x.Out) (h : (x : G) → Prog G' RG' (RG x)) (x) :
    (shifted f x).via h = shifted (fun y => (f y).via h) x := by cases x <;> simp [shifted]
def route₀ : Route (Spot.Out (p := p) (π := π)) (In.Out (p := p) (π := π)) fun _ : Unit => Digest
  | none => ⟨.inr (), id⟩ | some x => ⟨.inl x, id⟩
theorem fair_none : Gyre.Keyed.Typed.Lifted.Fair In.law (route₀ (p := p) (π := π) none) (Spot.law none) := by
  unfold Gyre.Keyed.Typed.Lifted.Fair route₀ Gyre.Late.both Spot.law; exact PMF.map_id _
theorem fair_some (x : In p π) : Gyre.Keyed.Typed.Lifted.Fair In.law (route₀ (some x)) (Spot.law (some x)) := by
  unfold Gyre.Keyed.Typed.Lifted.Fair route₀ Gyre.Late.both Spot.law; exact PMF.map_id _
theorem fair₀ : ∀ y : Spot p π, Gyre.Keyed.Typed.Lifted.Fair In.law (route₀ y) (Spot.law y) | none => fair_none | some x => fair_some x
theorem lazy_shifted (c : Prog (In p π) In.Out α) (φ : α → ℝ≥0∞) :
    mean (lazy In.law c fun _ => none) φ = mean (lazy Spot.law (c.via (shifted call)) fun _ => none) φ := by
  rw [split_off (X := In p π) (Y := In.Out) (F := Unit) (V := fun _ => Digest) Spot.law In.law
    route₀ (by rintro (_ | x) (_ | y) h <;> simp_all [route₀])
    fair₀]
  refine (mean_const _ _).symm.trans (mean_congr _ fun g _ => ?_)
  let m (x : In p π) : x.Out → x.Out := match x with | .hash _ => fun a : Digest => a - g () | _ => id
  have hm (x : In p π) : (In.law (id x)).map (m x) = x.law := by
    by_cases h : ∃ y, x = .hash y
    · obtain ⟨y, rfl⟩ := h; exact (unif_map_equiv (Equiv.subRight (g () : Digest)) : (unif Digest).map _ = unif Digest)
    · have : m x = id := by 
        cases x with
        | hash y => exact (h ⟨y, rfl⟩).elim
        | _ => rfl
      rw [this]; exact PMF.map_id x.law
  rw [← relabelled _ _ _ _ _ In.law In.law id m c injective_id hm, via_via]
  congr 2
  have := serve_still (fun x => m x <$> call (R := In.Out) x) c ()
  simp only [Functor.map_map] at this
  refine (congrArg (Prod.fst <$> ·) this).trans ?_
  rw [Functor.map_map]
  refine (id_map _).trans (congrArg (c.via ·) (funext fun x => ?_))
  cases x <;> rfl
abbrev Probes (p : Setup) (π : Primitives) := Prog (Probe (Spot p π) ⊕ Empty) (Two (fun c => c.point.Out) Nil)
def probe (b : Bool) (x : Spot p π) : Probes p π x.Out :=
  if b then call (R := Two (fun c : Probe (Spot p π) => c.point.Out) Nil) (.inl (.look x))
  else call (R := Two (fun c : Probe (Spot p π) => c.point.Out) Nil) (.inl (.ask x))
variable (z : Seeds p.N π) (enc : Use × Digest → Bytes) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
section
variable [Inhabited π.kem.EK]
def ansC (x : In p π ⊕ Move p π) (u : Real p π) : Probes p π (Two In.Out (fun _ => Sent p π) x × Real p π) :=
  (realHost z enc mat Γ H E x u).via (shifted (probe x.isRight))
abbrev relayC : Relay (Two (In.Out (p := p) (π := π)) fun _ : Move p π => Sent p π) fun c : Probe (Spot p π) => c.point.Out :=
  ⟨Real p π, Empty, Nil, fun e => e.elim, .start, ansC z enc mat Γ H E⟩
theorem shift_fits (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (a : ℕ) (ha : Law.Calls Sum.isRight 𝒜 a)
    {o : Probe (Spot p π) → Bool} (ho : ∀ x, o (.ask x) = true) :
    (relayC z enc mat Γ H E).Fits Sum.isLeft o (fun _ => true) 𝒜 2 (2 * busy p * a) := by
  refine fits_of_own _ (fun x s hx => ?_) (own_of (d := Sum.isRight) (fun x s hx => ?_) 𝒜 _ a _ ha le_rfl)
  · rcases x with x | mv
    swap
    · cases hx
    cases x with
    | nonce => exact ⟨pure (0 : Digest), trivial, rfl⟩
    | hash y => exact ⟨shifted (probe false) (.hash y), ⟨ho _, by decide, fun _ => ⟨ho _, by decide, fun _ => trivial⟩⟩, rfl⟩
    | _ => exact ⟨_, (show Law.Plain _ (probe false (some _)) 2 from ⟨ho _, by decide, fun _ => trivial⟩), rfl⟩
  · rcases x with x | mv
    · cases hx
    show ((_ <$> within z _ _ _).via _).Calls _ _
    rw [Sum.isRight_inr, Bool.toNat_true, mul_one]
    refine Calls.via (o := fun _ => true) (fun x => ?_) (Calls.map ?_)
    · cases x with
      | hash => exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | _ => exact ⟨one_le_two, fun _ => trivial⟩
    rw [within_eq, ← one_mul (busy p), ← one_mul (busy p)]
    refine Calls.serve (o := Sum.isRight) (fun x b => ?_) (Calls.serve (o := Sum.isRight) (fun x l => ?_) (busy_driveM ..) _) _
    · rcases x with x | x
      · show (service p.C True True z x b).Calls _ _
        rw [service_closed]; exact Busy.closed' _ _
      · exact ⟨le_rfl, fun _ => trivial⟩
    · rcases x with x | x
      · exact ⟨le_rfl, fun _ => trivial⟩
      · cases x <;> exact ⟨le_rfl, fun _ => trivial⟩
end
theorem fixed_leaves' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {c : Prog Z V α} {P : α → Prop}
    (h : Leaves P (c.via fun x => (pure (g x) : Prog Empty Nil _))) : ∀ a ∈ (fixed g c).support, P a := by
  induction c with
  | ret a => intro b hb; rwa [(PMF.mem_support_pure_iff _ _).1 hb]
  | draw l k ih => intro b hb; obtain ⟨a, -, h'⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih a (h a) b h'
  | ask x k ih => exact ih _ h
abbrev Looks (p : Setup) (π : Primitives) := List ((x : Spot p π) × x.Out)
/-- The game's host, on calls of the relay. -/
def looks : (c : Probe (Spot p π) ⊕ Empty) → Looks p π → Prog (Spot p π) Spot.Out (Two (fun c => c.point.Out) Nil c × Looks p π)
  | .inl c, L => Collide.answer c L | .inr e, _ => e.elim
def bothLooks [Inhabited π.kem.EK] (x : In p π ⊕ Move p π) (u : Real p π × Looks p π) := (fun r => (r.1.1, r.1.2, r.2)) <$>
  (ansC z enc mat Γ H E x u.1).serve looks u.2
theorem fst_looks (c : Probes p π α) (L : Looks p π) : Prod.fst <$> c.serve looks L = c.via fun | .inl c => call c.point | .inr e => e.elim := by
  induction c using Prog.induction_do generalizing L with
  | hp a => rfl
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, via_bind, via_sample]
  | hc x k ih =>
    rcases x with x | e
    · simp only [serve_seq, serve_call, looks, Collide.answer, bind_map_left, _root_.map_bind, ih, via_bind, via_call]
    · exact e.elim
theorem aside_empty {G : Type} {RG : G → Type} (c : Prog (G ⊕ Empty) (Two RG Nil) α) (T) :
    Prod.fst <$> c.serve (keeps fun e => e.elim) T = c.via fun | .inl x => call x | .inr e => e.elim := by
  induction c using Prog.induction_do with
  | hp a => rfl
  | hs β q k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih, via_bind, via_sample]
  | hc x k ih =>
    rcases x with x | e
    · simp only [serve_seq, serve_call, keeps, bind_map_left, _root_.map_bind, ih, via_bind, via_call]
    · exact e.elim
theorem serve_shut {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (c : Prog Empty Nil α) (s : σ) :
    (closed c : Prog Q R α).serve h s = (·, s) <$> closed c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
/-- Each listed digest is the difference of two looks. -/
def Looked (g : (x : Spot p π) → x.Out) (l : Log p π) (L : Looks p π) : Prop := ∀ a ∈ l,
  a.2 = (show Digest from g (some (.hash a.1))) - g none ∧ (⟨some (.hash a.1), g _⟩ : (x : Spot p π) × x.Out) ∈ L ∧ (⟨none, g _⟩ : (x : Spot p π) × x.Out) ∈ L
theorem backed_code (g : (x : Spot p π) → x.Out) (c : Code p π α) (b l L) (h : Looked g l L) : Leaves (fun y => Looked g y.1.1.2 y.2)
    ((((within z c b l).via (shifted (probe true))).serve looks L).via fun x => (pure (g x) : Prog Empty Nil _)) := by
  rw [within_eq, logged]
  induction c using Prog.induction_do generalizing b l L with
  | hp a => exact h
  | hs β q k ih => exact fun a => ih a b l L h
  | hc x k ih =>
    rcases x with x | x
    · simp only [serve_seq, serve_call, use, serve_map, plainly, bind_map_left, via_bind, service_through]
      rw [service_closed, serve_shut, via_map, Gyre.Records.via_closed, bind_map_left]
      exact leaves_bind_all _ fun r => ih r.1 r.2 l L h
    · have grow (e) : Looked g l (e :: L) := fun a ha => ⟨(h a ha).1, .tail _ (h a ha).2.1, .tail _ (h a ha).2.2⟩
      cases x with
      | hash y =>
        refine ih _ b (_ :: l) (⟨none, g none⟩ :: ⟨some (.hash y), g _⟩ :: L) fun a ha => ?_
        rcases List.mem_cons.1 ha with rfl | ha
        · exact ⟨rfl, .tail _ (.head _), .head _⟩
        · exact ⟨(h a ha).1, .tail _ (.tail _ (h a ha).2.1), .tail _ (.tail _ (h a ha).2.2)⟩
      | _ => exact ih _ b l _ (grow _)
theorem collides : Collides := by
  intro p π _ z enc mat Γ H E 𝒜 a e he ha rule
  have r := rule Unit _ _ _ (.pure ()) Spot.law (fun _ => mark) (fun _ => relayC z enc mat Γ H E) spread_mark
    fun _ => shift_fits z enc mat Γ H E _ a ha fun _ => rfl
  refine le_trans ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) he).2 r)
  rw [realAt, lazy_shifted, ← mean_ind_eq]
  have e₁ : ((𝒜 z.public).serve (realHost z enc mat Γ H E) .start).via (shifted call) =
      (fun y => (y.1, y.2.1)) <$> (𝒜 z.public).serve (bothLooks z enc mat Γ H E) (.start, []) := by
    rw [via_serve]
    refine (serve_abs Prod.fst (fun x u => ?_) _ (Real.start, [])).symm
    rw [bothLooks, Functor.map_map]
    refine (fst_looks _ u.2).trans ?_
    show ((realHost z enc mat Γ H E x u.1).via _).via _ = _
    rw [via_via]
    refine congrArg ((realHost z enc mat Γ H E x u.1).via ·) (funext fun y => (shifted_via ..).trans (congrArg (shifted · y) (funext fun w => ?_)))
    cases x.isRight <;> rfl
  have e₂ : ((fun _ => ()) <$> (relayC z enc mat Γ H E).run (𝒜 z.public)).serve Collide.answer [] =
      (fun y => ((), y.2.2)) <$> (𝒜 z.public).serve (bothLooks z enc mat Γ H E) (.start, []) := by
    rw [serve_map, Relay.run, aside]
    erw [aside_empty]
    rw [serve_via]
    refine (congrArg (fun h => _ <$> serve h _ []) (?_ : _ = looks (p := p) (π := π))).trans ?_
    · funext x s; rcases x with x | e; exacts [serve_call .., e.elim]
    rw [serve_map, serve_serve_pair]
    simp only [Functor.map_map]; rfl
  refine Gyre.Late.averaged' _ _ _ _ _ fun g => ?_
  rw [e₁, Gyre.Late.Chain.fixed_map, mean_map]
  show _ ≤ mean ((PMF.pure ()).bind fun _ => fixed g (_ >>= _)) _
  rw [PMF.pure_bind]
  show _ ≤ mean (fixed g (((fun _ => ()) <$> (relayC z enc mat Γ H E).run (𝒜 z.public)).serve Collide.answer [] >>= fun r => pure _)) _
  rw [e₂, bind_map_left, bind_pure_comp, Gyre.Late.Chain.fixed_map, mean_map]
  refine mean_ind_mono _ fun y hy hc => (@decide_eq_true_iff _ (_)).2 ?_
  have B : Looked g y.2.1.2.2 y.2.2 := fixed_leaves' g (P := fun y => Looked g y.2.1.2.2 y.2.2) (by
    rw [via_serve]
    refine Gyre.Late.leaves_serve (I := fun u : Real p π × Looks p π => Looked g u.1.2.2 u.2) (fun x u hu => ?_) _ fun _ h => by cases h
    rcases x with x | mv
    · cases x <;> exact hu
    · show Leaves _ ((_ <$> ((_ <$> within z _ _ _).via _).serve _ _).via _)
      simp only [via_map, serve_map, Functor.map_map]
      exact Gyre.Late.leaves_seq (backed_code z g _ _ _ _ hu) fun _ h => h) y hy
  obtain ⟨u, hu, h | ⟨v, hv, ne, h⟩⟩ := hc
  · exact ⟨_, (B u hu).2.1, _, (B u hu).2.2, by simp, congrArg Sum.inl (sub_eq_zero.1 ((B u hu).1.symm.trans h))⟩
  · refine ⟨_, (B u hu).2.1, _, (B v hv).2.1, by simpa using ne, congrArg Sum.inl (sub_left_injective ((B u hu).1.symm.trans (h.trans (B v hv).1)))⟩
end Gyre.Records.Typed.Lifted
