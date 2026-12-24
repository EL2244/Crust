import Cost.Proof.Range.Kept
import Cost.Proof.Range.Lasts
import Cost.Proof.Range.Shared
import Cost.Proof.Nilas.Plain
/-! # The solver of MSIS and the forger -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Circuit Shape
open Cost.Nilas (left beside drawn_made world_made ex_bind' aside_beside aside_mid ex_lib lays_called wired_of run_asks)
variable {F : Form} {g : ℕ} {M : Reduction} {E : Library}

/-! ## Queries -/
def route : Code := .ite (.comp .fst .fst) (.pair (.num 1) .fst) .fst
def plainAns : Code := .comp .ask route
def eufAns : Code := .comp .ask (.pair (.num 0) route)
instance plainAns_sized : Sized plainAns 30 := ⟨by decide +kernel⟩
instance eufAns_sized : Sized eufAns 30 := ⟨by decide +kernel⟩
theorem run_route (E : Library) : ∀ j < 2, ∀ v s : Val, ∃ w k, (below j (known v)).Holds w ∧ k ≤ 8 ∧ run E route (pair (pair (num j) v) s) = pure (w, k)
  | 0, _, v, s => ⟨pair (num 0) v, 3 + 1 + 1, ⟨rfl, rfl⟩, by decide, run_else rfl rfl⟩
  | 1, _, v, s => ⟨pair (num 1) (pair (num 1) v), 3 + 4 + 1, ⟨rfl, rfl, rfl⟩, le_rfl, run_then (x := num 1) rfl (by simp) rfl⟩
theorem lays_route {Λ a} : ∀ j < 2, ∀ t z, Lays Λ a g route (node (node (known (num j)) t) z) (below j t) 8 (fun _ => 0) fun _ => .all
  | 0, _, t, z => ((lays_free lays_fst lays_fst).zero lays_fst).mono (by omega) (fun _ => le_rfl) fun _ => Need.sub_all _
  | 1, _, t, z => (Nilas.Lays.pos one_ne_zero (lays_free lays_fst lays_fst) ((lays_num (k := 1)).pair lays_fst)).mono (by decide) (fun _ => le_rfl) fun _ => Need.sub_all _
theorem passes_plain (e : M.ans = plainAns) (s : Val) : Passes g E M id s := fun j hj =>
  ⟨fun v => let ⟨w, k, a, b, c⟩ := run_route E j hj v s; ⟨w, k + w.size + 1, a, by omega, by rw [e]; exact run_asks c⟩, fun Λ a t x hx =>
    wired_of rfl e (lays_free (lays_route j hj t _) (lays_called hx)) fun d => by omega⟩
theorem passes_euf (e : M.ans = eufAns) (s : Val) : Passes g E M (node (known (num 0))) s := fun j hj => ⟨fun v => by
    obtain ⟨w, k, a, b, c⟩ := run_route E j hj v s
    refine ⟨pair (num 0) w, 1 + k + 1 + (pair (num 0) w).size + 1, ⟨rfl, a⟩, by omega, ?_⟩
    rw [e]; refine run_asks ?_
    rw [run]; change Prog.bind (run _ route _) _ = _; rw [c]; rfl, fun Λ a t x hx => by
    have h := ((lays_num (L := Λ) (a := a) (g := g) (k := 0)).pair (lays_route j hj t (known s))).mono le_rfl (n' := fun _ => 0) (fun _ => le_rfl) fun _ => Need.sub_all _
    rw [show Shape.both (known (num 0)) (below j t) = node (known (num 0)) (below j t) by unfold Cost.Nilas.below; split_ifs <;> rfl] at h
    exact wired_of rfl e (lays_free h (lays_called hx)) fun d => by omega⟩
section
variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ x, Data (R' x)] {more : Val → ℕ}
theorem ask_wire {ρ : ℕ} (y : Q') : Ex lib 0 (wireAt ρ R' g more) (code y) (call (R := R') y) (sized ρ) .ask ((code y).size + toll g (code y).size + more (code y)) :=
  ⟨Sim.ask (J := wireAt ρ R' g more) (x := y) rfl fun r u hu => Sim.ret ⟨hu, by change (code y).size + (0 + (toll g (code y).size + more (code y))) ≤ _; omega⟩⟩
end
theorem long_h (v : Val) : long g (pair (num 0) v) = 0 := if_neg (by simp [Val.fst])
theorem long_le (v : Val) : long g v ≤ 61 * g := by unfold long; split_ifs <;> omega
theorem signed_left (ζ) (v : Val) : signed g ζ (pair (num 0) v) = long g v := if_neg (by simp [Val.fst])
theorem toll_twice (g n : ℕ) : toll g (n + 2) + n + 3000 ≤ toll (2 * g + 2 ^ 11) n := by
  have := Nat.mul_le_mul_left g (show (n + 2) / 1088 + 2 ≤ 2 * (n / 1088 + 2) by omega)
  simp only [toll, Nat.add_mul (2 * g), Nat.mul_assoc 2 g, Nat.mul_left_comm g 2] at *; omega
theorem toll_short {n : ℕ} (h : n < 1088) : toll g n = 2 * g := by rw [toll, Nat.div_eq_of_lt h, Nat.mul_comm]
/-- The query as a call of H or of G. -/
def queried {G : Setting} {Q' : Type} {R' : Q' → Type} (lo : (z : Bytes ⊕ Side G) → Prog Q' R' (Plain G z)) : (y : Move G) → Prog Q' R' y.Reply
  | .hash x => lo (.inl x) | .commit e op => lo (.inr (.g e op)) | .ask .. | .sign .. => pure none
theorem playing_query {Q' : Type} {R' : Q' → Type} (lo : (z : Bytes ⊕ Side F.G) → Prog Q' R' (Plain F.G z)) (sg a) (y : Move F.G) (hy : y.isHash) (s) :
    playing lo sg a y s = (·, s) <$> queried lo y := by
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  all_goals exact (bind_bind ..).trans (bind_bind ..)

/-! ## The laws -/
section
variable {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem still_served {X : Type} {Y : X → Type} {f : (x : X) → Prog Q R (Y x)} {f' : (x : X) → Prog Q' R' (Y x)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ}
    (e : ∀ x, (f x).serve h s = (·, s) <$> f' x) (p : Prog X Y β) : (p.via f).serve h s = (·, s) <$> p.via f' := by
  induction p with
  | ret _ => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    change (f x >>= _).serve h s = _ <$> (f' x >>= _)
    rw [Common.serve_seq, e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
variable {sh : (z : Q ⊕ Side F.G) → Prog Q' R' (Two R Side.Ans z)} {h : Bytes → Prog Q R Out}
  {lo : (z : Bytes ⊕ Side F.G) → Prog Q' R' (Plain F.G z)} {sg : Party F.G × Bytes → Prog Q' R' (Option Sig)}
theorem hash_held {G : Setting} {sh : (z : Q ⊕ Side G) → Prog Q' R' (Two R Side.Ans z)} {lo : (z : Bytes ⊕ Side G) → Prog Q' R' (Plain G z)} (e : ∀ x, (h x).via (fun y => sh (.inl y)) = lo (.inl x)) (p : P β) (K : KeptAt G) :
    (((p.via RangeKeys.hash).via (apart h)).serve heldP K).via sh = (·, K) <$> p.via fun x => lo (.inl x) := by
  rw [Common.via_serve, Common.via_via]
  refine still_served (fun x => ?_) p
  change (((h x).via fun y => call (R := Two R Point.Ans) (Sum.inl y)).bind .ret).serve _ K = _
  rw [Sim.bind_ret, ← e]
  exact still_served (fun y => (Common.serve_call ..).trans ((Common.via_map sh (call (R := Two R Side.Ans) (.inl y)) (·, K)).trans (congrArg _ (Common.via_call ..)))) _
theorem played_held (A : Mat) {G : (x : Asked F) → Prog (Q ⊕ Point F.G) (Two R Point.Ans) (RangeKeys.Below F.G x)} (e : ∀ x, (h x).via (fun y => sh (.inl y)) = lo (.inl x))
    (e' : ∀ z, sh (.inr z) = lo (.inr z)) (eG : ∀ y, G (.inl y) = (real A y).via (apart h)) (eS : ∀ y K, ((G (.inr y)).serve heldP K).via sh = (·, K) <$> sg y)
    (p : Prog (Asked F) (RangeKeys.Below F.G) β) (K : Kept F) : ((p.via G).serve heldP K).via sh = (p.via (realOn A)).serve (bottom lo sg) K := by
  rw [Common.serve_via, Common.serve_via, Common.via_serve]
  refine congrArg (p.serve · K) (funext fun y => funext fun K => ?_)
  rcases y with y | y
  · rw [eG, realOn, Common.serve_via, Common.serve_via, Common.via_serve]
    refine congrArg ((real A y).serve · K) (funext fun z => funext fun K => .trans ?_ (Common.serve_call ..).symm)
    rcases z with x | ⟨l, op⟩ | l
    · exact (congrArg (fun p => (Prog.serve heldP p K).via sh) (Sim.bind_ret _).symm).trans ((hash_held e (call x) K).trans (congrArg _ (Common.via_call ..)))
    · exact (congrArg (Prog.via sh) (Common.serve_call ..)).trans ((Common.via_map ..).trans (congrArg _ ((Common.via_call ..).trans (e' _))))
    · refine (congrArg (Prog.via sh) (Common.serve_call ..)).trans ?_
      simp only [heldP, keptAt, bottom, drawing]; cases K (.coins l) <;> rfl
  · exact (eS y K).trans (Common.serve_call (bottom lo sg) (.inr y) K).symm
open Common.Ladder in
theorem win_le {H : (x : Q) → σ → PMF (R x × σ)} {T : Prop} : ∀ {p : Prog Q R Prop}, Leaves (· → T) p → ∀ s, Common.Ladder.win H p s ≤ Common.Ladder.win H (pure T) s := fun {p} l s => by
  by_cases t : T
  · rw [win_pure, if_pos t]; exact win_le_one ..
  · induction p generalizing s with
    | ret a => exact (win_pure H a s).trans_le (by rw [if_neg fun x => t (l x)]; exact zero_le)
    | draw q k ih => exact (win_sample_bind H q k s).trans_le ((ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b (l b) s) _).trans (by
        rw [win_pure, if_neg t]; simp))
    | ask x k ih => exact (win_bind H (call x) k s).trans_le ((ENNReal.tsum_le_tsum fun r : R x × σ => mul_le_mul_right ((ih r.1 (l r.1) r.2).trans_eq
        (by rw [win_pure, if_neg t])) _).trans (by simp))
end

/-! ## The first step and the moves -/
abbrev Desk (F : Form) := ((Rho × Mat) × Ring F) × State F.G × Kept F
def begin (a : Rho × Mat) (k : Ring F) : ((Rho × Mat) × Keys F.G) × Desk F := ((a, fun i => (k i).1), (a, k), .empty, fun _ => none)
variable [hF : Fine F]
variable (F) in
theorem begin_made : Made 200 fun c => ∀ E W a (k : Ring F) u w, world a u → table keyPair k w → Ev E (pair u w) (begin a k) (both (sized (wide F)) (desk W)) c 30000 := by
  have n := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun E W a k u w h h' => ?_, ?_⟩
  · have p := ev_store (f := fun i => (k i).1) n (evTable (E := E) (v := pair u w) (N := 128) (hn := up_num n) (r := asCode) (s := fun _ => asCode) (e₀ := ⟨rfl⟩) (f := fun i => (k i).1)
      (h := fun i => (ev_get (Short.ev_sf h') (ev_snd i.ok)).comp (c' := .fst) fun z (q : keyPair _ z) => (⟨_, _, rfl, congrArg Val.fst q.1, le_rfl⟩ : Ev E z (k i.a).1 asCode _ 1)))
    refine (((Nilas.code_pair (rd (x := a) (.comp .fst .fst) 3 h.1) p).two (⟨pair u (pair (num 0) (pair w (num 0))), _, rfl, rfl, le_rfl⟩ :
      Ev E (pair u w) () (fun _ z => z = pair u (pair (num 0) (pair w (num 0)))) (.pair .fst (.pair (.num 0) (.pair .snd (.num 0)))) 7)).as
      fun _ ⟨_, _, e, x, y⟩ => ?_).le (by decide +kernel)
    subst e x y
    refine ⟨⟨rfl, ?_⟩, h, state_empty W, h', fun _ => get_zero _⟩
    have := size_seed a; have : (code (α := Fin F.N → Instance) fun i => (k i).1).size ≤ F.N * (2 ^ 18 + 1) + 1 := Nilas.size_fn fun i => size_instance _
    have : (F.N + 1) * 2 * 2 ^ 18 ≤ wide F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    change (code a).size + (code (α := Fin F.N → Instance) fun i => (k i).1).size + 1 ≤ _; omega
  · exact Sized.out.trans (by decide +kernel)
/-- On (the code of a party and a string, the table of keys): the key signs by the code c. -/
abbrev byKey (c : Code) : Code := .comp c (.pair (.comp .snd (ap .get .snd (.comp .fst .fst))) (.comp .snd .fst))
theorem byKey_ex {Q' : Type} {R' : Q' → Type} {J : Port Q' R'} {k : Ring F} {u : Val} (h : table keyPair k u) (y : Party F.G × Bytes) {c n} {p : Prog Q' R' (Option Sig)}
    (hc : Ex lib 0 J (pair (code (k y.1).2) (code y.2)) p (sized (2 ^ 16)) c n) : Ex lib 0 J (pair (code y) u) p (sized (2 ^ 17)) (byKey c) (n + 40) := by
  have := size_party y.1
  exact (hc.after (k := 1 + 3 + 1 + 2 * (code y.1).size + 1 + 1 + 1 + 3 + 1) (by
    rw [show code (k y.1).2 = (u.get (code y.1).path).snd from congrArg Val.snd (h y.1).1.symm]; rfl)).mono (fun _ _ => sized_le (by decide)) (by omega)
abbrev twice (g : ℕ) : ℕ := 2 * g + 2 ^ 11
theorem move_fits (g W z : ℕ) : hostFee F W (realFees F W (twice g) (63 * g + 2000) (2 ^ 30 + 2 ^ 24) (signFee (twice g) F.L W + z + 2 * g + W + 300)) + 60 + W ≤
    (F.N + 8) * F.Λ * 2 ^ 32 + 2 ^ 42 + F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + ((F.N + 2) * F.Λ + 2 ^ 8) * (2 ^ 10 * g) + 2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W + z := by
  have t (c n : ℕ) : toll (2 * g + c) n = 2 * toll g n + c * (n / 1088 + 2) := by simp only [toll]; ring
  have d := toll_mono g (show W + 2 ^ 15 ≤ W + 2 ^ 19 by omega)
  have dv : 1088 * ((W + 2 ^ 15) / 1088) ≤ W + 2 ^ 15 := Nat.mul_div_le ..
  have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (twice g) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by rw [twice, t]; omega)
  have key : ∀ N Λ φ φ' a b c e γ₁ γ₂ n : ℕ, φ = 63 * g + 1627391952 → φ' = 1091567616 + N * 2 ^ 28 → e ≤ c → a ≤ b → 1088 * n ≤ W + 2 ^ 15 →
      γ₁ = 2 * a + 2 ^ 11 * (n + 2) → γ₂ = 2 * a + 2 ^ 12 * (n + 2) →
      ((N + 2) * Λ + 2 ^ 6) * φ + Λ * φ' + (86 * (2 ^ 30 + 2 ^ 24) + 2 ^ 34) + (e + 2 ^ 29 + 4 * γ₁ + 2 ^ 4 * W + z + 2 * g + W + 300 + W + 2 ^ 10) + 4 * γ₂ +
        (N + 2) * Λ * 2 ^ 24 + 2 ^ 41 + 2 ^ 12 * W + 60 + W ≤ (N + 8) * Λ * 2 ^ 32 + 2 ^ 42 + c + ((N + 2) * Λ + 2 ^ 8) * (2 ^ 10 * g) + 2 ^ 7 * b + 2 ^ 14 * W + z := by
    intro N Λ φ φ' a b c e γ₁ γ₂ n h₁ h₂ h₃ h₄ h₅ h₆ h₇
    subst h₁ h₂
    ring_nf
    generalize N * Λ * g = u; generalize Λ * g = v; generalize N * Λ = x; omega
  exact key F.N F.Λ _ _ _ _ _ _ _ _ _ (by simp only [realFees]; omega) (by simp only [realFees]; omega) f d dv (t ..)
    ((congrArg (toll · _) (show 2 * g + 2 ^ 11 + 2 ^ 11 = 2 * g + 2 ^ 12 by omega)).trans (t ..))
theorem move_fits' (g W z : ℕ) : hostFee F W (realFees F W (twice g) (63 * g + 2000) (2 ^ 30 + 2 ^ 24) (signFee (twice g) F.L W + z + 2 * g + W + 300)) + 60 + W ≤
    perMove F g W + z := (move_fits g W z).trans (by unfold perMove; omega)
omit hF in
theorem size_g [Roomy F] (e : Fin F.U × Fin F.N × Fin F.Λ) (op : Fin 17 → Fq) : (code (1, e, op)).size ≤ 975 := by
  have := size_label e; have := size_op op; change Nat.size 1 + 1 + ((code e).size + (code op).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
end Cost.Range
