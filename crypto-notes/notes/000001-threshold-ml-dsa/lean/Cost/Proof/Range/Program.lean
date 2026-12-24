import Cost.Proof.Range.Certs
import Cost.Proof.Nilas.Top
/-! # The lattice solvers as programs -/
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
open Short (Mem memory hostBy Few closing)
open Cost.Nilas (left beside lowCode writes_mono ends_and ring_made drawn_made world_made ex_bind' aside_beside)
variable {F : Form} {α' : Type}

theorem move_le (g W : ℕ) : hostFee F W (simFees F (above g) (2 ^ 31 + toll g (2 ^ 15) + 0) W 0) + 60 + W ≤
    (F.N + 8) * F.Λ * 2 ^ 33 + 2 ^ 42 + F.L * (2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13)) + ((F.N + 2) * F.Λ + 2 ^ 8) * (2 ^ 10 * g) + 2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W := by
  have e : 3 * above g + 2 ^ 14 = 9 * g + 114688 := by simp only [above]; omega
  have a := toll_times 9 114688 g (W + 2 ^ 15); have b := toll_times 9 114688 g (2 ^ 13); have c := toll_times 3 (2 ^ 15) g (W + 2 ^ 19)
  have d := toll_mono g (show W + 2 ^ 15 ≤ W + 2 ^ 19 by omega); have d' := toll_mono g (show 2 ^ 15 ≤ W + 2 ^ 19 by omega)
  have f := Nat.mul_le_mul_left F.L (show 2 ^ 30 + 4 * toll (9 * g + 114688) (2 ^ 13) ≤ 2 ^ 31 + 2 ^ 6 * toll g (2 ^ 13) by omega)
  simp only [hostFee, simFees, signFee, e]
  have h : ((F.N + 2) * F.Λ + 2 ^ 6) * (2 ^ 32 + 2 ^ 8 * above g + 0) = (F.N + 2) * F.Λ * (2 ^ 32 + 2 ^ 23) + 2 ^ 6 * (2 ^ 32 + 2 ^ 23) + 768 * (((F.N + 2) * F.Λ) * g) + 49152 * g := by
    simp only [above]; ring
  have i : ((F.N + 2) * F.Λ + 2 ^ 8) * (2 ^ 10 * g) = 1024 * (((F.N + 2) * F.Λ) * g) + 262144 * g := by ring
  have j : (F.N + 8) * F.Λ = (F.N + 2) * F.Λ + 6 * F.Λ := by ring
  rw [h, i, j]; simp only [above] at *; omega
theorem move_le' (g W : ℕ) : hostFee F W (simFees F (above g) (2 ^ 31 + toll g (2 ^ 15) + 0) W 0) + 60 + W ≤ perMove F g W + 0 :=
  (move_le g W).trans (by unfold perMove; omega)
theorem room_lt (n u : ℕ) : n * cellBits + 1 < (n + 1) * cellBits + (u + 1) * 2 ^ 18 ∧
    u * 2 ^ 18 + 1 < (n + 1) * cellBits + (u + 1) * 2 ^ 18 - (n * cellBits + 1) - 1 := by
  have cb : cellBits = 32768 := rfl
  rw [Nat.add_mul n]; omega
theorem start_le (a b n : ℕ) : a + 2 ^ 41 + b + n * 2 ^ 30 + 2 ^ 25 + 2 ^ 18 + 0 ≤ 2 ^ 42 + a + b + n * 2 ^ 31 := by omega
variable [hF : Fine F]
variable (F) in
/-- The steps of a lattice solver, from the first and last steps for the one signer and the desk of the simulation. -/
def latticePlays (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U) (g W : ℕ) (sis : Bool) (first : Instance → Prog (bare g).Q (bare g).R ((Rho × Mat) × Mem (one F).cap))
    (last : Bytes × List Sig → Mem (one F).cap → Prog (bare g).Q (bare g).R α') (desk : Mat → Ring F → Rep (Shown F.G × Drawn F)) : Base F.G Instance _ (Plain F.G) α' where
  σ := ((Rho × Mat) × Ring F) × (State F.G × Shown F.G × Drawn F) × Mem (one F).cap
  first i := onH (toH F) (first i) >>= fun y =>
    (fun k : Ring F => ((y.1, fun j => (k j).1), (y.1, k), (.empty, fun _ => none, fun _ => none), y.2)) <$> each F.N fun _ => (stock F.L).keygen.via (toH F)
  host y s := (fun r => (r.1, s.1, r.2)) <$> whole E τ g sis s.1.1 s.1.2 y s.2
  last y s := onH (toH F) (last (y.msg, y.sigs) s.2.2)
  S s w := ∃ m d u t, w = pair m (pair d (pair u t)) ∧ memory s.2.2 m ∧ desk s.1.1.2 s.1.2 s.2.1.2 d ∧ world s.1.1 u ∧ state W s.2.1.1 t
variable [Data α']
theorem lattice_cert (hH : HostCode F) (hS : SimCode F) (hL : HeldLaw F) (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U) (sis : Bool) {a b : Code}
    {first : (g : ℕ) → Instance → Prog (bare g).Q (bare g).R ((Rho × Mat) × Mem (one F).cap)}
    {last : (g : ℕ) → Bytes × List Sig → Mem (one F).cap → Prog (bare g).Q (bare g).R α'} (sa : a.size ≤ 15000000) (sb : b.size ≤ 50000)
    (h : ∀ g i, Ex (bare g).library 0 (bare g).port (code i) (first g i) (both (sized (2 ^ 18)) memory) a (F.n * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11)))
    (h' : ∀ g y s w, memory s w → Ex (bare g).library 0 (bare g).port (pair (code y) w) (last g y s) (sized 50000) b (closing (bare g) y.2.length (code y).size)) :
    ∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧ ∃ desk, ∀ g W, let P := latticePlays F E τ g W sis (first g) (last g) desk
      (∃ n₀ f out, Cert (wire (Plain F.G) g (long g)) M P Move.isHash (Fit W) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ (fun _ => f)
        (fun y => queryFee g (code y)) out (fun _ => (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18) ∧ Budget F g W 0 n₀ f out) ∧ (∀ s t, P.S s t → Laid F.G t) ∧
      ∀ A i, Ladder.Same (aside Side.law (P.run A i))
        (onH call (first g i >>= fun y => (toOne E A τ y.1).serve (hostBy (bare g) (one F) sis) y.2 >>= fun r => last g r.1 r.2)) := by
  obtain ⟨-, hN₁, hN, hU, hn, hΛ, -⟩ := hF.out
  have hN' : F.N < 2 ^ 32 := by omega
  obtain ⟨desk, start, sim, s₁, s₂, split, begins, plays⟩ := hS E τ
  obtain ⟨play, hosts, s₃⟩ := hH
  have : Sized a 15000000 := ⟨sa⟩; have : Sized b 50000 := ⟨sb⟩; have : Sized start (2 ^ 18) := ⟨s₁⟩; have : Sized sim (2 ^ 21) := ⟨s₂⟩; have : Sized play (2 ^ 18) := ⟨s₃⟩
  have : Sized (signerCode F sis) 31000 := ⟨(Short.size_hostCode _ _).trans (by
    have := Sized.out (c := (Short.enc_made (small (F := F)).2.1).code)
    have := Sized.out (c := (Short.point_made (small (F := F)).2.1 (small (F := F)).2.2.1).code); omega)⟩
  let M : Reduction := ⟨.comp (.comp (.comp (.pair (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .fst (.comp (ring_made F.N hN').code (.comp .snd .fst))))
        (.pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.pair (.comp start (.pair .snd (.comp .snd .fst))) (.pair .snd (.num 0)))))
      (.pair .id (.comp world_made.code (.comp .fst (.comp .snd .fst))))) (.pair .id (drawn_made F.N hN').code)) (.pair .id a), tableAns,
    .comp (.pair (.comp .fst (.comp .fst (.comp .fst .snd))) (.pair (.comp .snd .snd) (.pair (.comp .snd (.comp .fst .snd))
        (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .snd (.comp .fst (.comp .fst .snd)))))))
      (.pair .id (.comp (.serve (.serve play sim) (lowCode (signerCode F sis)))
        (.pair (.pair (.pair .fst (.comp .snd (.comp .snd .snd))) (.comp .fst (.comp .snd .snd))) (.comp .fst .snd)))),
    .comp b (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .fst .snd))⟩
  refine ⟨M, ?_, by unfold M lowCode; exact Sized.out.trans (by decide +kernel), rfl, desk, fun g W => ?_⟩
  · unfold M lowCode
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  intro P
  let fee (Γ Γ' : ℕ) := hostFee F W (simFees F (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ') W Γ)
  have move (Γ Γ' : ℕ) (y : Move F.G) (s) (t : Val) (hy : ¬ y.isHash) (hb : Fit W y) (hs : P.S s t) : Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code y) t)
      (P.host y s) (fun r z => (both (sized (wide F)) P.S r z ∧ Shows y r.1) ∧ ∃ i j, i * Γ + j * Γ' ≤ fee Γ Γ' + 2 ∧ (cellTable F.r.b).Writes keyBits t.snd.fst.fst z.snd.snd.fst.fst (i * 2 ^ 19) ∧
        (Shape.table (num 0) slot).Writes keyBits t.fst.fst z.snd.fst.fst (j * 60000)) M.host (fee Γ Γ' + 60) := ⟨by
    obtain ⟨m, d, u, w, rfl, p₁, p₂, p₃, p₄⟩ := hs
    have one := ex_serve (plays (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ') W Γ s.1.1.2 s.1.2 d.fst)
      (host_shows (hosts W _ s.1.1 u s.2.1.1 w y hy hb.1 hb.2 p₃ p₄)).out (k := 0) ⟨p₂, 0, (Nat.zero_mul _).symm, still _ _⟩
    have two := ex_serve (low_hosts (V := F.view) sis Γ' m.fst) (one.left (fun r => (r.1.1, r.1.2, r.2)) (P' := fun r z e => Shows y r.1 ∧ sized (wide F) r.1 z.1.fst.fst ∧
        state W r.2.1 z.1.fst.snd ∧ desk s.1.1.2 s.1.2 r.2.2 z.1.snd ∧ ∃ i, (cellTable F.r.b).Writes keyBits d.fst z.1.snd.fst (i * 2 ^ 19) ∧ z.2 + e + i * Γ ≤ fee Γ Γ' + 1)
      (by rintro a z e ⟨y, j, _, ⟨⟨⟨q₁, q₂⟩, q₀⟩, q₃⟩, q₄, ⟨q₅, i, rfl, q₆⟩, q₇⟩; exact ⟨q₀, q₄ ▸ q₁, q₄ ▸ q₂, q₅, i, q₆, by simp only [fee]; omega⟩))
      (k := 0) (s := s.2.2) ⟨p₁, 0, (Nat.zero_mul _).symm, still _ _⟩
    change Sim _ _ _ _
      (Prog.bind (Prog.bind (Prog.bind (run lib (.serve (.serve play sim) _) (pair (pair (pair (code y) (pair u w)) d) m)) _) _) _)
    simp only [P, latticePlays, whole]; rw [Functor.map_map]
    refine (((two.right' _).right' _).right' _).left _ ?_
    rintro r _ e ⟨_, ⟨_, ⟨z, ⟨z₁, j₁, _, ⟨q₀, q₁, q₂, q₅, i, q₆, q₇⟩, q₈, ⟨q₉, j, rfl, q₁₀⟩, q₁₁⟩, rfl⟩, rfl⟩, rfl⟩
    rw [← q₈] at q₁ q₂ q₅ q₆
    exact ⟨⟨⟨⟨q₁, _, _, _, _, rfl, q₉, q₅, p₃, q₂⟩, q₀⟩, i, j, by omega, q₆, q₁₀⟩, by simp only; omega⟩⟩
  have opening (i : Instance) : Ex lib 0 (wire (Plain F.G) g (long g)) (code i) (P.first i) (both (sized (wide F)) P.S) M.first
      (F.n * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) + F.N * 2 ^ 30 + 2 ^ 25) :=
    (ex_bind' (ex_onH (h g i)) fun y => Ex.mapBy ((drawn_made F.N hN').spec F.L _ _ _ _ _) fun f =>
      (evAfter (c' := .comp .fst (.comp .snd .fst)) (k := 5) (world_made.spec lib y.a.1) (by rw [← y.ok.1.1]; rfl)).keep fun z p => by
        let v := pair (pair (pair (code i) y.w) f.w) z
        have ks := evAfter (v := v) (c' := .comp .snd .fst) (k := 3) ((ring_made F.N hN').spec lib F.L f.a f.w f.ok) rfl
        have dk := evAfter (v := v) (c' := .pair .snd (.comp .snd .fst)) (k := 5) (begins y.a.1 f.a z f.w p f.ok) rfl
        have kf : Ev lib v (List.ofFn f.a) (fun l w => sized (F.N * (2 ^ 18 + 1) + 1) (l.map (·.1)) w) (.comp .fst (.comp (ring_made F.N hN').code (.comp .snd .fst))) (F.N * 1000 + 206) := by
          obtain ⟨k, n₁, r₁, k₁, l₁⟩ := ks.out
          exact ⟨k.fst, n₁ + 1 + 1, by rw [run, r₁]; rfl, k₁.1, by omega⟩
        refine ((((⟨y.w.fst, _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ w => w = y.w.fst) (.comp .fst (.comp .snd (.comp .fst .fst))) 7).two kf).two
          ((⟨y.w.snd, _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ w => w = y.w.snd) (.comp .snd (.comp .snd (.comp .fst .fst))) 7).two
            (dk.two (⟨pair z (num 0), _, rfl, rfl, le_rfl⟩ : Ev lib v () (fun _ w => w = pair z (num 0)) (.pair .snd (.num 0)) 3)))).as ?_).le (by omega : _ ≤ F.N * 1000 + 2 ^ 24 + 500)
        rintro _ ⟨_, _, rfl, ⟨_, k, rfl, rfl, k₁⟩, _, _, rfl, rfl, d, _, rfl, d₁, rfl⟩
        refine ⟨⟨?_, ?_⟩, _, _, _, _, rfl, y.ok.2, d₁.1, p, state_empty _⟩
        · change pair y.w.fst k = pair (code y.a.1) (code (List.ofFn fun j => (f.a j).1)); rw [y.ok.1.1, k₁.1, List.map_ofFn]; rfl
        · have := y.ok.1.2; have := k₁.2; have := Nat.mul_le_mul_left (F.N + 1) (show 2 ≤ F.Λ + 2 by omega)
          change y.w.fst.size + k.size + 1 ≤ (F.N + 1) * (F.Λ + 2) * 2 ^ 18; omega).mono (fun _ _ => id) (by omega)
  refine ⟨⟨_, fee 0 0 + 60, fun y => closing (bare g) y.sigs.length (code y).size + (code y).size + 50020, ⟨opening,
    fun y s t hy ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _⟩, hd, _⟩ => by
      obtain ⟨t₁, rest, rfl, c₁⟩ := split _ _ _ _ hd
      subst e e'
      refine ⟨tableQuery g s.2.1.2 s.2.2.2.1 y, ?_, table_ex (V := F.view) h1 c₁.1 y hy⟩
      simp only [P, latticePlays, query_served E τ sis s.1.1 s.1.2 y hy s.2 c₁.2.2.1, Functor.map_map]; rfl,
    fun y s t hy hb hs => ?_,
    fun y s t ⟨m, d, u, w, e, hm, _⟩ => by
      subst e
      have sz : (code (y.msg, y.sigs)).size ≤ (code y).size := by
        change _ ≤ _ + (_ + (_ + (_ + (code (y.msg, y.sigs)).size + 1) + 1) + 1) + 1; omega
      refine ((ex_onH (h' g (y.msg, y.sigs) s.2.2 m hm)).after (k := 13) rfl).mono (fun _ _ u => ⟨u.1, by have := u.2; omega⟩) ?_
      have := Nat.mul_le_mul_left (bare g).slope sz
      have := Nat.mul_le_mul_left (y.sigs.length + 1) (show Short.perSig (bare g) (code (y.msg, y.sigs)).size ≤ Short.perSig (bare g) (code y).size by unfold Short.perSig; omega)
      have := Nat.mul_le_mul_left y.sigs.length (show 330100 + 2 * (code (y.msg, y.sigs)).size ≤ 330100 + 2 * (code y).size by omega)
      unfold closing; dsimp only; omega,
    fun s t ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _, _, h4⟩, hd, _⟩ => ?_⟩, 0, start_le _ _ _, move_le' g W, fun y m o u u' => ?_⟩,
    fun s t ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _⟩, hd, _⟩ => ?_, fun A i => ?_⟩
  · let B := fee 0 0 + 3
    have lin (Γ Γ' : ℕ) : fee Γ Γ' = fee 0 0 + ((F.N + 2) * F.Λ + 128) * Γ + Γ' := by simp only [fee, hostFee, simFees]; ring
    have far := Ends.mono (P' := fun r _ => (tables F.r.b).Writes keyBits t r.1.snd (((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19)) (by
        rintro r - ⟨⟨z, ⟨-, i, j, l, wr, -⟩, -⟩, j', l', wr'⟩
        have few : i ≤ (F.N + 2) * F.Λ + 128 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := B) (by
          rw [lin] at l; rw [Nat.succ_mul]; simp only [B] at *; omega))
        exact ⟨60001, by beta_reduce; omega, ⟨60000, by decide, writes_mono wr' (by omega), trivial⟩, ((F.N + 2) * F.Λ + 128) * 2 ^ 19 + 1, by beta_reduce; omega,
          ⟨_, Nat.lt_succ_self _, writes_mono wr (Nat.mul_le_mul_right _ few), trivial⟩, trivial⟩)
      (Nilas.ends_and (ends_of (move B 0 y s t hy hb hs) 0) (F' := fun r => ∃ j ≤ 1, (Shape.table (num 0) slot).Writes keyBits t.fst.fst r.1.snd.fst.fst (j * 60000))
        (Ends.mono (fun r _ ⟨_, ⟨_, i, j, l, _, wr⟩, _⟩ => ⟨j, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := B) (by rw [lin] at l; simp only [B] at *; omega)), wr⟩)
          (ends_of (move 0 B y s t hy hb hs) 0)))
    rw [run_library] at far
    exact ⟨(Sim.alongside (ρ := 2 ^ 17) (move 0 0 y s t hy hb hs).out 0 far).mono fun _ _ _ ⟨⟨⟨⟨a, b⟩, _⟩, c⟩, d⟩ => ⟨⟨a, b, d⟩, c⟩⟩
  · obtain ⟨t₁, rest, rfl, c₁⟩ := split _ _ _ _ hd
    subst e e'
    have n₁ : #{e | s.2.1.2.1 e ≠ none} ≤ F.U * F.N * F.Λ := (card_le_univ _).trans (by simp [Nat.mul_assoc])
    exact ⟨F.n * cellBits + 1, (room_lt _ _).1, ⟨_, Nat.lt_succ_self _, (h1.mono (h4.trans ((card_le_univ _).trans (Fintype.card_fin _).le))).2.2.2, trivial⟩,
      F.U * F.N * F.Λ * 2 ^ 18 + 1, (room_lt _ _).2, ⟨_, Nat.lt_succ_self _, writes_mono c₁.2.2.2 (Nat.mul_le_mul_right _ n₁), trivial⟩, trivial⟩
  · rw [Nat.zero_add]
    have a := toll_ge g (40000 + 4 * o); have b := toll_ge g 0
    have c : toll g (40000 + 4 * o + 1088) + 6 * toll g (0 + 1088) ≤ 8 * toll g (o + 2 ^ 19) := by
      unfold toll; rw [Nat.mul_left_comm 6, Nat.mul_left_comm 8, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have d := Nat.mul_le_mul_left (bare g).slope u'
    rw [Nat.mul_add, Nat.mul_left_comm (bare g).slope] at a
    have e : 2 * (Short.perSig (bare g) (code y).size + (330100 + 2 * (code y).size) + 9000000 + (code y).size + 50020) ≤ 2 ^ 31 + 2 ^ 9 * o + 2 ^ 4 * toll g (o + 2 ^ 19) := by
      unfold Short.perSig; omega
    refine le_trans ?_ (Nat.mul_le_mul (show y.sigs.length + 1 ≤ (m + 1) ^ 2 by nlinarith) e)
    unfold closing; nlinarith
  · obtain ⟨t₁, rest, rfl, c₁⟩ := split _ _ _ _ hd
    exact ⟨tbl, _, t₁, rest, _, _, _, e' ▸ e, h1, c₁.2.1⟩
  · let B (y : (Rho × Mat) × Mem (one F).cap) := Prod.fst <$> (before E τ A y.1).serve held fun _ => none
    refine .trans (.of_eq (.trans (congrArg (aside _) ?_) (aside_beside Side.law (onH call (first g i)) B
      (fun _ x s => onH call (hostBy (bare g) (one F) sis x s)) (·.2) fun _ r => onH call (last g r.1 r.2)))) ?_
    swap
    · refine .trans (.right _ fun y => .left (Prog.Same.serve (toOne_eq E τ A y.1 ▸ (hL _ (before E τ A y.1)).symm) _ _) _) (.of_eq ?_)
      exact ((Common.via_bind ..).trans (congrArg _ (funext fun y => (Common.via_bind ..).trans (congrArg (· >>= _) (Common.via_serve ..))))).symm
    simp only [Plays.run, P, latticePlays, B, onH_left, LawfulMonad.bind_assoc, bind_map_left]
    refine congrArg _ (funext fun y => .trans ?_ (congrArg (· >>= _) (before_served E τ sis A y.1 y.2)).symm)
    simp only [LawfulMonad.bind_assoc, bind_map_left]
    refine congrArg _ (funext fun k => ?_)
    rw [serve_beside (fun c : (Rho × Mat) × Ring F => whole E τ g sis c.1 c.2), bind_map_left]
open Short (firstBy keySource sisSource lastKey lastSis keySource_made sisSource_made lastKey_made lastSis_made Ranges)
omit [Data α'] hF in
theorem first_le (cap g : ℕ) : cap * 2 ^ 36 + 2 ^ 40 + 433000000 + 925000000000 + 8192 * (bare g).fix + 8192 * 390 * (bare g).slope ≤
    cap * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) := by
  have a := (bare g).slope_le 390
  have b : (bare g).fix = g * 2 := by simp only [Oracles.fix, bare]
  change _ ≤ g * (390 / 1088 + 1) + 390 at a
  rw [toll, b]; generalize cap * 2 ^ 36 = x; omega
omit [Data α'] hF in
theorem one_ranges [hF : Roomy F] : Ranges F.r.widths (one F).B (one F).cap := by
  have fit : (one F).Fit F.r.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) := (ShortLived.rowsFit F.r hF.out.1 F.n).1
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, hB, few⟩ := Short.row_sizes hF.out.1 hF.out.2.2.2.2.1
  exact ⟨⟨fit.widths.2.1, z1, fit.widths.2.2.1, z2⟩, ⟨z3, z4, z5, z6⟩, ⟨z7, z8⟩, fit.widths.2.2.2.2.2, hB, few⟩
omit [Data α'] in
theorem latticeCert (hH : HostCode F) (hS : SimCode F) (hL : HeldLaw F) : LatticeCert F := fun E τ => by
  have rg := one_ranges (F := F)
  obtain ⟨-, -, -, -, -, -, -, -, hB, few⟩ := Short.row_sizes hF.out.1 hF.out.2.2.2.2.1
  have : Short.Few F.n := ⟨few⟩
  have side := Common.Ladder.sideOracles _ _ (Side.law (G := F.G))
  have self (g) {β : Type} (p : P β) : onH call (p.via (bare g).hash) = p := (onH_hash ..).trans (Common.via_self p)
  obtain ⟨K, sK, sK', eK, dK, hK⟩ := lattice_cert (α' := Prop) hH hS hL E τ false
    (first := fun g => firstBy (bare g) (one F).B (keySource (bare g) F.r.widths)) (last := fun g => lastKey (S := one F) (bare g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((Short.first_made _ _ hB _).spec (bare g) _ _ ((keySource_made Short.keyCode rg).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => (lastKey_made _).spec (bare g) (one F) rfl
  obtain ⟨S, sS, sS', eS, dS, hS⟩ := lattice_cert (α' := World.Target) hH hS hL E τ true
    (first := fun g => firstBy (bare g) (one F).B (sisSource (bare g) F.r.widths)) (last := fun g => lastSis (S := one F) (bare g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((Short.first_made _ _ hB _).spec (bare g) _ _ ((sisSource_made (W := F.r.widths) Short.hintCode few).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => lastSis_made.spec (bare g) (one F)
  refine ⟨⟨K, sK, sK', eK, fun g W => ?_⟩, S, sS, sS', eS, fun g W => ?_⟩
  · obtain ⟨⟨n₀, f, out, C, B⟩, laid, law⟩ := hK g W
    refine ⟨_, n₀, f, out, C, B, laid, fun A => .trans (mlwe_same (W := .rom) fun a t => ?_).symm (side.2.1 _ _).symm⟩
    refine (law A (a, t)).trans (.trans ?_ (.of_eq (self g _)))
    exact Nilas.same_via (Short.first_same _ (a, t) _ _ fun x => by
      rw [keySource, bind_map_left, Short.keptBy_eq]
      exact .right _ fun y => Short.served false _ (a, t) x (t + Common.image a.2 y.1, y.2) fun o s hs => by
        rw [Short.lastKey_eq (Short.spread x.2) y.2, hs]; rfl) _
  · obtain ⟨⟨n₀, f, out, C, B⟩, laid, law⟩ := hS g W
    refine ⟨_, n₀, f, out, C, B, laid, fun A => .trans (stmsis_same (W := .rom) fun a t => ?_).symm (side.2.2.2.1 _ _ _).symm⟩
    refine (law A (a, t)).trans (.trans ?_ (.of_eq (self g _)))
    exact Nilas.same_via (Short.first_same _ (a, t) _ _ fun x => by
      rw [sisSource, bind_map_left, Short.keptBy_eq]
      exact .right _ fun y => Short.served true _ (a, t) x (t, y) fun o s hs => by rw [Short.lastSis_eq (Short.spread x.2) y, hs]; rfl) _
/-- A lattice solver with its certificate meets the conditions of the claim. -/
theorem lattice_runs [Nonempty α'] [Faithful α'] {M : Reduction} (e : M.ans = tableAns) {g : ℕ} {x : Caps} {P : Base F.G Instance _ (Plain F.G) α'} {n₀ f out}
    (C : Cert (wire (Plain F.G) g (long g)) M P Move.isHash (Fit x.w) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ (fun _ => f)
      (fun y => queryFee g (code y)) out (fun _ => (F.n + 1) * cellBits + (F.U * F.N * F.Λ + 1) * 2 ^ 18)) (B : Budget F g x.w 0 n₀ f out) (laid : ∀ s t, P.S s t → Laid F.G t)
    {A : Adversary F.G} (hA : Capped A x) : let L := library g (long g)
    Runs (Plain F.G) L M Instance α' A (steps F g x) (fun _ => true) 2 (Reads F (Plain F.G) g L M x) ∧ ∀ i, Ladder.Same (P.run A i) ((around (Plain F.G) L M Instance α').run A i) := by
  intro L
  have D := runs_of (ok := Reads F (Plain F.G) g L M x) C B (fun _ _ _ => le_rfl) (fun s t hs q v => by
    obtain ⟨tbl, rest, u, rest', hs', n, T, rfl, h1, h2⟩ := laid s t hs
    have holds := tables_hold (rest := rest) (rest' := rest') (hs := hs') h1 h2
    exact ⟨q, fun a => wired_hash e h1 holds, kept_hash e h1 holds, fun a => wired_commit ⟨(small (F := F)).1, (small (F := F)).2.1⟩ e holds, v⟩) hA
  refine ⟨⟨costs_mono D.1 (by omega), ?_⟩, fun i => same_of_close' (D.2 i (size_instance i))⟩
  exact pointwise_marked _ _ (m := anyCall) (e ▸ plain_table) (e ▸ show tableAns.simple by decide) fun _ _ => rfl
end Cost.Range
