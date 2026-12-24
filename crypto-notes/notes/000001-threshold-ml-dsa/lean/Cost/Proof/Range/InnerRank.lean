import Cost.Proof.Range.Inner
/-! # Lattice solvers for the session of a given rank -/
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
open RangeKeys.Lists (ranked toRank blank)
open Short (Mem memory hostBy Few closing)
open Cost.Nilas (left beside lowCode writes_mono world_made ex_bind' aside_beside)
variable {F : Form} {h : F.pre = []} {α' : Type}

section
variable (E : Fin (F.bare h).G.f ↪ Party (F.bare h).G) (j : ℕ)
def rankBelow (A : Mat) : (x : Need (F.bare h).G ⊕ Party (F.bare h).G × Bytes) → Ranked (F.bare h).G →
    Prog _ (LowsAt (F.bare h).G) (RangeKeys.Below (F.bare h).G x × Ranked (F.bare h).G)
  | .inl y, s => rankHost E j A y s | .inr _, s => pure (some (), s)
/-- The three hosts as one. -/
def rankWhole (g : ℕ) (sis : Bool) (a : Rho × Mat) (y : Move (F.bare h).G) (s : (State (F.bare h).G × Ranked (F.bare h).G) × Mem (one F).cap) :
    Prog _ (Plain (F.bare h).G) (y.Reply × (State (F.bare h).G × Ranked (F.bare h).G) × Mem (one F).cap) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (host a y s.1.1).serve (rankBelow E j a.2) s.1.2).serve (underAt (F.bare h) g sis) s.2
theorem rank_query {g} (sis : Bool) (a) (y : Move (F.bare h).G) (hy : y.isHash) (s) (hs : ∀ e, s.1.2.2.1 e ≠ none → s.1.2.2.2 (.sealed e) ≠ none) :
    rankWhole E j g sis a y s = (·, s) <$> tableQuery g s.1.2.2 s.2.2.1 y := by
  obtain ⟨⟨st, o, L, T⟩, m⟩ := s
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  · have e : underAt (F.bare h) g sis (.inl (.hash x)) m = (·, m) <$> onH (toAt _) ((bare g).overlay m.2.1 x) := (onH_left _).trans (Common.via_map ..)
    change (fun r => (r.1.1, r.1.2, r.2)) <$> (underAt (F.bare h) g sis (.inl (.hash x)) m >>= fun r => pure ((r.1, st, o, L, T), r.2)) = _
    rw [e]; simp only [_root_.map_bind, bind_map_left, map_pure, bind_pure_comp, Functor.map_map]; rfl
  · have e₀ : rankWhole E j g sis a (.commit e op) ((st, o, L, T), m) =
        (fun r => (r.1.1.1, (st, o, r.1.1.2, r.1.2), r.2)) <$> ((answerG e op L).serve held T).serve (underAt (F.bare h) g sis) m := by
      simp only [rankWhole, host, Common.serve_map, Common.serve_call, rankBelow, rankHost, simulated, Functor.map_map]
      exact (congrArg _ (Common.serve_map ..)).trans (Functor.map_map ..)
    rw [e₀, commit_served (V := F.bare h) sis e op L T m hs, Functor.map_map]
/-- The reduction before its own oracles are drawn aside. -/
def rankInner (A : Mat) : (x : Need (F.bare h).G ⊕ Party (F.bare h).G × Bytes) → List (Fin F.U) × Shown (F.bare h).G →
    Lower (F.bare h).G (RangeKeys.Below (F.bare h).G x × List (Fin F.U) × Shown (F.bare h).G)
  | .inl y, L => (fun r => (r.1, ranked L.1 y, r.2)) <$> simulated E A (ranked L.1 y)[j]? y L.2 | .inr _, L => pure (some (), L)
theorem toRank_eq (A : Adversary (F.bare h).G) (a : Rho × Mat) : toRank E A j a = aside (V := ShortLived.Move.Reply) Own.law
    ((fun r => (r.1.1.msg, r.1.1.sigs)) <$> ((A (a, fun _ => ())).serve (host a) .empty).serve (rankInner E j a.2) ([], fun _ => none)) := by
  refine congrArg (aside _) (.trans (congrArg (Prog.bind · _) (each_pure ((), ()) F.N)) (congrArg (Prog.bind · _) (congrArg (Prog.serve · _ _) (funext fun x => ?_))))
  cases x <;> rfl
theorem rank_held {β : Type} (A : Mat) (p : Prog _ (RangeKeys.Below (F.bare h).G) β) : ∀ o L T, (p.serve (rankInner E j A) (o, L)).serve held T =
    (fun r => ((r.1, r.2.1, r.2.2.1), r.2.2.2)) <$> p.serve (rankBelow E j A) (o, L, T) := by
  induction p with
  | ret _ => exact fun _ _ _ => rfl
  | draw l k ih => exact fun o L T => congrArg _ (funext fun b => ih b o L T)
  | ask x k ih =>
    intro o L T
    change Prog.serve held (rankInner E j A x (o, L) >>= _) T = _ <$> (rankBelow E j A x (o, L, T) >>= _)
    rw [Common.serve_seq, _root_.map_bind]
    rcases x with y | y
    · simp only [rankInner, rankBelow, rankHost, Common.serve_map, bind_map_left]
      exact congrArg _ (funext fun r => ih _ _ _ _)
    · exact ih _ o L T
end
variable [Roomy F]
omit [Roomy F] in
theorem sim_fee {G : Setting} (g W : ℕ) (y : Move G) : moveFee F W (simFees F (above g) (2 ^ 31 + toll g (2 ^ 15) + 0) W 0) y + 60 + W ≤ kindFee F g W y := by
  cases y <;> simp only [moveFee, kindFee] <;> try omega
  rename_i x
  have e : 3 * above g + 2 ^ 14 = 9 * g + 114688 := by simp only [above]; omega
  have a := toll_times 9 114688 g (W + 2 ^ 15); have c := toll_times 3 (2 ^ 15) g (W + 2 ^ 19)
  have d := toll_mono g (show W + 2 ^ 15 ≤ W + 2 ^ 19 by omega); have d' := toll_mono g (show 2 ^ 15 ≤ W + 2 ^ 19 by omega)
  have f := Nat.mul_le_mul_left (lots F x) (show 2 ^ 32 + 2 ^ 8 * above g + 0 ≤ 2 ^ 33 + 2 ^ 10 * g by simp only [above]; omega)
  have key : ∀ u u' v a b c d t : ℕ, u ≤ u' → 1088 * a ≤ 1088 * (9 * c) + 114688 * (W + 32768 + 2176) → 1088 * b ≤ 1088 * (3 * d) + 32768 * (W + 524288 + 2176) → c ≤ d → t ≤ d →
      u + 64 * (4294967296 + 256 * (3 * g + 32768)) + v * 34359738368 + (274877906944 + (2147483648 + t) + 8192 * (3 * g + 32768) + 2 * b + 16 * W) + 4 * a + 2199023255552 + 4096 * W + 60 + W ≤
      u' + v * 68719476736 + 4398046511104 + 262144 * g + 128 * d + 16384 * W := by intros; omega
  refine le_trans (le_of_eq ?_) (key _ _ _ _ _ _ _ _ f a c d d')
  simp only [actFee, simFees]
  rw [Nat.add_mul (lots F x), e]; simp only [above]; ring
/-- The steps of a lattice solver, from the first and last steps for the one signer. -/
def innerRank (E : Fin (F.bare h).G.f ↪ Party (F.bare h).G) (j g W : ℕ) (sis : Bool)
    (first : Instance → Prog (bare g).Q (bare g).R ((Rho × Mat) × Mem (one F).cap)) (last : Bytes × List Sig → Mem (one F).cap → Prog (bare g).Q (bare g).R α') :
    Base (F.bare h).G Instance _ (Plain (F.bare h).G) α' where
  σ := (Rho × Mat) × (State (F.bare h).G × Ranked (F.bare h).G) × Mem (one F).cap
  first i := (fun y => ((y.1, fun _ => ()), y.1, (.empty, [], fun _ => none, fun _ => none), y.2)) <$> onH (toAt _) (first i)
  host y s := (fun r => (r.1, s.1, r.2)) <$> rankWhole E j g sis s.1 y s.2
  last y s := onH (toAt _) (last (y.msg, y.sigs) s.2.2)
  S s w := ∃ m d u t, w = pair m (pair d (pair u t)) ∧ memory s.2.2 m ∧ rankDesk (.plain _) E s.1.2 s.2.1.2 d ∧ ctx (F.bare h) s.1 u ∧ state W s.2.1.1 t
variable [Data α']
theorem rank_cert (E : Fin (F.bare h).G.f ↪ Party (F.bare h).G) (j : ℕ) (hj : j < 2 ^ 64) (sis : Bool) {a b : Code}
    {first : (g : ℕ) → Instance → Prog (bare g).Q (bare g).R ((Rho × Mat) × Mem (one F).cap)}
    {last : (g : ℕ) → Bytes × List Sig → Mem (one F).cap → Prog (bare g).Q (bare g).R α'} (sa : a.size ≤ 15000000) (sb : b.size ≤ 50000)
    (h₁ : ∀ g i, Ex (bare g).library 0 (bare g).port (code i) (first g i) (both (sized (2 ^ 18)) memory) a (F.n * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11)))
    (h₂ : ∀ g y s w, memory s w → Ex (bare g).library 0 (bare g).port (pair (code y) w) (last g y s) (sized 50000) b (closing (bare g) y.2.length (code y).size)) :
    ∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧ ∀ g W, let P := innerRank E j g W sis (first g) (last g)
      (∃ n₀ f out, Cert (wire (Plain (F.bare h).G) g (long g)) M P Move.isHash (Asking W) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ f
        (fun y => queryFee g (code y)) out (fun s => (F.n + 1) * cellBits + (#{e | s.2.1.2.2.1 e ≠ none} + 1) * 2 ^ 18) ∧ Within F g W n₀ f out) ∧
      (∀ s t, P.S s t → Laid (F.bare h).G t) ∧ ∀ A i, Ladder.Same (aside Side.law (P.run A i))
        (onH call (first g i >>= fun y => (toRank E A j y.1).serve (hostBy (bare g) (one F) sis) y.2 >>= fun r => last g r.1 r.2)) := by
  have : Sized a 15000000 := ⟨sa⟩; have : Sized b 50000 := ⟨sb⟩
  have : Sized (signerCode F sis) 31000 := ⟨(Short.size_hostCode _ _).trans (by
    have := Sized.out (c := (Short.enc_made (small (F := F)).2.1).code)
    have := Sized.out (c := (Short.point_made (small (F := F)).2.1 (small (F := F)).2.2.1).code); omega)⟩
  let play := (asking_made F).code
  let sim := (rankCode (.plain (F.bare h)) j hj).code
  let M : Reduction := ⟨.comp (.comp (.pair (.comp .fst .snd) (.pair (.comp .snd .fst) (.pair (.comp (deskCode (V := F.bare h) E) (.pair (.comp .fst (.comp .snd .snd)) (.num 0)))
        (.pair (.comp .snd .snd) (.num 0))))) (.pair .id (.comp (opening_made h).code .fst))) a, tableAns,
    .comp (.pair (.comp .fst (.comp .fst (.comp .fst .snd))) (.pair (.comp .snd .snd) (.pair (.comp .snd (.comp .fst .snd))
        (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .snd (.comp .fst (.comp .fst .snd)))))))
      (.pair .id (.comp (.serve (.serve play sim) (lowCode (signerCode F sis)))
        (.pair (.pair (.pair .fst (.comp .snd (.comp .snd .snd))) (.comp .fst (.comp .snd .snd))) (.comp .fst .snd)))),
    .comp b (.pair (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))) (.comp .fst .snd))⟩
  refine ⟨M, ?_, by unfold M lowCode play sim; exact Sized.out.trans (by decide +kernel), rfl, fun g W => ?_⟩
  · unfold M lowCode play sim
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  intro P
  let fee (Γ Γ' : ℕ) (y : Move (F.bare h).G) := moveFee F W (simFees F (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ') W Γ) y
  have move (Γ Γ' : ℕ) (κ l x) (s) (t : Val) (hb : Fit W (.ask κ l x : Move (F.bare h).G)) (hs : P.S s t) : Ex lib 0 (wire (Plain (F.bare h).G) g (long g)) (pair (code (.ask κ l x : Move (F.bare h).G)) t)
      (P.host (.ask κ l x) s) (fun r z => (both (sized (wide F)) P.S r z ∧ Shows (.ask κ l x) r.1) ∧ ∃ i j, i * Γ + j * Γ' ≤ fee Γ Γ' (.ask κ l x) + 2 ∧
        (cellTable F.r.b).Writes keyBits t.snd.fst.fst z.snd.snd.fst.fst (i * 2 ^ 19) ∧
        (Shape.table (num 0) slot).Writes keyBits t.fst.fst z.snd.fst.fst (j * 60000)) M.host (fee Γ Γ' (.ask κ l x) + 60) := ⟨by
    obtain ⟨m, d, u, w, rfl, p₁, p₂, p₃, p₄⟩ := hs
    have one := ex_serve ((rankCode (.plain (F.bare h)) j hj).spec E (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ') W Γ s.1.2 d.fst)
      ((asking_made F).spec W _ s.1 u s.2.1.1 w κ l x hb p₃ p₄).out (k := 0) ⟨p₂, 0, (Nat.zero_mul _).symm, still _ _⟩
    have two := ex_serve (low_hosts (V := F.bare h) sis Γ' m.fst) (one.left (fun r => (r.1.1, r.1.2, r.2)) (P' := fun r z e => Shows (.ask κ l x) r.1 ∧ sized (wide F) r.1 z.1.fst.fst ∧
        state W r.2.1 z.1.fst.snd ∧ rankDesk (.plain _) E s.1.2 r.2.2 z.1.snd ∧ ∃ i, (cellTable F.r.b).Writes keyBits d.fst z.1.snd.fst (i * 2 ^ 19) ∧ z.2 + e + i * Γ ≤ fee Γ Γ' (.ask κ l x) + 1)
      (by rintro a z e ⟨y, j, _, ⟨⟨⟨q₁, q₂⟩, q₀⟩, q₃⟩, q₄, ⟨q₅, i, rfl, q₆⟩, q₇⟩; exact ⟨q₀, q₄ ▸ q₁, q₄ ▸ q₂, q₅, i, q₆, by simp only [fee, moveFee]; omega⟩))
      (k := 0) (s := s.2.2) ⟨p₁, 0, (Nat.zero_mul _).symm, still _ _⟩
    change Cost.Sim _ _ _ _
      (Prog.bind (Prog.bind (Prog.bind (run lib (.serve (.serve play sim) _) (pair (pair (pair (code (.ask κ l x : Move (F.bare h).G)) (pair u w)) d) m)) _) _) _)
    simp only [P, innerRank, rankWhole]; rw [Functor.map_map, host_ask, Common.serve_via]
    simp only [Common.serve_call]
    refine (((two.right' _).right' _).right' _).left _ ?_
    rintro r _ e ⟨_, ⟨_, ⟨z, ⟨z₁, j₁, _, ⟨q₀, q₁, q₂, q₅, i, q₆, q₇⟩, q₈, ⟨q₉, j, rfl, q₁₀⟩, q₁₁⟩, rfl⟩, rfl⟩, rfl⟩
    rw [← q₈] at q₁ q₂ q₅ q₆
    exact ⟨⟨⟨⟨q₁, _, _, _, _, rfl, q₉, q₅, p₃, q₂⟩, q₀⟩, i, j, by omega, q₆, q₁₀⟩, by simp only; omega⟩⟩
  have opening (i : Instance) : Ex lib 0 (wire (Plain (F.bare h).G) g (long g)) (code i) (P.first i) (both (sized (wide F)) P.S) M.first
      (F.n * 2 ^ 36 + 2 ^ 41 + 2 ^ 14 * toll g (2 ^ 11) + 2 ^ 25) :=
    (ex_chain (k := fun y => pure _) (m' := 2 ^ 24 + 6000000) (ex_onH (h₁ g i)) fun y w hw => Nilas.ex_pure (((evAfter (v := w) (c' := .fst) (k := 1) ((opening_made h).spec y.1)
      (by rw [← hw.1.1]; rfl)).keep fun z p => by
        have dk := evAfter (v := pair w z) (c' := .pair (.comp .fst (.comp .snd .snd)) (.num 0)) (k := 7) (desk_start (K := .plain _) E y.1 z.snd.fst (num 0) p.2.1) rfl
        exact (((rd (r := fun _ t => t = z.fst) (x := ()) (.comp .fst .snd) 3 rfl).two ((rd (r := fun _ t => t = w.snd) (x := ()) (.comp .snd .fst) 3 rfl).two (dk.two
          (rd (r := fun _ t => t = pair z.snd (num 0)) (x := ()) (.pair (.comp .snd .snd) (.num 0)) 5 rfl)))).as fun _ ⟨_, _, e₁, a₁, _, _, e₂, a₂, _, _, e₃, d₁, a₃⟩ => by
            subst e₁ e₂ e₃ a₁ a₂ a₃
            exact ⟨p.1, _, _, _, _, rfl, hw.2, ⟨num 0, ⟨List.nodup_nil, rfl, fun _ => get_zero _⟩, d₁.1⟩, p.2, state_empty _⟩).le (show _ ≤ 2 ^ 24 + 100 by omega)).le (by omega))).mono (fun _ _ => id) (by omega)
  refine ⟨⟨_, fun y => fee 0 0 y + 60, fun y => closing (bare g) y.sigs.length (code y).size + (code y).size + 50020, ⟨opening,
    fun y s t hy ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _⟩, ⟨_, _, hd⟩, _⟩ => by
      subst e e'
      refine ⟨tableQuery g s.2.1.2.2 s.2.2.2.1 y, ?_, hd.1 ▸ table_ex h1 hd.2.1.1 y hy⟩
      simp only [P, innerRank, rank_query E j sis s.1 y hy s.2 hd.2.1.2.2.1, Functor.map_map]; rfl,
    fun y s t hy hb hs => ?_,
    fun y s t ⟨m, d, u, w, e, hm, _⟩ => by
      subst e
      have sz : (code (y.msg, y.sigs)).size ≤ (code y).size := by
        change _ ≤ _ + (_ + (_ + (_ + (code (y.msg, y.sigs)).size + 1) + 1) + 1) + 1; omega
      refine ((ex_onH (h₂ g (y.msg, y.sigs) s.2.2 m hm)).after (k := 13) rfl).mono (fun _ _ u => ⟨u.1, by have := u.2; omega⟩) ?_
      have := Nat.mul_le_mul_left (bare g).slope sz
      have := Nat.mul_le_mul_left (y.sigs.length + 1) (show Short.perSig (bare g) (code (y.msg, y.sigs)).size ≤ Short.perSig (bare g) (code y).size by unfold Short.perSig; omega)
      have := Nat.mul_le_mul_left y.sigs.length (show 330100 + 2 * (code (y.msg, y.sigs)).size ≤ 330100 + 2 * (code y).size by omega)
      unfold closing; dsimp only; omega,
    fun s t ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _, _, h4⟩, ⟨_, _, hd⟩, _⟩ => ?_⟩, 0, by omega, fun y => sim_fee g W y, fun y m o u u' => ?_⟩,
    fun s t ⟨m, d, u, w, e, ⟨tbl, pw, dw, e', h1, _⟩, ⟨_, _, hd⟩, _⟩ => ⟨tbl, pair pw dw, d.fst, d.snd, pair u w, _, _, by rw [e, e', ← hd.1], h1, hd.2.1.2.1⟩, fun A i => ?_⟩
  · obtain _ | _ | ⟨κ, l, x⟩ | ⟨i, m⟩ := y
    · exact absurd rfl hy
    · exact absurd rfl hy
    swap
    · exact absurd rfl (hb.2 i m)
    let B := fee 0 0 (.ask κ l x) + 3
    have most : lots F x ≤ (F.N + 2) * F.Λ := by cases x <;> simp only [lots] <;> nlinarith
    have lin (Γ Γ' : ℕ) : fee Γ Γ' (.ask κ l x) = fee 0 0 (.ask κ l x) + (lots F x + 128) * Γ + Γ' := by simp only [fee, moveFee, actFee, simFees]; ring
    have far := Ends.mono (P' := fun r _ => (tables F.r.b).Writes keyBits t r.1.snd (((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19)) (by
        rintro r - ⟨⟨z, ⟨-, i, j, l, wr, -⟩, -⟩, j', l', wr'⟩
        have few : i ≤ lots F x + 128 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := B) (by
          rw [lin] at l; rw [Nat.succ_mul]; simp only [B] at *; omega))
        exact ⟨60001, by beta_reduce; omega, ⟨60000, by decide, writes_mono wr' (by omega), trivial⟩, ((F.N + 2) * F.Λ + 128) * 2 ^ 19 + 1, by beta_reduce; omega,
          ⟨_, Nat.lt_succ_self _, writes_mono wr (Nat.mul_le_mul_right _ (by omega)), trivial⟩, trivial⟩)
      (Nilas.ends_and (ends_of (move B 0 κ l x s t hb.1 hs) 0) (F' := fun r => ∃ j ≤ 1, (Shape.table (num 0) slot).Writes keyBits t.fst.fst r.1.snd.fst.fst (j * 60000))
        (Ends.mono (fun r _ ⟨_, ⟨_, i, j, l, _, wr⟩, _⟩ => ⟨j, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := B) (by rw [lin] at l; simp only [B] at *; omega)), wr⟩)
          (ends_of (move 0 B κ l x s t hb.1 hs) 0)))
    rw [run_library] at far
    exact ⟨(Sim.alongside (ρ := 2 ^ 17) (move 0 0 κ l x s t hb.1 hs).out 0 far).mono fun _ _ _ ⟨⟨⟨⟨a, b⟩, _⟩, c⟩, d⟩ => ⟨⟨a, b, d⟩, c⟩⟩
  · subst e e'
    exact ⟨F.n * cellBits + 1, (room_lt _ _).1, ⟨_, Nat.lt_succ_self _, (h1.mono (h4.trans ((card_le_univ _).trans (Fintype.card_fin _).le))).2.2.2, trivial⟩,
      _, (room_lt _ _).2, ⟨_, Nat.lt_succ_self _, hd.2.1.2.2.2, trivial⟩, trivial⟩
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
  · let B (y : (Rho × Mat) × Mem (one F).cap) := Prod.fst <$> ((fun r => (r.1.1.msg, r.1.1.sigs)) <$>
      ((A (y.1, fun _ => ())).serve (host y.1) .empty).serve (rankInner E j y.1.2) ([], fun _ => none)).serve held fun _ => none
    refine .trans (.of_eq (.trans (congrArg (aside _) ?_) (aside_beside Side.law (onH call (first g i)) B
      (fun _ x s => onH call (hostBy (bare g) (one F) sis x s)) (·.2) fun _ r => onH call (last g r.1 r.2)))) ?_
    swap
    · refine .trans (.right _ fun y => .left (Prog.Same.serve (toRank_eq E j A y.1 ▸ (heldAt _ _ _).symm) _ _) _) (.of_eq ?_)
      exact ((Common.via_bind ..).trans (congrArg _ (funext fun y => (Common.via_bind ..).trans (congrArg (· >>= _) (Common.via_serve ..))))).symm
    simp only [Plays.run, P, innerRank, B, onH_left, LawfulMonad.bind_assoc, bind_map_left]
    refine congrArg _ (funext fun y => ?_)
    rw [serve_beside (fun c : Rho × Mat => rankWhole E j g sis c), bind_map_left, Common.serve_map (h := held), rank_held, Common.serve_serve_pair (host y.1) (rankBelow E j y.1.2)]
    simp only [Functor.map_map]
    rw [Common.serve_map, Common.serve_serve_pair, Functor.map_map, bind_map_left]
    rfl
open Short (firstBy keySource sisSource lastKey lastSis keySource_made sisSource_made lastKey_made lastSis_made)
omit [Data α'] in
/-- Certificates for the solvers of MLWE and SelfTargetMSIS at `toRank`. -/
theorem innerRankCert (E : Fin (F.bare h).G.f ↪ Party (F.bare h).G) (j : ℕ) (hj : j < 2 ^ 64) :
    (∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧ ∀ g W,
      let P := innerRank E j g W false (firstBy (bare g) (one F).B (keySource (bare g) F.r.widths)) (lastKey (S := one F) (bare g))
      (∃ n₀ f out, Cert (wire (Plain (F.bare h).G) g (long g)) M P Move.isHash (Asking W) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ f
        (fun y => queryFee g (code y)) out (fun s => (F.n + 1) * cellBits + (#{e | s.2.1.2.2.1 e ≠ none} + 1) * 2 ^ 18) ∧ Within F g W n₀ f out) ∧ (∀ s t, P.S s t → Laid (F.bare h).G t) ∧
      ∀ A, World.rom.mlwe65 (Short.keyProg F.r.widths (toRank E A j)) = (World.romWith (Side.law (G := (F.bare h).G))).mlwe65 fun a t => P.run A (a, t)) ∧
    ∃ M : Reduction, M.size ≤ 2 ^ 24 + 2 ^ 22 ∧ M.host.size ≤ 2 ^ 22 ∧ M.ans = tableAns ∧ ∀ g W,
      let P := innerRank E j g W true (firstBy (bare g) (one F).B (sisSource (bare g) F.r.widths)) (lastSis (S := one F) (bare g))
      (∃ n₀ f out, Cert (wire (Plain (F.bare h).G) g (long g)) M P Move.isHash (Asking W) Shows (tables F.r.b) ⟨n₀, wide F, 2 ^ 17, ((F.N + 2) * F.Λ + 2 ^ 8) * 2 ^ 19⟩ f
        (fun y => queryFee g (code y)) out (fun s => (F.n + 1) * cellBits + (#{e | s.2.1.2.2.1 e ≠ none} + 1) * 2 ^ 18) ∧ Within F g W n₀ f out) ∧ (∀ s t, P.S s t → Laid (F.bare h).G t) ∧
      ∀ A, World.rom.stmsis65 (Short.sisOn (Short.hintLaw F.r.widths) (toRank E A j)) = (World.romWith (Side.law (G := (F.bare h).G))).stmsis65 fun a t => P.run A (a, t) := by
  have rg := one_ranges (F := F)
  obtain ⟨-, -, -, -, -, -, -, -, hB, few⟩ := Short.row_sizes (Roomy.out (F := F)).1 (Roomy.out (F := F)).2.2.2.2.1
  have : Short.Few F.n := ⟨few⟩
  have side := Common.Ladder.sideOracles _ _ (Side.law (G := (F.bare h).G))
  have self (g) {β : Type} (p : P β) : onH call (p.via (bare g).hash) = p := (onH_hash ..).trans (Common.via_self p)
  obtain ⟨M, s₁, s₂, e, hK⟩ := rank_cert (α' := Prop) E j hj false
    (first := fun g => firstBy (bare g) (one F).B (keySource (bare g) F.r.widths)) (last := fun g => lastKey (S := one F) (bare g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((Short.first_made _ _ hB _).spec (bare g) _ _ ((keySource_made Short.keyCode rg).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => (lastKey_made _).spec (bare g) (one F) rfl
  obtain ⟨M', s₃, s₄, e', hS⟩ := rank_cert (α' := World.Target) E j hj true
    (first := fun g => firstBy (bare g) (one F).B (sisSource (bare g) F.r.widths)) (last := fun g => lastSis (S := one F) (bare g))
    (Sized.out.trans (Nat.add_le_add_right Sized.out _ |>.trans (by decide))) Sized.out
    (fun g i => ((Short.first_made _ _ hB _).spec (bare g) _ _ ((sisSource_made (W := F.r.widths) Short.hintCode few).spec _) i).mono (fun _ _ => id) (first_le _ g))
    fun g => lastSis_made.spec (bare g) (one F)
  refine ⟨⟨M, s₁, s₂, e, fun g W => ⟨(hK g W).1, (hK g W).2.1, fun A => .trans (mlwe_same (W := .rom) fun a t => ?_).symm (side.2.1 _ _).symm⟩⟩,
    M', s₃, s₄, e', fun g W => ⟨(hS g W).1, (hS g W).2.1, fun A => .trans (stmsis_same (W := .rom) fun a t => ?_).symm (side.2.2.2.1 _ _ _).symm⟩⟩
  · refine ((hK g W).2.2 A (a, t)).trans (.trans ?_ (.of_eq (self g _)))
    exact Nilas.same_via (Short.first_same _ (a, t) _ _ fun x => by
      rw [keySource, bind_map_left, Short.keptBy_eq]
      exact .right _ fun y => Short.served false _ (a, t) x (t + Common.image a.2 y.1, y.2) fun o s hs => by
        rw [Short.lastKey_eq (Short.spread x.2) y.2, hs]; rfl) _
  · refine ((hS g W).2.2 A (a, t)).trans (.trans ?_ (.of_eq (self g _)))
    exact Nilas.same_via (Short.first_same _ (a, t) _ _ fun x => by
      rw [sisSource, bind_map_left, Short.keptBy_eq]
      exact .right _ fun y => Short.served true _ (a, t) x (t, y) fun o s hs => by rw [Short.lastSis_eq (Short.spread x.2) y, hs]; rfl) _
end Cost.Range
