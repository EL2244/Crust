import Rep3.Spec.IdealStreams
import Rep3.EndToEnd.Streams
import Faest.Proof.IdealMu
/-! `IdealStreams`: each stream is one challenge under a hidden key; the potentials count blocks. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open List (range)
open Ideal Ideal.BadP Blocks
namespace IdealCtr

/-- A potential in the state and two budgets. -/
theorem pot {S : Sig} {τ α : Type} {h : Handler S Sig.empty τ} {v w : S.Q → Nat} {J : τ → Nat → Nat → Prop}
    {Φ : τ → Nat → Nat → Rat} {f : τ → Rat}
    (hJ : ∀ q s a b, J s (v q + a) (w q + b) → All (fun r => J r.2 a b) (h q s))
    (hΦ : ∀ q s a b, J s (v q + a) (w q + b) → (h q s).expect (fun r => Φ r.2 a b) ≤ Φ s (v q + a) (w q + b))
    (hf : ∀ s a b, J s a b → f s ≤ Φ s a b) {B : Prog S α} {a b s} (h1 : B.Spends v a) (h2 : B.Spends w b) (hs : J s a b) :
    (B.simulate h s).expect (fun r => f r.2) ≤ Φ s a b := by
  induction B generalizing s a b with
  | pure x => exact hf s a b hs
  | unif j k ih => simp only [simulate_unif, expect_unif]; exact avg_le fun i => ih i (h1 i) (h2 i) hs
  | query q k ih =>
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2.1
    simp only [simulate_query, expect_bind]
    exact Rat.le_trans (expect_mono_on (hJ q s a b hs) fun r hr =>
      ih r.1 (by simpa using h1.2 r.1) (by simpa using h2.2 r.1) hr) (hΦ q s a b hs)

theorem any {S : Sig} {α β : Type} {P : β → Prop} (p : Prog S α) {f : α → Prog S β} (h : ∀ a, All P (f a)) : All P (p.bind f) :=
  all_bind.2 (all_of_forall h _)

variable {κ : Nat} {counter : Nat → Block} {D : Draw} {W p : Nat} {B : Prog (Streams.cipher κ 128) Bool}

def ins (counter : Nat → Block) (n : Nat) (s : Block) : List Block := (range (blocks n)).map (s ^^^ counter ·)

theorem ins_length (n s) : (ins counter n s).length = blocks n := by simp [ins]

def game (κ : Nat) (counter : Nat → Block) : Handler Streams (ChalSig κ) Unit := fun n _ =>
  (bits 128).bind fun s => (bits κ).bind fun k => .query (k, ins counter n s) fun ys => .pure (glue n ys, ())

theorem call_eq (n u) : call (game κ counter) D n u = (bits 128).bind fun s => (bits κ).bind fun k =>
    (D (ins counter n s)).bind fun ys => .pure ((glue n ys, ()), [⟨k, ins counter n s, ys⟩]) := by
  simp only [call, game, simulate_bind, simulate_bits, bind_assoc', pure_bind', simulate_query, logged, simulate_pure]

/-- Streams of more than `b` blocks. -/
def long (b : Nat) (n : Nat) : Bool := b < blocks n

theorem sized (inj : InjectiveBelow (2 ^ 64) counter) {b} (hb : b ≤ 2 ^ 64) :
    Sized (game κ counter) (fun _ => True) (long b) (fun _ => true) 1 b b where
  small n _ hn _ := by
    have l : blocks n ≤ b := by simpa [long] using hn
    refine AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun s => AtMost.bind (n := 0) (m := 0) (atMost_bits _ _) fun k => ?_
    have : (ins counter n s).Nodup := inputs_nodup inj (Nat.le_trans l hb) s
    exact atMost_query.2 ⟨by simp [this, ins_length, l], fun _ => trivial⟩
  all D n _ hn _ := by
    have l : blocks n ≤ b := by simpa [long] using hn
    rw [call_eq]
    refine any _ fun s => any _ fun k => any _ fun ys => ⟨trivial, ?_, Nat.le_refl _, ?_⟩
    · simpa [ins] using inputs_nodup inj (Nat.le_trans l hb) s
    · simpa [ins_length] using l

theorem spread {b : Nat} {ρ : Rat} (h : b / 2 ^ 128 ≤ ρ) : Spread (game κ counter) D (fun _ => True) (long b) ρ := fun n _ hn _ x => by
  have l : blocks n ≤ b := by simpa [long] using hn
  simp only [call_eq, expect_bind, expect_bits, expect_pure, expect_const, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine Rat.le_trans (avg_ind_le_length ((range (blocks n)).map (x ^^^ counter ·)) fun s hs => ?_) (Rat.le_trans ?_ h)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    exact List.mem_map.2 ⟨j, hj, by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩
  · rw [card_bitVec, Rat.natCast_pow, List.length_map, List.length_range]
    exact SimBad.nd_le l 128

theorem hidden (b) : Hidden (game κ counter) D (fun _ => True) (long b) b where
  key n _ _ _ g _ := by
    simp only [call_eq, expect_bind, expect_bits, expect_pure, lsum, avg_const, Rat.add_zero, expect_avg_comm]
    exact Rat.le_refl
  pair n _ _ _ := by
    simp only [call_eq, expect_bind, expect_pure, pairSum, lsum, expect_const, Rat.add_zero]
    have : (0 : Rat) ≤ b * b := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    exact Ctx.rat_div_nn (by grind) (Rat.le_of_lt (two_pos κ))

/-! ### The run -/

abbrev weight : (Streams.cipher κ 128).Q → Nat := Sum.elim blocks fun _ => 0
abbrev calls : (Streams.cipher κ 128).Q → Nat := fun q => if Sum.isRight q then 1 else 0

structure Inv (W p : Nat) (z : Unit × Tab κ 128 × List (Chal κ)) (r m : Nat) : Prop where
  wf : WF z.2.1
  even : Even z.2.2
  len : len z.2.2 + r ≤ W
  tab : z.2.1.length + m ≤ p

theorem short (n) : long (blocks n) n = false := by simp [long]

/-- Pairs of streams with a common input or output, counted for each block. -/
noncomputable def shared (cs : List (Chal κ)) : Rat := Mu.psi 2 (mIn cs) + Mu.psi 2 (mOut cs)

theorem le_shared (cs : List (Chal κ)) (x) : mIn cs x ≤ 1 + shared cs ∧ mOut cs x ≤ 1 + shared cs := by
  have pt (m : Block → Nat) : (m x : Rat) ≤ 1 + Mu.psi 2 m := by
    have a := Mu.ch_le_psi 2 m x
    have c := Rat.natCast_le_natCast.2 (Mu.le_ch_two (m x))
    generalize Mu.psi 2 m = u at *
    push_cast at c; grind
  have a := pt (mIn cs); have b := pt (mOut cs)
  have c := Mu.psi_nonneg 2 (mIn cs); have d := Mu.psi_nonneg 2 (mOut cs)
  unfold shared
  clear pt
  generalize Mu.psi 2 (mIn cs) = u at *; generalize Mu.psi 2 (mOut cs) = v at *
  grind

section
variable (inj : InjectiveBelow (2 ^ 64) counter) (hW : W ≤ 2 ^ 64)
include inj hW

theorem one {n z r m} (hz : Inv (κ := κ) W p z (blocks n + r) m) : All (fun x => ∃ c, x.2 = [c] ∧ c.ins.length = blocks n ∧ c.outs.length = blocks n)
    (call (game κ counter) drawPerm n ()) := by
  rw [call_eq]
  have := hz.len
  exact any _ fun s => any _ fun k => (drawPerm_ok _ (inputs_nodup inj (by omega) s)).1.bind fun ys h =>
    ⟨_, rfl, ins_length .., h.trans (ins_length ..)⟩

theorem inv_step (q z r m) (hz : Inv W p z (weight q + r) (calls q + m)) :
    All (fun x => Inv W p x.2 r m) (world (game κ counter) drawPerm q z) := by
  obtain ⟨s, t, cs⟩ := z
  have hl := hz.len
  have ht := hz.tab
  cases q with
  | inr c =>
    refine ((all_lazyE hz.wf c).and (lazyE_length c t)).bind fun x hx => ⟨hx.1.1, hz.even, by simpa using hl, ?_⟩
    have := hx.2
    simp [calls] at ht ⊢; omega
  | inl n =>
    refine (one inj hW hz).bind fun x ⟨c, e, a, b⟩ => ⟨hz.wf, fun c' h => ?_, ?_, by simpa [calls] using ht⟩
    · rw [e] at h
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · exact hz.even c' h
    · simp only [e, List.singleton_append, len_cons, Sum.elim_inl] at hl ⊢; omega

theorem run (hp : B.Calls p) (hB : B.Spends weight W) (Φ : Tab κ 128 → List (Chal κ) → Nat → Nat → Rat) {f}
    (stream : ∀ n t cs r m, Inv W p ((), t, cs) (blocks n + r) m →
      (call (game κ counter) drawPerm n ()).expect (fun x => Φ t (x.2 ++ cs) r m) ≤ Φ t cs (blocks n + r) m)
    (cipher : ∀ c t cs r m, Inv W p ((), t, cs) r (1 + m) → (lazyE c t).expect (fun x => Φ x.2 cs r m) ≤ Φ t cs r (1 + m))
    (last : ∀ t cs r m, Inv W p ((), t, cs) r m → f t cs ≤ Φ t cs r m) :
    eWorld (game κ counter) drawPerm B () (fun _ => f) ≤ Φ [] [] W p := by
  refine pot (v := weight) (w := calls) (Φ := fun z => Φ z.2.1 z.2.2) (f := fun z => f z.2.1 z.2.2) (inv_step (p := p) inj hW) ?_
    (fun z => last _ _) hB ((spendsAddsUp.1 _ _ _ _ _).2 hp) (s := ((), [], [])) ⟨WF.nil, fun _ h => absurd h List.not_mem_nil, by simp [len], by simp⟩
  rintro (n | c) ⟨s, t, cs⟩ r m hz
  · simpa [world, expect_bind, calls] using stream n t cs r m (by simpa [calls] using hz)
  · simpa [world, expect_bind, calls] using cipher c t cs r m (by simpa [calls] using hz)

theorem sharing (hp : B.Calls p) (hB : B.Spends weight W) : eWorld (game κ counter) drawPerm B ()
    (fun _ _ cs => shared cs) ≤ W ^ 2 / 2 ^ 128 := by
  obtain ⟨N, hN⟩ : ∃ N : Rat, N = 1 / 2 ^ 128 := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; decide +kernel
  have e (x : Rat) : x * N = x / 2 ^ 128 := by rw [hN]; grind
  refine Rat.le_trans (run inj hW hp hB (fun _ cs r _ => Mu.G false N 1 (mIn cs) r + Mu.G false N 1 (mOut cs) r)
    (fun n t cs r m hz => ?_) (fun _ _ _ _ _ _ => by rw [expect_const]; exact Rat.le_refl) fun t cs r m _ => ?_) ?_
  · have l : blocks n ≤ 2 ^ 64 := by have := hz.len; omega
    have o := one inj hW hz
    have a := Mu.G_step (p := call (game κ counter) drawPerm n ()) (L := fun x => x.2.flatMap (·.ins)) (m := mIn cs) (u := blocks n)
      (r := r) (B := 1) N0 (by decide) Rat.natCast_nonneg Rat.natCast_nonneg
      (o.mono fun x ⟨c, e, a, _⟩ => by simp [e, a]) (fun v => spread (by rw [e]; exact Rat.le_refl) n () (short n) trivial v) false
    have b := Mu.G_step (p := call (game κ counter) drawPerm n ()) (L := fun x => x.2.flatMap (·.outs)) (m := mOut cs) (u := blocks n)
      (r := r) (B := 1) N0 (by decide) Rat.natCast_nonneg Rat.natCast_nonneg
      (o.mono fun x ⟨c, e, _, a⟩ => by simp [e, a]) (fun v => Rat.le_trans (expect_mono_on o fun x ⟨c, e, _⟩ => by
        rw [e, mOut_cons]; simp [mOut]) (e _ ▸ call_out drawPerm_ok (sized inj l) (short n) trivial v)) false
    rw [Rat.natCast_add, Rat.add_comm (blocks n : Rat)]
    refine Rat.le_trans ?_ (Levels.add a b)
    rw [← expect_add]
    refine expect_mono_on o fun x ⟨c, e, _⟩ => ?_
    have : mIn (c :: cs) = Mu.add (mIn cs) c.ins := by funext x; simp [mIn, Mu.add, List.countP_cons]
    simp [e, this, Mu.mOut_cons]
  · have z (m : Block → Nat) : Mu.psi 2 m ≤ Mu.G false N 1 m r := by
      have := Mu.G_mono (m := m) (B := 1) N0 (by decide) Rat.le_refl (Rat.natCast_nonneg (a := r)) false
      simpa [Mu.G, Rat.div_def] using this
    exact Levels.add (z _) (z _)
  · rw [show mIn ([] : List (Chal κ)) = fun _ => 0 from rfl, show mOut ([] : List (Chal κ)) = fun _ => 0 from rfl, ← e]
    simp only [Mu.G, Bool.false_eq_true, ite_false, Mu.psi_zero]
    grind

theorem meeting (hp : B.Calls p) (hB : B.Spends weight W) : eWorld (game κ counter) drawPerm B () (fun _ _ cs => meets cs) ≤
    2 * W ^ 2 / 2 ^ 128 / 2 ^ κ := by
  obtain ⟨N, hN⟩ : ∃ N : Rat, N = 1 / 2 ^ 128 / 2 ^ κ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := hN ▸ Ctx.rat_div_nn (by decide +kernel) (Rat.le_of_lt (two_pos κ))
  have nn := @Rat.natCast_nonneg
  refine Rat.le_trans (run inj hW hp hB (fun _ cs r _ => meets cs + N * (3 * len cs * r + 2 * r * r))
    (fun n t cs r m hz => ?_) (fun _ _ _ _ _ _ => by rw [expect_const]; exact Rat.le_refl) fun t cs r m _ => ?_) ?_
  · have l : blocks n ≤ 2 ^ 64 := by have := hz.len; omega
    have a := call_cross drawPerm_ok (sized inj l) (short n) (s := ()) trivial (hidden _)
      (spread (b := blocks n) (ρ := 2 * blocks n / 2 ^ 128) (by have := @nn (blocks n); grind)) Rat.le_refl hz.even
    refine Rat.le_trans (expect_mono_on (one inj hW hz) (g := fun x => (lsum x.2 fun c => lsum cs fun c' => ind (Meet c c')) +
      (meets cs + N * (3 * (blocks n + len cs) * r + 2 * r * r))) fun x ⟨c, e, a, _⟩ => ?_) ?_
    · simp only [e, List.singleton_append, meets, pairSum, lsum, len_cons, a]; push_cast; grind
    · rw [expect_add, expect_const]
      have b := Rat.mul_nonneg N0 (Rat.mul_nonneg (@nn (blocks n)) (@nn r))
      have c := Rat.mul_nonneg N0 (Rat.mul_nonneg (@nn (blocks n)) (@nn (blocks n)))
      rw [show 3 / 2 * (2 * (blocks n : Rat) / 2 ^ 128 / 2 ^ κ) = N * (3 * blocks n) by rw [hN]; grind] at a
      dsimp only at a
      push_cast; grind
  · have b := Rat.mul_nonneg N0 (Rat.mul_nonneg (@nn (len cs)) (@nn r))
    have c := Rat.mul_nonneg N0 (Rat.mul_nonneg (@nn r) (@nn r))
    grind
  · simp only [meets, pairSum, len, List.flatMap_nil, List.length_nil, hN]; grind

theorem lateness (hp : B.Calls p) (hB : B.Spends weight W) : eWorld (game κ counter) drawPerm B () (fun _ => late) ≤ p * (2 * W / 2 ^ 128) := by
  have nn := @Rat.natCast_nonneg
  refine Rat.le_trans (run inj hW hp hB (fun t cs r m => late t cs + (t.length * r + m * (2 * W)) / 2 ^ 128)
    (fun n t cs r m hz => ?_) (fun c t cs r m hz => ?_) fun t cs r m _ => ?_) ?_
  · have l : blocks n ≤ 2 ^ 64 := by have := hz.len; omega
    have a : (call (game κ counter) drawPerm n ()).expect (fun x => late t x.2) ≤ (lights t).length * (blocks n / 2 ^ 128) := by
      unfold late; rw [expect_lsum]
      refine lsum_le_length_mul fun e _ => ?_
      unfold other; split
      · exact call_out drawPerm_ok (sized inj l) (short n) trivial _
      · exact call_in drawPerm_ok (sized inj l) (short n) trivial (spread Rat.le_refl) _
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (lights_length t)) (@nn (blocks n))
    simp only [late_append, expect_add, expect_const]
    push_cast; grind
  · have a := late_step hz.wf c hz.even
    have l := Rat.natCast_le_natCast.2 hz.len
    refine Rat.le_trans (expect_mono_on (lazyE_length c t) (g := fun x => late x.2 cs +
      ((t.length + 1) * r + m * (2 * W)) / 2 ^ 128) fun x hx => ?_) ?_
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 hx) (@nn r)
      push_cast at this; grind
    · rw [expect_add, expect_const]
      have := @nn r
      dsimp only at a l
      push_cast at l ⊢; grind
  · have b := Rat.mul_nonneg (@nn t.length) (@nn r)
    have c := Rat.mul_nonneg (@nn m) (@nn W)
    grind
  · simp only [late, lights, lsum, List.length_nil]; grind

end

/-- As `hits_le`, with the keys that have many entries charged to the blocks, since a stream may be empty. -/
theorem hits_le' (t : Tab κ 128) {cs : List (Chal κ)} (h : Even cs) :
    lsum cs (fun c => lsum Enum.elems (hit t c.ins c.outs)) ≤ chosen t cs + late t cs + len cs * (2 * t.length / 2 ^ 128) := by
  induction cs with
  | nil => simp [chosen, late, other, mIn, mOut, len, lsum_zero]
  | cons c cs ih =>
    have ih := ih fun c' h' => h c' (List.mem_cons_of_mem _ h')
    have e : chosen t (c :: cs) = chosen t [c] + chosen t cs := by simp [chosen, lsum]
    have a := hits_le t [c]
    have z : (0 : Rat) ≤ 2 * t.length / 2 ^ 128 := by have := @Rat.natCast_nonneg t.length; grind
    generalize 2 * (t.length : Rat) / 2 ^ 128 = x at *
    have b : lsum Enum.elems (hit t c.ins c.outs) ≤ chosen t [c] + late t [c] + c.ins.length * x := by
      by_cases n : c.ins = []
      · have o : c.outs = [] := List.length_eq_zero_iff.1 (by rw [h c List.mem_cons_self, n]; rfl)
        rw [lsum_congr (f := hit t c.ins c.outs) (g := fun _ => 0) fun k _ => ind_false (by simp [n, o])]
        simp [chosen, late, other, mIn, mOut, n, o, ind_false, lsum_zero]
      · rw [lsum_cons, lsum_nil, Rat.add_zero] at a
        exact Rat.le_trans a (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (List.length_pos_iff.2 n)) z))
    rw [lsum_cons, e, show late t (c :: cs) = _ from late_append t [c] cs, len_cons]
    refine Rat.le_trans (Levels.add b ih) ?_
    push_cast; grind

theorem asks_long (hB : B.Spends weight W) {b} (h : W ≤ b) : B.Asks (long b) 0 := by
  induction B generalizing W with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (hB i) h
  | query q k ih =>
    refine atMost_query.2 ⟨fun e => ?_, fun r => by simpa [Asks] using ih r (hB.2 r) (by omega)⟩
    have := hB.1
    cases q <;> simp [long] at e this; omega

def eps (κ p W : Nat) : Rat := (p * (1 + (W ^ 2 + 4 * W) / 2 ^ 128) + 2 * W ^ 2 / 2 ^ 128) / 2 ^ κ

theorem bad_le (inj : InjectiveBelow (2 ^ 64) counter) (hW : W ≤ 2 ^ 64) (hp : B.Calls p) (hB : B.Spends weight W) :
    eWorld (game κ counter) drawPerm B () (fun _ t cs => ind (Bad t cs)) ≤ eps κ p W := by
  have nn := @Rat.natCast_nonneg
  have k0 := Rat.le_of_lt (Rat.inv_pos.2 (two_pos κ))
  have a := meeting inj hW hp hB
  have b := sharing inj hW hp hB
  have c := lateness inj hW hp hB
  have d := resample (D := drawPerm) (sized inj hW) (hidden _) (g := hit) (fun _ _ _ _ => ind_nonneg _) (asks_long hB (Nat.le_refl _)) (s := ()) trivial []
  have i := run inj hW hp hB (fun _ _ _ _ => 0) (f := fun t cs => lsum cs (fun c => avg (hit t c.ins c.outs)) +
      -(2 ^ κ)⁻¹ * (p * (1 + shared cs) + late t cs + W * (2 * p / 2 ^ 128)))
    (fun _ _ _ _ _ _ => by rw [expect_const]; exact Rat.le_refl) (fun _ _ _ _ _ _ => by rw [expect_const]; exact Rat.le_refl)
    fun t cs r m hz => by
      have h1 := chosen_le t (le_shared cs)
      have h2 := hits_le' t hz.even
      have tp : t.length ≤ p := by have := hz.tab; dsimp only at this; omega
      have h3 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 tp) (Rat.le_trans nn (le_shared cs 0).1)
      have h4 := Rat.natCast_le_natCast.2 (Nat.mul_le_mul (show len cs ≤ W by have := hz.len; dsimp only at this; omega) tp)
      simp only [avg, lsum_div, card_bitVec]
      generalize lsum cs _ = x, shared cs = y, late t cs = z, chosen t cs = w at *
      have h5 := Rat.mul_le_mul_of_nonneg_right
        (show x ≤ p * (1 + y) + z + W * (2 * p / 2 ^ 128) by push_cast at h4; grind) k0
      push_cast
      rw [Rat.div_def]; grind
  unfold eWorld at *
  generalize B.simulate (world (game κ counter) drawPerm) ((), [], []) = P at *
  have e1 : P.expect (fun r => ind (Bad r.2.2.1 r.2.2.2)) ≤
      P.expect fun r => lsum r.2.2.2 (fun c => hit r.2.2.1 c.ins c.outs c.k) + meets r.2.2.2 :=
    expect_mono _ fun r => by
      have u := meets_ge r.2.2.2
      have v := ind_exists_le r.2.2.2 fun c => ∃ e ∈ r.2.2.1, e.k = c.k ∧ (e.x ∈ c.ins ∨ e.y ∈ c.outs)
      have w := ind_mono (p := ∃ e ∈ r.2.2.1, ∃ c ∈ r.2.2.2, Hit e c)
        (q := ∃ c ∈ r.2.2.2, ∃ e ∈ r.2.2.1, e.k = c.k ∧ (e.x ∈ c.ins ∨ e.y ∈ c.outs))
        fun ⟨e, he, c, hc, h⟩ => ⟨c, hc, e, he, h⟩
      refine Rat.le_trans (ind_or_le _ _) ?_
      unfold hit; grind
  simp only [expect_add, expect_mul_left, expect_const] at i
  rw [expect_add] at e1
  refine Rat.le_trans e1 (Rat.le_trans (Levels.add d a) ?_)
  clear e1 d a
  generalize P.expect (fun r => shared r.2.2.2) = x, P.expect (fun r => late r.2.2.1 r.2.2.2) = y at *
  generalize P.expect _ = z at *
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left b (@nn p)) k0
  have c := Rat.mul_le_mul_of_nonneg_left c k0
  rw [eps, Rat.div_def _ (2 ^ κ), Rat.div_def _ (2 ^ κ)]
  grind

/-! ### The three worlds -/

theorem lift_unit {α} {g : (n : Nat) → Prog Sig.empty (BitVec n)} {h : Handler Streams Sig.empty Unit}
    (e : ∀ n f, (g n).expect f = (h n ()).expect fun r => f r.1) (X : Prog Streams α) (f) :
    (X.lift (S := Streams) g).expect f = (X.simulate h ()).expect fun r => f r.1 := by
  induction X with
  | pure => rfl
  | unif j k ih => simp only [lift_unif, simulate_unif, expect_unif, ih]
  | query n k ih => simp only [lift_query, simulate_query, expect_bind, ih, e]

variable {B : CipherDistinguisher}

theorem real_eq : (B.accepts fun E => cipherStreams E.enc counter) = pWith (real (game 128 counter)) B () := by
  refine congrArg icm (funext fun E => ?_)
  rw [prob_eq]
  refine lift_unit (fun n f => ?_) _ _
  simp only [cipherStreams, real, game, lift_bind, lift_bits, lift_query, lift_pure, expect_bind, expect_bits, expect_pure]
  rw [avg_comm, ← avg_prod fun x : Block × Block => f (glue n ((ins counter n x.2).map (E.enc x.1))),
    ← Reg.extract2 (m := 256) 0 128 128 128 (by omega) (by omega)]
  refine avg_congr fun seed => congrArg f (bv_ext fun k hk => ?_)
  have : k / 128 < blocks n := by unfold blocks; omega
  simp [glue, ins, hk, this]

theorem ideal_eq : (B.accepts fun _ => permStreams counter) = pWith (fun _ => plain (game 128 counter) drawPerm) B () := by
  refine congrArg icm (funext fun E => ?_)
  rw [prob_eq]
  refine lift_unit (fun n f => ?_) _ _
  simp only [perm_eq, plain, game, lift_bind, lift_bits, lift_query, lift_pure, expect_bind, expect_bits, expect_pure, avg_const, ins]

theorem given_spends (hB : B.Reads W) (E) : (B.given E).Spends blocks W := by
  induction B generalizing W with
  | pure => trivial
  | unif j k ih => exact fun i => ih i (hB i)
  | query q k ih =>
    cases q with
    | inl n => exact ⟨hB.1, fun r => ih r (hB.2 r)⟩
    | inr c => exact ih _ (hB.2 _)

theorem eps_le {t : Nat} (hW : W ≤ 2 ^ 58) (ht : p ≤ 2 * t) : eps 128 p W ≤ (2.01 * t + 1) / 2 ^ 128 := by
  have w := Rat.natCast_le_natCast.2 hW
  have w2 := Rat.natCast_le_natCast.2 (Nat.pow_le_pow_left hW 2)
  have c := Rat.natCast_le_natCast.2 ht
  have d := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) + (W ^ 2 + 4 * W) / 2 ^ 128 ≤ 1.005 by push_cast at w w2; grind)
    (@Rat.natCast_nonneg p)
  unfold eps
  push_cast at w2 c
  grind

end IdealCtr
open IdealCtr

theorem idealStreams : IdealStreams := by
  intro counter B p W inj hp hB
  have gap (hW : W ≤ 2 ^ 64) := And.intro (real_le (sized inj hW) (asks_long hB (Nat.le_refl _)) (s := ()) trivial)
    (Ideal.perm_le (sized inj hW) (asks_long hB (Nat.le_refl _)) (s := ()) trivial)
  have both (hW : W ≤ 2 ^ 64) : (B.accepts fun E => cipherStreams E.enc counter) - (B.accepts fun _ => permStreams counter) ≤ eps 128 p W ∧
      (B.accepts fun _ => permStreams counter) - (B.accepts fun E => cipherStreams E.enc counter) ≤ eps 128 p W := by
    have b := bad_le inj hW hp hB
    have ⟨u, v⟩ := gap hW
    rw [real_eq, ideal_eq]
    rw [eWorld, expect_add] at u
    have := plain_eq (H := game 128 counter) drawPerm B ()
    unfold eWorld at *
    clear gap
    generalize pWith _ B () = x, pWith _ B () = y at *
    generalize Prog.expect _ _ = u, Prog.expect _ _ = v at *
    grind
  refine ⟨both, fun hW t ht => ?_⟩
  have a := (both (by omega)).1
  have u : (B.accepts fun _ => permStreams counter) ≤ (1 + 1 / 2 ^ 11) * B.accepts fun _ => bits := by
    unfold CipherDistinguisher.accepts icm
    rw [← expect_mul_left]
    exact expect_mono _ fun E => Rat.le_trans (perm_le inj (.inr ((given_spends hB E).mono hW)))
      (Rat.mul_le_mul_of_nonneg_right (by decide +kernel) (prob_nonneg' _))
  have := eps_le hW ht
  generalize B.accepts (fun E => cipherStreams E.enc counter) = x at *
  generalize B.accepts (fun _ => permStreams counter) = y at *
  generalize B.accepts (fun _ => bits) = z at *
  clear gap both; grind

end Faest.Rep3.E2E
