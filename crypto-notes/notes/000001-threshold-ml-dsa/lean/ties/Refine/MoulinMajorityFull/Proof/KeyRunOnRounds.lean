import Refine.MoulinMajorityFull.Proof.CheckExchange
import Refine.MoulinMajorityFull.Proof.CircuitLess
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsBase
import Refine.MoulinMajorityFull.Proof.KeyRunOnRoundsGen
open Common Moulin MoulinMajority
open moulin_majority_full.key
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S β γ δ : Type}

omit X in
theorem std_bind_eq {α β : Type} (a : Result α) (f : α → Result β) : Std.bind a f = a >>= f := rfl

omit X in
theorem segsAt_lengths {m : Prog} {ys : Ys} {L : List (List (ℕ × ℕ))} {K : List (List (Fp × Fp))} (h : m.SegsAt ys L K) :
    L.map (·.length) = K.map (·.length) := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, a.length, ih]

omit X in
theorem foldl_max_zero : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x = 0) → l.foldl max acc = acc
  | [], _, _ => rfl
  | a :: l, acc, h => by
    rw [List.foldl_cons, h a (by simp), Nat.max_zero]
    exact foldl_max_zero l acc fun x hx => h x (by simp [hx])

omit X in
theorem two_le_of_left {ε : Type} {L : List (List ε)} (he : ∀ l ∈ L, ∀ l' ∈ L, l.length = l'.length) {k : ℕ}
    (hr : ((L.map (·.length)).map (Nat.clog 2)).foldl max 0 = k + 1) : ∀ l ∈ L, 2 ≤ l.length := by
  intro l hl
  by_contra hlt
  have h0 : ∀ x ∈ (L.map (·.length)).map (Nat.clog 2), x = 0 := by
    intro x hx
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
    obtain ⟨l', hl', rfl⟩ := hx
    rw [he l' hl' l hl]
    have hl1 : l.length ≤ 1 := by omega
    exact Nat.clog_of_right_le_one hl1 2
  rw [foldl_max_zero _ 0 h0] at hr
  omega

omit X in
theorem eqLen_of_map {ε₁ ε₂ : Type} {L : List (List ε₁)} {K : List (List ε₂)} (h : L.map (·.length) = K.map (·.length))
    (he : ∀ l ∈ L, ∀ l' ∈ L, l.length = l'.length) : ∀ l ∈ K, ∀ l' ∈ K, l.length = l'.length := by
  intro l hl l' hl'
  have a : l.length ∈ L.map (·.length) := by rw [h]; exact List.mem_map_of_mem hl
  have b : l'.length ∈ L.map (·.length) := by rw [h]; exact List.mem_map_of_mem hl'
  obtain ⟨x, hx, ex⟩ := List.mem_map.1 a
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 b
  rw [← ex, ← ey]; exact he x hx y hy

omit X in
theorem eqLen_halved {ε : Type} {L L' : List (List ε)} (h : L'.map (·.length) = L.map fun l => (l.length + 1) / 2)
    (he : ∀ l ∈ L, ∀ l' ∈ L, l.length = l'.length) : ∀ l ∈ L', ∀ l' ∈ L', l.length = l'.length := by
  intro l hl l' hl'
  have a : l.length ∈ L'.map (·.length) := List.mem_map_of_mem hl
  have b : l'.length ∈ L'.map (·.length) := List.mem_map_of_mem hl'
  rw [h] at a b
  obtain ⟨x, hx, ex⟩ := List.mem_map.1 a
  obtain ⟨y, hy, ey⟩ := List.mem_map.1 b
  rw [← ex, ← ey, he x hx y hy]

theorem rounds_meets {I : prep.Running Self} {line : Self → Line} {p : Role G S} {Rel : Self → S → Prop}
    {ridOf : S → Bytes} {taskOf : S → MoulinMajority.Task G} {member : Bool}
    {Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop}
    {Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop} {Shown : program.Program → S → Bytes → Prop}
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown)
    {nOf : S → ℕ} {t : MoulinMajority.Task G} {i : Party G} (hP : ShowParty p Rel nOf t i Flight Out Shown)
    {o : PartyState G} {R : β → γ → Prop} {a : Affine → Fp} {plain kept : Array Fp} {pts : Bool → ℕ → Fp}
    (hp : pts false = rd' plain) (hk : pts true = rd' kept)
    (Q : ℕ → (Ys → List (List (Fp × Fp))) → Ys → Program Fp γ) (left : Usize) (fresh : Bool) (N : ℕ)
    (hQ : ∀ k K K' ys (m m' : Prog), left.val ≤ k → (K ys).length = N → (K' ys).length = N →
      (((K ys).map (·.length)).map (Nat.clog 2)).foldl max 0 = k + 1 → (∀ l ∈ K ys, 2 ≤ l.length) →
      (∀ n, Steps pts ys m m' ((K ys).map (mergeRounds (n + 1))) ((K' ys).map (mergeRounds n))) → Steps pts ys m m' [Q (k + 1) K ys] [Q k K' ys])
    (hfly : ∀ k K ys, left.val ≤ k → (K ys).length = N →
      (((K ys).map (·.length)).map (Nat.clog 2)).foldl max 0 = k + 1 → (∀ l ∈ K ys, 2 ≤ l.length) → (Q (k + 1) K ys).Flies)
    {x : Self} {s : S} (hx : Rel x s) (ho : p.own s = o) {n : ℕ} (hn : nOf s = n)
    {c : program.Program} {m : Prog} (hc : Is c m) (hf : m.Fine pts)
    {cmp : circuit.Comparisons} (hw : roundsLeft (segsOf cmp) = left.val → ∀ w, m.wait w = false) {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf cmp) (K ys))
    (hfree : m.SegsFree (segsOf cmp)) (hN : (segsOf cmp).length = N)
    (hEq : ∀ l ∈ segsOf cmp, ∀ l' ∈ segsOf cmp, l.length = l'.length)
    (hform : ∀ j, j < roundsLeft (segsOf cmp) - left.val → t.rounds.getD (n + j - 1) [] =
      [.sum t.dealers [(false, ((halved^[j] ((segsOf cmp).map (·.length))).map joinCount).sum)]])
    (hfol0 : i ∈ t.dealers → m.follows = false) (hn32 : n + (roundsLeft (segsOf cmp) - left.val) ≤ 32) (hleft : left.val ≤ roundsLeft (segsOf cmp))
    (ht : m.PreTake false (roundsSize (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length))))
    (hfit : m.Fits (roundsRoom (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length))))
    (hsp : m.Spare (roundsSize (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length))))
    {e : PreCommit G (β × List OpenedRelation × ℕ)} (hA : ShowsAt t i o R a plain kept (Q (roundsLeft (segsOf cmp)) K) e m n)
    (hquiet : ∀ y σ, y.n + 2 = nOf σ → n < nOf σ → nOf σ ≤ n + (roundsLeft (segsOf cmp) - left.val) → p.own σ = o →
      ∃ σ₁, (p.tail y).run σ = pure ((y.r, y.lst), σ₁) ∧ (∀ z, Rel z σ → Rel z σ₁) ∧ nOf σ₁ = nOf σ ∧ ∀ z, Rel z σ → p.own σ₁ = p.own σ)
    {Lz : Type} {line' : Lz → Line} {Rf : core.result.Result δ End → Lz → Last (β × List OpenedRelation × ℕ) × S → Prop}
    {Kc : core.result.Result Unit End → Self × program.Program × circuit.Comparisons → Result (core.result.Result δ End × Lz)}
    (hok : ∀ x' s' c' m' cmp' K' e', Rel x' s' → nOf s' = n + (roundsLeft (segsOf cmp) - left.val) → p.own s' = o →
      Is c' m' → Ext c c' → m'.Fine pts → (∀ w, m'.wait w = false) → roundsLeft (segsOf cmp') = left.val →
      (∀ ys, m'.SegsAt ys (segsOf cmp') (K' ys)) → m'.SegsFree (segsOf cmp') →
      m'.taken false = m.taken false + roundsSize (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length)) →
      m'.taken true = m.taken true →
      m'.count = m.count + roundsSize (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length)) →
      m'.products = m.products + roundsSize (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length)) →
      m.wires ≤ m'.wires → m'.wires ≤ m.wires + roundsRoom (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length)) →
      m'.lists.length ≤ m.lists.length + roundsRoom (roundsLeft (segsOf cmp) - left.val) ((segsOf cmp).map (·.length)) →
      m.lists <+: m'.lists → m.values <+: m'.values →
      (segsOf cmp').map (·.length) = halved^[roundsLeft (segsOf cmp) - left.val] ((segsOf cmp).map (·.length)) →
      (∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) → m.kept <+: m'.kept → m'.dealt = m.dealt → m'.follows = m.follows →
      ShowsAt t i o R a plain kept (Q left.val K') e' m' (n + (roundsLeft (segsOf cmp) - left.val)) →
      Meets X.toTables line' endKind (Kc (.Ok ()) (x', c', cmp')) ((earlyP p e').run s') (line x') Rf)
    (herr : ∀ err z, ∃ L', Kc (.Err err) z = ok (.Err err, L') ∧ line' L' = line z.1) :
    Meets X.toTables line' endKind (levels I x c cmp left fresh >>= fun z => Kc z.1 z.2) ((earlyP p e).run s) (line x) Rf := by
  obtain ⟨J, hJ⟩ : ∃ J, roundsLeft (segsOf cmp) - left.val = J := ⟨_, rfl⟩
  rw [hJ] at ht hfit hsp hquiet hok
  induction J generalizing x s n c m cmp K e with
  | zero =>
    have hl0 : roundsLeft (segsOf cmp) = left.val := by omega
    unfold levels levels_loop
    rw [loop]
    unfold levels_loop.body
    simp only [std_bind_eq, bind_assoc_eq]
    refine Check.meets_step (rounds_spec cmp) fun i hi => ?_
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok]
    refine hok x s c m cmp K e hx (by simp [hn]) ho hc (.refl c) hf (hw hl0) hl0 hK hfree (by simp [roundsSize]) rfl
      (by simp [roundsSize]) (by simp [roundsSize]) le_rfl (by simp [roundsRoom]) (by simp [roundsRoom]) List.prefix_rfl List.prefix_rfl rfl (fun _ _ _ => rfl)
      List.prefix_rfl rfl rfl ?_
    simpa [hl0] using hA
  | succ J ih =>
    have hgt : left.val < roundsLeft (segsOf cmp) := by omega
    have hafresh : key.afresh = ok () := by
      obtain ⟨u, e, -⟩ := spec_imp_exists afresh_spec
      cases u; exact e
    unfold levels levels_loop
    rw [loop]
    unfold levels_loop.body
    simp only [std_bind_eq, bind_assoc_eq]
    refine Check.meets_step (rounds_spec cmp) fun ri hri => ?_
    rw [if_pos (by scalar_tac)]
    simp only [bind_assoc_eq]
    have hrs : ((segsOf cmp).map (·.length) |>.map joinCount).sum = roundSize (segsOf cmp) := by
      simp [roundSize, List.map_map, Function.comp_def]
    have hrr : 4 * ((segsOf cmp).map (·.length) |>.map joinCount).sum + ((segsOf cmp).map (·.length) |>.map (· / 2)).sum =
        roundRoom (segsOf cmp) := by
      simp [roundRoom, roundSize, List.map_map, Function.comp_def]
    have ht1 : m.PreTake false (roundSize (segsOf cmp)) := by
      unfold Prog.PreTake at ht ⊢; simp only [roundsSize] at ht; omega
    have hfit1 : m.Fits (roundRoom (segsOf cmp)) := by
      unfold Prog.Fits at hfit ⊢; simp only [roundsRoom] at hfit; omega
    have hsp1 : m.Spare (roundSize (segsOf cmp)) := hsp.mono (by simp only [roundsSize]; omega)
    refine Check.meets_step (round_spec hc hf cmp hK hfree ht1 hfit1 hsp1) ?_
    rintro ⟨cmp1, c2⟩ ⟨m1, hW, hT, hlen1, K1, hK1⟩
    have hfr : (if fresh = true then (do key.afresh; ok true) else ok false) = ok fresh := by cases fresh <;> simp [hafresh]
    simp only [hfr, bind_tc_ok, uncurry_apply_pair, bind_assoc_eq]
    have hl1 : (segsOf cmp1).map (·.length) = halved ((segsOf cmp).map (·.length)) := by
      rw [hlen1, halved, List.map_map]; rfl
    have hrl1 : roundsLeft (segsOf cmp1) = roundsLeft (segsOf cmp) - 1 := roundsLeft_halved hl1
    have e1 : roundsLeft (segsOf cmp) - 1 + 1 = roundsLeft (segsOf cmp) := by omega
    have hsame := hW.grows.same
    have hleftK : ∀ ys, (((K ys).map (·.length)).map (Nat.clog 2)).foldl max 0 = roundsLeft (segsOf cmp) - 1 + 1 :=
      fun ys => by rw [e1, ← segsAt_lengths (hK ys), List.map_map]; simp [roundsLeft, Function.comp_def]
    have htwo : ∀ ys, ∀ l ∈ K ys, 2 ≤ l.length :=
      fun ys => two_le_of_left (eqLen_of_map (segsAt_lengths (hK ys)) hEq) (hleftK ys)
    refine show_step_gen hI hP hp hk hx ho hn hW.is (Q := Q (roundsLeft (segsOf cmp)) K)
      (Q' := Q (roundsLeft (segsOf cmp) - 1) K1) hA
      (fun ys => e1 ▸ hQ _ K K1 ys m m1 (by omega) (by rw [← hN]; exact ((hK ys).length_eq).symm)
        (by rw [← hN, ← ((hK1 ys).1.length_eq), ← List.length_map (f := fun l : List (ℕ × ℕ) => l.length), hlen1]; simp)
        (hleftK ys) (htwo ys) (hK1 ys).2) (fun ys => e1 ▸ hfly _ K ys (by omega) (by rw [← hN]; exact ((hK ys).length_eq).symm)
        (hleftK ys) (htwo ys)) ?_ (fun hd => hsame.1.trans (hfol0 hd)) (by omega)
      ⟨hsame.2.2.2.1, hsame.2.2.2.2⟩ (fun y σ hyn h1 h2 => hquiet y σ hyn (by omega) (by omega) h2) (line' := line') ?_ ?_
    · have h0 := hform 0 (by omega)
      obtain ⟨-, -, htc, -⟩ := hT
      have hvl : m.values.length = m.count := hA.2.1
      have hw1 : m1.waiting = roundSize (segsOf cmp) := by
        simp only [Prog.waiting, htc, hsame.2.2.2.2, hvl]; omega
      rw [hw1, ← hrs]
      simpa using h0
    · intro x' c'' s' e' sums hx' hn' ho' hsl hc'' hext hA'
      simp only [uncurry_apply_pair, prep_branch_ok, bind_tc_ok]
      change Meets _ _ _ (levels I x' c'' cmp1 left fresh >>= fun z => Kc z.1 z.2) _ _ _
      have hsh := hW.fine.shown
      have hpre : m1.PreLand sums := by simp [Prog.PreLand, hsl, Prog.waiting]; omega
      have hseg := fun ys => (hK1 ys).1.land sums
      have hg := hW.grows
      have hlen' : (segsOf cmp1).map (·.length) = halved ((segsOf cmp).map (·.length)) := hl1
      obtain ⟨ht1', ht2', htc, htp⟩ := hT
      have hN1 : (segsOf cmp1).length = N := by
        rw [← hN, ← List.length_map (f := fun l : List (ℕ × ℕ) => l.length), hlen1]; simp
      refine ih hx' ho' hn' hc'' (hW.fine.land hpre) (fun _ _ => rfl) (fun ys => (hseg ys).1) (hseg 0).2 hN1 (eqLen_halved hlen1 hEq)
        (fun j hj => by
          have := hform (j + 1) (by rw [hrl1] at hj; omega)
          rw [hl1, ← Function.iterate_succ_apply, show n + 1 + j - 1 = n + (j + 1) - 1 by omega]
          exact this)
        (fun hd => hsame.1.trans (hfol0 hd)) (by rw [hrl1]; omega)
        (by rw [hrl1]; omega) (by rw [hrl1]; exact hA') ?_ (fun y σ hyn h1 h2 h3 => hquiet y σ hyn (by omega) (by omega) h3) ?_ ?_ ?_
        (by rw [hrl1]; omega)
      · intro x3 s3 c3 m3 cmp3 K3 e3 hx3 hn3 ho3 hc3 hext3 hf3 hw3 hrl3 hK3 hfree3 ht3 htt3 hcnt3 hpr3 hwl3 hwr3 hls3 hlp3 hvp3 hsg3 hval3 hkp3
          hdl3 hfo3 hA3
        rw [hlen'] at ht3 hcnt3 hpr3 hwr3 hls3
        refine hok x3 s3 c3 m3 cmp3 K3 e3 hx3 (by rw [hn3]; omega) ho3 hc3 (hW.ext.trans (hext.trans hext3)) hf3 hw3 hrl3 hK3
          hfree3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [show n + (J + 1) = n + 1 + J by omega]; exact hA3)
        · rw [ht3]; simp only [roundsSize, Prog.land]; omega
        · rw [htt3]; exact ht2'
        · rw [hcnt3]; simp only [roundsSize, Prog.land, Prog.count] at htc ⊢; omega
        · rw [hpr3]; simp only [roundsSize, Prog.land, Prog.products] at htp ⊢; omega
        · exact hg.wires.1.trans hwl3
        · have := hg.wires.2; simp only [roundsRoom, Prog.land] at hwr3 ⊢; omega
        · have := hg.lists.2; simp only [roundsRoom, Prog.land] at hls3 ⊢; omega
        · exact hg.lists.1.trans hlp3
        · have e : (m1.land sums).values = m1.values ++ sums := rfl
          rw [e, hsame.2.2.2.2] at hvp3
          exact (List.prefix_append m.values sums).trans hvp3
        · rw [hsg3, hlen', Function.iterate_succ_apply]
        · intro w hw ys
          have hw1 : w < m1.wires := lt_of_lt_of_le hw hg.wires.1
          rw [hval3 w hw1 ys]
          exact (hg.old w hw).2 ys
        · exact hg.kept.trans hkp3
        · rw [hdl3]; exact hsame.2.2.1
        · rw [hfo3]; exact hsame.1
      · rw [hlen']; simp only [Prog.Spare, roundsSize, Prog.land, Prog.count, Prog.products] at hsp htc htp ⊢; omega
      · rw [hlen']
        have := hg.wires.2; have := hg.lists.2
        simp only [Prog.Fits, roundsRoom, Prog.land] at hfit ⊢; omega
      · rw [hlen']; simp only [Prog.PreTake, roundsSize, Prog.land, hsame.2.2.1] at ht ht1' ⊢; omega
    · intro err z
      rcases z with ⟨z1, z2⟩
      obtain ⟨L', e, hl⟩ := herr err (z1, z2, cmp1)
      refine ⟨L', ?_, hl⟩
      simp only [uncurry_apply_pair, prep_branch_err, prep_residual_err, bind_tc_ok]
      exact e

end Refine.MoulinMajorityFull.Key
