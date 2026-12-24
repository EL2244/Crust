import Cost.Proof.Short.Last
import Cost.Proof.Noise.Gaussians
/-! # The programs around the forger: their steps and their laws -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Short
open Classical Common ShortLived Val Cost.Mldsa Cost.Ladder Finset Function
open Data (code)
open Common.Ladder (Written)
open Circuit Shape
variable {E : Library} {O : Oracles} {v : Val} {c c' d : Code} {m m' cap B t : ℕ} {S : Signer} [Coded S] {α' : Type}

/-! ## The first step -/
def keptBy (B : ℕ) (cs : Fin cap → Fin 256 → ℤ) : Fin cap → Fin 256 → ℤ :=
  chosen (fun k => Fits B (keptUpTo B (spread cs) k ++ [spread cs k])) cs 0
abbrev Source (O : Oracles) (cap : ℕ) := (Fin cap → Fin 256 → ℤ) → Instance → Prog O.Q O.R (Vec 6 Fq × (Fin cap → Pair))
def begun (B : ℕ) (i : Instance) (x : (Fin cap → Out) × (Fin cap → Fin 256 → ℤ)) (y : Vec 6 Fq × (Fin cap → Pair)) : Mem cap :=
  ((i.1, y.1, x.1, keptBy B x.2, y.2, fun k => charge (x.2 k)), [], none, fun _ => none)
def firstBy (O : Oracles) (B : ℕ) (src : Source O cap) (i : Instance) : Prog O.Q O.R ((Rho × Mat) × Mem cap) := do
  let x ← aheadBy O cap
  (fun y => (i.1, begun B i x y)) <$> src (keptBy B x.2) i
/-- The code d draws the image part and the hints, from the kept challenges and the instance. -/
def Sources (O : Oracles) (src : Source O cap) (d : Code) (n : ℕ) : Prop := ∀ cs i u w, table ball cs u → held i w →
  Ex O.library 0 O.port (pair u w) (src cs i) (both (vec 6) (table (pairOf 60))) d n
theorem first_made (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) (d : Code) : Made (d.size + 17000) fun c => ∀ (O : Oracles) src n, Sources O src d n →
    ∀ i, Ex O.library 0 O.port (code i) (firstBy (cap := cap) O B src i) (both (sized (2 ^ 18)) memory) c
      (n + 925000000000 + 8192 * O.fix + 8192 * 390 * O.slope) := by
  have : Sized d d.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun O src n hs i => ?_, ?_⟩
  · exact Ex.mono (ex_bind ((ahead_made cap).spec O (code i)) fun x => by
      have a := (⟨_, _, rfl, x.ok.2, le_rfl⟩ : Ev O.library (pair (code i) x.w) x.a.2 (table fair) (.comp .snd .snd) 3)
      have b := a.comp ((charges_made cap).spec _ x.a.2)
      have h1 : Ev O.library (pair (code i) x.w) i.1.1 bytes32 (.comp .fst (.comp .fst .fst)) 5 :=
        ⟨_, _, rfl, ⟨rfl, Small.out (α := Fin 32 → Fin 256) _⟩, le_rfl⟩
      have h2 := evAfter (v := pair (code i) x.w) (c' := .comp .snd (.comp .fst .fst)) (loadMat.spec O.library i.1.2) rfl
      have h3 := evAfter (v := pair (code i) x.w) (c' := .comp .snd .fst) (loadSix.spec O.library i.2) rfl
      exact Ex.once (x := ((fun k => charge (x.a.2 k)), i)) (fun _ => (fun y => (i.1, begun B i x.a y)) <$> src (keptBy B x.a.2) i)
        (r := fun z w => table dues (fun k => charge (x.a.2 k)) w.fst ∧ held i w.snd) (r' := both (sized (2 ^ 18)) memory)
        ((ev_both b (ev_both (ev_both h1 h2) h3)).as fun _ => id) fun p => by
        have f := (⟨_, _, rfl, fun k => by simp only [spread_fin]; exact p.ok.1 k, le_rfl⟩ : Ev O.library (pair (pair (code i) x.w) p.w)
          (fun k : Fin cap => charge (spread x.a.2 k)) (table dues) (.comp .fst .snd) 3).comp ((flags_made cap B hB).spec _ (spread x.a.2))
        have k := f.via ((ev_up a).as (r' := table ball) fun _ u k => (u k).1) ((chosen_made cap).spec _ _ x.a.2)
        exact Ex.once (x := keptBy B x.a.2) (fun _ => (fun y => (i.1, begun B i x.a y)) <$> src (keptBy B x.a.2) i)
          (r := fun _ => table ball (keptBy B x.a.2)) (k.as fun _ => id) fun z =>
          Ex.mapBy ((hs _ i z.w p.w.snd z.ok p.ok.2).after (c' := .pair .snd (.comp .snd (.comp .snd .fst))) (k := 7) rfl) fun y =>
          (⟨pair (code i.1) (pair (num 0) (pair (pair p.w.snd.fst (pair y.w.fst (pair x.w.fst (pair z.w (pair y.w.snd p.w.fst))))) (pair (num 0) (num 0)))),
            _, rfl, ⟨⟨rfl, size_seed i.1⟩, _, _, _, rfl, Tbl.blank, ⟨p.ok.2.1, y.ok.1, x.ok.1, z.ok, y.ok.2, p.ok.1⟩, ⟨rfl, fun _ => get_zero _⟩,
              Nat.zero_le _⟩, le_rfl⟩ : Ev O.library (pair (pair (pair (pair (code i) x.w) p.w) z.w) y.w) (i.1, begun B i x.a y.a) _
            (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) (.pair (.num 0) (.pair (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))
              (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) (.pair (.comp .snd .fst) (.pair (.comp .snd .snd)
                (.comp .fst (.comp .snd (.comp .fst .fst)))))))) (.pair (.num 0) (.num 0))))) 55)) (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)

/-! ## The layer and its certificate -/
instance : Faithful S.X := Coded.shown_standard.faithful
instance : ∀ x : Move S.X S.Off, Faithful x.Reply
  | .hash _ => inferInstanceAs (Faithful Out) | .key .. => inferInstanceAs (Faithful (Option (Vec 6 Fq)))
  | .open .. => inferInstanceAs (Faithful (Option S.X)) | .answer _ => inferInstanceAs (Faithful (Option (Vec 5 ℤ)))
def tagIs (k : ℕ) : Code := ap .eq (.comp .fst .fst) (.num k)
theorem run_tag (a b : ℕ) (x w : Val) : run E (tagIs b) (pair (pair (num a) x) w) = pure (num (if a = b then 1 else 0), a.size + 2 * b.size + 8) := by
  simp only [tagIs, run]
  change Prog.ret (_, _) = Prog.ret _
  simp only [Op.run, Val.fst, Val.snd, Val.size, Val.num.injEq]
  congr 2; omega
def hostCode (cap B : ℕ) [Few cap] (hB : B ≤ 2 ^ 20) (sis : Bool) (c c' : Code) : Code :=
  .ite (tagIs 1) (key_move sis).code (.ite (tagIs 2) (open_move cap c c').code (answer_move cap B hB).code)
theorem size_hostCode [Few cap] (hB : B ≤ 2 ^ 20) (sis : Bool) : (hostCode cap B hB sis c c').size ≤ c.size + c'.size + 23000 := by
  unfold hostCode tagIs; exact Sized.out.trans (by norm_num [size_log]; omega)
/-- The steps of the answer to a move of j bits. -/
def perMove (O : Oracles) (t j : ℕ) : ℕ := 452000000 + 2 * t + 2 * O.fix + 16200 * O.slope + 14 * j + O.slope * j
theorem move_ex [Few S.cap] (hB : S.B ≤ 2 ^ 20) (sis : Bool) (hf : Computes O c S.form t) (hp : Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t)
    {s : Mem S.cap} {w : Val} (hs : memory s w) : ∀ x : Move S.X S.Off, ¬ x.isHash → Ex O.library 0 O.port (pair (code x) w) (hostBy O S sis x s)
      (after w.fst) (hostCode S.cap S.B hB sis c c') (perMove O t (code x).size - (code x).size)
  | .hash _, h => absurd rfl h
  | .key r o, _ => (ex_pos (run_tag 1 1 _ w) (by simp) (Ex.pure (h := (key_move sis).spec _ _ r.val o s w hs))).mono (fun _ _ => id)
      (by unfold perMove; norm_num [size_log]; omega)
  | .open k msg g o, _ => (ex_zero (run_tag 2 1 _ w) (ex_pos (run_tag 2 2 _ w) (by simp)
      ((open_move S.cap c c').spec O S sis t rfl hf hp s k msg g o w hs))).mono (fun _ _ => id) (by
        have e : (code msg).size + (code k).size ≤ (code (.open k msg g o : Move S.X S.Off)).size := by
          change _ ≤ _ + ((code k).size + ((code msg).size + _ + 1) + 1) + 1; omega
        have := Nat.mul_le_mul_left O.slope (le_self_add.trans e)
        unfold perMove; norm_num [size_log]; omega)
  | .answer k, _ => (ex_zero (run_tag 3 1 _ w) (ex_zero (run_tag 3 2 _ w) (Ex.pure (h := (answer_move S.cap S.B hB).spec _ k s w hs)))).mono (fun _ _ => id) (by
        have e : (code k).size ≤ (code (.answer k : Move S.X S.Off)).size := by change _ ≤ _ + (code k).size + 1; omega
        unfold perMove; norm_num [size_log]; omega)
theorem hash_move {T : Written} {tbl rest : Val} {n : ℕ} (h : Tbl n T tbl) (x : Bytes) :
    Ex O.library 0 O.port (pair (code (.hash x : Move S.X S.Off)) (pair tbl rest)) (O.overlay T x) (sized O.ρ) readCode
      (O.toll (code (.hash x : Move S.X S.Off)).size + 4 * (code (.hash x : Move S.X S.Off)).size + 2 ^ 15) := by
  rw [show (code (.hash x : Move S.X S.Off)).size = (code x).size + 2 from show 1 + (code x).size + 1 = _ by omega]
  exact ((overlay_toll h x).after (c' := .pair (.comp .snd .fst) (.comp .fst .snd)) (k := 7) rfl).mono
    (fun _ _ p => ⟨p.1, p.2.trans O.hash_fits⟩) (by omega)
theorem answers_of [Few S.cap] (hB : S.B ≤ 2 ^ 20) (sis : Bool) (hf : Computes O c S.form t) (hp : Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t)
    (a b : Code) {s : Mem S.cap} {w : Val} (hs : memory s w) : Answers O S ⟨a, readCode, hostCode S.cap S.B hB sis c c', b⟩ w := by
  have move := move_ex hB sis hf hp hs
  obtain ⟨tbl, pw, dw, rfl, h1, h2, h3, h4⟩ := hs
  have few : s.2.1.length ≤ S.cap := h4.trans ((card_le_univ _).trans (Fintype.card_fin _).le)
  refine ⟨?_, fun a => wired_read rfl h1 a _, kept_form h1 fun f x => value_comp (c := overlayCode) rfl, ⟨S.cap * cellBits, ?_, (h1.mono few).2.2.2, trivial⟩, fun x hx => ?_⟩
  · rintro (y | y | y | y) hy
    · exact ((hash_move (S := S) h1 y).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ =>
        ⟨by clear * - l l'; beta_reduce; omega, ⟨a, p.1.symm⟩, p.2⟩
    all_goals cases hy
  · rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right (by decide)
  · refine Ends.mono ?_ ((move x hx).out.ends (grounded O) 0)
    rintro r - ⟨_, _, ⟨⟨-, -, q⟩, -⟩, -⟩
    refine ⟨28694, show 28694 < 32768 by decide, ?_, trivial⟩
    rcases q with q | ⟨x, o, l, q⟩ <;> rw [q]
    exacts [⟨∅, fun _ _ _ => rfl, by simp [apart_self, Val.fst]⟩, writes_one l o]
def layerBy (O : Oracles) (S : Signer) (sis : Bool) (first : Instance → Prog O.Q O.R ((Rho × Mat) × Mem S.cap))
    (last : Bytes × List Sig → Mem S.cap → Prog O.Q O.R α') :
    Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) Instance O.R α' :=
  ⟨Mem S.cap, Empty, Void, fun _ => .pure (), fun i => (first i).via (up O), fun x s => (hostBy O S sis x s).via (up O),
    fun a s => (last a s).via (up O)⟩
omit [Coded S] in
theorem run_layerBy (sis first) (last : Bytes × List Sig → Mem S.cap → Prog O.Q O.R α') (A : Adversary S) (i : Instance) :
    (layerBy O S sis first last).run A i = first i >>= fun y => (A y.1).serve (hostBy O S sis) y.2 >>= fun r => last r.1 r.2 := by
  refine .trans (congrArg (aside _) ?_) (aside_up (fun _ => .pure ()) _)
  refine .trans ?_ (Cost.via_bind _ _ _).symm
  refine congrArg (Prog.bind _) (funext fun y => .trans ?_ (Cost.via_bind _ _ _).symm)
  exact congrArg (Prog.bind · _) (serve_via' (up O) (hostBy O S sis) (A y.1) y.2)
theorem spends_of_leaves {Q α : Type} {R : Q → Type} {F : α → Prop} : ∀ {p : Prog Q R α}, Leaves F p → Law.Spends (fun _ => false) p 0 fun a _ => F a
  | .ret _, h => h | .draw _ _, h => fun b _ => spends_of_leaves (h b) | .ask _ _, h => ⟨le_rfl, fun r => spends_of_leaves (h r)⟩
variable [Data α'] [Nonempty α'] [Faithful α']
theorem runs [Few S.cap] (hB : S.B ≤ 2 ^ 20) (sis : Bool) (hf : Computes O c S.form t) (hp : Computes O c' (fun x : S.Off × S.X => S.point x.1 x.2) t)
    {first : Instance → Prog O.Q O.R ((Rho × Mat) × Mem S.cap)} {last : Bytes × List Sig → Mem S.cap → Prog O.Q O.R α'} {a b : Code} {n₀ n w z m T : ℕ}
    {out : Bytes × List Sig → ℕ} (h : ∀ i, Ex O.library 0 O.port (code i) (first i) (both (sized (2 ^ 18)) memory) a n₀)
    (h' : ∀ y s u, memory s u → Ex O.library 0 O.port (pair (code y) u) (last y s) (sized 50000) b (out y))
    (hT : ∀ y : Bytes × List Sig, y.2.length ≤ m → (code y).size ≤ z → n₀ + 2 ^ 18 + (n * perMove O t w + (out y + z + 50000)) ≤ T)
    (top : n₀ + 2 ^ 18 + n * perMove O t w ≤ T) {A : Adversary S} (hA : Capped A n w z m) :
    let M : Reduction := ⟨a, readCode, hostCode S.cap S.B hB sis c c', b⟩
    Runs O α' M A T ∧ ∀ i, Ladder.Same ((around O S α' M).run A i)
      (first i >>= fun y => (A y.1).serve (hostBy O S sis) y.2 >>= fun r => last r.1 r.2) := by
  intro M
  have C : Certified O.library 0 M Move.isHash (layerBy O S sis first last) (low O) (fun k s u => k = 0 ∧ memory s u)
      (2 ^ 18) (n₀ + 2 ^ 18) (2 ^ 18 + O.ρ) (fun y => O.toll (code y).size + 5 * (code y).size + 2 ^ 15)
      (fun x => perMove O t (code x).size) fun y => out y + (code y).size + 50000 := ⟨
    fun i hi => (lifted (h i).out).mono fun y z g ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.1, h1.2.trans (by omega)⟩, 0, ⟨rfl, h2⟩, by omega⟩,
    by
      rintro (y | y | y | y) s _ k hx ⟨-, tbl, pw, dw, rfl, h1, -⟩
      · exact lifted ((hash_move h1 y).out.left (·, s) fun r z g ⟨u, u'⟩ => ⟨⟨u.1, u.2.trans (Nat.le_add_left _ _)⟩, rfl, by omega⟩)
      all_goals exact Bool.noConfusion hx,
    by
      rintro x s u k hx ⟨rfl, hs⟩
      exact (lifted (move_ex hB sis hf hp hs x hx).out).mono fun y z g ⟨u, u'⟩ =>
        ⟨⟨u.1.1, u.1.2.trans (by omega)⟩, 0, ⟨rfl, u.2.1⟩, by unfold perMove at *; omega⟩,
    by
      rintro y s u k ⟨rfl, hs⟩
      exact (lifted (h' y s u hs).out).mono fun y z g ⟨h1, h2⟩ => ⟨h1.1, by have := h1.2; omega⟩⟩
  have charged (i) : Charged Move.isHash (fun x : Move S.X S.Off => perMove O t (code x).size) (fun y => out y + (code y).size + 50000) (A i)
      (n * perMove O t w + (T - (n₀ + 2 ^ 18 + n * perMove O t w))) :=
    Charged.of_calls (fun x hx hb => by
        have e : (code x).size ≤ w := by simpa [hx] using hb
        have := Nat.mul_le_mul_left O.slope e
        unfold perMove; omega) (hA i).1 (hA i).2.1
      (spends_mono (fun y (u : y.2.length ≤ m ∧ (code y).size ≤ z) => by
        have a := hT y u.1 u.2; have b := u.2; exact Nat.le_sub_of_add_le' (le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left b _) _) _) ((Nat.add_assoc ..).trans_le a))) (spends_of_leaves (hA i).2.2))
  have H := C.sound (A := A) Lands.rfl (fun z => z.elim) (fun z => z.elim) charged
  refine ⟨⟨?_, M.pointwise_below Move.isHash (m := anyCall) (show Plain anyCall M.ans 1 from (inferInstance : Plain anyCall readCode 1))
    (show readCode.simple by decide)⟩, fun i => ?_⟩
  · exact costs_mono (H.1 _ fun k s u hs _ => answers_of hB sis hf hp a b hs.2) (by omega)
  · rw [← run_layerBy]
    have H := H.2 i (size_instance i)
    rw [zero_mul] at H
    exact (same_of_close H).symm
end Cost.Short
