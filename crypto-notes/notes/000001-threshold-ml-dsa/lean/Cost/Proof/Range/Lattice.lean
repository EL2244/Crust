import Cost.Proof.Range.Queries
/-! # The lattice solvers: the game's host over the simulation, over the programs of one signer -/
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
open Common.Ladder (Written)
open Short (Mem memory hostBy hostCode Few Computes perMove closing)
open Cost.Nilas (left beside lowCode table_after writes_mono ends_and ring_made drawn_made world_made ex_bind' aside_beside)
variable {F : Form} {V : View F} {g : ℕ} {α' β γ : Type}

theorem ex_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {J : Port Q R} {J' : Port Q' R'} {S : ℕ → Rep σ} {h c c'} (H : Hosts lib 0 J J' S h c')
    {P : α → Val × ℕ → ℕ → Prop} {p : Prog Q R α} {v} (hp : Sim 0 J P p (run lib c v)) {s t k} (hS : S k s t) :
    Sim 0 J' (fun a (z : Val × ℕ) e => ∃ y j k', P a.1 y j ∧ z.1.fst = y.1 ∧ S k' a.2 z.1.snd ∧ z.2 + e + k' ≤ y.2 + j + k + 1)
      (p.serve h s) (run lib (.serve c c') (pair v t)) := by
  rw [run_serve]
  refine (Sim.serve H hp s t k 0 hS).right _ ?_
  rintro a z e ⟨j, k', h1, h2, h3⟩
  exact ⟨z.1, j, k', h1, rfl, h2, by simp only; omega⟩
abbrev above (g : ℕ) : ℕ := 3 * g + 2 ^ 15
theorem toll_over (g n : ℕ) : 2 * toll g (n + 1088) + 15 * n + 49000 ≤ toll (above g) n := by
  unfold toll; rw [Nat.add_div_right _ (by decide)]
  have : n < 1088 * (n / 1088 + 1) := by omega
  generalize n / 1088 = k at *
  nlinarith
theorem toll_times (a b g n : ℕ) : 1088 * toll (a * g + b) n ≤ 1088 * (a * toll g n) + b * (n + 2176) := by
  unfold toll
  have : 1088 * (n / 1088) ≤ n := by omega
  generalize n / 1088 = k at *
  nlinarith [Nat.mul_le_mul_left b this]
theorem onH_left {G : Setting} (p : Prog (bare g).Q (bare g).R β) : (onH call p).via (left (Side.Ans (G := G))) = onH (toAt G) p :=
  (Common.via_via ..).trans (congrArg (Prog.via · p) (funext fun | .inl y => rfl | .inr e => e.elim))
section
variable [Roomy F]
abbrev one (F : Form) : ShortLived.Signer := F.r.signer F.n
instance : Few (one F).cap := ⟨(small (F := F)).2.2.2.2.1.trans (by decide)⟩
variable (F) in
def signerCode (sis : Bool) : Code := hostCode (one F).cap (one F).B (small (F := F)).2.2.2.1 sis (Short.enc_made (small (F := F)).2.1).code
  (Short.point_made (small (F := F)).2.1 (small (F := F)).2.2.1).code
variable (V g) in
abbrev underAt (sis : Bool) := beside (Side.Ans (G := V.G)) fun x s => onH call (hostBy (bare g) (one F) sis x s)
variable (F g) in
abbrev under (sis : Bool) := underAt F.view g sis
theorem still {u : Shape} (t : Val) (n) : (Shape.table (num 0) u).Writes keyBits t t n := ⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩
/-- Each move of the one signer leaves a credit Γ, which counts its writes to the table. -/
theorem low_hosts (sis : Bool) (Γ : ℕ) (t₀ : Val) : Hosts lib 0 (lowAt V.G (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)) (wire (Plain V.G) g (long g))
    (fun k s t => memory s t ∧ ∃ j, k = j * Γ ∧ (Shape.table (num 0) slot).Writes keyBits t₀ t.fst (j * 60000))
    (underAt V g sis) (lowCode (signerCode F sis)) where
  pass _ _ _ h := nomatch h
  call x v s t k e hs := by
    obtain rfl : v = code x := Sum.inl.inj e
    obtain ⟨hs, i, rfl, wr⟩ := hs
    let J := lowAt V.G (above g) (2 ^ 31 + toll g (2 ^ 15) + Γ)
    have close {n d} (h : Ex lib 0 (wire (Plain V.G) g (long g)) (pair (code x) t) (underAt V g sis x s) (fun y z => sized (2 ^ 17) (α := LowsAt V.G x) y.1 z.fst ∧ memory y.2 z.snd ∧
          (Shape.table (num 0) slot).Writes keyBits t.fst z.snd.fst (d * 30000)) (lowCode (signerCode F sis)) n) (e : n + 1 + d * Γ ≤ J.fee x) :=
      h.out.mono fun y z j ⟨a, b⟩ => (⟨a.1, (i + d) * Γ, ⟨a.2.1, i + d, rfl, writes_mono (table_after wr a.2.2).1 (by omega)⟩, by rw [Nat.add_mul]; omega⟩ :
        J.reply x y.1 z.1.fst ∧ ∃ k', (memory y.2 z.1.snd ∧ ∃ j, k' = j * Γ ∧
          (Shape.table (num 0) slot).Writes keyBits t₀ z.1.snd.fst (j * 60000)) ∧ z.2 + 1 + j + k' ≤ J.fee x + i * Γ)
    rcases x with x | z
    · by_cases hx : x.isHash
      · obtain y | _ | _ | _ := x <;> try cases hx
        obtain ⟨tbl, pw, dw, rfl, h1, h2⟩ := hs
        have a := ex_onH (G := V.G) (Short.hash_move (O := bare g) (S := one F) (rest := pair pw dw) h1 y)
        rw [bare_toll] at a
        have b : Ex lib 0 (wire (Plain V.G) g (long g)) _ ((·, s) <$> _) (fun y z => sized (2 ^ 17) y.1 z.fst ∧ memory y.2 z.snd ∧
            (Shape.table (num 0) slot).Writes keyBits tbl z.snd.fst (0 * 30000)) (.pair readCode .snd)
            (toll g (1 + (code y).size + 1) + 4 * (1 + (code y).size + 1) + 2 ^ 15 + 2) :=
          ⟨(a.out.maps (·, s) fun r => (pair r.1 (pair tbl (pair pw dw)), r.2 + 1 + 1)).mono (by
            rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩
            exact ⟨⟨sized_le (show 2050 ≤ _ by decide) p, ⟨tbl, pw, dw, rfl, h1, h2⟩, still _ _⟩,
              (show z.2 + 1 + 1 + j = z.2 + j + 2 by omega).trans_le (Nat.add_le_add_right p' 2)⟩)⟩
        rw [← show underAt V g sis (.inl (.hash y)) s = (·, s) <$> onH (toAt V.G) ((bare g).overlay s.2.1 y) from (onH_left _).trans (Common.via_map ..)] at b
        refine close (ex_zero (k := 3) rfl ((ex_zero (k := 3) rfl b).after (k := 5) rfl)) ?_
        have := toll_over g (1 + (code y).size + 1); have := toll_mono g (show 1 + (code y).size + 1 ≤ 1 + (code y).size + 1 + 1088 by omega)
        change _ ≤ toll (above g) (code y).size
        have := toll_over g (code y).size; have := toll_mono g (show 1 + (code y).size + 1 ≤ (code y).size + 1088 by omega); omega
      · have a := ex_onH (G := V.G) (Short.move_ex (O := bare g) (S := one F) (t := 2 ^ 29) (small (F := F)).2.2.2.1 sis
          (Short.computes_of ((Short.enc_made (small (F := F)).2.1).spec _) (by norm_num) (by norm_num))
          (Short.computes_of ((Short.point_made (small (F := F)).2.1 (small (F := F)).2.2.1).spec _) (by norm_num) (by norm_num)) hs x hx)
        rw [← onH_left] at a
        let n := (code (α := ShortLived.Move (one F).X (one F).Off) x).size
        have t₁ := toll_over g n; have t₂ := toll_ge g n; have t₃ := toll_ge g 16200
        have t₄ := toll_mono g (show 16200 + 1088 ≤ 2 ^ 15 by omega)
        have fee : J.fee (.inl x) = 2 ^ 31 + toll g (2 ^ 15) + Γ + toll (above g) n := by cases x; exacts [absurd rfl hx, rfl, rfl, rfl]
        obtain ⟨j, e⟩ : ∃ j, (code x).fst = num (j + 1) := by cases x; exacts [absurd rfl hx, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩]
        exact close (d := 1) (ex_zero (k := 3) rfl ((ex_pos (w := num (j + 1)) (k := 3) (e ▸ rfl) (by simp) (a.mono (fun _ _ u => ⟨u.1, u.2.1,
          u.2.2.elim (fun e => e ▸ still _ _) fun ⟨x, o, l, e⟩ => e ▸ writes_mono (writes_one l o) (by decide)⟩) le_rfl)).after (k := 5) rfl))
          (by rw [fee]; unfold perMove; simp only [n] at *; omega)
    · have a : Ex lib 0 (wire (Plain V.G) g (long g)) (pair (code (.inr z : ToSigner V.G ⊕ _)) t) (call (R := Plain V.G) (.inr z)) (sized (2 ^ 17)) (.comp .ask .fst)
          (2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 61 * g + 2) :=
        ⟨Sim.ask (J := wire (Plain V.G) g (long g)) (x := .inr z) (k := .ret) (k' := fun w => .ret (w, 1 + (2 + (code z).size + 1) + 1)) rfl fun r w hr => .ret ⟨hr, by
          have : long g (pair (num 1) (code z)) ≤ 61 * g := by unfold long; split_ifs <;> omega
          change 1 + (2 + (code z).size + 1) + 1 + (0 + (toll g (2 + (code z).size + 1) + long g (pair (num 1) (code z)))) ≤ _; omega⟩⟩
      have b : Ex lib 0 (wire (Plain V.G) g (long g)) _ ((·, s) <$> _) (fun y w => sized (2 ^ 17) (α := Side.Ans z) y.1 w.fst ∧ memory y.2 w.snd ∧
          (Shape.table (num 0) slot).Writes keyBits t.fst w.snd.fst (0 * 30000)) (.pair (.comp .ask .fst) .snd)
          (2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 61 * g + 2 + 2) :=
        ⟨(a.out.maps (·, s) fun r => (pair r.1 t, r.2 + 1 + 1)).mono (by
          rintro _ _ j ⟨o, z, ⟨p, p'⟩, rfl, rfl⟩
          exact ⟨⟨p, hs, still _ _⟩, (show z.2 + 1 + 1 + j = z.2 + j + 2 by omega).trans_le (Nat.add_le_add_right p' 2)⟩)⟩
      refine close (ex_pos (w := num 1) (k := 3) rfl (by simp) b) ?_
      have := toll_over g (code z).size; have := toll_mono g (show 2 + (code z).size + 1 ≤ (code z).size + 1088 by omega)
      change _ + (2 + (code z).size + 1 + toll g (2 + (code z).size + 1) + 61 * g + 2 + 2) + 1 + 1 + 0 * Γ ≤ toll (above g) (code z).size + 61 * (3 * g + 2 ^ 15)
      omega
omit [Roomy F] in
theorem commit_served (sis : Bool) (e : Label V.G) (op) (K : Shown V.G) (T : DrawnAt V.G) (m) (hs : ∀ e, K e ≠ none → T (.sealed e) ≠ none) :
    ((answerG e op K).serve held T).serve (underAt V g sis) m = (fun r => (((r, K), T), m)) <$> tableQuery g (K, T) m.2.1 (.commit e op) := by
  simp only [tableQuery, cellOf]
  have e₁ : answerG e op K = match (K e).filter (·.1 = op) with
    | some y => (fun o : Dig × Cover V.G => ((o.1, y.2), K)) <$> call (Sum.inr (Own.sealed e))
    | none => (call (Sum.inr (Own.cm e op)) : Lower V.G Dig) >>= fun d => (fun p => ((d, p), K)) <$> call (Sum.inr (Own.pad e d)) := by
    unfold answerG
    simp only [bind, StateT.bind, MonadState.get, getThe, MonadStateOf.get, StateT.get, pure, Prog.bind]
    cases (K e).filter (·.1 = op) <;> rfl
  rw [e₁]
  cases w : (K e).filter (·.1 = op) with
  | none => rfl
  | some y =>
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 (hs e fun u => by rw [u] at w; cases w)
    simp only [Common.serve_map, Common.serve_call, held, ho, Option.bind_some, Option.map_some, Option.elim_some]; rfl
end
variable [Fine F]
variable (E : Fin F.G.f ↪ Party F.G) (τ : Fin F.U)
/-- The three hosts as one. -/
def whole (g : ℕ) (sis : Bool) (a : Rho × Mat) (k : Ring F) (y : Move F.G) (s : (State F.G × Shown F.G × Drawn F) × Mem (one F).cap) :
    Prog _ (Plain F.G) (y.Reply × (State F.G × Shown F.G × Drawn F) × Mem (one F).cap) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (host a y s.1.1).serve (simHost E τ a.2 k) s.1.2).serve (under F g sis) s.2
omit [Fine F] in
theorem query_served (sis : Bool) (a k) (y : Move F.G) (hy : y.isHash) (s) (hs : ∀ e, s.1.2.1 e ≠ none → s.1.2.2 (.sealed e) ≠ none) :
    whole E τ g sis a k y s = (·, s) <$> tableQuery g s.1.2 s.2.2.1 y := by
  obtain ⟨⟨st, K, T⟩, m⟩ := s
  obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
  · have e : under F g sis (.inl (.hash x)) m = (·, m) <$> onH (toH F) ((bare g).overlay m.2.1 x) := (onH_left _).trans (Common.via_map ..)
    change (fun r => (r.1.1, r.1.2, r.2)) <$> (under F g sis (.inl (.hash x)) m >>= fun r => pure ((r.1, st, K, T), r.2)) = _
    rw [e]; simp only [_root_.map_bind, bind_map_left, map_pure, bind_pure_comp, Functor.map_map]; rfl
  · have e₀ : whole E τ g sis a k (.commit e op) ((st, K, T), m) =
        (fun r => (r.1.1.1, (st, r.1.1.2, r.1.2), r.2)) <$> ((answerG e op K).serve held T).serve (under F g sis) m := by
      simp only [whole, host, Common.serve_map, Common.serve_call, simHost, inner, simulated, Functor.map_map]
      exact (congrArg _ (Common.serve_map ..)).trans (Functor.map_map ..)
    rw [e₀, commit_served (V := F.view) sis e op K T m hs, Functor.map_map]
omit [Fine F] in
theorem keys_served {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (f : Bytes → Prog Q R Out) (f' : Bytes → Prog Q' R' Out) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) (n L : ℕ) :
    (each n fun _ => (stock L).keygen.via f).serve h s = (·, s) <$> each n fun _ => (stock L).keygen.via f' := Nilas.keys_served f f' h s n
/-- The reduction before its own oracles are drawn aside. -/
def before (A : Adversary F.G) (a : Rho × Mat) : Lower F.G (Bytes × List Sig) := do
  let k ← each F.N fun _ => (stock F.L).keygen.via fun x => call (Sum.inl (ShortLived.Move.hash x : ToSigner F.G))
  let r ← ((A (a, fun i => (k i).1)).serve (host a) .empty).serve (inner E τ a.2 k) fun _ => none
  pure (r.1.1.msg, r.1.1.sigs)
omit [Fine F] in
theorem toOne_eq (A : Adversary F.G) (a : Rho × Mat) : toOne E A τ a = aside (V := ShortLived.Move.Reply) Own.law (before E τ A a) := by
  refine congrArg (aside _) (congrArg (Prog.bind _) (funext fun k => congrArg (Prog.bind · _) (congrArg (Prog.serve · _ _) (funext fun x => ?_))))
  cases x <;> rfl
omit [Fine F] in
theorem serve_beside {Q Q' α σ κ : Type} {R : Q → Type} {R' : Q' → Type} (h : κ → (x : Q) → σ → Prog Q' R' (R x × σ)) (c : κ) (p : Prog Q R α) : ∀ s,
    p.serve (fun x (s : κ × σ) => (fun r => (r.1, s.1, r.2)) <$> h s.1 x s.2) (c, s) = (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (Cost.bind_bind ..).trans (.trans (congrArg _ (funext fun r => ih r.1 r.2)) (Cost.bind_bind ..).symm)
omit [Fine F] in
theorem before_served (sis : Bool) (A : Adversary F.G) (a : Rho × Mat) (m : Mem (one F).cap) :
    (Prod.fst <$> (before E τ A a).serve held fun _ => none).serve (under F g sis) m = (each F.N fun _ => (stock F.L).keygen.via (toH F)) >>= fun k =>
      (fun r => ((r.1.msg, r.1.sigs), r.2.2)) <$> (A (a, fun i => (k i).1)).serve (whole E τ g sis a k) ((.empty, fun _ => none, fun _ => none), m) := by
  rw [before, Common.serve_seq, keys_served _ (fun x => call (R := Lows F) (.inl (.hash x))) held, bind_map_left, _root_.map_bind]
  refine (Common.serve_seq ..).trans ((congrArg (· >>= _) (keys_served _ (toH F) (under F g sis) m _ _)).trans ((bind_map_left ..).trans (congrArg _ (funext fun k => ?_))))
  dsimp only
  rw [bind_pure_comp, Common.serve_map, Common.serve_serve_pair (inner E τ a.2 k) held]
  change (Prod.fst <$> (_ <$> (_ <$> ((A (a, fun i => (k i).1)).serve (host a) .empty).serve (simHost E τ a.2 k) (fun _ => none, fun _ => none)))).serve _ m = _
  rw [Common.serve_serve_pair (host a) (simHost E τ a.2 k), Functor.map_map, Functor.map_map, Functor.map_map]
  exact (Common.serve_map ..).trans ((congrArg _ (Common.serve_serve_pair ..)).trans (Functor.map_map ..))
end Cost.Range
