import Cost.Proof.Range.Rank
import Cost.Proof.Range.Program
import Cost.Proof.Range.Solvers
import Cost.Proof.Range.Late
import RangeKeys.Statement.Lists
/-! # Solvers for the first game without identity keys -/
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
open Cost.Nilas (left beside lowCode writes_mono world_made ex_bind' aside_beside ex_if)
variable {F : Form} {V : View F} {G : Setting} {α' : Type}

theorem bare_spec {p : Bytes} (h : p = []) (x t : Bytes) : x = p ++ x ++ (some []).getD t := by simp [h]
/-- The view with no identity keys, in which a vouch is the key. -/
abbrev Form.bare (F : Form) (h : F.pre = []) : View F := ⟨F.C, blank, fun pk _ => pk.encode, some [], fun pk t => bare_spec h pk.encode t⟩
/-- The moves that the layers send: no request for a signature. -/
def Asking (W : ℕ) (y : Move G) : Prop := Fit W y ∧ ∀ i m, y ≠ .sign i m
def moveFee (F : Form) (W : ℕ) (z : Fees) : Move G → ℕ | .ask _ _ x => actFee F W z x | _ => 0
/-- The steps for a move, by its kind. -/
def kindFee (F : Form) (g W : ℕ) : Move G → ℕ
  | .ask _ _ x => lots F x * (2 ^ 33 + 2 ^ 10 * g) + dealt' F x * 2 ^ 36 + 2 ^ 42 + 2 ^ 18 * g + 2 ^ 7 * toll g (W + 2 ^ 19) + 2 ^ 14 * W | _ => 2 ^ 10 + W
def Within (F : Form) [Data G.Γ.Sig] (g W n₀ : ℕ) (f : Move G → ℕ) (out : Forgery G → ℕ) : Prop := ∃ k, n₀ + 2 ^ 18 + k ≤ 2 ^ 42 + F.n * 2 ^ 36 + 2 ^ 14 * toll g (2 ^ 11) ∧
  (∀ y, f y + W ≤ kindFee F g W y) ∧ ∀ a m o, a.sigs.length ≤ m → (code a).size ≤ o → 2 * out a ≤ k + (m + 1) ^ 2 * (2 ^ 31 + 2 ^ 9 * o + 2 ^ 4 * toll g (o + 2 ^ 19))

/-! ## A request, in any view -/
def asking (a : Rho × Mat) (κ : Fin G.U) (l : Party G) (x : Ask G) (s : State G) : Step G (Option x.Value × State G) := if l ∈ G.C then pure (none, s) else act s κ l a x
theorem host_ask (a : Rho × Mat) (κ l) (x : Ask G) (s) : host a (.ask κ l x) s = (asking a κ l x s).via fun y => call (R := RangeKeys.Below G) (Sum.inl y) := by
  rw [host, asking]; split_ifs <;> rfl
theorem asking_under (a : Rho × Mat) (κ l) (x : Ask G) (s) : Under Met (fun r => Shows (.ask κ l x) r.1) (asking a κ l x s) := by
  have easy {x : Ask G} (h : ∀ r, Shows (.ask κ l x) r) : Under Met (fun r => Shows (.ask κ l x) r.1) (asking a κ l x s) := by
    rw [show (fun r : Option x.Value × State G => Shows (.ask κ l x) r.1) = fun _ => True from funext fun r => eq_true (h _)]; exact under_true _
  cases x
  case spares =>
    have one (p : Prop) [Decidable p] (e : Label G) : Under (R := Need.Ans) Met (fun v : Dealt × Pair × (Fin 17 → Fq) => Little 24 v.2.1) (if p then call (Need.spare e l) else pure 0) := by
      split_ifs
      exacts [fun r h => h, ⟨fun _ => (by decide : (code (0 : ℤ)).size ≤ 24), fun _ => (by decide : (code (0 : ℤ)).size ≤ 24)⟩]
    rw [asking]; split_ifs
    · exact nofun
    rw [act]; split
    · split_ifs
      · rename_i d _ _
        have all := Under.each (n := G.N) (T := fun v : Fin G.Λ → Dealt × Pair × (Fin 17 → Fq) => ∀ b, Little 24 (v b).2.1) fun i =>
          Under.each (n := G.Λ) fun b => one (i ∉ G.C ∧ d.Spare i b) (κ, i, b)
        exact Under.bind (fun v hv _ e => Option.some.inj e ▸ hv) all
      · exact nofun
    · exact nofun
  all_goals exact easy fun _ => trivial
variable [Roomy F]
variable (F) in
/-- On (the code of the move, the context, the state). -/
theorem asking_made : Made (2 ^ 17 + 2 ^ 9) fun c => ∀ {V : View F} W z a u s w κ l (x : Ask V.G), Fit W (.ask κ l x) → ctx V a u → state W s w →
    Ex lib 0 (stepPort V.G W z) (pair (code (.ask κ l x : Move V.G)) (pair u w)) (asking a κ l x s) (fun r t => both (sized (wide F)) (state W) r t ∧ Shows (.ask κ l x) r.1) c (actFee F W z x) := by
  have act := actCode F (earlyCode F) (lateCode F)
  have : Sized act.code (2 ^ 17 + 2 ^ 8) := ⟨(Exists.choose_spec act).2⟩
  refine ⟨.comp (.ite (ap .get (.comp .fst (.comp .snd (.comp .fst .snd))) (.comp .fst (.comp .snd .fst))) (.pair (.num 0) (.comp .snd .snd)) act.code) (.pair (.comp .snd .fst) .snd),
    fun {V} W z a u s w κ l x hx hu hs => ?_, Sized.out.trans (by decide +kernel)⟩
  have e : (code (.ask κ l x : Move V.G)).size = Nat.size 2 + 1 + ((code κ).size + ((code l).size + (code x).size + 1) + 1) + 1 := rfl
  have big : 2 ^ 41 ≤ actFee F W z x := by unfold actFee; omega
  let v := pair (code (κ, l, x)) (pair u w)
  have all {d : Decidable (l ∈ V.C)} := @ex_if _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d _ _ (evMem (h := rd (E := lib) (v := v) (.comp .fst (.comp .snd (.comp .fst .snd))) 7 hu.2.1)
    (h' := rd (r := sized 8) (.comp .fst (.comp .snd .fst)) 5 ⟨rfl, size_party l⟩)) (fun _ => Nilas.ex_pure (Short.ev_both (⟨_, 1, rfl, ⟨rfl, le_trans (by decide) (wide_min (F := F))⟩, le_rfl⟩ :
      Ev lib v (none : Option x.Value) (sized (wide F)) (.num 0) 1) (rd (.comp .snd .snd) 3 hs))) fun _ => act.spec W z a u s w κ l x hx.1 (by have := hx.2; omega) hu hs
  exact ⟨(Sim.under (J := stepPort V.G W z) (good := Met) (fun _ _ _ u => u.2) ((all.after (k := 5) rfl).mono (fun _ _ => id) (show _ ≤ actFee F W z x by omega)).out
    (asking_under a κ l x s)).mono fun _ _ _ ⟨⟨u, l⟩, v⟩ => ⟨⟨u, v⟩, l⟩⟩
variable {h : F.pre = []}
variable (h) in
/-- From the seed and matrix: the input of the adversary, and the context. -/
theorem opening_made : Made 6000 fun c => ∀ (a : Rho × Mat), Ev lib (code a) () (fun _ z => sized (wide F) (a, fun _ : Fin F.N => ()) z.fst ∧ ctx (F.bare h) a z.snd) c 5000000 := by
  have n := (ranges (F := F)).2.1
  apply Exists.intro
  refine ⟨fun a => ?_, ?_⟩
  · have keys := ev_store (E := lib) (v := code a) (f := fun _ : Fin F.N => ()) n (rd (r := table asCode) (.num 0) 1 fun _ => get_zero _)
    refine (((Nilas.code_pair (ev_id (x := a) rfl) keys).two ((world_made.spec lib a).two (((corrupt_made F.C).spec lib _).two
      (rd (r := asCode) (x := (some [] : Option Bytes)) (.pair (.num 1) (.num 1)) 5 rfl)))).as fun _ ⟨_, _, e, p, _, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => ?_).le (by decide +kernel)
    subst e e₁ e₂ p
    refine ⟨⟨rfl, ?_⟩, p₁, p₂, p₃, (by decide +kernel : (code (some [] : Option Bytes)).size ≤ 2 ^ 12)⟩
    have := size_seed a; have : (code fun _ : Fin F.N => ()).size ≤ F.N * (1 + 1) + 1 := Nilas.size_fn fun _ => le_rfl
    have := wide_ge (F := F)
    change (code a).size + (code fun _ : Fin F.N => ()).size + 1 ≤ _; omega
  · exact Sized.out.trans (by decide +kernel)

omit [Roomy F] in
theorem each_pure {Q β : Type} {R : Q → Type} (x : β) : ∀ n, (each n fun _ => (pure x : Prog Q R β)) = pure fun _ => x
  | 0 => congrArg Prog.ret (funext fun i => i.elim0)
  | n + 1 => by rw [each, each_pure x n]; exact congrArg Prog.ret (funext fun i => by cases i using Fin.cases <;> rfl)

/-! ## MSIS -/
omit [Roomy F] in
def dots {Q' : Type} {R' : Q' → Type} (lo : (z : Bytes ⊕ Side G) → Prog Q' R' (Plain G z)) : (x : Point G) → KeptAt G → Prog Q' R' (x.Ans × KeptAt G)
  | .h x, K => (·, K) <$> lo (.inl x) | .g e op, K => (·, K) <$> lo (.inr (.g e op)) | .coins e, K => drawing e K (K (.coins e))
variable (F) in
/-- On (the code of a point, (anything, the table of coins)). -/
def dotsCode (lo : Code) : Code := .ite (.comp .fst .fst) (.ite (Short.tagIs 1) (.pair (.comp lo (.pair (.num 1) .fst)) .snd) (drawCode (coin_made (F := F)).code)) (.pair (.comp lo .fst) .snd)
instance {lo : Code} {b : ℕ} [Sized lo b] : Sized (dotsCode F lo) (2 * b + 61700) :=
  ⟨by unfold dotsCode drawCode Short.tagIs; exact Sized.out.trans (by simp only [Nat.size_one]; omega)⟩
theorem dots_hosts {Q' : Type} {R' : Q' → Type} {J : Port Q' R'} {lo : (z : Bytes ⊕ Side V.G) → Prog Q' R' (Plain V.G z)} {lo' : Code} {γ α β : ℕ} {fix : Val}
    (h₀ : ∀ x, ∃ n, Ex lib 0 J (code (0, x)) (lo (.inl x)) asCode lo' n ∧ n + 20 ≤ toll γ (code (0, x)).size)
    (h₁ : ∀ e op, Ex lib 0 J (pair (num 1) (code (1, e, op))) (lo (.inr (.g e op))) asCode lo' (α - 40)) (hα : 40 ≤ α) (hβ : 2 ^ 30 + 2 ^ 24 ≤ β) :
    Hosts lib 0 (dotPort V.G γ α β) J (fun k K w => k = 0 ∧ w.fst = fix ∧ coinsAt K w.snd) (dots lo) (dotsCode F lo') where
  pass _ _ _ h := nomatch h
  call x v K w k e hs := by
    obtain rfl : v = dotted x := Sum.inl.inj e
    obtain ⟨rfl, hs⟩ := hs
    let S : Rep (KeptAt V.G) := fun K w => w.fst = fix ∧ coinsAt K w.snd
    have close {n} (h : Ex lib 0 J (pair (dotted x) w) (dots lo x K) (both ((dotPort V.G γ α β).reply x) S) (dotsCode F lo') n) (l : n + 1 ≤ (dotPort V.G γ α β).fee x) :=
      h.out.mono fun y z j ⟨a, b⟩ => (⟨a.1, 0, ⟨rfl, a.2⟩, by omega⟩ : (dotPort V.G γ α β).reply x y.1 z.1.fst ∧
        ∃ k', (k' = 0 ∧ S y.2 z.1.snd) ∧ z.2 + 1 + j + k' ≤ (dotPort V.G γ α β).fee x + 0)
    rcases x with x | ⟨l, op⟩ | l
    · obtain ⟨n, a, b⟩ := h₀ x
      exact close (ex_zero (k := 3) rfl (ex_still (S := S) (a.after (k := 1) rfl) hs)) (by simp only [dotPort]; omega)
    · exact close (ex_pos (w := num 1) (k := 3) rfl (by simp) (ex_pos (Short.run_tag 1 1 _ w) (by simp) (ex_still (S := S) ((h₁ l op).after (k := 4) rfl) hs)))
        (by simp only [dotPort, Nat.size_one]; omega)
    · exact close (ex_pos (w := num 2) (k := 3) rfl (by simp) (ex_zero (Short.run_tag 2 1 _ w) (draw_ex l hs.1 hs.2)))
        (by simp only [dotPort, Nat.size_one, show Nat.size 2 = 2 by decide]; omega)
variable (h) in
/-- The steps of the solver of MSIS. -/
def innerMsis (W : ℕ) : Base (F.bare h).G (Rho × Mat) _ (Plain (F.bare h).G) (Vec 5 Fq × Vec 6 Fq) where
  σ := (Rho × Mat) × State (F.bare h).G × KeptAt (F.bare h).G
  first a := pure ((a, fun _ => ()), a, .empty, fun _ => none)
  host y s := (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> ((host s.1 y s.2.1).via (RangeKeys.below s.1.2 fun _ => ())).serve (dots call) s.2.2
  last f s := pure (solution s.1.2 (candidates f))
  S s t := ctx (F.bare h) s.1 t.fst ∧ state W s.2.1 t.snd.fst ∧ t.snd.snd.fst = num 0 ∧ coinsAt s.2.2 t.snd.snd.snd
omit [Roomy F] in
variable (h) in
theorem inner_held (W : ℕ) (A : Adversary (F.bare h).G) (a : Rho × Mat) :
    (fun y => solution a.2 (candidates y.2.1)) <$> aside Point.law (body A a) = aside Side.law ((innerMsis h W).run A a) := by
  have keys : (each F.N fun _ => blank.keygen.via (RangeKeys.hash (G := (F.bare h).G))) = pure fun _ => ((), ()) := each_pure _ _
  have down {β : Type} (p : O (F.bare h).G β) (K) : (p.via (RangeKeys.apart call)).serve heldP K = p.serve (dots call) K := by
    rw [Common.serve_via]
    refine congrArg (p.serve · K) (funext fun z => funext fun K => ?_)
    rcases z with x | ⟨l, op⟩ | l
    exacts [rfl, rfl, Common.serve_call ..]
  have all {β : Type} (p : Prog (Move (F.bare h).G) Move.Reply β) : ∀ s K, p.serve (innerMsis h W).host (a, s, K) =
      (fun r => (r.1.1, a, r.1.2, r.2)) <$> ((p.serve (host a) s).via (RangeKeys.below a.2 fun _ => ())).serve (dots call) K := by
    induction p with
    | ret _ => exact fun _ _ => rfl
    | draw l f ih => exact fun s K => congrArg _ (funext fun b => ih b s K)
    | ask x f ih =>
      intro s K
      change (_ <$> _) >>= _ = _ <$> Prog.serve _ (Prog.via _ (host a x s >>= _)) K
      rw [Common.via_bind, Common.serve_seq]
      exact (bind_bind ..).trans ((congrArg (Prog.bind _) (funext fun r : (x.Reply × State (F.bare h).G) × KeptAt (F.bare h).G => ih r.1.1 r.1.2 r.2)).trans (bind_bind ..).symm)
  rw [body, keys, LawfulMonad.pure_bind, aside_kept, down, Plays.run]
  change _ = aside _ ((A (a, fun _ => ())).serve (innerMsis h W).host (a, .empty, fun _ => none) >>= _)
  rw [all, Common.serve_map]
  generalize Prog.serve (dots call) (Prog.via (RangeKeys.below a.2 fun _ => ()) (Prog.serve (host a) (A (a, fun _ => ())) State.empty)) (fun _ => none) = p
  refine .trans ?_ (congrArg (aside _) (bind_bind p ..)).symm
  change _ = aside _ ((fun r => solution a.2 (candidates r.1.1)) <$> p)
  simp only [aside, Common.serve_map, Functor.map_map]
omit [Roomy F] in
theorem real_fee (g W : ℕ) (y : Move G) (hN : F.N ≤ 128) : moveFee F W (realFees F W (twice g) (63 * g + 2000) (2 ^ 30 + 2 ^ 24) 0) y + 60 + W ≤ kindFee F g W y := by
  cases y <;> simp only [moveFee, kindFee] <;> try omega
  rename_i x
  have t (c n : ℕ) : toll (2 * g + c) n = 2 * toll g n + c * (n / 1088 + 2) := by simp only [toll]; ring
  have d := toll_mono g (show W + 2 ^ 15 ≤ W + 2 ^ 19 by omega)
  have dv : 1088 * ((W + 2 ^ 15) / 1088) ≤ W + 2 ^ 15 := Nat.mul_div_le ..
  have a := Nat.mul_le_mul_left (lots F x) (show 63 * g + 2000 + (2 ^ 30 + 2 ^ 24) + 2 ^ 29 ≤ 2 ^ 33 + 2 ^ 10 * g by omega)
  have b := Nat.mul_le_mul_left (dealt' F x) (show 2 ^ 30 + 2 ^ 24 + F.N * 2 ^ 28 + 2 ^ 20 ≤ 2 ^ 36 by omega)
  have e : toll (twice g + 2 ^ 11) (W + 2 ^ 15) = 2 * toll g (W + 2 ^ 15) + 2 ^ 12 * ((W + 2 ^ 15) / 1088 + 2) :=
    (congrArg (toll · _) (show 2 * g + 2 ^ 11 + 2 ^ 11 = 2 * g + 2 ^ 12 by omega)).trans (t ..)
  have key : ∀ u u' v v' c d n : ℕ, u ≤ u' → v ≤ v' → c ≤ d → 1088 * n ≤ W + 32768 → u + 64 * (63 * g + 1627391952) + v + 110964506624 + 4 * (2 * c + 4096 * (n + 2)) +
      2199023255552 + 4096 * W + 60 + W ≤ u' + v' + 4398046511104 + 262144 * g + 128 * d + 16384 * W := by intros; omega
  refine le_trans (le_of_eq ?_) (key _ _ _ _ _ _ _ a b d dv)
  simp only [actFee, realFees]
  rw [Nat.add_mul (lots F x), e]; ring
variable (h) in
theorem innerMsisCert : ∃ M : Reduction, M.size ≤ 2 ^ 19 ∧ M.ans = plainAns ∧ ∀ g W, (∃ n₀ f out,
    Cert (wire (Plain (F.bare h).G) g (long g)) M (innerMsis h W) Move.isHash (Asking W) Shows (known (num 0)) ⟨n₀, wide F, 2 ^ 17, 0⟩ f (fun y => queryFee g (code y)) out (fun _ => 0) ∧
    Within F g W n₀ f out) ∧ ∀ A, World.rom.msis65 (toMsis A) ≤ (World.romWith (Side.law (G := (F.bare h).G))).msis65 ((innerMsis h W).run A) := by
  let M : Reduction := ⟨.comp (.pair .fst (.pair .snd (.pair (.num 0) (.pair (.num 0) (.num 0))))) (opening_made h).code, plainAns,
    .comp (.pair (.comp .fst (.comp .fst .snd)) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .fst .snd)) (.comp .snd .snd))))
      (.pair .id (.comp (.serve (viaCode (asking_made F).code (.comp .fst .snd) (needsCode F)) (dotsCode F .ask))
        (.pair (.pair .fst (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd))))),
    .comp lastMsis_made.code (.pair .fst (.comp .fst (.comp .fst .snd)))⟩
  refine ⟨M, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel), rfl, fun g W => ⟨⟨5000020,
    fun y => moveFee F W (realFees F W (twice g) (63 * g + 2000) (2 ^ 30 + 2 ^ 24) 0) y + 60, fun f => (f.sigs.length + 3) ^ 2 * (313200000 + 4 * (code f).size) + 312000100, ⟨
    fun a => Nilas.ex_pure ((((opening_made h).spec a).comp (m' := 9) fun z p => ⟨_, _, rfl, ⟨p.1, p.2, state_empty W, rfl, fun _ => get_zero _⟩, le_rfl⟩).le (by decide : _ ≤ 5000020)),
    fun y s t hy _ => ⟨queried call y, ?_, plain_ex y hy t⟩, fun y s t hy hf ⟨p₁, p₂, p₀, p₃⟩ => ⟨?_⟩,
    fun f s t ⟨p₁, _⟩ => (Nilas.ex_pure (evAfter (c' := .pair .fst (.comp .fst (.comp .fst .snd))) (k := 7) (lastMsis_made.spec lib _ s.1 f t.fst.fst p₁.1) rfl)).mono
      (fun _ _ u => ⟨u.1, by have := u.2; have := Nat.mul_le_mul_right (313200000 + 4 * (code f).size) (Nat.one_le_pow 2 (f.sigs.length + 3) (by omega)); omega⟩) (by omega),
    fun _ _ _ => trivial⟩, 2 ^ 41, by omega, fun y => real_fee g W y (ranges (F := F)).2.1, fun f m o u u' => ?_⟩, fun A => (msis_le A).trans (le_of_eq ?_)⟩⟩
  · obtain x | ⟨e, op⟩ | _ | _ := y <;> try cases hy
    all_goals exact (bind_bind ..).trans (bind_bind ..)
  · obtain _ | _ | ⟨κ, l, x⟩ | ⟨i, m⟩ := y
    · exact absurd rfl hy
    · exact absurd rfl hy
    swap
    · exact absurd rfl (hf.2 i m)
    have H := dots_hosts (V := F.bare h) (J := wire (Plain (F.bare h).G) g (long g)) (lo := call) (lo' := .ask) (γ := twice g) (α := 63 * g + 2000) (β := 2 ^ 30 + 2 ^ 24) (fix := num 0)
      (fun z => ⟨_, (ask_wire (ρ := 2 ^ 17) (R' := Plain (F.bare h).G) (.inl z)).mono (fun _ _ u => show _ = _ from u.1) le_rfl, by
        have := toll_twice g (code (0, z)).size; have := toll_mono g (Nat.le_add_right (code (0, z)).size 2)
        change (code (0, z)).size + toll g (code (0, z)).size + long g (pair (num 0) _) + 20 ≤ _; rw [long_h]; simp only [twice]; omega⟩)
      (fun e op => (ask_wire (ρ := 2 ^ 17) (R' := Plain (F.bare h).G) (.inr (.g e op))).mono (fun _ _ u => show _ = _ from u.1) (by
        have := size_g e op; have := long_le (g := g) (pair (num 1) (code (1, e, op)))
        change 2 + (code (1, e, op)).size + 1 + toll g (2 + (code (1, e, op)).size + 1) + long g (pair (num 1) (code (1, e, op))) ≤ _
        rw [toll_short (by omega)]; omega)) (by omega) le_rfl
    have a := Ex.via (ct := .comp .fst .snd) (H := ⟨_, 3, rfl, le_rfl, real_needs (W := W) (γ := twice g) (α := 63 * g + 2000) (β := 2 ^ 30 + 2 ^ 24) (σ := 0) p₁⟩)
      (h := (asking_made F).spec W _ s.1 t.fst s.2.1 t.snd.fst κ l x hf.1 p₁ p₂)
    change Cost.Sim _ _ _ (_ <$> Prog.serve _ (Prog.via _ (host s.1 (.ask κ l x) s.2.1)) _)
      (Prog.bind (Prog.bind (Prog.bind (run lib (.serve _ _) (pair (pair (code (.ask κ l x : Move (F.bare h).G)) (pair t.fst t.snd.fst)) t.snd.snd)) _) _) _)
    rw [run_serve, host_ask, Common.via_via]
    simp only [Common.via_call]
    refine ((((Sim.serve H a.out s.2.2 t.snd.snd 0 0 ⟨rfl, p₀, p₃⟩).maps _ _).right' _).right' _).right' _ |>.mono ?_
    rintro _ _ j ⟨_, ⟨_, ⟨_, ⟨r, z, ⟨j₁, _, ⟨⟨⟨q₁, q₂⟩, q₀⟩, q₄⟩, ⟨rfl, q₅, q₇⟩, q₆⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨⟨q₁, p₁, q₂, q₅, q₇⟩, q₀, trivial⟩, by simp only [moveFee]; omega⟩
  · have := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right u 3) 2) (show 313200000 + 4 * (code f).size ≤ 313200000 + 4 * o by omega)
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right this _)).trans ((pairs_le m o).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _))
  · refine .trans (congrArg World.rom.msis65 (funext fun a => ?_)) ((Common.Ladder.sideOracles _ _ Side.law).2.2.1 _ _ _).symm
    exact inner_held h W A a
end Cost.Range
