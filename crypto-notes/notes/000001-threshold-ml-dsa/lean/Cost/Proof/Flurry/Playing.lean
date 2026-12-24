import Cost.Proof.Flurry.Played
/-! # Flurry on the machine: the program, counted -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (rd up_num ev_store signCode signFee toll_times route)
open Cost.Nilas (ex_then code_pair)
variable {F : Form} [hF : Fine F] {Q κ α' I' : Type} {R : Q → Type} [Data Q] [∀ x, Data (R x)] [Faithful Q] [Data I'] [Data α'] [Nonempty α'] [Faithful α']

theorem playing (named strict : Bool) (hS : StepCode F (fun _ => True) (2 ^ 18)) (hR : RealCode F named) (hD : FrontCode F strict) (hC : CertifiedCode F) (hK : ChecksCode F)
    {ask ans a use b : Code} (s₀ : ask.size ≤ 10) (s₁ : ans.size ≤ 100) (s₂ : a.size ≤ F.kit.gen.size + 2 ^ 17) (s₃ : use.size ≤ F.kit.enc.size + F.kit.dec.size + 2 ^ 17) (s₄ : b.size ≤ 2 ^ 17) :
    ∃ M : Reduction, M.size ≤ extent F ∧ M.ans = ans ∧ ∀ g more t w x (A : Rival F w) z₁ z₂ (lo : Lo F R) (V : Rep κ) (ex : κ → Extra F R) (fin : Ending F κ α')
      (pre : I' → Prog Q R (Env F κ)) (ok : Val → Prop), let J := wire R g more; let E := library g more
      Capped A x → Asking J lo ask g → (∀ s, Quickly F R g E M s → ok s) →
      (∀ y : Step F, y.isHash → ∀ s, Ex lib 0 J (pair (code y) s) (queried lo y) (sized (2 ^ 17)) ans
        (2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 7 * (code y).size + 2 ^ 16)) →
      (∀ i, (code i).size ≤ 2 ^ 18 → Ex lib 0 J (code i) (pre i) (Seated V) a (2 ^ 40 + F.N * (2 ^ 30 + t))) →
      Uses J V ex use x.W (signFee (price g) F.L (big x.W + 2 ^ 12) + 80 + (request g + z₁)) (t + 100 + request g + z₂) →
      (∀ n B, n < 2 ^ 66 → ∀ e (o : Output F.G (stock F.L) w) (p : Prop) d y m s vp vd vy z, (code o).size ≤ B → sized 2 p vp → Laid B n e.ek e.own d vd → both (table (sized 2)) (table seenRead) y vy →
        standing (fun _ _ _ => True) V x.W e n (m, s) z → Ev lib (pair (code o) (pair vp (pair vd (pair vy z)))) (fin e o p d y m) (sized (2 * big B + 2 ^ 17)) b (finFee w n (code o).size B)) →
      M.Costs I' α' R E Move.isHash (2 ^ 17) (wide F) A (2 ^ 18) (steps F w g t x + (x.qS * (z₁ + F.N * z₂) + x.l * (F.N ^ 2 * (z₁ + z₂)))) ok ∧
      ∀ i, (code i).size ≤ 2 ^ 18 → Cost.Close (2 ^ 17) 0 (pre i >>= plays named strict lo ex fin A) ((around R E M I' α').run A i) := by
  have hN := (parties (F := F)).2
  obtain ⟨k, start, S, k₁, k₂, k₃, begins, parts⟩ := hR ask
  let step := (hS k).code
  let used := hashedCode use (lookCode' k.g)
  obtain ⟨fr, hfr, z₅⟩ := hD (coreCode step) (lookBy ask) (.comp (nth 9) (nth 2)) used
  have z₁ : step.size ≤ 2 ^ 18 + 32 * k.light + k.heavy := Sized.out
  let cert := (hC (lookBy ask)).code
  have z₆ : cert.size ≤ 2 ^ 16 + 4 * (lookBy ask).size := Sized.out
  have z₇ : (hK k).code.size ≤ 2 ^ 17 + k.light := Sized.out
  let keys := Range.stored F.N (upToBy (.num F.N) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (ap .get (.comp (nth 2) .fst) .snd) .fst))))
  let unpack : Code := .pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))
  let M : Reduction := ⟨.comp (.comp (.pair (.pair (.comp .fst (nth 0)) (.pair (Range.stored F.N (nth 1)) keys))
      (.pair (deskCode (nth 1) (nth 2) (nth 3)) (.pair (.comp start (.pair (nth 0) (nth 4))) (.pair (nth 0) (.pair (.num 0) (nth 5)))))) .snd) (.pair .id a), ans, .comp fr unpack,
    .comp (.comp (.comp (.comp b (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst (.comp .snd .fst)) (.pair (.comp .snd (.comp .snd .fst)) (.pair (.comp .fst .snd)
      (.comp .snd (.comp .snd (.comp .fst .fst)))))))) (.pair .id (.comp (hK k).code (.pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .snd .fst))))))) (.pair .id cert)) unpack⟩
  refine ⟨M, ?_, rfl, fun g more t w x A z₁ z₂ lo V ex fin pre ok => ?_⟩
  · have y₀ : keys.size ≤ 200 := Sized.out.trans (by decide +kernel)
    have y₁ : (lookBy ask).size ≤ ask.size + 4 := by simp only [Code.size, Nat.size_zero]; omega
    have y₂ : (coreCode step).size ≤ step.size + 70 := by simp only [coreCode, nth, Code.size]; omega
    have y₃ : (Code.comp (nth 9) (nth 2)).size = 25 := by decide
    have y₄ : used.size ≤ _ := size_hashedCode use (lookCode' k.g)
    have y₅ : (lookCode' k.g).size ≤ k.light + 6 := by simp only [Code.size, Codes.light]; omega
    have : F.N.size ≤ 8 := Nat.size_le.2 (by omega)
    simp only [M, unpack, Reduction.size, Code.size, nth, Nat.size_zero, Nat.size_one, extent]; omega
  intro J E hA as hok hans hpre huse hfin
  have : Nonempty (Output F.G (stock F.L) w) := Range.some_leaf (A (Classical.arbitrary _))
  have P (A' : Mat) := Parts.weaker (parts Q R J lo g A' x.W as) (ψ := 2 ^ 37 + (2 * F.N + 4) * hashFee g (2 * big x.W) + 2 ^ 8 * (F.N + 1) * big x.W)
    (ψ' := hashFee g (2 * big x.W) + 2 ^ 5 * big x.W) (by have := Nat.mul_le_mul_right (hashFee g (2 * big x.W)) (show F.N + 1 ≤ 2 * F.N + 4 by omega); omega) (by omega)
  let sg := signFee (price g) F.L (big x.W + 2 ^ 12) + 100
  have sv (e : Env F κ) : Serves (srv lo e.a (ex e.rest)) J (standing S V x.W e) (coreCode step) (lookBy ask) (.comp (nth 9) (nth 2)) used x.W (price g)
      (stepFee F.N x.W (hashFee g) (2 ^ 37 + (2 * F.N + 4) * hashFee g (2 * big x.W) + 2 ^ 8 * (F.N + 1) * big x.W) (hashFee g (2 * big x.W) + 2 ^ 5 * big x.W) - 2 ^ 10 + 80)
      (sg + (request g + z₁)) (t + 100 + keyFee g + request g + z₂) := by
    refine ⟨by unfold price; omega, ?_, ?_, fun n y s z _ => ?_, ?_,
      fun n i m s z ⟨_, _, _, _, e, h⟩ l => (hashed_sign _ ((huse _ z (by rw [e]; exact h.2.2.2)).1 i m l)).mono (fun _ _ => id) (by omega), ?_, ?_⟩
    rotate_right 2
    · rintro n b i j c s _ ⟨v, u, m, r, rfl, h⟩ lb l
      exact (hashed_encaps ((P e.a.2).key (n := n) (m := s.1) h.1 _) lb i j ((huse e.rest (pair v (pair u (pair m r))) h.2.2.2).2.1 b i j c l)).mono (fun _ _ => id) (by unfold keyFee; omega)
    · rintro n b i j c s _ ⟨v, u, m, r, rfl, h⟩ lb l
      exact (hashed_decaps ((P e.a.2).key (n := n) (m := s.1) h.1 _) lb i j ((huse e.rest (pair v (pair u (pair m r))) h.2.2.2).2.2 b i j c l)).mono (fun _ _ => id) (by unfold keyFee; omega)
    · rintro n n' s _ ⟨v, u, m, r, rfl, h₁, h₂, h₃, h₄⟩ l
      exact ⟨v, u, m, r, rfl, h₁, h₂, h₃.later l, h₄⟩
    · rintro n y s _ l tx sx ⟨v, u, m, r, rfl, h₁, h₂, h₃, h₄⟩
      refine ⟨?_⟩
      change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib step (pair (code y) (pair u (pair m v)))) _) _) _)
      refine ((((hS k).spec _ _ _ J _ _ _ _ _ _ (P e.a.2) n e.a u s.1 m s.2 v y l trivial tx sx h₂ h₃ h₁).out.right' _).right' _).right _ ?_
      rintro y _ e ⟨_, ⟨z, ⟨⟨p₁, p₂, p₃⟩, p₄⟩, rfl⟩, rfl⟩
      exact ⟨⟨p₁, _, _, _, _, rfl, p₃, h₂, p₂, h₄⟩, by simp only; omega⟩
    · exact (show (srv lo e.a (ex e.rest)).look y s = lo (.inl y) from Common.via_call ..) ▸ (look_ex as y z).mono (fun _ _ => id) (by omega)
    · rintro n s _ ⟨v, u, m, r, rfl, -, -, h₃, -⟩
      exact (ev_nth 9 (⟨m, 5, rfl, h₃, le_rfl⟩ : Ev lib _ s.1 (memory x.W n) (nth 2) 5) fun _ h => h.head).le (by omega)
  let T (n : ℕ) : Rep (Env F κ × Board F × Mem F.G × Secrets F.G) := fun s z => Laid x.W n s.1.ek s.1.own s.2.1 z.fst ∧ standing S V x.W s.1 n s.2.2 z.snd
  let H (y : Step F) (s : Env F κ × Board F × Mem F.G × Secrets F.G) := (fun r => (r.1, s.1, r.2)) <$> hostOn strict (srv lo s.1.a (ex s.1.rest)) s.1.ek s.1.own y s.2
  let f := moveFee F g t x.W (2 ^ 37) + F.N * request g + request g + (z₁ + F.N * z₂)
  let fee (y : Step F) := f + if isList y then F.N ^ 2 * (sg + request g + (t + 100 + keyFee g + request g) + 2 ^ 23 + (z₁ + z₂)) else 0
  let B (o : Output F.G (stock F.L) w) := (code o).size + x.W
  let out (o : Output F.G (stock F.L) w) := lastFee F.N g w x.qS (code o).size x.W
  have qS := hA.1.1
  have C : Counted g more M Move.isHash (bad x) (fun i => (fun e : Env F κ => ((e.a, e.vk, e.ek), e, ⟨none, e.vk, fun _ _ => none, ∅, [], []⟩, .empty, first named e.p)) <$> pre i) H
      (fun o s => closing lo ex fin s.1 o s.2) (fun n => T (2 * n)) (2 ^ 41 + F.N * (2 ^ 30 + t)) (wide F) x.qS
      (fun y => 2 * (toll g ((code y).size + 2 ^ 10) + long g (pair (code y).fst (code y))) + 7 * (code y).size + 2 ^ 16) fee out := ⟨fun i l => ?_,
    fun n y s z hy _ => ⟨queried lo y, by simp only [H, on_query _ _ _ _ _ _ y hy, Functor.map_map], hans y hy z⟩, fun n y s u l hy hb ⟨p₁, p₂⟩ => ⟨?_⟩,
    fun n o s z l ⟨p₁, p₂⟩ => ?_, reply_inj x⟩
  · have D := C.sound (ok := ok) (T := steps F w g t x + (x.qS * (z₁ + F.N * z₂) + x.l * (F.N ^ 2 * (z₁ + z₂)))) (fun n s z _ hs => hok z fun y hy =>
        Ends.mono (fun r k v => ⟨v.1.trans (by beta_reduce; omega), v.2⟩) (C.quick hs y hy)) (K := _) ?_
      (capped_charged hA (f := f) (C := F.N ^ 2 * (sg + request g + (t + 100 + keyFee g + request g) + 2 ^ 23 + (z₁ + z₂))) (b := (F.N + (w + 1) ^ 2) *
        (2 ^ 34 + 2 ^ 16 * (x.o + x.W) + 2 ^ 14 * toll g (2 * (x.o + x.W) + 2 ^ 20)) + (x.qS + 1) * (2 ^ 12 * (x.o + x.W + 2 ^ 19))) (fun _ _ _ => le_rfl) fun o ho => ?_)
    · refine ⟨D.1, fun i l => ?_⟩
      have e := D.2 i l
      simp only [bind_map_left] at e
      refine (congrArg (Cost.Close _ _ · _) (congrArg _ (funext fun e => ?_))).mp e
      rw [show H = _ from rfl, Range.serve_beside (fun e : Env F κ => hostOn strict (srv lo e.a (ex e.rest)) e.ek e.own), bind_map_left]; rfl
    · exact total_le g t w _ _ x (parties (F := F)).1 hN
    · exact last_le _ _ _ _ _ _ _ ho
  · refine (Ex.mapBy (m' := 2 ^ 23) (hpre i l) fun ⟨e, v, h₀, h₁, h₂, h₃, h₄, h₅⟩ => (evAfter (c' := .snd) (k := 1) (n := 2 ^ 23 - 2) ?_ rfl).le (by omega)).mono (fun _ _ => id) (by omega)
    have at₀ {β : Type} {r : Rep β} {y : β} (j : ℕ) (h : r y (at' j v)) : Ev lib v y r (nth j) (2 * j + 1) := ⟨_, _, run_nth lib j v, h, le_rfl⟩
    have vk := ev_store (N := 128) hN (at₀ 1 h₁)
    have ek := ev_store (N := 128) hN (evTable (E := lib) (v := v) (N := 128) (hn := up_num hN) (s := fun _ => asCode) (f := e.ek) (h := fun j =>
      (Range.ev_get (Short.ev_up (at₀ 2 h₂)) (held_party hN j)).as fun _ p => p.1))
    have dk := laid_empty (W := x.W) (at₀ 1 h₁) (at₀ 2 h₂) (at₀ 3 h₃)
    have sc := ((at₀ (r := fun _ u => u = at' 0 v) (y := ()) 0 rfl).two (at₀ (r := fun _ u => u = code e.p) (y := ()) 4 h₄)).comp fun _ ⟨_, _, e₁, a, b⟩ => by
      subst e₁ a b; exact begins e.a _ e.p h₀
    refine (((code_pair ((at₀ 0 h₀).comp (c' := .fst) fun _ p => rd (x := e.a) .fst 1 p.1) (code_pair vk ek)).two (dk.two (sc.two ((at₀ 0 h₀).two
      ((rd (r := fun _ u => u = num 0) (x := ()) (.num 0) 1 rfl).two (at₀ 5 h₅)))))).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, rfl, _, _, rfl, d₁, _, _, rfl, d₂, _, _, rfl, d₃, _, _, rfl, rfl, d₄⟩
    refine ⟨⟨rfl, ?_⟩, d₁, _, _, _, _, rfl, d₂, d₃, holds_empty _, d₄⟩
    have : (code e.a).size ≤ 2 ^ 18 := size_seed _
    have : (code (α := Fin F.N → Instance) e.vk).size ≤ F.N * (2 ^ 18 + 1) + 1 := Nilas.size_fn fun i => size_instance _
    have : (code (α := Fin F.N → Bytes) e.ek).size ≤ F.N * (2 ^ 15 + 1) + 1 := Nilas.size_fn fun i => (h₂ i).2
    have : F.N + 1 ≤ (F.N + 4) ^ 2 := by nlinarith
    change (code e.a).size + ((code (α := Fin F.N → Instance) e.vk).size + (code (α := Fin F.N → Bytes) e.ek).size + 1) + 1 ≤ (F.N + 4) ^ 2 * 2 ^ 19; omega
  · have one := (hfr _ _ _ J _ _ _ _ _ _ _ (sv s.1) hA.1.2.2 (2 * n) _ _ s.2.1 _ s.2.2 _ y (by omega) hy (fits hy hb).2 (fits hy hb).1 p₁ p₂).after
      (v := pair (code y) u) (c' := unpack) (k := 9) rfl
    simp only [H, hostOn]; rw [Functor.map_map]
    refine one.out.left _ ?_
    rintro r s' e ⟨⟨q₁, q₂, q₃⟩, q₄⟩
    refine ⟨⟨q₁, q₂, q₃⟩, q₄.trans ?_⟩
    have := Nat.mul_le_mul_left (F.N ^ 2) (show sg + (request g + z₁) + (t + 100 + keyFee g + request g + z₂) + 2 ^ 23 ≤
      sg + request g + (t + 100 + keyFee g + request g) + 2 ^ 23 + (z₁ + z₂) by omega)
    rw [Nat.add_assoc (t + 100 + keyFee g), front_more, Nat.mul_add F.N, ← Nat.add_assoc (t + 100 + keyFee g)]
    change _ ≤ frontFee _ _ _ _ sg _ + 50 + _ + _ + _ + _
    split_ifs <;> omega
  · have one := (hC (lookBy ask)).spec _ _ _ J _ _ _ _ _ _ _ _ _ _ (sv s.1) (2 * n) (B o) _ _ s.2.1 _ s.2.2 _ w o (by simp only [B]; omega) (p₁.mono (by simp only [B]; omega) le_rfl) p₂
    obtain ⟨v, u, m, r, e, h₁, h₂, h₃, h₄⟩ := p₂
    have lm := Nat.mul_le_mul_right (readFee (toll (148 * g + 2 ^ 17)) (code o).size) (Nat.add_le_add_right o.f.few 1)
    have lf : finFee w (2 * n + 1) (code o).size (B o) ≤ finFee w (2 * x.qS + 1) (code o).size (B o) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _) _
    refine ((ex_then (f := fun z => (fun r => fin s.1 o z.1.1.isSome z.1.2 r.1 z.2.1) <$> checks (honest lo s.1.a.2).callH o.f z.2.2) one fun y => Ex.mapBy
      (((hK k).spec _ _ _ J _ _ _ _ _ _ (P s.1.a.2) _ (hash_over g) (2 * n) s.2.2.1 y.a.2.2 v w o (by rw [y.ok.2.2]; exact h₁)).after (k := 11) (by rw [e]; rfl)) fun c =>
        evAfter (k := 29) (hfin (2 * n + 1) (B o) (by omega) s.1 o _ _ _ y.a.2.1 s.2.2.2 _ _ _ z.snd (by simp only [B]; omega) y.ok.1 y.ok.2.1 c.ok.1
          ⟨v, u, m, r, e, trivial, h₂, by rw [y.ok.2.2]; exact h₃.later (by omega), h₄⟩) rfl).after (v := pair (code o) z) (c' := unpack) (k := 9) rfl).mono (fun _ _ p => ⟨p.1, ?_⟩) ?_
    · have := p.2; simp only [out, lastFee, B] at this ⊢; omega
    · simp only [out, lastFee, B] at lf ⊢; omega
end Cost.Flurry.Honest
