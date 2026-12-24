import Cost.Proof.Flurry.Keyed
/-! # The set-up over the steps of the game, with lasting keys on the steps' own H -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (signCode signFee)
open Strong (askH Many)
variable {F : Form} {Q σ α : Type} {R : Q → Type} {w : ℕ}

abbrev stepBy (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (x : Call F.G) (s : Mem F.G × σ) : Prog Q R (x.Reply × Mem F.G × σ) := (_root_.Flurry.step d a.1 a.2 x).run s
def serverOf (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (k : Ring F) : Server F R (Mem F.G × σ) where
  core := stepBy d a
  look y s := d.h y s.2
  extra x s := (k.use x).via (d.h · s.2) >>= x.hashed fun p h i j => d.g (keyAt p h i j) s.2
  shown := Prod.fst
  looks _ _ := rfl
  peeks _ := rfl
theorem serve_askH (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (s : Mem F.G × σ) (p : P α) : (p.via askH).serve (stepBy d a) s = (·, s) <$> p.via (d.h · s.2) := by
  induction p with
  | ret _ => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    change Prog.bind ((fun o => (some o, s)) <$> d.h y s.2) _ = Prog.bind (Prog.bind (d.h y s.2) _) _
    rw [Cost.bind_bind]; exact (Cost.bind_bind ..).trans (congrArg _ (funext ih))
theorem serve_hashed (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (s : Mem F.G × σ) (x : Ext F.G F.kit.kem) (p : P (x.Ans (stock F.L))) :
    (p.via askH >>= x.hashed askKey).serve (stepBy d a) s = (·, s) <$> (p.via (d.h · s.2) >>= x.hashed fun p h i j => d.g (keyAt p h i j) s.2) := by
  have e (p h i j) : (askKey p h i j).serve (stepBy d a) s = (·, s) <$> d.g (keyAt p h i j) s.2 := by
    rw [askKey, Common.serve_map, Common.serve_call]; exact Functor.map_map ..
  rw [Common.serve_seq, serve_askH, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  cases x
  · rfl
  · simp only [Ext.hashed, Common.serve_map, e, Functor.map_map]
  · exact e ..
def drawRing (F : Form) (look : Bytes → Prog Q R Out) : Prog Q R (Ring F) := do
  let id ← each F.N fun _ => (stock F.L).keygen.via look; let kem ← each F.N fun _ => F.kit.kem.keygen.via look; pure (id, kem)
abbrev Ring.vk (k : Ring F) : Party F.G → (stock F.L).PK := fun i => (k.1 i).1
abbrev Ring.ek (k : Ring F) : Party F.G → Bytes := fun i => (k.2 i).1
abbrev Ring.desk (k : Ring F) : Board F := ⟨none, k.vk, fun _ _ => none, ∅, [], []⟩
def hostAt (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (k : Ring F) (x : Step F) (s : Board F × Mem F.G × σ) : Prog Q R (x.Reply × Board F × Mem F.G × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((host (strings F.G F.kit) True k.ek 0 x).run s.1).serve (serverOf d a k).host s.2
theorem ideal_served (d : _root_.Flurry.Code F.G σ R) (a : Rho × Mat) (A : Rival F w) (s : Mem F.G × σ) :
    (toIdeal (strings F.G F.kit) A a.1 a.2).serve (stepBy d a) s = drawRing F (d.h · s.2) >>= fun k => (A (a, k.vk, k.ek)).serve (hostAt d a k) (k.desk, s) >>= fun r =>
      (fun z => (r.1.f, z.2)) <$> ((certified (strings F.G F.kit) r.1).run r.2.1).serve (serverOf d a k).host r.2.2 := by
  rw [toIdeal, Common.serve_seq, serve_askH, bind_map_left, drawRing, Common.via_each, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun id => ?_)
  rw [Common.serve_seq, serve_askH, bind_map_left, Common.via_each, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun kem => ?_)
  rw [LawfulMonad.pure_bind, Common.serve_seq, Common.serve_via]
  have e (h : (x : Call F.G ⊕ Ext F.G F.kit.kem) → Mem F.G × σ → Prog Q R (Setup.Below F.G (stock F.L) F.kit.kem x × Mem F.G × σ)) (e : h = (serverOf d a (id, kem)).host) :
      (front (strings F.G F.kit) True (fun i => (kem i).1) 0 (fun i => (id i).1) A (a.1, a.2)).serve h s =
      (front (strings F.G F.kit) True (Ring.ek (id, kem)) 0 (Ring.vk (id, kem)) A a).serve (serverOf d a (id, kem)).host s := e ▸ rfl
  rw [e _ (funext₂ fun | .inl x, s => Common.serve_call .. | .inr x, s => serve_hashed d a s x _)]
  rw [front, Common.serve_seq, Common.serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  simp only [Common.serve_seq, LawfulMonad.bind_assoc, map_eq_pure_bind]; rfl
theorem host_query (d : _root_.Flurry.Code F.G σ R) (a k s) : (∀ y, hostAt d a k (.core (.h y)) s = (fun o => (some o, s)) <$> d.h y s.2.2) ∧
    ∀ x, hostAt d a k (.core (.g x)) s = (fun o => (some o, s)) <$> d.g x s.2.2 := by
  constructor <;> intro x <;>
  · simp only [hostAt, host, act_run_bind, get_run, test_run, LawfulMonad.pure_bind, if_true, Setup.below, up_run, bind_map_left, need_run, bind_pure_comp,
      Common.serve_map, Common.serve_call, Functor.map_map]
    exact Functor.map_map ..

theorem maybe_mono {β : Type} {r r' : Rep β} (h : ∀ a u, r a u → r' a u) : ∀ {o : Option β} {u}, maybe r o u → maybe r' o u
  | none, _, e => e | some _, _, e => ⟨e.1, h _ _ e.2⟩
theorem Holds.later {G : Setting} {W n n' : ℕ} {m : Mem G} {z : Val} (h : Holds W n m z) (l : n ≤ n') : Holds W n' m z :=
  { h with
    next := ⟨h.next.1, h.next.2.trans l⟩, count := ⟨h.count.1, h.count.2.trans l⟩, revealed := ⟨h.revealed.1, h.revealed.2.trans l⟩
    keys := fun κ => maybe_mono (fun _ _ ⟨a, a', a'', b, c, d, e, f⟩ => ⟨a, a', a'', b, c, d, e, fun j => (f j).trans (Nat.mul_le_mul_right _ (by omega))⟩) (h.keys κ) }
theorem at_zero : ∀ k, at' k (num 0) = num 0 | 0 => rfl | k + 1 => at_zero k
theorem holds_empty {G : Setting} (W : ℕ) : Holds W 0 (Mem.empty : Mem G) (num 0) := by
  refine ⟨⟨rfl, le_rfl⟩, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ⟨rfl, le_rfl⟩, fun _ => ?_, fun _ => ?_, ?_, ⟨rfl, (by decide : 1 ≤ 2 ^ 19).trans (Nat.le_add_left ..)⟩,
    fun _ => ?_, fun _ => ?_, ⟨?_, le_rfl⟩, fun y => ?_, ?_, ?_, ?_⟩ <;> rw [at_zero] <;> first
    | exact asSet_zero (by simp [Mem.empty]) | skip
  all_goals rw [get_zero]
  exacts [rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by simp [asCode, code, Mem.Opened, Mem.empty], ⟨rfl, (by decide : 1 ≤ 2 ^ 19).trans (Nat.le_add_left ..)⟩,
    by simp [asCode, code, Mem.Backs, Mem.empty], by simp [asCode, code, Mem.Bound, Mem.empty], by
      beta_reduce; rw [show complete (Mem.empty : Mem G) y.1 y.2 = ∅ from Set.eq_empty_of_forall_notMem fun ct ⟨_, ⟨i, hi⟩, h⟩ => nomatch h i hi]; simp [asCode, code]]
/-- The state of the server: the secret state, the world, the public states and the keys. -/
def stand (S : ℕ → Mem F.G → Rep σ) (W : ℕ) (a : Rho × Mat) (k : Ring F) (n : ℕ) : Rep (Mem F.G × σ) := fun s z => ∃ v u m r, z = pair v (pair u (pair m r)) ∧
  S n s.1 s.2 v ∧ world a u ∧ memory W n s.1 m ∧ ring k r
def coreCode (c : Code) : Code := .comp (.pair (.comp .fst .snd) (.pair (.comp .snd (.comp .snd .snd)) (.pair (.comp (nth 2) .fst) (.pair (.comp .fst (.comp .snd .snd))
    (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))
  (.pair .id (.comp c (.pair .fst (.pair (nth 2) (.pair (nth 3) (nth 1))))))
abbrev lookCode' (c : Code) : Code := .comp c (.pair .fst (.comp .fst .snd))
abbrev ringCode : Code := .comp .snd (.comp .snd .snd)
theorem Parts.key {J : Port Q R} {d : _root_.Flurry.Code F.G σ R} {S k W η φ φ' n m s v} (P : Parts d J S k W η φ φ') (h : S n m s v) (rest : Val) (y : GIn F.G) (l : (code y).size ≤ 1000) :
    Ex lib 0 J (pair (code y) (pair v rest)) (d.g y s) (sized (2 ^ 17)) (lookCode' k.g) (η 1000 + 6) :=
  ((P.g n m y s v h).after (k := 5) rfl).mono (fun _ _ => id) (by have := P.up l; omega)
theorem serves [hF : Fine F] (kit : KitCode F) {J : Port Q R} {d : _root_.Flurry.Code F.G σ R} {S k W η φ φ' c lc γ t s} (P : Parts d J S k W η φ φ') (hγ : 16 ≤ γ)
    (ht : F.kit.Within γ t) (hl : ∀ n m y s v, S n m s v → Ex lib 0 J (pair (code y) v) (d.h y s) (sized 2050) lc (toll γ ((code y).size + 2) - 22))
    (hc : ∀ n (a : Rho × Mat) u m v s' z x, n < 2 ^ 66 → Tame x → (code x).size ≤ W → world a u → memory W n m v → S n m s' z →
      Ex lib 0 J (pair (code x) (pair u (pair v z))) (stepBy d a x (m, s'))
        (fun y z => sized (α := x.Reply) (2 ^ 23) y.1 z.fst ∧ memory W (n + 1) y.2.1 z.snd.fst ∧ S (n + 1) y.2.1 y.2.2 z.snd.snd) c s) (a : Rho × Mat) (r : Ring F) :
    Serves (serverOf d a r) J (stand S W a r) (coreCode c) (lookCode' lc) (.comp (nth 9) (nth 2))
      (hashedCode (useCode F (signCode F.L hF.out.2.2.2.2).code ringCode (lookCode' lc)) (lookCode' k.g)) W γ (s + 80) (signFee γ F.L (big W + 2 ^ 12) + 100)
      (t + 100 + (η 1000 + 100)) := by
  have look {n y t z} (h : stand S W a r n t z) : Ex lib 0 J (pair (code y) z) (d.h y t.2) (sized 2050) (lookCode' lc) (toll γ ((code y).size + 2) - 16) := by
    obtain ⟨v, u, m, r', rfl, h, -⟩ := h
    have : 32 ≤ toll γ ((code y).size + 2) := (Nat.mul_le_mul hγ (Nat.le_add_left 2 _) :)
    exact ((hl _ _ y _ _ h).after (k := 5) rfl).mono (fun _ _ => id) (by omega)
  refine ⟨hγ, ?_, ?_, fun n y t z h => look h, ?_, ?_, ?_, ?_⟩
  · rintro n n' t _ ⟨v, u, m, r', rfl, h₁, h₂, h₃, h₄⟩ l
    exact ⟨v, u, m, r', rfl, P.mono _ _ _ _ _ _ h₁ l ⟨List.suffix_rfl, List.suffix_rfl⟩, h₂, h₃.later l, h₄⟩
  · rintro n x t _ l tx sx ⟨v, u, m, r', rfl, h₁, h₂, h₃, h₄⟩
    refine ⟨?_⟩
    change Sim _ _ _ _ (Prog.bind (Prog.bind (Prog.bind (run lib c (pair (code x) (pair u (pair m v)))) _) _) _)
    refine (((hc n a u t.1 m t.2 v x l tx sx h₂ h₃ h₁).out.right' _).right' _).right _ ?_
    rintro y _ e ⟨_, ⟨z, ⟨⟨p₁, p₂, p₃⟩, p₄⟩, rfl⟩, rfl⟩
    exact ⟨⟨p₁, _, _, _, _, rfl, p₃, h₂, p₂, h₄⟩, by simp only; omega⟩
  · rintro n t _ ⟨v, u, m, r', rfl, -, -, h₃, -⟩
    exact (ev_nth 9 (⟨m, 5, rfl, h₃, le_rfl⟩ : Ev lib _ t.1 (memory W n) (nth 2) 5) fun _ h => h.head).le (by omega)
  · rintro n i m t z h l
    obtain ⟨v, u, m', r', rfl, -, -, -, h₄⟩ := id h
    exact (hashed_sign _ (sign_ex (j := 5) hγ (fun y => look h) rfl (by omega) h₄ i m l)).mono (fun _ _ => sized_le (by decide))
      (Nat.add_assoc _ 80 20).le
  · rintro n b i j e t z h lb l
    obtain ⟨v, u, m', r', rfl, h₁, -⟩ := id h
    exact (hashed_encaps (P.key h₁ _) lb i j (encaps_ex hγ (fun y => look h) kit ht _ b i j e l)).mono (fun _ _ => id) (by omega)
  · rintro n b i j c t z h lb l
    obtain ⟨v, u, m', r', rfl, h₁, -, -, h₄⟩ := id h
    exact (hashed_decaps (P.key h₁ _) lb i j (decaps_ex hγ (fun y => look h) rfl (by omega) h₄ kit ht _ b i j c l)).mono (fun _ _ => id) (by omega)

/-! ## The last steps of the two lattice solvers -/
def found (f : Many F.G w) (x : Fin f.m → Read) (K : Kept F.G) : World.Target :=
  ((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z)).find? fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0)
def sisTail (d : _root_.Flurry.Code F.G σ R) (kept : σ → Kept F.G) (o : Output F.G (stock F.L) w) (s : Mem F.G × σ) : Prog Q R World.Target :=
  (fun r => found o.f r.1.2 (kept r.2)) <$> checks d.callH o.f s.2
/-- What `Strong.wrap` hands in, as a list of one signature. -/
def handed (a : Rho × Mat) (f : Many F.G w) (y : (Fin f.m → Prop) × (Fin f.m → Read)) : Many F.G 1 :=
  ⟨f.r, f.pk, f.msg, 1, le_rfl, fun _ => ⟨.replicate (if (∀ i, y.1 i) ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = a.1 → f.pk.A = a.2 ∧ Injective fun i => (y.2 i).2.1) then f.m else 0) 0,
    0, fun _ => false⟩⟩
def keyTail (d : _root_.Flurry.Code F.G σ R) (kept : σ → Kept F.G) (τ : ℕ) (a : Rho × Mat) (o : Output F.G (stock F.L) w) (s : Mem F.G × σ) : Prog Q R Prop :=
  checks (d.h · s.2) o.f >>= fun y => let f := handed a o.f y
    (fun r => ((kept r.2).Good ∧ s.1.Backs f.r ∧ (complete s.1 f.r f.msg).encard < ((f.sig ⟨0, one_pos⟩).ct.length : ℕ)) ∧ ((kept r.2).plant f.r.kid).map (·.1) = some τ) <$>
      checks d.callH f s.2
variable (F) in
/-- On (the code of the output, the state of the server). -/
def TailCode [Fine F] : Prop := ∀ (k : Codes) (good plant : Code) τ, τ < F.U → ∃ c c' : Code, c.size ≤ 2 ^ 18 + 2 * k.light ∧ c'.size ≤ 2 ^ 19 + 2 * k.light + good.size + plant.size ∧
  ∀ (σ : Type) (d : _root_.Flurry.Code F.G σ (Plain F.G)) (kept : σ → Kept F.G) S g W φ φ', Parts d (wire (Plain F.G) g (long g)) S k W (hashFee g) φ φ' →
    (∀ y s, d.h y s = readH (toH F.G) y (kept s)) → (∀ n m s v, S n m s v → Tabled n (kept s) v ∧ Ev lib v (kept s).Good (sized 2) good 100 ∧
      ∀ kid, Ev lib (pair (code kid) v) (((kept s).plant kid).map (·.1)) (sized 70) plant 2000) →
    ∀ B w n a r (o : Output F.G (stock F.L) w) s z, n ≤ 2 ^ 65 → stand S B a r n s z →
      let T := (w + 1) ^ 2 * (2 ^ 33 - 2 ^ 22 + 2 ^ 14 * (code o).size + 2 ^ 13 * toll g ((code o).size + 2 ^ 16))
      Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code o) z) (sisTail d kept o s) (sized 50000) c T ∧
      Ex lib 0 (wire (Plain F.G) g (long g)) (pair (code o) z) (keyTail d kept τ a o s) (sized 50000) c' T
end Cost.Flurry
