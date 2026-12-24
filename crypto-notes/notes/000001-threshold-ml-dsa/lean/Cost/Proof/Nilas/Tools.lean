import Cost.Proof.Nilas.Plan
/-! # Nilas on the machine: shared tools -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (lowTurn)
variable {Q α β γ : Type} {R : Q → Type} {J : Port Q R} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n g L : ℕ} {P : Params}
  {r : Rep α} {r' : Rep β}

/-! ## Branches that know their test -/
theorem ex_if {p : Prop} {_ : Decidable p} {x y : Prog Q R β} (h : Ev E v p (sized b) c m) (h' : p → Ex E 0 J v x r' c' m')
    (h'' : ¬ p → Ex E 0 J v y r' c'' m'') : Ex E 0 J v (if p then x else y) r' (.ite c c' c'') (m + max m' m'' + 1) :=
  Ex.dite (p := fun _ => x) (p' := fun _ => y) (f := fun _ => r') (f' := fun _ => r') (h := h) (h' := fun e => h' e.down) (h'' := fun e => h'' e.down)
theorem ex_then {x : Prog Q R α} {f : α → Prog Q R β} (h : Ex E 0 J v x r c m) (h' : ∀ z : Held r, Ex E 0 J (pair v z.w) (f z.a) r' c' m') :
    Ex E 0 J v (x >>= f) r' (.comp c' (.pair .id c)) (m + m' + 3) := Ex.bind (f := fun _ => r') (h := h) (h' := h')
/-- A match on an option, where each branch knows the value. -/
theorem ex_opt {o : Option α} (f : Option α → Prog Q R β) (h : Ev E v o (maybe r) c m) (h' : o = none → Ex E 0 J v (f none) r' c' m')
    (h'' : ∀ z : Held r, o = some z.a → Ex E 0 J (pair v z.w) (f (some z.a)) r' c'' m'') :
    Ex E 0 J v (f o) r' (orElse c c'' c') (m + max m' m'' + 11) := by
  obtain ⟨u, j, h1, h2, h3⟩ := h.out
  cases o with
  | none =>
    obtain rfl : u = num 0 := h2
    exact Ex.mono (Ex.after (c' := .pair .id c) (u := pair v (num 0)) (k := 1 + j + 1) (ex_zero (k := 1) rfl
      ((h' rfl).after (k := 1) rfl)) (by simp only [run, h1]; rfl)) (fun _ _ => id) (by omega)
  | some a =>
    exact Ex.mono (Ex.after (c' := .pair .id c) (u := pair v u) (k := 1 + j + 1) (ex_pos (k := 1) (w := u) rfl
      (by rintro rfl; exact absurd h2.1 (by simp [Val.fst])) ((h'' ⟨a, u.snd, h2.2⟩ rfl).after (k := 5) rfl)) (by simp only [run, h1]; rfl))
      (fun _ _ => id) (by omega)
theorem ex_pure {x : α} (h : Ev E v x r c m) : Ex E 0 J v (pure x) r c m := Ex.pure (h := h)
theorem var_of {x : α} (h : ∀ E, Ev E v x r c m) : Var v x r c m := ⟨h⟩
theorem code_of_sized [Data α] {x : α} (h : Ev E v x (sized b) c m) : Ev E v x asCode c m := h.as fun _ u => u.1
theorem code_pair [Data α] [Data β] {x : α} {y : β} (h : Ev E v x asCode c m) (h' : Ev E v y asCode c' m') :
    Ev E v (x, y) asCode (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by subst e p p'; rfl
theorem code_some [Data α] {x : α} (h : Ev E v x asCode c m) : Ev E v (some x) asCode (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ u => by subst u; rfl).le (by simp; omega)
theorem code_cons [Data α] {x : α} {l : List α} (h : Ev E v x asCode c m) (h' : Ev E v l asCode c' m') :
    Ev E v (x :: l) asCode (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by subst e p p'; rfl
theorem sized_of_code [Data α] {x : α} (h : Ev E v x asCode c m) (e : (code x).size ≤ b) : Ev E v x (sized b) c m :=
  h.as fun _ u => ⟨u, u ▸ e⟩
instance : Ev E v Abort.state (sized 5) (.num 0) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.malformed (sized 5) (.num 1) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.signerSet (sized 5) (.num 2) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.ownCommitment (sized 5) (.num 3) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.terms (sized 5) (.num 4) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.opening (sized 5) (.num 5) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.budget (sized 5) (.num 6) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance : Ev E v Abort.identity (sized 5) (.num 7) 5 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
/-- A refusal beside a state. -/
theorem refuse [Data α] {e : Abort} {s : β} (h : Ev E v e (sized 5) c m) (h' : Ev E v s r' c' m') (hb : 8 ≤ b := by decide) :
    Ev E v ((.error e : Except Abort α), s) (both (sized b) r') (.pair (.pair (.num 0) c) c') (m + m' + 4) :=
  (((h.tag (r' := sized b) (y := (.error e : Except Abort α)) 0 fun u p => ⟨by rw [p.1]; rfl, (size_tag (by decide) p.2).trans hb⟩).two h').as
    fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le (by simp; omega)
theorem accept [Data α] {x : α} {s : β} (h : Ev E v x (sized a) c m) (h' : Ev E v s r' c' m') (hb : a + 3 ≤ b := by decide) :
    Ev E v ((.ok x : Except Abort α), s) (both (sized b) r') (.pair (.pair (.num 1) c) c') (m + m' + 5) :=
  (((h.tag (r' := sized b) (y := (.ok x : Except Abort α)) 1 fun u p => ⟨by rw [p.1]; rfl, (size_tag (by decide) p.2).trans hb⟩).two h').as
    fun _ ⟨_, _, e, p, p'⟩ => by subst e; exact ⟨p, p'⟩).le (by simp; omega)

/-! ## Lists of unknown length -/
/-- The test of a length against a number up to 128 takes steps in proportion to the bound on the list. -/
theorem ev_length {l : List α} (h : Ev E v l (many r k) c m) (h' : Ev E v n (sized 9) c' m') (hn : n ≤ 128) :
    Ev E v (l.length = n) (sized 2) (.ite (.ite (.comp (.loop past) (.pair c' c)) (.num 0) (.num 1))
      (ap .eq (walk c (.num 0) (ap .add (.comp .snd .fst) (.num 1))) c') (.num 0)) (2 * m + 2 * m' + 15 * k + 7000) := by
  have a : Ev E v (l.drop n = []) (sized 2) _ _ := inferInstance
  have s : Nat.size 128 = 8 := by decide +kernel
  refine ((a.andThen (b := 2) (m' := m + m' + 6500) fun e => ?_).test (p' := l.length = n) ⟨fun e => e.2, fun e => ⟨by simp [e], e⟩⟩).le (by omega)
  have u : Ev E v l (many r 128) c m := h.as fun _ u => u.le ((List.drop_eq_nil_iff.1 e).trans hn)
  have x : Ev E v l.length (upto 128) _ _ := inferInstance
  have y : Ev E v l.length (sized (wd 128)) _ _ := x.as fun _ => upto_sized
  exact (inferInstance : Ev E v (l.length = n) (sized 2) _ _).le (by rw [wd_eq, s]; omega)
theorem many_small [Data α] [s : Small α b] {l : List α} (h : l.length ≤ k) : many (sized b) k l (code l) :=
  (many_code fun x _ => ⟨rfl, s.out x⟩).le h
theorem many_bound [Data α] {l : List α} (h : l.length ≤ k) (h' : ∀ x ∈ l, (code x).size ≤ b) : many (sized b) k l (code l) :=
  (many_code fun x hx => ⟨rfl, h' x hx⟩).le h
theorem size_list [Data α] {l : List α} (h : l.length ≤ k) (h' : ∀ x ∈ l, (code x).size ≤ b) : (code l).size ≤ k * (b + 1) + 1 :=
  (code_of_many (many_bound h h')).2.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h))
theorem size_fn [Data α] {f : Fin n → α} (h : ∀ i, (code (f i)).size ≤ b) : (code f).size ≤ n * (b + 1) + 1 :=
  size_list (l := List.ofFn f) (by simp) fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h i
theorem size_nat {x : ℕ} (h : x < 2 ^ k) : (code x).size ≤ k + 1 := Nat.succ_le_succ (Nat.size_le.2 h)

/-! ## Calls -/
theorem toll_mono (g : ℕ) (h : a ≤ b) : toll g a ≤ toll g b := Nat.mul_le_mul_left _ (by have := Nat.div_le_div_right (c := 1088) h; omega)
theorem ex_ask {O : Oracles} {x : O.Q} (h : Ev lib v x (sized b) c m) (hρ : O.ρ = 2 ^ 16) (hk : b ≤ k) :
    Ex lib 0 O.port v (call (R := O.R) x) asCode (.comp .ask c) (m + b + toll O.g k + 1) := by
  have : Cost.Asks O.port x (sized b) b (toll O.g k) := ⟨fun w u => ⟨congrArg _ u.1, u.2, by
    change O.toll _ ≤ _; refine le_trans ?_ (toll_mono O.g ((u.1 ▸ u.2).trans hk)); unfold Oracles.toll; rw [hρ]; rfl⟩⟩
  exact Ex.call
theorem ex_hash {O : Oracles} {y : Bytes} (h : Ev lib v y (sized b) c m) (hρ : O.ρ = 2 ^ 16) (hk : b + 3 ≤ k) :
    Ex lib 0 O.port v (O.hash y) out256 (.comp .ask (.pair (.num 0) c)) (m + b + toll O.g k + 6) :=
  (ex_ask (x := .inl y) (h.tag (r' := sized (b + 3)) 0 fun u p => ⟨by rw [p.1]; rfl, size_tag (by decide) p.2⟩) hρ hk).mono
    (fun o _ u => ⟨u, u ▸ (out_size o).le⟩) (by simp; omega)
variable {hb : b ≤ 16}
/-- A call of the protocol's hash, from the code of what stands under its tag. -/
theorem ex_point [Data α] {x : Point (stock L).PK b} {y : α} (t : ℕ) (h : Ev lib v y (sized a) c m) (e : code x = code (t, y)) (ht : t < 8)
    (e' : onO x = call (R := Plain L b) (.inr x)) (hk : a + 9 ≤ k) :
    Ex lib 0 (points L hb g).port v (onO x) asCode (.comp .ask (.pair (.num 1) (.pair (.num t) c))) (m + a + toll g k + 20) := by
  have s : t.size ≤ 3 := Nat.size_le.2 ht
  have h1 : Ev lib v x (sized (a + 5)) _ _ := h.tag t fun u p => ⟨by rw [e, p.1]; rfl, by have := p.2; simp only [Val.size]; omega⟩
  rw [e']
  exact (ex_ask (O := points L hb g) (x := .inr x) (k := k) (h1.tag (r' := sized (a + 5 + 3)) 1 fun u p => ⟨by rw [p.1]; rfl, size_tag le_rfl p.2⟩) rfl
    (by omega)).mono (fun _ _ => id) (by simp only [Nat.size_one]; change _ + toll g k + _ ≤ _; omega)
theorem via_G (x : Point (stock L).PK b) : (G x).via onO = onO x := Sim.bind_ret _
theorem digest_via (pk : PK) (y : Bytes) : (digest hashH pk y).via (onO (L := L) (b := b)) = digest (points L hb g).hash pk y := rfl
theorem challenge_via (mu : Bytes) (x) : (challengeOf hashH mu x).via (onO (L := L) (b := b)) = challengeOf (points L hb g).hash mu x := rfl
theorem digest_code : Made 4600 fun c => ∀ (O : Oracles) (B K : ℕ) pk (y : Bytes) u w, O.ρ = 2 ^ 16 → pkey pk u → sized B y w → B + 2 ^ 14 ≤ K →
    Ex lib 0 O.port (pair u w) (digest O.hash pk y) (fun mu z => sized 514 mu z ∧ mu.length = 64) c (5100000 + 2 * toll O.g K + 8 * B) := by
  apply Exists.intro
  refine ⟨fun O B K pk y u w hρ p p' hK => ?_, ?_⟩
  · have : Has _ pk u := ⟨p⟩; have : Has _ y w := ⟨p'⟩
    refine (ex_then (ex_hash (k := K) (inferInstance : Ev lib _ pk.encode _ _ _) hρ (by omega)) fun o =>
      Ex.mapBy (f := take 64) (ex_hash (k := K) (inferInstance : Ev lib _ (take 64 o.a ++ y) _ _ _) hρ (by omega)) fun o' =>
        (inferInstance : Ev lib _ (take 64 o'.a) (sized _) _ _).as fun _ t => ⟨t, by simp [take]⟩).mono (fun _ _ => id) ?_
    have := wd_le B
    generalize wd B = x at *; generalize toll O.g K = y
    norm_num [wd_eq, size_log]; linarith
  · exact Sized.out.trans (by decide +kernel)
def drawn : Rep (Bytes × (Fin 256 → ℤ)) := fun x => Short.fair x.2
theorem fair_ball {y : Bytes} {x : Fin 256 → ℤ} (h : Ev E v x ball c m) (e : ∀ j, ShortLived.charge x j ≤ ShortLived.worst) : Ev E v (y, x) drawn c m :=
  h.as fun _ t => ⟨t, e⟩
theorem challenge_code : Made 5100 fun c => ∀ (O : Oracles) mu w1 u w, O.ρ = 2 ^ 16 → sized 514 mu u → w1vec w1 w →
    Ex lib 0 O.port (pair u w) (challengeOf O.hash mu w1) drawn c (5600000 + toll O.g (2 ^ 13) + toll O.g (2 ^ 11)) := by
  apply Exists.intro
  refine ⟨fun O mu w1 u w hρ p p' => ?_, ?_⟩
  · have : Has _ mu u := ⟨p⟩; have : Has _ w1 w := ⟨p'⟩
    refine (ex_then (ex_hash (k := 2 ^ 13) (inferInstance : Ev lib _ (mu ++ w1Encode w1) _ _ _) hρ (by decide)) fun o =>
      Ex.mapBy (f := fun o' => (take 48 o.a, sampleInBall o')) (ex_hash (k := 2 ^ 11) (inferInstance : Ev lib _ (take 48 o.a) _ _ _) hρ (by decide))
        fun o' => fair_ball inferInstance (ShortLived.chargeBounds o'.a · |>.2)).mono
        (fun _ _ => id) ?_
    generalize toll O.g (2 ^ 13) = x; generalize toll O.g (2 ^ 11) = y
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)

/-! ## Vectors -/
abbrev ints (n b : ℕ) : Rep (Vec n ℤ) := table (sized b)
abbrev pad (b : ℕ) : Rep (Pad b) := table (sized (wd (2 ^ b)))
theorem wd_pad (hb : b ≤ 16) : wd (2 ^ b) ≤ 18 := by rw [wd_eq, Nat.size_pow]; omega
theorem loadPair : Made 300 fun c => ∀ E k (s : Pair), Little k s → Ev E (code s) s (pairOf k) c 300000 :=
  ⟨_, fun E k s h => (Short.ev_both
    ((⟨_, _, rfl, ⟨_, code_listed s.1, fun i => ⟨rfl, h.1 i⟩⟩, le_rfl⟩ : Ev E (code s) s.1 (listed (sized k)) .fst 1).load fun z => ev_id z.ok)
    ((⟨_, _, rfl, ⟨_, code_listed s.2, fun i => ⟨rfl, h.2 i⟩⟩, le_rfl⟩ : Ev E (code s) s.2 (listed (sized k)) .snd 1).load fun z => ev_id z.ok)).le
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem storePair : Made 300 fun c => ∀ E k (s : Pair) w, pairOf k s w → Ev E w s (fun x z => z = code x ∧ Little k x) c 400000 :=
  ⟨_, fun E k s w h => ((code_pair (⟨_, _, rfl, h.1, le_rfl⟩ : Ev E w s.1 (table (sized k)) .fst 1).store
    (⟨_, _, rfl, h.2, le_rfl⟩ : Ev E w s.2 (table (sized k)) .snd 1).store).as fun _ u =>
      ⟨u, fun i => (h.1 i).1 ▸ (h.1 i).2, fun i => (h.2 i).1 ▸ (h.2 i).2⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem loadPad : Made 150 fun c => ∀ E b (x : Pad b), Ev E (code x) x (pad b) c 160000 :=
  ⟨_, fun E b x => ((ev_id (listed_code (r := sized (wd (2 ^ b))) (fun y => ⟨rfl, Small.out y⟩) x)).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem loadTurns : Made 150 fun c => ∀ E (x : Fin 128 → ZMod 512), Ev E (code x) x (table (sized (wd 512))) c 10000 :=
  ⟨_, fun E x => ((ev_id (listed_code (r := sized (wd 512)) (fun y => ⟨rfl, Small.out y⟩) x)).load fun z => ev_id z.ok).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def moved {S : Type} [CommRing S] (g : ZMod 512) (x : Vec n S) : Vec n S := fun i =>
  if 256 ≤ g.val ↔ i.modNat - lowTurn g ≤ i.modNat then -x (finProdFinEquiv (i.divNat, i.modNat - lowTurn g))
  else x (finProdFinEquiv (i.divNat, i.modNat - lowTurn g))
theorem rot_eq {S : Type} [CommRing S] (g : ZMod 512) (x : Vec n S) : rot g x = moved g x := funext fun i => by
  rw [Negacyclic.rot_apply, Negacyclic.shiftE_apply, moved]
  refine if_congr ?_ rfl rfl
  by_cases h : 256 ≤ g.val <;> simp [Negacyclic.flip, h, lowTurn]
theorem rotMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 700 fun c => ∀ E (g : ZMod 512) (x : Vec 6 (ZMod k)) u w, sized (wd 512) g u →
    table (sized (wd k)) x w → Ev E (pair u w) (rot g x) (table (sized (wd k))) c 4000000 :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩; have := Nat.mul_le_mul hk hk
    rw [rot_eq]
    refine Ev.mono (r := table (sized _)) (by unfold moved; infer_instance) (fun _ z i => ⟨(z i).1, (z i).1 ▸ Small.out _⟩) ?_
    generalize wd k = x at *; (conv_lhs => norm_num [wd_eq, size_log]); omega,
    Sized.out.trans (by rw [wd_eq] at hk; norm_num [size_log] at *; omega)⟩
theorem rotInt : Made 700 fun c => ∀ E (g : ZMod 512) (x : Vec 5 ℤ) u w, sized (wd 512) g u → ints 5 24 x w → Ev E (pair u w) (rot g x) (ints 5 25) c 4000000 :=
  ⟨_, fun E g x u w p p' => by
    have : Has _ g u := ⟨p⟩; have : Has _ x w := ⟨p'⟩
    rw [rot_eq]
    exact Ev.mono (r := table (sized _)) (by unfold moved; infer_instance) (fun _ z i => sized_le (by decide +kernel) (z i)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem zeroMod (k : ℕ) [NeZero k] : Ev E v (0 : Vec 6 (ZMod k)) (table (sized (wd k))) (.num 0) 1 :=
  ⟨_, _, rfl, fun i => ⟨(get_zero _).trans (congrArg num ZMod.val_zero.symm), by rw [get_zero, wd_eq]; exact Nat.le_add_left 1 _⟩, le_rfl⟩
theorem turned_fold {S : Type} [CommRing S] (g : Fin 128 → ZMod 512) : ∀ (l : List (Vec 6 S)) (i : ℕ) (s : Vec 6 S),
    (l.foldl (fun (y : Fin 128 × Vec 6 S) x => (y.1 + 1, y.2 + rot (g y.1) x)) (Fin.ofNat 128 i, s)).2 =
      s + ((l.zipIdx i).map fun x => rot (turn g x.2) x.1).sum
  | [], _, _ => by simp
  | x :: l, i, s => by
    have e : Fin.ofNat 128 i + 1 = Fin.ofNat 128 (i + 1) := Fin.ext (by simp [Fin.val_add])
    rw [List.foldl_cons, e, turned_fold g l, List.zipIdx_cons, List.map_cons, List.sum_cons, add_assoc]; rfl
/-- The sum of turned vectors, from the rotations and the codes of the vectors. -/
theorem turnedMod (k : ℕ) [NeZero k] (hk : wd k ≤ 25) : Made 1500 fun c => ∀ E (g : Fin 128 → ZMod 512) (l : List (Vec 6 (ZMod k))) u w,
    table (sized (wd 512)) g u → many asCode 128 l w → Ev E (pair u w) (turned g l) (table (sized (wd k))) c 720000000 := by
  apply Exists.intro
  refine ⟨fun E g l u w p p' => ?_, ?_⟩
  · have : Has _ g u := ⟨p⟩
    have e : turned g l = (l.foldl (fun (y : Fin 128 × Vec 6 (ZMod k)) x => (y.1 + 1, y.2 + rot (g y.1) x)) (Fin.ofNat 128 0, 0)).2 := by
      rw [turned_fold, zero_add]; rfl
    rw [e]
    have h := Ev.foldl (E := E) (f := fun (y : Fin 128 × Vec 6 (ZMod k)) x => (y.1 + 1, y.2 + rot (g y.1) x)) (x := (Fin.ofNat 128 0, 0))
      (both (sized (wd 128)) (table (sized (wd k)))) (ev_snd (v := u) p')
      (Short.ev_both (c := .num 0) ⟨_, 1, rfl, ⟨rfl, Small.out (Fin.ofNat 128 0)⟩, le_rfl⟩ (zeroMod k)) fun z => by
        have i : Ev E (pair (pair u w) z.w) z.a.1.1 (sized (wd 128)) (.comp .fst (.comp .fst .snd)) 5 := ⟨_, _, rfl, z.ok.1.1, le_rfl⟩
        have s : Ev E (pair (pair u w) z.w) z.a.1.2 (table (sized (wd k))) (.comp .snd (.comp .fst .snd)) 5 := ⟨_, _, rfl, z.ok.1.2, le_rfl⟩
        have x : Ev E (pair (pair u w) z.w) z.a.2 (listed (sized (wd k))) (.comp .snd .snd) 3 :=
          ⟨_, _, rfl, (show z.w.snd = code z.a.2 from z.ok.2) ▸ listed_code (fun y => ⟨rfl, Small.out y⟩) z.a.2, le_rfl⟩
        have t := Short.ev_at (⟨_, _, rfl, p, le_rfl⟩ : Ev E (pair (pair u w) z.w) g _ (.comp .fst .fst) 3) i
        have one : Ev E (pair (pair u w) z.w) (1 : Fin 128) (sized 2) (.num 1) 2 := (ev_num 1 2).fin rfl
        have j : Ev E (pair (pair u w) z.w) (z.a.1.1 + 1) (sized _) _ _ := inferInstance
        exact Short.ev_both (j.tight (Small.out _)) (s.via (t.via (x.load fun y => ev_id y.ok) ((rotMod k hk).spec E _ _)) ((addMod k hk).spec E _ _))
    exact (h.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
