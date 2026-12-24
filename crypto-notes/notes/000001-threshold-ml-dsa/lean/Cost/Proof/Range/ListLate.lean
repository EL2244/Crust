import Cost.Proof.Range.ListCoins
import Cost.Proof.Range.Solvers
import Cost.Proof.Range.SeedTools
/-! # The layer for lists and names as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (size_fn size_nat ex_then drawn_made world_made)
open RangeKeys.Hashed.Lazy (acts Reader pass passH)
section
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Q : Type} {R : Q → Type} (c : Cut G) (E : Fin G.f ↪ Party G) (a : Rho × Mat) (sk : Fin B.n → G.Γ.SK)
  (sp : (x : Hashed.Lazy.Down X ⊕ Hashed.Lazy.Spot c B) → Prog Q R (Two Full.Move.Reply (Hashed.Lazy.Spot.Ans c) x))
abbrev Coins (G : Setting) (X : Full.Dealing G) := (z : Full.Point (RangeKeys.Lists.bare G) (bareDealing X)) → Option z.Ans
def lateKit : Kit B X Q R (RangeKeys.Lists.Notes (RangeKeys.Lists.bare G) × Coins G X) where
  ask x := (Hashed.Lazy.reads c () x).via sp
  nm x := (Hashed.Lazy.answers c x).via sp
  sg j m := (passH c (G.Γ.sign (sk j) m)).via sp
  turn κ S t s e := (fun y => (y.1.1, y.1.2, y.2)) <$> (RangeKeys.Lists.playTurn (B.inner κ S) E a κ s e.1 t).serve (fun x T => ((keeps Full.Point.law x T).via (pass c)).via sp) e.2
def seated (u : Hashed.Lazy.Held B X) : Seat B (RangeKeys.Lists.Notes (RangeKeys.Lists.bare G) × Coins G X) := (u.toFront, u.steps, u.notes, u.coins)
theorem acts_front (x : Hashed.Move B X) (u : Hashed.Lazy.Held B X) : (acts c E a sk x u).via sp =
    (fun y => (y.1, ⟨y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2⟩)) <$> front (lateKit c E a sk sp) x (seated u) := by
  cases x
  case «open» => simp only [acts, front, lateKit, Common.via_bind, _root_.map_bind]; rfl
  case turn κ S t =>
    simp only [acts, front, lateKit, seated]
    by_cases e : (u.opened κ).map (·.1.bad) = some S
    · rw [if_pos e]; erw [if_pos e]; simp only [Common.via_map, Common.via_serve, Functor.map_map]
    · rw [if_neg e]; erw [if_neg e]; rfl
  case vouch κ i pk =>
    simp only [acts, front, seated]
    cases (u.opened κ).bind fun x => (x.1.1 i).map (x, ·)
    · rfl
    · simp only [vouching]; split_ifs
      · simp only [Hashed.signs, lateKit, Common.via_map, Common.via_bind, Functor.map_map, _root_.map_bind]
      · rfl
  case other =>
    simp only [acts, front, seated]; split_ifs
    · simp only [Hashed.signs, lateKit, Common.via_map, Common.via_bind, Functor.map_map, _root_.map_bind]
    · rfl
  case sign =>
    simp only [acts, front, seated]; split_ifs
    · simp only [lateKit, Common.via_map, Functor.map_map]
    · rfl
  all_goals simp only [acts, front, lateKit, seated, Common.via_map, Functor.map_map]
end
variable {P : Pool} [h : Sound P]
instance : Plainly P.B P.pre where
  N := h.out.1.2.2.1
  n := h.out.2.2.2.1
  most := h.out.2.2.2.2
  short := h.out.1.2.2.2.2.2.2.2.2.2
  names κ := κ.isLt.trans_le (by norm_num : 256 ^ 64 ≤ 2 ^ 512)
  index := code_index
  str _ _ _ := rfl
  code _ _ := rfl
  free m := (Hashed.Plain.parses P.toForm.G P.size P.most P.pre m).1
theorem ctx_at {a : Rho × Mat} {wa u : Val} (κ : Fin P.G.U) (S : Finset (Party P.G)) (p : world a wa) (p' : asSet S u) :
    ctx (P.at κ S) a (pair wa (pair u (code (some (P.B.code (P.B.inner κ S)))))) := ⟨p, fun i => (p' i).trans (congrArg code (propext (inner_bad κ S i).symm)), rfl, by
  have : (code (P.B.code (P.B.inner κ S))).size ≤ 2100 := (sized_pack.2 ⟨rfl, by
    rw [Plainly.code (pre := P.pre), record_length]; have := Plainly.N (B := P.B); omega⟩ : sized 2100 (P.B.code (P.B.inner κ S)) _).2
  change 2 + (code (P.B.code (P.B.inner κ S))).size + 1 ≤ _; omega⟩
theorem coin_size {G : Setting} {X : Full.Dealing G} (hU : ∀ κ : Fin G.U, (code κ).size ≤ 513) (hN : G.N ≤ 128) (hΛ : G.Λ ≤ 2 ^ 13) (z : Full.Point G X) (hz : Coin z) : (code z).size ≤ 600 := by
  have l (e : Label G) : (code e).size ≤ 540 := by
    have := hU e.1; have := size_fin hN e.2.1; have := size_nat (k := 13) (e.2.2.isLt.trans_le hΛ)
    change (code e.1).size + ((code e.2.1).size + (code e.2.2.val).size + 1) + 1 ≤ _; omega
  cases z <;> try exact hz.elim
  · rename_i e; have := l e; change Nat.size 3 + 1 + (code e).size + 1 ≤ _; rw [show Nat.size 3 = 2 by decide]; omega
  · rename_i e; have := l e; change Nat.size 4 + 1 + (code e).size + 1 ≤ _; rw [show Nat.size 4 = 3 by decide]; omega
  · rename_i κ i; have := hU κ; have := size_fin hN i; change Nat.size 5 + 1 + ((code κ).size + (code i).size + 1) + 1 ≤ _; rw [show Nat.size 5 = 3 by decide]; omega
variable (P) in
abbrev coinCode : Code := (coin_made P.G.f P.k (few (B := P.B)) h.out.2.2.1).code
abbrev passCode (d : Code) : Code := .ite (.comp .fst .fst) (.comp (keepCode d) (.pair (.comp .snd .fst) .snd)) (.pair (.comp .ask .fst) .snd)
variable {W f f' f'' γ α δ Γ : ℕ}
theorem ask_down (y : Down P) (hy : y.isHash ∨ Seeds.Fit W y ∧ ∀ i m, y ≠ .base (.sign i m)) : Ex lib 0 (spotPort P W f f' f'' γ α δ Γ) (code (.inl y : Down P ⊕ Spots P))
    (call (R := Lower P) (.inl y)) ((spotPort P W f f' f'' γ α δ Γ).reply (.inl y)) .ask ((code y).size + 2 + (spotPort P W f f' f'' γ α δ Γ).fee (.inl y)) :=
  ⟨Sim.ask (J := spotPort P W f f' f'' γ α δ Γ) (x := .inl y) ⟨rfl, fun _ e => Sum.inl.inj e ▸ hy⟩ fun r u hu => Sim.ret ⟨hu, by change 1 + (code y).size + 1 + (0 + _) ≤ _; omega⟩⟩
theorem pass_hosts : Hosts lib 0 (narrowed (downPort P (Full.Point.Ans (G := RangeKeys.Lists.bare P.G) (X := bareDealing P.X)) W (f + W + 20) f' f'' (γ + 2 ^ 11) (α + 2000) (δ + 2000)
    (fun _ => 2 ^ 26) Γ) Coin) (spotPort P W f f' f'' γ α δ Γ) (fun k T t => k = 0 ∧ keptBy Coin code T t)
    (fun x T => ((keeps Full.Point.law x T).via (pass P.cut)).via spot) (passCode (coinCode P)) where
  pass _ _ _ e := nomatch e.1.1
  call x v T t k e hs := by
    have hv : v = code x := Sum.inl.inj e.1.1
    have hk := hs.1
    replace hs := hs.2
    subst hv hk
    cases x
    · rename_i y
      have one := ex_zero (c := .comp .fst .fst) (t := .comp (keepCode (coinCode P)) (.pair (.comp .snd .fst) .snd)) (k := 3) rfl
        (ex_still (S := keptBy Coin code) ((ask_down (f := f) (f' := f') (f'' := f'') (γ := γ) (α := α) (δ := δ) (Γ := Γ) y (e.1.2 y rfl)).after (c' := .fst) (k := 1) rfl) hs)
      refine one.out.mono fun r u j ⟨a, b⟩ => ⟨a.1, 0, ⟨rfl, a.2⟩, ?_⟩
      have lab (e : Label P.inner.G) := Seeds.size_label (V := P.inner) e
      by_cases o : y.isHash
      · rcases y with (x | ⟨l, op⟩ | _ | _) | ⟨l, op⟩ | _ | _ | _ <;> try cases o
        · have := toll_up γ (code (0, x)).size
          have : (code (.base (.hash x) : Down P)).size = (code (0, x)).size + 2 := by change 1 + (code (0, x)).size + 1 = _; omega
          simp only [narrowed, movePort, Full.Move.isHash, Move.isHash, if_true] at b ⊢; omega
        · have := lab l; have := op_size op
          have : (code (.base (.commit l op) : Down P)).size = 1 + (Nat.size 1 + 1 + ((code l).size + (code op).size + 1) + 1) + 1 := rfl
          simp only [narrowed, movePort, Full.Move.isHash, Move.isHash, if_true, Nat.size_one] at *; omega
        · have := lab l; have := op_size op
          have : (code (.draw l op : Down P)).size = Nat.size 1 + 1 + ((code l).size + (code op).size + 1) + 1 := rfl
          simp only [narrowed, movePort, Full.Move.isHash, if_true, Nat.size_one] at *; omega
      · have := ((e.1.2 y rfl).resolve_left o).1.2
        simp only [narrowed, movePort, o, Bool.false_eq_true, if_false] at b ⊢; omega
    · rename_i z
      have hz := e.2 z rfl
      have two : ((keeps (V := Full.Move.Reply) Full.Point.law (.inr z) T).via (pass (B := P.B) P.cut)).via spot = keptAt Full.Point.law z T := by
        rw [keeps_own, keptAt]; cases T z <;> rfl
      have one := ex_pos (c := .comp .fst .fst) (e := .pair (.comp .ask .fst) .snd) (v := pair (code (.inr z : Down P ⊕ _)) t) (w := num 1) (k := 3) rfl (by simp)
        ((keep_ex (J := spotPort P W f f' f'' γ α δ Γ) coin_inj hz (coin_size (G := RangeKeys.Lists.bare P.G) (size_name (G := P.G) (B := P.B)) (Plainly.N (G := P.G) P.B) h.out.1.2.2.2.2.2.1 z hz)
          ((coin_made P.G.f P.k (few (B := P.B)) h.out.2.2.1).spec (RangeKeys.Lists.bare P.G) (bareDealing P.X) rfl rfl _ _ _ z hz) hs).after (c' := .pair (.comp .snd .fst) .snd) (k := 5) rfl)
      exact two ▸ one.out.mono fun r u j ⟨a, b⟩ => ⟨a.1, 0, ⟨rfl, a.2⟩, by simp only [narrowed, movePort]; omega⟩
def byH {Q : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) (g : ℕ) : (x : (bare g).Q) → Prog Q R ((bare g).R x) | .inl y => h y | .inr e => e.elim
omit h in
theorem onH_by {Q β : Type} {R : Q → Type} (h : Bytes → Prog Q R Out) {g : ℕ} (p : Prog (bare g).Q (bare g).R β) : onH h p = p.via (byH h g) :=
  congrArg (Prog.via · p) (funext fun | .inl _ => rfl | .inr e => e.elim)
theorem hash_vias (t : Val) : Vias lib 0 (bare (γ + 2 ^ 12)).port (spotPort P W f f' f'' γ α δ Γ) t (byH (fun x => call (R := Lower P) (.inl (.base (.hash x)))) _)
    (.comp .ask (.pair (.num 0) (.pair (.num 0) .snd))) := Vias.of (fun _ _ => nofun) fun x w e => by
  obtain rfl : w = code x := Sum.inl.inj e
  obtain x | x := x
  · refine ⟨_, ((ask_down (.base (.hash x)) (.inl rfl)).after (k := 5) rfl).mono (fun _ _ u => u.1.1) le_rfl, ?_⟩
    have := toll_up γ (code (0, x)).size; have := toll_up (γ + 2 ^ 11) (code (0, x)).size
    change 1 + (code (0, x)).size + 1 + 2 + (toll γ (code (0, x)).size + 50) + 5 + 1 + 7 ≤ (bare (γ + 2 ^ 11 + 2 ^ 11)).toll (code (0, x)).size
    rw [bare_toll]; omega
  · exact x.elim
theorem key_ex {Q : Type} {R : Q → Type} {J : Port Q R} {k : Ring P} {u : Val} (hk : table keyPair k u) (j : Fin P.size) (m : Bytes) {c n} {p : Prog Q R (Option Sig)}
    (hc : Ex lib 0 J (pair (code (k j).2) (code m)) p (sized (2 ^ 16)) c n) : Ex lib 0 J (pair (code (j, m)) u) p (sized (2 ^ 17)) (byKey c) (n + 70) := by
  have : (code j).size ≤ 21 := size_nat (k := 20) (j.isLt.trans_le h.out.2.2.2.1)
  exact (hc.after (k := 1 + 3 + 1 + 2 * (code j).size + 1 + 1 + 1 + 3 + 1) (by
    rw [show code (k j).2 = (u.get (code j).path).snd from congrArg Val.snd (hk j).1.symm]; rfl)).mono (fun _ _ => sized_le (by decide)) (by omega)
omit h in
theorem fee_up (g L : ℕ) {W W' : ℕ} (e : W ≤ W') : signFee g L W ≤ signFee g L W' := by
  have := toll_mono g (Nat.add_le_add_right e (2 ^ 15)); unfold signFee; omega
variable (P) in
/-- On (the world, the table of keys): the input of the adversary and the first state, with `0` as further state. -/
theorem start_made : Made 300 fun c => ∀ E (a : Rho × Mat) (k : Ring P) u w, world a u → table keyPair k w → Ev E (pair u w) (a, fun j => (k j).1)
    (fun x z => sized (roomy P) x z.fst ∧ z.snd = pair (pair u w) (pair (num 0) (pair (num 0) (num 0)))) c (P.size * 400 + 100) := by
  have n := h.out.2.2.2.1
  have s : P.size.size ≤ 21 := Nat.size_le.2 (by omega)
  have : Sized (.num P.size) 22 := ⟨Nat.succ_le_succ s⟩
  apply Exists.intro
  refine ⟨fun E a k u w p p' => ?_, ?_⟩
  · have t := ev_store (le_refl P.size) (ev_table (E := E) (v := pair u w) (f := fun j => (k j).1) (r := asCode) (le_refl P.size) fun j =>
      (ev_get (Short.ev_sf p') (ev_snd (r := sized 21) ⟨rfl, size_nat (k := 20) (j.isLt.trans_le n)⟩)).comp (c' := .fst) fun z (e : keyPair _ z) =>
        (⟨_, _, rfl, congrArg Val.fst e.1, le_rfl⟩ : Ev E z (k j).1 asCode _ 1))
    refine (((Nilas.code_pair (rd (x := a) (.comp .fst .fst) 3 p.1) t).two (rd (x := ()) (r := fun _ z => z = pair (pair u w) (pair (num 0) (pair (num 0) (num 0))))
      (.pair .id (.pair (.num 0) (.pair (.num 0) (.num 0)))) 7 rfl)).as fun _ ⟨_, _, e, x, y⟩ => ?_).le (by
        have := Nat.mul_le_mul_left P.size (show 7 * P.size.size + 47 + (3 + 1 + 2 * 21 + 2 + 1 + 1 + 4 * P.size.size + 28) ≤ 400 by omega); rw [Nat.mul_add] at this; omega)
    subst e x y
    refine ⟨⟨rfl, ?_⟩, rfl⟩
    have := size_seed a; have : (code (α := Fin P.size → Instance) fun i => (k i).1).size ≤ P.size * (2 ^ 18 + 1) + 1 := size_fn fun i => size_instance _
    have : 2 * 2 ≤ (P.N + 1) * (P.Λ + 2) := Nat.mul_le_mul (Nat.succ_le_succ h.out.1.2.1) (by omega)
    change (code a).size + (code (α := Fin P.size → Instance) fun i => (k i).1).size + 1 ≤ ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18; omega
  · exact Sized.out.trans (by decide +kernel)
theorem turn_le {G : Setting} {X : Full.Dealing G} (t : Turn G X) (W γ φ : ℕ) : turnFee P.form W γ φ (2 ^ 26) t ≤
    P.N * P.Λ * (φ + 2 ^ 27) + P.Λ * (φ + 2 ^ 36) + 2 ^ 8 * φ + 4 * toll (γ + 2 ^ 13) (W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * W := by
  have a : P.Λ * φ ≤ P.N * P.Λ * φ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ h.out.1.2.1)
  rcases t with ⟨l, x⟩ | _ | _ | _
  · cases x <;> simp only [turnFee, lots, dealt', Nat.mul_add, Nat.add_mul] <;> omega
  all_goals simp only [turnFee, Nat.mul_add]; omega
theorem lateCode (P : Pool) [h : Sound P] (hT : TurnCode P) (hN : NameCode P) : LateCode P := by
  have hL := h.out.1.2.2.2.2.2.2.2.2.1
  have hn : P.size < 2 ^ 32 := h.out.2.2.2.1.trans_lt (by decide)
  have : Sized hT.code (2 ^ 22) := ⟨(Exists.choose_spec hT).2⟩
  have : Sized hN.code (2 ^ 16) := ⟨(Exists.choose_spec hN).2⟩
  let cs := byKey (viaCode (signCode P.L hL).code (.num 0) (.comp .ask (.pair (.num 0) (.pair (.num 0) .snd))))
  let ct := Code.comp (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)) (.comp (.serve hT.code (passCode (coinCode P))) (.pair (.pair .fst (.pair (.comp .fst .snd)
    (.pair (.comp .fst (.comp .snd .snd)) (.comp .fst (.comp .snd (.comp .snd .snd)))))) (.comp .snd (.comp .snd (.comp .snd .snd)))))
  have : Sized cs 53000 := ⟨by unfold cs; exact Sized.out.trans (by decide +kernel)⟩
  have : Sized ct (2 ^ 22 + 5000) := ⟨by unfold ct; exact Sized.out.trans (by decide +kernel)⟩
  let T : Rep (RangeKeys.Lists.Notes (RangeKeys.Lists.bare P.G) × Coins P.G P.X) := fun e v => noted e.1 v.fst ∧ keptBy Coin code e.2 v.snd
  let N : Reduction := ⟨.comp (.comp (start_made P).code (.pair (.comp world_made.code (.comp .fst .fst)) .snd)) (.pair .id (drawn_made P.size hn).code), .id,
    (front_made P.B P.X hN.code cs ct).code, .pair (.comp .fst (.comp .snd (.comp .snd .fst))) (.pair (.num 1) (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst))))
      (.pair (quote (code fun _ : Fin P.G.D => ())) (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))))))⟩
  have unit : (code fun _ : Fin P.G.D => ()).size ≤ 87 := (size_fn (b := 1) fun _ => le_rfl).trans (by have := few (B := P.B); change (P.G.f + 1) * _ + 1 ≤ _; omega)
  have : Sized (quote (code fun _ : Fin P.G.D => ())) 87 := ⟨(size_quote _).trans_le unit⟩
  let S (W : ℕ) : Rep (Kept P) := fun s w => ∃ wa fix, world s.1.1 wa ∧ table keyPair s.1.2 fix ∧ seat W wa fix T (seated s.2) w
  refine ⟨S, N,
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel), fun W f f' f'' γ α δ =>
    ⟨fun i => ?_, fun Γ y s t hy hf ⟨wa, fix, h₁, h₂, h₃⟩ => ?_, fun a s t _ => ?_, fun _ _ _ => trivial⟩⟩
  · change Ex _ _ _ _ (_ <$> Prog.via spot _) _ _ _
    rw [Common.via_each, Hashed.Lazy.passH]; simp only [Common.via_via]
    have fin (k : Ring P) (u w) (p : world i.1 u) (p' : table keyPair k w) : Ev lib (pair u w) ((i.1, fun j => (k j).1), (i.1, k), ⟨⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ _ => none, fun _ => none⟩)
        (both (sized (roomy P)) (S W)) (start_made P).code (P.size * 400 + 100) := ((start_made P).spec lib _ _ u w p p').as fun z a =>
      ⟨a.1, u, w, p, p', by rw [a.2]; exact seat_blank (T := T) (e := (fun _ _ => none, fun _ => none)) (v := num 0) (And.intro (fun _ => get_zero _) fun _ _ => get_zero _)⟩
    exact (Ex.mapBy ((drawn_made P.size hn).spec P.L _ _ _ _ _) fun k => ((evAfter (c' := .comp .fst .fst) (k := 3) (world_made.spec lib i.1) rfl).two (ev_snd k.ok)).comp
      (m' := P.size * 400 + 100) fun _ ⟨u, w, e, p, p'⟩ => e ▸ fin k.a u w p p').mono (fun _ _ => id) (by change _ ≤ P.size * 2 ^ 30 + 2 ^ 24; omega)
  · have H : Tools (spotPort P (W + 2 ^ 23) f f' f'' γ α δ Γ) (lateKit P.cut P.first s.1.1 (fun j => (s.1.2 j).2) spot) wa fix T W (wide P.form)
        (toll γ (W + 2 ^ 15) + 4 * γ + 4 * W + 2 ^ 20) (signFee (γ + 2 ^ 12) P.L (W + 2 ^ 15) + 100) (fun y => P.N * P.Λ * (α + δ + 2 ^ 33 + 2 ^ 28 + 4000) + P.Λ * (2 * (α + δ) + 2 ^ 37) +
          2 ^ 8 * (α + δ + 2 ^ 34) + 4 * toll (γ + 2 ^ 14) (W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * W + (P.N + 3) * (f + 2 ^ 33 + 2 ^ 7 * W + Γ) + f' + 100 + if isSeeds y then f'' else 0) hN.code cs ct :=
      ⟨fun x l => (hN.spec _ _ _ _ _ _ _ _ x).mono (fun _ _ => id) (by have := toll_mono γ (show (code x).size + 16 ≤ W + 2 ^ 15 by omega); omega), fun j m l => by
        have e : (lateKit P.cut P.first s.1.1 (fun j => (s.1.2 j).2) spot).sg j m = onH (fun x => call (R := Lower P) (.inl (.base (.hash x))))
          (Stock.sign (bare (γ + 2 ^ 12)).hash 55 P.L (s.1.2 j).2.1 (s.1.2 j).2.2 m) := (Common.via_via ..).trans (sign_on _ _ _ (s.1.2 j).2 m).symm
        rw [e, onH_by]
        exact (key_ex h₂ j m (Ex.via (ct := .num 0) (n' := 1) (H := ⟨num 0, 1, rfl, le_rfl, hash_vias _⟩) (h := ((signCode P.L hL).spec _ _ _ m (h₂ j).2 l).mono (fun _ _ => id)
          (fee_up _ _ (show W + 17000 ≤ W + 2 ^ 15 by omega))))).mono (fun _ _ => sized_le wide_min) (by omega),
        fun κ S t s' w e v u neat l sound p p' p'' => (ex_chain (k := fun y => pure (y.1.1, y.1.2, y.2)) (m' := 9) ((ex_served pass_hosts
          (hT.spec W _ f' f'' _ _ _ _ Γ s.1.1 _ κ S s' w e.1 v.fst t neat l sound (ctx_at κ S h₁ p) p' p''.1) (k := 0) ⟨rfl, p''.2⟩).after (k := 27) rfl)
          fun y z ⟨⟨a, b⟩, _, _, ⟨_, c⟩, _⟩ => Nilas.ex_pure ⟨_, _, rfl, ⟨a, b, c⟩, le_rfl⟩).mono (fun _ _ => id) (by
            have a := turn_le (P := P) t W (γ + 2 ^ 11) (α + 2000 + (δ + 2000) + 2 * 2 ^ 26 + 2 ^ 33)
            have b : toll (γ + 2 ^ 11 + 2 ^ 13) (W + 2 ^ 15) ≤ toll (γ + 2 ^ 14) (W + 2 ^ 15) := Nat.mul_le_mul_right _ (by omega)
            have c := Nat.mul_le_mul_left (P.N * P.Λ) (show α + 2000 + (δ + 2000) + 2 * 2 ^ 26 + 2 ^ 33 + 2 ^ 27 ≤ α + δ + 2 ^ 33 + 2 ^ 28 + 4000 by omega)
            have d := Nat.mul_le_mul_left P.Λ (show α + 2000 + (δ + 2000) + 2 * 2 ^ 26 + 2 ^ 33 + 2 ^ 36 + (α + 2000 + (δ + 2000) + 2 * 2 ^ 26 + 2 ^ 33) ≤ 2 * (α + δ) + 2 ^ 37 by omega)
            have e := Nat.mul_le_mul_left (P.N + 3) (show f + (W + 2 ^ 23) + 20 + 2 ^ 32 + 2 ^ 6 * W + Γ ≤ f + 2 ^ 33 + 2 ^ 7 * W + Γ by omega)
            rw [Nat.mul_add P.Λ] at d
            rcases t with _ | _ | _ | _ <;> simp only [isSeeds, if_true, Bool.false_eq_true, if_false] <;> omega)⟩
    have one := (front_made P.B P.X hN.code cs ct).spec y hy hf.1 _ _ _ _ _ wa fix T W _ _ _ _ _ t H hf.2 h₃
    change Ex _ _ _ _ (_ <$> Prog.via spot _) _ _ _
    rw [acts_front]
    refine (congrArg (Ex _ _ _ _ · _ _ _) (Functor.map_map _ _ _)).mpr ?_
    refine ⟨one.out.left _ fun r z j ⟨⟨a, b⟩, c⟩ => ⟨⟨⟨sized_le ?_ a, wa, fix, h₁, h₂, b⟩, trivial, trivial⟩, ?_⟩⟩
    · change (P.N + 1) * (P.Λ + 2) * 2 ^ 18 + 3 ≤ ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18; omega
    · have : toll γ (W + 2 ^ 15) + γ * 4 ≤ 3 * toll (γ + 2 ^ 14) (W + 2 ^ 15) := by
        have := Nat.mul_le_mul_left γ (show 2 ≤ (W + 2 ^ 15) / 1088 + 2 by omega); simp only [toll, Nat.add_mul] at *; omega
      have e₁ : (P.N + 2) * P.Λ * (α + δ + 2 ^ 34) = P.N * P.Λ * (α + δ + 2 ^ 34) + 2 * (P.Λ * (α + δ)) + P.Λ * 2 ^ 35 := by ring
      have e₂ := Nat.mul_le_mul_left (P.N * P.Λ) (show α + δ + 2 ^ 33 + 2 ^ 28 + 4000 ≤ α + δ + 2 ^ 34 by omega)
      have e₃ : P.Λ * (2 * (α + δ) + 2 ^ 37) = 2 * (P.Λ * (α + δ)) + P.Λ * 2 ^ 37 := by ring
      have e₄ := Nat.mul_add (P.N + 3) (f + 2 ^ 33 + 2 ^ 7 * W) Γ
      simp only [moveFee]; omega
  · have more : ∀ {n : ℕ} (v : Fin n → Sig), (code fun _ : Fin n => ()).size ≤ (code v).size := fun {n} v => by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have := ih (Fin.tail v); have : 1 ≤ (code (v 0)).size := by cases code (v 0) <;> simp [Val.size]
        change (code (List.ofFn fun _ : Fin (n + 1) => ())).size ≤ (code (List.ofFn v)).size
        rw [List.ofFn_succ, List.ofFn_succ]; change 1 + (code fun _ : Fin n => ()).size + 1 ≤ (code (v 0)).size + (code (Fin.tail v)).size + 1; omega
    have : (code fun _ : Fin P.G.D => ()).size ≤ (code (α := Fin P.G.D → Sig) a.vouches).size := more a.vouches
    have : 2 ≤ (code a.terms).size := by change 2 ≤ (pack a.terms).size + 1; rw [size_pack]; omega
    refine Nilas.ex_pure ⟨_, _, by simp only [N, run, run_quote]; rfl, ⟨rfl, rfl, ?_⟩, ?_⟩
    · have : (code ([] : Bytes)).size = 2 := by decide
      change (code a.pk).size + ((code ([] : Bytes)).size + ((code (a.who : _ → _)).size + ((code fun _ : Fin P.G.D => ()).size + ((code a.msg).size + (code a.sigs).size + 1) + 1) + 1) + 1) + 1 ≤
        (code a.L).size + ((code a.terms).size + ((code a.pk).size + ((code (a.who : _ → _)).size + ((code (α := Fin P.G.D → Sig) a.vouches).size + ((code a.msg).size + (code a.sigs).size + 1) + 1) + 1) + 1) + 1) + 1
      omega
    · simp only [Nat.size_one]; omega
theorem lateLaw : LateLaw P := fun S A i => by
  let N : Sent (Hashed.Lazy.Spot.law P.cut (B := P.B)) (Spots.law (P := P)) := ⟨fun | .inl x => some ⟨.first x, rfl⟩ | .inr (.inl r) => some ⟨.pad false r, rfl⟩ | .inr (.inr r) => some ⟨.pad true r, rfl⟩,
    by rintro (x | x | x) (y | y | y) _ ⟨⟩ _ ⟨⟩ e <;> cases e <;> rfl, by rintro (x | x | x) _ ⟨⟩ <;> exact PMF.map_id _⟩
  refine (N.aside _).trans (.of_eq (congrArg (aside _) ?_))
  have e {β : Type} (p : Reader P.cut P.B P.X β) : Prod.fst <$> p.serve N.held (fun _ => none) = p.via spot := by
    have a := still_served (f := fun x => call x) (f' := spot) (h := N.held) (s := fun _ => none) (fun x => (Common.serve_call ..).trans (by
      induction x with | inl => rfl | inr x => induction x with | inl => rfl | inr x => induction x <;> rfl)) p
    replace a := (congrArg (fun q => Prog.serve N.held q fun _ => none) (Common.via_self p)).symm.trans a
    exact (congrArg _ a).trans ((Functor.map_map ..).trans (id_map _))
  refine (e _).trans ?_
  simp only [Plays.run, late, Common.via_bind, Common.via_serve, bind_map_left]
  refine congrArg _ (funext fun k => ?_)
  simp only [serve_fixed (fun u : (Rho × Mat) × Ring P => fun x s => (acts P.cut P.first u.1 (fun j => (u.2 j).2) x s).via spot), bind_map_left]; rfl
end Cost.Range.Lists
