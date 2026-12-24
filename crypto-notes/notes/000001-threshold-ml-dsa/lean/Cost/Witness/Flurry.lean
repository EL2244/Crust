import Cost.Proof.Flurry.Base
import Cost.Proof.Control.Size
import Cost.Witness.Nilas
import Flurry.Witness.Threshold
/-! # Witnesses for Flurry with counted reductions -/
noncomputable section
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8000
namespace Cost.Flurry.Witness
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Ladder
open _root_.Nilas (stock)
open ShortLived.Witness (zeroSig zeroAt accepts_zero)
open Data (code)

/-- A KEM of three constant codes, with the key pair `k`. It serves to run the game, and hides nothing. -/
def still (k : Bytes × Bytes) : Kit := ⟨quote (code k), quote (code (([] : Bytes), (0 : PairKey))), quote (code (0 : PairKey))⟩
/-- With empty keys it meets both premises at each price, and it never fails. The premise refuses a code that calls the private oracle, a key of
4,096 bytes, and a bound below the steps taken. -/
def KitMet : Prop := (∀ g, (still ([], [])).Within g 300) ∧ (∀ L, Bounded (stock L) (still ([], [])).kem (2 * L + 4)) ∧ Setup.failure (still ([], [])).kem = 0 ∧
  ∀ g t, ¬ Kit.Within { still ([], []) with gen := .keep 0 } g t ∧ ¬ (still (.replicate 4096 0, [])).Within g t ∧ ¬ (still ([], [])).Within g 200
/-- One honest party and one offer. -/
abbrev lone (large : Bool) (L : ℕ) : Form := ⟨large, 1, 1, 1, L, ∅, still ([], [])⟩
variable {large : Bool} {L : ℕ}
abbrev first : Party (lone large L).G := (0 : Fin 1)
/-- A certificate for the key 0, with one signature on the empty message. -/
def vouched (a : Rho × Mat) : Vouch (lone large L).G := ⟨{first}, 0, (PK.of a 0).encode, []⟩
def claim (a : Rho × Mat) (σ s : Sig) : Output (lone large L).G (stock (lone large L).L) 1 := ⟨⟨vouched a, .of a 0, [], 1, le_rfl, fun _ => s⟩, {first}, fun _ => σ⟩
def listing (h : Bytes) : Step (lone large L) := .list h (fun _ => (default : Instance)) fun _ => []
/-- An adversary that fixes the list under the name `h`, joins, makes the move `y` and one query. -/
def player (h : Bytes) (y : Step (lone large L)) : Rival (lone large L) 1 := fun i => .ask (listing h) fun _ => .ask (.join first fun _ => ([], Nilas.Witness.blank)) fun _ =>
  .ask y fun _ => .ask (.core (.h [])) fun _ => .ret (claim i.1 Nilas.Witness.blank Nilas.Witness.blank)
/-- The form is in range. With an offer as its move the adversary meets the caps and the rules with one query. It fails the caps with two moves, with no
draw, with no attempt at the list, with a look at the memory, and with a name of 65 bytes. -/
def CapsMet : Prop := ∀ large, ∀ L < 2 ^ 16, let A := player (large := large) (L := L); let offer := Move.core (.offer [] first)
  (lone large L).Ok ∧ Capped (A [] offer) ⟨3, 1, 0, 1, 2 ^ 16, 2 ^ 20⟩ ∧ (Rules.counted 1).Bounds Move.isHash (A [] offer) ∧
  ¬ Capped (A [] offer) ⟨2, 1, 0, 1, 2 ^ 16, 2 ^ 20⟩ ∧ ¬ Capped (A [] offer) ⟨3, 0, 0, 1, 2 ^ 16, 2 ^ 20⟩ ∧ ¬ Capped (A [] offer) ⟨3, 1, 0, 0, 2 ^ 16, 2 ^ 20⟩ ∧
  ¬ Capped (A [] (.core .peek)) ⟨3, 1, 0, 1, 2 ^ 16, 2 ^ 20⟩ ∧ ¬ Capped (A (.replicate 65 0) offer) ⟨3, 1, 0, 1, 2 ^ 16, 2 ^ 20⟩
/-- It fixes the list, hopes that the identity key has the secret 0, and makes the vouch and the signature under keys 0. -/
def hopeful (large : Bool) (L : ℕ) : Rival (lone large L) 1 := fun i =>
  let H (y : Bytes) : Prog (Step (lone large L)) Move.Reply Out := (fun o : Option Out => o.getD 0) <$> call (Move.core (.h y))
  .ask (listing []) fun _ => do
    pure (claim i.1 (← zeroSig H (i.2.1 first).1 ((strings (lone large L).G (lone large L).kit).vouch [] (vouched i.1))) (← zeroSig H i.1 []))
/-- The game can be won. This adversary meets the caps with six queries, and wins whenever that secret is 0, which has a positive chance. -/
def CanBeWon : Prop := ∀ large L, let p := Setup.chance (strings _ (lone large L).kit) (hopeful large L)
  Capped (hopeful large L) ⟨1, 0, 0, 1, 2 ^ 16, 2 ^ 20⟩ ∧ (Rules.counted 6).Bounds Move.isHash (hopeful large L) ∧ (Stock.key 0).toReal ≤ p ∧ 0 < p

theorem played_quote {α : Type} [Data α] [Nonempty α] [Faithful α] (a : α) (v : Val) : (played (quote (code a)) v : P α) = pure a := by
  rw [played, Oracles.result, run_quote]; exact congrArg Prog.ret (decode_code a)
theorem gen_eq (k) : (still k).kem.keygen = pure k := played_quote ..
theorem enc_eq (k e) : (still k).kem.encaps e = pure ([], 0) := played_quote ..
theorem dec_eq (k d c) : (still k).kem.decaps d c = pure 0 := played_quote ..
theorem kitMet : KitMet := by
  have z : (code (0 : PairKey)).size = 258 := bytes_size _ |>.trans (by rw [List.length_ofFn])
  have n : (code ([] : Bytes)).size = 2 := bytes_size _
  have on {g} (w v : Val) : Law.Calls Sum.isRight (link (R' := (alone g).R) (alone g).library (quote w) v) 0 := by rw [link, run_quote]; trivial
  have pays {g t} {w v : Val} {P : Val → Prop} : Pays (alone g).R (alone g).library (alone g).ρ (quote w) v 0 t (fun r _ => P r) ↔ w.size ≤ t ∧ P w := by
    rw [Pays, run_quote]; rfl
  have small : Small [] := n.trans_le (by decide)
  have one (y : Bytes) : (call y : P Out).Calls (fun _ => true) 1 := .call_one y
  refine ⟨fun g => ⟨⟨on _ _, pays.2 ⟨by change (code ([] : Bytes)).size + (code ([] : Bytes)).size + 1 ≤ _; omega, _, rfl, small, small⟩⟩, fun _ _ => ⟨on _ _, pays.2 ⟨by change (code ([] : Bytes)).size + (code (0 : PairKey)).size + 1 ≤ _; omega, _, rfl, small⟩⟩,
      fun _ _ _ _ => ⟨on _ _, pays.2 ⟨by omega, _, rfl⟩⟩⟩,
    fun L => ⟨fun _ _ => trivial, fun k m => (Prog.Calls.sign one 55 L k.1 k.2 m).mono (by omega),
      fun k m s => ⟨(Prog.Calls.accepts one 55 _ m s).mono (by omega), fun _ _ _ _ => trivial⟩, by rw [gen_eq]; trivial, fun _ => by rw [enc_eq]; trivial,
      fun _ _ => by rw [dec_eq]; exact ⟨trivial, trivial⟩⟩, ?_, fun g t => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [Setup.failure, gen_eq, LawfulMonad.pure_bind, enc_eq, LawfulMonad.pure_bind, dec_eq, LawfulMonad.pure_bind]
    exact (congrArg ENNReal.toReal (PMF.pure_apply_of_ne _ _ (by simp))).trans ENNReal.toReal_zero
  · exact absurd (show 1 ≤ 0 from h.1.1.1) (by decide)
  · obtain ⟨-, y, e, l, -⟩ := pays.1 h.1.2
    obtain rfl : (List.replicate 4096 0, []) = y := code_inj e
    have := (bytes_size (List.replicate 4096 0)).symm.trans_le l
    rw [List.length_replicate] at this; omega
  · have := (pays.1 (h.2.2 [] [] small small).2).1; omega
abbrev outCode (F : Form) {w : ℕ} (o : Output F.G (stock F.L) w) : Val := code o
theorem size_claim (a : Rho × Mat) {σ s : Sig} (h : σ.ct.length ≤ 48) (h' : s.ct.length ≤ 48) : (outCode (lone large L) (claim a σ s)).size ≤ 2 ^ 20 := by
  have b := Nilas.Witness.size_sig h; have c := Nilas.Witness.size_sig h'; have d := size_mat a.2
  have e : (code a.1).size ≤ 258 := Cost.Small.out (α := Fin 32 → Fin 256) _
  have f : (code (high 0)).size ≤ 20000 := (Cost.Small.out (high 0)).trans (by decide +kernel)
  have n : (code ([] : Bytes)).size = 2 := bytes_size _
  have k : (code ({first} : Finset (Party (lone large L).G))).size ≤ 4 := Nilas.size_fn (n := 1) (b := 2) fun _ => (by decide : ∀ x : Bool, (code x).size ≤ 2) _
  have v : (code (α := Fin 1 → Sig) fun _ => σ).size ≤ 40002 := Nilas.size_fn (b := 40000) fun _ => b
  have l : (code (List.ofFn (n := 1) fun _ => s)).size = (code s).size + 1 + 1 := rfl
  have p : (code (PK.of a 0).encode).size = 8 * 1952 + 2 := by rw [bytes_size, PK.length_encode]
  have i := Nilas.dig_size 0
  have all (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y₁ y₂ : Val) : (pair (pair x₁ (pair x₂ (pair x₃ x₄))) (pair (pair x₅ (pair x₆ x₇)) (pair x₈ (pair x₉ (pair y₁ y₂))))).size =
    x₁.size + x₂.size + x₃.size + x₄.size + x₅.size + x₆.size + x₇.size + x₈.size + x₉.size + y₁.size + y₂.size + 10 := by simp only [Val.size]; omega
  exact (all (code ({first} : Finset (Party (lone large L).G))) (code (0 : Dig)) (code (PK.of a 0).encode) (code ([] : Bytes)) (code a.1) (code a.2) (code (high 0)) (code ([] : Bytes))
    (code (List.ofFn (n := 1) fun _ => s)) (code ({first} : Finset (Party (lone large L).G))) (code (α := Fin 1 → Sig) fun _ => σ)).trans_le (by omega)
theorem small_nil : Small [] := (bytes_size _).trans_le (by decide)
theorem fine {o : Bool} {p : Prop} [Decidable p] (h : p) {n : ℕ} : (o && decide (¬ p)).toNat ≤ n := by simp [h]
theorem capsMet : CapsMet := fun large L hL => by
  intro A offer
  let i : Start (lone large L) := ⟨default, fun _ => (default : Instance), fun _ => []⟩
  have a : Brief (2 ^ 16) (listing (large := large) (L := L) []) ∧ Neat (listing (large := large) (L := L) []) := ⟨trivial, Nat.zero_le _, fun _ => small_nil⟩
  have b : Brief (2 ^ 16) (.join first fun _ => ([], Nilas.Witness.blank) : Step (lone large L)) ∧ Neat (.join first fun _ => ([], Nilas.Witness.blank) : Step (lone large L)) :=
    ⟨fun _ => (Nilas.Witness.size_sig (Nat.zero_le _)).trans (by decide), fun _ => small_nil⟩
  have c : Brief (2 ^ 16) offer ∧ Neat offer := ⟨(show Nat.size 4 + 1 + ((code ([] : Bytes)).size + 1 + 1) + 1 ≤ _ by rw [bytes_size]; decide), trivial⟩
  refine ⟨⟨Nat.one_pos, le_rfl, (by decide : 1 ≤ 128), Nat.one_le_two_pow, hL⟩, ⟨⟨by decide, by decide, le_rfl⟩,
      fun _ => ⟨⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
        ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
        ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩,
      fun _ => ⟨⟨le_refl 1, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩,
        ⟨fine a, fun _ => ⟨fine b, fun _ => ⟨fine c, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩, fun _ _ _ _ => size_claim _ (Nat.zero_le _) (Nat.zero_le _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (show 1 ≤ 0 from (((h.2.1 i).1.2 none).2 none).1) (by decide)
  · exact absurd (show 1 ≤ 0 from (((h.2.1 i).2.1.2 none).2 none).1) (by decide)
  · exact absurd (show 1 ≤ 0 from (h.2.2 i).1.1) (by decide)
  · have := (((h.2.2 i).2.1.2 none).2 none).1
    simp [Neat, Move.isHash, Call.isHash] at this
  · have := (h.2.2 i).2.1.1
    simp [Neat, Move.isHash, listing] at this
section
open _root_.Flurry.Wit _root_.Flurry.Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ} {β : Type}
def lowHost (e : (x : Ext G K) → P (x.Ans I)) (a : Rho × Mat) :
    (x : Call G ⊕ Ext G K) → Mem G × Secrets G → Prog (Bytes ⊕ GIn G) (_root_.Flurry.Low G) (Setup.Below G I K x × Mem G × Secrets G)
  | .inl x, s => (_root_.Flurry.step (real a.2) a.1 a.2 x).run s
  | .inr x, s => (·, s) <$> (((e x).via fun z => call (Sum.inl z)) >>= x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
theorem run_eq (e : (x : Ext G K) → P (x.Ans I)) (p : Rho × Mat → Prog (Call G ⊕ Ext G K) (Setup.Below G I K) (Many G w × Prop × Desk G I K))
    (o : Many G w × Prop × Desk G I K → Prop → Mem G → β) : Setup.run call e p o = aside GIn.law (do
      let a ← sample (unif (Rho × Mat)); let y ← (p a).serve (lowHost e a) (.empty, ⟨Mem.named, 0, 0, 0⟩)
      let r ← readingAll (real a.2) a.2 (fun _ ok _ m _ => o y.1 ok m) a.1 y.1.1 y.2.2
      pure (r.1 y.2.1 r.2)) := by
  have v {γ : Type} {h : (x : Bytes ⊕ GIn G) → Prog (Bytes ⊕ GIn G) (_root_.Flurry.Low G) (_root_.Flurry.Low G x)} (e : ∀ x, h x = call x)
      (q : Prog (Bytes ⊕ GIn G) (_root_.Flurry.Low G) γ) : q.via h = q := by rw [show h = call from funext e, via_self]
  unfold Setup.run
  refine congrArg _ (congrArg (sample _ >>= ·) (funext fun a => ?_))
  dsimp only
  congr 1
  · congr 1; funext x s; cases x
    · exact v (by rintro (_ | _) <;> rfl) _
    · rfl
  · funext y
    exact congrArg (· >>= _) (v (by rintro (_ | _) <;> rfl) _)
section
variable {g : (z : Bytes ⊕ GIn G) → _root_.Flurry.Low G z} {e : (x : Ext G K) → P (x.Ans I)} {a : Rho × Mat} {α : Type} {d : Desk G I K} {s : Mem G × Secrets G}
variable (g e a) in
/-- The act gives a value on each path and leaves the state below, and Post holds of the value and the desk. -/
def Under (p : Act (Desk G I K) (Setup.Below G I K) α) (d : Desk G I K) (s : Mem G × Secrets G) (Post : α → Desk G I K → Prop) : Prop :=
  Wit.At g (fun r => ∃ x, r.1.1 = some x ∧ Post x r.1.2 ∧ r.2 = s) ((p.run d).serve (lowHost e a) s)
theorem under_bind {Y} {p : Act (Desk G I K) (Setup.Below G I K) α} {f : α → Act (Desk G I K) (Setup.Below G I K) β}
    (h : Under g e a p d s fun x d' => Under g e a (f x) d' s Y) : Under g e a (p >>= f) d s Y := by
  rw [Under, act_run_bind, Common.serve_seq, at_bind]
  refine Wit.At.mono h ?_
  rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h, rfl⟩; exact h
theorem under_pure {Y} {x : α} (h : Y x d) : Under g e a (pure x) d s Y := ⟨x, rfl, h, rfl⟩
theorem under_test {Y} {p : Prop} (hp : p) (h : Y () d) : Under g e a (test p) d s Y := by rw [test, if_pos hp]; exact ⟨_, rfl, h, rfl⟩
theorem under_get {Y} (h : Y d d) : Under g e a get d s Y := ⟨d, rfl, h, rfl⟩
theorem under_one {f : Fin 1 → Act (Desk G I K) (Setup.Below G I K) α} {Y} (h : Under g e a (f 0) d s fun x d' => ∀ v, Y v d') : Under g e a (each 1 f) d s Y :=
  under_bind (Wit.At.mono h fun _ ⟨x, e, h, t⟩ => ⟨x, e, under_bind (under_pure (under_pure (h _))), t⟩)
theorem under_hash {S ek own} (y : Bytes) {Y} (h : Y (g (.inl y)) d) : Under g e a (host S False ek own (.core (.h y))) d s Y :=
  under_bind (under_get (under_bind (under_test trivial ⟨_, rfl, h, rfl⟩)))
theorem under_move {γ S ek own} (x : Move G I K) (k : x.Reply → Prog (Move G I K) Move.Reply γ) {Y} (h : Under g e a (host S False ek own x) d s fun v d' =>
      Wit.At g Y (((k (some v)).serve (fun x => (host S False ek own x).run) d').serve (lowHost e a) s)) :
    Wit.At g Y (((Prog.ask x k).serve (fun x => (host S False ek own x).run) d).serve (lowHost e a) s) := by
  rw [show Prog.ask x k = call x >>= k from rfl, Common.serve_seq, Common.serve_seq, at_bind, Common.serve_call]
  refine Wit.At.mono h ?_
  rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h, rfl⟩; exact h
end
theorem zero_passes (H : Bytes → Out) (a : Rho × Mat) (m : Bytes) : size (centred (zeroAt H a m).z) < 524288 - 196 ∧
    ∀ o, (zeroAt H a m).ct = take 48 (H (ShortLived.Witness.muAt H (.of a 0) m ++ w1Encode (w1At (.of a 0) (zeroAt H a m) o))) :=
  ⟨lt_of_le_of_lt (Finset.sup_le fun i _ => by simp [centred, zeroAt] : _ ≤ 0) (by decide), fun o => by rw [zeroAt, ShortLived.Witness.w1At_zero]⟩
abbrev words (large : Bool) (L : ℕ) := strings (lone large L).G (lone large L).kit
theorem front_at (g : (z : Bytes ⊕ GIn (lone large L).G) → _root_.Flurry.Low _ z) (e ek own) (a a' : Rho × Mat) (s) : ∃ σ,
    Wit.At g (fun r : (Many (lone large L).G 1 × Prop × Board (lone large L)) × _ => r.1.1 = (claim a σ (zeroAt (fun y => g (.inl y)) a [])).f ∧ r.1.2.1 ∧ r.2 = s)
      ((front (words large L) False ek own (fun _ => (a', 0)) (hopeful large L) a).serve (lowHost e a) s) := by
  let H (y : Bytes) : Out := g (.inl y)
  let m := (words large L).vouch [] (vouched a)
  refine ⟨zeroAt H a' m, ?_⟩
  unfold front
  rw [Common.serve_seq, at_bind]
  refine Wit.At.mono (P := fun r => r.1.1 = claim a (zeroAt H a' m) (zeroAt H a []) ∧ (r.1.2.h = some [] ∧ r.1.2.vk first = (a', 0)) ∧ r.2 = s) ?_ ?_
  · refine under_move _ _ (under_bind (under_get (under_bind (under_test ⟨rfl, nofun⟩ (under_bind (under_one (under_one ?_)))))))
    rw [if_neg fun h => lt_irrefl _ h.2]
    refine under_pure fun _ _ => under_bind ⟨_, rfl, under_pure ?_, rfl⟩
    iterate 6 refine under_move _ _ (under_hash _ ?_)
    exact ⟨rfl, ⟨rfl, by dsimp only; exact if_neg fun h => Finset.notMem_empty _ h⟩, rfl⟩
  · rintro ⟨⟨_, d⟩, s⟩ ⟨rfl, ⟨hh, hv⟩, rfl⟩
    dsimp only at hh hv ⊢
    rw [Common.serve_seq, at_bind]
    refine Wit.At.mono (P := fun r => ∃ x, r.1.1 = some x ∧ True ∧ r.2 = s) ?_ ?_
    · change Under g e a (certified (words large L) (claim a (zeroAt H a' m) (zeroAt H a []))) d s fun _ _ => True
      refine under_bind (under_get (under_bind ⟨_, hh, under_bind (under_test ⟨Finset.Subset.rfl, le_refl 1⟩ (under_bind (under_one ?_))), rfl⟩))
      refine (if_pos (Finset.mem_singleton_self (first (large := large) (L := L)))).symm ▸ (?_ : Under g e a (Setup.passes first m (zeroAt H a' m)) d s _)
      refine under_bind (under_get (under_bind ?_))
      rw [hv]
      have z := zero_passes H a' m
      exact ⟨_, rfl, under_bind (under_test ⟨⟨z.1, z.2 _⟩, by simp [claim, zeroAt, Common.weight]⟩ ⟨_, rfl, fun _ => under_pure trivial, rfl⟩), rfl⟩
    · rintro ⟨⟨_, e⟩, _⟩ ⟨u, rfl, -, rfl⟩; exact ⟨rfl, rfl, rfl⟩
theorem wins_at_zero (a' : Rho × Mat) (e ek) : Pr (sample (unif (Party (lone large L).G → PairKey)) >>= fun own =>
    Setup.run call e (front (words large L) False ek own (fun _ => (a', 0)) (hopeful large L)) Wins) = 1 := by
  refine .trans (congrArg Pr (congrArg (Prog.draw _) (funext fun _ => run_eq ..))) (pr_one (p := sample _ >>= fun own => _) fun g => (at_bind _ _).2 ((at_sample _).2 fun own =>
    (at_bind _ _).2 ((at_sample _).2 fun a => ?_)))
  obtain ⟨σ, h⟩ := front_at g e ek own a a' (.empty, ⟨Mem.named, 0, 0, 0⟩)
  refine (at_bind _ _).2 (h.mono ?_)
  rintro ⟨⟨_, ok, d⟩, _⟩ ⟨rfl, e2, rfl⟩
  have z := zero_passes (fun y => g (.inl y)) a []
  refine ⟨e2, ⟨fun i => ?_, fun (i j : Fin 1) _ => Subsingleton.elim i j, rfl, fun _ => rfl⟩, ?_⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨z.1, z.2 _⟩
  · rw [show complete (Mem.empty : Mem (lone large L).G) _ _ = ∅ from Set.eq_empty_of_forall_notMem fun ct ⟨_, ⟨i, hi⟩, h⟩ => nomatch h i hi]; simp [claim]
end
/-- The game after the identity key is drawn. -/
def after (large : Bool) (L : ℕ) (k : Instance × (Rho × Mat) × Pair) : P Prop := sample (unif (Party (lone large L).G → PairKey)) >>= fun own =>
  Setup.run call (keyed (G := (lone large L).G) (I := stock L) (K := (lone large L).kit.kem) (fun _ => k.2) fun _ => [])
    (front (words large L) False (fun _ => []) own (fun _ => k.1) (hopeful large L)) Wins
theorem each_one {α : Type} (p : P α) : each 1 (fun _ => p) = p >>= fun a => pure fun _ => a :=
  congrArg (p >>= ·) (funext fun a => congrArg Prog.ret (funext fun i => by rw [Fin.eq_zero i]; rfl))
theorem chance_eq : Setup.chance (words large L) (hopeful large L) = (((unif (Rho × Mat)).bind fun a' => Stock.key.bind fun s =>
    law (after large L ((a', Common.shown false (Common.image a'.2 s)), a', s)) fun _ => none) True).toReal := by
  have e : (each (lone large L).G.N fun _ => (lone large L).kit.kem.keygen) = pure fun _ => ([], []) := (each_one _).trans (by rw [gen_eq]; rfl)
  have e' : (each (lone large L).G.N fun _ => (stock L).keygen) = (stock L).keygen >>= fun a => pure fun _ => a := each_one _
  rw [Setup.chance, e, e']; rfl
theorem canBeWon : CanBeWon := fun large L => by
  have main : (Stock.key 0).toReal ≤ Setup.chance (words large L) (hopeful large L) := by
    have z (a' : Rho × Mat) : Common.shown false (Common.image a'.2 0) = 0 := by rw [Common.image_zero]; funext i; simp [Common.shown, scaleUp, high_form, modpm]
    rw [chance_eq]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Nilas.Witness.bind_ge (unif (Rho × Mat)) fun a' => ?_)
    have w : law (after large L ((a', Common.shown false (Common.image a'.2 0)), a', 0)) (fun _ => none) True = 1 := by
      rw [z]; exact (ENNReal.toReal_eq_one_iff _).1 (wins_at_zero a' _ _)
    rw [PMF.bind_apply]
    exact le_trans (by rw [w, mul_one]) (ENNReal.le_tsum (f := fun s => Stock.key s * law (after large L ((a', Common.shown false (Common.image a'.2 s)), a', s)) (fun _ => none) True) 0)
  have len (o : Out) : (take 48 o).length ≤ 48 := List.length_take_le ..
  have six (o : Step (lone large L) → Bool) (h : ∀ x, o (.core (.h x)) = false) {n : ℕ} (l : (o (listing [])).toNat ≤ n) (i) : (hopeful large L i).Calls o n :=
    have e (x n) : (o (.core (.h x))).toNat ≤ n := (congrArg Bool.toNat (h x)).le.trans (Nat.zero_le _)
    ⟨l, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => ⟨e _ _, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
  exact ⟨⟨⟨by decide, by decide, le_rfl⟩, fun i => ⟨six _ (fun _ => rfl) (le_refl 1) i, six _ (fun _ => rfl) (le_refl 0) i, six _ (fun _ => rfl) (le_refl 0) i⟩,
      fun i => ⟨(six _ (fun _ => rfl) (le_refl 1) i).law, (six _ (fun _ => rfl) (fine ⟨trivial, Nat.zero_le _, fun _ => small_nil⟩) i).law,
        fun _ _ _ _ _ _ _ => size_claim _ (len _) (len _)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 6 fun _ => ⟨Nat.zero_le _, fun _ => ⟨show 1 ≤ 6 by decide, fun _ => ⟨show 1 ≤ 5 by decide, fun _ =>
      ⟨show 1 ≤ 4 by decide, fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩, main,
    (ENNReal.toReal_pos Nilas.Witness.zero_key (PMF.apply_ne_top _ _)).trans_le main⟩
end Cost.Flurry.Witness
