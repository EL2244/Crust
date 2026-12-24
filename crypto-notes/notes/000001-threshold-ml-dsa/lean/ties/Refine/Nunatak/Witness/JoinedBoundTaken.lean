import Refine.Nunatak.Witness.JoinedBoundRun
import Refine.Nunatak.Witness.KeygenPublic
import Refine.Nunatak.Witness.Served
/-!
# With a constant digest the missing piece is lost on a pair that counts

Party 2 is corrupt. The adversary changes the fresh string of party 0 on its way to party 1, opens party 1 after round 1, and
plays it from there by calls of the oracles. If the hash of the digest is constant, party 0 passes checked on the reply of party 1
and keeps a share. The pair counts, since party 1 heard other broadcasts, and the adversary holds the piece and the pair key that
party 2 lacks. By hand it then holds all three pieces, and so the term for a collision in Statement.JoinedBound is needed. No win
of the game is shown, the KEM never fails, and this game has no twin of the control at a digest that is not constant.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Bound.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Bind (Note)
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- The state and the coins of party 1, once it is opened. -/
abbrev Held (B : Keygen.Hashes) := Option (State B × (Party → (kem B).Coins))
/-- A call on the runs, or a round of party 1 with its input. -/
abbrev Ask (B : Keygen.Hashes) := Run B ⊕ ℕ × Bytes
abbrev Ask.Reply : Ask B → Type := Two Run.Reply fun _ => Option Bytes
/-- The input of round 1 with each bit of its first fresh string changed. -/
def changed (x : Bytes) : Bytes := x.take 1 ++ str32 (read32 (x.drop 1) + 1) ++ x.drop 33
/-- Party 1 answers rounds 0 and 1 itself, the second on a changed input. It is then opened and played. -/
def stands : (x : Ask B) → Held B → Prog (Run B) Run.Reply (x.Reply × Held B)
  | .inl m, s => (·, s) <$> call m
  | .inr (r, x), s =>
    let think (cs st x) := thinks cs (fun z => call (R := Run.Reply) (.oracle z)) st x
    if r = 0 then (·, s) <$> call (R := Run.Reply) (.deliver 0 1 x none)
    else if r = 1 then do
      let o ← call (R := Run.Reply) (.deliver 0 1 (changed x) none)
      let y ← call (R := Run.Reply) (.opens 0 1)
      y.elim (pure (o, s)) fun y => do
        let a ← think y.1.2 (.init 1 ρ y.1.1) []
        let b ← a.elim (pure none) fun a => think y.1.2 a.2 x
        pure (o, b.map (·.2, y.1.2))
    else s.elim (pure (none, s)) fun s => (fun o => (o.map fun o => sealed B o.2 r o.1, o.map (·.2, s.2))) <$> think s.2 s.1 x
/-- The adversary that starts one run, takes party 1 over, and names the pair of that run. -/
def taker (out : Key → Output) : Adversary B where
  σ := Held B
  first := do
    call (R := Run.Reply) (.start ρ)
    (fun r => (0, r.2)) <$> (bears (fun r i x last => if i = 0 then
        call (R := Ask.Reply) (.inl (.deliver 0 0 (if r = 2 then last else x) (some 0))) else call (R := Ask.Reply) (.inr (r, x)))
      (thinks cs fun z => call (R := Ask.Reply) (.inl (.oracle z))) 2 ρ 10 0 (.init 2 ρ n) [[], [], []] []).serve (stands ρ) none
  rest _ key _ := pure (out key)
/-- The hash gives all runs one digest. -/
def Flat (B : Keygen.Hashes) : Prop := ∀ x x', B.sha (ascii "nunatak/keygen-run" ++ x) = B.sha (ascii "nunatak/keygen-run" ++ x')
/-- **The missing piece is taken.** On every draw the pair counts, its two digests clash, party 0 keeps a share, and the adversary holds the piece and the pair key
that party 2 lacks. The constant hashes meet the premises. -/
def Taken : Prop := (∃ (B : Keygen.Hashes) (_ : Linked.Outside B) (keys : Identity), Flat B ∧ Keyed keys ∧ Takes B ∧ Correct B) ∧
  (Words64 → ∀ (B : Keygen.Hashes) (C : Linked.Outside B) T (keys : Identity) ρ n cs out,
    Game.Points B T.1 → Takes B → Correct B → Keyed keys → Flat B →
    Leaves (fun r => r.1.1 = 0 ∧ r.2.broke = false ∧ Nunatak.Whole.Bound.Wins 2 (0, True) (r.2.runs.map (·.note)) ∧
        Clash keys (r.2.runs.map (·.note)) ∧ ∃ y ∈ kept r.2.plain 0 0, ∃ K, PartOf K 0 y ∧ ∃ (st : State B) (a : _), r.1.2 = some (st, a) ∧
          st.kept.map (·.pieces 2) = some (K.piece 2) ∧ str32 (st.keys 2) = K.pair 2)
      ((taker ρ n cs out).first.serve (runs C T 2 keys fun _ _ => False) ⟨[], false⟩))

variable {ρ n cs} {C : Keygen.Linked.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {keys : Identity}
  {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins}
theorem changed_input : changed (Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) 1 1) =
    Honest.inputOf (wires C.toOutside T.1 2 ρ (update fresh 0 (fresh 0 + 1)) coins n cs) 1 1 := by
  have w (f : Party → Str32) {j : Party} (d : (1 : Party) ≠ j) : wires C.toOutside T.1 2 ρ f coins n cs 0 j 1 =
      helloBytes B (hellos C T.1 2 f coins n cs j) := (wire_early Nat.two_pos d).symm.trans (reply_hello j)
  have own (f : Party → Str32) : wires C.toOutside T.1 2 ρ f coins n cs 0 1 1 = [] := rfl
  simp only [Honest.inputOf, Honest.flat3, w _ (by decide : (1 : Party) ≠ 0), w _ (by decide : (1 : Party) ≠ 2), own, helloBytes,
    hellos, Honest.helloOf, update_self, update_of_ne (by decide : (0 : Party) ≠ 2), changed, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.append_assoc, read32_str32, List.cons_append, List.nil_append]
  rw [List.drop_left' (str32_length _)]
variable (ρ n cs C T keys fresh coins) in
/-- Party 0 holds the honest run, and party 1 does up to round 1, after which the adversary holds its state in that run. -/
def Taking (sg : Party → ℕ) (s : Held B × Keygen.Bound.World B) : Prop := s.2.broke = false ∧ ∃ t, s.2.runs = [t] ∧
  ∃ v, Keygen.Witness.Reached C T.1 2 ρ keys fresh coins n cs sg v ∧ Alike t.toLinked v 0 ∧ t.note.opened 0 = false ∧ t.note.roles = ρ ∧
    (1 ≤ sg 0 → t.note.own 0 = some (hellos C T.1 2 fresh coins n cs 0)) ∧
    (2 ≤ sg 0 → t.note.digest 0 = some (read64 (runDigest C T.1 2 ρ keys fresh coins n cs)) ∧ (t.note.heard 0 0).1 = fresh 0) ∧
    (3 ≤ sg 0 → t.note.passed 0 = some 0) ∧ (sg 1 ≤ 1 → Alike t.toLinked v 1) ∧
    (2 ≤ sg 1 → t.sent 1 1 = some (Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs 1 1) ∧
      t.note.digest 1 = some (read64 (runDigest C T.1 2 ρ keys fresh coins n cs)) ∧ (t.note.heard 1 0).1 = fresh 0 + 1 ∧
      ∃ st, s.1 = some (st, coins 1) ∧ Stage C.toOutside T.1 2 ρ fresh coins n cs (sg 1) 1 st ∧ Fit st)
variable (ρ C T keys) in
abbrev serves (x : Ask B) (s : Held B × Keygen.Bound.World B) : world.Prog (x.Reply × Held B × Keygen.Bound.World B) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (stands ρ x s.1).serve (runs C T 2 keys fun _ _ => False) s.2
theorem delivered {w : Keygen.Bound.World B} {t i x z y src o u} (e : w.runs = [t]) (hi : i ≠ 2) (ph : t.phase i = .live x)
    (l : z.length < 2 ^ 30) (a : called 2 C T.1 keys t.toLinked i x z y = some (o, u))
    (hy : ((src.bind ([t][·]?)).bind fun u => u.sent 1 (third i 2)).getD [] = y) :
    runs C T 2 keys (fun _ _ => False) (.deliver 0 i z src) w =
      pure (o, { w with runs := [⟨u, Keygen.Bound.noted 2 [t.note] t.note i x.step.val z src o⟩] }) := by
  simp only [runs, Keygen.Bound.host, e, List.getElem?_cons_zero, ph, hi, not_le.2 l, or_self, if_false, hy, a, List.set_cons_zero,
    List.map_cons, List.map_nil]
variable (W : Words64) (P : Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keyed keys) (flat : Flat B)
include W P t k Y in
theorem first_party (sg s) (h : Taking ρ n cs C T keys fresh coins sg s) (l : sg 0 ≤ 9) (m : sg 0 ≤ sg 1) : ∃ o s',
    serves ρ C T keys (.inl (.deliver 0 0 (if sg 0 = 2 then before C T.1 2 ρ keys fresh coins n cs (sg 0)
      else Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) (sg 0) 0) (some 0))) s = pure (some o, s') ∧
    Taking ρ n cs C T keys fresh coins (update sg 0 (sg 0 + 1)) s' ∧
      (sg 0 < 9 → o = Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs (sg 0) 0) ∧
      (sg 0 = 1 → (runDigest C T.1 2 ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨held, w⟩ := s
  obtain ⟨whole, u, eu, v, h, au, op, ro, a₁, a₂, a₃, b₁, b₂⟩ := h
  have hi : (0 : Party) ≠ 2 := by decide
  have ne : (1 : Party) ≠ 0 := by decide
  obtain ⟨x, ph, e, go⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y h hi l
  generalize hz : (if sg 0 = 2 then before C T.1 2 ρ keys fresh coins n cs (sg 0)
    else Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) (sg 0) 0) = z
  have short : z.length < 2 ^ 30 := by
    rw [← hz]
    split <;> rename_i two
    · rw [two]; exact shown_short (Keygen.Witness.agrees k) Nat.one_lt_two (fun _ => h.long hi two) 2
    · exact input_short (agrees k) _ l 0
  obtain ⟨o, v', eo, h', ho⟩ := go z ((u.sent 1 1).getD []) (fun _ => by
      rw [← hz]
      split <;> rename_i two
      · rw [two]; rfl
      · rfl) fun two => by rw [(b₂ (by omega)).1]; rfl
  obtain ⟨t', et, same, rest⟩ := called_alike au eo
  have long (one : sg 0 = 1) := h'.long hi (by rw [update_self, one])
  refine ⟨o, (held, { w with runs := [⟨t', Keygen.Bound.noted 2 [u.note] u.note 0 x.step.val z (some 0) (some o)⟩] }), ?_,
    ⟨whole, _, rfl, v', h', same, ?_⟩, ho, long⟩
  · rw [serves, stands, serve_map, serve_call, delivered (src := some 0) eu hi (au.2.2.1.trans ph) short et rfl]; rfl
  rw [update_self, update_of_ne ne, e]
  have r₁ := (rest 1 ne).1
  have keep (m : Note (kem B)) (d : m.digest 1 = u.note.digest 1) (g : m.heard 1 = u.note.heard 1) :
      (sg 1 ≤ 1 → Alike t' v' 1) ∧ (2 ≤ sg 1 → t'.sent 1 1 = some (Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs 1 1) ∧
      m.digest 1 = some (read64 (runDigest C T.1 2 ρ keys fresh coins n cs)) ∧ (m.heard 1 0).1 = fresh 0 + 1 ∧
      ∃ st, held = some (st, coins 1) ∧ Stage C.toOutside T.1 2 ρ fresh coins n cs (sg 1) 1 st ∧ Fit st) :=
    ⟨fun y => r₁.trans ((b₁ y).trans (rest 1 ne).2.symm), fun y => ⟨(r₁.2.2.2.1 1).trans (b₂ y).1, d ▸ (b₂ y).2.1, g ▸ (b₂ y).2.2⟩⟩
  unfold Keygen.Bound.noted
  dsimp only
  split <;> rename_i zero
  · refine ⟨op, ro, fun _ => ?_, by omega, by omega, keep _ rfl rfl⟩
    simp only [update_self, ho (by omega), zero, Keygen.Witness.shown, if_neg Nat.zero_ne_one, List.nil_append, reply_hello, Option.map_some]
    exact congrArg some (read_hello _ (Honest.hello_length 0))
  split <;> rename_i one
  · refine ⟨op, ro, fun _ => a₁ one.ge, fun _ => ⟨?_, ?_⟩, by omega, ?_⟩
    · simp only [update_self, ho (by omega), one, Option.map_some, read_shown (long one)]
    · simp only [update_self, if_true, a₁ one.ge]; rfl
    · simpa only [update_of_ne ne] using keep u.note rfl rfl
  by_cases two : sg 0 = 2
  · have r : read64 (z.drop 21) = read64 (runDigest C T.1 2 ρ keys fresh coins n cs) := by
      rw [← hz, if_pos two, two]; exact read_shown (h.long hi two) 2
    rw [if_pos ⟨two, by rw [r]; exact (a₂ two.ge).1, by rw [r]; exact (b₂ (by omega)).2.1⟩]
    exact ⟨op, ro, fun _ => a₁ (by omega), fun _ => a₂ two.ge, fun _ => update_self 0 _ u.note.passed, keep u.note rfl rfl⟩
  · rw [if_neg fun x => two x.1]
    exact ⟨op, ro, fun _ => a₁ (by omega), fun _ => a₂ (by omega), fun _ => a₃ (by omega), keep _ rfl rfl⟩
include W P t k Y flat in
theorem second_party (sg s) (h : Taking ρ n cs C T keys fresh coins sg s) (l : sg 1 ≤ 9) : ∃ o s',
    serves ρ C T keys (.inr (sg 1, Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) (sg 1) 1)) s = pure (some o, s') ∧
    Taking ρ n cs C T keys fresh coins (update sg 1 (sg 1 + 1)) s' ∧
      (sg 1 < 9 → o = Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs (sg 1) 1) ∧
      (sg 1 = 1 → (runDigest C T.1 2 ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨held, w⟩ := s
  obtain ⟨whole, u, eu, v, h, au, op, ro, a₁, a₂, a₃, b₁, b₂⟩ := h
  have hi : (1 : Party) ≠ 2 := by decide
  have ne : (0 : Party) ≠ 1 := by decide
  have A := agrees (C := C) (T := T.1) (c := 2) (coins := coins) (n := n) (cs := cs) k
  have U := unrefused cs C.toOutside T.1 2 n P t fresh coins
  have think {r st} (l : r ≤ 9) (a : Stage C.toOutside T.1 2 ρ fresh coins n cs r 1 st) (f : Fit st) (w) : ∃ o,
      (thinks (coins 1) (fun z => call (R := Run.Reply) (.oracle z)) st (Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) r 1)).serve
        (runs C T 2 keys fun _ _ => False) w = pure (some o, w) ∧ Stage C.toOutside T.1 2 ρ fresh coins n cs (r + 1) 1 o.2 ∧ Fit o.2 ∧
      (r < 9 → sealed B o.2 r o.1 = Honest.replyOf (wires C.toOutside T.1 2 ρ fresh coins n cs) r 1) := by
    obtain ⟨o, n₁, n₂, n₃, n₄⟩ := next_own A U l a f n []
    rw [update_of_ne hi] at n₁ n₄
    rw [sealed_own (coins 1) C.toOutside T.1 n o.2 r o.1] at n₄
    exact ⟨o, thinks_eq (runs C T 2 keys fun _ _ => False) (fun z => call (R := Run.Reply) (.oracle z)) (fun _ _ => serve_call ..) f
      (shaped A l a) n₁ w, n₂, n₃, n₄⟩
  obtain ⟨x, ph, e, go⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y h hi l
  obtain ⟨o, v', eo, h', ho⟩ := go (if sg 1 = 2 then Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs 1 2
    else Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) (sg 1) 1)
    (if sg 1 = 2 then Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs 1 (third 1 2) else []) (fun _ => rfl) fun two => if_pos two
  have long (one : sg 1 = 1) := h'.long hi (by rw [update_self, one])
  by_cases zero : sg 1 = 0
  · rw [if_neg (by omega), if_neg (by omega)] at eo
    obtain ⟨t', et, same, rest⟩ := called_alike (b₁ (by omega)) eo
    refine ⟨o, (held, { w with runs := [⟨t', Keygen.Bound.noted 2 [u.note] u.note 1 x.step.val
      (Honest.inputOf (wires C.toOutside T.1 2 ρ fresh coins n cs) (sg 1) 1) none (some o)⟩] }), ?_,
      ⟨whole, _, rfl, v', h', (rest 0 ne).1.trans (au.trans (rest 0 ne).2.symm), ?_⟩, ho, long⟩
    · rw [serves, stands]
      dsimp only
      rw [if_pos zero, serve_map, serve_call, delivered eu hi ((b₁ (by omega)).2.2.1.trans ph) (input_short A _ l 1) et (src := none) rfl]; rfl
    rw [update_self, update_of_ne ne, e, Keygen.Bound.noted, if_pos zero]
    exact ⟨op, ro, by simpa only [update_of_ne ne] using a₁, a₂, a₃, fun _ => same, by omega⟩
  obtain ⟨_, -, -, still⟩ := called_alike (t := v) ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩ eo
  have av := au.trans (still 0 ne).2.symm
  by_cases one : sg 1 = 1
  swap
  · obtain ⟨c₁, c₂, c₃, st, rfl, a, f⟩ := b₂ (by omega)
    obtain ⟨y, ey, s₁, s₂, s₃⟩ := think l a f w
    refine ⟨sealed B y.2 (sg 1) y.1, (some (y.2, coins 1), w), ?_, ⟨whole, u, eu, v', h', av, op, ro, ?_⟩, fun z => ?_, long⟩
    · rw [serves, stands]
      dsimp only [Option.elim_some]
      rw [if_neg zero, if_neg one, serve_map, ey]; rfl
    · rw [update_self, update_of_ne ne]
      exact ⟨a₁, a₂, a₃, by omega, fun _ => ⟨c₁, c₂, c₃, _, rfl, s₁, s₂⟩⟩
    · rw [s₃ z, Keygen.Witness.shown, if_neg one, List.nil_append]
  have b := b₁ one.le
  obtain ⟨X, -, hX⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) 2 ρ P
  obtain ⟨f, hf⟩ : ∃ f, f = update fresh 0 (fresh 0 + 1) := ⟨_, rfl⟩
  have f₁ : f 1 = fresh 1 := by rw [hf, update_of_ne ne.symm]
  have hello : hellos C T.1 2 f coins n cs 1 = hellos C T.1 2 fresh coins n cs 1 := by
    simp only [hellos, Honest.helloOf, update_of_ne hi, f₁]; rfl
  have g : Keygen.Witness.Reached C T.1 2 ρ keys f coins n cs (update (fun _ => 0) 1 1)
      { v with fresh := f, phase := update v.phase 0 (.live (X f coins 0)) } := by
    refine ⟨⟨h.run.1, rfl, h.run.2.2⟩, fun i z => ?_, fun i z r _ lt => ?_, fun i z e => ?_⟩
    · rcases (by decide : ∀ i : Party, i ≠ 2 → i = 0 ∨ i = 1) i z with rfl | rfl
      · rw [update_of_ne ne]
        refine ⟨.init 0 ρ (f 0), ?_, fit_init .., ?_⟩
        · show _ = PState.init 0 ρ (update f 2 n 0); rw [update_of_ne z]
        · rw [if_pos (Nat.zero_le 9)]; exact ⟨_, update_self 0 _ v.phase, hX f coins 0⟩
      · obtain ⟨st, a, p⟩ := h.phase 1 hi
        rw [one] at a p
        rw [update_self]
        refine ⟨st, Eq.trans a ?_, by dsimp only; rw [f₁, update_of_ne ne.symm]; exact p⟩
        unfold Honest.state₁
        rw [show Honest.helloOf _ _ (update f 2 n) 1 = Honest.helloOf _ _ (update fresh 2 n) 1 from hello, update_of_ne hi, update_of_ne hi, f₁]
    · rcases (by decide : ∀ i : Party, i ≠ 2 → i = 0 ∨ i = 1) i z with rfl | rfl
      · rw [update_of_ne ne] at lt; omega
      · rw [update_self] at lt
        obtain rfl : r = 0 := by omega
        refine (h.sent 1 hi 0 Nat.two_pos (by omega)).trans ?_
        simp only [Keygen.Witness.shown, if_neg Nat.zero_ne_one, reply_hello, hello]
    · by_cases x : i = 1
      · rw [x, update_self] at e; omega
      · rw [update_of_ne x] at e; omega
  obtain ⟨x', ph', e', go'⟩ := call_met Keygen.bound W P t (Keygen.Witness.agrees k) Y g hi (by rw [update_self]; omega)
  rw [update_self] at e' go'
  obtain ⟨o', v'', eo', -, ho'⟩ := go' (Honest.inputOf (wires C.toOutside T.1 2 ρ f coins n cs) 1 1) [] (fun _ => rfl) nofun
  have al : Alike u.toLinked { v with fresh := f, phase := update v.phase 0 (.live (X f coins 0)) } 1 :=
    ⟨b.1.trans ((congrFun h.run.2.1 1).trans f₁.symm), b.2.1, b.2.2.1.trans (update_of_ne ne.symm (.live (X f coins 0)) v.phase).symm, b.2.2.2.1, b.2.2.2.2⟩
  obtain ⟨t', et, same, rest⟩ := called_alike al eo'
  have dig : runDigest C T.1 2 ρ keys f coins n cs = runDigest C T.1 2 ρ keys fresh coins n cs := by
    simp only [runDigest, runInput, List.append_assoc]
    exact flat _ _
  have out : o' = Keygen.Witness.shown C T.1 2 ρ keys fresh coins n cs 1 1 := by
    rw [ho' (by omega)]
    simp only [Keygen.Witness.shown, dig, Honest.replyOf, wires, Honest.wire, Honest.sent, Nat.one_lt_two, if_true]
  have sent : t'.sent 1 1 = some o' ∧ t'.fresh 1 = fresh 1 ∧ t'.coins 1 = coins 1 := by
    unfold called at et
    dsimp only at et
    obtain ⟨_, -, et⟩ := Option.bind_eq_some_iff.1 et
    rw [if_pos e'] at et
    obtain ⟨r, -, et⟩ := Option.map_eq_some_iff.1 et
    rcases r with _ | _ <;> cases et
    exact ⟨by simp only [e', update_self], b.1.trans (congrFun h.run.2.1 1), b.2.1.trans (congrFun h.run.2.2 1)⟩
  let m := Keygen.Bound.noted 2 [u.note] u.note 1 x'.step.val (Honest.inputOf (wires C.toOutside T.1 2 ρ f coins n cs) 1 1) none (some o')
  let w' : Keygen.Bound.World B := { w with runs := [⟨t', { m with opened := update m.opened 1 true }⟩] }
  obtain ⟨y₀, e₀, s₀, g₀, -⟩ := think (Nat.zero_le 9) (st := .init 1 ρ (fresh 1))
    (by show _ = PState.init 1 ρ (update fresh 2 n 1); rw [update_of_ne hi]) (fit_init ..) w'
  obtain ⟨y₁, e₁, s₁, g₁, -⟩ := think (by omega) s₀ g₀ w'
  refine ⟨o', (some (y₁.2, coins 1), w'), ?_, ⟨whole, _, rfl, v', h', (rest 0 ne).1.trans av, ?_⟩, fun _ => one ▸ out, long⟩
  · rw [serves, stands, one]
    dsimp only
    rw [if_neg Nat.one_ne_zero, if_pos rfl, changed_input, ← hf, serve_seq, serve_call,
      delivered eu hi (al.2.2.1.trans ph') (input_short (agrees k) _ (by omega) 1) et (src := none) rfl, pure_bind, serve_seq, serve_call]
    simp only [runs, Keygen.Bound.host, if_false, List.getElem?_cons_zero, hi, map_pure, Option.map_some, pure_bind, Option.elim_some,
      List.set_cons_zero, sent.2.1, sent.2.2, serve_seq]
    erw [e₀, pure_bind, e₁]
    rfl
  rw [update_self, update_of_ne ne, one]
  simp only [m, Keygen.Bound.noted, e', Nat.one_ne_zero, if_false, if_true, Keygen.Bound.heardIn, ro, update_self, update_of_ne ne,
    show third 1 2 = 0 from rfl, heard_eq P t k ne.symm, Nunatak.Engine.Keygen.Bind.helloOf]
  refine ⟨op, trivial, a₁, a₂, a₃, by omega, fun _ => ⟨out ▸ sent.1, ?_, ?_, _, rfl, s₁, g₁⟩⟩
  · rw [out, Option.map_some, read_shown (long one)]
  · rw [if_neg ne, if_neg (by decide)]
    show update f 2 n 0 = _
    rw [update_of_ne (by decide), hf, update_self]
theorem taken : Taken := by
  refine ⟨?_, fun W B C T keys ρ n cs out P t k Y flat => ?_⟩
  · obtain ⟨D⟩ := Refine.Nunatak.Witness.wholeOutside
    exact ⟨_, publicOutside _ (Keygen.Witness.runs D.sign), threeKeys, fun _ _ => rfl, threeKeys_keyed, takes, fun _ _ => rfl⟩
  obtain ⟨x, e, hx⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) 2 ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  unfold taker
  simp only [serve_seq, serve_call, runs, Keygen.Bound.host, e, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind, serve_map]
  intro fresh coins
  let v : Linked.Table B := ⟨⟨ρ, fresh, coins, fun i => .live (x fresh coins i), fun _ _ => none⟩, fun _ => none⟩
  have first : Taking ρ n cs C T keys fresh coins (fun _ => 0) (none, ⟨[⟨v, ρ, fun _ => none, fun _ => none, fun _ _ => default,
      fun _ => none, fun _ => none, fun _ => false⟩], false⟩) := by
    refine ⟨rfl, _, rfl, v, ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨.init i ρ (fresh i), ?_, fit_init .., ?_⟩,
      fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩, ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl, rfl, nofun, nofun, nofun,
      fun _ => ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, nofun⟩
    · show _ = PState.init i ρ (update fresh 2 n i); rw [update_of_ne hi]
    · rw [if_pos (Nat.zero_le 9)]; exact ⟨_, rfl, hx fresh coins i⟩
  obtain ⟨sg, ⟨held, w⟩, last, run, ⟨whole, u, eu, z, h, au, op, ro, -, a₂, a₃, -, b₂⟩, s, -⟩ := bears_run (agrees k)
    (unrefused cs C.toOutside T.1 2 n P t fresh coins) (serves ρ C T keys) (fun z => call (R := Ask.Reply) (.inl (.oracle z)))
    (fun _ _ => (serve_call ..).trans rfl) (fun r i x last => if i = 0 then
      call (R := Ask.Reply) (.inl (.deliver 0 0 (if r = 2 then last else x) (some 0))) else call (R := Ask.Reply) (.inr (r, x))) _
    (fun sg s i hi g l m => by
      rcases (by decide : ∀ i : Party, i ≠ 2 → i = 0 ∨ i = 1) i hi with rfl | rfl
      · rw [if_pos rfl, serve_call]; exact first_party W P t k Y sg s g l m
      · rw [if_neg (by decide), serve_call]; exact second_party W P t k Y flat sg s g l)
    10 0 le_rfl (fun _ => 0) _ (.init 2 ρ n) first (fun _ _ => rfl)
    (by show _ = PState.init 2 ρ (update fresh 2 n 2); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  refine Code.leaves_map ?_
  erw [serve_serve_pair, run]
  replace s : ∀ i ≠ 2, sg i = 10 := s
  have s₀ := s 0 (by decide)
  have s₁ := s 1 (by decide)
  obtain ⟨-, d₁, g₁, st, rfl, a, -⟩ := b₂ (by omega)
  have A := agrees (C := C) (T := T.1) (c := 2) (coins := coins) (n := n) (cs := cs) k
  obtain ⟨p, a₉⟩ := Honest.reached (ρ := ρ) (fresh := update fresh 2 n) A le_rfl 2
  obtain ⟨p', -, a'⟩ := a₉.step A le_rfl _ fun r e => by rw [show r = 8 by omega]
  obtain ⟨-, y, hy, y', hy', one, -⟩ := Joined.Witness.ended_at (C := C.toOutside) (z := z.toTable) a' fun i hi => s i hi ▸ h.phase i hi
  dsimp only at whole eu ⊢
  refine ⟨rfl, whole, ⟨trivial, 0, u.note, by rw [eu]; rfl, a₃ (by omega), by rw [op]; nofun, fun j m p e o => ?_⟩, ?_, y, ?_, _, one.1,
    st, _, rfl, ?_, ?_⟩
  · obtain ⟨m₀, m₁, e₀, e₁, -, -, -, same⟩ := p
    rw [eu] at e₀ e₁
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e₀)
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? e₁)
    have := g₁.symm.trans ((congrArg (fun f => (f 0).1) same).trans (a₂ (by omega)).2)
    simpa using congrFun this 0
  · have m : u.note ∈ w.runs.map (·.note) := by rw [eu]; exact List.mem_singleton.2 rfl
    refine ⟨_, m, _, m, 0, 1, by rw [(a₂ (by omega)).1]; rfl, by rw [d₁]; rfl, fun same => ?_, ?_⟩
    · simp only [Keygen.Bound.hashed, runInput, List.append_cancel_left_eq, Honest.flat3, helloBytes, (a₂ (by omega)).2, g₁,
        List.append_assoc] at same
      have := congrArg read32 same
      rw [read32_str32, read32_str32] at this
      simpa using congrFun this 0
    · simp only [Keygen.Bound.hashed, runInput, List.append_assoc]
      exact congrArg _ (flat _ _)
  · simp only [kept, Keygen.Bound.World.plain, eu, List.map_cons, List.getElem?_cons_zero, Option.bind_some] at hy ⊢
    rw [show u.phase 0 = z.phase 0 from au.2.2.1]; exact hy
  · rw [s₁] at a
    rw [a.2.2 rfl, Option.map_some]
    refine congrArg some (Eq.trans ?_ (congrFun (congrArg Keys.piece (Joined.Witness.keyAt_congr
      (Joined.Witness.record_all (C := C.toOutside) (T := T) (c := 2) (n := n) (cs := cs) coins).symm _)) 2).symm)
    simp only [Keygen.Honest.Session.share, Keygen.Honest.sessionOf, Equiv.apply_symm_apply]
    rw [update_of_ne (by decide)]
    exact update_self ..
  · rw [s₁] at a
    exact congrArg str32 (a.1.keys 2 (by rw [(Honest.At.facts (s := 10) a).1]; decide))

end Refine.Nunatak.Joined.Bound.Witness
