-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.AlgKeep`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatCode
import MoulinHelped.Counted.Proof.Programs.AlgVals
open Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

def names : List Output := [.key, .keyMask, .tieMask, .seedCoin, .quotient, .testBits, .macKeys, .tagTest, .part, .pad, .wideMask] ++
  (List.range 32).flatMap fun i => [.nonce i, .cross i, .noise i]
theorem mem_names {x : Output} : x ∈ names ↔ ∀ i, x = .nonce i ∨ x = .cross i ∨ x = .noise i → i < 32 := by
  cases x <;> simp [names]
def titled : _root_.Cost.Rep Output := fun x w => w = code x ∧ x ∈ names
theorem size_names : ∀ x ∈ names, (code x).size ≤ 10 := by decide +kernel
instance : _root_.Cost.Sub titled (sized 10) := ⟨fun x _ h => ⟨h.1, h.1 ▸ size_names x h.2⟩⟩
instance : Narrow' titled 10 := ⟨fun x _ h => h.1 ▸ size_names x h.2⟩
instance (priority := 390) {x : Output} [h : Ev E v x titled c m] : Ev E v x (sized 10) c m := h.as (Sub.out _)
theorem many_names : many titled 107 names (code names) :=
  have k : ∀ l : List Output, (∀ x ∈ l, x ∈ names) → many titled l.length l (code l) := fun l => by
    induction l with
    | nil => exact fun _ => many_nil.2 rfl
    | cons x l ih => exact fun h => many.cons ⟨rfl, h x (by simp)⟩ (ih fun y e => h y (by simp [e]))
  k names fun _ => id
theorem names_made : Made 1200 fun g => ∀ E v, Ev E v names (many titled 107) g 1200 :=
  have e : (code names).size ≤ 1200 := by decide +kernel
  ⟨quote (code names), fun E v => ⟨_, _, run_quote E v _, many_names, e⟩, (size_quote _).trans_le e⟩
variable {o o' : OutputShares}
instance {z : Held titled} : InUse z.a := ⟨mem_names.1 z.ok.2⟩
instance : Narrow' keep (2 ^ 38) := ⟨fun _ _ h => h.1⟩
instance : Blank keep 0 := ⟨by decide, fun _ _ => (get_zero _).symm ▸ Blank.out (r := vals) (x := 0)⟩
instance : Ev E v (0 : OutputShares) keep (.num 0) 1 := Ev.blank
abbrev eachName (c : Code) : Code := walk names_made.code (.num 0) (ap .put (.comp .snd .fst) (.pair .snd (atCell c)))
theorem ev_keep (h : ∀ x : Held titled, Ev E (pair v x.w) (o x.a) vals c m) :
    Ev E v o keep (eachName c) (107 * m + 2 ^ 13) :=
  ((names_made.spec E v).walk (x := ()) (s₀ := fun _ s => s = num 0) (m' := 1) (m'' := 3 + (1 + (5 + m + 1) + 1) + 1 + 20 + 1)
    (fun d s => s.size ≤ d.length * (2 ^ 30 + 40) + 1 ∧ ∀ x, if x ∈ d then vals (o x) (s.get (code x).path) else s.get (code x).path = num 0)
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => by subst e; exact ⟨by simp [Val.size], fun _ => by simp [get_zero]⟩)
    (fun d y t e u s g g' => (Ev.soFar (e := ()) (s := fun _ t => t = s) rfl).op .put
      ((ev_snd (x := ()) (r := fun _ t => t = u) rfl).two (h ⟨y, u, g⟩).atCell) fun s' _ e₁ ⟨u', z, e₂, e₃, p⟩ => by
        obtain rfl : s = s' := e₁.symm; obtain rfl : u = u' := e₃.symm; subst e₂
        have := size_put z (code y).path s; have := length_path (code y); have := size_names y g.2; have := p.1.2; have := g'.1
        refine ⟨⟨?_, fun x => ?_⟩, ?_⟩
        · simp only [Op.run, Val.fst, Val.snd, g.1, List.length_append, List.length_singleton, Nat.succ_mul]; omega
        · simp only [Op.run, Val.fst, Val.snd, g.1, get_put, Inj.out.eq_iff]
          by_cases q : x = y
          · subst q; simpa using p
          · simpa [q] using g'.2 x
        · simp only [Op.run, Val.fst, g.1]; omega)
    fun s g => ⟨g.1.trans (by decide +kernel), fun x e => by have := g.2 x; rwa [if_pos (mem_names.2 e.out)] at this⟩).le
    (by rw [show Nat.size 107 = 7 from rfl]; omega)

theorem addK : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both keep keep)), Ev E z.w (z.a.1 + z.a.2) keep g (45 * 2 ^ 33) :=
  ⟨_, fun _ z => (ev_keep fun x => Ev.want (e := z.a.1 x.a + z.a.2 x.a)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subK : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both keep keep)), Ev E z.w (z.a.1 - z.a.2) keep g (46 * 2 ^ 33) :=
  ⟨_, fun _ z => (ev_keep fun x => Ev.want (e := z.a.1 x.a - z.a.2 x.a)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem smulK : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both twin keep)), Ev E z.w (z.a.1 • z.a.2) keep g (2 ^ 42) :=
  ⟨_, fun _ z => (ev_keep fun x => Ev.want (e := z.a.1 • z.a.2 x.a)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem singleK : Made 100 fun g => ∀ E (z : Held (_root_.Cost.both titled vals)), Ev E z.w (Pi.single z.a.1 z.a.2 : OutputShares) keep g 40 :=
  ⟨ap .put (.num 0) .id, fun _ z => ⟨_, _, rfl, ⟨by
      have := size_put z.w.snd z.w.fst.path (num 0); have := length_path z.w.fst; have := Narrow'.out _ _ z.ok.1; have := z.ok.2.1.2
      show ((num 0).put z.w.fst.path z.w.snd).size ≤ _
      simp only [Val.size, Nat.size_zero] at *; omega, fun x _ => by
      show vals _ (((num 0).put z.w.fst.path z.w.snd).get _)
      simp only [z.ok.1.1, get_put, Inj.out.eq_iff, get_zero, Pi.single_apply]
      split_ifs; exacts [z.ok.2, Blank.out]⟩, by
      have := Narrow'.out _ _ z.ok.1; show Nat.size 0 + 1 + 1 + 1 + 2 * z.w.fst.size + 1 ≤ _; rw [Nat.size_zero]; omega⟩, by decide⟩
theorem updateK : Made 2000 fun g => ∀ E (z : Held (_root_.Cost.both keep (_root_.Cost.both titled vals))),
    Ev E z.w (Function.update z.a.1 z.a.2.1 z.a.2.2) keep g (2 ^ 14) :=
  ⟨_, fun _ z => (ev_keep fun x => by rw [Function.update_apply]; exact Ev.want).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
section
variable {x : Output} {y : Vals} {z : Twin}
instance [h : Ev E v o keep c m] [h' : Ev E v o' keep c' m'] :
    Ev E v (o + o') keep (.comp addK.code (.pair c c')) (m + m' + 1 + 45 * 2 ^ 33 + 1) := call2 (f := (· + ·)) (addK.spec E) h h'
instance {r} [h : Ev E v z r c m] [_root_.Cost.Sub r twin] [h' : Ev E v o keep c' m'] :
    Ev E v (z • o) keep (.comp smulK.code (.pair c c')) (m + m' + 1 + 2 ^ 42 + 1) := call2 (f := (· • ·)) (smulK.spec E) h h'
instance : Adds keep keep addK.code (45 * 2 ^ 33) := ⟨inferInstance, Blank.out, addK.spec⟩
instance {e : ∀ a b : Output, PLift (Decidable (a = b))} {r} [h : Ev E v x titled c m] [h' : Ev E v y r c' m'] [_root_.Cost.Sub r vals] :
    Ev E v (@Pi.single Output (fun _ => Vals) _ (fun a b => (e a b).down) x y) keep (.comp singleK.code (.pair c c')) (m + m' + 1 + 40 + 1) := by
  convert call2 (f := fun x y => (Pi.single x y : OutputShares)) (singleK.spec E) h h'
instance (priority := 1100) {e : ∀ a b : Output, PLift (Decidable (a = b))} {r} [h : Ev E v o keep c m] [h' : Ev E v x titled c' m']
    [h'' : Ev E v y r c'' m''] [p : _root_.Cost.Sub r vals] : Ev E v (@Function.update Output _ (fun a b => (e a b).down) o x y) keep
      (.comp updateK.code (.pair c (.pair c' c''))) (m + (m' + m'' + 1) + 1 + 2 ^ 14 + 1) := by
  convert call2 (f := fun o (y : Output × Vals) => Function.update o y.1 y.2) (updateK.spec E) h (ev_pair h' (h''.as (p.out _)))
end

instance : Ev E v Output.key titled (.num 0) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.keyMask titled (.num 1) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.tieMask titled (.num 2) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.seedCoin titled (.num 3) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.quotient titled (.num 4) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.testBits titled (.num 5) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.macKeys titled (.num 6) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.tagTest titled (.num 7) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.part titled (.num 8) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.pad titled (.num 9) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
instance : Ev E v Output.wideMask titled (.num 10) 5 := ⟨_, _, rfl, ⟨rfl, by simp [mem_names]⟩, by decide⟩
theorem ev_nx (h : Ev E v n (sized a) c m) (e : n < 32) : Ev E v (Output.nonce n) titled (.pair (.num 0) c) (3 + m + 1) :=
  ((ev_num 0 3).two h).as fun _ ⟨_, _, e₀, p, p'⟩ => ⟨by rw [e₀, p.1, p'.1]; rfl, by simpa [mem_names] using e⟩
instance [h : Up E v n N c m] [e : Le N 31] : Ev E v (Output.nonce n) titled (.pair (.num 0) c) (3 + m + 1) :=
  ev_nx (h.ev.as fun _ => upto_sized) (Nat.lt_succ_of_le (h.ev.most.trans e.out))
instance (priority := 900) [h : Ev E v n (sized a) c m] : Ev E v (Output.nonce n) (sized (a + 4)) (.pair (.num 0) c) (3 + m + 1) :=
  ((ev_num 0 3).two h).as fun _ ⟨_, _, e₀, p, p'⟩ => ⟨by rw [e₀, p.1, p'.1]; rfl, by
    have := p.2; have := p'.2; rw [e₀, Val.size]; omega⟩
instance (priority := 900) [h : Ev E v n (sized a) c m] : Ev E v (Output.cross n) (sized (a + 4)) (.pair (.num 1) c) (3 + m + 1) :=
  ((ev_num 1 3).two h).as fun _ ⟨_, _, e₀, p, p'⟩ => ⟨by rw [e₀, p.1, p'.1]; rfl, by
    have := p.2; have := p'.2; rw [e₀, Val.size]; omega⟩
theorem ev_coin (h : Ev E v n (sized a) c m) (e : n < 32) : Ev E v (Output.noise n) titled (.pair (.num 2) c) (3 + m + 1) :=
  ((ev_num 2 3).two h).as fun _ ⟨_, _, e₀, p, p'⟩ => ⟨by rw [e₀, p.1, p'.1]; rfl, by simpa [mem_names] using e⟩
instance (priority := 900) [h : Ev E v n (sized a) c m] : Ev E v (Output.noise n) (sized (a + 4)) (.pair (.num 2) c) (3 + m + 1) :=
  ((ev_num 2 3).two h).as fun _ ⟨_, _, e₀, p, p'⟩ => ⟨by rw [e₀, p.1, p'.1]; rfl, by
    have := p.2; have := p'.2; rw [e₀, Val.size]; omega⟩
end MoulinHelped.Adaptive.Code
