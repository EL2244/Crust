import MoulinMajority.Sealed.OnBytes.Moves.Tables.Labels
/-! # The spelling of each atom -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}
open MoulinMajority.Byte
set_option exponentiation.threshold 2100
variable (T : Site) (w : Pinned G) (top : Made → Bytes)
/-- The parts end as those of a sealed task. -/
def Sealed (parts : List Bytes) (row : List Dig) : Prop := Brief (parts ++ row.map List.ofFn) ∧ parts.getLast? = some (text "sealed")
def Atom.spell : Atom G → Spelt
  | whole (.hash (.rid parts row)) => if Sealed parts row then .h "rid" (parts ++ row.map List.ofFn) else .h "cohort" [T.bytes w.1 (parts.headD []).length]
  | whole (.hash (.view th common row)) => .h "view" [List.ofFn th, common, row.flatMap List.ofFn]
  | whole (.hash (.next th common)) => .h "view" [List.ofFn th, common.map (Fin.ofNat 256)]
  | whole (.hash (.opening th ts msg)) => .h "sign" [List.ofFn th, counted ts, msg]
  | whole (.hash (.part y)) => .x "private" [y]
  | whole (.keyed k (.run rid n)) => .p (List.ofFn k) "run" [List.ofFn rid, (both n).1, (both n).2]
  | whole (.keyed k (.echo n th (.inl y))) => .p (List.ofFn k) "echo" [y.1, (both n).1, (both n).2, List.ofFn th, y.2]
  | whole (.keyed k (.mark l n v)) => .p (List.ofFn k) l.tag [(two n).1, (two n).2, List.ofFn v]
  | whole (.draw hedge s) => .p (List.ofFn hedge) "sealed draw" [[.ofNat 256 (s.1 / 2 ^ 64), .ofNat 256 (s.1 / 2 ^ 72)], le 8 (s.1 % 2 ^ 64), List.ofFn s.2]
  | whole (.nonce dr i p) => .p (List.ofFn dr) "sealed nonce" [w.1 i, le 8 p]
  | whole (.secret dr i p) => .p (List.ofFn dr) "sealed secret" [w.1 i, le 8 p]
  | whole (.seeds sv th n) => .p (List.ofFn sv) "sealed seed" [List.ofFn th, le 2 n]
  | whole (.bindKey rk rid n) => .x "key" [List.ofFn rk, List.ofFn rid, (two n).1, (two n).2]
  | whole (.bindSeed seed nonce n c) => .x "seed" [List.ofFn seed, List.ofFn nonce, le 2 n, le 2 c]
  | whole (.markHash v a b y) => .x "sealed tag hash" [List.ofFn v, le 2 a, le 2 b, List.ofFn y]
  | whole (.cover l sum v n) => .x l.stream [List.ofFn sum, List.ofFn v, le 2 n]
  | whole (.audit rid word) => .x "audit" [List.ofFn rid, word]
  | stream rk n (.point d) h => .x "point" [List.ofFn rk, (two n).1, (two n).2, text (if d then "kept" else "plain"), le 8 (modulus h)]
  | stream rk n (.deal d) h => .x "deal" [List.ofFn rk, (two n).1, (two n).2, text (if d then "kept" else "plain"), le 8 (modulus h)]
  | stream rk n (.opening k) _ => .x "show pad" [List.ofFn rk, (two n).1, (two n).2, le 2 k]
  | stream rk n .rounding h => .x (if h then "field pad" else "round pad") [List.ofFn rk, (two n).1, (two n).2, le 2 0]
  | dither seed rid salt n c j => .x "dither" [List.ofFn seed, List.ofFn rid, List.ofFn salt, le 2 n, le 2 c, le 2 j]
  | more (.half k a b (m, c, c')) => let R := G.members m.new; let y := if (a < b ↔ number R a < number R b) then (c, c') else (c', c)
    .p (List.ofFn k) "pair" (if m.old = m.new then [le 1 (G.point a), le 1 (G.point b), w.cx m.old, List.ofFn c, List.ofFn c']
      else [le 2 (number R a), le 2 (number R b), top m ++ m.cx, List.ofFn y.1, List.ofFn y.2])
  | more (.coins sv d i j) => .p (List.ofFn sv) "sealed coins" [encode d.parts, le 2 (number d.t.receivers i), le 2 (number d.t.receivers j), w.1 j]
  | more (.source seed) => .x "source" [List.ofFn seed, [], le 8 3]
  | more (.context parts ..) => .h "task" parts
  | wide key j => .x "draw" [List.ofFn key, text "wide", le 2 j]
  | pad k rid n h => .p (List.ofFn k) "pad" [List.ofFn rid, (both n).1, (both n).2, le 8 (modulus h)]
  | _ => .h "" []
def Atom.Ok : Atom G → Prop
  | whole (.hash (.rid parts row)) => let ρ := (parts.headD []).length
    Sealed parts row ∨ ¬ Sealed parts row ∧ parts = [List.replicate ρ 0] ∧ row = [] ∧ (G.members ρ).Nonempty ∧ Brief [T.bytes w.1 ρ]
  | whole (.hash (.view _ common row)) => Brief [common, row.flatMap List.ofFn]
  | whole (.hash (.next _ common)) => Brief [common.map (Fin.ofNat 256)] ∧ ∀ n ∈ common, n < 256
  | whole (.hash (.opening _ ts msg)) => Brief [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256
  | whole (.hash (.part y)) => Brief [y]
  | whole (.keyed _ (.run _ n)) | pad _ _ n _ => (inParts n).isSome
  | whole (.keyed _ (.echo n _ (.inl y))) => Brief [y.1, y.2] ∧ (inParts n).isSome
  | whole (.keyed _ (.mark _ n _)) | whole (.bindKey _ _ n) => (inTwo n).isSome
  | whole (.draw _ s) => s.1 < 2 ^ 80
  | whole (.nonce _ i p) | whole (.secret _ i p) => Brief [w.1 i] ∧ p < 2 ^ 64
  | whole (.seeds _ _ n) | whole (.bindSeed _ _ n _) | whole (.cover _ _ _ n) | dither _ _ _ n _ _ => n < 2 ^ 16
  | whole (.markHash _ a b _) => a < 2 ^ 16 ∧ b < 2 ^ 16
  | whole (.audit _ word) => Brief [word]
  | stream _ n (.point _) _ | stream _ n (.deal _) _ | stream _ n (.opening _) false | stream _ n .rounding _ => Placed n
  | more (.half _ a b (m, _, _)) => let R := G.members m.new; let S := G.members m.old ∪ R
    m.old = m.new ∧ m.cx = [] ∧ a ∈ R ∧ b ∈ R ∧ Brief [w.cx m.old] ∨
      m.old ≠ m.new ∧ m.cx.length = 62 ∧ a ∈ S ∧ b ∈ S ∧ (G.members m.old).Nonempty ∧ R.Nonempty ∧ (top m).length = 2
  | more (.coins _ d i j) => Names w.cx d.t d.parts ∧ i ∈ everyone d.t ∧ j ∈ everyone d.t ∧ Brief [w.1 j]
  | more (.source _) | wide .. => True
  | more (.context parts ρ ρ') => ∃ S key, key.committee = ρ ∧ Names (G := G) w.cx (.reshare S key ρ') parts
  | _ => False
variable {T w top}
theorem stream_input {rk n u h f} (e : streamIn (G := G) rk n u h = some f) : Placed n ∧ ∃ y, StreamId.input (u, h, 0, 0) = some y ∧
    f = xofIn y.1 (List.ofFn rk :: (two n).1 :: (two n).2 :: y.2.drop 2) := by
  rcases n with ⟨a | a, b | b⟩ <;> simp only [streamIn] at e <;> try cases e
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e
  have t : two (G := G) (.inl a, .inl b) = (le 2 (Fin.ofNat (2 ^ 16) a), le 2 (Fin.ofNat (2 ^ 16) b)) := by
    simp only [two, inTwo, Fin.val_ofNat]; rw [if_pos ⟨by omega, by omega⟩, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  refine ⟨⟨a, b, rfl, c⟩, ?_⟩
  rw [t]
  rcases u with _ | _ | _ | _ | _ <;> cases h <;> cases e <;> exact ⟨_, rfl, rfl⟩
theorem Atom.of_input {a : Atom G} {f} (e : a.input T w.1 w.cx top = some f) : a.Ok T w top ∧ (a.spell T w top).fn = f := by
  rcases a with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  case whole.hash.rid parts row =>
    simp only [Atom.input, Site.input] at e
    by_cases c : Sealed parts row
    · erw [if_pos c] at e; exact ⟨.inl c, by rw [Atom.spell, if_pos c]; exact Option.some.inj e⟩
    · erw [if_neg c] at e; exact ⟨.inr ⟨c, (ite_some e).1⟩, by rw [Atom.spell, if_neg c]; exact (ite_some e).2⟩
  case whole.keyed.echo.inl => obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e; exact ⟨⟨c, (map_some e).1⟩, (map_some e).2⟩
  case more.half k a b cx ρ ρ' c c' =>
    simp only [Atom.input, further] at e
    by_cases u : ρ = ρ'
    · rw [if_pos u] at e; exact ⟨.inl ⟨u, (ite_some e).1⟩, by simp only [Atom.spell, if_pos u]; exact (ite_some e).2⟩
    · rw [if_neg u] at e; exact ⟨.inr ⟨u, (ite_some e).1⟩, by simp only [Atom.spell, if_neg u]; exact (ite_some e).2⟩
  all_goals first | exact ite_some e | exact map_some e | (cases e; done) | exact ⟨trivial, Option.some.inj e⟩ |
    (obtain ⟨p, y, u, rfl⟩ := stream_input e; cases u <;> exact ⟨p, rfl⟩)
theorem cx_short (ρ) : (w.cx ρ).length ≤ 64 := by unfold Pinned.cx; split_ifs <;> simp
theorem Atom.good {a : Atom G} (h : a.Ok T w top) : (a.spell T w top).Good := by
  have t (d : Bool) : (text (if d then "kept" else "plain")).length ≤ 5 := by cases d <;> decide +kernel
  have five : (text "wide").length = 4 := by decide +kernel
  have b₁ (n : Labels G) := (both_short n).1; have b₂ (n : Labels G) := (both_short n).2
  have t₁ (n : Labels G) := (two_short n).1; have t₂ (n : Labels G) := (two_short n).2
  have up {n m : ℕ} (h : n ≤ m) (u : m ≤ 5) : n < 2 ^ 64 := by omega
  rcases a with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  case whole.hash.rid parts row =>
    rw [Atom.spell]; split_ifs with c
    exacts [⟨by decide +kernel, c.1⟩, ⟨by decide +kernel, (h.resolve_left c).2.2.2.2⟩]
  case more.context => obtain ⟨_, _, -, h⟩ := h; exact ⟨by decide +kernel, h.1⟩
  case more.coins => exact ⟨by decide +kernel, by simp, by
    have a := h.1.2.1.2; have b := h.2.2.2.2
    simp only [List.forall_mem_cons, le_length, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a b ⊢
    exact ⟨a, by norm_num, by norm_num, b⟩⟩
  case more.half k a b cx ρ ρ' c c' =>
    have := cx_short (w := w) ρ
    refine ⟨by decide +kernel, ?_⟩
    dsimp only; split_ifs with u <;> refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    all_goals simp only [List.forall_mem_cons, le_length, List.length_ofFn, List.length_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    · omega
    all_goals have := h.resolve_left fun v => u v.1; dsimp only at this; omega
  all_goals first | exact h.elim | refine ⟨by decide +kernel, by simp, ?_⟩
  all_goals
    simp only [Atom.Ok, Brief, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and] at h
    simp only [List.forall_mem_cons, List.length_ofFn, le_length, counted_length, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      List.length_cons, List.length_nil, five, up (b₁ _) (by decide), up (b₂ _) (by decide), up (t₁ _) (by decide), up (t₂ _) (by decide), up (t _) le_rfl, true_and]
    try omega
def Spelt.rank : Spelt → ℕ
  | h w l => if w = "view" ∧ l.length = 2 then 35 else if w = "cohort" then 0 else words.idxOf w
  | x w _ | p _ w _ => words.idxOf w
def Atom.rank : Atom G → ℕ
  | whole (.hash (.rid ..)) => 0 | whole (.hash (.view ..)) => 1 | whole (.hash (.next ..)) => 35 | whole (.hash (.opening ..)) => 2
  | whole (.hash (.part _)) => 3 | whole (.keyed _ (.run ..)) => 4 | whole (.keyed _ (.echo ..)) => 5
  | whole (.keyed _ (.mark .view ..)) => 6 | whole (.keyed _ (.mark .failed ..)) => 7 | whole (.draw ..) => 8 | whole (.nonce ..) => 9
  | whole (.secret ..) => 10 | whole (.seeds ..) => 11 | whole (.bindKey ..) => 12 | whole (.bindSeed ..) => 13 | whole (.markHash ..) => 14
  | whole (.cover .view ..) => 15 | whole (.cover .failed ..) => 16 | whole (.audit ..) => 17 | stream _ _ (.point _) _ => 18
  | stream _ _ (.deal _) _ => 19 | stream _ _ (.opening _) _ => 20 | stream _ _ .rounding false => 21 | stream _ _ .rounding true => 22
  | dither .. => 23 | more (.context ..) => 25 | more (.half ..) => 26 | more (.coins ..) => 27 | more (.source _) => 28 | wide .. => 29 | pad .. => 30 | _ => 40
theorem Atom.rank_eq {a : Atom G} (h : a.Ok T w top) : (a.spell T w top).rank = a.rank := by
  rcases a with ((_ | _ | _ | _ | _) | ⟨_, _ | ⟨_, _, ⟨_, _⟩ | _⟩ | ⟨_ | _, _, _⟩⟩ | ⟨_, _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _, _, _, _⟩ | _) | ⟨_, _, _ | _ | _ | _ | _, _ | _⟩ | _ |
    (⟨_, _, _, ⟨_, _, _⟩, _, _⟩ | ⟨_, ⟨_, _⟩, _, _⟩ | _ | _ | _ | _) | _ | _
  case whole.hash.rid => rw [Atom.spell]; split_ifs <;> simp [Spelt.rank, Atom.rank, words]
  case more.context => simp only [Atom.spell, Spelt.rank, Atom.rank]; simp; decide +kernel
  all_goals first | exact h.elim | (simp only [Atom.spell, Spelt.rank, Atom.rank, Label.tag, Label.stream, List.length_cons, List.length_nil]; first | decide +kernel | (simp; decide +kernel))
theorem purpose_inj {s s' : ℕ} (h : s < 2 ^ 80) (h' : s' < 2 ^ 80) (e : Fin.ofNat 256 (s / 2 ^ 64) = Fin.ofNat 256 (s' / 2 ^ 64))
    (e₁ : Fin.ofNat 256 (s / 2 ^ 72) = Fin.ofNat 256 (s' / 2 ^ 72)) (e' : le 8 (s % 2 ^ 64) = le 8 (s' % 2 ^ 64)) : s = s' := by
  have a := congrArg Fin.val e; have c := congrArg Fin.val e₁; have b := le_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) e'
  simp only [Fin.val_ofNat] at a c; omega
theorem xor_left {a b c : Fin 256} (e : a ^^^ c = b ^^^ c) : a = b := by
  have v (x : Fin 256) : (x ^^^ c).val = x.val ^^^ c.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 c.2)
  have := congrArg Fin.val e
  rw [v, v] at this
  exact Fin.ext (by simpa [Nat.xor_assoc] using congrArg (· ^^^ c.val) this)
end MoulinMajority.Sealed.OnBytes.Moves.Making
