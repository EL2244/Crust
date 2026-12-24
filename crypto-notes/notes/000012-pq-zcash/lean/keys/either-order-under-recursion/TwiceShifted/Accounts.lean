/-! The link relation, the row relation and the case analysis of Theorem (accounts) in Appendix B, with instances on free terms. -/
namespace TwiceShifted
inductive Call (W : Type)
  | cell (rk z : W) | rk (γ o : W) (os : List W) | range (ζ : W) (lo hi : Nat) | own (α β : W)
  | pol (t : Nat) (rt x : W) | node (x y : W) | seat (w lk : W) | lk (κ h : W)
  | kd (t₁ : W) | kw (kd₀ kd₁ : W) | item (A m prev : W) | mu (kd : W) (n : Bool) (φ bw : W)
open Call
/-- eqn h t₁: a witness of the link equation is at hand. sig t₁ μ: a witness of the signature relation is at hand. headTest: heads must be group 0. -/
structure Sys (W : Type) where
  H : Call W → W
  zero : W
  C : Call W → Prop
  (eqn sig : W → W → Prop)
  headTest : Bool
variable {W : Type} (S : Sys W)
structure Clean : Prop where
  inj : ∀ {a b}, S.C a → S.C b → S.H a = S.H b → a = b
  nz : ∀ {a}, S.C a → S.H a ≠ S.zero
def Is (w : W) (c : Call W) : Prop := S.C c ∧ w = S.H c
inductive Path : Nat → Nat → W → W → Prop
  | here {w} : Path 0 0 w w
  | left {k p w x y r} : Path k p w x → Is S r (node x y) → Path (k + 1) p w r
  | right {k p w x y r} : Path k p w y → Is S r (node x y) → Path (k + 1) (p + 2 ^ k) w r
/-- r is the root of the tree of depth k over f 0, f 1, ..., in which an empty subtree is 0 -/
inductive Tree : Nat → (Nat → W) → W → Prop
  | leaf {f} : Tree 0 f (f 0)
  | empty {k f} : Tree k f S.zero
  | node {k f x y r} : Tree k f x → Tree k (fun i => f (i + 2 ^ k)) y → Is S r (node x y) → Tree (k + 1) f r
/-- the word w is a seat word on the top bits h -/
def SeatOn (w h : W) : Prop := ∃ u l κ, Is S w (seat u l) ∧ Is S l (lk κ h)
/-- A opens to the range, with its first commitment to α. (Asking less of the other commitments only allows more.) -/
def Opens (A α : W) (lo hi : Nat) : Prop := ∃ r z γ ζ o os β, Is S A (cell r z) ∧ Is S r (rk γ o os) ∧ Is S γ (range ζ lo hi) ∧ Is S o (own α β)
/-- w = kw for the shifted keys key false, key true, with digests dig -/
def Keys (w : W) (key dig : Bool → W) : Prop := Is S w (kw (dig false) (dig true)) ∧ ∀ n, Is S (dig n) (kd (key n))
/-- the link relation of group j, with word A, predecessor prev and extra word cc -/
def Link (j : Nat) (A prev cc : W) : Prop := ∃ α t rt x lo hi, Opens S A α lo hi ∧ Is S α (pol t rt x) ∧ 1 ≤ t ∧ t ≤ 2 ∧ lo ≤ j ∧ j < hi ∧
  (((S.headTest → j = 0) ∧ j = lo ∧ ∃ key dig, Keys S cc key dig ∧ ∃ s : List Nat, s.Nodup ∧ t ≤ s.length ∧ ∀ p ∈ s, ∃ w h n, Path S 4 p w rt ∧ SeatOn S w h ∧ S.eqn h (key n)) ∨
    lo < j ∧ Opens S prev α lo hi ∧ cc = S.zero)
/-- the row relation -/
def Rows (w φ : W) : Prop := ∃ key dig bw, Keys S w key dig ∧ ∀ n, ∃ μ, Is S μ (mu (dig n) n φ bw) ∧ S.sig (key n) μ
/-- c groups with words A j and extra words cc j, sighash m. -/
def Accepted (c : Nat) (A cc : Nat → W) (m : W) : Prop := (∀ j < c, Link S j (A j) (A (if j = 0 then c - 1 else j - 1)) (cc j)) ∧ ∃ φ, Is S φ (item (A 0) m (A (c - 1))) ∧ Rows S (cc 0) φ
/-- An approval under the key h: the device rebuilt group 0 on its account, and φ. -/
structure Log where
  (h α m A₀ prev φ : W)
  hi : Nat
  group : Opens S A₀ α 0 hi
  item : Is S φ (item A₀ m prev)
/-- the digests on which trials follow the approval g -/
def Log.Runs {S : Sys W} (g : Log S) (μ : W) : Prop := ∃ d n bw, Is S μ (mu d n g.φ bw)
variable {S}
theorem Is.eq (c : Clean S) {w a b} (h : Is S w a) (g : Is S w b) : a = b := c.inj h.1 g.1 (h.2.symm.trans g.2)
theorem Opens.eq (c : Clean S) {A α α' lo lo' hi hi'} (h : Opens S A α lo hi) (g : Opens S A α' lo' hi') : α = α' ∧ lo = lo' ∧ hi = hi' := by
  obtain ⟨_, _, _, _, _, _, _, a, b, d, e⟩ := h; obtain ⟨_, _, _, _, _, _, _, a', b', d', e'⟩ := g
  cases a.eq c a'; cases b.eq c b'; cases d.eq c d'; cases e.eq c e'; exact ⟨rfl, rfl, rfl⟩
theorem Path.leaf_eq (c : Clean S) {k p w r} (h : Path S k p w r) (nz : w ≠ S.zero) : ∀ {f}, Tree S k f r → w = f p := by
  induction h with
  | here => intro _ t; generalize e : 0 = k at t; cases t <;> first | rfl | exact (nz rfl).elim | cases e
  | left _ e i =>
    intro _ t; cases t with
    | node a _ g => cases g.eq c e; exact i nz a
    | empty => exact (c.nz e.1 e.2.symm).elim
  | right _ e i =>
    intro _ t; cases t with
    | node _ a g => cases g.eq c e; exact i nz a
    | empty => exact (c.nz e.1 e.2.symm).elim
/-- With the test on heads, or with zeros for the later extra words, every group opens to the account and range of group 0. -/
theorem one_range (c : Clean S) {n A cc m} (test : S.headTest ∨ ∀ j, cc (j + 1) = S.zero) (acc : Accepted S n A cc m) : ∀ j < n, ∀ {α lo hi}, Opens S (A j) α lo hi → j < hi ∧ Opens S (A 0) α lo hi := by
  intro j
  induction j with
  | zero => intro z _ _ _ o; obtain ⟨_, _, _, _, _, _, o', _, _, _, _, h, _⟩ := acc.1 0 z; exact ⟨(o.eq c o').2.2 ▸ h, o⟩
  | succ j i =>
    intro z _ _ _ o
    obtain ⟨_, _, _, _, _, _, o', _, _, _, _, h, ⟨e, _, _, _, k, _⟩ | ⟨_, p, _⟩⟩ := acc.1 _ z
    · exact test.elim (fun t => nomatch e t) fun t => (c.nz k.1.1 (k.1.2.symm.trans (t j))).elim
    · obtain ⟨rfl, rfl, rfl⟩ := o.eq c o'; exact ⟨h, (i (by omega) (by simpa using p)).2⟩
/-- Theorem (accounts), without collisions, and with the test on heads or zeros for the later extra words. Group l opens the account α, enrolled on the words f. If fewer than t seats are malicious or logged (α, m, hi),
    then some unopened key has a link to a shifted key that signed a digest on which the key ran no trial. -/
theorem accounts (c : Clean S) {n A cc m l α lo hi t rt x f} {unopened : W → Prop} {logged : Log S → Prop} (test : S.headTest ∨ ∀ j, cc (j + 1) = S.zero)
    (acc : Accepted S n A cc m) (hl : l < n) (grp : Opens S (A l) α lo hi) (account : Is S α (pol t rt x)) (enrolled : Tree S 4 f rt)
    (short : ∀ s : List Nat, s.Nodup → t ≤ s.length → ¬ ∀ p ∈ s, (f p ≠ S.zero ∧ ∀ h, unopened h → ¬ SeatOn S (f p) h) ∨ ∃ g, logged g ∧ SeatOn S (f p) g.h ∧ g.α = α ∧ g.m = m ∧ g.hi = hi) :
    ∃ h t₁ μ, unopened h ∧ S.eqn h t₁ ∧ S.sig t₁ μ ∧ ∀ g, logged g → g.h = h → ¬ g.Runs μ := by
  have o := (one_range c test acc l hl grp).2
  obtain ⟨links, φ, hφ, key', dig', bw, keys', rows⟩ := acc
  obtain ⟨_, _, _, _, _, _, o', a, _, _, le, _, ⟨_, e, key, dig, keys, s, nd, len, all⟩ | ⟨lt, _⟩⟩ := links 0 (by omega)
  case inr => omega
  obtain ⟨rfl, rfl, rfl⟩ := o.eq c o'; cases a.eq c account; subst e
  refine Classical.byContradiction fun no => short s nd len fun p z => Classical.byContradiction fun bad => no ?_
  obtain ⟨w, h, r, path, st, eq⟩ := all p z
  have ⟨_, _, _, s1, s2⟩ := st
  have nz : w ≠ S.zero := fun e => c.nz s1.1 (s1.2.symm.trans e)
  cases path.leaf_eq c nz enrolled
  have un : unopened h := Classical.byContradiction fun q => bad (.inl ⟨nz, fun _ u ⟨_, _, _, s3, s4⟩ => by cases s3.eq c s1; cases s4.eq c s2; exact q u⟩)
  obtain ⟨μ, hμ, sg⟩ := rows r
  have d : dig r = dig' r := by have q := keys.1.eq c keys'.1; injection q; cases r <;> assumption
  have k : key r = key' r := by have q := (keys.2 r).eq c (d ▸ keys'.2 r); injection q
  refine ⟨h, key r, μ, un, eq, k ▸ sg, fun g lg e ⟨_, _, _, run⟩ => bad (.inr ⟨g, lg, e ▸ st, ?_⟩)⟩
  have q := run.eq c hμ; injection q with _ _ q _
  have q := g.item.eq c (q ▸ hφ); injection q with q1 q2 _
  have := g.group.eq c (q1 ▸ o); exact ⟨this.1, q2, this.2.2⟩

/-! Free terms. The accounts `acct 1 v` have the key 11, and `acct 2 v` the key 12, where v is the third input of the account. Each key can be linked to the shifted key with 10 added, and 30 is a dummy. -/
inductive Tm | zero | atom (n : Nat) | hash (c : Call Tm)
open Tm
def free (sig : Tm → Tm → Prop) (test : Bool) : Sys Tm := ⟨hash, zero, fun _ => True, fun h t => ∃ n, h = atom n ∧ t = atom (n + 10), sig, test⟩
theorem clean {a b} : Clean (free a b) := ⟨fun _ _ h => Tm.hash.inj h, nofun⟩
theorem is {a b} (x) : Is (free a b) (hash x) x := ⟨trivial, rfl⟩
def sw (i : Nat) := hash (seat (atom 0) (hash (lk (atom 0) (atom (10 + i)))))
def rt (i : Nat) := hash (node (hash (node (hash (node (hash (node (sw i) zero)) zero)) zero)) zero)
def acct (i v : Nat) := hash (pol 1 (rt i) (atom v))
def grp (i v lo hi : Nat) := hash (cell (hash (rk (hash (range (atom 1) lo hi)) (hash (own (acct i v) (atom 2))) [])) (atom 3))
def key (i : Nat) (n : Bool) := if n then atom 30 else atom (20 + i)
def kwOf (i : Nat) := hash (kw (hash (kd (key i false))) (hash (kd (key i true))))
section
variable {a : Tm → Tm → Prop} {b : Bool}
theorem opens {i v lo hi} : Opens (free a b) (grp i v lo hi) (acct i v) lo hi := ⟨_, _, _, _, _, _, _, is _, is _, is _, is _⟩
theorem enrolled {i} : Tree (free a b) 4 (fun p => if p = 0 then sw i else zero) (rt i) :=
  .node (.node (.node (.node .leaf .empty (is _)) .empty (is _)) .empty (is _)) .empty (is _)
theorem keys {i} : Keys (free a b) (kwOf i) (key i) fun n => hash (kd (key i n)) := ⟨is _, fun _ => is _⟩
theorem head {i v j hi prev} (h : j < hi) (t : b → j = 0) : Link (free a b) j (grp i v j hi) prev (kwOf i) :=
  ⟨_, _, _, _, _, _, opens, is _, by omega, by omega, by omega, h, .inl ⟨t, rfl, _, _, keys, [0], by simp, by simp, fun _ z => List.mem_singleton.1 z ▸
    ⟨_, _, false, .left (.left (.left (.left .here (is _)) (is _)) (is _)) (is _), ⟨_, _, _, is _, is _⟩, 10 + i, rfl, by simp [key]; omega⟩⟩⟩
theorem rows {i φ} (h : ∀ n d, a (key i n) (hash (mu d n φ zero))) : Rows (free a b) (kwOf i) φ := ⟨_, _, zero, keys, fun n => ⟨_, is _, h n _⟩⟩
end
/-- signatures under the dummy and under the shifted key of account i -/
def signs (i : Nat) (t _μ : Tm) : Prop := t = atom 30 ∨ t = atom (20 + i)
theorem signs_key {i} (n μ) : signs i (key i n) μ := by cases n <;> simp [signs, key]
/-- Two groups of account 1, a head and a follower, are accepted with its rows. With nothing logged, this meets all hypotheses of accounts. -/
theorem two_groups : Accepted (free (signs 1) true) 2 (fun _ => grp 1 0 0 2) (fun j => if j = 0 then kwOf 1 else zero) (atom 4) :=
  ⟨fun | 0, _ => head (by omega) fun _ => rfl | 1, _ => ⟨_, _, _, _, _, _, opens, is _, by omega, by omega, by omega, by omega, .inr ⟨by omega, opens, rfl⟩⟩, _, is _, rows fun n _ => signs_key n _⟩
/-- A thief that signs only for account 2 cannot spend from account 1 in any group. -/
theorem thief_fails {n A cc m l v lo hi} (hl : l < n) (g : Opens (free (signs 2) true) (A l) (acct 1 v) lo hi) : ¬ Accepted (free (signs 2) true) n A cc m := fun acc => by
  obtain ⟨_, _, _, rfl, ⟨_, e, rfl⟩, s, -⟩ := accounts (unopened := (· = atom 11)) (logged := fun _ => False) clean (.inl rfl) acc hl g (is _) enrolled fun s _ len all => by
    obtain _ | ⟨p, s⟩ := s
    · cases len
    obtain ⟨nz, bad⟩ | ⟨_, ⟨⟩, _⟩ := all p (.head _)
    by_cases z : p = 0
    · subst z; exact bad _ rfl ⟨_, _, _, is _, is _⟩
    · exact nz (ite_eq_right z)
  cases e; rcases s with s | s <;> cases s
/-- Without the test on heads, and with the later extra words left free, it can. -/
theorem second_head : Accepted (free (signs 2) false) 2 (fun j => if j = 0 then grp 2 0 0 1 else grp 1 0 1 2) (fun j => if j = 0 then kwOf 2 else kwOf 1) (atom 4) :=
  ⟨fun | 0, _ => head (by omega) nofun | 1, _ => head (i := 1) (j := 1) (by omega) nofun, _, is _, rows fun n _ => signs_key n _⟩
/-- signatures under the dummy, and under the shifted key of 11 on the digests of one payment from `acct 1 0` -/
def approved (t μ : Tm) : Prop := t = atom 30 ∨ t = atom 21 ∧ ∃ d n bw, μ = hash (mu d n (hash (item (grp 1 0 0 1) (atom 4) (grp 1 0 0 1))) bw)
/-- The key 11 has a seat in two accounts that differ only in the third input, and approves a payment from the first. That payment is accepted.
    No transaction with a group on the second account is accepted, whatever its other groups. -/
theorem sibling_fails : Accepted (free approved true) 1 (fun _ => grp 1 0 0 1) (fun _ => kwOf 1) (atom 4) ∧
    ∀ {n A cc m l lo hi}, l < n → Opens (free approved true) (A l) (acct 1 1) lo hi → ¬ Accepted (free approved true) n A cc m := by
  refine ⟨⟨fun | 0, _ => head (by omega) fun _ => rfl, _, is _, rows fun | true, _ => .inl rfl | false, _ => .inr ⟨rfl, _, _, _, rfl⟩⟩, fun hl g acc => ?_⟩
  let log : Log (free approved true) := ⟨atom 11, acct 1 0, atom 4, grp 1 0 0 1, grp 1 0 0 1, _, 1, opens, is _⟩
  obtain ⟨_, _, _, rfl, ⟨_, e, rfl⟩, s, new⟩ := accounts (unopened := (· = atom 11)) (logged := (· = log)) clean (.inl rfl) acc hl g (is _) enrolled fun s _ len all => by
    obtain _ | ⟨p, s⟩ := s
    · cases len
    obtain ⟨nz, bad⟩ | ⟨_, rfl, _, q, _⟩ := all p (.head _)
    · by_cases z : p = 0
      · subst z; exact bad _ rfl ⟨_, _, _, is _, is _⟩
      · exact nz (ite_eq_right z)
    · cases q
  cases e
  obtain s | ⟨-, _, _, _, rfl⟩ := s
  · cases s
  · exact new _ rfl rfl ⟨_, _, _, is _⟩
end TwiceShifted
#print axioms TwiceShifted.accounts
#print axioms TwiceShifted.one_range
#print axioms TwiceShifted.two_groups
#print axioms TwiceShifted.thief_fails
#print axioms TwiceShifted.second_head
#print axioms TwiceShifted.sibling_fails
