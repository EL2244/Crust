import DebtFrame.Frame
/-! Lemma 1, the page's example, and evidence that the theorems of Frame are not empty: an instance of their hypotheses, and a theft for each of six weakened moves. -/
namespace DebtFrame
open Call
variable {W : Type} {S : Sys W} {M : Rules W}
theorem Moves.trans {R : St W → St W → Prop} {s t u} (a : Moves R s t) (b : Moves R t u) : Moves R s u := by
  induction a with
  | done => exact b
  | next p _ i => exact .next p (i b)
variable (S) in
/-- a tree of pairs over value items with witnesses and authority items of the range, all on the account α -/
inductive Core (α ι : W) (lo hi : Nat) : W → Prop
  | val {x w} : S.wit x → Is S w (val x) → Core α ι lo hi w
  | auth {A j w} : Opens S A α → lo ≤ j → j < hi → Is S w (auth A ι j) → Core α ι lo hi w
  | pair {x y w} : Core α ι lo hi x → Core α ι lo hi y → Is S w (pair x y) → Core α ι lo hi w
section
variable (sub : ∀ {l r s t}, Move S l r s t → M l r s t)
include sub
theorem Core.build {α ι lo hi w m u l L R} (h : Core S α ι lo hi w) (hm : Is S m (msg ι lo hi)) (hu : Is S u (ok 0 l m α)) :
    ∀ s : St W, s.Q u → ∃ t, Moves (M L R) s t ∧ t.Q w ∧ (∀ x, s.Q x → t.Q x) ∧ t.N = s.N := by
  induction h with
  | val a e => exact fun s _ => ⟨_, .next (sub (.value a e)) .done, .inr rfl, fun _ => .inl, rfl⟩
  | auth o a b e => exact fun s q => ⟨_, .next (sub (.authorize (b := false) q hu o hm a b e)) .done, .inr rfl, fun _ => .inl, rfl⟩
  | pair _ _ e i j =>
    intro s q
    obtain ⟨t, a, b, c, d⟩ := i s q; obtain ⟨v, a', b', c', d'⟩ := j t (c _ q)
    exact ⟨_, (a.trans a').trans (.next (sub (.pair (b := false) (c' _ b) b' e)) .done), .inr rfl, fun x z => .inl (c' _ (c _ z)), d'.trans d⟩
/-- Lemma 1, the proof's side: a sole member's link gives owe(core, k), with no hypothesis on signatures or rows. -/
theorem sole_link {α rt hv ι lo hi m u0 u1 p pk y ak z v k core r} (acct : Is S α (pol 1 rt hv)) (seat : Seat S α p pk y) (kind : Is S y (clr ak z)) (link : S.L ak v)
    (hm : Is S m (msg ι lo hi)) (hk : DebtOn S k m v) (h0 : Is S u0 (ok 1 0 m α)) (h1 : Is S u1 (ok 0 (p + 1) m α)) (hc : Core S α ι lo hi core) (hr : Is S r (owe core k)) : Root S M r := by
  obtain ⟨t, a, b, -, d⟩ := hc.build sub (L := [(ak, v)]) (R := []) hm h1 (((St.add ⟨fun w => w = S.zero ∨ w ∈ [], fun w => w = S.zero ∨ w ∈ [], fun _ => False⟩ true u0).add false u1).owes fun x => False ∨ x = k) (.inr rfl)
  exact .step (kids := []) (rows := []) nofun (by simpa) nofun (.next (sub (.start (Nat.le_refl _) acct h0)) (.next (sub (.link (.inr rfl) ⟨0, 0, p, α, h0, h1, Nat.zero_le _, seat⟩ kind (.head _) hk))
    (a.trans (.next (sub (.close b (by rw [d]; simp [St.owes]) hr)) .done)))) (.inr ⟨rfl, rfl⟩)
/-- Lemma 1: with the device's row on f = tx(cov(ξ, m), ι), Check accepts that root. -/
theorem sole_rides {α rt hv ι lo hi m u0 u1 p pk y ak z v k f τ ξ core r w} (acct : Is S α (pol 1 rt hv)) (seat : Seat S α p pk y) (kind : Is S y (clr ak z)) (link : S.L ak v)
    (hm : Is S m (msg ι lo hi)) (hτ : Is S τ (cov ξ m)) (hf : Is S f (tx τ ι)) (hk : Is S k (debt f v)) (h0 : Is S u0 (ok 1 0 m α)) (h1 : Is S u1 (ok 0 (p + 1) m α))
    (hc : Core S α ι lo hi core) (hr : Is S r (owe core k)) (row : S.R v f) (b : Below S w core) : Accepted S M w :=
  .riding (sole_link sub acct seat kind link hm ⟨_, _, _, _, hk, hf, hτ⟩ h0 h1 hc hr) hr hk hf row b
/-- The host's rows of the table in Section 3, up to the core: link seat p, then sign for seat q. -/
theorem table {α rt hv ι lo hi m u0 u1 u2 p q pk pk' y y' ak z v k core} (acct : Is S α (pol 2 rt hv)) (seat : Seat S α p pk y) (kind : Is S y (clr ak z)) (seat' : Seat S α q pk' y') (lt : p < q)
    (sg : S.sig pk' m) (hm : Is S m (msg ι lo hi)) (hk : DebtOn S k m v) (h0 : Is S u0 (ok 2 0 m α)) (h1 : Is S u1 (ok 1 (p + 1) m α)) (h2 : Is S u2 (ok 0 (q + 1) m α)) (hc : Core S α ι lo hi core) :
    ∃ t, Moves (M [(ak, v)] []) ⟨fun w => w = S.zero ∨ w ∈ [], fun w => w = S.zero ∨ w ∈ [], fun _ => False⟩ t ∧ t.Q core ∧ ∀ z, t.N z ↔ z = k := by
  obtain ⟨t, a, b, -, d⟩ := hc.build sub (L := [(ak, v)]) (R := []) hm h2
    ((((St.add ⟨fun w => w = S.zero ∨ w ∈ [], fun w => w = S.zero ∨ w ∈ [], fun _ => False⟩ true u0).add false u1).owes fun x => False ∨ x = k).add false u2) (.inr rfl)
  exact ⟨t, .next (sub (.start (by omega) acct h0)) (.next (sub (.link (.inr rfl) ⟨1, 0, p, α, h0, h1, Nat.zero_le _, seat⟩ kind (.head _) hk))
    (.next (sub (.sign (b := false) (.inr rfl) ⟨0, p + 1, q, α, h1, h2, lt, seat'⟩ sg)) a)), b, by rw [d]; simp [St.owes, St.add]⟩
/-- The aggregator's rows: open, pay, close. -/
theorem pay {r x k} (h : Root S M r) (e : Is S r (owe x k)) (p : Paid S k) : Root S M x :=
  .step (kids := [r]) (links := []) (rows := [k]) (by simpa) nofun (by simpa) (.next (sub (.open (.inr (.head _)) e)) (.next (sub (.drop (.inr (.head _))))
    (.next (sub (.free (x := x) (.inr rfl) (by simp [St.owes]))) .done))) (.inr ⟨rfl, rfl⟩)
end
variable (S) in
/-- The root that the programs compute at enrollment, with its calls. An empty subtree is 0. -/
def root : Nat → List W → W × List (Call W)
  | _, [] => (S.zero, [])
  | 0, x :: _ => (x, [])
  | k + 1, x :: l => let a := root k ((x :: l).take (2 ^ k)); let b := root k ((x :: l).drop (2 ^ k)); (S.H (node a.1 b.1), node a.1 b.1 :: a.2 ++ b.2)
/-- At any depth and for any list of leaves, that root meets the hypothesis of theft on enrollment. -/
theorem root_tree : ∀ k (l : List W) (f : Nat → W), (∀ x ∈ (root S k l).2, S.C x) → (∀ i < 2 ^ k, f i = l[i]?.getD S.zero) → Tree S k f (root S k l).1
  | _, [], _, _, e => by simpa only [root] using .empty e
  | 0, _ :: _, f, _, e => by simpa only [root, e 0 Nat.one_pos, List.getElem?_cons_zero, Option.getD_some] using Tree.leaf (S := S) (f := f)
  | k + 1, _ :: _, _, c, e => by
    have p : 2 ^ (k + 1) = 2 * 2 ^ k := by omega
    simp only [root, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at c ⊢
    refine .node (root_tree k _ _ c.2.1 fun n z => ?_) (root_tree k _ _ c.2.2 fun n z => ?_) ⟨c.1, rfl⟩
    · rw [e n (by omega), List.getElem?_take, if_pos z]
    · rw [e _ (by omega), List.getElem?_drop, Nat.add_comm]

/-! Free terms, on which every set of calls is clean. A 2-of-3 account in the prototype's format, of depth 4, with seats 0 and 1 of kind W and seat 2 of kind H. -/
inductive Tm | zero | atom (n : Nat) | hash (c : Call Tm)
open Tm
def free (sig L R : Tm → Tm → Prop) : Sys Tm := ⟨hash, zero, fun _ => True, 4, fun _ => True, sig, L, R⟩
theorem clean {a b c} : Clean (free a b c) := ⟨fun _ _ h => Tm.hash.inj h, nofun⟩
theorem is {a b c} (x) : Is (free a b c) (hash x) x := ⟨trivial, rfl⟩
def member : Nat → Member Tm | 0 => ⟨atom 10, some (atom 20)⟩ | 1 => ⟨atom 11, some (atom 21)⟩ | _ => ⟨atom 12, .none⟩
def leaves : Nat → Tm | 0 => hash (leaf (atom 10) (hash (clr (atom 20) (atom 40)))) | 1 => hash (leaf (atom 11) (hash (clr (atom 21) (atom 41)))) | 2 => hash (leaf (atom 12) (hash (tok [atom 42]))) | _ => zero
def rt := hash (node (hash (node (hash (node (hash (node (leaves 0) (leaves 1))) (hash (node (leaves 2) zero)))) zero)) zero)
def α := hash (pol 2 rt (atom 6))
def A := hash (cell (hash (own α (atom 1))) (atom 2))
def ι := hash (ident [A] (atom 3))
def m := hash (msg ι 0 1)
def f := hash (tx (hash (cov (atom 4) m)) ι)
def k (v : Nat) := hash (debt f (atom v))
def item := hash (auth A ι 0)
def core := hash (pair (hash (val (atom 5))) item)
section
variable {a b c : Tm → Tm → Prop}
theorem enrolled : Tree (free a b c) 4 leaves rt := root_tree (S := free a b c) 4 [leaves 0, leaves 1, leaves 2] _ (fun _ _ => trivial) fun | 0, _ | 1, _ | 2, _ | _ + 3, _ => rfl
theorem opens : Opens (free a b c) A α := ⟨_, _, _, is _, is _⟩
theorem seat0 : Seat (free a b c) α 0 (atom 10) (hash (clr (atom 20) (atom 40))) := ⟨_, _, _, _, is _, is _, .left (.left (.left (.left .here (is _)) (is _)) (is _)) (is _)⟩
theorem seat1 : Seat (free a b c) α 1 (atom 11) (hash (clr (atom 21) (atom 41))) := ⟨_, _, _, _, is _, is _, .left (.left (.left (.right .here (is _)) (is _)) (is _)) (is _)⟩
theorem seat2 : Seat (free a b c) α 2 (atom 12) (hash (tok [atom 42])) := ⟨_, _, _, _, is _, is _, .left (.left (.right (.left .here (is _)) (is _)) (is _)) (is _)⟩
theorem isCore : Core (free a b c) α ι 0 1 core := .pair (.val trivial (is _)) (.auth opens (by omega) (by omega) (is _)) (is _)
theorem inCore : Below (free a b c) item core := .snd (is _) .here
theorem debtOn {v} : DebtOn (free a b c) (k v) m (atom v) := ⟨_, _, _, _, is _, is _, is _⟩
/-- Both forms of a leaf of kind H are the member's leaf. -/
theorem kind_h : (member 2).Leaf (free a b c) (leaves 2) ∧ (member 2).Leaf (free a b c) (hash (leaf (atom 12) zero)) := ⟨⟨_, is _, .inr ⟨_, is _⟩⟩, _, is _, .inl rfl⟩
/-- One derivation, on clean calls, starts countdowns on two accounts with the same seats and threshold. -/
theorem two_accounts : α ≠ hash (pol 2 rt (atom 7)) ∧ Root (free a b c) (Move (free a b c)) (hash (pair (hash (ok 2 0 m α)) (hash (ok 2 0 m (hash (pol 2 rt (atom 7))))))) :=
  ⟨nofun, .step (kids := []) (links := []) (rows := []) nofun nofun nofun (.next (.start (by omega) (is _) (is _)) (.next (.start (by omega) (is _) (is _))
    (.next (.pair (b := true) (.inl (.inr ⟨rfl, rfl⟩)) (.inr ⟨rfl, rfl⟩) (is _)) .done))) (.inr ⟨rfl, rfl⟩)⟩
end
/-- seat 2 signs, and seat 0 has a link and a row under the key 30 -/
def good := free (fun pk x => pk = atom 12 ∧ x = m) (fun ak v => ak = atom 20 ∧ v = atom 30) fun v x => v = atom 30 ∧ x = f
/-- The table of Section 3 gives a riding form, and then a paid form. -/
theorem table_runs : Root good (Move good) (hash (owe core (k 30))) ∧ Root good (Move good) core ∧ Accepted good (Move good) item := by
  obtain ⟨t, a, b, c⟩ := table (S := good) (M := Move good) id (is _) seat0 (is _) seat2 (by omega) ⟨rfl, rfl⟩ (is _) (debtOn (v := 30)) (is _) (is _) (is _) isCore
  have r : Root good (Move good) (hash (owe core (k 30))) := .step (kids := []) (rows := []) nofun (by simp [good, free]) nofun (a.trans (.next (.close b c (is _)) .done)) (.inr ⟨rfl, rfl⟩)
  exact ⟨r, pay id r (is _) ⟨_, _, is _, rfl, rfl⟩, .riding r (is _) (is _) (is _) ⟨rfl, rfl⟩ inCore⟩
/-- The thief holds the key of seat 1 and can link seat 0 to the key 30. It has rows under the keys in R. Nobody has approved. -/
def thief (R : Nat → Prop) := free (fun pk _ => pk = atom 11) (fun ak v => ak = atom 20 ∧ v = atom 30) fun v _ => ∃ n, R n ∧ v = atom n
def honest (i : Member Tm) : Prop := i = member 0 ∨ i = member 2
theorem thief_cases {R} (h : Accepted (thief R) (Move (thief R)) item) : ∃ i, honest i ∧ (i.pk = atom 11 ∨ R 30) := by
  obtain ⟨i, _, _, a, -, -, b⟩ := theft (S := thief R) (f := leaves) (honest := honest) (logged := fun _ => False) clean h (is _) (is _) rfl opens (is _) enrolled fun _ _ _ _ _ _ s nd len all => by
    have one : ∀ p ∈ s, p = 1 := fun p z => by
      obtain ⟨nz, bad⟩ | ⟨_, ⟨⟩, _⟩ := all p z
      match p with
      | 0 => exact (bad _ (.inl rfl) ⟨_, is _, _, is _⟩).elim
      | 1 => rfl
      | 2 => exact (bad _ (.inr rfl) kind_h.1).elim
      | _ + 3 => exact (nz rfl).elim
    match s, nd, len, one with
    | [x, y], nd, _, one => cases one x (.head _); cases one y (.tail _ (.head _)); simp at nd
  exact ⟨i, a, b.imp_right fun ⟨_, _, _, _, ⟨_, e⟩, ⟨n, r, e'⟩, _⟩ => by cases e.symm.trans e'; exact r⟩
/-- With rows only under its own key 31, the thief gets nothing accepted. -/
theorem thief_fails : ¬ Accepted (thief (· = 31)) (Move (thief (· = 31))) item := fun h => by
  obtain ⟨_, rfl | rfl, e | e⟩ := thief_cases h <;> cases e
theorem thief_links {R} {M : Rules Tm} (sub : ∀ {l r s t}, Move (thief R) l r s t → M l r s t) :
    ∃ t, Moves (M [(atom 20, atom 30)] []) ⟨fun w => w = zero ∨ w ∈ [], fun w => w = zero ∨ w ∈ [], fun _ => False⟩ t ∧ t.Q core ∧ ∀ z, t.N z ↔ z = k 30 :=
  table (S := thief R) sub (is _) seat0 (is _) seat1 (by omega) rfl (is _) debtOn (is _) (is _) (is _) isCore
theorem thief_owes {R} {M : Rules Tm} (sub : ∀ {l r s t}, Move (thief R) l r s t → M l r s t) : Root (thief R) M (hash (owe core (k 30))) :=
  let ⟨_, a, b, c⟩ := thief_links sub; .step (kids := []) (rows := []) nofun (by simp [thief, free]) nofun (a.trans (.next (sub (.close b c (is _))) .done)) (.inr ⟨rfl, rfl⟩)
/-- With a forged row under the key 30, all hypotheses of theft hold together. -/
theorem forger_wins : Accepted (thief (· = 30)) (Move (thief (· = 30))) item := .riding (thief_owes id) (is _) (is _) (is _) ⟨_, rfl, rfl⟩ inCore
/-- Six moves, each with one condition or effect left out. -/
inductive Weak (S : Sys W) : Nat → St W → St W → Prop
  | free {s x} : s.Q x → Weak S 0 s (s.add true x)
  | close {s x d w} : s.Q x → Is S w (owe x d) → Weak S 1 s (s.add true w)
  | drop {s} : Weak S 2 s (s.owes fun _ => False)
  | «open» {s u x d} : s.Q u → Is S u (owe x d) → Weak S 3 s (s.add false x)
  | link {s u w m pk y} : s.T u → Count S u w m pk y → (∃ ak b v, Is S y (clr ak b) ∧ S.L ak v) → Weak S 4 s (s.add true w)
  | again {s u w n l p m α pk y} : s.T u → Is S u (ok (n + 1) l m α) → Is S w (ok n (p + 1) m α) → Seat S α p pk y → S.sig pk m → Weak S 5 s (s.add true w)
/-- Each of them lets the same thief spend. -/
theorem weak_loses (n) (h : n < 6) : Accepted (thief (· = 31)) (fun l r s t => Move (thief (· = 31)) l r s t ∨ Weak (thief (· = 31)) n s t) item := by
  obtain ⟨t, a, b, c⟩ := thief_links (R := (· = 31)) (M := fun l r s t => Move (thief (· = 31)) l r s t ∨ Weak (thief (· = 31)) n s t) .inl
  have lk : ∀ x ∈ [(atom 20, atom 30)], (thief (· = 31)).L x.1 x.2 := by simp [thief, free]
  have au := fun {l L R} {s : St Tm} (q : s.T (hash (ok 0 l m α))) => Move.authorize (S := thief (· = 31)) (links := L) (rows := R) (b := true) q (is _) opens (is _) (Nat.le_refl 0) Nat.one_pos (is (auth A ι 0))
  match n, h, a with
  | 0, _, a => exact .paid (.step (kids := []) (rows := []) nofun lk nofun (a.trans (.next (.inr (.free b)) .done)) (.inr ⟨rfl, rfl⟩)) inCore
  | 1, _, a => exact .riding (k := k 31) (.step (kids := []) (rows := []) nofun lk nofun (a.trans (.next (.inr (.close b (is _))) .done)) (.inr ⟨rfl, rfl⟩)) (is _) (is _) (is _) ⟨_, rfl, rfl⟩ inCore
  | 2, _, a => exact .paid (.step (kids := []) (rows := []) nofun lk nofun (a.trans (.next (.inr .drop) (.next (.inl (.free b nofun)) .done))) (.inr ⟨rfl, rfl⟩)) inCore
  | 3, _, _ =>
    exact .paid (.step (kids := [_]) (links := []) (rows := []) (fun _ z => List.mem_singleton.1 z ▸ thief_owes .inl) nofun nofun
      (.next (.inr (.open (.inr (.head _)) (is _))) (.next (.inl (.free (.inr rfl) nofun)) .done)) (.inr ⟨rfl, rfl⟩)) inCore
  | 4, _, _ =>
    exact .paid (.step (kids := []) (links := []) (rows := []) nofun nofun nofun (.next (.inl (.start (t := 2) (m := m) (by omega) (is _) (is _)))
      (.next (.inr (.link (.inr ⟨rfl, rfl⟩) ⟨1, 0, 0, _, is _, is _, by omega, seat0⟩ ⟨_, _, _, is _, rfl, rfl⟩))
      (.next (.inl (.sign (b := true) (.inr ⟨rfl, rfl⟩) ⟨0, 1, 1, _, is _, is _, by omega, seat1⟩ rfl)) (.next (.inl (au (.inr ⟨rfl, rfl⟩))) .done)))) (.inr ⟨rfl, rfl⟩)) .here
  | 5, _, _ =>
    exact .paid (.step (kids := []) (links := []) (rows := []) nofun nofun nofun (.next (.inl (.start (t := 2) (m := m) (by omega) (is _) (is _)))
      (.next (.inr (.again (.inr ⟨rfl, rfl⟩) (is _) (is _) seat1 rfl)) (.next (.inr (.again (.inr ⟨rfl, rfl⟩) (is _) (is _) seat1 rfl)) (.next (.inl (au (.inr ⟨rfl, rfl⟩))) .done)))) (.inr ⟨rfl, rfl⟩)) .here
end DebtFrame
#print axioms DebtFrame.sole_rides
#print axioms DebtFrame.root_tree
#print axioms DebtFrame.two_accounts
#print axioms DebtFrame.table_runs
#print axioms DebtFrame.thief_fails
#print axioms DebtFrame.forger_wins
#print axioms DebtFrame.weak_loses
