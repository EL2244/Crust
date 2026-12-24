import Graupel.Proof.Resharing.KeyStatic
open Common.Hop
/-! # Graupel across resharing: the pair keys of runs

A pair key is the XOR of two halves, each a cell under the secret of a capsule. At most two links read the cells of one
context, one from each end. In the game between, a link reads its own cell alone, or takes the key of the link that it
matches. -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg Ext)
open Graupel.Proof.Text (leaves_then)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Bytes and names -/
theorem xor_val (x y : Fin 256) : (x ^^^ y).val = x.val ^^^ y.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) x.2 y.2)
theorem xor_swap (a b : Key) : xor (n := 32) a b = xor b a := funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_comm])
theorem unif_xor (c : Key) : (unif Key).map (xor (n := 32) · c) = unif Key := by
  have twice (a : Key) : xor (n := 32) (xor a c) c = a :=
    funext fun i => Fin.ext (by rw [xor, xor, xor_val, xor_val, Nat.xor_xor_cancel_right])
  ext y
  rw [PMF.map_apply]
  refine (tsum_eq_single (xor y c) fun a h => if_neg fun u => h (by rw [u, twice])).trans ((if_pos (twice y).symm).trans ?_)
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
variable {me k me' k' : Number} {tid tid' : Digest} {c got c' got' : CT}
theorem half_swap (h : me ≠ k) (a b) : half k me tid got c a b = half me k tid c got a b := by
  rcases lt_or_gt_of_ne h with u | u <;> simp [half, u, u.not_gt]
theorem madeName_swap (h : me ≠ k) (o) : (madeName k me tid got c o : Name L CT) = madeName me k tid c got o := by
  rcases lt_or_gt_of_ne h with u | u <;> simp [madeName, u, u.not_gt, min_comm, max_comm]
theorem madeName_inj (h : me ≠ k) (h' : me' ≠ k') (e : (madeName me' k' tid' c' got' none : Name L CT) = madeName me k tid c got none) :
    tid' = tid ∧ (me' = me ∧ k' = k ∧ c' = c ∧ got' = got ∨ me' = k ∧ k' = me ∧ c' = got ∧ got' = c) := by
  rcases lt_or_gt_of_ne h with u | u <;> rcases lt_or_gt_of_ne h' with u' | u' <;>
    simp only [madeName, u, u', u.not_gt, u'.not_gt, u.le, u'.le, min_eq_left, min_eq_right, max_eq_left, max_eq_right, if_true,
      if_false, Name.made.injEq] at e <;> simp [e]

/-! ## The capsules that wait -/
theorem not_both {x : α ⊕ β} (a : x.isLeft) (b : x.isRight) : False := by cases x <;> simp_all
section
variable (C : Finset (Seat L))
structure Sane (v : Vault L CT) : Prop where
  named : ∀ s r k y n, (v.ring s).sent r k = some y → y.2.1 = .inr n → n = .capsule y.1 ∧ y.2.2 ∉ C ∧ y.1 ∈ v.caps.map (·.2)
  valued : ∀ s r k y, s ∉ C → (v.ring s).sent r k = some y → y.2.1.isLeft → y.2.2 ∈ C
  once : ∀ s r k y s' r' k' y', (v.ring s).sent r k = some y → (v.ring s').sent r' k' = some y' → y.2.1.isRight →
    y'.2.1.isRight → y.1 = y'.1 → (s, r, k) = (s', r', k')
/-- The capsule was made between honest machines, and its link is over. -/
def Spent (v : Vault L CT) (c : CT) : Prop :=
  c ∈ v.caps.map (·.2) ∧ ∀ s r k y, (v.ring s).sent r k = some y → y.2.1.isRight → y.1 ≠ c
/-- A number at the end of a key names a corrupt machine, or an honest one. -/
def Ends (v : Vault L CT) (bad : Bool) (tid : Digest) (a : Number) : Prop := ∃ s, (s ∈ C ↔ bad) ∧ ((tid, a), s) ∈ v.ends
/-- The change from v to w keeps what holds of capsules and ends. -/
structure Later (v w : Vault L CT) : Prop where
  (sane : Sane C w) (spent : ∀ c, Spent v c → Spent w c) (ends : ∀ b t a, Ends C v b t a → Ends C w b t a)
variable {C} {v w : Vault L CT} {s : Seat L} {r : ℕ}
theorem Sane.same (h : Sane C v) (e : ∀ s, (w.ring s).sent = (v.ring s).sent) (e' : w.caps = v.caps) (e'' : w.ends = v.ends) :
    Later C v w :=
  ⟨⟨by simpa only [e, e'] using h.named, by simpa only [e] using h.valued, by simpa only [e] using h.once⟩,
    fun c u => by simpa only [Spent, e, e'] using u, fun _ _ _ u => by simpa only [Ends, e''] using u⟩
theorem Sane.keep (h : Sane C v) {rid held} : Later C v (afterKeep v s rid held) := h.same (fun s' => by
  by_cases c : s' = s
  · subst c; simp only [afterKeep, update_self]
  · simp only [afterKeep, update_of_ne c]) rfl rfl
theorem sent_update (g : Named L CT) (o) (e : g.sent = put (v.ring s).sent r k o) (s' r' k') :
    (update v.ring s g s').sent r' k' = if (s', r', k') = (s, r, k) then o else (v.ring s').sent r' k' := by
  by_cases c : s' = s
  · subst c; rw [update_self, e, put]
    by_cases d : r' = r
    · subst d; rw [update_self]; by_cases f : k' = k
      · subst f; simp
      · simp [f]
    · simp [d]
  · simp [c]
theorem Sane.send (h : Sane C v) {y : Slot L CT} {x} (fine : ¬ Clash (afterSend C v s r k y x))
    (kind : (s ∉ C ∧ y.2.2 ∉ C) ∧ y.2.1 = .inr (.capsule y.1) ∨ ¬ (s ∉ C ∧ y.2.2 ∉ C) ∧ y.2.1.isLeft) :
    Later C v (afterSend C v s r k y x) := by
  have at' := sent_update (v := v) (s := s) { v.ring s with sent := put (v.ring s).sent r k (some y) } _ rfl
  have sub (c) (m : c ∈ v.caps.map (·.2)) : c ∈ (afterSend C v s r k y x).caps.map (·.2) := by
    simp only [afterSend]; split_ifs; exacts [List.mem_cons_of_mem _ m, m]
  have new (u : y.2.1.isRight) : y.1 ∉ v.caps.map (·.2) := fun m => fine fun nd => by
    obtain ⟨i, -⟩ := kind.resolve_right fun i => not_both i.2 u
    simp only [afterSend, if_pos i] at nd
    exact (List.nodup_cons.1 nd).1 m
  have old {s r k z} (e : (v.ring s).sent r k = some z) (u : z.2.1.isRight) : z.1 ∈ v.caps.map (·.2) :=
    let ⟨n, i⟩ := Sum.isRight_iff.1 u; (h.named _ _ _ _ n e i).2.2
  refine ⟨⟨fun s' r' k' z n e u => ?_, fun s' r' k' z c e u => ?_, fun s₁ r₁ k₁ z₁ s₂ r₂ k₂ z₂ e₁ e₂ u₁ u₂ i => ?_⟩,
    fun c u => ⟨sub c u.1, fun s' r' k' z e i => ?_⟩, fun _ _ _ => id⟩
  · rw [afterSend, at'] at e; split_ifs at e
    · cases e
      obtain ⟨i, j⟩ := kind.resolve_right fun i => by simp_all
      exact ⟨Sum.inr.inj (u.symm.trans j), i.2, by simp [afterSend, i]⟩
    · exact (h.named _ _ _ _ _ e u).imp_right (And.imp_right (sub _))
  · rw [afterSend, at'] at e; split_ifs at e with i
    · cases e; cases i
      exact not_not.1 fun m => kind.elim (fun j => by simp_all) fun j => j.1 ⟨c, m⟩
    · exact h.valued _ _ _ _ c e u
  · rw [afterSend, at'] at e₁ e₂; split_ifs at e₁ e₂ with a b b
    · exact a.trans b.symm
    · cases e₁; exact (new u₁ (i ▸ old e₂ u₂)).elim
    · cases e₂; exact (new u₂ (i ▸ old e₁ u₁)).elim
    · exact h.once _ _ _ _ _ _ _ _ e₁ e₂ u₁ u₂ i
  · rw [afterSend, at'] at e; split_ifs at e
    · cases e; rintro rfl; exact new i u.1
    · exact u.2 _ _ _ _ e i
theorem Sane.link (h : Sane C v) {y : Slot L CT} {key} (e : (v.ring s).sent r k = some y) :
    Later C v (afterLink v s r me k tid y.2.2 key) ∧ (y.2.1.isRight → Spent (afterLink v s r me k tid y.2.2 key) y.1) := by
  have at' := sent_update (v := v) (s := s)
    { v.ring s with sent := put (v.ring s).sent r k none, made := put (v.ring s).made r k key } _ rfl
  have back {s' r' k' z} (u : ((afterLink v s r me k tid y.2.2 key).ring s').sent r' k' = some z) :
      (v.ring s').sent r' k' = some z ∧ (s', r', k') ≠ (s, r, k) := by
    rw [afterLink, at'] at u; split_ifs at u with i; exact ⟨u, i⟩
  refine ⟨⟨⟨fun _ _ _ _ _ u => h.named _ _ _ _ _ (back u).1, fun _ _ _ _ c u => h.valued _ _ _ _ c (back u).1,
    fun _ _ _ _ _ _ _ _ u u' => h.once _ _ _ _ _ _ _ _ (back u).1 (back u').1⟩, fun c u => ⟨u.1, fun _ _ _ _ i => u.2 _ _ _ _ (back i).1⟩,
    fun _ _ _ ⟨z, a, b⟩ => ⟨z, a, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ b)⟩⟩, fun u => ⟨?_, fun _ _ _ _ i j m => ?_⟩⟩
  · exact let ⟨n, i⟩ := Sum.isRight_iff.1 u; (h.named _ _ _ _ n e i).2.2
  · exact (back i).2 (h.once _ _ _ _ _ _ _ _ (back i).1 e j u m)
theorem ends_link {d key} (fit : (afterLink v s r me k tid d key).Fits) {b} :
    (Ends C v b tid me → (s ∈ C ↔ b)) ∧ (Ends C v b tid k → (d ∈ C ↔ b)) :=
  ⟨fun ⟨z, a, m⟩ => by rwa [show s = z from fit.2.1 ((tid, me), s) (by simp [afterLink]) (_, z) (by simp [afterLink, m]) rfl],
    fun ⟨z, a, m⟩ => by rwa [show d = z from fit.2.1 ((tid, k), d) (by simp [afterLink]) (_, z) (by simp [afterLink, m]) rfl]⟩
theorem sane_start {a} (g : Seat L → Ring kem) : Sane C (.start C a g) := ⟨nofun, nofun, nofun⟩
variable (C) in
/-- The cells of links that are over, where the two games may differ. -/
def Over (v : Vault L CT) (z : PrfAsk L CT) : Prop :=
  ∃ c a b tid lo hi, z = (.capsule c, .pair a b tid lo hi) ∧ a ≠ b ∧ Spent v c ∧ Ends C v false tid a
theorem Later.over (h : Later C v w) {z} : Over C v z → Over C w z :=
  fun ⟨c, a, b, t, lo, hi, e, n, u, i⟩ => ⟨c, a, b, t, lo, hi, e, n, h.spent c u, h.ends _ _ _ i⟩
def isPair : PrfIn CT → Prop | .pair .. => True | _ => False
theorem not_over {n x} (h : ¬ isPair x) : ¬ Over C v (n, x) ∧ ¬ isPair (n, x).2 := ⟨by rintro ⟨_, _, _, _, _, _, ⟨⟩, -⟩; exact h trivial, h⟩
end

/-! ## The game between -/
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (m : Means L kem V)
abbrev Shared (L : Line) (CT : Type) := List (Name L CT × Key)
def midKey (caps : List (Seat L × kem.CT)) (l : Shared L kem.CT) (s : Seat L) (me k : Number) (tid : Digest) (got c : kem.CT)
    (mine : Hidden L kem.CT) : Prog Z V (Hidden L kem.CT × Shared L kem.CT) :=
  let own := ev F m.use mine none (half me k tid c got me k); let n := madeName me k tid c got none
  if mine.isRight ∧ me ≠ k then
    if (s, got) ∈ caps then (l.lookup n).elim ((fun y : Key => (.inl y, (n, y) :: l)) <$> own) fun y => pure (.inl y, l)
    else m.dec s got >>= fun u => (fun y : Key => (.inl (xor (n := 32) y (F.prf u (half me k tid c got k me))), l)) <$> own
  else (·, l) <$> linkKey F 4 m caps s me k tid got c mine
def midPlain (x : StoreCall L kem.CT) (t : Vault L kem.CT × Shared L kem.CT) : Prog Z V (x.Ans × Vault L kem.CT × Shared L kem.CT) :=
  (fun y => (y.1, y.2, t.2)) <$> vault F C 4 false m x t.1
def mid : (x : StoreCall L kem.CT) → Vault L kem.CT × Shared L kem.CT → Prog Z V (x.Ans × Vault L kem.CT × Shared L kem.CT)
  | (s, .link r me k tid got), t => (((t.1.ring s).sent r k).filter fun _ => s ∉ C).elim (pure ((), t)) fun y =>
      (fun z => ((), afterLink t.1 s r me k tid y.2.2 z.1, z.2)) <$> midKey F m t.1.caps t.2 s me k tid got y.1 y.2.1
  | x, t => midPlain F C m x t
def midRun (use : Use L kem.CT V) (B : Asker L kem) : Prog Z V Bool :=
  closed (rings L kem) >>= fun k => ran (mid F C (means k use)) (fun a t => sound a t.1) (B (issued C k)) (.start C 4 k.2, [])
theorem midRun_via (ρ : (z : Z) → Prog Z' V' (V z)) (use B) :
    (midRun F C use B).via ρ = midRun F C (fun n o x => (use n o x).via ρ) B := by
  simp only [midRun, Hop.via_bind, closed_via, ran_via]
  congr 2; funext k; congr 1; funext ⟨s, x⟩ t
  have plain (x) : (midPlain F C (means k use) x t).via ρ = midPlain F C (means k fun n o x => (use n o x).via ρ) x t := by
    rw [midPlain, Hop.via_map, vault_via]; rfl
  cases x
  case link r me j tid got =>
    rw [mid, mid]
    cases ((t.1.ring s).sent r j).filter fun _ => s ∉ C
    · rfl
    simp only [Option.elim, Hop.via_map]
    congr 1; unfold midKey; dsimp only
    split_ifs
    · cases List.lookup _ t.2
      exacts [(Hop.via_map ..).trans (congrArg _ (ev_via F ρ ..)), rfl]
    · exact (Hop.via_map ..).trans (congrArg _ (ev_via F ρ ..))
    · rw [Hop.via_map, linkKey_via]; rfl
  all_goals exact plain _
theorem mid_lost (x t) (h : Lost 4 t.1) : Leaves (fun y => Lost 4 y.2.1) (mid F C m x t) := by
  have plain (x) : Leaves (fun y => Lost 4 y.2.1) (midPlain F C m x t) := leaves_then (lost_stays F C _ _ _ 4 x _ h) fun _ => id
  obtain ⟨s, x⟩ := x
  cases x
  case link r me j tid got =>
    rw [mid]
    cases ((t.1.ring s).sent r j).filter fun _ => s ∉ C
    · exact h
    · exact leaves_then (leaves_true _) fun _ _ => h.imp (Grown.unfit (v := t.1) ⟨List.suffix_rfl, List.suffix_rfl, List.suffix_append [_, _] _, List.suffix_rfl⟩) id
  all_goals exact plain _

/-! ## Steps that both hops share -/
variable {F C} {H : Hop L kem} {T : TL L kem.CT} {T' : TR L kem.CT} {v v' : Vault L kem.CT} {s : Seat L} {r : ℕ}
theorem slot_le (t : H.Tie T' v v') {γ δ : Type} {f : Slot L kem.CT → Prog _ _ γ} {f' : Slot L kem.CT → Prog _ _ δ} {a b P}
    (no : P a T b T') (yes : ∀ y y', (v.ring s).sent r k = some y → s ∉ C → H.Waits T' y y' → Le lawL lawR (f y) T (f' y') T' P) :
    Le lawL lawR ((((v.ring s).sent r k).filter fun _ => s ∉ C).elim (pure a) f) T
      ((((v'.ring s).sent r k).filter fun _ => s ∉ C).elim (pure b) f') T' P := by
  have w := (t.ring s).sent r k
  by_cases c : s ∈ C
  · simp only [Option.filter_eq_none_iff.2 fun _ _ => (by simpa using c : ¬ decide (s ∉ C) = true), Option.elim]
    exact .pure no
  generalize (v.ring s).sent r k = y, (v'.ring s).sent r k = y' at w yes
  cases w with
  | none => exact .pure no
  | some u =>
    simp only [Option.filter_some, c, not_false_eq_true, decide_true, if_true, Option.elim]
    exact yes _ _ rfl c u
variable {m : Means L kem (PrfAsk.Ans (L := L) (CT := kem.CT))} {m' : Means L kem (Both.Ans (L := L) (CT := kem.CT))}
/-- All calls but links, at levels 4 and 5. -/
theorem other_le {kk : Lasts L kem} {a'} (l : a' = 4 ∨ a' = 5) (ok : ∀ n, n.level ≤ 4 → H.Ok n) (fh : ¬ H.fh) (t : H.Tie T' v v')
    (ag : Agree (Over C v) T T') (sane : Sane C v) (x : KeyCall L kem.CT) (no : ∀ r me k tid got, x ≠ .link r me k tid got) :
    Le lawL lawR (vault F C 4 false (means kk H.use) (s, x) v) T (vault F C a' false (means kk (useR F H.level)) (s, x) v') T'
      fun y U y' U' => y.1 = y'.1 ∧ H.Tie U' y.2 y'.2 ∧ Reads (Over C v) (¬ isPair ·.2) T T' U U' ∧ Later C v y.2 ∨ Lost 4 y.2 := by
  have M := uses F H (k := kk) rfl
  cases x
  case link => exact (no _ _ _ _ _ rfl).elim
  case send q me fresh j tid dest =>
    by_cases c : s ∉ C ∧ dest ∉ C
    · refine Le.mono (send_new t (fun _ => ok _ le_rfl) le_rfl (by omega) c rfl rfl) ?_
      rintro y _ _ _ ⟨a, b, rfl, rfl, e, -⟩
      by_cases d : Clash y.2
      exacts [.inr (.inr ⟨by omega, d⟩), .inl ⟨a, b, .refl ag, e ▸ sane.send (e ▸ d) (.inl ⟨c, rfl⟩)⟩]
    · refine Le.mono (send_old (P := (¬ isPair ·.2)) M t ag (fun _ => not_over id) (fun u => c u.2) fun u => c u.2) ?_
      rintro y _ _ _ ⟨a, b, f, u, e, -⟩
      by_cases d : Clash y.2
      exacts [.inr (.inr ⟨by omega, d⟩), .inl ⟨a, b, f, e ▸ sane.send (e ▸ d) (.inr ⟨c, rfl⟩)⟩]
  case keep =>
    refine Le.mono (keep_same (P := (¬ isPair ·.2)) M t ag (by omega) (by omega) (by omega)
      (fun _ => ok _ (show 2 ≤ 4 by omega)) (by omega) (fun _ _ => not_over id) fun _ _ _ _ => not_over id) ?_
    rintro y _ _ _ ⟨b, f, _, _, e, -⟩
    exact .inl ⟨rfl, b, f, e ▸ sane.keep⟩
  all_goals
    exact Le.mono (plain_le (P := (¬ isPair ·.2)) M t ag (fun _ x h => not_over (by cases x <;> first | exact id | exact h.elim)) _ (by trivial))
      fun _ _ _ _ u => .inl ⟨u.1, u.2.1, u.2.2.1, sane.same (fun _ => by rw [u.2.2.2.1.1]) u.2.2.2.1.2.1 u.2.2.2.1.2.2.2.1⟩
/-- The cells that a link may read if it makes no hidden key. -/
def Open (y : Slot L CT) (C : Finset (Seat L)) (k : Number) (tid : Digest) (z : PrfAsk L CT) : Prop :=
  ∃ a b lo hi, z.2 = .pair a b tid lo hi ∧ (a = b ∨ a = k ∧ y.2.2 ∈ C)
theorem open_le (M : H.Uses F m m') (ag : Agree (Over C v) T T') (sane : Sane C v) {y : Slot L kem.CT} {me k tid got key u a'}
    (e : (v.ring s).sent r k = some y) (c : s ∉ C) (fit : (afterLink v s r me k tid y.2.2 key).Fits) (ok : H.Ok (.capsule got))
    (own : H.Rel False T' y.2.1 y.2.1) (no : ¬ (y.2.1.isRight ∧ me ≠ k)) (l : 4 ≤ a') (dec : m.dec s got = pure u ∧ m'.dec s got = pure u) :
    Le lawL lawR (linkKey F 4 m v.caps s me k tid got y.1 y.2.1) T (linkKey F a' m' v.caps s me k tid got y.1 y.2.1) T'
      fun h U h' U' => (∃ z, h = .inl z ∧ h' = .inl z) ∧ Reads (Over C v) (Open y C k tid) T T' U U' := by
  have n₁ (n) (i : y.2.1 = .inr n) : ¬ Over C v (n, half me k tid y.1 got me k) ∧ Open y C k tid (n, half me k tid y.1 got me k) := by
    obtain rfl : me = k := not_not.1 fun d => no ⟨by simp [i], d⟩
    exact ⟨by rintro ⟨_, _, _, _, _, _, ⟨⟩, d, -⟩; exact d rfl, _, _, _, _, rfl, .inl rfl⟩
  rw [linkKey, linkKey, if_neg (c := 5 ≤ 4 ∧ _) fun u => no u.2, if_neg (c := 5 ≤ a' ∧ _) fun u => no u.2]
  by_cases o : (s, got) ∈ v.caps
  · rw [if_pos ⟨le_rfl, o⟩, if_pos ⟨l, o⟩]
    refine halves_le M ag own (.name (b := False) ok) n₁ ?_
    rintro _ ⟨⟩
    by_cases d : me = k
    · subst d; exact ⟨by rintro ⟨_, _, _, _, _, _, ⟨⟩, d, -⟩; exact d rfl, _, _, _, _, rfl, .inl rfl⟩
    have bad := sane.valued _ _ _ _ c e (by simpa using fun i => no ⟨i, d⟩)
    exact ⟨by rintro ⟨_, _, _, _, _, _, ⟨⟩, -, -, i⟩; simpa [bad] using (ends_link fit).2 i, _, _, _, _, rfl, .inr ⟨rfl, bad⟩⟩
  · rw [if_neg fun u => o u.2, if_neg fun u => o u.2, dec.1, dec.2]
    exact halves_le M ag own (.value (b := False) u) n₁ nofun
end Graupel.Reshare.Keys
