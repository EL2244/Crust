import Faest.Proof.ProbAtMost
import Selection.Proof.Mqom.Averages
/-! Recorded calls, and how many there are. -/
namespace Selection.Mqom
open Faest Faest.Enum
open Faest.Prog hiding pure bind
variable {P : Params} {α β : Type}

abbrev Log := List (Selection.Call 128 128)

def entry : (q : Call) → (O P).R q → Log
  | .enc k p, a => [⟨k.val, p.val, a.val⟩]
  | .dec k c, a => [⟨k.val, a.val, c.val⟩]
  | .hash .., _ => []

def record : Handler (O P) (O P) Log := fun q log => .query q fun a => .pure (a, entry q a ++ log)

theorem logged_eq (p : Prog (O P) α) : logged p = p.simulate record [] := by
  unfold logged CipherIn.logged; congr 1; funext q log; cases q <;> rfl

theorem simulate_record (p : Prog (O P) α) (s : Log) :
    p.simulate record s = (logged p).bind fun r => .pure (r.1, r.2 ++ s) := by
  rw [logged_eq]
  suffices ∀ t, p.simulate record (t ++ s) = (p.simulate record t).bind fun r => .pure (r.1, r.2 ++ s) from this []
  induction p with
  | pure a => intro t; rfl
  | unif n k ih => intro t; simp only [simulate_unif, unif_bind, ih]
  | query q k ih => intro t; simp only [simulate_query, record, query_bind, pure_bind', ← List.append_assoc, ih]

theorem logged_bind (p : Prog (O P) α) (k : α → Prog (O P) β) : logged (p >>= k) =
    logged p >>= fun r => logged (k r.1) >>= fun r' => pure (r'.1, r'.2 ++ r.2) := by
  rw [logged_eq, bind_eq, simulate_bind, ← logged_eq]; simp only [simulate_record]; rfl

theorem logged_pure (a : α) : logged (P := P) (pure a) = pure (a, []) := rfl

theorem det_logged {p : Prog (O P) α} (hp : Deterministic p) : Deterministic (logged p) := by
  rw [logged_eq]
  generalize ([] : Log) = s
  induction p generalizing s with
  | pure a => trivial
  | unif => exact hp.elim
  | query q k ih => exact fun r => ih r (hp r) _

variable (f : Fns P)

def lg (p : Prog (O P) α) : Log := (ev f (logged p)).2

theorem ev_logged (p : Prog (O P) α) : ev f (logged p) = (ev f p, lg f p) := by
  refine Prod.ext ?_ rfl
  rw [logged_eq]
  generalize ([] : Log) = s
  induction p generalizing s with
  | pure a => rfl
  | unif n k ih => exact ih 0 s
  | query q k ih => exact ih _ _

@[simp] theorem lg_pure (a : α) : lg f (pure a) = [] := rfl
@[simp] theorem lg_pure' (a : α) : lg f (.pure a) = [] := rfl
theorem lg_bind (p : Prog (O P) α) (k : α → Prog (O P) β) : lg f (p >>= k) = lg f (k (ev f p)) ++ lg f p := by
  rw [lg, logged_bind, ev_bind, ev_bind, ev_logged, ev_logged]; rfl

theorem mem_lg_tabulate {n : Nat} {g : Fin n → Prog (O P) α} {c} :
    c ∈ lg f (tabulate n g) ↔ ∃ i, c ∈ lg f (g i) := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih =>
    simp only [tabulate, lg_bind, lg_pure, List.nil_append, List.mem_append, ih]
    constructor
    · rintro (h | ⟨i, h⟩) <;> exact ⟨_, h⟩
    · rintro ⟨i, h⟩
      induction i using Fin.lastCases with
      | last => exact .inl h
      | cast i => exact .inr ⟨i, h⟩

theorem lg_mapM_congr {d : Nat} {g g' : α → Prog (O P) β} (h : ∀ a, lg f (g a) = lg f (g' a)) (t : Tree α d) :
    lg f (t.mapM g) = lg f (t.mapM g') := by
  induction t <;> simp only [Tree.mapM, lg_bind, lg_pure, *]

theorem lg_leavesWith (salt e i z hd hd') :
    lg f (leavesWith salt e i z hd) = lg f (leavesWith salt e i z hd') := by
  simp only [leavesWith, lg_bind]
  rw [lg_mapM_congr f (g' := fun u : Option K => u.elim (pure hd') (leaf salt e)) fun u => by cases u <;> rfl]

theorem lg_line (eqs w salt e t) : lg f (line eqs w salt e t) = [] := rfl

theorem mem_lg_preWith {pk w salt i z c θw θv x} (h : x ∈ lg f (preWith pk w salt i z c θw θv)) :
    x ∈ lg f (equations pk.seed) ∨ ∃ e : Fin P.tau, x ∈ lg f (leavesWith salt e i[e].toNat z[e] ⟨0, c[e], 0, 0⟩) := by
  simp only [preWith, finish, lg_bind, lg_pure, List.nil_append, List.mem_append, mem_lg_tabulate, lg_line,
    List.not_mem_nil, exists_false, false_or] at h
  exact h.imp id fun ⟨e, h⟩ => ⟨e, lg_leavesWith .. ▸ h⟩

theorem exl_bind (p : Prog (O P) α) (k : α → Prog (O P) β) (g) : ex f (logged (p >>= k)) g =
    ex f (logged p) fun r => ex f (logged (k r.1)) fun r' => g (r'.1, r'.2 ++ r.2) := by
  simp only [logged_bind, ex_bind, ex_pure]
theorem exl_det {p : Prog (O P) α} (hp : Deterministic p) (g) : ex f (logged p) g = g (ev f p, lg f p) := by
  rw [ex_det (det_logged hp), ev_logged]
theorem exl_coins (p : Prog Sig.empty α) (g) : ex f (logged (coinsOnly p)) g = p.expect fun a => g (a, []) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (fun h => sumFin (n + 1) h / _) (funext fun i => ih i)
  | query q => exact q.elim
theorem ex_coins (p : Prog Sig.empty α) (g) : ex f (coinsOnly p) g = p.expect g := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (fun h => sumFin (n + 1) h / _) (funext fun i => ih i)
  | query q => exact q.elim
def noFns (q : Sig.empty.Q) : Sig.empty.R q := nomatch (q : Empty)
theorem expect_eq_ex (p : Prog Sig.empty α) (g) : p.expect g = ex noFns p g := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (fun h => sumFin (n + 1) h / _) (funext fun i => ih i)
  | query q => exact q.elim

theorem exl_vec {Ω : Type} [Enum Ω] {p : Prog (O P) α} {A : Ω → α} {Lg : Ω → Log}
    (h : ∀ g, ex f (logged p) g = avg fun ω => g (A ω, Lg ω)) (n : Nat) (g) :
    ex f (logged (vec p n)) g = avg fun v : Vector Ω n => g (v.map A, v.toList.reverse.flatMap Lg) := by
  induction n with
  | zero => rw [avg_vec_zero]; exact congrArg g (by simp)
  | succ n ih =>
    rw [avg_vec_succ]
    refine (exl_bind f _ _ _).trans ((ih _).trans (avg_congr fun v => (exl_bind f _ _ _).trans ((h _).trans ?_)))
    refine avg_congr fun ω => congrArg g ?_
    simp [Vector.toList_push]

theorem ex_vec_map {S : Sig} {F : (q : S.Q) → S.R q} {Ω : Type} [Enum Ω] {p : Prog S α} {A : Ω → α}
    (h : ∀ g, ex F p g = avg fun ω => g (A ω)) (n : Nat) (g) :
    ex F (vec p n) g = avg fun v : Vector Ω n => g (v.map A) := by
  induction n with
  | zero => rw [avg_vec_zero]; exact congrArg g (by simp)
  | succ n ih =>
    rw [avg_vec_succ]
    refine (ex_bind _ _ _).trans ((ih _).trans (avg_congr fun v => (ex_bind _ _ _).trans ((h _).trans ?_)))
    exact avg_congr fun ω => congrArg g (by simp)

/-! Counts -/

def counted (l : Log) : Nat := (l.filter (!·.key.msb)).length

theorem all_logged {p : Prog (O P) α} {n : Nat} (h : p.AtMost (S := O P) Call.counts n) :
    All (fun r => counted r.2 ≤ n) (logged p) := by
  rw [logged_eq]
  suffices ∀ s, All (fun r => counted r.2 ≤ n + counted s) (p.simulate record s) from this []
  induction p generalizing n with
  | pure a => intro s; exact Nat.le_add_left _ _
  | unif m k ih => exact fun s i => ih i (h i) s
  | query q k ih =>
    intro s r
    obtain ⟨h1, h2⟩ := atMost_query.1 h
    refine (ih r (h2 r) _).mono fun a ha => Nat.le_trans ha ?_
    cases q <;> simp only [Call.counts, entry, counted, List.cons_append, List.nil_append, List.filter_cons] at h1 ⊢ <;>
      (try split) <;> simp_all <;> omega

theorem atMost_logged {c : Call → Bool} {p : Prog (O P) α} {n : Nat} (h : p.AtMost (S := O P) c n) :
    (logged p).AtMost (S := O P) c n := by
  rw [logged_eq]
  generalize ([] : Log) = s
  induction p generalizing n s with
  | pure a => trivial
  | unif m k ih => exact fun i => ih i (h i) s
  | query q k ih => exact atMost_query.2 ⟨(atMost_query.1 h).1, fun r => ih r ((atMost_query.1 h).2 r) _⟩

theorem All.ev {S : Sig} {F : (q : S.Q) → S.R q} {Q : α → Prop} {p : Prog S α} (h : All Q p) : Q (ev F p) := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact ih 0 (h 0)
  | query q k ih => exact ih _ (h _)

theorem ex_mono_on {S : Sig} {F : (q : S.Q) → S.R q} {Q : α → Prop} {p : Prog S α} (h : All Q p) {g g' : α → Rat}
    (hg : ∀ a, Q a → g a ≤ g' a) : ex F p g ≤ ex F p g' := by
  refine expect_mono_on ?_ hg
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact ih _ (h _)

abbrev Calls (p : Prog (O P) α) (n : Nat) : Prop := p.AtMost (S := O P) Call.counts n

theorem Calls.seq {p : Prog (O P) α} {k : α → Prog (O P) β} {n m : Nat} (h : Calls p n) (hk : ∀ a, Calls (k a) m) :
    Calls (p >>= k) (n + m) := AtMost.bind h hk
theorem Calls.last {p : Prog (O P) α} {g : α → β} {n : Nat} (h : Calls p n) : Calls (p >>= fun a => pure (g a)) n :=
  AtMost.map h g
theorem Calls.skip {p : Prog (O P) α} {k : α → Prog (O P) β} {m : Nat} (h : Calls p 0) (hk : ∀ a, Calls (k a) m) :
    Calls (p >>= k) m := Nat.zero_add m ▸ h.seq hk
theorem calls_enc (k p : K) : Calls (enc (P := P) k p) 1 := (atMost_ask _).mono (by split <;> omega)
theorem calls_hash (t x) : Calls (hash (P := P) t x) 0 := atMost_ask (S := O P) (p := Call.counts) (.hash t x)
theorem calls_dm (k p : K) : Calls (dm (P := P) k p) 1 := (calls_enc k p).last
theorem calls_tabulate {n m : Nat} {g : Fin n → Prog (O P) α} (h : ∀ i, Calls (g i) m) : Calls (tabulate n g) (n * m) := by
  induction n with
  | zero => trivial
  | succ n ih => exact Nat.succ_mul n m ▸ Calls.seq (ih fun _ => h _) fun _ => (h _).last
theorem calls_mapM {d m : Nat} {g : α → Prog (O P) β} (h : ∀ a, Calls (g a) m) (t : Tree α d) :
    Calls (t.mapM g) (2 ^ d * m) := by
  induction t with
  | leaf a => exact ((h a).last).mono (by omega)
  | node l r il ir => exact (il.seq fun _ => ir.last).mono (by rw [Nat.pow_succ]; grind)
theorem calls_equations (s) : Calls (equations (P := P) s) (genCalls P) :=
  (calls_tabulate fun _ => (calls_hash _ _).skip fun _ => (calls_tabulate fun _ => calls_enc _ _).last).mono
    (by cases P <;> decide)
theorem calls_expand (key h u) : Calls (expand (P := P) key h u) (2 ^ h - 1) := by
  induction h generalizing u with
  | zero => trivial
  | succ h ih =>
    exact ((calls_dm _ _).seq fun _ => (ih _).seq fun _ => (ih _).last).mono (by have := Nat.two_pow_pos h; omega)
theorem calls_expandOpen (key i z d) : Calls (expandOpen (P := P) key i z d) (2 ^ d - 2) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ((calls_expand ..).seq fun _ => ih.last).mono ?_
    have := Nat.two_pow_pos d; omega
theorem calls_leaf (salt e u) : Calls (leaf (P := P) salt e u) 5 :=
  (calls_dm _ _).seq fun _ => (calls_dm _ _).seq fun _ => (calls_enc _ _).seq fun _ => (calls_enc _ _).seq fun _ =>
    (calls_enc _ _).last
theorem two_le_leaves : 2 ≤ 2 ^ P.ell := by cases P <;> decide
theorem calls_leavesWith (salt e i z hd) : Calls (leavesWith (P := P) salt e i z hd) (6 * 2 ^ P.ell - 2) :=
  ((calls_expandOpen ..).seq (calls_mapM (m := 5) fun u => by cases u; trivial; exact calls_leaf ..)).mono
    (by have := two_le_leaves (P := P); omega)
theorem calls_recompute (pk salt i z c aux a) :
    Calls (recompute (P := P) pk salt i z c aux a) (genCalls P + nodeCalls P) :=
  (calls_equations _).seq fun _ => Calls.last (calls_tabulate fun _ => (calls_leavesWith ..).seq (m := 0) fun _ =>
    (calls_hash _ _).skip fun _ => Calls.last (calls_hash _ _).last)
theorem calls_released (salt i z) : Calls (released (P := P) salt i z) (nodeCalls P) :=
  Calls.last (calls_tabulate fun _ => (calls_expandOpen ..).mono (by omega))
theorem calls_recover (key i d y) : Calls (recover (P := P) key i d y) (2 ^ d - 1) := by
  induction d generalizing y with
  | zero => trivial
  | succ d ih => exact ((calls_expand ..).seq fun _ => (ih _).last).mono (by have := Nat.two_pow_pos d; omega)
theorem calls_openedNodes (salt i y) : Calls (openedNodes (P := P) salt i y) (P.tau * 2 ^ P.ell) :=
  calls_tabulate fun _ => Calls.last ((calls_recover ..).mono (Nat.sub_le _ _))
theorem calls_deriveChallenge (id n) : Calls (deriveChallenge (P := P) id n) 0 := by
  have he (x : BitVec 126) (b : BitVec 2) (hb : b.msb) (p : K) : Calls (enc (P := P) ⟨b ++ x⟩ p) 0 :=
    (atMost_ask _).mono (by
      have : (b ++ x).msb = true := by rw [BitVec.msb_append]; simpa using hb
      simp [Call.counts, this])
  refine (calls_hash _ _).skip fun _ => (he _ _ rfl _).skip fun _ => (he _ _ rfl _).skip fun _ => ?_
  split
  · exact (calls_hash _ _).last
  · trivial
theorem calls_search (id n) : Calls (search (P := P) id n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine (calls_deriveChallenge _ _).skip ?_
    rintro (_ | _)
    · exact ih
    · trivial

end Selection.Mqom
