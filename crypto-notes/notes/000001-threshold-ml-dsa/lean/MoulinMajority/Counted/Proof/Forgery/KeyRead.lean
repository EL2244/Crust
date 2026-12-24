import MoulinMajority.Counted.Proof.Forgery.Plan
import MoulinMajority.Counted.Proof.Forgery.Thin
import MoulinMajority.Counted.Proof.Programs.KeyRead
import MoulinMajority.Counted.Proof.Programs.KeyUse
open Cost Moulin.Proof.Chain
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Lattice
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Box MoulinMajority.Counted.Programs.Key
open Cost.Data (code)
variable {E : Library} {δ : ENNReal} {v t a : Val} {c c' : Code} {b m m' n B f κ : ℕ} {set : Cover} {y : Bytes}

theorem since_put {k x : Val} (h : Since κ a t) (hk : k.size ≤ κ) : Since κ a (pair (num (t.fst.nat + 1)) (t.snd.put k.path x)) := by
  obtain ⟨l, K, h1, h2, h3⟩ := h
  refine ⟨Nat.le_succ_of_le l, insert k K, (card_insert_le _ _).trans ?_, fun z hz => ?_, fun z hz => ?_⟩
  · change _ ≤ t.fst.nat + 1 - _; omega
  · rcases mem_insert.1 hz with rfl | hz; exacts [hk, h2 z hz]
  · rw [mem_insert, not_or] at hz
    change _ = (t.snd.put k.path x).get _
    rw [get_put, if_neg hz.1]; exact h3 z hz.2
theorem digits_eq : ∀ {n : ℕ} (o : Fin n → Fin 256), digits o = Cost.body (List.ofFn o)
  | 0, _ => by simp [digits, Cost.body]
  | n + 1, o => by
    have := digits_eq fun i => o i.succ
    simp only [digits, Cost.body] at *
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, ← this, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
theorem low_eq {n : ℕ} (o : Fin n → Fin 256) : (code o).nat % 2 ^ (8 * n) = digits o ∧ digits o < 2 ^ (8 * n) := by
  have h := pack_mod (List.ofFn o) []; have l := body_lt (List.ofFn o)
  rw [List.append_nil, List.length_ofFn, ← digits_eq] at h; rw [List.length_ofFn, ← digits_eq] at l
  exact ⟨h, l⟩
def point : Cost.Rep Bytes := fun y w => sized 6658 y w ∧ y.length = 832
theorem setAt_put {o : Out} (h : setAt n set t) (hy : point y (code y)) :
    setAt (n + 1) (Function.update set y (some o)) (pair (num (t.fst.nat + 1)) (t.snd.put (code y).path (num (2 * digits o + 1)))) := by
  obtain ⟨⟨⟨i, l, e⟩, h1, h2, h3⟩, h4⟩ := h
  refine ⟨⟨⟨_, by rw [e]; exact Nat.succ_le_succ l, rfl⟩, h1.put _ (by simp), fun k => ?_,
    since_put h3 (hy.1.2.trans (by norm_num))⟩, fun z => ?_⟩
  · change ∃ i, (t.snd.put _ _).get _ = _ ∧ _
    rw [get_put]; split_ifs
    · refine ⟨_, rfl, Nat.size_le.2 ?_⟩
      have := (low_eq o).2
      rw [show 2049 = 8 * 256 + 1 from rfl, pow_succ]; generalize 2 ^ (8 * 256) = P at *; omega
    · exact h2 k
  · change (t.snd.put _ _).get _ = _ ∧ _
    rw [get_put, Function.update_apply]
    by_cases e : z = y
    · rw [if_pos e, if_pos (congrArg code e)]; exact ⟨rfl, fun _ => e ▸ hy.2⟩
    · rw [if_neg e, if_neg fun e' => e (Inj.out e')]; exact h4 z
theorem setAt_le (h : setAt n set t) (e : n ≤ m) : setAt m set t := let ⟨⟨⟨i, l, e'⟩, g⟩, g'⟩ := h; ⟨⟨⟨i, l.trans e, e'⟩, g⟩, g'⟩
def writeCode (N : ℕ) : Code := .pair (ap .add (.comp .fst .fst) (.num 1)) (ap .put (.comp .snd .fst)
  (.pair (.comp .fst .snd) (ap .add (ap .shl (ap .low (.comp .snd .snd) (.num N)) (.num 1)) (.num 1))))
theorem run_write (N : ℕ) (t u u' : Val) : ∃ j, run E (writeCode N) (pair t (pair u u')) =
    pure (pair (num (t.fst.nat + 1)) (t.snd.put u.path (num (2 * (u'.nat % 2 ^ N) + 1))), j) ∧
      j ≤ t.fst.nat.size + 2 * u.size + 3 * u'.nat.size + 2 * N.size + 60 := by
  rw [mul_comm, ← pow_one 2]
  refine ⟨_, rfl, ?_⟩
  have h1 := Nat.size_le_size (Nat.mod_le u'.nat (2 ^ N))
  have h2 : (u'.nat % 2 ^ N * 2).size ≤ (u'.nat % 2 ^ N).size + 1 :=
    Nat.size_le.2 (by have := Nat.lt_size_self (u'.nat % 2 ^ N); rw [pow_succ]; omega)
  simp only [Val.fst, Val.snd, Val.nat, Nat.size_one, pow_one] at *; omega
theorem write_one {o : Out} {u u' : Val} (l : n < 2 ^ 300) (h : setAt n set t ∧ Since (2 ^ 13) a t) (hy : point y u) (ho : out256' o u') :
    Ev E (pair t (pair u u')) () (fun _ s => setAt (n + 1) (Function.update set y (some o)) s ∧ Since (2 ^ 13) a s)
      (writeCode (8 * 256)) (2 ^ 15) := by
  obtain ⟨j, e, g⟩ := run_write (E := E) (8 * 256) t u u'
  obtain rfl : u = code y := hy.1.1
  have s : u'.nat.size ≤ 2050 := by have := ho.2; cases u' <;> simp only [Val.nat, Val.size, Nat.size_zero] at * <;> omega
  rw [show u'.nat = (code o).nat from ho.1 ▸ rfl, (low_eq o).1] at e
  refine ⟨_, j, e, ⟨setAt_put h.1 hy, since_put h.2 (hy.1.2.trans (by norm_num))⟩, ?_⟩
  obtain ⟨i, p, p'⟩ := h.1.1.1
  have : t.fst.nat.size ≤ 300 := by rw [p']; exact Nat.size_le.2 (p.trans_lt l)
  have : Nat.size (8 * 256) = 12 := by decide +kernel
  have := hy.1.2
  omega

def kept (a : Val) (n : ℕ) : Cost.Rep Cover := fun f w => written n f w.fst ∧ setAt (16 * n) f w.snd ∧ Since (2 ^ 13) a w.snd
structure At where (a : Val) (n : ℕ) (few : n < 2 ^ 290)
def pre (j : At) : Cost.Rep Cover := kept j.a j.n
def post (j : At) : Cost.Rep Cover := kept j.a (j.n + 1)
variable {j : At}
instance : Cost.Sub (pre j) (post j) := ⟨fun _ _ h => ⟨written_succ h.1, setAt_le h.2.1 (by omega), h.2.2⟩⟩
theorem since_zero : Since κ (num 0) (num 0) := ⟨le_rfl, ∅, by simp, by simp, fun _ _ => rfl⟩
theorem kept_zero : kept (num 0) 0 (fun _ => none) (num 0) := ⟨written_zero, ⟨⟨⟨0, le_rfl, rfl⟩, Thin.lean_zero _,
  fun _ => ⟨0, get_zero _, by decide⟩, since_zero⟩, fun _ => ⟨get_zero _, fun h => absurd rfl h⟩⟩, since_zero⟩
theorem put_tab : Made 200 fun c => ∀ E a n (x : Cover × (Fin 16 → Bytes) × (Fin 16 → Out)) w, n < 2 ^ 290 →
    Cost.both (kept a n) (Cost.both (table point) (table out256')) x w →
    Ev E w (x.1.put x.2.1 x.2.2) (fun f s => setAt (16 * (n + 1)) f s ∧ Since (2 ^ 13) a s) c (2 ^ 20) := by
  refine ⟨upTo 16 (.comp .snd .fst) (.comp (writeCode (8 * 256)) (.pair .snd (.pair
    (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))
    (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))))), fun E a n x w l h => ?_, by decide +kernel⟩
  refine (Ev.upTo (m := 2 ^ 15 + 100) (m' := 3) (x := ()) (r := fun _ s => s = w.fst.snd) (fun i s => setAt (16 * n + i)
    (((List.finRange 16).take i).foldl (fun T k => Function.update T (x.2.1 k) (some (x.2.2 k))) x.1) s ∧ Since (2 ^ 13) a s)
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => e ▸ h.1.2) (fun i e s p => ?_) fun s p => p).le (by decide +kernel)
  have l' : i.size ≤ 5 := Nat.size_le.2 (by omega)
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using e), List.getElem_finRange, Option.toList_some, List.foldl_append]
  refine (Ev.comp (e := ()) (m := 99) (r := fun _ z => z = pair s (pair (w.snd.fst.get (num i).path) (w.snd.snd.get (num i).path)))
    ⟨_, _, rfl, rfl, ?_⟩ fun _ z => z ▸ write_one (by omega) p (h.2.1 ⟨i, e⟩) (h.2.2 ⟨i, e⟩)).le (by omega)
  simp only [Val.fst, Val.snd, Val.size] at *; omega
theorem put_both : Made 400 fun c => ∀ E j (x : Cover × (Fin 16 → Bytes) × (Fin 16 → Out)) w,
    Cost.both (pre j) (Cost.both (table point) (table out256')) x w → Ev E w (x.1.put x.2.1 x.2.2) (post j) c (2 ^ 21) := by
  refine ⟨.pair (.comp put_cells.code (.pair (.comp .fst .fst) .snd)) put_tab.code, fun E j x w h => ?_, Sized.out.trans (by decide +kernel)⟩
  have h1 := Ev.comp (E := E) (v := w) (e := ()) (m := 5) (c := .pair (.comp .fst .fst) .snd) (r := fun _ z => z = pair w.fst.fst w.snd)
    ⟨_, _, rfl, rfl, le_rfl⟩ fun _ z => z ▸ put_cells.spec E j.n x (pair w.fst.fst w.snd) ⟨h.1.1, fun i => (h.2.1 i).1, h.2.2⟩
  refine ((h1.two (put_tab.spec E j.a j.n x w j.few h)).as ?_).le (by decide +kernel)
  rintro _ ⟨_, _, rfl, p, p'⟩
  exact ⟨p, p'⟩
instance (priority := 1100) evPutBoth {ys os ρ} [h : Ev E v (set, ys, os) (Cost.both (pre j) ρ) c m] [s : Cost.Sub ρ (Cost.both (table point) (table out256'))] :
    Ev E v (set.put ys os) (post j) (.comp put_both.code c) (m + 2 ^ 21 + 1) :=
  h.comp fun w p => put_both.spec E j (set, ys, os) w ⟨p.1, s.out _ _ p.2⟩
instance (priority := 1200) evPointsFull {A mu wt k ρ} [l : Fact (List.length mu = 64)] [h : Ev E v (A, mu, wt, k) ρ c m]
    [s : Cost.Sub ρ (Cost.both mat (Cost.both (sized 520) (Cost.both (pad 14) shifts)))] :
    Ev E v (pointsAt A mu wt k) (table point) (.comp pointsAt_made.code c) (m + 2 ^ 34 + 1) :=
  (evPointsShort (h := h)).as fun _ g i => ⟨g i, by
    have := l.out; simp only [pointsAt, w1Encode_form, bitPack, List.length_append, List.length_ofFn] at *; omega⟩

theorem front (h : Ev E v set (pre j) c m) : Ev E v set (written j.n) (.comp .fst c) (m + 1 + 1) := h.comp fun _ p => ev_fst' p.1
instance (priority := 1100) viaKept [h : Ev E v set (pre j) c m] :
    Via E δ (hashPort B f) v (Chain.read set) (hashPort B (3 * B + f + 19)) (.comp .fst c) readCode (m + 1 + 1) := viaRead (h := front h)
instance (priority := 1100) exKept [h : Ev E v set (pre j) c m] [h' : Ev E v y (sized b) c' m'] [l : Le' b B] :
    Cost.Ex E δ (hashPort B f) v (Chain.read set y) out256' (.comp readCode (.pair (.comp .fst c) c')) (m + 1 + 1 + m' + 1 + (3 * b + f + 12) + 1) :=
  exRead (h := front h)

def full : Cost.Rep Bytes := fun y w => sized 514 y w ∧ y.length = 64
instance : Cost.Sub full (sized 514) := ⟨fun _ _ h => h.1⟩
def last64 (o : Out) : Bytes := take 64 o
instance evLast64 {o : Out} [h : Ev E v (take 64 o) (sized b) c m] : Ev E v (last64 o) full c m :=
  have l : (last64 o).length = 64 := by rw [last64, take, List.length_take, List.length_ofFn]; rfl
  h.as fun _ g => ⟨sized_pack.2 ⟨(sized_pack.1 g).1, by omega⟩, l⟩
end MoulinMajority.Counted.Forgery.Lattice
