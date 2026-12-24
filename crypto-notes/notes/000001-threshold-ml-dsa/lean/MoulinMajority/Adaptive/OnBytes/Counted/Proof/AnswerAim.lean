import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
/-! # The private oracle that a call of the hash, G or the PRF reads, from the tables of the relay -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Query
open Classical Shared.Games Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell)
variable {α : Type} {G : Setup} {E : Library} {v u : Val} {c : Code} {b m n : ℕ} {w y key : Bytes}

/-! ## The target, read from tables -/
/-- The entry of f at the name that follows the first three of the 67 bytes h, if p holds and these three announce 64 bytes. -/
def named (f : Bytes → Option ℕ) (p : Prop) (h : Bytes) : Option ℕ := if p ∧ h.take 3 = lit [2, 2, 0] then f (h.drop 3) else none
theorem find_named {l : List α} {g : α → Bytes} {p : Prop} {d : α → ℕ} {r o} {r' : Bytes → α → Bool} (h : ∀ x ∈ l, (g x).length = 64)
    (q : l.find? r = o) (hr : ∀ x, r x ↔ p ∧ encode [g x] <+: y := by simp) (hr' : ∀ z x, r' z x ↔ g x = z := by simp) :
    named (fun z => (l.find? (r' z)).map d) p (y.take 67) = o.map d := by
  have key (x) (m : x ∈ l) : encode [g x] <+: y ↔ (y.take 67).take 3 = lit [2, 2, 0] ∧ g x = (y.take 67).drop 3 := by
    have e : encode [g x] = [2, 2, 0] ++ g x := by simp only [encode_form, List.flatMap_singleton, h x m]; rfl
    rw [e, List.prefix_iff_eq_take, List.length_append, h x m]
    exact ⟨fun q => (show [2, 2, 0] ++ g x = y.take 67 from q) ▸ ⟨rfl, rfl⟩, fun q => (congrArg₂ _ q.1.symm q.2).trans (List.take_append_drop ..)⟩
  rw [named, ← q]
  split_ifs with e
  · exact congrArg _ (List.find?_congr fun x m => by rw [Bool.eq_iff_iff, hr, hr', key x m]; tauto)
  · rw [List.find?_eq_none.2 fun x m => by rw [hr, key x m]; tauto]; rfl
theorem lookup_eq (z : Bytes) : ∀ l : List (Bytes × ℕ), l.lookup z = (l.find? (z == ·.1)).map (·.2)
  | [] => rfl
  | (x, _) :: l => by rw [List.lookup_cons, List.find?_cons, lookup_eq z l]; cases z == x <;> rfl
def atG (f f' : Bytes → Option ℕ) (w y h : Bytes) : UniformCell := (named f (w = label "source") h).elim
  ((named f' (¬ w = label "audit") h).elim (.pub (.g w y)) fun c => .own (2, c, w, y.drop 67)) fun c => .own (3, c, w, y.drop 67)
theorem target_g {s : HiddenStore G} (h : ∀ x ∈ s.opened, x.1.length = 64) (h' : ∀ x ∈ s.disclosed, x.2.length = 64) : Stored.target s (.g w y) =
    atG (s.opened.lookup ·) (fun z => (s.disclosed.find? (·.2 = z)).map (·.1)) w y (y.take 67) := by
  have e {x : Bytes} (q : x.length = 64) : (encode [x]).length = 67 := by simp only [encode_form, List.flatMap_singleton, q]; simp [le, q]; rfl
  rw [atG, funext (lookup_eq · s.opened), Stored.target]
  split <;> rename_i q <;> rw [find_named h q (hr' := fun _ _ => beq_iff_eq.trans eq_comm)]
  · rw [e (h _ (List.mem_of_find?_eq_some q))]; rfl
  · split <;> rename_i q <;> rw [find_named h' q]
    · rw [e (h' _ (List.mem_of_find?_eq_some q))]; rfl
    · rfl
/-- Of two entries with their places in a list, the earlier one. -/
def earlier (x z : Option (ℕ × ℕ)) : Option ℕ := x.elim (z.map (·.1)) fun x => z.elim (some x.1) fun z => some (if x.2 ≤ z.2 then x.1 else z.1)
theorem find_or {r : ℕ → Bool} {p q : ℕ × ℕ → Bool} (h : ∀ x, r x.1 = (p x || q x)) : ∀ (l : List ℕ) n,
    l.find? r = earlier ((l.zipIdx n).find? p) ((l.zipIdx n).find? q)
  | [], _ => rfl
  | x :: l, n => by
    have late (r : ℕ × ℕ → Bool) (z) (e : (l.zipIdx (n + 1)).find? r = some z) : n + 1 ≤ z.2 := List.le_snd_of_mem_zipIdx (List.mem_of_find?_eq_some e)
    rw [List.zipIdx_cons, List.find?_cons, List.find?_cons, List.find?_cons, h (x, n)]
    cases p (x, n) <;> cases q (x, n)
    · exact find_or h l (n + 1)
    · cases e : (l.zipIdx (n + 1)).find? p; exacts [rfl, congrArg some (if_neg (not_le.2 (late _ _ e))).symm]
    · cases e : (l.zipIdx (n + 1)).find? q; exacts [rfl, congrArg some (if_pos (Nat.le_of_succ_le (late _ _ e))).symm]
    · exact congrArg some (ite_self _).symm
def atPrf (f : Bytes × Bytes → Option (ℕ × ℕ)) (f' : Bytes → Option ℕ) (key w y h : Bytes) : UniformCell :=
  if w = label "pair" then (earlier (f (key, y.drop (y.length - 1568))) (f (key, h.drop (h.length - 1568)))).elim (.pub (.prf key w y))
    fun c => .own (0, c, w, y) else (f' key).elim (.pub (.prf key w y)) fun c => .own (1, c, w, y)
theorem target_prf {s : HiddenStore G} : Stored.target s (.prf key w y) = atPrf (fun p => s.shownKems.zipIdx.find? fun c =>
    ∃ x ∈ s.cts[c.1]?, s.secret c.1 = p.1 ∧ x.2 = p.2) (fun z => (s.shownPairs.find? (·.2 = z)).map (·.1)) key w y (y.take (y.length - 1571)) := by
  rw [atPrf, Stored.target]
  split_ifs
  · rw [HiddenStore.kemOf, find_or (fun c => ?_) s.shownKems 0]
    · cases earlier _ _ <;> rfl
    · rw [Bool.eq_iff_iff]; simp only [tails, List.rtake, List.rdrop, List.mem_cons, List.not_mem_nil, or_false, and_or_left, exists_or, Bool.or_eq_true,
        decide_eq_true_eq]
  · cases List.find? _ s.shownPairs <;> rfl

/-! ## Its code -/
theorem var_at {x : α} {r : Rep α} {t : Val} (e : ∀ E, run E c v = pure (t, n)) (h : r x t) : Var v x r c n := ⟨fun E => ⟨t, n, e E, h, le_rfl⟩⟩
theorem var_place {x : α} {r : Rep α} (i : ℕ) (h : r x (place i u)) : Var (pair u v) x r (.comp (placeCode i) .fst) (2 * i + 3) :=
  ⟨fun _ => evAfter (n := 2 * i + 1) (k := 1) ⟨_, _, Adaptive.Code.run_place i u, h, le_rfl⟩ rfl⟩
instance evOwn {x : Place} [h : Ev E v x (sized b) c m] : Ev E v (UniformCell.own x) (sized (b + 3)) (.pair (.num 1) c) (m + 3) :=
  (h.tag 1 fun _ q => ⟨by rw [q.1]; rfl, size_tag le_rfl q.2⟩).le (by simp; omega)
instance evPub {f : Fun} [h : Ev E v f (sized b) c m] : Ev E v (UniformCell.pub f) (sized (b + 3)) (.pair (.num 0) c) (m + 3) :=
  (h.tag 0 fun _ q => ⟨by rw [q.1]; rfl, size_tag zero_le_one q.2⟩).le (by simp; omega)
theorem ev_label (s : String) (h : (label s).length ≤ 17 := by decide +kernel) (v : Val) : Ev E v (label s) (sized 138) (word (label s)) 138 := ev_word _ h
theorem size_le (n : ℕ) : n.size ≤ n / 1024 + 10 := Nat.size_le.2 (by
  have := Nat.lt_two_pow_self (n := n / 1024); rw [pow_add]; omega)
theorem size_g : (code (Fun.g w y)).size = (code w).size + (code y).size + 4 := by
  change (pair (num 1) (pair (code w) (code y))).size = _; simp +ground only [Val.size]; omega
theorem size_prf : (code (Fun.prf key w y)).size = (code key).size + (code w).size + (code y).size + 6 := by
  change (pair (num 2) (pair (code key) (pair (code w) (code y)))).size = _; simp +ground only [Val.size]; omega
theorem g_made : Made 2000 fun g => ∀ E (f f' : Bytes → Option ℕ) w y u, table (maybe cnt) f (place 0 u) → table (maybe cnt) f' (place 1 u) →
    Ev E (pair u (code (Fun.g w y))) (atG f f' w y (y.take 67)) (sized ((code w).size + (code y).size + 320)) g
      (2 * (code w).size + 12 * (code y).size + 2 ^ 15) := by
  apply Exists.intro; refine ⟨fun E f f' w y u h h' => ?_, ?_⟩
  · have := var_place (v := code (Fun.g w y)) 0 h
    have := var_place (v := code (Fun.g w y)) 1 h'
    have : Var (pair u (code (Fun.g w y))) w (sized (code w).size) (.comp .fst (.comp .snd .snd)) 5 := var_at (fun _ => rfl) ⟨rfl, le_rfl⟩
    have : Var (pair u (code (Fun.g w y))) y (sized (code y).size) (.comp .snd (.comp .snd .snd)) 5 := var_at (fun _ => rfl) ⟨rfl, le_rfl⟩
    have : Var (pair u (code (Fun.g w y))) (Fun.g w y) (sized ((code w).size + (code y).size + 4)) .snd 1 := var_at (fun _ => rfl) ⟨rfl, size_g.le⟩
    have := ev_label (E := E) "source"; have := ev_label (E := E) "audit"
    have : ∀ v, Ev E v (lit [2, 2, 0] : Bytes) (sized 26) (word [2, 2, 0]) 26 := fun _ => ev_word (k := 3) _ le_rfl
    have A : ∀ z : Held (sized (8 * 67 + 2) : Rep Bytes), Ev E (pair (pair u (code (Fun.g w y))) z.w) (atG f f' w y z.a) (sized _) _ _ :=
        fun z => by unfold atG named; infer_instance
    have := size_le (code y).size
    exact (Ev.keep inferInstance fun t q => A ⟨_, t, q⟩).mono (fun _ => sized_le (by simp +ground only [wd_eq]; omega)) (by
      simp +ground only [wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem prf_made : Made 2000 fun g => ∀ E (f : Bytes × Bytes → Option (ℕ × ℕ)) (f' : Bytes → Option ℕ) key w y u,
    table (maybe (Cost.both cnt cnt)) f (place 2 u) → table (maybe cnt) f' (place 3 u) →
    Ev E (pair u (code (Fun.prf key w y))) (atPrf f f' key w y (y.take (y.length - 1571))) (sized ((code w).size + (code y).size + (code key).size + 320)) g
      (4 * (code key).size + (code w).size + 22 * (code y).size + 2 ^ 12) := by
  apply Exists.intro; refine ⟨fun E f f' key w y u h h' => ?_, ?_⟩
  · have := var_place (v := code (Fun.prf key w y)) 2 h
    have := var_place (v := code (Fun.prf key w y)) 3 h'
    have : Var (pair u (code (Fun.prf key w y))) key (sized (code key).size) (.comp .fst (.comp .snd .snd)) 5 := var_at (fun _ => rfl) ⟨rfl, le_rfl⟩
    have : Var (pair u (code (Fun.prf key w y))) w (sized (code w).size) (.comp .fst (.comp .snd (.comp .snd .snd))) 7 := var_at (fun _ => rfl) ⟨rfl, le_rfl⟩
    have : Var (pair u (code (Fun.prf key w y))) y (sized (code y).size) (.comp .snd (.comp .snd (.comp .snd .snd))) 7 := var_at (fun _ => rfl) ⟨rfl, le_rfl⟩
    have : Var (pair u (code (Fun.prf key w y))) (Fun.prf key w y) (sized ((code key).size + (code w).size + (code y).size + 6)) .snd 1 :=
      var_at (fun _ => rfl) ⟨rfl, size_prf.le⟩
    have := ev_label (E := E) "pair"
    have A : ∀ z : Held (sized (code y).size : Rep Bytes), Ev E (pair (pair u (code (Fun.prf key w y))) z.w) (atPrf f f' key w y z.a) (sized _) _ _ :=
        fun z => by unfold atPrf earlier; infer_instance
    have := size_le (code y).size
    exact (Ev.keep inferInstance fun t q => A ⟨_, t, q⟩).mono (fun _ => sized_le (by simp +ground only [wd_eq]; omega)) (by
      simp +ground only [wd_eq]; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem target_made : Made 4200 fun g => ∀ E G (s : HiddenStore G) m u (f : Fun) b, Viewed s m u → (code f).size ≤ b →
    Ev E (pair u (code f)) (Stored.target s f) (sized (b + 320)) g (22 * b + 2 ^ 16) := by
  refine ⟨Cost.pick (.comp .fst .snd) [.pair (.num 0) .snd, g_made.code, prf_made.code] 0, fun E G s m u f b h l => ?_, Sized.out.trans (by decide +kernel)⟩
  cases f with
  | hash y => exact ((evPub (h := ev_snd ⟨rfl, l⟩)).pick (k := 0) rfl rfl).mono (fun _ => sized_le (by omega)) (by simp only [Nat.size_zero]; omega)
  | g w y =>
    rw [size_g] at l
    exact target_g h.1.2 h.2.1.2 ▸ ((g_made.spec E _ _ w y u h.1.1 h.2.1.1).pick (k := 1) rfl rfl).mono (fun _ => sized_le (by omega)) (by
      simp only [Nat.size_one]; omega)
  | prf key w y =>
    rw [size_prf] at l
    exact target_prf ▸ ((prf_made.spec E _ _ key w y u h.2.2.1 h.2.2.2.1).pick (k := 2) rfl rfl).mono (fun _ => sized_le (by omega)) (by
      simp +ground only []; omega)
end MoulinMajority.Adaptive.OnBytes.Code.Query
