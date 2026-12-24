import Witness.Isolated.Fits
import Witness.Claims.Sequences
/-! # Initialization and hashing in two parts: faulty functions for the clauses of the statements -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Hashes
open NistP.Edge Controls Api Api.Claims Spec
open PQ.Top (word)

c_program code "narrow:domain narrow:cpu narrow:calls" "hashes.c"

variable {A : Arch} {B : Below} {P : Program} {X : Outside} {Λ : Leak} {f : String} {m : Mem}

/-- The end of the call, if it returns. -/
def returns (P : Program) (X : Outside) (Λ : Leak) (f : String) (a : List Val) (m : Mem) : List (Val × Mem × List Event) :=
  match big P X Λ 60 (.call f a) #[] m with
  | .ends (.ok [v]) _ m' l => [(v, m', l)]
  | _ => []

/-! ## Initialization -/

instance {a} {φ : Val → Mem → List Event → Prop} [∀ v m' l, Shown (φ v m' l)] :
    Shown (∃ v m' l, Ev P X Λ (.call f a) #[] m (.ok [v]) #[] m' l ∧ φ v m' l) :=
  (Shown.among (φ := fun o => Ev P X Λ (.call f a) #[] m (.ok [o.1]) #[] o.2.1 o.2.2 ∧ φ o.1 o.2.1 o.2.2) (returns P X Λ f a m)).of
    fun ⟨_, h⟩ => ⟨_, _, _, h⟩

instance {k i} : Denied ((Sha3.starting k).pre i) := by dsimp only [Sha3.starting]; infer_instance

def toStart : Case := ⟨key (.replicate 256 (.byte 9)), [.int 0x1000001, .ptr ⟨0, 0, 256, 0⟩], [word 0x1000001]⟩

def StartsAt (P : Program) (f : String) : Prop := Steady P below.X below.Λ f (Sha3.starting (136, 6)) on [[toStart.mem, toStart.args, toStart.ins]]

instance : Shown (StartsAt P f) := by
  delta StartsAt; exact .among ((returns P below.X below.Λ f toStart.args toStart.mem).map fun o _ _ _ => o.2.2)

theorem not_started (h : (valid P (Sha3.starting (136, 6)).sig toStart && misses (Sha3.starting (136, 6)) toStart (call P below.X below.Λ f toStart)) = true) :
    ¬StartsAt P f := fun ⟨_, t⟩ => by
  rw [Bool.and_eq_true] at h
  obtain ⟨a, b, d, e, g⟩ := valid_ok h.1 (show Keccak.little (word 0x1000001) < _ by decide)
  obtain ⟨v, m', _, r, -, d⟩ := t a b d e g
  rcases big_of r 60 with r | r <;> simp [call, r, misses, done_of (c := toStart) d] at h

theorem three_bytes : ¬StartsAt code "fastpq_three_bytes" := not_started (by decide +kernel)
theorem old_state : ¬StartsAt text "fastpq_old_state" := not_started (by decide +kernel)
theorem no_cpu : ¬StartsAt text "fastpq_no_cpu" := not_started (by decide +kernel)
/-- The object is aligned to 64 bytes. -/
theorem aligned : ¬StartsAt text "fastpq_other_rate" := not_started (by decide +kernel)
theorem started : StartsAt Text.init "fastpq_sha3_256_init" := by shown

/-! ## Strings of one byte -/

/-- The first byte of the hash of a string in memory. -/
noncomputable def digest : Outside
  | _, [.ptr o, .ptr p, .int n, .int rate, .int domain], m =>
    some (.unset, m.write o (cells [(List.range 8).foldr (fun i b => 2 * b +
      if Fast.hashed rate (.ofNat 8 domain) (Controls.contents (m.read p n)) 1 (·[0]!.getLsbD i) then 1 else 0) 0]))
  | _, _, _ => none

def absorbing (g : String) : Arch := x86 { code with funcs := (code.funcs.lookup ("fastpq_" ++ g)).toList.map (absorb, ·) ++ code.funcs }

def whole (b n : Nat) : Ptr := ⟨b, 0, n, 0⟩

/-- The strings 1 and 2. The object holds a state of SHA3-224 for both, from an earlier use. -/
def toHash : Case :=
  ⟨(#[cells ([1, 2] ++ .replicate 202 0 ++ [144, 0, 0, 0, 2, 0, 0, 0, 6] ++ .replicate 43 0), cells [1], cells [2], [.unset]]).map
    fun l => ⟨l.toArray, true, 64, none, 0⟩, [.ptr (whole 0 256), .ptr (whole 1 1), .ptr (whole 2 1), .ptr (whole 3 1)], [[1], [2]]⟩

abbrev HashesAt (g : String) (init : Program) (e : String × Nat × Nat) : Prop := Sha3.Hashes (absorbing g) (over digest) 0 init on
  [[e, toHash.mem, whole 0 256, whole 1 1, whole 2 1, whole 3 1, ([1] : Bytes), ([2] : Bytes), 1]]

instance {g h k a b c d u v w} {n₁ n₂ n : Mem → Mem} {φ : Mem → Prop} [∀ m, Shown (φ m)] : Shown (∃ m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄,
    Ev P X Λ (.call f a) #[] m (.ok [.unset]) #[] m₁ l₁ ∧ Runs A B g b (n₁ m₁) u m₂ l₂ ∧ Runs A B h c (n₂ m₂) v m₃ l₃ ∧ Runs A B k d (n m₃) w m₄ l₄ ∧ φ m₄) :=
  Shown.of (p := ∃ t m₁ l₁, Ev P X Λ (.call f a) #[] m (.ok [t]) #[] m₁ l₁ ∧ t = .unset ∧ ∃ t m₂ l₂, Runs A B g b (n₁ m₁) t m₂ l₂ ∧ t = u ∧
      ∃ t m₃ l₃, Runs A B h c (n₂ m₂) t m₃ l₃ ∧ t = v ∧ ∃ t m₄ l₄, Runs A B k d (n m₃) t m₄ l₄ ∧ t = w ∧ φ m₄)
    fun ⟨_, _, _, r₁, e₁, _, _, _, r₂, e₂, _, _, _, r₃, e₃, _, _, _, r₄, e₄, h⟩ => ⟨_, _, _, _, _, _, _, _, e₁ ▸ r₁, e₂ ▸ r₂, e₃ ▸ r₃, e₄ ▸ r₄, h⟩

theorem rate {k} (h : k ∈ Sha3.kinds) : 0 < k.1 := by revert k; decide

noncomputable instance {c k M n} : Shown (c = cells (Sha3.output k M n)) :=
  ⟨k ∈ Sha3.kinds && Fast.hashed k.1 (.ofNat 8 k.2) M n (c = cells ·), fun h => by
    rw [Bool.and_eq_true, decide_eq_true_eq] at h; rw [Fast.hashed_eq (rate h.1)] at h; rw [Sha3.output_eq h.1]; exact of_decide_eq_true h.2⟩

/-- The four calls end with another byte than that of the standard. -/
noncomputable def errs (g : String) (init : Program) (e : String × Nat × Nat) : Bool :=
  let next (f a) (o : Out) := o.bind fun _ _ m _ => ran (absorbing g) (over digest) f a m
  valid (over digest).P (taking [.scratch 256, .input 1, .input 1, .output 1] fun _ => True).sig toHash &&
    match next "fastpq_sha3_squeeze" [.ptr (whole 0 256), .ptr (whole 3 1), .int 1] <| next absorb [.ptr (whole 0 256), .ptr (whole 2 1), .int 1] <|
      next absorb [.ptr (whole 0 256), .ptr (whole 1 1), .int 1] <|
        big init (over digest).X (over digest).Λ 60 (.call e.1 [.int 0, .ptr (whole 0 256)]) #[] toHash.mem with
    | .ends _ _ m _ => 0 < e.2.1 && Fast.hashed e.2.1 (.ofNat 8 e.2.2) [1, 2] 1 (m.read (whole 3 1) 1 ≠ cells ·)
    | _ => false

theorem not_hashing {g init e} (he : e ∈ Sha3.initNames.zip Sha3.kinds) (h : errs g init e = true) : ¬HashesAt g init e := fun s => by
  rw [errs, Bool.and_eq_true] at h
  obtain ⟨_, _, _, _, _, _, _, _, r₁, r₂, r₃, r₄, out⟩ := s he (by decide) (by decide) (by decide) (valid_ok h.1 trivial)
  have k := h.2
  rcases big_of r₁ 60 with r₁ | r₁ <;> rw [r₁] at k
  · cases k
  rcases ran_of r₂ with r₂ | r₂ <;> simp only [Out.bind, show ran _ _ absorb [_, _, .int 1] _ = _ from r₂] at k
  · cases k
  rcases ran_of r₃ with r₃ | r₃ <;> simp only [show ran _ _ absorb [_, _, .int 1] _ = _ from r₃] at k
  · cases k
  rcases ran_of r₄ with r₄ | r₄ <;> simp only [r₄] at k
  · cases k
  · rw [Bool.and_eq_true, decide_eq_true_eq] at k; rw [Fast.hashed_eq k.1] at k; rw [Sha3.output_eq (List.of_mem_zip he).2] at out; exact absurd out (of_decide_eq_true k.2)

def first := (Sha3.initNames.zip Sha3.kinds)[0]!

theorem keeps_first : ¬HashesAt "keeps_first" Text.init first := not_hashing (by decide) (by decide +kernel)
theorem prepends : ¬HashesAt "prepends" Text.init first := not_hashing (by decide) (by decide +kernel)
theorem ignores : ¬HashesAt "ignores" Text.init first := not_hashing (by decide) (by decide +kernel)
/-- The initializations of SHA3-224 and SHA3-256 are exchanged. -/
theorem exchanged : ¬HashesAt "appends" code first := not_hashing (by decide) (by decide +kernel)
/-- The initialization is right if `cpu` is not zero. -/
theorem picks : ¬HashesAt "appends" { code with funcs := (code.funcs.lookup "fastpq_picks").toList.map (first.1, ·) ++ code.funcs } first :=
  not_hashing (by decide) (by decide +kernel)
theorem shake256 : ¬HashesAt "prepends" Text.init ("fastpq_shake256_init", 136, 0x1f) := not_hashing (by decide) (by decide +kernel)
theorem sha3_384 : ¬HashesAt "prepends" Text.init ("fastpq_sha3_384_init", 104, 6) := not_hashing (by decide) (by decide +kernel)
theorem sha3_512 : ¬HashesAt "prepends" Text.init ("fastpq_sha3_512_init", 72, 6) := not_hashing (by decide) (by decide +kernel)
theorem shake128 : ¬HashesAt "prepends" Text.init ("fastpq_shake128_init", 168, 0x1f) := not_hashing (by decide) (by decide +kernel)
theorem appends : HashesAt "appends" Text.init first := by shown
theorem appends_shake256 : HashesAt "appends" Text.init ("fastpq_shake256_init", 136, 0x1f) := by shown

/-! ## Long strings and outputs -/

def idle : Arch := x86 ⟨[("fastpq_sha3_absorb", ⟨3, 3, .unset⟩), ("fastpq_sha3_squeeze", ⟨3, 3, .unset⟩)], []⟩

abbrev IdleOn (M N : Bytes) (n : Nat) : Prop :=
  ∀ (m : Mem) (p a b o : Ptr), Sha3.Hashes idle below 0 Text.init on [[("fastpq_sha3_224_init", 144, 6), m, p, a, b, o, M, N, n]]

theorem not_idle {M N n} (hM : M.length < 2 ^ 64) (hN : N.length < 2 ^ 64) (hn : n + 1 < 2 ^ 64) : ¬IdleOn M N (n + 1) := fun s => by
  have h : Lazy idle "fastpq_sha3_absorb" := ⟨⟨3, 3, .unset⟩, by decide +kernel, .inl rfl⟩
  have k : Lazy idle "fastpq_sha3_squeeze" := ⟨⟨3, 3, .unset⟩, by decide +kernel, .inl rfl⟩
  let g := (taking [.scratch 256, .input M.length, .input N.length, .output (n + 1)] fun _ => True).sig
  have r : Ready g.params [blank 256, cells M, cells N, blank (n + 1)] :=
    blanks (by decide) (strings rfl (strings rfl (blanks (by decide) (l := []) (c := []) trivial)))
  obtain ⟨m, args, a, b, d, t, same⟩ := r.call below.P
  match args, t with
  | [.ptr p, .ptr x, .ptr y, .ptr o], t =>
    obtain ⟨_, _, _, _, _, _, _, _, e, r1, r2, r3, out⟩ := s m p x y o (.head _) hM hN hn
      ⟨a, b, d, (t.sees (g := g)).1.trans (by rw [same]; exact List.cons_eq_cons.2 ⟨view_whole (length_cells _), congrArg ([·]) (view_whole (length_cells _))⟩), trivial⟩
    obtain ⟨-, _, q, ok, ap⟩ := b
    cases q
    have ap : p.apart 256 o (n + 1) = true := (List.pairwise_cons.1 ap).1 ⟨o, n + 1, 1, true⟩ (by simp) rfl
    obtain ⟨-, -, rfl, -⟩ := e.det (init_runs (.head _) 0 ((ok _ (.head _)).2 rfl))
    cases h.same r1; cases h.same r2; cases k.same r3
    have was : m.read o (n + 1) = blank (n + 1) := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj same).2).2).2).1
    rw [Sha3.output_eq (.head _), Spec.take] at out
    simp only [Mem.read, List.range_succ_eq_map, List.map_cons, cells, blank, List.replicate_succ, List.cons.injEq] at was out
    rcases frame m p (image 0 (144, 6)) o.blk (o.off + 0) with f | ⟨f, -⟩
    · cases out.1.symm.trans (f.trans was.1)
    · simp [Ptr.apart, length_image] at ap f; omega

macro_rules | `(tactic| deny) => `(tactic| (refine fun h => h ?_; intros; omega))

theorem long : ∃ M : Bytes, M.length = 2 ^ 32 := (fun n => ⟨.replicate n 0, List.length_replicate⟩ : ∀ n, ∃ M : Bytes, M.length = n) _

theorem long_string : ¬∀ M : Bytes, M.length = 2 ^ 32 → IdleOn M [] 1 := fun s =>
  have ⟨M, h⟩ := long
  not_idle (n := 0) (by omega) (by decide) (by decide) (s M h)
theorem long_second : ¬∀ N : Bytes, N.length = 2 ^ 32 → IdleOn [] N 1 := fun s =>
  have ⟨N, h⟩ := long
  not_idle (n := 0) (by decide) (by omega) (by decide) (s N h)
theorem long_output : ¬∀ n, n = 2 ^ 32 → IdleOn [] [] (n + 1) := fun s =>
  have ⟨n, h⟩ : ∃ n, n = 2 ^ 32 := ⟨_, rfl⟩
  not_idle (by decide) (by decide) (by omega) (s n h)

end PQ.Isolated.Hashes
