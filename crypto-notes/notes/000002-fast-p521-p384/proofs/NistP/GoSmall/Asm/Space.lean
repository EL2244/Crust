import NistP.GoSmall.Asm.Lemmas
import NistP.GoSmall.Asm.Units
/-! # A checked piece of code, read on the words of a space, the stack and further ranges that are only read -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- The stack from low on, of which the first `below` bytes may be written, and the space of `size` words at w. -/
structure Room where
  low : W
  below : Nat
  above : Nat
  w : W
  size : Nat

structure Room.Ok (R : Room) (env : Env) (p : Program) (m : Mem) : Prop where
  data : Constants env p m [(R.w, 8 * R.size), (R.low, R.below)]
  stack : R.low.toNat + (R.below + R.above) ≤ 2 ^ 64
  space : R.w.toNat + 8 * R.size ≤ 2 ^ 64
  apart : Apart R.w (8 * R.size) R.low (R.below + R.above)

/-- The bases: data, the stack, and then a word of the space or an address. -/
def Room.bases (R : Room) (env : Env) (p : Program) (pos : Nat → Nat ⊕ W) (b : Nat) : W :=
  if b < p.data.length then env.sym (.data b) else if b = p.data.length then R.low else match pos (b - p.data.length - 1) with
    | .inl k => R.w + .ofNat 64 (8 * k)
    | .inr a => a

/-- Nothing has changed but the stack and the words with the property Q. -/
def Room.Changed (R : Room) (Q : Nat → Prop) (m m' : Mem) : Prop :=
  ∀ a, m' a = m a ∨ Among R.low R.below a ∨ ∃ i, Q i ∧ Among (R.w + .ofNat 64 (8 * i)) 8 a

variable {env : Env} {p : Program} {R : Room} {pos : Nat → Nat ⊕ W} {m m' m'' : Mem} {Q Q' : Nat → Prop}

theorem Room.b_data {j} (h : j < p.data.length) : R.bases env p pos j = env.sym (.data j) := if_pos h
theorem Room.b_low : R.bases env p pos p.data.length = R.low := by simp [bases]
theorem Room.b_space {i k} (h : pos i = .inl k) : R.bases env p pos (p.data.length + 1 + i) = R.w + .ofNat 64 (8 * k) := by
  rw [bases, if_neg (by omega), if_neg (by omega), show p.data.length + 1 + i - p.data.length - 1 = i by omega, h]
theorem Room.b_other {i a} (h : pos i = .inr a) : R.bases env p pos (p.data.length + 1 + i) = a := by
  rw [bases, if_neg (by omega), if_neg (by omega), show p.data.length + 1 + i - p.data.length - 1 = i by omega, h]
theorem word_plus (m : Mem) (a : W) (i k : Nat) : word m (a + .ofNat 64 (8 * i)) k = word m a (i + k) := by
  unfold word; rw [plus, Nat.mul_add]

theorem Room.Changed.refl : R.Changed Q m m := fun _ => .inl rfl
theorem Room.Changed.mono (h : R.Changed Q m m') (k : ∀ i, Q i → Q' i) : R.Changed Q' m m' :=
  fun a => (h a).imp_right (Or.imp_right fun ⟨i, x, y⟩ => ⟨i, k i x, y⟩)
theorem Room.Changed.trans (h : R.Changed Q m m') (k : R.Changed Q m' m'') : R.Changed Q m m'' :=
  fun a => (k a).elim (fun e => e ▸ h a) .inr
theorem Room.Changed.word (h : R.Changed Q m m') (ok : R.Ok env p m) (lt : ∀ i, Q i → i < R.size) {i} (hi : i < R.size) (n : ¬ Q i) : word m' R.w i = word m R.w i :=
  word_congr fun j hj => by
    have := ok.stack; have := ok.space; have := ok.apart; unfold Apart at this
    rcases h (R.w + .ofNat 64 (8 * i + j)) with e | ⟨o, ho, e⟩ | ⟨k, q, o, ho, e⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e; omega
    · have := lt k q
      rw [plus] at e
      have := plus_inj (by omega) (by omega) e
      exact absurd (show i = k by omega) fun e => n (e ▸ q)
theorem Room.Changed.stack (h : R.Changed Q m m') (ok : R.Ok env p m) (lt : ∀ i, Q i → i < R.size) {i} (lo : R.below ≤ 8 * i) (hi : 8 * i + 8 ≤ R.below + R.above) :
    Asm.word m' R.low i = Asm.word m R.low i := word_congr fun j hj => by
  have := ok.stack; have := ok.space; have := ok.apart; unfold Apart at this
  rcases h (R.low + .ofNat 64 (8 * i + j)) with e | ⟨o, ho, e⟩ | ⟨k, q, o, ho, e⟩
  · exact e
  · have := plus_inj (by omega) (by omega) e; omega
  · have := lt k q
    rw [plus] at e
    have := plus_inj (by omega) (by omega) e; omega
theorem Room.Changed.ok (h : R.Changed Q m m') (ok : R.Ok env p m) (lt : ∀ i, Q i → i < R.size) : R.Ok env p m' :=
  ⟨ok.data.keep (by have := ok.stack; have := ok.space; simp; omega) fun a => (h a).imp_right fun c => c.elim (fun c => ⟨(R.low, R.below), by simp, c⟩)
    fun ⟨i, q, o, ho, e⟩ => ⟨(R.w, 8 * R.size), by simp, 8 * i + o, by have := lt i q; dsimp only; omega, by rw [e, plus]⟩, ok.stack, ok.space, ok.apart⟩

/-- The region lies on the stack, in the space, or is only read. -/
def Room.Fits (R : Room) (nD : Nat) (pos : Nat → Nat ⊕ W) (r : Region) : Prop :=
  r.base = nD ∧ (r.hi ≤ R.below ∨ r.w = false ∧ R.below ≤ r.lo ∧ r.hi ≤ R.below + R.above) ∨
  ∃ i, r.base = nD + 1 + i ∧ ((∃ k, pos i = .inl k ∧ r.lo % 8 = 0 ∧ r.hi % 8 = 0 ∧ r.lo < r.hi ∧ 8 * k + r.hi ≤ 8 * R.size) ∨
    ∃ a, pos i = .inr a ∧ r.w = false ∧ a.toNat + r.hi ≤ 2 ^ 64 ∧ (a.toNat + r.hi ≤ R.low.toNat ∨ R.low.toNat + R.below ≤ a.toNat + r.lo))

/-- Regions in the space that are written lie apart from those of other bases. -/
def Room.Sep (R : Room) (nD : Nat) (pos : Nat → Nat ⊕ W) (rs : List Region) : Prop :=
  ∀ r ∈ rs, r.w = true → ∀ r' ∈ rs, ∀ i i' k, r.base = nD + 1 + i → r'.base = nD + 1 + i' → i ≠ i' → pos i = .inl k → match pos i' with
    | .inl k' => 8 * k + r.hi ≤ 8 * k' + r'.lo ∨ 8 * k' + r'.hi ≤ 8 * k + r.lo
    | .inr a => R.w.toNat + 8 * k + r.hi ≤ a.toNat + r'.lo ∨ a.toNat + r'.hi ≤ R.w.toNat + 8 * k + r.lo

/-- Word i of the space lies in a region that may be written, if `written`. -/
def Covers (nD : Nat) (pos : Nat → Nat ⊕ W) (rs : List Region) (written : Bool) (i : Nat) : Prop :=
  ∃ r ∈ rs, (written → r.w = true) ∧ ∃ b k, r.base = nD + 1 + b ∧ pos b = .inl k ∧ 8 * k + r.lo ≤ 8 * i ∧ 8 * i + 8 ≤ 8 * k + r.hi

def Room.Sees (R : Room) (env : Env) (p : Program) (near : Nat → Prop) (other : Event → Prop) (e : Event) : Prop :=
  e.size = 0 ∨ ReadsConstants env p e ∨ Within R.low R.below e ∨ e.isStore = false ∧ Within (R.low + .ofNat 64 R.below) R.above e ∨
    (∃ i k, Within (R.w + .ofNat 64 (8 * i)) (8 * k) e ∧ ∀ j < k, near (i + j)) ∨ other e

theorem Room.Sees.mono {near near' other other' e} (h : R.Sees env p near other e) (a : ∀ i, near i → near' i) (b : other e → other' e) : R.Sees env p near' other' e := by
  rcases h with h | h | h | h | ⟨i, k, x, y⟩ | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl ⟨i, k, x, fun j hj => a _ (y j hj)⟩)))), .inr (.inr (.inr (.inr (.inr (b h)))))]

/-- What a run of the piece leaves. -/
structure Ran (env : Env) (p : Program) (R : Room) (pos : Nat → Nat ⊕ W) (c : Contract) (x y : List W) (s s' : State) : Prop where
  post : c.Post env p (R.bases env p pos) x y s s'
  cell : ∀ b k v, (Place.cell b k, v) ∈ c.post → (∃ r ∈ c.regions, r.base = b ∧ r.lo ≤ 8 * k ∧ 8 * k + 8 ≤ r.hi) → v.Is env (R.bases env p pos) x y (word s'.mem (R.bases env p pos b) k)
  mem : R.Changed (Covers p.data.length pos c.regions true) s.mem s'.mem
  stack : ∀ i, 8 * i + 8 ≤ R.below → (∀ r ∈ c.regions, r.base = p.data.length → r.w = true → r.hi ≤ 8 * i ∨ 8 * i + 8 ≤ r.lo) → word s'.mem R.low i = word s.mem R.low i

theorem aligned_piece {c : Contract} {f P} (V : Valid env p c f P) : ∃ T : (Nat → W) → List W → List Event, ∀ (R : Room) pos x s u, R.Ok env p s.mem →
    (∀ a ∈ c.aligns, (R.bases env p pos a.1).toNat % a.2.1 = a.2.2) →
    (∀ r ∈ c.regions, R.Fits p.data.length pos r) → R.Sep p.data.length pos c.regions → s.rip = env.sym (.code c.entry) →
    (∀ l v, (Place.reg l, v) ∈ c.pre → v.Is env (R.bases env p pos) x [] (s.reg l)) →
    (∀ b k v, (Place.cell b k, v) ∈ c.pre → v.Is env (R.bases env p pos) x [] (word s.mem (R.bases env p pos b) k)) → P x →
    ∃ k s', run env k u s = some (s', T (R.bases env p pos) (c.pub.map (x.getD · 0))) ∧ Ran env p R pos c x (f x) s s' ∧
      ∀ e ∈ T (R.bases env p pos) (c.pub.map (x.getD · 0)), R.Sees env p (Covers p.data.length pos c.regions e.isStore)
        (fun e => e.isStore = false ∧ ∃ r ∈ c.regions, ∃ b a, r.base = p.data.length + 1 + b ∧ pos b = .inr a ∧ ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = a + .ofNat 64 o) e := by
  obtain ⟨T, V⟩ := V
  refine ⟨T, fun R pos x s u ok al fits sep rip regs cells pre => ?_⟩
  have st := ok.stack; have sp := ok.space; have ap := ok.apart; unfold Apart at ap
  have nat {i k n} (h : pos i = .inl k) (l : 8 * k + n ≤ 8 * R.size) (n0 : 0 < n) : (R.bases env p pos (p.data.length + 1 + i)).toNat = R.w.toNat + 8 * k := by
    rw [Room.b_space h, toNat_plus (by omega)]
  obtain ⟨L, D⟩ := layout (c := { c with aligns := [] }) (β := R.bases env p pos) rfl ok.data (fun _ => Room.b_data) (fun r hr => by
      rcases fits r hr with ⟨b, h⟩ | ⟨i, b, ⟨k, h, -, -, l, u⟩ | ⟨a, h, -, u, -⟩⟩ <;> rw [b]
      · rw [Room.b_low]; omega
      · rw [nat h u (by omega)]; omega
      · rwa [Room.b_other h]) (fun r hr w => by
      rcases fits r hr with ⟨b, h⟩ | ⟨i, b, ⟨k, h, -, -, l, u⟩ | ⟨a, h, n, -⟩⟩
      · have h : r.hi ≤ R.below := h.resolve_right fun c => by simp [w] at c
        refine ⟨fun r' hr' ne => ?_, (R.low, R.below), by simp, by rw [b, Room.b_low]; dsimp only; omega⟩
        rcases fits r' hr' with ⟨b', -⟩ | ⟨i', b', ⟨k', h', -, -, l', u'⟩ | ⟨a, h', -, -, u⟩⟩
        · exact absurd (b.trans b'.symm) ne
        · rw [b, b', Room.b_low, nat h' u' (by omega)]; omega
        · rw [b, b', Room.b_low, Room.b_other h']; omega
      · refine ⟨fun r' hr' ne => ?_, (R.w, 8 * R.size), by simp, by rw [b, nat h u (by omega)]; dsimp only; omega⟩
        rcases fits r' hr' with ⟨b', h'⟩ | ⟨i', b', h'⟩
        · rw [b, b', Room.b_low, nat h u (by omega)]; omega
        · have := sep r hr w r' hr' i i' k b b' (fun e => ne (by rw [b, b', e])) h
          rcases h' with ⟨k', h', -, -, l', u'⟩ | ⟨a, h', -⟩ <;> rw [h'] at this <;> dsimp only at this
          · rw [b, b', nat h u (by omega), nat h' u' (by omega)]; omega
          · rw [b, b', nat h u (by omega), Room.b_other h']; omega
      · simp [w] at n)
  obtain ⟨n, s', r, Po, S⟩ := V _ x s u ⟨L.data, L.nowrap, al, L.sep⟩ ⟨rip, D, fun e he => by
    obtain ⟨l | ⟨b, k⟩, v⟩ := e
    exacts [regs l v he, ⟨_, cells b k v he, cellIs_word _ _ _ _⟩]⟩ pre
  have mem (a) : s'.mem a = s.mem a ∨ (∃ r ∈ c.regions, r.base = p.data.length ∧ r.w = true ∧ ∃ o, r.lo ≤ o ∧ o < r.hi ∧ r.hi ≤ R.below ∧ a = R.low + .ofNat 64 o) ∨
      ∃ i, (Covers p.data.length pos c.regions true i ∧ i < R.size) ∧ Among (R.w + .ofNat 64 (8 * i)) 8 a := by
    rcases Po.mem a with e | ⟨r, hr, w, o, ho, e, -⟩
    · exact .inl e
    obtain ⟨-, o1, o2⟩ := ho
    rcases fits r hr with ⟨b, h⟩ | ⟨i, b, ⟨k, h, m1, m2, l, u⟩ | ⟨a, h, n, -⟩⟩
    · exact .inr (.inl ⟨r, hr, b, w, o, o1, o2, h.resolve_right fun c => by simp [w] at c, by rw [e, addr, b, Room.b_low]⟩)
    · refine .inr (.inr ⟨k + o / 8, ⟨⟨r, hr, fun _ => w, i, k, b, h, by omega, by omega⟩, by omega⟩, o % 8, by omega, ?_⟩)
      rw [e, addr, b, Room.b_space h, plus, plus]; congr 2; omega
    · simp [w] at n
  refine ⟨n, s', r, ⟨Po, fun b k v hv ⟨r, hr, e⟩ => ?_, fun a => ?_, fun i hi h => word_congr fun j hj => ?_⟩, fun e he => ?_⟩
  · obtain ⟨w, hw, C⟩ := Po.places _ hv
    exact (show word s'.mem _ k = w from cellIs_wd C ⟨r, List.mem_append_right _ hr, e⟩) ▸ hw
  · exact (mem a).imp_right (Or.imp (fun ⟨_, _, _, _, o, _, a, b, e⟩ => ⟨o, by omega, e⟩) fun ⟨i, a, b⟩ => ⟨i, a.1, b⟩)
  · rcases mem (R.low + .ofNat 64 (8 * i + j)) with e | ⟨r, hr, b, w, o, o1, o2, o3, e⟩ | ⟨k, q, o, ho, e⟩
    · exact e
    · have := plus_inj (by omega) (by omega) e; have := h r hr b w; omega
    · rw [plus] at e
      have := q.2
      have := plus_inj (by omega) (by omega) e; omega
  · rcases safe_cases (fun _ => Room.b_data) (S e he) with h | h | ⟨r, hr, o, l1, l2, a, w⟩
    · exact .inl h
    · exact .inr (.inl h)
    rcases fits r hr with ⟨b, h | ⟨n, h⟩⟩ | ⟨i, b, ⟨k, h, m1, m2, l, u⟩ | ⟨a', h, n, -⟩⟩ <;> rw [b] at a
    · exact .inr (.inr (.inl ⟨o, by omega, by rwa [Room.b_low] at a⟩))
    · exact .inr (.inr (.inr (.inl ⟨by simpa [n] using w, o - R.below, by omega, by rw [a, Room.b_low, plus]; congr 2; omega⟩)))
    · refine .inr (.inr (.inr (.inr (.inl ⟨k + r.lo / 8, (r.hi - r.lo) / 8, ⟨o - r.lo, by omega, ?_⟩, fun j hj => ⟨r, hr, w, i, k, b, h, by omega, by omega⟩⟩))))
      rw [a, Room.b_space h, plus, plus]; congr 2; omega
    · exact .inr (.inr (.inr (.inr (.inr ⟨by simpa [n] using w, r, hr, i, a', b, h, o, l1, l2, by rwa [Room.b_other h] at a⟩))))

theorem piece {c : Contract} {f P} (V : Valid env p c f P) (al : c.aligns = []) : ∃ T : (Nat → W) → List W → List Event, ∀ (R : Room) pos x s u, R.Ok env p s.mem →
    (∀ r ∈ c.regions, R.Fits p.data.length pos r) → R.Sep p.data.length pos c.regions → s.rip = env.sym (.code c.entry) →
    (∀ l v, (Place.reg l, v) ∈ c.pre → v.Is env (R.bases env p pos) x [] (s.reg l)) →
    (∀ b k v, (Place.cell b k, v) ∈ c.pre → v.Is env (R.bases env p pos) x [] (word s.mem (R.bases env p pos b) k)) → P x →
    ∃ k s', run env k u s = some (s', T (R.bases env p pos) (c.pub.map (x.getD · 0))) ∧ Ran env p R pos c x (f x) s s' ∧
      ∀ e ∈ T (R.bases env p pos) (c.pub.map (x.getD · 0)), R.Sees env p (Covers p.data.length pos c.regions false)
        (fun e => e.isStore = false ∧ ∃ r ∈ c.regions, ∃ b a, r.base = p.data.length + 1 + b ∧ pos b = .inr a ∧ ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = a + .ofNat 64 o) e :=
  (aligned_piece V).imp fun _ h R pos x s u ok a b c d e f => (h R pos x s u ok (al ▸ nofun) a b c d e f).imp fun _ h => h.imp fun _ h =>
    ⟨h.1, h.2.1, fun e he => (h.2.2 e he).mono (fun _ ⟨r, a, _, b⟩ => ⟨r, a, nofun, b⟩) id⟩

/-! ## From the call's frame -/

def Abi.room (A : Abi) (size : Nat) (w sp : W) (n : Nat) : Room := ⟨sp - .ofNat 64 A.below, A.own, 8 * (n + 2) + A.saved, w, size⟩
theorem Abi.saved_le (A : Abi) : A.saved ≤ A.below := by unfold saved; split <;> omega
theorem Constants.less {a b n k} (h : Constants env p m [a, (b, n)]) (l : k ≤ n) : Constants env p m [a, (b, k)] := fun j d e =>
  have c := h j d e
  ⟨c.1, c.2.1, c.2.2.1, List.forall_mem_cons.2 ⟨c.2.2.2 _ (.head _), List.forall_mem_singleton.2 ((c.2.2.2 _ (.tail _ (.head _))).imp_left fun x => by dsimp only at x ⊢; omega)⟩⟩

theorem Abi.Entry.ok {A : Abi} {entry size w args s} (E : A.Entry env p entry size w args s) : (A.room size w (s.reg A.sp) args.length).Ok env p s.mem ∧
    (A.room size w (s.reg A.sp) args.length).low + .ofNat 64 A.below = s.reg A.sp := by
  have n := E.nowrap
  have : (s.reg A.sp - .ofNat 64 A.below).toNat = (s.reg A.sp).toNat - A.below := by
    have := (s.reg A.sp).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have l := A.saved_le
  exact ⟨⟨E.data.less (Nat.sub_le ..), by simp only [Abi.room, Abi.own, this]; omega, n.2.2,
    (show A.below + 8 * (args.length + 2) = A.own + (8 * (args.length + 2) + A.saved) by unfold Abi.own; omega) ▸ E.apart⟩, BitVec.sub_add_cancel ..⟩

theorem Abi.above {A : Abi} {sp n e} (h : Within (sp - .ofNat 64 A.below + .ofNat 64 A.own) (8 * (n + 2) + A.saved) e) : A.Above sp n e := by
  rw [show A.below = A.own + A.saved from (Nat.sub_add_cancel A.saved_le).symm, BitVec.ofNat_add, show ∀ a b : W, sp - (a + b) + a = sp - b from fun _ _ => by bv_omega] at h
  unfold Abi.Above; split; exact h
  simpa [Abi.saved, *] using h

theorem Room.Sees.touches {A : Abi} {t : Trace.Task} {size w sp n e} (h : (A.room size w sp n).Sees env p t.Near (fun _ => False) e) : A.Touches env p t w sp n e := by
  rcases h with h | h | h | h | ⟨i, k, x, y⟩ | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨h.1, Abi.above h.2⟩))), .inr (.inr (.inr (.inr ⟨i, k, x, fun j hj => .inl (y j hj)⟩))), h.elim]

end NistP.GoSmall.Asm
