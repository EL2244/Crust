import Proof.Dsa.Words
/-! # Checker rules for calls, samplers and joins -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa Top
open Spec.Keccak (little sponge)
variable [π : Perm]

variable {T : Target} {P : Params} {M : List Nat → Meaning} {s : S} {τ : List Bytes}

/-! ## The results of a call form an atom -/

def outs (sizes : List Nat) (a : Nat) : List Str := (List.range sizes.length).map (outAt sizes a)

def plain (sizes tag : List Nat) (args : List Arg) (s : S) : S × List Str :=
  (s.push ⟨.ext (.inr (.call tag args)), none⟩, outs sizes s.n)

variable {π}

theorem mts_range {f : Nat → Str} : ∀ {o : List Bytes} {k}, (∀ j < o.length, Mt τ (f (k + j)) o[j]!) → Mts τ ((List.range' k o.length).map f) o
  | [], _, _ => trivial
  | _ :: _, k, h => ⟨h 0 (by simp), mts_range fun j hj => by
      have := h (j + 1) (by simpa using hj); rwa [← Nat.add_assoc, Nat.add_right_comm] at this⟩

theorem plain_ok (h : Ok T P M τ s) {tag args i o} (k : Args τ args i) (p : (M tag).post i o)
    (l : o.map (·.length) = (M tag).sig.outSizes) :
    ∃ ρ, Ok T P M (τ ++ ρ) (plain (M tag).sig.outSizes tag args s).1 ∧ Mts (τ ++ ρ) (plain (M tag).sig.outSizes tag args s).2 o := by
  refine ⟨[o.flatten], h.push ⟨args_below k, ⟨i, o, k, p, l, rfl⟩, nofun⟩, ?_⟩
  simp only [plain, outs, ← l, List.length_map, List.range_eq_range']
  refine mts_range fun j _ => ?_
  have b : (outAt (o.map (·.length)) s.n j).below (τ ++ [o.flatten]).length = true := by simp [outAt, Str.below, h.n]
  have := Mt.of b rfl
  rw [Nat.zero_add]
  rwa [outAt, bytes_seg (by rw [h.n, getD_new]; exact (part_flatten o j).2), h.n, getD_new, (part_flatten o j).1, ← h.n] at this

variable [π]

def fact (op : Op) (xs : List Str) : Top.Entry N := ⟨.ext (.inr (.fact op xs [])), none⟩

variable {π}

theorem fact_ok {op xs b} (l : xs.all (·.below τ.length) = true) (m : op.Mean T P (vals τ xs) [] b) :
    (fact op xs).Ok (sem T P M).sponge τ b := ⟨by simpa [fact, Node.below, Sem.sponge, sem, X.below] using l, m, nofun⟩

/-! ## Samplers -/

variable [π]

def rate (kind : Nat) : Nat := if kind = 0 then 168 else 136
def c256 : Str := const 256 8

variable {π}

theorem nat_c256 : c256.nat τ = 256 := nat_c8 256
theorem lt256 {c v} (k : (Cond.lt c c256).Holds (sem T P M).sponge τ ↔ v = true) : c.nat τ < 256 ↔ v = true := by
  simpa only [Cond.Holds, nat_c256] using k
theorem rate_ok (kind : Nat) : 0 < rate kind ∧ rate kind ≤ 200 := by unfold rate; split <;> decide

theorem stream_eq (kind msg) : stream kind msg = sponge (rate kind) 0x1f msg := by unfold stream rate; split <;> rfl

theorem two {o : List Bytes} {a b : Nat} (l : o.map (·.length) = [a, b]) : ∃ x y, o = [x, y] ∧ x.length = a ∧ y.length = b := by
  rcases o with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at l
  exact ⟨x, y, rfl, l⟩

attribute [local irreducible] firsts Math.Dsa.challenge shake256 Begins

variable [π]

/-- The seed, and the number of bytes that were read before. -/
def before (s : S) (kind : Nat) (a z c : Str) : Option (Str × Nat) :=
  if c = const 0 8 then some (sub (base s z) 0 (if kind = 0 then 34 else 66), 0) else
  match factOf s c 8 with
  | some (.cnt k n, [msg]) =>
    if k = kind ∧ factOf s a (room kind) = some (.pre kind n, [msg]) ∧ (n % 3 = 0 ∨ kind ≠ 0) ∧
      ((kind = 0 ∧ n < 768) ∨ look (.lt c c256) s.known = some true) then some (msg, n) else none
  | _ => none

def sampler (kind : Nat) (args : List Arg) (s : S) : Option (S × List Str) :=
  match args with
  | [.part a, .part z, _, .part c] => (before s kind a z c).bind fun x =>
      if streams s (rate kind) x.1 z x.2 then
        some ((s.push (fact (.pre kind (x.2 + z.len)) [x.1])).push (fact (.cnt kind (x.2 + z.len)) [x.1]),
          [atom s.n (room kind), atom (s.n + 1) 8])
      else none
  | _ => none

variable {π}

variable [π] in
theorem firsts_le (kind msg n) : (firsts kind msg n).length ≤ 256 := by rw [firsts, length_fill]; omega

theorem cnt_ok (h : Ok T P M τ s) {c kind n msg} (e : factOf s c 8 = some (.cnt kind n, [msg])) :
    c.nat τ = (firsts kind (msg.bytes τ) n).length ∧ c.below τ.length = true := by
  obtain ⟨b, m, -, l, k⟩ := factOf_ok h e
  have := firsts_le kind (msg.bytes τ) n
  rw [Str.nat, k (by simp [show b = _ from m, word]), show b = _ from m, little_word']
  exact ⟨Nat.mod_eq_of_lt (show (firsts kind (msg.bytes τ) n).length < _ by omega), l⟩

theorem pre_ok (h : Ok T P M τ s) {a kind n msg} (e : factOf s a (room kind) = some (.pre kind n, [msg])) :
    Begins kind (a.bytes τ) (firsts kind (msg.bytes τ) n) := by
  obtain ⟨b, m, -, -, k⟩ := factOf_ok h e
  rw [k m.1]; exact m.2

theorem solid_fact {x n r} (e : factOf s x n = some r) : x.solid = true ∧ x.len = n := by
  unfold factOf at e
  split at e
  · split at e <;> cases e
    have q : x = atom (atomOf x) n := ‹_›
    rw [q]; exact ⟨rfl, rfl⟩
  · cases e

theorem word_of {b : Bytes} (l : b.length = 8) : b = word (little b) :=
  eq_of_little (by simp [word, l]) (by have := little_lt b; rw [l] at this; rw [little_word', Nat.mod_eq_of_lt this])

theorem sampler_ok {kind : Nat} {μ : Meaning} (pre : ∀ i, little i[3]! < 256 → μ.pre i)
    (post : ∀ i o, μ.post i o → Appends (reader kind) (found kind i[1]!) i o) (sz : μ.sig.outSizes = [room kind, 8]) :
    Sound (sem T P M).sponge (sampler kind) μ := by
  intro args s s' outs τ i e h k
  unfold sampler at e
  split at e
  · rename_i a z w c
    obtain ⟨⟨msg, n⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    dsimp only at e
    split at e <;> cases e
    obtain ⟨ez, bm, -, sz'⟩ := streams_ok h (rate_ok kind).1 (rate_ok kind).2 ‹_›
    match i, k with
    | [ia, iz, iw, ic], ⟨ka, kz, _, kc, _⟩ =>
      have key : (n % 3 = 0 ∨ kind ≠ 0) ∧ Begins kind ia (firsts kind (msg.bytes τ) n) ∧ little ic = (firsts kind (msg.bytes τ) n).length ∧
          little ic < 256 := by
        unfold before at e1
        split at e1
        · cases e1; subst_vars
          have : little ic = 0 := by rw [Mt.eq kc rfl]; exact nat_c8 0
          have f : firsts kind (Str.bytes τ (sub (base s z) 0 (if kind = 0 then 34 else 66))) 0 = [] := by
            unfold firsts found; split <;> rfl
          rw [f, this]; exact ⟨.inl rfl, by unfold Begins; rfl, rfl, by decide⟩
        · split at e1
          · split at e1 <;> cases e1
            rename_i e2 q
            obtain ⟨rfl, q1, q2, q3⟩ := q
            have cc := (cnt_ok h e2).1
            rw [Mt.eq ka (solid_fact q1).1, Mt.eq kc (solid_fact e2).1]
            refine ⟨q2, pre_ok h q1, cc, ?_⟩
            rcases q3 with ⟨rfl, q3⟩ | q3
            · exact cc.trans_lt (firsts_few q3)
            · exact (lt256 (h.known.look q3)).2 rfl
          · cases e1
      refine ⟨pre _ key.2.2.2, fun o p l => ?_⟩
      have a := post _ _ p
      rw [show [ia, iz, iw, ic][1]! = bytesAt (stream kind (msg.bytes τ)) n z.len from by rw [stream_eq, ← ez]; exact Mt.eq kz sz'] at a
      obtain ⟨r1, r2⟩ := firsts_step (i := [ia, iz, iw, ic]) key.1 key.2.1 key.2.2.1 a
      obtain ⟨oa, oc, rfl, ll⟩ := two (l.trans sz)
      · replace l := ll
        have h1 := h.push (fact_ok (M := M) (op := .pre kind (n + z.len)) (xs := [msg]) (by simp [bm]) ⟨l.1, r1⟩)
        have h2 := h1.push (fact_ok (M := M) (op := .cnt kind (n + z.len)) (xs := [msg]) (b := oc)
          (by simpa using Str.below_le (show τ.length ≤ (τ ++ [oa]).length by simp) bm) (by
            rw [vals_mono (by simp [bm])]; exact (word_of l.2).trans (congrArg word r2)))
        refine ⟨[oa] ++ [oc], by rwa [← List.append_assoc], ?_, ?_, trivial⟩
        · rw [← List.append_assoc, h.n]; exact (Mt.new l.1).mono _
        · rw [← List.append_assoc, h.n, show τ.length + 1 = (τ ++ [oa]).length by simp]; exact Mt.new l.2
  · cases e

variable [π]

/-- All 256 entries were found. -/
def entryOk (s : S) (kind : Nat) (x msg : Str) : Bool :=
  match factOf s x (room kind) with
  | some (.pre k n, [m]) => k == kind && m == msg && (n % 3 == 0 || kind != 0) && Nat.ble n 1008 && s.known.any fun
    | (.eq c d, true) => d == c256 && factOf s c 8 == some (.cnt kind n, [msg])
    | _ => false
  | _ => false

variable {π}

theorem entryOk_ok (h : Ok T P M τ s) {kind x msg} (e : entryOk s kind x msg = true) : x.solid = true ∧ ∃ n, (n % 3 = 0 ∨ kind ≠ 0) ∧
    Begins kind (x.bytes τ) (firsts kind (msg.bytes τ) n) ∧ (firsts kind (msg.bytes τ) n).length = 256 ∧ n ≤ 1008 := by
  unfold entryOk at e
  split at e
  · rename_i k n m q
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, List.any_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨⟨⟨rfl, rfl⟩, a⟩, le⟩, c, hc, e⟩ := e
    split at e
    · simp only [Bool.and_eq_true, beq_iff_eq] at e
      have := (h.known _ hc).2.2 rfl
      simp only [e.1, Cond.Holds, nat_c256] at this
      exact ⟨(solid_fact q).1, n, a, pre_ok h q, (cnt_ok h e.2).1.symm.trans this, le⟩
    · cases e
  · cases e

/-! ## The challenge -/

variable [π]

def chal (n : Nat) (c : Str) : Cond N := .sat (.inr (.fact (.chal n) [c] []))

def challenger (lam : Nat) (args : List Arg) (s : S) : Option (S × List Str) :=
  match args with
  | [.part z] =>
    let c := sub (base s z) 0 lam
    if streams s 136 c z 0 then
      some ((s.push (fact (.offs z.len) [c])).push ⟨.free, some (.not (chal z.len c), true)⟩, [atom s.n 128, atom (s.n + 1) 8])
    else none
  | _ => none

variable {π}

theorem challenger_ok {lam len : Nat} : Sound (sem T P M).sponge (challenger lam) (challenge T 0 len P.τ) := by
  intro args s s' outs τ i e h k
  unfold challenger at e
  split at e
  · rename_i z
    dsimp only at e
    split at e <;> cases e
    generalize sub (base s z) 0 lam = c at *
    obtain ⟨ez, bm, -, sz⟩ := streams_ok (rate := 136) h (by decide) (by decide) ‹_›
    match i, k with
    | [iz], ⟨kz, _⟩ =>
      refine ⟨trivial, fun o p l => ?_⟩
      obtain ⟨oa, oc, rfl, ll⟩ := two (a := 128) (b := 8) l
      · replace l := ll
        have ez : iz = take (shake256 (c.bytes τ)) z.len := by rw [Mt.eq kz sz, ez, bytesAt_zero]; unfold shake256; rfl
        simp only [challenge, List.getElem!_cons_zero, List.getElem!_cons_succ, ez] at p
        have h1 := h.push (fact_ok (M := M) (op := .offs z.len) (xs := [c]) (b := oa) (by simp [bm]) ⟨l.1, fun os e => by
          change Math.Dsa.challenge _ (take (shake256 (c.bytes τ)) _) = _ at e
          rw [e] at p; exact p.2⟩)
        have bc := Str.below_le (show τ.length ≤ (τ ++ [oa]).length by simp) bm
        have h2 := h1.push (e := ⟨.free, some (.not (chal z.len c), true)⟩) (x := oc) ⟨rfl, trivial, fun w e => by
          cases e
          refine ⟨l.2, by simpa [Cond.under, chal, Sem.sponge, sem, X.below] using bc, ?_⟩
          change (_ ↔ ¬ (Math.Dsa.challenge _ (take (shake256 (c.bytes (τ ++ [oa]))) _)).isSome) ∧ _
          rw [Str.bytes_mono bm]
          split at p <;> simp_all⟩
        refine ⟨[oa] ++ [oc], by rwa [← List.append_assoc], ?_, ?_, trivial⟩
        · rw [← List.append_assoc, h.n]; exact (Mt.new l.1).mono _
        · rw [← List.append_assoc, h.n, show τ.length + 1 = (τ ++ [oa]).length by simp]; exact Mt.new l.2
  · cases e

variable [π]

/-- Atom o holds the offsets of the challenge for c. -/
def offsFor (s : S) (o : Nat) : Option Str :=
  match factOf s (atom o 128) 128 with
  | some (.offs n, [c]) => if 8 ≤ n ∧ knows s (.chal n) [c] ∧ n ≤ 272 then some c else none
  | _ => none

def offsetsAt (P : Params) (τ : List Bytes) (o : Nat) : List Nat := offsetsOf P.τ ((atom o 128).bytes τ)

variable {π}

theorem offsFor_ok (v : Valid P) (h : Ok T P M τ s) {o c} (e : offsFor s o = some c) :
    sampleInBall P (c.bytes τ) = some (ofOffsets (offsetsAt P τ o)) ∧ (offsetsAt P τ o).length = P.τ ∧
      (∀ x ∈ offsetsAt P τ o, 1 ≤ x ∧ x ≤ 512) ∧ ((offsetsAt P τ o).map fun o => (512 - o) % 256).Nodup := by
  unfold offsFor at e
  split at e
  · split at e <;> cases e
    rename_i n q r
    obtain ⟨b, m, -, -, k⟩ := factOf_ok h q
    obtain ⟨os, e⟩ := Option.isSome_iff_exists.1 (knows_ok h r.2.1)
    rw [offsetsAt, k m.1, m.2 os e]
    exact sampleInBall_eq (by rcases v with rfl | rfl | rfl <;> decide) r.1 e
  · cases e

theorem offsFor_full (h : Ok T P M τ s) {o c} (e : offsFor s o = some c) : FullC P (c.bytes τ) := by
  unfold offsFor at e
  split at e
  · split at e <;> cases e
    rename_i n q r
    obtain ⟨os, e⟩ := Option.isSome_iff_exists.1 (knows_ok h r.2.1)
    exact fullC_iff.2 (Option.isSome_iff_exists.2 ⟨os, challenge_more r.1 r.2.2 e⟩)
  · cases e

theorem nat_offset (o j : Nat) (hj : j < 64) : Str.nat τ [.seg ⟨o, 2 * j, 2⟩] = (field 16 false ((atom o 128).bytes τ) j).toNat := by
  have : [Piece.seg ⟨o, 2 * j, 2⟩] = sub (atom o 128) (2 * j) 2 := by
    have a : Nat.ble 128 (2 * j) = false := by simp [← Bool.not_eq_true, Nat.ble_eq]; omega
    have b : Nat.ble (128 - 2 * j) 2 = decide (j = 63) := by rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]; omega
    by_cases c : j = 63
    · subst c; simp [sub, atom, Str.part, Str.drop, Str.take, Piece.len, Piece.drop, Str.norm, Str.push]
    · simp [sub, atom, Str.part, Str.drop, Str.take, Piece.len, a, Piece.drop, b, c, Piece.take, Str.norm, Str.push]
  rw [this, Str.nat, bytes_sub, part, little_eq, List.map_take, List.map_drop,
    (join_take_drop (c := 8) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hx); exact y.isLt) 2).1,
    (join_take_drop (c := 8) (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (2 * j)).2, ← little_eq]
  rw [field, Lanes.bits, show 8 * (2 * j) = 16 * j by omega]
  simp only [Bool.false_eq_true, false_and, ite_false, Nat.shiftRight_eq_div_pow]
  rfl

variable [π]

def upToRule (τc : Nat) (s : S) (x : Str) (bound : Nat) : Bool :=
  match x with
  | [.seg ⟨o, lo, 2⟩] => lo % 2 == 0 && Nat.blt (lo / 2) τc && Nat.ble 512 bound && (offsFor s o).isSome
  | _ => false

variable {π}

theorem tau_le (v : Valid P) : P.τ ≤ 60 := by rcases v with rfl | rfl | rfl <;> decide

theorem upToRule_ok (v : Valid P) (h : Ok T P M τ s) {x k} (e : upToRule P.τ s x k = true) : x.nat τ ≤ k := by
  unfold upToRule at e
  split at e
  · rename_i o lo
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq, Option.isSome_iff_exists] at e
    obtain ⟨⟨⟨a, b⟩, c⟩, _, d⟩ := e
    have := tau_le v
    rw [show lo = 2 * (lo / 2) by omega, nat_offset _ _ (by omega)]
    exact Nat.le_trans ((offsFor_ok v h d).2.2.1 _ (List.mem_map.2 ⟨_, List.mem_range.2 b, rfl⟩)).2 c
  · cases e

variable [π]

/-- The strings at the addresses computed from the offsets in atom o. -/
def ats (τc : Nat) (l : Str) (o step n : Nat) : List Arg := (List.range τc).map fun j => .at l [.seg ⟨o, 2 * j, 2⟩] step n

variable {π}

theorem args_map {f : Nat → Arg} {g : Nat → Bytes} : ∀ {l : List Nat} {i}, Args τ (l.map f) i → (∀ j ∈ l, ∀ b, (f j).Is τ b → b = g j) → i = l.map g
  | [], [], _, _ => rfl
  | j :: l, b :: i, k, h => by rw [h j (by simp) b k.1, args_map k.2 fun j hj => h j (by simp [hj])]; rfl

theorem ats_ok (v : Valid P) {l o step n i} (k : Args τ (ats P.τ l o step n) i) (sl : l.solid = true) (fit : step * 512 + n ≤ l.len)
    (r : ∀ x ∈ offsetsAt P τ o, 1 ≤ x ∧ x ≤ 512) : i = (offsetsAt P τ o).map fun x => part (l.bytes τ) (step * x) n := by
  rw [offsetsAt, offsetsOf, List.map_map]
  refine args_map k fun j hj b ⟨_, lb, c, m, e⟩ => ?_
  have := tau_le v
  have le := Nat.mul_le_mul_left step (r _ (List.mem_map.2 ⟨j, hj, rfl⟩)).2
  have lc := m.length
  rw [nat_offset _ _ (by have := List.mem_range.1 hj; omega)] at e
  rw [← m.eq sl]
  refine List.ext_getElem? fun t => ?_
  simp only [Function.comp, part, List.getElem?_take, List.getElem?_drop]
  split
  · exact e t ‹_› (by omega)
  · exact List.getElem?_eq_none (by omega)

/-! ## Joins -/

variable [π]

def holds (s : S) (n : N) (x : Str) : Bool :=
  match n with
  | .inr (.fact .any _ []) => true
  | .inr (.fact (.cnt kind n) [msg] []) => (match factOf s x 8 with
    | some (.cnt k n', [m]) => k == kind && m == msg &&
      (n' == n || Nat.ble n' n && (n' % 3 == 0 || kind != 0) && look (.lt x c256) s.known == some false)
    | _ => false)
  | .inr (.fact (.pre kind n) [msg] []) => (match factOf s x (room kind) with
    | some (.pre k n', [m]) => k == kind && m == msg && (n' == n || Nat.ble n' n && (n' % 3 == 0 || kind != 0) && s.known.any fun
      | (.lt c d, false) => d == c256 && factOf s c 8 == some (.cnt kind n', [msg])
      | _ => false)
    | _ => false)
  | .inr (.fact (.offs n) [c] []) => (match factOf s x 128 with
    | some (.offs n', [m]) => m == c && (n' == n || Nat.ble 8 n' && Nat.ble n' n && knows s (.chal n') [c])
    | _ => false)
  | _ => false

def facts : Facts N where
  below | .inl n => n.below | .inr x => x.below
  holds := holds
  decide s | .inr (.fact (.chal 272) [c] []) => if knows s (.chal 136) [c] then some true else none | _ => none

variable {π}

theorem facts_ok : facts.Ok (sem T P M).sponge where
  below := by funext n; cases n <;> rfl
  holds {s n x τ b} e h m := by
    simp only [facts, holds] at e
    split at e
    · trivial
    · split at e
      · rename_i q
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq] at e
        obtain ⟨⟨rfl, rfl⟩, e⟩ := e
        have c := (cnt_ok h q).1
        have l := m.length.trans (solid_fact q).2
        rw [Str.nat, ← m.eq (solid_fact q).1] at c
        refine (word_of l).trans (congrArg word (c.trans ?_))
        rcases e with rfl | ⟨⟨a1, a2⟩, a3⟩
        · rfl
        · have : ¬ _ < _ := mt (lt256 (h.known.look a3)).1 nofun
          rw [(cnt_ok h q).1] at this
          exact congrArg _ (firsts_full a2 a1 (Nat.le_of_not_lt this)).symm
      · cases e
    · split at e
      · rename_i q
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq, List.any_eq_true] at e
        obtain ⟨⟨rfl, rfl⟩, e⟩ := e
        have c := pre_ok h q
        rw [← m.eq (solid_fact q).1] at c
        refine ⟨m.length.trans (solid_fact q).2, ?_⟩
        rcases e with rfl | ⟨⟨a1, a2⟩, y, hy, a3⟩
        · exact c
        · split at a3
          · simp only [Bool.and_eq_true, beq_iff_eq] at a3
            have : ¬ _ < _ := mt (lt256 (v := false) (by have := (h.known _ hy).2; rwa [a3.1] at this)).1 nofun
            rw [(cnt_ok h a3.2).1] at this
            change Begins _ _ (firsts _ (Str.bytes τ _) _)
            rw [firsts_full a2 a1 (Nat.le_of_not_lt this)]; exact c
          · cases a3
      · cases e
    · split at e
      · rename_i q
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Nat.ble_eq] at e
        obtain ⟨rfl, e⟩ := e
        obtain ⟨b', k, -, -, eq⟩ := factOf_ok h q
        rw [m.eq (solid_fact q).1, eq k.1]
        rcases e with rfl | ⟨⟨a1, a2⟩, a3⟩
        · exact k
        · obtain ⟨os, e⟩ := Option.isSome_iff_exists.1 (knows_ok h a3)
          exact ⟨k.1, fun os' e' => by rw [k.2 os e]; exact Option.some.inj ((challenge_more a1 a2 e).symm.trans e')⟩
      · cases e
    · cases e
  decide {s n v τ} e h := by
    simp only [facts] at e
    split at e
    · split at e <;> cases e
      obtain ⟨os, e⟩ := Option.isSome_iff_exists.1 (knows_ok (op := .chal 136) h ‹_›)
      exact ⟨fun _ => rfl, fun _ => Option.isSome_iff_exists.2 ⟨os, challenge_more (n := 136) (n' := 272) (by decide) (by decide) e⟩⟩
    · cases e

variable [π]

/-- A candidate for the joined values: the fact that covers the most bytes of the stream, or else what the leaves share. -/
def guess (s : S) (ls : List (Leaf N)) : Option (List (List (Top.Part N))) :=
  (shared (fun _ _ => none) s.n ls).map fun c => c.zipIdx.map fun (d, j) =>
    let xs := ls.map fun l => (l.st, strAt l.vals j)
    let reach : Op → Nat | .pre _ n | .cnt _ n | .offs n => n | _ => 0
    if d.all fun | .keep (.junk _) => true | _ => false then
      match (xs.filterMap fun x => factOf x.1 x.2 x.2.len).foldl (fun b f => if reach b.1 < reach f.1 then f else b) (.any, []) with
      | (.any, _) => match xs.findSome? fun x => match (x.1.zero x.2).1 with | c@(.not (.sat _)) => some c | _ => none with
        | some z => [.fact (.inr (.fact .any [] [])) 8 (some (z, true))]
        | none => match xs with
          | [(_, [.const 1 8]), (t, [.const 0 8])] => match t.known with
            | (c, v) :: _ => [.fact (.inr (.fact .any [] [])) 8 (some (if v then c else .not c, true))]
            | _ => d
          | _ => d
      | (op, m) => [.fact (.inr (.fact op m [])) (partsLen d) none]
    else d

end PQ.Dsa
