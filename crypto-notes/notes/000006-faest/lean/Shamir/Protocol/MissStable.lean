import Shamir.Protocol.MissShape
/-! The steps of a check, and what they leave unchanged. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses)
open List (finRange range)
variable {n : Nat} {G : Committee n}

theorem opsFrom_append (S : Settings n) (inputs) (before a b : List Instr) :
    S.opsFrom inputs before (a ++ b) = S.opsFrom inputs before a ++ S.opsFrom inputs (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [Settings.opsFrom]
  | cons i a ih => simp [Settings.opsFrom, ih]

theorem path_at (S : Settings n) (inputs a i c) :
    S.path inputs (a ++ i :: c) = S.path inputs a ++ (S.ops inputs a i ++ S.opsFrom inputs (a ++ [i]) c) := by
  simp [Settings.path, opsFrom_append, Settings.opsFrom]

theorem opsFrom_split (S : Settings n) (inputs) (before rest : List Instr) {r : Nat} {op} (h : (S.opsFrom inputs before rest)[r]? = some op) :
    ∃ a i c k, rest = a ++ i :: c ∧ r = (S.opsFrom inputs before a).length + k ∧ (S.ops inputs (before ++ a) i)[k]? = some op := by
  induction rest generalizing before r with
  | nil => cases h
  | cons i rest ih =>
    rcases split (a := S.ops inputs before i) h with h | ⟨t, e, h⟩
    · exact ⟨[], i, rest, r, rfl, by simp [Settings.opsFrom], by simpa using h⟩
    · obtain ⟨a, j, c, k, e1, e2, h⟩ := ih _ h
      exact ⟨i :: a, j, c, k, by simp [e1], by simp [Settings.opsFrom, e, e2]; omega, by simpa using h⟩

section
variable (S : Settings n) (a : List Instr) (fresh : Items)

def off (m : Nat) : Nat := ((range m).flatMap (S.stage a fresh)).length
def certLen (m : Nat) : Nat := if m = 0 ∨ S.refill a m ≠ [] then 4 else 0
def tailLen (m : Nat) : Nat := if m % 2 = 0 ∧ S.parts a m then 2 else 1

theorem length_cert (m) : (certPart S a fresh m).length = certLen S a m := by
  unfold certPart certLen
  by_cases z : m = 0
  · simp [z, Settings.certify]
  · by_cases e : S.refill a m = [] <;> simp [z, e, Settings.certify]

theorem length_tail (m) : (tailPart S a m).length = tailLen S a m := by
  unfold tailPart tailLen reveal
  by_cases z : m % 2 = 0 <;> cases S.parts a m <;> simp [z]

theorem off_succ (m) : off S a fresh (m + 1) = off S a fresh m + certLen S a m + 1 + tailLen S a m := by
  simp only [off, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, stage_eq,
    length_cert, List.length_cons, length_tail]
  omega

theorem stage_at {L m k : Nat} {op} (h : m < L) (e : (S.stage a fresh m)[k]? = some op) :
    ((range L).flatMap (S.stage a fresh))[off S a fresh m + k]? = some op := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases x : m < L
    · exact some_left _ (ih x)
    · obtain rfl : m = L := by omega
      exact some_right _ (by simpa using e)

theorem stage_split {L t : Nat} {op} (e : ((range L).flatMap (S.stage a fresh))[t]? = some op) :
    ∃ m k, m < L ∧ t = off S a fresh m + k ∧ (S.stage a fresh m)[k]? = some op := by
  induction L with
  | zero => cases e
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append] at e
    rcases split e with e | ⟨k, x, e⟩
    · obtain ⟨m, k, l, y⟩ := ih e
      exact ⟨m, k, by omega, y⟩
    · exact ⟨L, k, by omega, x, by simpa using e⟩
end

def Idle : Op n → Prop
  | .spread _ | .verify .. => True
  | op => CertOp op

/-- The steps of a check, with their places. -/
def Cases (path : List (Op n)) (Y : Pos) : Prop := ∀ t, Y.b ≤ t → t ≤ Y.last →
  Idle (opAt path t) ∨ (∃ m, m < 2 * Y.f + 3 ∧ t = Y.tk m) ∨ (∃ s, s ≤ Y.f ∧ t = Y.rs s) ∨ ∃ s, s ≤ Y.f + 1 ∧ t = Y.tf s

theorem CertOp.idle {op : Op n} (h : CertOp op) : Idle op := by cases op <;> first | exact h | trivial

theorem chk_path (S : Settings n) (inputs a c) (hv : (S.plan a).Valid (unchecked a)) :
    let Y := posOf S inputs a
    let path := S.path inputs (a ++ .check :: c)
    Chk path Y ∧ Cases path Y ∧ Y.last + 1 = (S.path inputs a).length + (S.ops inputs a .check).length := by
  intro Y path
  let fresh := freshWires inputs a
  let base := (S.path inputs a).length
  let L := 2 * (S.plan a).folds.length + 3
  have hf : Y.f = (S.plan a).folds.length := rfl
  have htk (m) : Y.tk m = base + off S a fresh m + certLen S a m := rfl
  have hcm : Y.cm = base + off S a fresh L := rfl
  have hb : Y.b = base + 1 := rfl
  have hp : Y.parts = S.parts a := rfl
  have eo : S.ops inputs a .check = (range L).flatMap (S.stage a fresh) ++
    .compare :: reveal (S.parts a L) (.verify a.length (S.plan a) (unchecked a) (S.parts a L)) := rfl
  have ep : path = S.path inputs a ++ (S.ops inputs a .check ++ S.opsFrom inputs (a ++ [.check]) c) := path_at ..
  have at_ {k : Nat} {op} (h : (S.ops inputs a .check)[k]? = some op) {t} (e : t = base + k) : opAt path t = op := by
    rw [ep, e]; exact opAt_some (some_right _ (some_left _ h))
  have st {m k : Nat} {op} (h : m < L) (e : (S.stage a fresh m)[k]? = some op) {t} (et : t = base + (off S a fresh m + k)) : opAt path t = op :=
    at_ (eo ▸ some_left _ (stage_at S a fresh h e)) et
  have tl {m k : Nat} {op} (h : m < L) (e : (tailPart S a m)[k]? = some op) {t} (et : t = Y.tk m + 1 + k) : opAt path t = op :=
    st h (k := (certPart S a fresh m).length + (k + 1)) (by rw [stage_eq]; exact some_right _ (by simpa using e))
      (by rw [et, htk, length_cert]; omega)
  have fin {k : Nat} {op} (e : (Op.compare :: reveal (S.parts a L) (.verify a.length (S.plan a) (unchecked a) (S.parts a L)))[k]? = some op)
      {t} (et : t = Y.cm + k) : opAt path t = op := at_ (eo ▸ some_right _ e) (by rw [et, hcm, off]; omega)
  have succ := off_succ S a fresh
  have tf (s) : Y.tf s = Y.tk (2 * s) + tailLen S a (2 * s) := by
    simp only [Pos.tf, tailLen, hp, Nat.mul_mod_right, true_and]; split <;> rfl
  have odd (s) : tailLen S a (2 * s + 1) = 1 := ite_eq_right (by omega)
  have hl : Y.last = Y.cm + 1 + if S.parts a L then 1 else 0 := rfl
  have len : (S.ops inputs a .check).length = off S a fresh L + 2 + if S.parts a L then 1 else 0 := by
    rw [eo, List.length_append, off]; unfold reveal; split <;> simp
  refine ⟨⟨st (m := 0) (k := 1) (by omega) rfl (by simp [hb, off]), fun m h => ?_, by rw [hb, htk]; simp [certLen]; omega,
    fun s h => tl (m := 2 * s) (k := 0) (by omega) ?_ rfl, fun s h => ?_, fun s h => tl (m := 2 * s + 1) (k := 0) (by omega) ?_ rfl,
    fun s h => ?_, fun s h => ?_, ?_, fin (k := 0) rfl rfl, ?_, hv⟩, fun t h1 h2 => ?_, by rw [len, hl, hcm]; omega⟩
  · exact st h (k := (certPart S a fresh m).length + 0) (by rw [stage_eq]; exact some_right _ rfl) (by rw [htk, length_cert]; omega)
  · simp only [tailPart, Nat.mul_mod_right, ite_true, hp, Nat.mul_div_cancel_left s (by decide : 0 < 2), reveal]
    cases S.parts a (2 * s) <;> rfl
  · refine tl (m := 2 * s) (k := if S.parts a (2 * s) then 1 else 0) (by omega) ?_ rfl
    simp only [tailPart, Nat.mul_mod_right, ite_true, hp, Nat.mul_div_cancel_left s (by decide : 0 < 2), reveal]
    cases S.parts a (2 * s) <;> rfl
  · rw [tailPart, ite_eq_right (by omega), show (2 * s + 1) / 2 = s by omega]; rfl
  · rw [tf, htk, htk, succ]; omega
  · rw [Pos.rs, htk, htk, show 2 * (s + 1) = 2 * s + 1 + 1 by omega, succ (2 * s + 1), odd]; omega
  · rw [tf, htk, hcm, show L = 2 * (Y.f + 1) + 1 by omega, succ]; omega
  · refine fin (k := 1 + if S.parts a L then 1 else 0) ?_ (by rw [hl]; omega)
    show _ = some (Op.verify a.length (S.plan a) (unchecked a) (S.parts a L))
    unfold reveal; cases S.parts a L <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, t = base + k := ⟨t - base, by omega⟩
    have lt : k < (S.ops inputs a .check).length := by omega
    have e := List.getElem?_eq_getElem lt
    rw [at_ e rfl]
    generalize (S.ops inputs a .check)[k] = op at e
    rw [eo] at e
    rcases split e with e | ⟨k', -, e⟩
    · obtain ⟨m, j, l, hk, e⟩ := stage_split S a fresh e
      rw [stage_eq] at e
      rcases split e with e | ⟨j', hj, e⟩
      · exact .inl (certOp_part _ _ _ _ _ (List.mem_of_getElem? e)).idle
      rw [length_cert] at hj
      cases j' with
      | zero => exact .inr (.inl ⟨m, l, by rw [htk]; omega⟩)
      | succ j' =>
        rw [List.getElem?_cons_succ] at e
        have lt := (List.getElem?_eq_some_iff.1 e).1
        rw [length_tail] at lt
        by_cases z : m % 2 = 0
        · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
          by_cases y : j' + 1 = tailLen S a (2 * s)
          · exact .inr (.inr (.inr ⟨s, by omega, by rw [tf, htk]; omega⟩))
          · have pt : S.parts a (2 * s) = true := by
              cases x : S.parts a (2 * s)
              · simp [tailLen, x] at lt y; omega
              · rfl
            obtain rfl : j' = 0 := by simp [tailLen, pt] at lt y; omega
            simp only [tailPart, z, ite_true, reveal, pt] at e
            cases e; exact .inl trivial
        · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
          rw [odd] at lt
          exact .inr (.inr (.inl ⟨s, by omega, by rw [Pos.rs, htk]; omega⟩))
    · have m := List.mem_of_getElem? e
      unfold reveal at m
      split at m <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl | rfl <;> exact .inl trivial

theorem verify_ops (S : Settings n) (inputs a i) {k : Nat} {q p ps b} (h : (S.ops inputs a i)[k]? = some (.verify q p ps b)) :
    i = .check ∧ k + 1 = (S.ops inputs a i).length := by
  have m := List.mem_of_getElem? h
  have c : Op.verify q p ps b ∉ (if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []) := by
    split
    · nofun
    · exact fun h => certOp_certify S a 0 _ [] _ h
  have r (b') (o : Op n) (x : Op.verify q p ps b ∈ reveal b' o) : o = .verify q p ps b := by
    unfold reveal at x; split at x <;> simp at x <;> exact x.symm
  cases i with
  | check =>
    refine ⟨rfl, ?_⟩
    rcases split (a := (range _).flatMap _) h with e | ⟨j, rfl, e⟩
    · obtain ⟨m, _, h⟩ := List.mem_flatMap.1 (List.mem_of_getElem? e)
      rw [stage_eq] at h
      rcases List.mem_append.1 h with h | h
      · exact (certOp_part _ _ _ _ _ h).elim
      rcases List.mem_cons.1 h with h | h
      · cases h
      unfold tailPart at h
      split at h
      · cases r _ _ h
      · cases List.mem_singleton.1 h
    · simp only [Settings.ops, List.length_append, List.length_cons]
      unfold reveal at e ⊢
      split at e <;> rename_i x <;> simp only [x, ite_true, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil] <;>
        (match j, e with
          | 0, e => cases e
          | 1, e => first | omega | cases e
          | 2, e => first | omega | cases e
          | j + 3, e => simp at e)
  | opening x =>
    rcases List.mem_append.1 m with h | h
    · exact absurd h c
    · cases r _ _ h
  | give x =>
    rcases List.mem_append.1 m with h | h
    · exact absurd h c
    · cases List.mem_singleton.1 h
  | layer ps => simp [Settings.ops] at m
  | _ => cases List.mem_singleton.1 m

/-! ## One step -/

theorem succ (F : Full G) (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl

theorem find_none {l : Items} {it} (h : ∀ e ∈ l, e.1 ≠ it) : l.zipIdx.find? (·.1.1 = it) = none :=
  List.find?_eq_none.2 fun e he => by simpa using h e.1 (List.fst_mem_of_mem_zipIdx he)

theorem share_keep (F : Full G) (t j) {it} (nw : ∀ w, it ≠ .wire w) (nd : ∀ e ∈ (F.op t).draws, e.1 ≠ it)
    (nt : ∀ l, F.op t = .take l → ∀ e ∈ l, e.1 ≠ it) (nr : ∀ q p ps s, F.op t = .reshare q p ps s → ∀ x, it ≠ .reshared q s x) :
    (F.state (t + 1) j).share it = (F.state t j).share it := by
  have d (op : Op n) (e : F.op t = op) : ((F.me t j).drawn op (F.inbox t j)).share it = (F.state t j).share it := by
    subst e; simp only [Me.drawn, find_none nd]; rfl
  rw [succ]
  generalize e : F.op t = op
  replace d := d op e
  cases op with
  | take l =>
    have : l.lookup it = none := List.lookup_eq_none_iff.2 fun x hx => by simpa using (nt l e x hx).symm
    simp only [Me.update, this]; exact d
  | reshare q p ps s =>
    cases it with
    | reshared q' s' slot =>
      funext k
      show ((F.me t j).drawn _ _).share _ k + (if _ then _ else 0) = _
      rw [ite_eq_right fun ⟨a, b, _⟩ => nr _ _ _ _ e slot (by rw [a, b]), d]
      grind
    | _ => exact d
  | input | layer | settle => cases it <;> first | exact d | exact absurd rfl (nw _)
  | _ => exact d

theorem chain {α : Type} (f : Nat → α) {a b : Nat} (h : a ≤ b) (s : ∀ t, a ≤ t → t < b → f (t + 1) = f t) : f b = f a := by
  induction h with
  | refl => rfl
  | @step t le ih => rw [s t le (Nat.lt_succ_self _), ih fun u x y => s u x (Nat.lt_succ_of_lt y)]

theorem Chk.mono {path : List (Op n)} {Y : Pos} (c : Chk path Y) {m m'} (h : m < m') (l : m' < 2 * Y.f + 3) : Y.tk m + 1 < Y.tk m' := by
  induction m' with
  | zero => omega
  | succ k ih =>
    have : Y.tk k + 1 < Y.tk (k + 1) := by
      by_cases z : k % 2 = 0
      · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
        have := c.ord1 s (by omega); unfold Pos.tf at this; omega
      · obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 1 := ⟨k / 2, by omega⟩
        exact c.ord2 s (by omega)
    by_cases e : m = k
    · exact e ▸ this
    · have := ih (by omega) (by omega); omega

variable {F : Full G} {Y : Pos}

theorem needs_place {q p m it} (h : it ∈ needs q p m) : (m % 2 = 0 ∧ ∃ k, it = .toss q (m / 2) k) ∨
    (m % 2 = 1 ∧ ((∃ x, it = .reshared q (m / 2) x) ∨ ∃ l, it = .part q l)) := by
  unfold needs at h
  split at h
  · next z => obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨z, _, rfl⟩
  · refine .inr ⟨by omega, ?_⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inl ⟨_, rfl⟩
    · split at h
      · obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact .inr ⟨_, rfl⟩
      · cases h

/-- One step of a check. -/
theorem step (c : Chk F.path Y) (k : Cases F.path Y) {t} (h1 : Y.b ≤ t) (h2 : t ≤ Y.last) (j) :
    (∀ w, (F.state (t + 1) j).share (.wire w) = (F.state t j).share (.wire w)) ∧ (F.state (t + 1) j).pub = (F.state t j).pub ∧
    (∀ s, t ≠ Y.tf s → (F.state (t + 1) j).tosses Y.q s = (F.state t j).tosses Y.q s) ∧
    ∀ it, Role Y.q it → (∀ m, m < 2 * Y.f + 3 → t = Y.tk m → it ∉ needs Y.q Y.p m) → (∀ s x, t = Y.rs s → s ≤ Y.f → it ≠ .reshared Y.q s x) →
      (F.state (t + 1) j).share it = (F.state t j).share it := by
  have nw {it} (r : Role Y.q it) : ∀ w, it ≠ .wire w := by rcases r with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> nofun
  rcases k t h1 h2 with o | ⟨m, l, ht⟩ | ⟨s, l, ht⟩ | ⟨s, l, ht⟩
  · rw [succ]
    unfold Full.op
    generalize opAt F.path t = op at o
    cases op with
    | draw d u =>
      refine ⟨fun w => ?_, rfl, fun _ _ => rfl, fun it r _ _ => ?_⟩ <;>
        (simp only [Me.update, Me.drawn, Op.draws]
         rw [find_none fun e he x => by
          rcases (o e he).1 with ⟨_, y⟩ | ⟨_, y⟩ | ⟨_, _, y⟩ <;> rw [y] at x <;>
            first | (subst x; rcases r with ⟨_, _, r⟩ | ⟨_, _, r⟩ | ⟨_, r⟩ <;> cases r) | cases x]
         rfl)
    | compare | gamma | certify | spread | verify => exact ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
    | _ => exact o.elim
  · have e : F.op t = _ := (congrArg F.op ht).trans (c.take m l)
    refine ⟨fun w => ?_, by rw [succ, e]; rfl, fun _ _ => by rw [succ, e]; rfl, fun it r h _ => ?_⟩
    · have : ((needs Y.q Y.p m).map fun it => (it, Y.taken it)).lookup (Item.wire w) = none := List.lookup_eq_none_iff.2 fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        simpa using (nw (needs_role hy) w).symm
      rw [succ, e]; simp only [Me.update, this]; rfl
    · refine share_keep F _ j (nw r) (by rw [e]; nofun) (fun l' e' x hx y => ?_) (by rw [e]; nofun)
      rw [e] at e'; cases e'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact h m l ht (y ▸ hz)
  · have e : F.op t = _ := (congrArg F.op ht).trans (c.resh s l)
    refine ⟨fun w => by rw [succ, e]; rfl, by rw [succ, e]; rfl, fun _ _ => by rw [succ, e]; rfl, fun it r _ h => ?_⟩
    refine share_keep F _ j (nw r) (by rw [e]; nofun) (by rw [e]; nofun) fun _ _ _ _ e' x => ?_
    rw [e] at e'; cases e'; exact h s x ht l
  · have e : F.op t = _ := (congrArg F.op ht).trans (c.toss s l)
    refine ⟨fun w => by rw [succ, e]; rfl, by rw [succ, e]; rfl, fun s' ne => ?_, fun it r _ h => by rw [succ, e]; rfl⟩
    rw [succ, e]
    exact ite_eq_right fun ⟨_, y⟩ => ne (y ▸ ht)

variable {C : Choice n} {P : Program} {D : Nat}

theorem mem_take_flatMap {path : List (Op n)} {t id} : id ∈ (path.take t).flatMap Op.stocked ↔ ∃ d, d < t ∧ id ∈ (opAt path d).stocked := by
  constructor
  · intro h
    obtain ⟨op, m, h⟩ := List.mem_flatMap.1 h
    obtain ⟨d, e⟩ := List.getElem?_of_mem m
    rw [List.getElem?_take] at e
    split at e
    · next l => exact ⟨d, l, opAt_some e ▸ h⟩
    · cases e
  · intro ⟨d, l, h⟩
    rcases opAt_cases path d with e | e
    · exact List.mem_flatMap.2 ⟨_, List.mem_of_getElem? (i := d) (by rw [List.getElem?_take, ite_eq_left l, e]), h⟩
    · rw [e] at h; cases h

theorem mem_stocked {op : Op n} {id} : id ∈ op.stocked ↔ ∃ A, (Item.stock id, A) ∈ op.draws := by
  simp only [Op.stocked, List.mem_filterMap]
  constructor
  · rintro ⟨⟨it, A⟩, m, e⟩
    cases it <;> simp at e
    exact ⟨A, e ▸ m⟩
  · exact fun ⟨A, m⟩ => ⟨_, m, rfl⟩

theorem stock_keep (g : F.Good C P D) {d id} (h : id ∈ (F.op d).stocked) (j) {t} (l : d + 1 ≤ t) :
    (F.state t j).share (.stock id) = (F.state (d + 1) j).share (.stock id) := by
  refine chain (fun t => (F.state t j).share (.stock id)) l fun u x _ => share_keep F u j nofun (fun e he y => ?_)
    (fun l e x hx => ((shape g).take u l e x hx).1 id) (fun _ _ _ _ _ _ => nofun)
  have m : id ∈ (F.op u).stocked := mem_stocked.2 ⟨e.2, y ▸ he⟩
  have some {v} (h : id ∈ (F.op v).stocked) : F.path[v]? = some (F.op v) :=
    (opAt_cases F.path v).resolve_right fun e => by rw [Full.op, e] at h; cases h
  exact (flat_apart (fits g).stocked).2 d u _ _ (some h) (some m) (by omega) _ h _ m rfl

theorem lookup_map {l : List Item} (f : Item → Nat) {it} (h : it ∈ l) : (l.map fun x => (x, f x)).lookup it = some (f it) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : it = a
    · simp [e]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne e]
      exact ih ((List.mem_cons.1 h).resolve_left e)

theorem at_reshare {t q p ps s} (e : F.op t = .reshare q p ps s) (j) :
    (∀ slot x, slot ∈ p.slots s → (F.state (t + 1) j).share (.reshared q s slot) x = (F.state t j).share (.reshared q s slot) x +
      G.scheme.unit.scale ((F.inbox t j).total .big (.sum ((p.slots s).idxOf slot))) j x) ∧
    (F.state (t + 1) j).published = (F.state t j).published ++ (range (p.slots s).length).map fun k => (F.inbox t j).total .big (.sum k) := by
  rw [succ, e]
  refine ⟨fun slot x hm => ?_, rfl⟩
  show (F.state _ j).share _ x + (if _ then _ else 0) = _
  rw [ite_eq_left ⟨rfl, rfl, hm⟩]; rfl

theorem at_toss {t q p s b} (e : F.op t = .toss q p s b) (j) :
    (F.state (t + 1) j).tosses q s = ((G.values j (F.op t) (F.inbox t j)).getD · 0) := by
  rw [succ, e]
  exact ite_eq_left ⟨rfl, rfl⟩

theorem at_take {t l it id} (e : F.op t = .take l) (h : l.lookup it = some id) (j) :
    (F.state (t + 1) j).share it = (F.state t j).share (.stock id) := by
  rw [succ, e]
  simp only [Me.update, h]; rfl

theorem stable (g : F.Good C P D) (c : Chk F.path Y) (k : Cases F.path Y) : Stable F Y := by
  have st {t} := step c k (t := t)
  have f0 := c.first
  have o3 := c.ord3
  have tkb {m} (l : m < 2 * Y.f + 3) : Y.b < Y.tk m ∧ Y.tk m < Y.cm := by
    have a := c.mono (m := 0) (m' := m)
    have b := c.mono (m := m) (m' := 2 * (Y.f + 1))
    unfold Pos.tf at o3
    by_cases z : m = 0 <;> by_cases y : m = 2 * (Y.f + 1) <;> subst_vars <;> omega
  have cl : Y.cm < Y.last := by unfold Pos.last; omega
  have rsb {s} (l : s ≤ Y.f) : Y.b ≤ Y.rs s ∧ Y.rs s < Y.last := by have := tkb (m := 2 * s + 1) (by omega); unfold Pos.rs; omega
  refine ⟨fun t j w h1 h2 => ?_, fun t j h1 h2 => ?_, fun j l => ?_, fun s slot j x hs hm => ?_, fun s t j hs h1 h2 => ?_,
    fun s j hs => ?_, fun s x hs hx => ?_⟩
  · exact chain (fun t => (F.state t j).share (.wire w)) h1 fun u x y => (st x (by omega) j).1 w
  · exact chain (fun t => (F.state t j).pub) h1 fun u x y => (st x (by omega) j).2.1
  · have := rsb (Nat.le_refl Y.f)
    refine chain (fun t => (F.state t j).share (.part Y.q l)) (by omega) fun u x y =>
      (st (by omega) (by omega) j).2.2.2 _ (.inr (.inr ⟨_, rfl⟩)) (fun m lm e h => ?_) nofun
    rcases needs_place h with ⟨_, _, h⟩ | ⟨z, -⟩
    · cases h
    · have := c.mono (m := m) (m' := 2 * Y.f + 1)
      unfold Pos.rs at x
      by_cases w : m = 2 * Y.f + 1
      · subst w; omega
      · omega
  · have := rsb hs
    have a := chain (fun t => (F.state t j).share (.reshared Y.q s slot)) (a := Y.rs s + 1) (b := Y.last) (by omega) fun u x y =>
      (st (by omega) (by omega) j).2.2.2 _ (.inr (.inl ⟨_, _, rfl⟩)) (fun m lm e h => by
        rcases needs_place h with ⟨_, _, h⟩ | ⟨z, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
        unfold Pos.rs at x
        rw [show 2 * (m / 2) + 1 = m by omega] at x; omega) fun s' _ e _ h => by cases h; omega
    exact (congrFun a x).trans ((at_reshare (c.resh s hs) j).1 slot x hm)
  · have := tkb (m := 2 * s) (by omega)
    have b : Y.b ≤ Y.tf s := by unfold Pos.tf; omega
    have a := chain (fun t => (F.state t j).tosses Y.q s) (a := Y.tf s + 1) (b := t) h1
      fun u x y => (st (by omega) (by omega) j).2.2.1 s (by omega)
    exact a.trans (at_toss (c.toss s hs) j)
  · exact (at_reshare (c.resh s hs) j).2
  · have e := c.take (2 * s) (by omega)
    have nd : Item.toss Y.q s x ∈ needs Y.q Y.p (2 * s) := by
      simp only [needs, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left s (by decide : 0 < 2)]
      exact List.mem_map_of_mem (List.mem_range.2 hx)
    obtain ⟨d, ld, hd⟩ := mem_take_flatMap.1 ((fits g).inStock (Y.tk (2 * s)) (Y.taken (.toss Y.q s x))
      (by rw [e]; exact List.mem_map.2 ⟨_, List.mem_map_of_mem nd, rfl⟩))
    obtain ⟨A, hA⟩ := mem_stocked.1 hd
    have certs : Certs F.path := g.path ▸ certs_path ..
    have sm : F.path[d]? = some (opAt F.path d) := (opAt_cases F.path d).resolve_right fun e => by rw [e] at hd; cases hd
    obtain ⟨l, y, el⟩ : ∃ l y, opAt F.path d = .draw l y := by
      generalize opAt F.path d = op at hA
      cases op with
      | draw l y => exact ⟨l, y, rfl⟩
      | layer => obtain ⟨_, _, h⟩ := List.mem_map.1 hA; cases h
      | _ => cases hA
    rw [el] at sm hA
    obtain ⟨c', m, mono, y', fresh, ids, b0, b1, b2, b3, -⟩ := certs.forth d l y _ _ sm hA
    rw [sm] at b0; cases b0
    have mem : (Item.stock (Y.taken (.toss Y.q s x)), Subfield.big) ∈ fresh ++ stockItems ids := by
      refine List.mem_append_right _ ?_
      simp only [Op.draws, List.mem_append, List.mem_map, List.mem_cons] at hA
      rcases hA with ⟨i, hi, h⟩ | ⟨_, rfl | ⟨_, _, rfl⟩, h⟩ <;> cases h
      exact List.mem_map_of_mem hi
    have lt : d + 3 < Y.tk (2 * s) := by
      refine Nat.lt_of_not_le fun z => ?_
      have : Y.tk (2 * s) = d + 1 ∨ Y.tk (2 * s) = d + 2 ∨ Y.tk (2 * s) = d + 3 := by omega
      rcases this with z | z | z <;> rw [z] at e
      · rw [opAt_some b1] at e; cases e
      · rw [opAt_some b2] at e; cases e
      · rw [opAt_some b3] at e; cases e
    refine ⟨d, c', m, mono, _, lt, opAt_some b1, opAt_some b3, mem, mem_take_flatMap.2 ⟨d, by omega, hd⟩, fun j =>
      ⟨stock_keep g hd j (by omega), fun t h1 h2 => ?_⟩⟩
    have tb := tkb (m := 2 * s) (by omega)
    have tl : Y.tf s ≤ Y.tk (2 * s) + 2 := by unfold Pos.tf; split <;> omega
    have a := chain (fun t => (F.state t j).share (.toss Y.q s x)) (a := Y.tk (2 * s) + 1) (b := t) h1 fun u z y =>
      (st (by omega) (by omega) j).2.2.2 _ (.inl ⟨_, _, rfl⟩) (fun m lm e h => by
        rcases needs_place h with ⟨_, _, h⟩ | ⟨z, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> cases h
        rw [show 2 * (m / 2) = m by omega] at z; omega) nofun
    exact a.trans ((at_take e (lookup_map Y.taken nd) j).trans (stock_keep g hd j (by omega)))

theorem shapeStep : ShapeStep := fun n G F C P D g => by
  have chk {a} (h : IsChk C F.out.opened a) : Chk F.path (posOf C.settings P.inputs a) ∧ Cases F.path (posOf C.settings P.inputs a) ∧
      (posOf C.settings P.inputs a).last + 1 = (C.settings.path P.inputs a).length + (C.settings.ops P.inputs a .check).length := by
    obtain ⟨c, e⟩ := h
    have br := Three.Paths.follow_branch C.listing F.out.opened
    rw [e] at br
    rw [g.path, Choice.path, e]
    exact chk_path _ _ _ _ (g.valid.plans a c br)
  refine ⟨shape g, fun a h => ⟨(chk h).1, stable g (chk h).1 (chk h).2.1⟩, fun r q p ps b e => ?_, fun a a' h h' l => ?_, fun a a' h h' l => ?_⟩
  · have sm : F.path[r]? = some (.verify q p ps b) := e ▸ (opAt_cases F.path r).resolve_right fun x => by rw [Full.op, x] at e; cases e
    rw [g.path, Choice.path, Settings.path] at sm
    cases r with
    | zero => cases sm
    | succ r =>
      obtain ⟨a, i, c, k, e1, e2, h⟩ := opsFrom_split _ _ _ _ (List.getElem?_cons_succ ▸ sm)
      rw [List.nil_append] at h
      obtain ⟨rfl, len⟩ := verify_ops _ _ _ _ h
      refine ⟨a, ⟨c, e1⟩, ?_⟩
      have := (chk ⟨c, e1⟩).2.2
      simp only [Settings.path, List.length_cons] at this
      omega
  · have := (chk h').2.2
    obtain ⟨c, e⟩ := h
    obtain ⟨c', e'⟩ := h'
    obtain ⟨z, rfl⟩ : (a' ++ [Instr.check]) <+: a :=
      List.prefix_of_prefix_length_le (l₃ := Three.follow C.listing F.out.opened) ⟨c', by simp [e']⟩ ⟨_, e.symm⟩ (by simp; omega)
    show _ < (C.settings.path P.inputs (a' ++ [Instr.check] ++ z)).length + 1
    rw [List.append_assoc, List.singleton_append, path_at]
    simp only [List.length_append]; omega
  · obtain ⟨c, e⟩ := h
    obtain ⟨c', e'⟩ := h'
    exact (List.append_inj (e'.symm.trans e) l).1

end Faest.Shamir.Miss
