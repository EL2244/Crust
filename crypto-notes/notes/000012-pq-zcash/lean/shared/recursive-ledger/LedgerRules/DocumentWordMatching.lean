import LedgerRules.GuardTableNames
/-! Document level: leakN unfolded, the matching of words, and the recipes. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
section
variable {α β : Type} {R : α → β → Prop}
@[simp] theorem no_w_n {x} {k} : ¬DM R (.w x) (.n k) := nofun
@[simp] theorem no_w_nil {x}  : ¬DM R (.w x) .nil := nofun
@[simp] theorem no_w_cons {x} {a b} : ¬DM R (.w x) (.cons a b) := nofun
@[simp] theorem no_w_set {x} {d} : ¬DM R (.w x) (.set d) := nofun
@[simp] theorem no_n_w {k} {x} : ¬DM R (.n k) (.w x) := nofun
@[simp] theorem no_n_nil {k}  : ¬DM R (.n k) .nil := nofun
@[simp] theorem no_n_cons {k} {a b} : ¬DM R (.n k) (.cons a b) := nofun
@[simp] theorem no_n_set {k} {d} : ¬DM R (.n k) (.set d) := nofun
@[simp] theorem no_nil_w  {x} : ¬DM R .nil (.w x) := nofun
@[simp] theorem no_nil_n  {k} : ¬DM R .nil (.n k) := nofun
@[simp] theorem no_nil_cons  {a b} : ¬DM R .nil (.cons a b) := nofun
@[simp] theorem no_nil_set  {d} : ¬DM R .nil (.set d) := nofun
@[simp] theorem no_cons_w {a b} {x} : ¬DM R (.cons a b) (.w x) := nofun
@[simp] theorem no_cons_n {a b} {k} : ¬DM R (.cons a b) (.n k) := nofun
@[simp] theorem no_cons_nil {a b}  : ¬DM R (.cons a b) .nil := nofun
@[simp] theorem no_cons_set {a b} {d} : ¬DM R (.cons a b) (.set d) := nofun
@[simp] theorem no_set_w {d} {x} : ¬DM R (.set d) (.w x) := nofun
@[simp] theorem no_set_n {d} {k} : ¬DM R (.set d) (.n k) := nofun
@[simp] theorem no_set_nil {d}  : ¬DM R (.set d) .nil := nofun
@[simp] theorem no_set_cons {d} {a b} : ¬DM R (.set d) (.cons a b) := nofun
@[simp] theorem dm_w {x y} : DM R (.w x) (.w y) ↔ R x y := ⟨fun h => by cases h; assumption, .w⟩
@[simp] theorem dm_n {x y} : DM R (.n x) (.n y) ↔ x = y := ⟨fun h => by cases h; rfl, fun h => h ▸ .n _⟩
@[simp] theorem dm_nil : DM R .nil .nil := .nil
@[simp] theorem dm_cons {a b a' b'} : DM R (.cons a b) (.cons a' b') ↔ DM R a a' ∧ DM R b b' :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩
theorem dm_list : ∀ {xs ys}, DM R (.list xs) (.list ys) → All2 (DM R) xs ys
  | [], [], _ => .nil | [], _ :: _, h | _ :: _, [], h => by simp [Doc.list] at h
  | _ :: _, _ :: _, h => by simp only [Doc.list, dm_cons] at h; exact .cons h.1 (dm_list h.2)
theorem MoveVerdicts.mem {S : α → β → Prop} {l m} (h : All2 S l m) : ∀ x ∈ l, ∃ y ∈ m, S x y := by
  induction h with
  | nil => simp
  | cons p _ ih => intro x k; rcases List.mem_cons.1 k with rfl | k
                   · exact ⟨_, by simp, p⟩
                   · obtain ⟨y, n, q⟩ := ih x k; exact ⟨y, by simp [n], q⟩
theorem MoveVerdicts.unmap {γ δ} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} : ∀ {l m}, All2 S (List.map f l) (List.map g m) → All2 (fun a b => S (f a) (g b)) l m
  | [], [], _ => .nil | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by cases h with | cons p q => exact .cons p (MoveVerdicts.unmap q)
/-- matched one to one, up to order -/
def Bag2 (S : α → β → Prop) (l : List α) (m : List β) : Prop := ∃ k, k.Perm m ∧ All2 S l k
theorem Bag2.mem {S : α → β → Prop} {l m} (h : Bag2 S l m) : ∀ x ∈ l, ∃ y ∈ m, S x y := fun x u =>
  let ⟨_, p, q⟩ := h; let ⟨y, v, r⟩ := MoveVerdicts.mem q x u; ⟨y, p.mem_iff.1 v, r⟩
theorem dm_bag1 {xs ys} (h : DM R (.bag xs) (.bag ys)) : Bag2 (DM R) xs ys := by
  cases h with | set a b c => simp only [elems_list] at a c; obtain ⟨m, u, v⟩ := DM.perm a.symm b; exact ⟨m, u.trans c, dm_list v⟩
theorem dm_bag {xs ys} (h : DM R (.bag xs) (.bag ys)) : ∀ x ∈ xs, ∃ y ∈ ys, DM R x y := (dm_bag1 h).mem
theorem dm_bag2 {γ δ} {f : γ → Doc α} {g : δ → Doc β} {xs ys} (h : DM R (.bag (List.map f xs)) (.bag (List.map g ys))) : Bag2 (fun a b => DM R (f a) (g b)) xs ys := by
  obtain ⟨k, p, q⟩ := dm_bag1 h; obtain ⟨l, u, rfl⟩ := perm_unmap p.symm ys rfl; exact ⟨l, u.symm, MoveVerdicts.unmap q⟩
end

/-- items that the proof reads: all are as in leakBase; ancBlock, chg, kOfee, rel, sig, index, oracle and the rest are free -/
structure Std (on : On) : Prop where
  t : ∀ i ∈ [Item.time, .count, .order, .group, .mark, .pub, .fee, .ext, .len, .memo, .pairing, .ancPool, .ancChain, .plnW, .feW, .out,
    .nfFF, .nfFL, .nfLL, .clsChg, .clsTwin, .kE, .kO, .kN, .job, .press, .plan, .part, .ord, .range], on i = true
  f : on .wide = false
theorem std_0 : Std fun i => onCore i || i = .ord := ⟨by decide, by decide⟩
theorem std_anc : Std fun j => onCore j || j = .ord || j = .ancBlock := ⟨by decide, by decide⟩

variable (on : On) (C : List Role) (T : List LEv)
def stepE (l : List D) (x : LEv) : List D := l ++ [if !seen C x then .nil else match x with
    | .oracle p | .both (.oracle p) _ => .cons (ev on C x) (.bag (((l.flatMap Doc.words).eraseDups.filterMap fun
        | (z, .ak q j) => if q = p && on .oracle then some (.cons (.w (z, .ak q j)) (.n j)) else none
        | (z, .party q) => if q = p && on .oracle then some (.w (z, .party q)) else none | _ => none)))
    | _ => ev on C x]
def es : List D := T.foldl (stepE on C) []
def paks : List Acct := (((T.filter (seen C)).flatMap flat).flatMap fun | .pak a => [a] | .job _ f _ => inKeys f.p | _ => []).eraseDups
def notes : List Note := ((T.flatMap flat).flatMap notesOf).eraseDups
def body : D := .list (es on C T)
def vis : List Nm := ((body on C T).words.map (·.2)).eraseDups
def fees : List (Nat × Note) := ((T.flatMap flat).flatMap plans).map fun p => (p.f, p.chg)
def kno : List D := known on (vis on C T) (notes T) (fees T) (paks C T)
def all : D := .cons (body on C T) (.bag (kno on C T))
variable {on}
theorem leakN_eq (S : Std on) : leakN on C T = (rename (keep on (all on C T).words.contains) (all on C T) 0).1 := by
  simp only [leakN, S.t .time (by decide), S.t .count (by decide), S.t .job (by decide), if_true]
  rfl
theorem keep_std (S : Std on) (occ) {x : AllowedLeakage.Wd} (h : x.1 ≠ 3) : keep on occ x = some x.2 := by
  obtain ⟨z, x⟩ := x
  have := S.t .plnW (by decide); have := S.t .feW (by decide); have := S.t .memo (by decide); have := S.t .out (by decide)
  have := S.t .kE (by decide); have := S.t .nfFF (by decide); have := S.t .nfFL (by decide); have := S.t .nfLL (by decide)
  unfold keep; dsimp only; split <;> simp_all
theorem nfc_std (S : Std on) (n : Note) : nfc on n = 2 * n.cls := by
  unfold nfc; split <;> simp [S.t .clsChg (by decide), S.t .clsTwin (by decide)]

variable (on) (T' : List LEv)
/-- What equal leaks give: words matched by R, names by the bijection π. -/
structure DL (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (π : Nm → Nm → Prop) : Prop where
  B : Bij π
  b : DM (fun x y => R x y ∧ x.2 ∈ vis on C T ∧ y.2 ∈ vis on C T') (body on C T) (body on C T')
  k : (∀ x ∈ kno on C T, ∃ y ∈ kno on C T', DM R x y) ∧ ∀ y ∈ kno on C T', ∃ x ∈ kno on C T, DM (flip R) y x
  pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2
  mem : ∀ a b, π a b → (∃ z, (z, a) ∈ (all on C T).words) ∧ ∃ z, (z, b) ∈ (all on C T').words
  c3 : ∀ i j k, R (3, .cm i) (3, .cm j) → (R (2, .cm i) (2, .cm k) → k = j) ∧ (R (2, .cm k) (2, .cm j) → k = i)
variable {on C T T'}
theorem DL.symm {R π} (d : DL on C T T' R π) : DL on C T' T (flip R) (flip π) :=
  ⟨fun _ _ _ _ p q => (d.B _ _ _ _ p q).symm, d.b.symm.mono fun _ _ _ _ h => ⟨h.1, h.2.2, h.2.1⟩, d.k.symm,
   fun x y r a b => d.pi y x r b a, fun a b p => (d.mem b a p).symm, fun i j k r => (d.c3 j i k r).symm⟩
theorem dl_of_dm (S : Std on) {π : Nm → Nm → Prop} (B : Bij π) (m : DM π (leakN on C T) (leakN on C T')) :
    ∃ R π', DL on C T T' R π' ∧ ∀ a b, π' a b → π a b := by
  rw [leakN_eq C T S, leakN_eq C T' S] at m
  have m := (((dm_rename _ _ 0).comp m).comp (dm_rename _ _ 0).symm).mono
    (S := fun x y => x ∈ (all on C T).words ∧ y ∈ (all on C T').words ∧ ∃ a b, Ren (keep on (all on C T).words.contains) x a ∧ π a b ∧
      Ren (keep on (all on C T').words.contains) y b) fun x s y t ⟨b, ⟨a, p, q⟩, r⟩ => ⟨s, t, a, b, p, q, r⟩
  have rn : ∀ {occ x a}, x.1 ≠ 3 → Ren (keep on occ) x a → a = x.2 := fun n r => by
    simp [Ren, keep_std S _ n] at r; exact r.symm
  have r3 : ∀ {occ i a}, Ren (keep on occ) (3, .cm i) a → a = .cm i ∨ (occ (2, .cm i) = false ∧ ∃ k, a = .fresh k) := fun r => by
    simp only [Ren, keep] at r; split at r <;> simp_all
  obtain ⟨mb, mk⟩ := dm_cons.1 m
  refine ⟨_, fun a b => π a b ∧ (∃ z, (z, a) ∈ (all on C T).words) ∧ ∃ z, (z, b) ∈ (all on C T').words,
    ⟨fun _ _ _ _ p q => B _ _ _ _ p.1 q.1, mb.mono fun x s y t r => ⟨r, ?_, ?_⟩, ⟨dm_bag mk, dm_bag mk.symm⟩, ?_, fun _ _ p => p.2, ?_⟩, fun _ _ p => p.1⟩
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨x, s, rfl⟩
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨y, t, rfl⟩
  · rintro x y ⟨s, t, a, b, p, q, r⟩ n n'; rw [rn n p, rn n' r] at q; exact ⟨q, ⟨_, s⟩, ⟨_, t⟩⟩
  · rintro i j k ⟨_, _, a, b, p, q, r⟩
    constructor <;> rintro ⟨s, t, a', b', p', q', r'⟩ <;> rw [rn (by simp) p', rn (by simp) r'] at q' <;> have := B _ _ _ _ q q' <;>
      rcases r3 p with rfl | ⟨u, _, rfl⟩ <;> rcases r3 r with rfl | ⟨v, _, rfl⟩ <;> simp_all
theorem dl_of_iso (S : Std on) (h : Obs.Iso ((number (leakN on C T)).toObs .word) ((number (leakN on C T')).toObs .word)) :
    ∃ R π, DL on C T T' R π := let ⟨_, B, m⟩ := dm_number h; let ⟨R, π, d, _⟩ := dl_of_dm S B m; ⟨R, π, d⟩
end LedgerRules.Priv.TallyMatch
