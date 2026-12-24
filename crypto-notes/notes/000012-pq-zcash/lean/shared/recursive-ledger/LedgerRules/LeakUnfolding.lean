import LedgerRules.LeakRelations
/-! leakN unfolded and inverted. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Exact.LeakUnfold
open LedgerRules.Priv LedgerRules.Priv.TallyMatch LedgerRules.AllowedLeakage
def nfn (m : Note) (e : Nat) : Nm := .nf m.key (2 * m.cls) 0 e
def kn (l : Nat) (a : Acct) : Nm := if l = 0 then .key a.1 a.2 else .ak a.1 a.2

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
theorem dm_list : ∀ {xs ys}, DM R (.list xs) (.list ys) → Priv.All2 (DM R) xs ys
  | [], [], _ => .nil | [], _ :: _, h | _ :: _, [], h => by simp [Doc.list] at h
  | _ :: _, _ :: _, h => by simp only [Doc.list, dm_cons] at h; exact .cons h.1 (dm_list h.2)
theorem PairwiseAll.mem {S : α → β → Prop} {l m} (h : Priv.All2 S l m) : ∀ x ∈ l, ∃ y ∈ m, S x y := by
  induction h with
  | nil => simp
  | cons p _ ih => intro x k; rcases List.mem_cons.1 k with rfl | k
                   · exact ⟨_, by simp, p⟩
                   · obtain ⟨y, n, q⟩ := ih x k; exact ⟨y, by simp [n], q⟩
theorem PairwiseAll.unmap {γ δ} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} : ∀ {l m}, Priv.All2 S (List.map f l) (List.map g m) → Priv.All2 (fun a b => S (f a) (g b)) l m
  | [], [], _ => .nil | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by cases h with | cons p q => exact .cons p (PairwiseAll.unmap q)
/-- matched one to one, up to order -/
def Bag2 (S : α → β → Prop) (l : List α) (m : List β) : Prop := ∃ k, k.Perm m ∧ Priv.All2 S l k
theorem Bag2.mem {S : α → β → Prop} {l m} (h : Bag2 S l m) : ∀ x ∈ l, ∃ y ∈ m, S x y := fun x u =>
  let ⟨_, p, q⟩ := h; let ⟨y, v, r⟩ := PairwiseAll.mem q x u; ⟨y, p.mem_iff.1 v, r⟩
theorem dm_bag1 {xs ys} (h : DM R (.bag xs) (.bag ys)) : Bag2 (DM R) xs ys := by
  cases h with | set a b c => simp only [elems_list] at a c; obtain ⟨m, u, v⟩ := DM.perm a.symm b; exact ⟨m, u.trans c, dm_list v⟩
theorem dm_bag {xs ys} (h : DM R (.bag xs) (.bag ys)) : ∀ x ∈ xs, ∃ y ∈ ys, DM R x y := (dm_bag1 h).mem
theorem dm_bag2 {γ δ} {f : γ → Doc α} {g : δ → Doc β} {xs ys} (h : DM R (.bag (List.map f xs)) (.bag (List.map g ys))) : Bag2 (fun a b => DM R (f a) (g b)) xs ys := by
  obtain ⟨k, p, q⟩ := dm_bag1 h; obtain ⟨l, u, rfl⟩ := perm_unmap p.symm ys rfl; exact ⟨l, u.symm, PairwiseAll.unmap q⟩
end

section
variable (on : On) (C : List Role) (T : List LEv)
def φO (p : Nat) : AllowedLeakage.Wd → Option D
  | (z, .ak q j) => if q = p && on .oracle then some (.cons (.w (z, .ak q j)) (.n j)) else none
  | (z, .party q) => if q = p && on .oracle then some (.w (z, .party q)) else none | _ => none
def stepE (l : List D) (x : LEv) : List D := l ++ [if !seen C x then .nil else match x with
    | .oracle p | .both (.oracle p) _ => .cons (AllowedLeakage.ev on C x) (.bag ((l.flatMap Doc.words).eraseDups.filterMap (φO on p)))
    | _ => AllowedLeakage.ev on C x]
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
  k : DM R (.bag (kno on C T)) (.bag (kno on C T'))
  pi : ∀ x y, R x y → x.1 ≠ 3 → y.1 ≠ 3 → π x.2 y.2
  mem : ∀ a b, π a b → (∃ z, (z, a) ∈ (all on C T).words) ∧ ∃ z, (z, b) ∈ (all on C T').words
  c3 : ∀ i j k, R (3, .cm i) (3, .cm j) → (R (2, .cm i) (2, k) → k = .cm j ∨ ∃ z, k = .fresh z) ∧ (R (2, k) (2, .cm j) → k = .cm i ∨ ∃ z, k = .fresh z)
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
    ⟨fun _ _ _ _ p q => B _ _ _ _ p.1 q.1, mb.mono fun x s y t r => ⟨r, ?_, ?_⟩, mk, ?_, fun _ _ p => p.2, ?_⟩, fun _ _ p => p.1⟩
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨x, s, rfl⟩
  · simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨y, t, rfl⟩
  · rintro x y ⟨s, t, a, b, p, q, r⟩ n n'; rw [rn n p, rn n' r] at q; exact ⟨q, ⟨_, s⟩, ⟨_, t⟩⟩
  · rintro i j k ⟨_, _, a, b, p, q, r⟩
    constructor <;> rintro ⟨s, t, a', b', p', q', r'⟩ <;> rw [rn (by simp) p', rn (by simp) r'] at q' <;> have := B _ _ _ _ q q' <;>
      rcases r3 p with rfl | ⟨u, _, rfl⟩ <;> rcases r3 r with rfl | ⟨v, _, rfl⟩ <;> simp_all <;> exact .inr ⟨_, this.symm⟩
theorem dl_of_iso (S : Std on) (h : Obs.Iso ((number (leakN on C T)).toObs .word) ((number (leakN on C T')).toObs .word)) :
    ∃ R π, DL on C T T' R π := let ⟨_, B, m⟩ := dm_number h; let ⟨R, π, d, _⟩ := dl_of_dm S B m; ⟨R, π, d⟩
end
section

variable (on : On) (C : List Role) (T : List LEv)
def pak (a : Acct) : Bool := (paks C T).contains a || (vis on C T).contains (.party a.1)
def opened (n : Note) : Bool := (vis on C T).contains (.clW n.cls) && (vis on C T).contains (.rcm n.grp) &&
  n.key.all fun a => (vis on C T).contains (.key a.1 a.2) || pak on C T a
def okK : Nm → Option D := known.ok on (vis on C T) (notes T) (fees T) (pak on C T) (opened on C T)
def l1 : List D := (vis on C T).filterMap fun x => (okK on C T x).map fun d => .tup 36 [.w (2, x), d]
def e37 (l : Nat) (a : Acct) : D := .tup 37 [.w (2, kn l a), .w (2, .party a.1), .n a.2]
variable {on C T}
theorem mem_kno {e} : e ∈ kno on C T ↔ e ∈ l1 on C T ∨ ∃ l a, l ≤ 1 ∧ e = e37 l a ∧ .party a.1 ∈ vis on C T ∧
    (kn l a ∈ vis on C T ∨ ∃ d ∈ l1 on C T, ∃ z, (z, kn l a) ∈ d.words) := by
  show e ∈ l1 on C T ++ (vis on C T ++ (l1 on C T).flatMap fun d => d.words.map (·.2)).eraseDups.filterMap _ ↔ _
  rw [List.mem_append]; refine or_congr_right ?_
  simp only [List.mem_filterMap, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists, exists_eq_right]
  constructor
  · rintro ⟨x, m, h⟩
    split at h <;> simp at h
    · exact ⟨0, _, _, by omega, h.2.symm, h.1, m⟩
    · exact ⟨1, _, _, by omega, h.2.symm, h.1, m⟩
  · rintro ⟨l, a, a', b, rfl, p, m⟩
    refine ⟨_, m, ?_⟩
    have : l = 0 ∨ l = 1 := by omega
    rcases this with rfl | rfl <;> simp [kn, e37, p]
theorem mem_l1 {e} : e ∈ l1 on C T ↔ ∃ x ∈ vis on C T, ∃ d, okK on C T x = some d ∧ e = .tup 36 [.w (2, x), d] := by
  simp only [l1, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨fun ⟨x, m, d, p, q⟩ => ⟨x, m, d, p, q.symm⟩, fun ⟨x, m, d, p, q⟩ => ⟨x, m, d, p, q.symm⟩⟩
theorem ok_cases (S : Std on) {x d} (h : okK on C T x = some d) :
    (∃ n ∈ notes T, opened on C T n = true ∧ x = .cm n.id ∧ d = .tup 30 [opening n]) ∨ (∃ q ∈ fees T, x = .feW q.1 ∧ d = .tup 32 [opening q.2]) ∨
    (∃ (n : Note) (j e : Nat), x = .nf n.key (2 * n.cls) j e ∧ d = .tup 33 [.n j, .n e, keyD n.key, .w (2, .clW n.cls)]) ∨
    ∃ g l, d = .tup g l ∧ (g = 31 ∨ g = 34 ∨ g = 35) := by
  unfold okK at h
  cases x <;> simp only [known.ok, Option.map_eq_some_iff, reduceCtorEq] at h
  case feW r => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp at this
                exact .inr (.inl ⟨q, List.mem_of_find?_eq_some f, by rw [this.1.1], rfl⟩)
  case cm i => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp at this
               exact .inl ⟨q, List.mem_of_find?_eq_some f, this.1.2, by rw [this.1.1], rfl⟩
  case pad i => obtain ⟨q, f, rfl⟩ := h; exact .inr (.inr (.inr ⟨_, _, rfl, by simp⟩))
  case nf k c j e => obtain ⟨q, f, rfl⟩ := h; have := List.find?_some f; simp [nfc_std S] at this
                     exact .inr (.inr (.inl ⟨q, j, e, by rw [this.1.1.1.1, this.1.1.1.2], rfl⟩))
  case rdW => split at h
              · injection h with h; exact .inr (.inr (.inr ⟨_, _, h.symm, by simp⟩))
              · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact .inr (.inr (.inr ⟨_, _, rfl, by simp⟩))
variable {T' : List LEv} {R π} (S : Std on) (d : DL on C T T' R π)
include S d
theorem knoVis {x e} (m : x ∈ vis on C T) (h : okK on C T x = some e) : ∃ x' e', okK on C T' x' = some e' ∧ R (2, x) (2, x') ∧ DM R e e' := by
  obtain ⟨y, n, k⟩ := dm_bag d.k _ (mem_kno.2 (.inl (mem_l1.2 ⟨x, m, e, h, rfl⟩)))
  rcases mem_kno.1 n with n | ⟨l, a, _, rfl, _⟩
  · obtain ⟨x', _, e', p, rfl⟩ := mem_l1.1 n
    simp [Doc.tup, Doc.list] at k; exact ⟨x', e', p, k⟩
  · simp [Doc.tup, Doc.list, e37] at k
theorem k_cm {m : Note} (n : m ∈ notes T) (v : .cm m.id ∈ vis on C T) (o : opened on C T m = true) :
    ∃ a ∈ notes T, ∃ b ∈ notes T', a.id = m.id ∧ R (2, .cm m.id) (2, .cm b.id) ∧ DM R (opening a) (opening b) ∧ opened on C T' b = true := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Note => decide (n.id = m.id) && opened on C T n && on .kO)).2 ⟨m, n, by simp [o, S.t .kO (by decide)]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 30 [opening a]) (by simp only [okK, known.ok, f, Option.map_some])
  have := List.find?_some f; simp at this
  rcases ok_cases S p with ⟨b, s, ob, rfl, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · exact ⟨a, List.mem_of_find?_eq_some f, b, s, this.1.1, r, k, ob⟩
  · omega
theorem k_feW (F : on .kOfee = true) {q : Nat × Note} (n : q ∈ fees T) (v : .feW q.1 ∈ vis on C T) (o : opened on C T q.2 = true) :
    ∃ a ∈ fees T, ∃ b ∈ fees T', a.1 = q.1 ∧ R (2, .feW q.1) (2, .feW b.1) ∧ DM R (opening a.2) (opening b.2) := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Nat × Note => decide (n.1 = q.1) && opened on C T n.2 && on .kOfee)).2 ⟨q, n, by simp [o, F]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 32 [opening a.2]) (by simp only [okK, known.ok, f, Option.map_some])
  have := List.find?_some f; simp at this
  rcases ok_cases S p with ⟨_, _, _, _, rfl⟩ | ⟨b, s, rfl, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · exact ⟨a, List.mem_of_find?_eq_some f, b, s, this.1.1, r, k⟩
  · omega
theorem k_nf {m : Note} {e} (n : m ∈ notes T) (v : nfn m e ∈ vis on C T) (o : .clW m.cls ∈ vis on C T) (p : m.key.all (pak on C T) = true) :
    ∃ b : Note, R (2, nfn m e) (2, nfn b e) ∧ DM R (keyD m.key) (keyD b.key) ∧ R (2, .clW m.cls) (2, .clW b.cls) := by
  obtain ⟨a, f⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome
    (p := fun n : Note => decide (n.key = m.key) && decide (nfc on n = 2 * m.cls) && on .kN && (vis on C T).contains (.clW n.cls) &&
      n.key.all (pak on C T))).2 ⟨m, n, by simp [o, p, S.t .kN (by decide), nfc_std S]⟩)
  obtain ⟨x', e', p, r, k⟩ := knoVis S d v (e := .tup 33 [.n (0 : Nat), .n e, keyD a.key, .w (2, .clW a.cls)]) (by simp only [okK, nfn, known.ok, f, Option.map_some])
  have := List.find?_some f; simp [nfc_std S] at this
  rw [this.1.1.1.1, show a.cls = m.cls by omega] at k
  rcases ok_cases S p with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨b, j, e', rfl, rfl⟩ | ⟨g, _, rfl, q⟩ <;> simp [Doc.tup, Doc.list] at k
  · obtain rfl : j = 0 := by omega
    obtain rfl : e = e' := by omega
    exact ⟨b, r, k.2.2⟩
  · omega
theorem k_37 {l p j p' a'} (s : π (.party p) (.party p')) (v : .party p ∈ vis on C T) (k : π (kn l (p, j)) (kn l a')) : a' = (p', j) := by
  have k : π (kn (min l 1) (p, j)) (kn (min l 1) a') := by
    have : ∀ a, kn (min l 1) a = kn l a := fun a => by unfold kn; split <;> split <;> first | rfl | omega
    rw [this, this]; exact k
  generalize e : min l 1 = l at k; have b : l ≤ 1 := by omega
  have m : e37 l (p, j) ∈ kno on C T := by
    obtain ⟨z, m⟩ := (d.mem _ _ k).1
    simp only [all, Doc.words, Doc.bag, List.mem_append, mem_words_list] at m
    rcases m with m | ⟨x, m, w⟩
    · exact mem_kno.2 (.inr ⟨l, _, b, rfl, v, .inl (by simp only [vis, List.mem_eraseDups, List.mem_map]; exact ⟨_, m, rfl⟩)⟩)
    · rcases mem_kno.1 m with n | ⟨l', a, b', rfl, _, n⟩
      · exact mem_kno.2 (.inr ⟨l, _, b, rfl, v, .inr ⟨x, n, z, w⟩⟩)
      · refine mem_kno.2 (.inr ⟨l, _, b, rfl, v, ?_⟩)
        simp [e37, Doc.tup, Doc.list, Doc.words] at w
        rcases w with w | w
        · rw [w.2]; exact n
        · unfold kn at w; split at w <;> simp at w
  obtain ⟨y, n, q⟩ := dm_bag d.k _ m
  rcases mem_kno.1 n with n | ⟨l', a, _, rfl, _⟩
  · obtain ⟨_, _, _, _, rfl⟩ := mem_l1.1 n; simp [Doc.tup, Doc.list, e37] at q
  · simp [Doc.tup, Doc.list, e37, Int.natCast_inj] at q
    have u := (d.B _ _ _ _ k (d.pi _ _ q.1 (by simp) (by simp))).1 rfl
    have w := (d.B _ _ _ _ s (d.pi _ _ q.2.1 (by simp) (by simp))).1 rfl
    unfold kn at u; split at u <;> split at u <;> simp at u w <;> exact Prod.ext (u.1.trans w.symm) (u.2.trans q.2.2.symm)
end
section

variable {on : AllowedLeakage.On} {C : List LedgerRules.Role} {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop}
theorem PairwiseAll.app {S : α → β → Prop} {l m l' m'} (h : Priv.All2 S l m) (k : Priv.All2 S l' m') : Priv.All2 S (l ++ l') (m ++ m') := by
  induction h with | nil => exact k | cons p _ ih => exact .cons p ih
theorem PairwiseAll.imp {S S' : α → β → Prop} {l m} (h : Priv.All2 S l m) (k : ∀ a ∈ l, ∀ b ∈ m, S a b → S' a b) : Priv.All2 S' l m := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (k _ (by simp) _ (by simp) p) (ih fun a s b t => k a (by simp [s]) b (by simp [t]))
theorem Bag2.imp {S S' : α → β → Prop} {l m} (h : Bag2 S l m) (k : ∀ a ∈ l, ∀ b ∈ m, S a b → S' a b) : Bag2 S' l m :=
  let ⟨n, p, q⟩ := h; ⟨n, p, PairwiseAll.imp q fun a u b v => k a u b (p.mem_iff.1 v)⟩
theorem PairwiseAll.flip {S : α → β → Prop} {l m} (h : Priv.All2 S l m) : Priv.All2 (flip S) m l := by
  induction h with | nil => exact .nil | cons p _ ih => exact .cons p ih
theorem PairwiseAll.filter {S : α → β → Prop} {p q l m} (h : Priv.All2 S l m) (k : ∀ a b, S a b → p a = q b) : Priv.All2 S (l.filter p) (m.filter q) := by
  induction h with
  | nil => exact .nil
  | cons s _ ih => simp only [List.filter_cons, ← k _ _ s]; split
                   · exact .cons s ih
                   · exact ih
def leaf : LEv → Prop | .both .. => False | _ => True
theorem leaf_flat : ∀ {z x}, x ∈ flat z → leaf x := by
  intro z; induction z with
  | both a b p q => intro x m; simp only [flat, List.mem_append] at m; exact m.elim p q
  | _ => intro x m; simp only [flat, List.mem_singleton] at m; subst m; trivial
theorem ev_shape (x : LEv) : AllowedLeakage.ev on C x = .nil ∨ ∃ a b, AllowedLeakage.ev on C x = .cons a b ∧ (leaf x → ∃ k, a = .n k) := by
  cases x <;> simp [AllowedLeakage.ev, Doc.tup, leaf]
theorem flat_dm : ∀ {z z'}, DM R (AllowedLeakage.ev on C z) (AllowedLeakage.ev on C z') → Priv.All2 (fun x y => DM R (AllowedLeakage.ev on C x) (AllowedLeakage.ev on C y)) (flat z) (flat z') := by
  have lb : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {x a b}, leaf x → ¬DM R (AllowedLeakage.ev on C x) (AllowedLeakage.ev on C (.both a b)) := fun {R x a b} l h => by
    rcases ev_shape (on := on) (C := C) x with e | ⟨p, q, e, k⟩ <;> rw [e] at h <;> simp [AllowedLeakage.ev] at h
    obtain ⟨k, rfl⟩ := k l; rcases ev_shape (on := on) (C := C) a with e | ⟨_, _, e, _⟩ <;> simp [e] at h
  intro z; induction z with
  | both a b p q =>
    intro z' h; cases z' with
    | both a' b' => simp only [AllowedLeakage.ev, dm_cons] at h; exact PairwiseAll.app (p h.1) (q h.2)
    | _ => exact absurd h.symm (lb trivial)
  | _ => intro z' h; cases z' with
    | both => exact absurd h (lb trivial)
    | _ => exact .cons h .nil
def EvD (on : AllowedLeakage.On) (C : List LedgerRules.Role) (x : LEv) (d : D) : Prop := (seen C x = false ∧ d = .nil) ∨
  (seen C x = true ∧ (d = AllowedLeakage.ev on C x ∨ ∃ b, d = .cons (AllowedLeakage.ev on C x) (.set b)))
theorem es_spec : ∀ (T : List LEv) (l : List D), ∃ ds, T.foldl (stepE on C) l = l ++ ds ∧ Priv.All2 (EvD on C) T ds
  | [], l => ⟨[], by simp, .nil⟩
  | x :: T, l => by
    obtain ⟨ds, e, h⟩ := es_spec T (stepE on C l x)
    obtain ⟨d, q, k⟩ : ∃ d, stepE on C l x = l ++ [d] ∧ EvD on C x d := by
      refine ⟨_, rfl, ?_⟩
      cases s : seen C x
      · exact .inl ⟨s, by simp⟩
      · refine .inr ⟨s, ?_⟩; simp only [Bool.not_true, Bool.false_eq_true, if_false]; split
        · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
        · exact .inl rfl
    exact ⟨d :: ds, by rw [List.foldl_cons, e, q, List.append_assoc]; rfl, .cons k h⟩
/-- move by move: if z is seen then z' is seen, and the parts of the two events are matched in order -/
def EM (on : AllowedLeakage.On) (C : List LedgerRules.Role) (R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop) (z z' : LEv) : Prop := seen C z = true →
  seen C z' = true ∧ Priv.All2 (fun x y => DM R (AllowedLeakage.ev on C x) (AllowedLeakage.ev on C y)) (flat z) (flat z')
theorem cov_ev {T T'} (h : DM R (body on C T) (body on C T')) : Priv.All2 (EM on C R) T T' := by
  replace h := dm_list h
  obtain ⟨ds, e, p⟩ := es_spec (on := on) (C := C) T []; obtain ⟨ds', e', q⟩ := es_spec (on := on) (C := C) T' []
  rw [es, es, e, e'] at h; simp only [List.nil_append] at h; clear e e'
  induction p generalizing T' ds' with
  | nil => cases h; cases q; exact .nil
  | @cons x d _ _ p _ ih =>
    cases h with | cons h h' => cases q with | @cons y d' _ _ q q' =>
    refine .cons (fun s => ?_) (ih _ h' q')
    have nn : AllowedLeakage.ev on C x ≠ .nil := by cases x <;> simp [AllowedLeakage.ev, Doc.tup, seen] at s ⊢
    have ns : ∀ {R : AllowedLeakage.Wd → AllowedLeakage.Wd → Prop} {x b y}, ¬DM R (.cons (AllowedLeakage.ev on C x) (.set b)) (AllowedLeakage.ev on C y) := fun {R x b y} h => by
      rcases ev_shape (on := on) (C := C) y with e | ⟨p, q, e, k⟩
      · simp [e] at h
      cases y with
      | both u v => simp only [AllowedLeakage.ev, dm_cons] at h; rcases ev_shape (on := on) (C := C) v with e | ⟨_, _, e, _⟩ <;> simp [e] at h
      | _ => obtain ⟨k, rfl⟩ := k trivial; rw [e] at h; rcases ev_shape (on := on) (C := C) x with e | ⟨_, _, e, _⟩ <;> simp [e] at h
    rcases p with ⟨p, _⟩ | ⟨_, rfl | ⟨b, rfl⟩⟩
    · simp [p] at s
    · rcases q with ⟨_, rfl⟩ | ⟨t, rfl | ⟨b', rfl⟩⟩
      · rcases ev_shape (on := on) (C := C) x with e | ⟨_, _, e, _⟩ <;> simp [e] at h nn
      · exact ⟨t, flat_dm h⟩
      · exact absurd h.symm ns
    · rcases q with ⟨_, rfl⟩ | ⟨t, rfl | ⟨b', rfl⟩⟩
      · simp at h
      · exact absurd h ns
      · exact ⟨t, flat_dm (dm_cons.1 h).1⟩
end
end LedgerRules.Exact.LeakUnfold
