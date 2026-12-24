import LedgerRules.PrivacyVocabulary
import LedgerRules.StaticEquivalenceLemmas
/-! Pairs under one recipe: head forms, the presentation lemma, knowledge, and bi-unique relations. -/
namespace LedgerRules.Criterion
open Term (ofList)
variable {S S' : Term → Term → Prop} {T : Term → Prop}
abbrev Prs := List (Term × Term)
abbrev fs (z : Prs) := z.map (·.1)
abbrev sn (z : Prs) := z.map (·.2)
theorem args_list : ∀ l, (ofList l).args = l | [] => rfl | a :: l => congrArg (a :: ·) (args_list l)
theorem list_inj {a b} (e : ofList a = ofList b) : a = b := by rw [← args_list a, e, args_list]
theorem Cl.mono (m : ∀ a b, S a b → C2 S' a b) {l a b} (c : Cl S l a b) : Cl S' l a b := by
  induction c with
  | base s => exact m _ _ s
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j | h g _ i => exact .h g i
theorem c2_idem {a b} : C2 (C2 S) a b ↔ C2 S a b := ⟨.mono fun _ _ => id, .base⟩
theorem Cl.flip {l a b} (c : Cl S l a b) : Cl (flip S) l b a := by
  induction c with
  | base s => exact .base s
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j | h g _ i => exact .h g i
theorem BiU.flip (h : BiU S) : BiU (flip S) := fun _ _ _ _ x y => (h _ _ _ _ x.flip y.flip).symm
theorem BiU.mono (h : BiU S') (m : ∀ a b, S a b → C2 S' a b) : BiU S := fun _ _ _ _ x y => h _ _ _ _ (x.mono m) (y.mono m)
theorem Cl.list : ∀ {z : Prs}, (∀ y ∈ z, C2 S y.1 y.2) → Cl S true (ofList (fs z)) (ofList (sn z))
  | [], _ => .nil | _ :: _, q => .cons (q _ (.head _)) (Cl.list fun y m => q y (.tail _ m))
theorem Cl.unlist : ∀ {a b}, Cl S true a b → ∃ z : Prs, (∀ y ∈ z, C2 S y.1 y.2) ∧ a = ofList (fs z) ∧ b = ofList (sn z)
  | _, _, .nil => ⟨[], nofun, rfl, rfl⟩
  | .cons a r, .cons b s, q => by
    cases q with | cons x y =>
    obtain ⟨z, p, rfl, rfl⟩ := y.unlist
    exact ⟨(a, b) :: z, List.forall_mem_cons.2 ⟨x, p⟩, rfl, rfl⟩
/-- made by a rule other than base -/
inductive Built (S : Term → Term → Prop) : Term → Term → Prop
  | num (k) : Built S (.num k) (.num k)
  | adv (i) : Built S (.adv i) (.adv i)
  | h (g) (z : Prs) : (∀ y ∈ z, C2 S y.1 y.2) → Built S (.h g (ofList (fs z))) (.h g (ofList (sn z)))
theorem Built.c2 {a b} (h : Built S a b) : C2 S a b := by
  cases h with
  | num => exact .num _ | adv => exact .adv _
  | h g z p => exact .h g (.list p)
theorem Built.ofCl (g) {a b} (h : Cl S true a b) : Built S (.h g a) (.h g b) := by
  obtain ⟨z, p, rfl, rfl⟩ := h.unlist; exact .h g z p
theorem Cl.head {a b} (h : C2 S a b) : S a b ∨ Built S a b := by
  cases h with
  | base s => exact .inl s
  | num => exact .inr (.num _) | adv => exact .inr (.adv _)
  | h g p => exact .inr (.ofCl g p)
theorem Built.flip {a b} (h : Built S a b) : Built (flip S) b a := by
  cases h with
  | num => exact .num _ | adv => exact .adv _
  | h g z p => exact .ofCl g (Cl.list p).flip
theorem Built.mono (m : ∀ a b, S a b → C2 S' a b) {a b} (h : Built S a b) : Built S' a b := by
  cases h with
  | num => exact .num _ | adv => exact .adv _
  | h g z p => exact .h g z fun y q => (p y q).mono m

/-! one side -/
def Lf (S : Term → Term → Prop) (a : Term) : Prop := ∃ b, S a b
def Rt (S : Term → Term → Prop) (b : Term) : Prop := ∃ a, S a b
theorem Cl.left' {l a b} (c : Cl S l a b) : Cl (fun x y => Lf S x ∧ x = y) l a a := by
  induction c with
  | base s => exact .base ⟨⟨_, s⟩, rfl⟩
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j | h g _ i => exact .h g i
theorem Cl.left {a b} (c : C2 S a b) : Der (Lf S) a := c.left'
theorem Cl.right {a b} (c : C2 S a b) : Der (Rt S) b := c.flip.left'
theorem Der.base {a} (h : T a) : Der T a := Cl.base ⟨h, rfl⟩
theorem Der.mono {T'} (m : ∀ a, T a → Der T' a) {a} (h : Der T a) : Der T' a := Cl.mono (fun x _ ⟨t, e⟩ => e ▸ m x t) h
theorem Cl.diag {a b} (c : C2 (fun x y => T x ∧ x = y) a b) : Der T a := c.left.mono fun _ ⟨_, t, _⟩ => .base t
/-- a derivable word has a partner -/
theorem Cl.lift (m : ∀ a, T a → Lf (C2 S) a) {l a b} (c : Cl (fun x y => T x ∧ x = y) l a b) : ∃ b, Cl S l a b := by
  induction c with
  | base s => exact m _ s.1
  | num => exact ⟨_, .num _⟩ | adv => exact ⟨_, .adv _⟩ | nil => exact ⟨_, .nil⟩
  | cons _ _ i j => exact let ⟨_, i⟩ := i; let ⟨_, j⟩ := j; ⟨_, .cons i j⟩
  | h g _ i => exact let ⟨_, i⟩ := i; ⟨_, .h g i⟩
theorem Der.num (k) : Der T (.num k) := Cl.num k
theorem Der.h (g) {l : List Term} (p : ∀ x ∈ l, Der T x) : Der T (.h g (ofList l)) := by
  have := (Built.h (S := fun x y => T x ∧ x = y) g (l.map fun x => (x, x)) (List.forall_mem_map.2 p)).c2
  simpa [fs, sn, Function.comp_def, Der] using this
theorem Der.seed {p} (h : Der T (.seed p)) : T (.seed p) := (Cl.head h).elim (·.1) nofun
theorem Der.coin {a b} (h : Der T (.coin a b)) : T (.coin a b) := (Cl.head h).elim (·.1) nofun
theorem Built.args {g a b} (h : Built S (.h g a) b) : ∀ x ∈ a.args, Lf (C2 S) x := by
  generalize e : Term.h g a = t at h
  cases h with
  | h g z p => cases e; rw [args_list]; exact List.forall_mem_map.2 fun y m => ⟨_, p y m⟩
  | _ => cases e
theorem Der.hash {g a} (h : Der T (.h g a)) : T (.h g a) ∨ ∀ x ∈ a.args, Der T x :=
  (Cl.head h).imp (·.1) fun b x m => let ⟨_, c⟩ := b.args x m; c.diag
theorem Built.not_opaque {a b} (h : Built S a b) : ¬ Opaque (Lf S) a := by
  cases a with
  | h g a => exact fun ⟨x, m, n⟩ => let ⟨_, c⟩ := h.args x m; n c.left
  | seed | coin => cases h
  | _ => exact id
/-- an opaque word that is not among the base words is secret -/
theorem Opaque.secret {a} (o : Opaque T a) (n : ¬ T a) : ¬ Der T a := fun d => by
  cases a with
  | h g a => exact d.hash.elim n fun k => let ⟨x, m, q⟩ := o; q (k x m)
  | seed => exact n d.seed | coin => exact n d.coin
  | _ => exact o
theorem opaque_h {g l x} (m : x ∈ l) (n : ¬ Der T x) : Opaque T (.h g (ofList l)) := ⟨x, (args_list l).symm ▸ m, n⟩
/-- a set of words closed under the rules holds all that is derivable -/
theorem Der.closed {Q : Term → Prop} (b : ∀ a, T a → Q a) (n : ∀ k, Q (.num k)) (v : ∀ i, Q (.adv i))
    (h : ∀ g l, (∀ x ∈ l, Q x) → Q (.h g (ofList l))) {a} (d : Der T a) : Q a := by
  have : ∀ {l a b}, Cl (fun x y => T x ∧ x = y) l a b → if l then ∃ z, a = ofList z ∧ ∀ x ∈ z, Q x else Q a := fun c => by
    induction c with
    | base t => exact b _ t.1
    | num => exact n _ | adv => exact v _ | nil => exact ⟨[], rfl, nofun⟩
    | cons _ _ i j => obtain ⟨z, rfl, j⟩ := j; exact ⟨_ :: z, rfl, List.forall_mem_cons.2 ⟨i, j⟩⟩
    | h g _ i => obtain ⟨z, rfl, i⟩ := i; exact h g z i
  exact this d

theorem size_mem {x} : ∀ {l}, x ∈ l → sizeOf x < sizeOf (ofList l)
  | _ :: l, m => by
    rcases List.mem_cons.1 m with rfl | m
    · simp [ofList]; omega
    · have := size_mem m; simp [ofList]; omega
theorem sn_eq : ∀ {z z' : Prs}, fs z = fs z' → (∀ y ∈ z, ∀ y' ∈ z', y.1 = y'.1 → y.2 = y'.2) → sn z = sn z'
  | [], [], _, _ => rfl
  | a :: z, b :: z', e, f => by
    injection e with e1 e2
    exact List.cons_eq_cons.2 ⟨f a (.head _) b (.head _) e1, sn_eq e2 fun y m y' m' => f y (.tail _ m) y' (.tail _ m')⟩
theorem half (O : Term → Term → Prop) (st : ∀ a b, S a b → Built S a b ∨ O a b) (op : ∀ a b, O a b → Opaque (Lf S) a)
    (rep : ∀ a b b', O a b → O a b' → b = b') : ∀ n a, sizeOf a < n → ∀ b b', C2 S a b → C2 S a b' → b = b'
  | n + 1, a, lt, b, b', x, y => by
    replace x := x.head.elim (st _ _) .inl; replace y := y.head.elim (st _ _) .inl
    rcases x with x | x <;> rcases y with y | y
    · generalize e : a = a' at y
      cases x <;> cases y <;> try cases e
      · rfl
      · rfl
      · rename_i g z p g' z' q
        injection e with e1 e2
        rw [e1, sn_eq (list_inj e2) fun u m u' m' e => half O st op rep n u.1
          (by have := size_mem (List.mem_map_of_mem (f := (·.1)) m); simp [fs] at lt; omega) _ _ (p u m) (e ▸ q u' m')]
    · exact absurd (op _ _ y) x.not_opaque
    · exact absurd (op _ _ x) y.not_opaque
    · exact rep _ _ _ x y
/-- PRESENTATION. Each base pair is rebuilt by one recipe, or lies in a bi-unique set O of pairs opaque on both sides. -/
theorem biU_of_pres (O : Term → Term → Prop) (st : ∀ a b, S a b → Built S a b ∨ O a b)
    (op : ∀ a b, O a b → Opaque (Lf S) a ∧ Opaque (Rt S) b) (rep : ∀ a b a' b', O a b → O a' b' → (a = a' ↔ b = b')) : BiU S :=
  fun a b _ _ x y => ⟨fun e => half O st (fun a b o => (op a b o).1) (fun _ _ _ u v => (rep _ _ _ _ u v).1 rfl) _ a (Nat.lt_succ_self _) _ _ x (e ▸ y),
    fun e => half (S := flip S) (flip O) (fun a b s => (st b a s).imp_left .flip) (fun a b o => (op b a o).2)
      (fun _ _ _ u v => (rep _ _ _ _ u v).2 rfl) _ b (Nat.lt_succ_self _) _ _ x.flip (e ▸ y.flip)⟩

/-! knowledge -/
def Proper : Term → Prop | .nil => False | .cons .. => False | _ => True
theorem built_cl {ok : Term → Bool} : ∀ (t : Term) (l), Term.built ok l t = true → Cl (fun x y => ok x = true ∧ x = y) l t t := by
  intro t
  induction t with
  | cons a r i j => intro l; cases l <;> simp only [Term.built, Bool.and_eq_true]; exact nofun; exact fun h => .cons (i _ h.1) (j _ h.2)
  | h g a i => intro l; cases l <;> simp only [Term.built, Bool.or_eq_true]; exact fun h => h.elim (fun o => .base ⟨o, rfl⟩) fun h => .h g (i _ h); exact nofun
  | num => intro l; cases l; exact fun _ => .num _; exact nofun
  | adv => intro l; cases l; exact fun _ => .adv _; exact nofun
  | nil => intro l; cases l; exact nofun; exact fun _ => .nil
  | _ => intro l; cases l; exact fun h => .base ⟨h, rfl⟩; exact nofun
theorem der_of_known {K x} (h : Term.known K x = true) : Der (· ∈ K) x :=
  Der.mono (fun _ m => .base (List.contains_iff_mem.1 m)) (built_cl x false h)
theorem known_mem {K x} (m : x ∈ K) (p : Proper x) : Term.known K x = true := by
  cases x <;> simp_all [Term.known, Term.built, Proper]
theorem known_proper {K x} (h : Term.known K x = true) : Proper x := by cases x <;> first | trivial | cases h
theorem cl_built {K : List Term} (m : ∀ a b, S a b → Term.known K a = true) {l a b} (c : Cl S l a b) : Term.built K.contains l a = true := by
  induction c with
  | base s => exact m _ _ s
  | num | adv | nil => rfl
  | cons _ _ i j => exact Bool.and_eq_true_iff.2 ⟨i, j⟩
  | h g _ i => exact Bool.or_eq_true_iff.2 (.inr i)
theorem known_of_der {K x} (m : ∀ a, T a → Term.known K a = true) (h : Der T x) : Term.known K x = true := cl_built (fun a _ s => m a s.1) h
theorem known_iff {K x} (p : ∀ a ∈ K, Proper a) : Term.known K x = true ↔ Der (· ∈ K) x :=
  ⟨der_of_known, known_of_der fun a m => known_mem m (p a m)⟩
end LedgerRules.Criterion
