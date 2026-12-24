import Ogive.Proof.Pairs.GoodFrameLists
import Ogive.Proof.Pairs.BaseGrows
/-! # The live places of a list that opens, on the one oracle -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' ℓ'' : Trace slots Γ}
  {t t' t'' : Shadow (.pairs slots) Γ} {α : Type}
namespace ListStep
/-- The trace grows by calls that meet K, and the shadow changes in its table alone. -/
structure Ext (K : Op slots Γ → Prop) (ℓ ℓ' : Trace slots Γ) (t t' : Shadow (.pairs slots) Γ) : Prop where
  (sub : ℓ ⊆ ℓ') (new : ∀ x ∈ ℓ', x ∈ ℓ ∨ K x) (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (ready : t'.ready = t.ready) (tosses : t'.tosses = t.tosses)
variable {K K' : Op slots Γ → Prop}
theorem Ext.refl : Ext K ℓ ℓ t t := ⟨List.Subset.refl _, fun _ => .inl, rfl, rfl, rfl, rfl⟩
theorem Ext.trans (h : Ext K ℓ ℓ' t t') (h' : Ext K ℓ' ℓ'' t' t'') : Ext K ℓ ℓ'' t t'' :=
  ⟨List.Subset.trans h.sub h'.sub, fun x m => (h'.new x m).elim (h.new x) .inr, h'.sent.trans h.sent, h'.opens.trans h.opens, h'.ready.trans h.ready,
    h'.tosses.trans h.tosses⟩
theorem Ext.mono (h : Ext K ℓ ℓ' t t') (i : ∀ x, K x → K' x) : Ext K' ℓ ℓ' t t' := ⟨h.sub, fun x m => (h.new x m).imp_right (i x), h.sent, h.opens, h.ready, h.tosses⟩
theorem Ext.cons (h : Ext K ℓ ℓ' t t') {y} (k : K y) : Ext K ℓ (y :: ℓ') t t' :=
  ⟨List.Subset.trans h.sub (List.subset_cons_self _ _), fun x m => (List.mem_cons.1 m).elim (fun e => .inr (e ▸ k)) (h.new x), h.sent, h.opens, h.ready, h.tosses⟩
theorem Ext.old (h : Ext K ℓ ℓ' t t') {x} (m : x ∈ ℓ') (n : ¬ K x) : x ∈ ℓ := (h.new x m).resolve_right n
abbrev T (a : Rho × Mat) (s : Pair) (g : Table slots Γ) (v : Vals slots Γ) : Below slots Γ α → Trace slots Γ → (α → Trace slots Γ → Prop) → Prop :=
  Tri (answers a.2 s g v) (Lawful · g) (Clean · g v)
theorem step_op {y : Op slots Γ} {P} (law : Lawful ℓ g y) (tb : Tabled g ℓ t)
    (k : Clean (y :: ℓ) g v → Tabled g (y :: ℓ) t → P (answers a.2 s g v y, t) (y :: ℓ)) (n : ∀ z, y ≠ .pub z := by nofun) : T a s g v (op y t) ℓ P :=
  tri_op.2 ⟨law, fun c => k c fun z => by rw [tb z]; simp only [List.mem_cons, (n _).symm, false_or]⟩
theorem step_run {p : Pairs.Code slots Γ α} {P} (pub : ∀ z, K (.pub z)) (n : NoDraw p) (o : Only Askable p) (c : Clean ℓ g v) (tb : Tabled g ℓ t)
    (k : ∀ ℓ' t', Clean ℓ' g v → Tabled g ℓ' t' → Ext K ℓ ℓ' t t' → (∀ z ∈ asked g p, .pub z ∈ ℓ') → P (eval g p, t') ℓ') : T a s g v (run p t) ℓ P :=
  safe_run n c (o.asked g) fun c' => k _ _ c' (tb.grow (fun z => grown_table t _ z) fun z => by simp)
    ⟨List.subset_append_right _ _, fun x m => (List.mem_append.1 m).symm.imp_right fun m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact pub z,
      rfl, rfl, rfl, rfl⟩ fun z m => List.mem_append_left _ (List.mem_map_of_mem m)
section
variable {β : Type} {Q : β × Shadow (.pairs slots) Γ → Trace slots Γ → Prop}
theorem bind_op {y : Op slots Γ} {f : y.Reply → Code slots Γ β} (law : Lawful ℓ g y) (tb : Tabled g ℓ t)
    (k : Clean (y :: ℓ) g v → Tabled g (y :: ℓ) t → T a s g v (f (answers a.2 s g v y) t) (y :: ℓ) Q) (n : ∀ z, y ≠ .pub z := by nofun) :
    T a s g v ((op y >>= f) t) ℓ Q := tri_codeBind.2 (step_op law tb k n)
theorem bind_mark {e} {f : Unit → Code slots Γ β} (law : Lawful ℓ g (.mark e)) (tb : Tabled g ℓ t)
    (k : Clean (.mark e :: ℓ) g v → Tabled g (.mark e :: ℓ) t → T a s g v (f () t) (.mark e :: ℓ) Q) : T a s g v ((mark e >>= f) t) ℓ Q := bind_op law tb k
theorem bind_check {p} {f : Unit → Code slots Γ β} (law : p) (tb : Tabled g ℓ t)
    (k : Clean (.check p :: ℓ) g v → Tabled g (.check p :: ℓ) t → T a s g v (f () t) (.check p :: ℓ) Q) : T a s g v ((check p >>= f) t) ℓ Q :=
  bind_op (y := .check p) ⟨law, trivial⟩ tb k
theorem bind_run {p : Pairs.Code slots Γ α} {f : α → Code slots Γ β} (pub : ∀ z, K (.pub z)) (n : NoDraw p) (o : Only Askable p) (c : Clean ℓ g v) (tb : Tabled g ℓ t)
    (k : ∀ ℓ' t', Clean ℓ' g v → Tabled g ℓ' t' → Ext K ℓ ℓ' t t' → (∀ z ∈ asked g p, .pub z ∈ ℓ') → T a s g v (f (eval g p) t') ℓ' Q) :
    T a s g v ((run p >>= f) t) ℓ Q := tri_codeBind.2 (step_run pub n o c tb k)
theorem bind_pure {x : α} {f : α → Code slots Γ β} (k : T a s g v (f x t) ℓ Q) : T a s g v ((pure x >>= f) t) ℓ Q := k
theorem bind_get {f : _ → Code slots Γ β} (k : T a s g v (f t t) ℓ Q) : T a s g v ((get >>= f) t) ℓ Q := k
end
theorem secret_ext {S d₁} (h : Secret ℓ S d₁) (e : Ext K ℓ ℓ' t t') (u : ∀ l, ¬ K (.unlock l)) (o : ¬ K (.mark (.opened d₁))) (i : ∀ j, ¬ K (.mark (.listed j d₁))) :
    Secret ℓ' S d₁ :=
  ⟨fun l m => h.1 l (e.old m (u l)), fun m => h.2.1 (e.old m o), let ⟨l, n, m⟩ := h.2.2; ⟨l, n, fun x => m (e.old x (i _))⟩⟩

variable (a s rest g v) (d₁ : Hash) (r : Ask (.pairs slots) Γ) (l : List Attempt)
/-- The calls for the places from n on and before m. -/
def Placing (n m : ℕ) : Op slots Γ → Prop
  | .pub _ | .check _ | .get _ | .look _ => True
  | .mark (.seat pid S) => S = r.S ∧ ∃ x ∈ l, x.pid = pid
  | .make h => ∃ k, n ≤ k ∧ k < m ∧ h = .shf r.pid r.S d₁ (pieceA g d₁ r) k
  | .mark (.placed pid j _ mu _ _) => mu = muOf a s rest g r.msg ∧ ∃ k, n ≤ k ∧ k < m ∧ r.places[k]? = some (pid, j)
  | _ => False
/-- What the loop needs before the place n. -/
structure Before (n : ℕ) (ℓ : Trace slots Γ) (t : Shadow (.pairs slots) Γ) : Prop where
  (clean : Clean ℓ g v) (table : Tabled g ℓ t) (listing : Listing a s rest g ℓ d₁ r l) (seat : ∀ pid S, Has ℓ (.seat pid S) → Pooled g ℓ pid S)
  (home : Has ℓ (.home d₁ r.pid r.S)) (known : Has ℓ (.known d₁ (pieceA g d₁ r))) (secret : Secret ℓ r.S d₁) (ready : ∀ x ∈ l, Ready ℓ t x)
  (make : ∀ k, n ≤ k → .make (.shf r.pid r.S d₁ (pieceA g d₁ r) k) ∉ ℓ)
  (place : ∀ k pid j, n ≤ k → r.places[k]? = some (pid, j) → ∀ w mu c b, ¬ Has ℓ (.placed pid j w mu c b))
/-- What the loop gives from the place n on. -/
structure After' (n : ℕ) (ℓ₀ : Trace slots Γ) (t₀ : Shadow (.pairs slots) Γ) (lv : List Bool) (ℓ : Trace slots Γ) (t : Shadow (.pairs slots) Γ) : Prop where
  (clean : Clean ℓ g v) (table : Tabled g ℓ t) (ext : Ext (Placing a s rest g d₁ r l n (n + lv.length)) ℓ₀ ℓ t₀ t)
  (size : n + lv.length ≤ max n l.length ∧ (n < l.length → 1 ≤ lv.length))
  (flag : ∀ k < lv.length, lv.getD k false = (pickAt a s rest g d₁ r l (trueCoin g v d₁ r) (n + k)).elim false (flagB a s v r))
  (early : ∀ k, k + 1 < lv.length → ¬ Joint a s rest g v d₁ r l (n + k))
  (last : n + lv.length < l.length → 1 ≤ lv.length ∧ Joint a s rest g v d₁ r l (n + lv.length - 1))
  (made : ∀ k < lv.length, .make (.shf r.pid r.S d₁ (pieceA g d₁ r) (n + k)) ∈ ℓ ∧ ∀ x, l[n + k]? = some x →
    Has ℓ (.placed x.pid x.j x.w (muOf a s rest g r.msg) ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) (n + k)).map (·.2.c)) (lv.getD k false)))
variable {a s rest g v d₁ r l}
theorem Placing.mono {n m n' m'} {x} (h : Placing a s rest g d₁ r l n m x) (i : n' ≤ n) (j : m ≤ m') : Placing a s rest g d₁ r l n' m' x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | e <;> try exact h
  · obtain ⟨k, h₁, h₂, h₃⟩ := h; exact ⟨k, i.trans h₁, h₂.trans_le j, h₃⟩
  · cases e <;> try exact h
    obtain ⟨h₀, k, h₁, h₂, h₃⟩ := h; exact ⟨h₀, k, i.trans h₁, h₂.trans_le j, h₃⟩
theorem Before.next {n} (h : Before a s rest g v d₁ r l n ℓ t) (c : Clean ℓ' g v) (tb : Tabled g ℓ' t') (e : Ext (Placing a s rest g d₁ r l n (n + 1)) ℓ ℓ' t t') :
    Before a s rest g v d₁ r l (n + 1) ℓ' t' := by
  refine ⟨c, tb, h.listing.mono e.sub, fun pid S m => (e.new _ m).elim (fun m => (h.seat pid S m).mono e.sub) ?_, e.sub h.home, e.sub h.known,
    secret_ext h.secret e (fun _ => id) id fun _ => id, fun x m => (h.ready x m).mono e.sub (e.ready ▸ List.Subset.refl _), fun k i m => ?_, fun k pid j i p w mu c b m => ?_⟩
  · rintro ⟨rfl, x, k, rfl⟩; exact (h.listing.taken x k).pooled.mono e.sub
  · rcases e.new _ m with m | ⟨k', h₁, h₂, h₃⟩
    · exact h.make k (by omega) m
    · cases h₃; omega
  · rcases e.new _ m with m | ⟨-, k', h₁, h₂, h₃⟩
    · exact h.place k pid j (by omega) p w mu c b m
    · have := h.listing.index p h₃; omega
theorem pick_eq (hv : Solves g v) {n x} (e : l[n]? = some x) : pickAt a s rest g d₁ r l (trueCoin g v d₁ r) n =
    ((v (.shf r.pid r.S d₁ (pieceA g d₁ r) n)).bind fun y =>
      eval g (Γ.ρ.steer (.pairs slots) fips a.2 (sumOf a s rest) (muOf a s rest g r.msg) x.w y)).map (x, ·) := by
  have k : v (.shf r.pid r.S d₁ (pieceA g d₁ r) n) = g (onH (.shift (trueCoin g v d₁ r) d₁ n)) := hv _
  rw [pickAt, eval_pick, k, Option.map_bind]
  simp only [e, Option.bind_some]; rfl
theorem place_safe (hv : Solves g v) (m : ℕ) : ∀ n ℓ t, l.length - n = m → Before a s rest g v d₁ r l n ℓ t →
    T a s g v (place a.2 (sumOf a s rest) rest r.pid r.S d₁ (muOf a s rest g r.msg) (pieceA g d₁ r) (l.drop n) n t) ℓ
      fun y ℓ' => After' a s rest g v d₁ r l n ℓ t y.1 ℓ' y.2 := by
  induction m with
  | zero =>
    intro n ℓ t z h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨h.clean, h.table, .refl, ⟨le_max_left .., fun c => by omega⟩, nofun, nofun, fun c => by simp only [List.length_nil] at c; omega, nofun⟩
  | succ m ih =>
    intro n ℓ t z h
    have lt : n < l.length := by omega
    obtain ⟨x, e⟩ : ∃ x, l[n]? = some x := ⟨_, List.getElem?_eq_getElem lt⟩
    have mem : x ∈ l := List.mem_of_getElem? e
    have seated := h.listing.pool.1
    rw [List.drop_eq_getElem_cons lt, show l[n] = x from (List.getElem?_eq_some_iff.1 e).2, place]
    let K := Placing a s rest g d₁ r l n (n + 1)
    have pub : ∀ z, K (.pub z) := fun _ => trivial
    refine bind_get (bind_check (h.ready x mem).1 h.table fun c₁ t₁ => ?_)
    refine bind_mark ⟨⟨seated, fun S' m => ?_⟩, trivial⟩ t₁ fun c₂ t₂ => ?_
    · exact (h.seat _ _ ((List.mem_cons.1 m).resolve_left nofun)).unique h.clean (h.listing.taken x mem).pooled
    have e₂ : Ext K ℓ _ t t := (Ext.refl.cons (y := .check ((x.pid, x.j) ∈ t.ready)) trivial).cons (y := .mark (.seat x.pid r.S)) ⟨rfl, x, mem, rfl⟩
    refine bind_op ⟨fun _ m => h.make n le_rfl (by simpa using m), ⟨e₂.sub h.home, e₂.sub h.known⟩,
      secret_ext h.secret e₂ (fun _ => id) id fun _ => id⟩ t₂ fun c₃ t₃ => ?_
    have e₃ := e₂.cons (y := .make (.shf r.pid r.S d₁ (pieceA g d₁ r) n)) ⟨n, le_rfl, n.lt_succ_self, rfl⟩
    refine bind_op ⟨trivial, ⟨e₃.sub h.home, e₃.sub h.known⟩, List.mem_cons_self⟩ t₃ fun c₄ t₄ => ?_
    have e₄ := e₃.cons (y := .get (.shf r.pid r.S d₁ (pieceA g d₁ r) n)) trivial
    have pk := pick_eq (a := a) (s := s) (rest := rest) (d₁ := d₁) (r := r) hv e
    /- the rest, from the pick p on -/
    have go (p : Option Pick) (hp : pickAt a s rest g d₁ r l (trueCoin g v d₁ r) n = p.map (x, ·)) (ℓ₅ t₅) (c₅ : Clean ℓ₅ g v) (tb : Tabled g ℓ₅ t₅)
        (e₅ : Ext K ℓ ℓ₅ t t₅) (sx : Has ℓ₅ (.seat x.pid r.S)) (mk : .make (.shf r.pid r.S d₁ (pieceA g d₁ r) n) ∈ ℓ₅)
        (np : ∀ w mu c b, ¬ Has ℓ₅ (.placed x.pid x.j w mu c b)) : T a s g v ((do
          let b ← p.elim (pure false) fun p => op (.look (.flag x.pid r.S x.j p.c))
          mark (.placed x.pid x.j x.w (muOf a s rest g r.msg) (p.map (·.c)) b)
          let other ← p.elim (pure false) fun p => (·.1) <$> run (tested r.S a.2 (fun _ => rest) (hidden Γ + 1) x p.c)
          if b ∧ other then pure [b] else (b :: ·) <$> place a.2 (sumOf a s rest) rest r.pid r.S d₁ (muOf a s rest g r.msg) (pieceA g d₁ r) (l.drop (n + 1)) (n + 1)
            : Code slots Γ (List Bool)) t₅) ℓ₅ fun y ℓ' => After' a s rest g v d₁ r l n ℓ t y.1 ℓ' y.2 := by
      have fin (b other : Bool) (hb : b = (p.map (x, ·)).elim false (flagB a s v r)) (ho : b ∧ other ↔ Joint a s rest g v d₁ r l n) (ℓ₈ t₈)
          (c₈ : Clean ℓ₈ g v) (tb : Tabled g ℓ₈ t₈) (e₈ : Ext K ℓ ℓ₈ t t₈) (mk : .make (.shf r.pid r.S d₁ (pieceA g d₁ r) n) ∈ ℓ₈)
          (pl : Has ℓ₈ (.placed x.pid x.j x.w (muOf a s rest g r.msg) (p.map (·.c)) b)) : T a s g v ((if b ∧ other then pure [b] else
            (b :: ·) <$> place a.2 (sumOf a s rest) rest r.pid r.S d₁ (muOf a s rest g r.msg) (pieceA g d₁ r) (l.drop (n + 1)) (n + 1)
              : Code slots Γ (List Bool)) t₈) ℓ₈ fun y ℓ' => After' a s rest g v d₁ r l n ℓ t y.1 ℓ' y.2 := by
        have pl' {ℓ'} (i : ℓ₈ ⊆ ℓ') (y) (ey : l[n + 0]? = some y) : Has ℓ' (.placed y.pid y.j y.w (muOf a s rest g r.msg)
            ((pickAt a s rest g d₁ r l (trueCoin g v d₁ r) (n + 0)).map (·.2.c)) b) := by
          obtain rfl : x = y := Option.some.inj (e.symm.trans ey)
          rw [Nat.add_zero, hp, Option.map_map]; exact i pl
        refine tri_ite.2 ⟨fun j => ⟨c₈, tb, e₈, ⟨le_max_of_le_right lt, fun _ => le_rfl⟩, fun k i => ?_, fun k i => ?_, fun _ => ⟨le_rfl, ho.1 j⟩, fun k i => ?_⟩, fun j => ?_⟩
        · obtain rfl : k = 0 := by simpa using i
          exact hb.trans (hp ▸ rfl)
        · simp at i
        · obtain rfl : k = 0 := by simpa using i
          exact ⟨mk, pl' (List.Subset.refl _)⟩
        refine tri_codeMap.2 ((ih (n + 1) ℓ₈ t₈ (by omega) (h.next c₈ tb e₈)).mono fun y ℓ' q => ?_)
        have sz := q.size
        refine ⟨q.clean, q.table, (e₈.mono fun _ w => w.mono le_rfl (by simp)).trans (q.ext.mono fun _ w => w.mono n.le_succ (by simp; omega)),
          ⟨by simp only [List.length_cons]; omega, fun _ => by simp⟩, fun k i => ?_, fun k i => ?_, fun i => ?_, fun k i => ?_⟩
        · cases k with
          | zero => exact hb.trans (hp ▸ rfl)
          | succ k => rw [show n + (k + 1) = n + 1 + k by omega, ← q.flag k (by simpa using i)]; rfl
        · cases k with
          | zero => exact fun w => j (ho.2 w)
          | succ k => rw [show n + (k + 1) = n + 1 + k by omega]; exact q.early k (by simpa using i)
        · simp only [List.length_cons] at i ⊢
          have := q.last (by omega)
          exact ⟨by omega, by rw [show n + (y.1.length + 1) - 1 = n + 1 + y.1.length - 1 by omega]; exact this.2⟩
        · cases k with
          | zero => exact ⟨q.ext.sub mk, pl' q.ext.sub⟩
          | succ k => rw [show n + (k + 1) = n + 1 + k by omega]; exact q.made k (by simpa using i)
      have kp (b) : K (.mark (.placed x.pid x.j x.w (muOf a s rest g r.msg) (p.map (·.c)) b)) := ⟨rfl, n, le_rfl, n.lt_succ_self, h.listing.place e⟩
      have sm : Has ℓ₅ (.summed x.pid x.j x.w) := e₅.sub (h.ready x mem).2
      cases p with
      | none =>
        refine bind_pure (bind_mark ⟨⟨sm, np⟩, trivial⟩ tb fun c₇ t₇ => bind_pure ?_)
        exact fin false false rfl ⟨fun w => (nomatch w.1), fun ⟨y, w, _⟩ => by rw [hp] at w; cases w⟩ _ _ c₇ t₇ (e₅.cons (kp _))
          (List.mem_cons_of_mem _ mk) List.mem_cons_self
      | some p =>
        simp only [Option.elim_some, ← run_map]
        refine bind_op ⟨trivial, by simpa [Look.reads, Proper] using sx, trivial⟩ tb fun c₆ t₆ => ?_
        rw [show answers a.2 s g v (.look (.flag x.pid r.S x.j p.c)) = flagB a s v r (x, p) by rw [flagB, answers]]
        generalize hb : flagB a s v r (x, p) = b
        refine bind_mark ⟨⟨List.mem_cons_of_mem _ sm, fun w mu c b m => np w mu c b (by simpa using m)⟩, trivial⟩ t₆ fun c₇ t₇ => ?_
        refine bind_run pub (noDraw_map _ (noDraw_tested _ _ _ _ _ _)) (.map _ (wide_askable.tested (askable_other seated) ..)) c₇ t₇ fun ℓ₈ t₈ c₈ tb₈ e₈ _ => ?_
        rw [eval_map, show (eval g (tested r.S a.2 (fun _ => rest) (hidden Γ + 1) x p.c)).1 = flagA a rest g r (x, p) by rw [flagA]]
        generalize ho : flagA a rest g r (x, p) = other
        have k1 : b ∧ other ↔ Joint a s rest g v d₁ r l n := by
          rw [← hb, ← ho]; exact ⟨fun w => ⟨_, hp, w⟩, fun ⟨y, w, q⟩ => by rw [hp] at w; cases w; exact q⟩
        exact fin b other (by rw [Option.map_some, Option.elim_some, hb]) k1 _ _ c₈ tb₈
          (((e₅.cons (y := .look (.flag x.pid r.S x.j p.c)) trivial).cons (kp b)).trans e₈) (e₈.sub (by simp [mk])) (e₈.sub List.mem_cons_self)
    have np (ℓ₅ t₅) (e₅ : Ext (fun x => ∃ z, x = .pub z) (.get (.shf r.pid r.S d₁ (pieceA g d₁ r) n) :: .make (.shf r.pid r.S d₁ (pieceA g d₁ r) n) ::
        .mark (.seat x.pid r.S) :: .check ((x.pid, x.j) ∈ t.ready) :: ℓ) ℓ₅ t t₅) (w mu c b) : ¬ Has ℓ₅ (.placed x.pid x.j w mu c b) := fun m =>
      h.place n _ _ le_rfl (h.listing.place e) w mu c b (by simpa using e₅.old m nofun)
    simp only [answers]
    generalize v (.shf r.pid r.S d₁ (pieceA g d₁ r) n) = u at pk ⊢
    cases u with
    | none => exact bind_pure (go none pk _ _ c₄ t₄ e₄ (by simp) (by simp) (np _ _ .refl))
    | some y =>
      rw [Option.bind_some] at pk
      refine bind_run (K := fun x => ∃ z, x = .pub z) (fun z => ⟨z, rfl⟩) (noDraw_steer noDraw_fips _ _ _ _ _ _ _) (wide_askable.steer ..) c₄ t₄
        fun ℓ₅ t₅ c₅ tb₅ e₅ _ => ?_
      have k1 := e₄.trans (e₅.mono fun _ ⟨z, w⟩ => w ▸ pub z)
      generalize eval g (Γ.ρ.steer (.pairs slots) fips a.2 (sumOf a s rest) (muOf a s rest g r.msg) x.w y) = p at pk ⊢
      have k2 := go p pk _ _ c₅ tb₅ k1 (e₅.sub (by simp)) (e₅.sub (by simp)) (np _ _ e₅)
      exact k2
end ListStep
end Ogive.Pairs.Sym
