import Ogive.Proof.Pairs.MatchRight
import Ogive.Proof.Pairs.BaseReal
/-! # The relation between the code on names and the front, and the steps -/
noncomputable section
namespace Ogive.Pairs.Sym.Fit
open Classical Common Common.Hop
open Function hiding eval
open Ogive.Pairs.Front (InB Hid)
open scoped ENNReal
variable {slots : Bool} {Γ : Setting} {α β : Type} (A : Mat) (s : Pair) (c : Cells slots Γ)

/-! ## Shadows, tables and the core -/
/-- Why a named cell is not read again. -/
def Spent (ℓ : Trace slots Γ) (t' : Shade slots Γ) : Cell slots Γ → Prop
  | .base (.inr z) => t'.table z ≠ none | .first pid S p a K => .make (.com pid S p a K) ∈ ℓ
  | .rest pid S p a K => ∃ l, .unlock l ∈ ℓ ∧ .com pid S p a K ∈ l | .fail pid _ j => t'.fails (pid, j, hidden Γ) ≠ none
  | .nonce pid _ j => ∃ w, .mark (.summed pid j w) ∈ ℓ | .own (.str pid _ (.accept j)) => ∃ w mu e b, .mark (.placed pid j w mu e b) ∈ ℓ
  | .own (.shf pid S d κ k) => .make (.shf pid S d κ k) ∈ ℓ | _ => False
/-- The stage of an attempt in the core. -/
def Staged (t : Shade slots Γ) (ℓ : Trace slots Γ) (κ : Core.State (model slots Γ)) (pid : Hash) (j : ℕ) (w : Vec 6 Fq) : Prop :=
  ∃ S n, .mark (.seat pid S) ∈ ℓ ∧ c (.fail pid S j) = false ∧ t.number (pid, j) = some n ∧
    ((∀ w' mu e b, .mark (.placed pid j w' mu e b) ∉ ℓ) → κ.attempts[n]? = some ((), (), .complete (update 0 0 (c (.nonce pid S j))) w)) ∧
    ∀ w' mu e, .mark (.placed pid j w' mu (some e) true) ∈ ℓ → κ.attempts[n]? = some ((), (), .passed ((c (.nonce pid S j)).1 + scale e s.1))
structure Low (t : Shade slots Γ) (ℓ : Trace slots Γ) (T : Written slots Γ) (t' : Shade slots Γ) (κ : Named.Deep slots Γ) : Prop where
  (sent : t'.sent = t.sent) (opens : t'.opens = t.opens) (tosses : t'.tosses = t.tosses) (number : t'.number = t.number) (ready : t'.ready = t.ready)
  found : ∀ pid a K i sd, ¬ InB i → t'.table (.inl (.commit pid a K i sd)) = t.table (.inl (.commit pid a K i sd))
  tabs : Tabs c T t'
  fails : ∀ pid j g b, t'.fails (pid, j, g) = some b → ∃ S, .mark (.seat pid S) ∈ ℓ ∧ b = c (.fail pid S j)
  length : κ.1.attempts.length = t.tosses
  numbers : ∀ x n, t.number x = some n → n < t.tosses ∧ ∀ x', t.number x' = some n → x' = x
  staged : ∀ pid j w, .mark (.summed pid j w) ∈ ℓ → Staged s c t ℓ κ.1 pid j w
  placed : ∀ mu ∈ κ.1.placed, ∃ pid j w e b, .mark (.placed pid j w mu e b) ∈ ℓ
  nodup : κ.2.Nodup
  spent : ∀ x ∈ κ.2, Spent ℓ t' x
/-- Calls that neither sum nor place an attempt. -/
def Idle : Op slots Γ → Prop | .mark (.summed ..) | .mark (.placed ..) => False | _ => True
variable {s c} {t t' t₂ t₂' : Shade slots Γ} {ℓ ℓ' : Trace slots Γ} {T : Written slots Γ} {κ : Named.Deep slots Γ}
theorem Spent.mono {x} (h : Spent ℓ t' x) (i : ℓ ⊆ ℓ') (a : ∀ z, t'.table z ≠ none → t₂'.table z ≠ none) (b : ∀ z, t'.fails z ≠ none → t₂'.fails z ≠ none) :
    Spent ℓ' t₂' x := by
  rcases x with (_ | z) | (_ | _ | _ | _ | _ | ⟨_, _, _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> try exact h
  exacts [a z h, let ⟨w, mu, e, b, m⟩ := h; ⟨w, mu, e, b, i m⟩, i h, i h, let ⟨l, m, n⟩ := h; ⟨l, i m, n⟩, b _ h, let ⟨w, m⟩ := h; ⟨w, i m⟩]
/-- The trace grows by idle calls. -/
theorem Low.trace (h : Low s c t ℓ T t' κ) {new : Trace slots Γ} (n : ∀ x ∈ new, Idle x) : Low s c t (new ++ ℓ) T t' κ := by
  have i : ℓ ⊆ new ++ ℓ := List.subset_append_right _ _
  have o {x} (m : x ∈ new ++ ℓ) (k : ¬ Idle x := by exact id) : x ∈ ℓ := (List.mem_append.1 m).resolve_left fun m => k (n x m)
  exact { h with
    fails := fun pid j g b e => let ⟨S, m, e⟩ := h.fails pid j g b e; ⟨S, i m, e⟩
    staged := fun pid j w m => let ⟨S, k, a, b, d, e, f⟩ := h.staged pid j w (o m)
      ⟨S, k, i a, b, d, fun m => e fun _ _ _ _ m' => m _ _ _ _ (i m'), fun _ _ _ m => f _ _ _ (o m)⟩
    placed := fun mu m => let ⟨a, b, d, e, f, m⟩ := h.placed mu m; ⟨a, b, d, e, f, i m⟩
    spent := fun x m => (h.spent x m).mono i (fun _ => id) fun _ => id }
theorem Low.cons (h : Low s c t ℓ T t' κ) {x : Op slots Γ} (n : Idle x := by trivial) : Low s c t (x :: ℓ) T t' κ :=
  h.trace (new := [x]) fun _ m => List.mem_singleton.1 m ▸ n
/-- Both tables grow, by the same commitments. -/
theorem Low.tables (h : Low s c t ℓ T t' κ) {l l' : List (Ora slots Γ)} {u} (e : ∀ z, ¬ NoCommit z → (z ∈ l ↔ z ∈ l'))
    (a : Adds t' (grown (shown c T) t' l') κ.2 u) : Low s c (grown (shown c T) t l) ℓ T (grown (shown c T) t' l') (κ.1, u) := by
  obtain ⟨new, rfl, d, m⟩ := a
  have g z (k : t'.table z ≠ none) : (grown (shown c T) t' l').table z ≠ none := by rw [grown_table]; split_ifs; exacts [nofun, k]
  exact { h with
    found := fun pid a K i sd n => by simp only [grown_table, e (onH (.commit pid a K i sd)) id, h.found pid a K i sd n]
    tabs := h.tabs.grown c l'
    nodup := List.nodup_append.2 ⟨d, h.nodup, fun x a y b e => by obtain ⟨z, rfl, k, -⟩ := m x a; subst e; exact h.spent _ b k⟩
    spent := fun x a => (List.mem_append.1 a).elim (fun a => by obtain ⟨z, rfl, -, k⟩ := m x a; exact k) fun a =>
      (h.spent x a).mono (fun _ => id) g fun _ => id }
theorem adds_refl (t t' : Shade slots Γ) (u) : Adds t t' u u := ⟨[], rfl, .nil, nofun⟩
/-- The left table grows by points that are no commitments. -/
theorem Low.left (h : Low s c t ℓ T t' κ) {l : List (Ora slots Γ)} (e : ∀ z ∈ l, NoCommit z) : Low s c (grown (shown c T) t l) ℓ T t' κ := by
  have := h.tables (l := l) (l' := []) (fun z n => ⟨fun m => (n (e z m)).elim, nofun⟩) (adds_refl _ _ _)
  rwa [grown_nil] at this
/-- A quiet part of the left run whose calls are idle and hold no commitment. -/
theorem Low.grows (h : Low s c t ℓ T t' κ) {x : Code slots Γ α} (g : Grows (said A s c T) (shown c T) NoCommit x)
    (n : ∀ y ∈ asked (said A s c T) (x t), Idle y) : Low s c (eval (said A s c T) (x t)).2 (asked (said A s c T) (x t) ++ ℓ) T t' κ := by
  rw [(g.2 t).1]; exact (h.left (g.2 t).2).trace n
/-- Real code with no commitment, on the right. -/
theorem Low.right (h : Low s c t ℓ T t' κ) {p : Pairs.Code slots Γ α} (o : Only NoCommit p) :
    ∃ t₂' u, evR A s c (Named.run p t') κ = ((eval (shown c T) p, t₂'), κ.1, u) ∧ Low s c t ℓ T t₂' (κ.1, u) := by
  obtain ⟨u, a, e⟩ := evR_run A s c h.tabs p κ
  have := h.tables (l := []) (fun z n => ⟨nofun, fun m => (n (o.asked _ z m)).elim⟩) a
  rw [grown_nil] at this; exact ⟨_, u, e, this⟩
/-- Real code that calls the same points on both sides. -/
theorem Low.both (h : Low s c t ℓ T t' κ) {p : Pairs.Code slots Γ α} {p' : Pairs.Code slots Γ β} (e : asked (shown c T) p = asked (shown c T) p') :
    ∃ t₂' u, evR A s c (Named.run p' t') κ = ((eval (shown c T) p', t₂'), κ.1, u) ∧
      Low s c (grown (shown c T) t (asked (shown c T) p)) ((asked (shown c T) p).map .pub ++ ℓ) T t₂' (κ.1, u) := by
  obtain ⟨u, a, k⟩ := evR_run A s c h.tabs p' κ
  exact ⟨_, u, k, (h.tables (fun _ _ => by rw [e]) a).trace fun x m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; trivial⟩
theorem Tabs.agrees (h : Tabs c T t') : Agrees A s (said A s c T) (shown c T) (held A s c) := by
  have v (b : Look slots Γ) (o : ∀ d ∈ b.reads, d.own = false) :
      b.view A s (eval c (Terms.values (𝒯 := terms slots Γ A s) (valueOf A s) b.reads)) = b.view A s (held A s c) :=
    (terms slots Γ A s).view_local b _ _ fun d m => (Terms.eval_values c m).trans (late_held A s c (o d m))
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun pid S p => ?_, fun pid a K i l ct => ?_, h.keeps A s c⟩
  · exact (eval_map c _ _).trans (v (.string pid S p) (by simp [Look.reads, Hd.own]))
  · exact (eval_map c _ _).trans (v (.salted pid a K i l ct) (by simp [Look.reads, Hd.own]))

/-! ## Keepers -/
/-- The names of a list of the party i, on a keeper k. -/
def Neat (i : Γ.Party) (k : Keeper slots Γ) (l : Listed (After slots Γ)) : Prop := l.pid ∈ k.seen ∧ l.more.pid = l.pid ∧
  (∀ P, k.pools l.pid = some P → P.S = l.more.S) ∧ (∀ n e, l.more.sym n ≠ some (.inr e)) ∧ (∀ n, l.more.gone n = none) ∧
  (¬ InB i → l.more.node = none ∧ ∀ n, l.more.sym n = none)
def Tidy (i : Γ.Party) (k : Keeper slots Γ) : Prop := (∀ pid P, k.pools pid = some P → pid ∈ k.seen) ∧ ∀ d l, k.lists d = some l → Neat i k l
section
variable {i : Γ.Party} {k k' : Keeper slots Γ}
theorem Tidy.of (h : Tidy i k) (seen : ∀ pid ∈ k.seen, pid ∈ k'.seen)
    (pools : ∀ pid P', k'.pools pid = some P' → (∃ P, k.pools pid = some P ∧ P'.S = P.S) ∨ pid ∉ k.seen ∧ pid ∈ k'.seen)
    (lists : ∀ d l, k'.lists d = some l → k.lists d = some l ∨ Neat i k l) : Tidy i k' :=
  ⟨fun pid P' e => (pools pid P' e).elim (fun ⟨P, e, _⟩ => seen _ (h.1 pid P e)) And.right, fun d l e =>
    let ⟨a, b, p, q⟩ := (lists d l e).elim (h.2 d l) id
    ⟨seen _ a, b, fun P' e => (pools _ P' e).elim (fun ⟨P, e, m⟩ => m.trans (p P e)) fun m => (m.1 a).elim, q⟩⟩
theorem Tidy.same (h : Tidy i k) (seen : k'.seen = k.seen) (pools : k'.pools = k.pools) (lists : ∀ d l, k'.lists d = some l → k.lists d = some l ∨ Neat i k l) :
    Tidy i k' := h.of (fun _ m => seen ▸ m) (fun _ P e => .inl ⟨P, pools ▸ e, rfl⟩) lists
theorem Tidy.setBlock (h : Tidy i k) (x b) : Tidy i (k.setBlock x b) := by unfold Keeper.setBlock; exact h.same rfl rfl fun _ _ => .inl
theorem Tidy.release (h : Tidy i k) (l) : Tidy i (k.release l) := by unfold Keeper.release; exact h.same rfl rfl fun _ _ => .inl
theorem Tidy.setList (h : Tidy i k) (d) {o} (n : ∀ l, o = some l → Neat i k l) : Tidy i (k.setList d o) := by
  unfold Keeper.setList
  refine h.same rfl rfl fun e l m => ?_
  simp only [update_apply] at m; split_ifs at m; exacts [.inr (n l m), .inl m]
theorem Tidy.shut (h : Tidy i k) (d) : Tidy i (k.setList d none) := h.setList d nofun
theorem Tidy.setPool (h : Tidy i k) {pid P P'} (e : k.pools pid = some P) (m : P'.S = P.S) : Tidy i (k.setPool pid P') := by
  unfold Keeper.setPool
  refine h.of (fun _ => id) (fun x Q n => ?_) fun _ _ => .inl
  simp only [update_apply] at n; split_ifs at n with y
  · cases n; exact .inl ⟨P, y ▸ e, m⟩
  · exact .inl ⟨Q, n, rfl⟩
theorem Tidy.drop (h : Tidy i k) (pid) : Tidy i (k.drop pid) := by
  unfold Keeper.drop
  refine h.of (fun _ => id) (fun x Q n => ?_) fun _ _ m => .inl (Option.filter_eq_some_iff.1 m).1
  simp only [update_apply] at n; split_ifs at n; exact .inl ⟨Q, n, rfl⟩
theorem Tidy.keep (h : Tidy i k) (pid P) : Tidy i (k.keep pid P) := by
  unfold Ogive.Keeper.keep; split_ifs with m
  · exact h
  · refine h.of (fun _ => List.mem_cons_of_mem _) (fun x Q n => ?_) fun _ _ => .inl
    simp only [update_apply] at n; split_ifs at n with y
    exacts [.inr ⟨y ▸ m, y ▸ List.mem_cons_self⟩, .inl ⟨Q, n, rfl⟩]
end

/-! ## The relation -/
variable (s c)
structure Upper (σ : State slots Γ) (φ : Front.State slots Γ) (ck : Option Pair) : Prop where
  (dealt : φ.dealt = σ.dealt) (runs : φ.runs = σ.runs) (attempts : φ.attempts = σ.attempts) (log : φ.log = σ.log) (live : φ.live = σ.live)
  keepers : φ.keepers = fun i => (σ.keepers i).map (After.read (held A s c))
  key : φ.key = σ.key.map fun r _ => r
  core : ck = σ.key
  keyed : ∀ r, σ.key = some r → σ.dealt ∧ φ.star = image A s ∧ (model slots Γ).check r s
  idle : σ.key = none → ¬ σ.dealt ∧ σ.runs = [] ∧ ∀ i pid, (σ.keepers i).pools pid = none
  tidy : ∀ i, Tidy i (σ.keepers i)
def Rel (σ : All slots Γ) (l : Trace slots Γ × Written slots Γ) (φ : Named.All slots Γ) (κ : Named.Deep slots Γ) : Prop :=
  Upper A s c σ.1 φ.1 κ.1.key ∧ Low s c σ.2 l.1 l.2 φ.2 κ
variable {s c} in
/-- One keeper changes on both sides. -/
theorem Upper.at {σ φ ck} (h : Upper A s c σ φ ck) (i : Γ.Party) {k : Keeper slots Γ} (tidy : Tidy i k) (n : σ.key = Option.none → ∀ pid, k.pools pid = Option.none) :
    Upper A s c { σ with keepers := update σ.keepers i k } { φ with keepers := update φ.keepers i (k.map (After.read (held A s c))) } ck :=
  { h with
    keepers := by
      funext j; simp only [h.keepers, update_apply]; split_ifs <;> rfl
    idle := fun e => ⟨(h.idle e).1, (h.idle e).2.1, fun j pid => by
      simp only [update_apply]; split_ifs; exacts [n e pid, (h.idle e).2.2 j pid]⟩
    tidy := fun j => by
      simp only [update_apply]; split_ifs with e; exacts [e ▸ tidy, h.tidy j] }
/-- There is no key, and there will be none. -/
def Lost (σ : State slots Γ) : Prop := σ.dealt ∧ σ.key = none
/-- The moves that P names keep the relation. -/
def Holds (P : ∀ {slots Γ}, Ora slots Γ ⊕ Move slots Γ → Prop) : Prop := ∀ slots (Γ : Setting) (a : Rho × Mat) s (c : Cells slots Γ) x σ l φ κ, P x →
  Rel a.2 s c σ l φ κ → Le a.2 s c (reply true a s x σ) l (Named.reply a x φ) κ fun r l r' κ => r.1 = r'.1 ∧ (Lost r.2.1 ∨ Rel a.2 s c r.2 l r'.2 κ)
def HoldsSmall : Prop := Holds fun x => match x with
  | .inl _ | .inr (.deal _) | .inr (.toss ..) | .inr (.keep ..) | .inr (.take ..) => True
  | .inr (.commit i ..) | .inr (.open i ..) | .inr (.flags i ..) | .inr (.call i ..) => ¬ InB i | _ => False
def HoldsCommit : Prop := Holds fun x => match x with | .inr (.commit i ..) => InB i | _ => False
def HoldsOpen : Prop := Holds fun x => match x with | .inr (.open i ..) => InB i | _ => False
def HoldsList : Prop := Holds fun x => match x with | .inr (.list ..) => True | _ => False
def HoldsFlags : Prop := Holds fun x => match x with | .inr (.flags i ..) => InB i | _ => False
def HoldsCall : Prop := Holds fun x => match x with | .inr (.call i ..) => InB i | _ => False
end Ogive.Pairs.Sym.Fit
