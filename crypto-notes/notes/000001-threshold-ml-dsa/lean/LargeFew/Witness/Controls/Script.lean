import LargeFew.Witness.Controls.Switch
import LargeFew.Witness.Plays.Script
import LargeTables.Witness.Controls.Signer

/-! # Scripts beside the true vault, for one helper and one signer with one rule dropped -/
noncomputable section
namespace LargeFew.Controls
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position KeyTest Row)
open MoulinTables.Witness (Steady)
open LargeFew.Plays (Steps script Reaches reaches_pure reaches_bind reaches_vault fixed_serve gives_pick)

/-- One helper and one signer, both honest, on chains, with two groups, two wires and two coins. -/
abbrev tiny : Profile where
  N := 1
  f := 0
  N' := 1
  T := 1
  T₁ := 1
  T₂ := 1
  most := 2
  chain := true
  admits M κ := M = 1 ∧ κ = 1
  self _ := none
  maker _ _ := id
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
  Said := Unit
theorem tiny_ok : Bounded (p := tiny) ∅ ∅ := by
  have s₁ : Row.three.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : Row.three.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  exact ⟨⟨⟨by simp, by simp, fun _ => ⟨fun _ => show #{t : Fin 1 | t.val < 1} = 1 by decide, fun _ => by simp⟩,
    ⟨by norm_num, by norm_num, by norm_num; linarith, by norm_num; linarith⟩, fun _ _ => Fin.castLE_injective (by norm_num)⟩, by norm_num,
    fun _ _ h => by simp [h.1], fun _ _ => injective_id⟩, by simp, by simp⟩
/-- The ends of a script under a fixed hash, with a cap of two attempts. -/
def played (r : Option Rule) (H : Bytes → Out) (key : Key) (l : Steps tiny) : Set ((Unit × Book tiny) × Vault tiny) :=
  (fixed H ((aroundBy r ∅ ∅ 2 (script l {})).serve (keeper key) {})).support

variable {r : Option Rule} {H : Bytes → Out} {key : Key} {B B₀ : Book tiny} {V : Vault tiny} {P : Book tiny → Prop} {l : Steps tiny} {x : Book tiny → Call tiny}
variable (r) in
def after : Steps tiny → Book tiny → Code tiny (Book tiny)
  | [], B => pure B
  | x :: l, B => stepBy r ∅ ∅ 2 (x B) B >>= fun o => after l o.2
variable (r H key) in
/-- Some run of the script leads from B and V to a book that meets P. -/
def Leads (l : Steps tiny) (B : Book tiny) (V : Vault tiny) (P : Book tiny → Prop) : Prop := Reaches H key (fun B _ => P B) (after r l B) V
theorem Leads.played (h : Leads r H key l {} {} P) : ∃ e ∈ played r H key l, P e.1.2 := by
  have e : after r l {} = Prod.snd <$> aroundBy r ∅ ∅ 2 (script l {}) := by
    unfold aroundBy
    generalize ({} : Book tiny) = B
    clear h
    induction l generalizing B with
    | nil => rfl
    | cons x l ih => simp only [after, script, serve_seq, serve_call, ih, map_bind, bind_map_left]
  obtain ⟨u, m, z⟩ := h
  rw [e] at m
  obtain ⟨y, m, rfl⟩ := mem_lawWith_map.1 m
  exact ⟨y, by rwa [Controls.played, fixed_serve], z⟩
theorem on_act {y : Call tiny} (k : B.key = some key.pub) (e : x B = y)
    (h : Reaches H key (fun o V' => Leads r H key l o.2 V' P) (actBy r ∅ ∅ 2 B (letsBy r ∅ B y) key.pub y) V) : Leads r H key (x :: l) B V P := by
  subst e; refine reaches_bind ?_; simp only [stepBy, k]; exact h
theorem on_pure {y : Call tiny} {o} (k : B.key = some key.pub) (e : x B = y) (a : actBy r ∅ ∅ 2 B (letsBy r ∅ B y) key.pub y = pure o)
    (h : Leads r H key l o.2 V P) : Leads r H key (x :: l) B V P := on_act k e (a ▸ reaches_pure h)

/-- The name of group or wire g, and the request with the salt s. -/
abbrev nm (g : ℕ) : Name := nameOf 0 g 0
def req (s : ℕ) : tiny.Req := ⟨univ, fun _ => s, univ, 1, 0, 0, univ, univ, univ⟩
def shape : Shape tiny := ⟨univ, 1, 2⟩
theorem all_attempts (s) : (req s).allAttempts = {nm 0, nm 1} := by ext; simp [req, Request.allAttempts, eq_comm]
theorem all_kits (s) : (req s).allKits = {nm 0, nm 1} := by ext; simp [req, Request.allKits, eq_comm]
theorem nm_ne : nm 0 ≠ nm 1 := by decide
theorem req_inj {s s'} : req s = req s' ↔ s = s' := ⟨fun e => congrArg (·.salt 0) e, congrArg _⟩
theorem pairs (s) {g o : ℕ} (a : g < 2) (b : o < 2) : (req s).Pairs (nm g) (nm o) := ⟨(⟨g, a⟩, ⟨o, b⟩), mem_univ _, 0, Nat.one_pos, rfl, rfl⟩
/-- What stays once the batches are held. Both kits pass at each number. -/
structure Base (key : Key) (B : Book tiny) (V : Vault tiny) : Prop where
  (key : B.key = some key.pub) (batches : ∀ k, B.batches k 0 = some shape) (barred : B.barred = fun _ => none) (took : B.took = 0) (begun : B.begun ⊆ {nm 0, nm 1})
  sure : ∀ g < 2, (V.kits (nm g)).coin.2 = 123
/-- The key, four items, two batches and two passes. -/
def making : Steps tiny := [fun _ => .key, fun _ => .nonce (nm 0), fun _ => .nonce (nm 1), fun _ => .kit (nm 0), fun _ => .kit (nm 1),
  fun _ => .batch .attempts 0 shape, fun _ => .batch .kits 0 shape, fun _ => .hold 0 .attempts 0, fun _ => .hold 0 .kits 0]
/-- A hand-off, both Commits, a salt and Take. -/
def handing (s : ℕ) : Steps tiny := [fun _ => .hand 0 (req s), fun _ => .commit (req s) (nm 0) ⟨0, 0, 0, 0, 0, 0⟩, fun _ => .commit (req s) (nm 1) ⟨0, 0, 0, 0, 0, 0⟩,
  fun _ => .draw 0 2, fun _ => .take 0 (req s) 0]
theorem on_making (hk : KeyTest key.2) (h : ∀ B V, Base key B V → (∀ s, bundles (req s) ⊆ B.stock 0) → B.salts = 0 → B.committed = ∅ → B.mark 0 = (fun _ => .spent) →
    B.coins 0 = ∅ → B.called 0 = ∅ → B.records = (fun _ => none) → Leads r H key l B V P) : Leads r H key (making ++ l) {} {} P := by
  have nonce {B : Book tiny} {V a l} (k : B.key = some key.pub) (new : .attempt a ∉ B.made)
      (h : ∀ V', V'.kits = V.kits → Leads r H key l { B with made := insert (.attempt a) B.made } V' P) : Leads r H key ((fun _ => .nonce a) :: l) B V P := by
    refine on_act k rfl ?_
    simp only [actBy, act, if_neg new]
    obtain ⟨u, m⟩ := (Vault.answer key (.nonce a) V).support_nonempty
    refine reaches_vault m (h _ ?_)
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; rfl
  have kit {B : Book tiny} {V a l} (k : B.key = some key.pub) (new : .kit a ∉ B.made)
      (h : ∀ K : LargeTables.Kit, K.coin.2 = 123 → Leads r H key l { B with made := insert (.kit a) B.made } { V with kits := update V.kits a K } P) :
      Leads r H key ((fun _ => .kit a) :: l) B V P := by
    refine on_act k rfl ?_
    simp only [actBy, act, if_neg new]
    obtain ⟨E, hE, e⟩ := MoulinTables.Witness.top_coin
    refine reaches_vault (r := ((), { V with kits := update V.kits a ⟨0, 0, E⟩ })) ((PMF.mem_support_map_iff ..).2 ⟨_, ?_, rfl⟩) (h _ e)
    simp only [LargeTables.Kit.law, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, rfl⟩
  refine reaches_bind ?_
  simp only [stepBy, Book.step, if_false]
  refine reaches_vault (r := (some key.pub, {})) (by simp only [Vault.answer, if_pos hk]; exact (PMF.mem_support_pure_iff ..).2 rfl) ?_
  refine nonce rfl (by simp) fun V₁ _ => nonce rfl (by simp [nm_ne.symm]) fun V₂ _ => kit rfl (by simp) fun K₀ e₀ => kit rfl (by simp [nm_ne.symm]) fun K₁ e₁ => ?_
  refine on_pure rfl rfl (by simp only [actBy, act, if_true]; rfl) (on_pure rfl rfl (by simp only [actBy, act]; rw [if_pos (by simp)]) ?_)
  refine on_pure rfl rfl (by simp only [actBy, act]; rw [if_pos (by simp [shape, Kind.item]; intro g lt; interval_cases g <;> simp)]) ?_
  refine on_pure rfl rfl (by simp only [actBy, act]; rw [if_pos (by simp [shape, Kind.item]; intro g lt; interval_cases g <;> simp)]) ?_
  refine h _ _ ⟨rfl, fun k => by cases k <;> simp, rfl, rfl, by simp, fun g lt => ?_⟩ (fun s z => ?_) rfl rfl rfl rfl rfl rfl
  · interval_cases g <;> simp [nm_ne, e₀, e₁]
  · rintro (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) <;> simpa [req, shape] using Nat.le_of_lt_succ g.2
theorem on_handing {s} (b : Base key B V) (st : bundles (req s) ⊆ B.stock 0) (sa : B.salts 0 + 1 = s) (new : ∀ a, (req s, a) ∉ B.committed)
    (h : ∀ B' V', Base key B' V' → (¬ On r .once → B'.stock = B.stock) → B'.salts 0 = s → (∀ y a, (y, a) ∈ B'.committed → y = req s ∨ (y, a) ∈ B.committed) →
      B'.Lets ∅ (.take 0 (req s) 0) → B'.mark 0 = (fun y => if (req s).Has y then .free else B.mark 0 y) → B'.coins 0 = B.coins 0 ∪ {n | n.1 = req s ∧ n.2 < 2} →
      B'.called = B.called → B'.records = B.records → Leads r H key l B' V' P) : Leads r H key (handing s ++ l) B V P := by
  have sized : Sized (req s) := ⟨rfl, rfl, rfl⟩
  have commit {B : Book tiny} {V a l} (k : B.key = some key.pub) (c : (∃ h, (h, req s) ∈ B.handed) ∧ a ∈ (req s).allAttempts ∧ (req s, a) ∉ B.committed)
      (h : ∀ V', V'.kits = V.kits → Leads r H key l { B with committed := insert (req s, a) B.committed } V' P) :
      Leads r H key ((fun _ => .commit (req s) a ⟨0, 0, 0, 0, 0, 0⟩) :: l) B V P := by
    refine on_act k rfl ?_
    simp only [actBy, act, if_pos c]
    obtain ⟨u, m⟩ := (Vault.answer key (.commit (req s) a (corrupt ∅ (req s) a) _) V).support_nonempty
    refine reaches_vault m (h _ ?_)
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    rw [(PMF.mem_support_pure_iff ..).1 m]
  have cap : #(B.begun ∪ (req s).allAttempts) ≤ 2 := (card_le_card (union_subset b.begun (all_attempts s).le)).trans card_le_two
  refine on_pure b.key rfl (by
    simp only [actBy]; rw [if_pos ⟨⟨sized, univ_nonempty, univ_nonempty, by simp [req]⟩, ⟨_, b.batches _, rfl, rfl⟩, ⟨_, b.batches _, rfl, rfl⟩, st, cap⟩]) ?_
  refine commit b.key ⟨⟨0, .inl rfl⟩, by simp [all_attempts], new _⟩ fun V₁ e₁ => commit b.key ⟨⟨0, .inl rfl⟩, by simp [all_attempts], by simp [new, nm_ne.symm]⟩
    fun V₂ e₂ => on_pure b.key rfl (by simp only [actBy, act]; rw [if_pos (by simp)]) ?_
  have lets {B' : Book tiny} (a : (0, req s) ∈ B'.handed) (c : (req s, nm 0) ∈ B'.committed ∧ (req s, nm 1) ∈ B'.committed) : B'.Lets ∅ (.take 0 (req s) 0) :=
    ⟨fun i _ => Subsingleton.elim 0 i ▸ a, by simpa [all_attempts] using c⟩
  refine on_pure b.key rfl (by
    simp only [actBy]; rw [if_pos ⟨mem_univ _, sized, fun _ => by simp [sa, req], nofun⟩, if_pos (by exact lets (by simp) (by simp))]) ?_
  refine h _ _ ⟨b.key, b.batches, b.barred, ?_, union_subset b.begun (all_attempts s).le, e₂ ▸ e₁ ▸ b.sure⟩ (fun z => if_neg z) (by simp [setMarks, sa])
    (fun y a z => by simp only [setMarks, Set.mem_insert_iff, Prod.mk.injEq] at z; tauto) (lets (by simp [setMarks]) (by simp [setMarks])) (by simp [setMarks])
    (by simp) rfl rfl
  funext j a; rw [Subsingleton.elim j 0]; simp [b.took]

end LargeFew.Controls
