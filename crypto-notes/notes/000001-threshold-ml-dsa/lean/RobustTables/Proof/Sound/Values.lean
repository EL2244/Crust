import RobustTables.Proof.Sound.Paths

/-! # Progress: code of the holders under fixed functions -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits Valid)
namespace Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed}

/-- The functions that code after the message reads. -/
abbrev Fixed.rear (g : X.Fixed) : (z : (Bytes ⊕ Table X.R) ⊕ X.After) → Two (Two (fun _ => Out) Table.Val) After.Val z := fun z => g (.inl z)
/-- The functions that the code of Frazil on messages reads. -/
abbrev Fixed.wire (g : X.Fixed) : (z : Bytes ⊕ Table X.R) → Two (fun _ => Out) Table.Val z := fun z => g (.inl (.inl z))

@[simp] theorem mem_look {z : Table X.R} {b} : b ∈ (fixed g.wire (look z)).support ↔ b = g.table z := mem_fixed_call
@[simp] theorem mem_asked {z : X.Late} {b} : b ∈ (fixed g.rear (asked z)).support ↔ b = g.late z := mem_fixed_own
@[simp] theorem mem_masksOf {d : X.Dispute} {b} : b ∈ (fixed g.rear (masksOf d)).support ↔ b = g.masks d := mem_fixed_own
@[simp] theorem mem_early {z : X.Early} {b} : b ∈ (fixed g (early z)).support ↔ b = g.early z := mem_fixed_own
@[simp] theorem mem_keysOf {a : Name} {b} : b ∈ (fixed g (keysOf a)).support ↔ b = g.keys a := mem_fixed_own
/-! The same for each kind of call, in the form that `simp` finds. -/
@[simp] theorem mem_coinKeys {n b} : b ∈ (fixed (α := CoinKeys X.R) g.wire (look (.coinKeys n))).support ↔ b = g.table (.coinKeys n) := mem_look
@[simp] theorem mem_kitKeys {n b} : b ∈ (fixed (α := KitKeys X.R) g.wire (look (.kitKeys n))).support ↔ b = g.table (.kitKeys n) := mem_look
@[simp] theorem mem_pads {l b} : b ∈ (fixed (α := Sym2 p.Party → Label.Msg X.R l) g.wire (look (.pads l))).support ↔ b = g.table (.pads l) := mem_look
@[simp] theorem mem_body {v i j k b} : b ∈ (fixed (α := (p.Party → X.R.K) × Vec 5 Fq) g.wire (look (.hash (.body v i j k)))).support ↔ b = g.stream (.body v i j k) := mem_look
@[simp] theorem mem_lock {v i j k b} : b ∈ (fixed (α := Vec 5 Fq) g.wire (look (.hash (.lock v i j k)))).support ↔ b = g.stream (.lock v i j k) := mem_look
@[simp] theorem mem_tag {v i j k b} : b ∈ (fixed (α := Tag) g.rear (asked (.tag v i j k))).support ↔ b = g.tag v i j k := mem_asked
@[simp] theorem mem_lanes {v i s b} : b ∈ (fixed (α := Vec 5 X.F) g.rear (asked (.lanes v i s))).support ↔ b = g.late (.lanes v i s) := mem_asked
@[simp] theorem mem_weights {d b} : b ∈ (fixed (α := X.Weights) g.rear (asked (.weights d))).support ↔ b = g.late (.weights d) := mem_asked
@[simp] theorem mem_known {l b} : b ∈ (fixed (α := Sym2 p.Party → Label.Msg X.R l) g.rear (asked (.known l))).support ↔ b = g.late (.known l) := mem_asked
@[simp] theorem mem_noise {a j η c b} : b ∈ (fixed (α := Pair) g (early (.noise a j η c))).support ↔ b = g.early (.noise a j η c) := mem_early
@[simp] theorem mem_pad {a e k b} : b ∈ (fixed (α := Vec 5 Fq × Vec 6 Fq) g (early (.pad a e k))).support ↔ b = g.early (.pad a e k) := mem_early
@[simp] theorem mem_leaf {a j s m b} : b ∈ (fixed (α := Dig) g (early (.leaf a j s m))).support ↔ b = g.early (.leaf a j s m) := mem_early
@[simp] theorem mem_root {a j l b} : b ∈ (fixed (α := Dig) g (early (.root a j l))).support ↔ b = g.early (.root a j l) := mem_early
@[simp] theorem mem_blend {a K s b} : b ∈ (fixed (α := X.Blend) g (early (.blend a K s))).support ↔ b = g.early (.blend a K s) := mem_early
/-- Code of Frazil on messages, inside code after the message. -/
@[simp] theorem fixed_rear_lift {α : Type} (x : With X.R Bytes (fun _ => Out) α) : fixed g.rear (lift x) = fixed g.wire x := fixed_lift _ _
/-- Code after the message, inside all code. -/
@[simp] theorem fixed_whole_lift {α : Type} (x : X.Rear α) : fixed g (lift (V := Ahead.Val) x) = fixed g.rear x := fixed_lift _ _
@[simp] theorem mem_secretsOf {v : View p} {b} : b ∈ (fixed g.wire (secretsOf (.step v))).support ↔ b = g.secrets v.list := by
  simp only [secretsOf, mem_fixed_bind, mem_fixed_pure, mem_coinKeys, mem_kitKeys, mem_fixed_each, exists_eq_left, ← funext_iff]
  rfl
@[simp] theorem mem_secrets {v : View p} {b} : b ∈ (fixed g.rear (secrets v)).support ↔ b = g.secrets v.list := by
  rw [secrets, fixed_lift]; exact mem_secretsOf
@[simp] theorem mem_padsAt {l : Label p} {b} : b ∈ (fixed g.rear (padsAt C l)).support ↔ b = g.pads C l := by
  simp only [padsAt, mem_fixed_bind, mem_fixed_pure, fixed_rear_lift, mem_pads, mem_known, exists_eq_left]
  rfl
theorem forall₂_eq_map {α β : Type} {f : α → β} {l : List α} {v : List β} : List.Forall₂ (fun a b => b = f a) l v ↔ v = l.map f := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih => simp only [List.forall₂_cons_left_iff, ih, List.map_cons]; exact ⟨fun ⟨_, _, e, e', e''⟩ => by rw [e'', e, e'], fun e => ⟨_, _, rfl, rfl, e⟩⟩
@[simp] theorem mem_pairPads {j : p.Party} {v : View p} {b} : b ∈ (fixed g.rear (pairPads C j v)).support ↔ b = g.pairPads C j v := by
  simp only [pairPads, mem_fixed_map, mem_fixed_mapM, mem_padsAt, exists_eq_left, forall₂_eq_map]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  rw [Fixed.pairPads]
  induction trail v with
  | nil => rfl
  | cons l t ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
@[simp] theorem mem_remake {A : Mat} {a : Name} {j : p.Party} {c : X.Claimed} {b} :
    b ∈ (fixed g (remake early A a j c)).support ↔ b = g.remade A a j c := by
  have e (l : p.Party) (y) : y ∈ (fixed g (if l ∈ (members a).erase j then early (.pad a s(j, l) (c.keys l)) else pure 0)).support ↔
      y = if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0 := by
    split
    exacts [mem_pad, mem_fixed_pure]
  simp only [remake, mem_fixed_bind, mem_fixed_pure, mem_noise, mem_fixed_each, e, exists_eq_left, ← funext_iff]
  rfl
@[simp] theorem mem_truth {F : X.Front} {V : Vault p} {a : Name} {j : p.Party} {b} :
    b ∈ (fixed g (truth C' F V a j)).support ↔ b = g.truth C' F V a j := by
  simp only [truth, mem_fixed_map, mem_keysOf, exists_eq_left]; rfl
@[simp] theorem mem_trueSums {F : X.Front} {V : Vault p} {a : Name} {K : Finset Name} {s : Salt} {j : p.Party} {b} :
    b ∈ (fixed g (trueSums C' F V a K s j)).support ↔
      b = sums C' (F.at' (some (.attempt a))) (F.points a) a (V.nonces a).x (V.nonces a).mask (g.keys a) (g.early (.blend a K s)) j := by
  simp only [trueSums, mem_fixed_bind, mem_fixed_pure, mem_keysOf, mem_blend, exists_eq_left]

variable (C' key g) in
/-- The rows of a statement are zero on the true points of `j`. -/
def True' (s : X.State) (j : p.Party) : X.Fore ⊕ X.Aft → Prop
  | .inl (.sums a K t y) => y = sums C' (s.1.at' (some (.attempt a))) (s.1.points a) a (s.2.2.nonces a).x (s.2.2.nonces a).mask (g.keys a) (g.early (.blend a K t)) j
  | .inl (.keys a y) => y = keyPoints C' (s.1.points a) a (g.keys a) j
  | .inr (.lanes v i c t y) => y = laneSums (g.late (.lanes v i t)) (placesAt C' key s.2.1.desk s.2.2 v i c j)
  | .inr (.row d mine ψ) => rowSum d (g.late (.weights d)) j (terms C' s.2.1.desk (values key s.2.2) (g.secrets d.view.list) d.view d.chals j) mine ψ (g.masks d) = 0
/-- The party has sent the values of the statement. -/
def Sent' (s : X.State) (j : p.Party) : X.Fore ⊕ X.Aft → Prop | .inl c => c ∈ s.1.told j | .inr c => c ∈ s.2.1.told j

/-! ## Moves -/
variable (key g) in
/-- The answers of `H` and of the vault to the book. -/
def Vaults : (x : Bytes ⊕ Ask p) → Vault p → Two (fun _ => Out) Ask.Reply x → Vault p → Prop
  | .inl z, V, r, V' => r = g.hash z ∧ V' = V
  | .inr z, V, r, V' => if Stays z then (r, V') ∈ (Vault.answer key z V).support else r = blank z ∧ V' = V
theorem mem_booked {F : Finset p.Party} {x : Call p} {W : Desk X.R} {V : Vault p} {r} :
    r ∈ (fixed g.wire (booked C Q key F x (W, V))).support ↔ Path (Vaults key g) (Book.step C F Q x W.book) V r.1 r.2 := by
  rw [booked, mem_fixed_serve]
  refine iff_of_eq (congrArg (Path · _ V r.1 r.2) ?_)
  funext y V r V'
  cases y with
  | inl z => simp only [mem_fixed_map, mem_fixed_call, exists_eq_left, Prod.mk.injEq, Vaults]; rfl
  | inr z => simp only [Vaults]; split <;> simp only [mem_fixed_sample, mem_fixed_pure, Prod.mk.injEq]
theorem plays_play {x : X.Move} {s t : X.State} {r} : Plays C C' Q key g (play x) s r t ↔ (r, t) ∈ (fixed g (move C C' Q key x s)).support := path_call
theorem plays_hash {z : Bytes} {s t : X.State} {r} :
    Plays C C' Q key g (call (R := Two (fun _ => Out) (Move.Reply (X := X))) (.inl z)) s r t ↔ r = g.hash z ∧ t = s := by
  refine path_call.trans ?_
  simp only [Moves, host, mem_fixed_map, fixed_lift, mem_fixed_call, exists_eq_left, Prod.mk.injEq]; rfl
/-- A move after the message, but for a pass on an item and a restart, leaves the record of batches alone. -/
theorem plays_late {x : X.Step} (hx : ∀ j y n, x ≠ .call (.hold j y) n) (hx' : ∀ j n, x ≠ .call (.restart j) n) {F : X.Front} {s : X.Held × Vault p}
    {t : X.State} {r : x.Reply} :
    Plays C C' Q key g (play (.late x)) (F, s) r t ↔ t.1 = F ∧ (r, t.2) ∈ (fixed g.rear (step C C' Q key x s)).support := by
  obtain ⟨W, V⟩ := s; obtain ⟨F', W', V'⟩ := t
  have e : move C C' Q key (.late x) (F, W, V) = (fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (step C C' Q key x (W, V)) := by
    cases x with
    | call y n => cases y <;> first | rfl | exact (hx _ _ _ rfl).elim
    | _ => rfl
  have e' : F.note ∅ (.late x) = F := by
    cases x with
    | call y n => cases y <;> first | rfl | exact (hx' _ _ rfl).elim
    | _ => rfl
  rw [plays_play, e, e', mem_fixed_map, fixed_lift]
  exact ⟨fun ⟨⟨_, _, _⟩, h, e⟩ => by cases e; exact ⟨rfl, h⟩, fun ⟨e, h⟩ => ⟨_, h, by cases e; rfl⟩⟩
/-- A call of `Signers` that the desk admits. -/
theorem mem_step_call {x : Call p} {named} {W : X.Held} {V : Vault p} (h : W.desk.Admits x ∧ X.Allows x) {r} :
    r ∈ (fixed g.rear (step C C' Q key (.call x named) (W, V))).support ↔ ∃ a B V', Path (Vaults key g) (Book.step C C' Q x W.desk.book) V (a, B) V' ∧
      let n := W.toCore.note named B x a
      match n.2 with
      | some (j, l, chals) => ∃ u ∈ (fixed g.rear (send C C' (n.1.desk.setting chals) (values key V') j l)).support,
          r = ((a, some (⟨l, u.1⟩, u.2)), { W with toCore := n.1, holds := W.holds ∪ {y | listOf x = some y} }, V')
      | none => r = ((a, none), { W with toCore := n.1, holds := {y ∈ W.holds | x ≠ .restart y.1} }, V') := by
  simp only [step, if_pos h, mem_fixed_bind, fixed_lift, mem_booked]
  constructor
  · rintro ⟨⟨⟨a, B⟩, V'⟩, h1, h2⟩
    refine ⟨a, B, V', h1, ?_⟩
    revert h2; dsimp only; split <;> simp only [mem_fixed_bind, mem_fixed_pure, imp_self, *]
  · rintro ⟨a, B, V', h1, h2⟩
    refine ⟨((a, B), V'), h1, ?_⟩
    revert h2; dsimp only; split <;> simp only [mem_fixed_bind, mem_fixed_pure, imp_self, *]
end Firm
end RobustTables
