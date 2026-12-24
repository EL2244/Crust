import NunatakCores.Entries.Proof.Top
import NunatakCores.Witness.Run
/-! # An honest batch with all entries, in either order -/
noncomputable section
namespace NunatakCores.Entries.Witness
open Classical Finset Function Common Common.KeyOnly NunatakCores.Witness
variable {Q : ℕ} {g : Bytes → Out} {key : Key} {α : Type}

/-- The attempt. -/
abbrev a₀ : Name := NunatakCores.Witness.first
/-- `C⁺ = C` at three of five, and the seen part of the dither is the second signer's four bits. -/
def extra : Extra five := ⟨fun _ => {2, 4}, (fun (d : High) i => ((d i).val : ℤ)) <$> unif High⟩
theorem extra_ok : extra.Ok := ⟨five_ok, by decide, by decide⟩
theorem many_extra : (⟨fun _ => many.C, pure 0⟩ : Extra many).Ok := ⟨many_ok, by decide, by decide⟩
/-- One corrupt holder at three of five, with an honest signer in `C⁺`. -/
theorem inside_ok : (⟨fun _ => {1, 2}, pure 0⟩ : Extra ⟨5, 2, 3, Unit, fun _ => {0, 1, 2}, {2}, fun _ => 0⟩).Ok :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

variable (Q g key) in
/-- Each result of the network meets `Φ` with the last state. -/
def Plays (Φ : α × State row five → Prop) (A : Network row five α) (t : State row five) : Prop :=
  ∀ r ∈ (fixed (V := fun _ => Out) g (A.serve (front Q key extra) t)).support, Φ r
def mv (x : Move row five) : Network row five x.Reply := call (R := Two (fun _ => Out) Move.Reply) (.inr x)
def old (x : Act row five) (h : Stays (.act 0 x) := by trivial) : Network row five (Option x.Shows) := mv (.old (.act 0 x) h)
def new (x : Step row five) : Network row five (Option x.Shows) := mv (.step 0 x)
variable {Φ : α × State row five → Prop} {N : Notes row five} {B : Book row five} {X : Full row five} {U : Name → High}
theorem Plays.step {x : Move row five} {k : x.Reply → Network row five α} {t}
    (h : ∀ o ∈ (fixed (V := fun _ => Out) g (move extra Q key x t)).support, Plays Q g key Φ (k o.1) o.2) : Plays Q g key Φ (mv x >>= k) t :=
  fun r hr => by
    rw [serve_seq, fixed_seq, mv, serve_call] at hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact h b hb r hr
theorem Plays.ret {a : α} {t} (h : Φ (a, t)) : Plays Q g key Φ (pure a) t := fun r hr => by
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
/-- A step that the tests admit. -/
theorem Plays.new {x : Step row five} {k : Option x.Shows → Network row five α} (hk : B.key = some key.pub) (hr : B.requests[0]? = some one)
    (ad : N.Admits Q B 0 one x) (h : ∀ o ∈ (answers extra key.1.2 0 one N x (B, X, U)).support, Plays Q g key Φ (k (some o.1)) (N.note 0 x o.1, o.2)) :
    Plays Q g key Φ (new x >>= k) (N, B, X, U) := Plays.step fun o ho => by
  simp only [move, hk, hr, if_pos ad, fixed_fmap, fixed_draw] at ho
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact h z hz
/-- An act of the book, given as its code. -/
theorem Plays.old {x : Act row five} {st} {k : Option x.Shows → Network row five α} (hk : B.key = some key.pub) (hr : B.requests[0]? = some one)
    {c} (e : B.act Q key.pub.pk 0 one x = c) (h : ∀ o ∈ (fixed (V := fun _ => Out) g (c.serve (deep key) (X, U))).support,
      Plays Q g key Φ (k o.1.1) (N, o.1.2, o.2)) : Plays Q g key Φ (old x st >>= k) (N, B, X, U) := Plays.step fun o ho => by
  simp only [move, Book.step, hk, hr, e, fixed_fmap] at ho
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact h z hz
theorem Plays.quiet {x : Act row five} {st} {k : Option x.Shows → Network row five α} (hk : B.key = some key.pub) (hr : B.requests[0]? = some one)
    {o B'} (e : B.act Q key.pub.pk 0 one x = pure (o, B')) (h : Plays Q g key Φ (k o) (N, B', X, U)) :
    Plays Q g key Φ (Witness.old x st >>= k) (N, B, X, U) :=
  Plays.old hk hr e fun z hz => by rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact h

/-- The values of the corrupt signer 2, which plays honestly: its bits, its masks, and its term with the cells. -/
structure Third where (u : Vec 5 (ZMod 8)) (m : Pair) (d : Vec 6 Fq) (cells : Vec 6 ℕ)
/-- The batch up to the entries of `j` and `j'`. It returns `g` and the cells of both. -/
def entries (z : Third) (j j' : Fin 5) : Network row five (Vec 5 (ZMod 8) × Option (Vec 6 ℕ) × Option (Vec 6 ℕ)) := do
  let k ← mv (.old .key trivial); let _ ← mv (.old (.propose one) trivial)
  let _ ← old (.join 0); let _ ← old (.join 1)
  let γ ← new (.nonce 0 () fun _ => z.u)
  let _ ← old (.block 0 0 ()); let _ ← old (.block 0 1 ()); let _ ← old (.block 0 2 ())
  let _ ← new (.start 0)
  let o ← new (.enter 0 j 0 (γ.getD 0))
  let o' ← new (.enter 0 j' (entry (k.getD 0).1.2 z.u z.m - z.d) (γ.getD 0))
  pure (γ.getD 0, o.bind (·.1), o'.bind (·.1))
/-- The draw of signer 0. -/
def own (X : Full row five) (U : Name → High) : Draw row :=
  ⟨({ X.nonces a₀ with u := X.bits a₀ 0 }, fun b => X.cores (a₀, b)), X.masks a₀ 0, U a₀⟩
/-- The state after both entries: the terms of the signers 0 and 1 meet the sum of step 3. -/
structure Summed (κ : Key) (z : Third) (γ : Vec 5 (ZMod 8)) (d₀ d₁ : Vec 6 Fq) (v : High) (t : State row five) : Prop extends
    Early κ t.2.1 {y | items.Names y} where
  seen : t.1.seen a₀ = some fun i => ((v i).val : ℤ)
  ins : t.1.ins a₀ = five.honest ()
  voids : a₀ ∈ t.1.voids → row.cells d₀ = none ∨ row.cells d₁ = none
  plans : t.2.2.1.plans a₀ = items ∧ t.2.2.1.crews a₀ = {0, 1} ∧ t.2.2.1.bits a₀ 2 = z.u
  masks : Short (t.2.2.1.masks a₀ 0) ∧ Short (t.2.2.1.masks a₀ 1)
  arc : (own t.2.2.1 t.2.2.2).items.1.arc () (t.2.2.1.bits a₀ 1 + z.u) = γ
  sum : (own t.2.2.1 t.2.2.2).term κ.1.2 (Others.R ⟨![t.2.2.1.masks a₀ 1, z.m], ![t.2.2.1.bits a₀ 1, z.u], ![v, 0], ![d₁, z.d]⟩ κ.1.2 γ) = d₀

theorem plays_block (b : row.Slot) {M} {k : Option Unit → Network row five α} (h : Early key B M) (new : Item.block (a₀, b) ∉ M)
    (go : ∀ c B', Early key B' (insert (.block (a₀, b)) M) →
      Plays Q g key Φ (k (some ())) (N, B', { X with cores := update X.cores (a₀, b) c, named := update X.named (a₀, b) () }, U)) :
    Plays Q g key Φ (old (.block 0 b ()) >>= k) (N, B, X, U) := by
  refine Plays.old h.key h.req (if_pos ⟨h.on, one_new.2 (.inr ⟨b, rfl⟩), h.made ▸ new⟩) fun z hz => ?_
  obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
  rw [(PMF.mem_support_pure_iff _ _).1 hc]
  exact go c _ { h with made := congrArg (insert (Item.block (a₀, b))) h.made }
theorem first_terms (A : Mat) (γ) : Entries.first (Γ := five) A one.crew 0 γ = A.app ((8⁻¹ : Fq) • up γ - fun _ => (G : Fq)) ∧
    Entries.first (Γ := five) A one.crew 1 γ = 0 := ⟨if_pos (by decide), if_neg (by decide)⟩

theorem sum_eq (A : Mat) (x : Draw row) (m₁ m₂ : Pair) (u₁ u₂ γ) (v : High) (d₀ d₁ d₂ : Vec 6 Fq)
    (h : d₀ + d₁ = entry A x.items.1.u x.masks + A.app ((8⁻¹ : Fq) • up γ - fun _ => (G : Fq)) + entry A u₁ m₁ + hiddenSum A x +
      (16⁻¹ : Fq) • up v + (entry A u₂ m₂ - d₂)) : x.term A (Others.R ⟨![m₁, m₂], ![u₁, u₂], ![v, 0], ![d₁, d₂]⟩ A γ) = d₀ := by
  have z : up (0 : High) = 0 := funext fun i => by simp [up]
  rw [term_split, eq_sub_of_add_eq h]
  simp only [Others.R, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, entry, z, smul_zero]
  abel
/-- **Both honest signers enter, in either order.** The cells that show are those of terms that meet the sum. -/
theorem entries_end (hQ : 1 ≤ Q) (z : Third) {j j' : Fin 5} (order : j = 0 ∧ j' = 1 ∨ j = 1 ∧ j' = 0) :
    Plays Q g key (fun r => ∃ d d' v, r.1.2 = (row.cells d, row.cells d') ∧
      Summed key z r.1.1 (if j = 0 then d else d') (if j = 0 then d' else d) v r.2) (entries z j j') ({}, {}, {}, 0) := by
  refine Plays.step fun o ho => ?_
  rw [(PMF.mem_support_pure_iff _ _).1 ho]
  refine Plays.step fun o ho => ?_
  rw [(PMF.mem_support_pure_iff _ _).1 ho]
  refine Plays.quiet rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) ?_
  refine Plays.quiet rfl rfl (if_pos ⟨by decide, rfl, fun i i' y a b => (one_names.1 a).1.trans (one_names.1 b).1.symm,
    fun y c => absurd c (one_carries y)⟩) ?_
  generalize hB : Book.setStatus (p := row) (Γ := five) _ 1 0 _ = B
  have h : Early key B ∅ := hB ▸ ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, nofun, id, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Plays.new h.key h.req ⟨h.on, one_new.2 (.inl rfl), h.made ▸ id⟩ fun o ho => ?_
  simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨ξ, -, ω, -, u, hu, rfl⟩ := ho
  have u2 : u 2 = z.u := by
    have := Local.mem_each hu 2
    rw [if_pos (by decide)] at this
    exact (PMF.mem_support_pure_iff _ _).1 this
  refine plays_block 0 (M := {.nonce a₀}) { h with made := by simp [h.made] } (by simp) fun c₀ B h =>
    plays_block 1 h (by simp) fun c₁ B h => plays_block 2 h (by simp) fun c₂ B h => ?_
  have all : insert (Item.block (a₀, 2)) (insert (.block (a₀, 1)) (insert (.block (a₀, 0)) ({.nonce a₀} : Set (Item row)))) =
      {y | items.Names y} := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq, Plan.Names, items, Plan.block]
    exact ⟨by rintro (h | h | h | h); exacts [.inr ⟨_, h⟩, .inr ⟨_, h⟩, .inr ⟨_, h⟩, .inl h],
      by rintro (h | ⟨b, h⟩); exacts [.inr (.inr (.inr h)), by fin_cases b <;> simp [h]]⟩
  rw [all] at h
  have made (y) (hy : one.Names 0 0 y) : y ∈ B.made := h.made ▸ (one_names.1 hy).2
  refine Plays.new h.key h.req ⟨h.on, Nat.one_pos, rfl⟩ fun o ho => ?_
  simp only [answers, extra, bind, pure, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨u', -, _, ⟨v, -, rfl⟩, rfl⟩ := ho
  have hon : five.honest one.crew = {0, 1} := by decide
  refine Plays.new h.key h.req ⟨by simp [Notes.note], by rcases order with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Notes.note, hon],
    by simpa [Notes.note] using hQ, made, fun s => absurd s h.spoiled⟩ fun o ho => ?_
  simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨m, hm, d, -, rfl⟩ := ho
  refine Plays.new h.key h.req ⟨by simp [Notes.note], by rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Notes.note, hon],
    by simpa [Notes.note] using hQ, made, fun s => absurd s h.spoiled⟩ fun o ho => ?_
  simp only [answers, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ho
  obtain ⟨m', hm', d', hd, rfl⟩ := ho
  rw [if_pos (by rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Notes.Last, Notes.note, hon, pair_comm]), PMF.mem_support_pure_iff] at hd
  refine Plays.ret ⟨d, d', v, by simp only [Option.bind_some, Extra.cells], ?_⟩
  have s3 : ∑ l ∈ five.signers one.crew, u l = u 0 + (u 1 + z.u) := by rw [← u2]; exact sum_insert (by decide) |>.trans (by rw [sum_pair (by decide)])
  have mod : modq (fun i => ((v i).val : ℤ)) = up v := funext fun i => by simp [modq, up]
  rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine { h with
      seen := by simp [Notes.note], ins := by simp [Notes.note, show five.honest () = {0, 1} from hon, pair_comm]
      voids := by simp only [Notes.note, Extra.cells]; split_ifs <;> simp_all
      plans := by simp [one_plan, hon, u2], masks := by simp [Stock.key_short hm, Stock.key_short hm', Short]
      arc := by funext i; simp [own, Nonce.arc, s3, add_assoc], sum := ?_ }
    simp only [Notes.note, Notes.sixteenth, update_self, Option.getD_some, mod, first_terms, one_plan, Pi.zero_apply] at hd
    simp only [update_self, if_true, update_of_ne one_ne, if_neg one_ne]
    refine sum_eq _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [hd]
    simp only [own, update_self, update_of_ne (Ne.symm one_ne), hiddenSum, Full.draw, items, Plan.block, Key.pub]
    unfold Draw.xi'
    simp only [a₀, Option.getD_some]
    abel
end NunatakCores.Entries.Witness
