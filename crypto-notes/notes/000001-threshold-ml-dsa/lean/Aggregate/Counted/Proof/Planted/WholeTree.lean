import Aggregate.Counted.Statement.WholeTree
import Aggregate.Counted.Proof.Planted.TwoLayer
import Cost.Statement.Terms
/-! # The tree, from a forger that is a program -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 300
namespace Aggregate.Planted.Joined
open Classical Common Cost Form Digest.Family Forgers Layers Descent
open Aggregate.Iop (Word)
open Aggregate.Iop.Compile (Cls)
open Aggregate.Iop.KeyLists (Lst Addr)
open Aggregate.Iop.Fields (K)
open Cost.Data (code)

/-! ## Lent routines make no more calls than their fees -/
theorem calls_up {Q α : Type} {R : Q → Type} {o : Q → Bool} : ∀ {p : Prog Q R α} {m n}, p.Calls o m → m ≤ n → p.Calls o n
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, e => fun x => calls_up (h x) e
  | .ask _ _, _, _, h, e => ⟨h.1.trans e, fun r => calls_up (h.2 r) (Nat.sub_le_sub_right e _)⟩
theorem coded_calls {Q β : Type} {R : Q → Type} [Data β] [Data Q] [∀ x, Data (R x)] : ∀ {p : Prog Q R β} {n},
    p.Calls (fun _ => true) n → (coded p).Calls (fun _ => true) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, h => fun x => coded_calls (h x)
  | .ask _ _, _, h => ⟨h.1, fun w => by dsimp only; split_ifs; exacts [coded_calls (h.2 _), trivial]⟩
theorem boxed_calls {Q α β : Type} {R : Q → Type} [Data α] [Data β] [Data Q] [∀ x, Data (R x)] {f : α → Prog Q R β} {n}
    (h : ∀ a, (f a).Calls (fun _ => true) n) (v) : (boxed f v).Calls (fun _ => true) n := by
  unfold boxed; split_ifs; exacts [coded_calls (h _), trivial]
theorem closed_calls {α : Type} {n} : ∀ p : Closed α, p.Calls (fun _ => true) n
  | .ret _ => trivial | .draw _ k => fun x => closed_calls (k x) | .ask x _ => x.elim
theorem fair {X : Setting} {κ c s n : ℕ} (h : X.Fits κ c s n) (ρ : Role X) (p : Planted.Prices) (hc : c ≤ p.check) :
    (library ρ p).Fair := fun j v => by
  have one {α β : Type} [Data α] [Data β] (f : α → β) (w n) : (plain f w).Calls (fun _ => true) n :=
    boxed_calls (f := fun a => (pure (f a) : Closed β)) (fun _ => trivial) w
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · trivial
  · exact boxed_calls (f := fun _ : Unit => X.Γ.keygen) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun x : X.Γ.SK × Bytes => X.Γ.sign x.1 x.2) (fun _ => closed_calls _) v
  · exact boxed_calls (f := fun z : _ × _ => check z.1 (tableOf X v.fst.snd) z.2)
      (fun _ => calls_up (h.calls _ _ _) (hc.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))) _
  · exact one (fun y => X.F.asserts (X.said y).1) _ _
  · exact one (fun z => ρ.finish z (tableOf X v.fst.snd) (Planted.logOf X v.snd)) _ _
  · trivial
  · trivial
  · trivial
  · exact one ρ.make _ _
  · exact one (fun y => X.names (X.said y).1) _ _
  · exact one X.addr _ _
  · exact one X.F.hashed _ _
  · trivial

/-! ## The same players and views, for the model's form -/
variable (i : Grown)
abbrev Model := Tree.scheme i.asked i.J i.f i.b
def held (h : i.form.Held) : (Model i).Held := ⟨h.place, h.trapdoor, h.table, h.salt, h.lists⟩
def pair (y : i.form.Candidate) : (Model i).Candidate := ⟨y.sub, y.wit, y.pair⟩
def recast (Z : i.form.Player (Option i.form.Candidate)) : (Model i).Player (Option (Model i).Candidate) :=
  ⟨Z.State, Z.names, fun z k T s => Option.map (pair i) <$> Z.plays z k T s⟩
theorem wins_recast (Z : i.form.Player (Option i.form.Candidate)) (win) :
    (recast i Z).wins win = Z.wins fun h y => win (held i h) (pair i y) := by
  unfold Player.wins
  refine congrArg chance (congrArg (Prog.bind _) (funext fun z => congrArg (Prog.bind _) (funext fun y =>
    congrArg (Prog.bind _) (funext fun s => ?_))))
  refine (congrArg (Prog.bind · _) (Law.serve_bind _ _ _)).trans ((Law.bind_assoc ..).trans (congrArg (Prog.bind _) (funext fun r => ?_)))
  obtain ⟨o, l⟩ := r
  refine congrArg Prog.ret ?_
  cases o <;> simp [held]
theorem enters (hf : i.f.Tested) (lose) (Z : i.form.Player (Option i.form.Candidate)) : inner Z ≤ 1 / 2 ^ 276 +
    Z.wins fun h y => Win (Tree.shape i.f) i.J (out (fixes i) h (Tree.moveOf i.asked i.J i.f i.b lose (pair i y))) := by
  have h := Tree.enters i.asked i.J i.f i.b hf lose (recast i Z)
  rw [Form.inner, wins_recast, wins_recast] at h
  exact h
theorem lawful (hf : i.f.Tested) (lose) (hl : ¬ (Tree.shape i.f).rel lose.2.1) (fair) : (lending i lose fair).Lawful (fixes i) :=
  have L := Tree.lends i.F i.J i.f i.b lose hf hl
  ⟨L.codes, L.fits, L.fair, L.loses, fun j h => L.steps j (held i h)⟩

/-! ## The written move -/
theorem weights (y : (treeSetting i).Y) : ∀ e ∈ Tree.Sub.list ((treeSetting i).said y).1, e.2 < 2 ^ 64 := by
  change ∀ e ∈ (if Expands i.v 16384 y.1 then y.1 else []), _
  split_ifs with h
  exacts [fun e he => (h.2.1 e he).2, nofun]
theorem written_wins {lose} (hl : ¬ (Tree.shape i.f).rel lose.2.1) (h : (treeSetting i).F.Held) (y) (w : ℕ → K) (hw : Ends w) (e : Bytes × Bytes)
    (win : Win (Tree.shape i.f) i.J (out (fixes i) h (Tree.moveOf i.asked i.J i.f i.b lose ⟨((treeSetting i).said y).1, w, e⟩))) :
    Win (Tree.shape i.f) i.J (out (fixes i) h ((written i y w e).move i.f lose)) := by
  have weights := weights i y
  unfold written
  generalize ((treeSetting i).said y).1 = o at *
  change Tree.Sub at o
  have table : Tree.tableOf (wordsOfTable w) = w := undo hw
  have mv : Tree.moveOf i.asked i.J i.f i.b lose ⟨o, w, e⟩ = ((Tree.outerOf i.f o w).bind fun n =>
      (Tree.child i.f o w ((Tree.keys o.list).idxOf e.1)).map fun k => (o, n, k)).getD lose :=
    congrArg (fun d : BEq Bytes => ((Tree.outerOf i.f o w).bind fun n =>
      (Tree.child i.f o w (@List.idxOf _ d e.1 (Tree.keys o.list))).map fun k => ((o, n, k) : Tree.Play i.f)).getD lose)
      (@lawful_beq_subsingleton Bytes (@instBEqOfDecidableEq _ fun _ _ => propDecidable _) _ _ _)
  rw [mv] at win
  cases top : Tree.outerOf i.f o w with
  | none => rw [top] at win; exact absurd win.1 hl
  | some n =>
    cases found : Tree.child i.f o w ((Tree.keys o.list).idxOf e.1) with
    | none => rw [top, found] at win; exact absurd win.1 hl
    | some k =>
      rw [top, found] at win
      change Win (Tree.shape i.f) i.J (out (fixes i) h ((o, n, k) : Tree.Play i.f)) at win
      have mem : k ∈ (Tree.shape i.f).kids n := win.2.2.2.1
      have few : ((Tree.shape i.f).kids n).length ≤ 8 := by
        have pass := win.1
        cases n with
        | wrap _ _ _ => exact (by decide : 1 ≤ 8)
        | join _ _ _ _ => exact (by decide : 4 ≤ 8)
        | outer _ _ _ ys =>
          have : ys.length ≤ 4 := pass.2.2.2.1
          show (ys.flatMap Parts.both).length ≤ 8
          simp only [List.length_flatMap, Parts.both, List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
            smul_eq_mul]
          omega
      have hi : ((Tree.shape i.f).kids n).findIdx (· = k) < ((Tree.shape i.f).kids n).length :=
        List.findIdx_lt_length_of_exists ⟨k, mem, by simp⟩
      have got : ((Tree.shape i.f).kids n)[((Tree.shape i.f).kids n).findIdx (· = k)] = k :=
        of_decide_eq_true (List.findIdx_getElem (w := hi))
      dsimp only
      rw [top, found]
      change Win _ _ (out _ _ (Tree.Said.move i.f lose ((o.list, o.salt, o.msg), .inl o.seen.cls, wordsOfTable w,
        .ofNat 8 (((Tree.shape i.f).kids n).findIdx (· = k)))))
      generalize ((Tree.shape i.f).kids n).findIdx (· = k) = j at hi got ⊢
      have node : Tree.outerOf i.f (Tree.Said.sub ((o.list, o.salt, o.msg), .inl o.seen.cls, wordsOfTable w, .ofNat 8 j) [o.seen.cls]) w =
        some n := top
      have valid : (fixes i h o).valid := win.2.1.1
      have small : Tree.Said.Small ((o.list, o.salt, o.msg), .inl o.seen.cls, wordsOfTable w, .ofNat 8 j) := ⟨valid.2.1.1, fun e he =>
        ⟨(valid.2.1.2.2 _ (List.mem_map_of_mem he)).1, weights e he⟩, valid.2.2.1, by simp [wordsOfTable]⟩
      simp only [Tree.Said.move, Sum.elim_inl, table, node, small, if_true, Fin.val_ofNat,
        Nat.mod_eq_of_lt (hi.trans_le few)]
      erw [List.getD_eq_getElem _ _ hi, got]
      exact win
theorem mover_fits : (mover (X := treeSetting i) (written i) (([], 0, []), .inr false, [], 0)).Fits (2 ^ 20) (2 ^ 29) := by
  refine ⟨⟨short_le (α := Unit) (a := 1) (fun _ => le_rfl) (by decide +kernel), short_le (α := Unit) (a := 1) (fun _ => le_rfl)
    (by decide +kernel), (tree_fits i).short.2.2.1⟩, Inj.out (α := Tree.Said), fun ⟨⟨l, σ, sh, m, by'⟩, e, s₀, k⟩ T log => ?_⟩
  have one (l' : Lst) (σ' : Fin 56 → Fin 256) (m' : Bytes) (c : Cls ⊕ Bool) (ws : List Word) (j : Fin 8) :
      (code (((l', σ', m'), c, ws, j) : Tree.Said)).size ≤ (code l').size + (code m').size + (code ws).size + 500 := by
    have h1 := size_string σ'
    have h2 := size_fin (k := 3) le_rfl j
    have h3 : (code c).size ≤ 12 := by
      rcases c with c | c
      · have := size_fin (k := 8) le_rfl c; change 1 + (code c).size + 1 ≤ _; omega
      · have := size_bool c; change 2 + (code c).size + 1 ≤ _; omega
    change (code l').size + ((code σ').size + (code m').size + 1) + 1 + ((code c).size + ((code ws).size + (code j).size + 1) + 1) + 1 ≤ _
    omega
  cases e with
  | none =>
    refine (one [] 0 [] _ [] 0).trans ?_
    have : (code ([] : Bytes)).size = 2 := size_bytes _
    change 1 + _ + 1 + 500 ≤ _; omega
  | some e =>
    refine (one _ σ m _ _ _).trans ?_
    have h1 := (kept_le (Expands i.v 16384 l) l).1
    have h2 := size_table (witness (treeSetting i) (l, σ, sh, m, by') s₀ T log)
    have whole : (code l).size + (code m).size ≤ (code (l, σ, sh, m, by')).size := by simp only [size_pair]; omega
    change (code (if Expands i.v 16384 l then l else [])).size + _ +
      (code (wordsOfTable (witness (treeSetting i) (l, σ, sh, m, by') s₀ T log))).size + _ ≤ (code (l, σ, sh, m, by')).size + _ + _
    omega

theorem plain_good (h : i.Plain) : i.Good := by
  have m := (tree_model { i with e := i.check.extract } rfl).1
  unfold Grown.Good Follows
  rw [h.1]
  refine ⟨fun R D x π c => if_neg c, fun R D x π j hj => ?_⟩
  dsimp only
  split_ifs
  exacts [rfl, m.2 R D x π j hj]
theorem lent_fair : (lent i).Fair := fair (tree_fits i) _ _ (show 1703 ≤ 2 ^ 74 by decide)
theorem whole_of (hF : Forger) (hT : Tester) (hW : Programmed) : WholeCounted := fun U => by
  choose M m₁ m₂ using hF U
  choose T t₁ t₂ using fun u => hT U u 1
  choose N Z z₁ z₂ using hW U
  refine ⟨M, T, Z, N, fun u => ⟨by have := m₁ u; omega, by have := t₁ u; rw [Nat.size_one] at this; omega, by have := z₁ u; omega⟩,
    fun i lose hp hf hl => ⟨lent_fair i, plain_good i hp, lawful i hf lose hl _, fun p a y g x => ?_⟩⟩
  intro X B test cost aim uf lwe P won within hB
  have hi := plain_good i hp
  have a₁ (u) := m₂ u X _ _ _ _ _ (tree_fits i) (tree_forges i) p x B hB
  have a₂ (u r) := t₂ u X treeRing Tree.source.write _ r _ _ _ _ _ rfl (tree_fits i) (tree_tests i r) p x B hB
  refine ⟨fun u => ⟨a₁ u, a₂ u⟩, (tree_bound i hi U x.n _ (Layers.reader_hashes B fun j => (hB j).2.2.1)).trans
    (add_le_add_right (Finset.sum_le_sum fun u _ => add_le_add (le_of_eq (congrArg₂ _
      (Finset.sum_congr rfl fun r _ => (a₂ u r).2.symm) (a₁ u).2.symm)) ?_) _), fun grow εF εK adv u h =>
    (Costed.Proof.le_value (lending i lose (lent_fair i)) (fixes i) (P := P u) le_rfl).trans (Costed.descends (lending i lose (lent_fair i)) (fixes i) (lawful i hf lose hl _) grow εF εK adv i.J _ h)⟩
  refine (enters i hf lose _).trans (add_le_add_right ?_ _)
  exact z₂ u X _ _ (lending i lose (lent_fair i)) (fixes i) (written i) _ moverPrices _ _ _ _ _ a y g x i.J _ (tree_fits i) (mover_fits i) rfl rfl rfl within hB
    fun h y s T log e win => written_wins i hl h y _ (keyed_ends hi.2 _ _) e win
theorem mover_steps : MoverSteps := fun U hU x ho => by
  have s : U.size ≤ 15 := Nat.size_le.2 (by omega)
  obtain ⟨q, k, r, n, t, o, g, m⟩ := x
  have a : U * U.size ≤ 16384 * 15 := Nat.mul_le_mul hU s
  have b : q * U.size ≤ q * 15 := Nat.mul_le_mul_left _ s
  have d : o * o ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul ho ho
  have e : Nat.size 16385 = 15 := by decide
  simp only [moverSteps, Planted.steps, moverPrices, layerPrices, Forgers.prices, e] at ho ⊢
  generalize U.size = z at *
  ring_nf at a b d ⊢; omega
end Aggregate.Planted.Joined
