import MoulinTables.Witness.Engine.Uneven

/-! # Control: a key of pages that is already in use

On four holders, the answer of `F` under a seed is the key of one page, and this page holds the values. So programs read exactly uniform values. The environment admits a
set-up, has a salt drawn and hashes a request. It reads the page under a fixed key, asks `F` under a seed that it named, and reads the same page again. In the ideal
world the two answers agree. Behind the layer the new key may be the fixed one, and then the page may change. -/
noncomputable section
namespace MoulinTables.Opened.Witness.Collide
open Finset Function Classical Common Common.Prog SeedEngine SeedEngine.Setting SeedEngine.Specified
open SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Proof
open SeedEngine.Witness (Small.G)
open GyreHelped.Links (Key Digest)
open Uneven (named clerk_fix none' X I U known x₀ draws names)
open scoped ENNReal

/-! ## Results under promised answers -/
section Promised
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- Each result meets `E` on the paths whose answers meet `o`. -/
def Kept (o : (x : Q) → R x → Prop) (E : α → Prop) : Prog Q R α → Prop
  | .ret a => E a
  | .draw _ k => ∀ b, Kept o E (k b)
  | .ask x k => ∀ r, o x r → Kept o E (k r)
variable {o : (x : Q) → R x → Prop} {o' : (x : Q') → R' x → Prop} {E : α → Prop} {E' : β → Prop}
theorem Kept.any (x : Prog Q R α) (h : ∀ a, E a) : Kept o E x := by
  induction x with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact fun r _ => ih r
theorem Kept.seq {x : Prog Q R α} {f : α → Prog Q R β} (h : Kept o E x) (h' : ∀ a, E a → Kept o E' (f a)) : Kept o E' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r z => ih r (h r z)
theorem Kept.served {x : Prog Q R α} (h : Kept o E x) (k : (c : Q) → σ → Prog Q' R' (R c × σ)) (hk : ∀ c s, Kept o' (fun r => o c r.1) (k c s)) (s : σ) :
    Kept o' E (Prod.fst <$> x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask c f ih => exact (_root_.map_bind (m := Prog Q' R') ..).symm ▸ (hk c s).seq fun r z => ih r.1 (h r.1 z) r.2
theorem Kept.leaves {x : Prog Q R α} (h : Kept (fun _ _ => True) E x) : Leaves E x := by
  induction x with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun r => ih r (h r trivial)
end Promised
section Ideal
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {P : Setup.Setting} {B : Type} {RB : B → Type} (τ : Y.Book)
/-- Pages are those of `τ`. -/
def page : (z : Y.Raw) → Y.Ans z → Prop | .inr (.page κ p), r => r = τ (κ, p) | _, _ => True
def atTop : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Setup.Setting.Look.Ans) Top.Ans c → Prop | .inr (.hash z), r => page τ z r | _, _ => True
def atDown : (c : (B ⊕ P.Look) ⊕ Down S P) → Two (Two RB Setup.Setting.Look.Ans) Down.Ans c → Prop | .inr (.hash z), r => page τ z r | _, _ => True
def atAct : (c : S.Act) → c.Ans → Prop | .hash z, r => page τ z r | _, _ => True
def atBoth : (c : S.Act ⊕ P.Draw) → Two Streaming.Act.Ans (Setup.Setting.Draw.Ans P) c → Prop | .inl c, r => atAct τ c r | _, _ => True
theorem goal_kept {T : Setup.Setting.Serves G S.short P} {X I F opens} {Z : P.Simulator B RB} {C M} {J : Joint S P B RB Prop}
    (h : ∀ τ, Kept (atTop τ) id J) : goal T X I F opens Z C M J = 1 := by
  have b (τ) : Kept (atAct τ) id (beneath T F opens Z J) := fun _ => by
    refine Kept.served (o := atBoth τ) (Kept.served (o := atDown τ) ((h τ).served _ ?_ _) _ ?_ _) _ ?_ _
    · rintro (c | c) s
      · exact .any _ fun _ => trivial
      · cases c
        case hash z => exact fun _ y => y
        all_goals exact .any _ fun _ => trivial
    · rintro (c | c) s
      · exact .any _ fun _ => trivial
      · cases c
        case hash z => exact fun _ y => y
        all_goals exact .any _ fun _ => trivial
    · rintro (c | c) s
      exacts [fun _ y => y, .any _ fun _ => trivial]
  rw [goal, Net.apply_true fun a ha => ?_, ENNReal.toReal_one]
  simp only [Specified.ideal, Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ha
  obtain ⟨τ, -, g, -, u, -, r, hr, rfl⟩ := ha
  refine lawWith_leaves (Uneven.leaves_served (Kept.leaves ((b τ).served _ (fun c s => ?_) _)) _ _) u r hr
  cases c
  case hash z =>
    rcases z with x | z
    · exact .any _ fun _ => trivial
    · cases z
      case page κ p => exact rfl
      all_goals exact .any _ fun _ => trivial
  all_goals exact .any _ fun _ => trivial
theorem overF_one : overF S P (fun _ => 1) = 1 := by
  simp only [overF, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
end Ideal

/-! ## The build -/
@[reducible] def Y : Hashing Small.G := { Page := Seeded Small.G, No := Unit, first := none', join := .ofUnique _ _, Fresh := Unit, Beside := Unit }
/-- One page under one key for a seed. All other values are the answers of `F`. -/
@[reducible] def reachAt : Small.G.Use ⊕ Empty → Reach Unit
  | .inl (.seed ..) => ⟨1, fun _ => 1, fun _ => ⟨fun _ => (), fun _ _ _ => Subsingleton.elim ..⟩⟩
  | _ => none'
@[reducible, inherit_doc reachAt] def PlainAt : Small.G.Use ⊕ Empty → Type
  | .inl (.seed ..) => Unit
  | .inl u => Use.Ans Small.G u
  | .inr x => x.elim
/-- The reading is one to one. -/
def reading : (u : Small.G.Use) → (reachAt (.inl u)).Pages Y.Page × PlainAt (.inl u) ≃ Use.Ans Small.G u
  | .seed .. => (Equiv.prodUnique _ _).trans ((Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _))
  | .join .. | .pad .. | .verdict .. | .cover .. => @Equiv.uniqueProd _ (none'.Pages Y.Page) (Pi.uniqueOfIsEmpty (α := Fin 0) _)
@[reducible] def S : Streaming Y where
  Key := Key
  Other := Empty
  reach := reachAt
  Plain := PlainAt
  plain | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) => inferInstance | .inr x => x.elim
  plain' | .inl (.seed ..) | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) => inferInstance | .inr x => x.elim
  read _ u := reading u
  seeds | .seed n U, _ => ⟨n, U, rfl⟩ | .join .., h | .pad .., h | .verdict .., h | .cover .., h => absurd rfl h
@[reducible] def P : Setup.Setting := under Small.G S.short (0 : Fin 4) Key (fun _ => 0) (fun _ => 0) fun _ => 0
def T : Setup.Setting.Serves Small.G S.short P := serves (.refl _)
def t₀ : P.Streams := fun _ _ y => Classical.choice (P.out' y)
/-- The three honest holders start and join one name, and holder 1 stores zero keys. -/
def enter : List (Direct P) :=
  [.inl ((1 : Fin 4), (1 : Fin 4), ()), .inl ((2 : Fin 4), (2 : Fin 4), ()), .inl ((3 : Fin 4), (3 : Fin 4), ()),
    .inr (.join (1 : Fin 4) 0), .inr (.join (2 : Fin 4) 0), .inr (.join (3 : Fin 4) 0), .inr (.store (1 : Fin 4) 0 t₀)]
theorem entered : (enter.foldl (fun s c => Promise.next (direct c) s) (Specified.blank P)).kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ P.corrupt := notMem_singleton.2 h
  simp only [enter, List.foldl, Specified.blank]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := P) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := P) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := P) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp)]
  · refine kept_store (by simp) (by simp) rfl fun j _ h => ⟨j, ?_⟩
    have : j ≠ 0 := notMem_singleton.1 h
    fin_cases j <;> simp at this ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

abbrev Out' := Outer S P (Direct P)
def put (c : Out') : Caller S P (Direct P) (fun _ => Unit) (c.Ans fun _ => Unit) := call (R := Outer.Ans fun _ => Unit) c
/-- The label of the seed under a name, and the page under the fixed key. -/
abbrev at' (rid : Small.G.Dg) : P.Dg × S.short.Key × S.short.Label := (0, (0 : Key), .inl (.seed rid U))
@[inherit_doc at'] abbrev leaf : Out' := .inl (.inr (.hash (.inr (.page default ()))))
/-- The calls after the set-up. -/
def last : Caller S P (Direct P) (fun _ => Unit) Prop := do
  let _ ← put (.inl (.inr (.admit (1 : Fin 4) (1 : Fin 4))))
  let _ ← put (.inl (.inr (.draw (1 : Fin 4) fun _ => ())))
  let rid : Small.G.Dg ← put (.inl (.inr (.hash (.inl x₀))))
  let a : Y.Page ← put leaf
  let _ ← put (.inr (at' rid))
  (fun b : Y.Page => a = b) <$> put leaf
/-- The environment. -/
def A : List (Direct P) → Caller S P (Direct P) (fun _ => Unit) Prop
  | [] => last
  | c :: l => put (.inl (.inl (.inl c))) >>= fun _ => A l
theorem kept_A (F : P.Dg → S.short.Fn) (τ : Y.Book) (l) : Kept (atTop τ) id ((A l).at F) := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ a ha b hb => Eq.trans ha (Eq.symm hb)
  | cons c l ih => exact fun _ _ => ih
theorem goal_one : overF S P (fun F => goal T X I F Sum.getLeft? (passes P) {Small.G.plus} SeedEngine.Witness.Small.matching ((A enter).at F)) = 1 := by
  simp only [goal_kept fun τ => kept_A _ τ enter]
  exact overF_one

/-! ## The late world -/
variable (F : P.Dg → S.short.Fn) (g : S.long.Streams)
abbrev H := host T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) F g
theorem host_told (c : Direct P) (t f e n) : H F g (.inl (.inl (.inl c))) ((t, ((), f), e), n) = pure ((), (t, ((), Promise.next (direct c) f), e), n) := by
  rcases c with c | _ | _ <;> rfl
theorem serve_A (l : List (Direct P)) (t f e n) : (A l).serve (H F g) ((t, ((), f), e), n) =
    last.serve (H F g) ((t, ((), l.foldl (fun s c => Promise.next (direct c) s) f), e), n) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => rw [A, serve_seq, put, serve_call, host_told, pure_bind]; exact ih _
abbrev Low := Prog (Opened.Late Small.G ⊕ Own Y P) (Two Late.Ans Own.Ans)
def own : Low (P.S → P.K) := call (R := Two Late.Ans Own.Ans) (.inr (.inl (.inl (0 : P.Dg))))
def up (c : Opened.Late Small.G) : Low c.Ans := call (R := Two Late.Ans Own.Ans) (.inl c)
theorem seed_zero (hid) : seeds (S := S) T 0 hid U = 0 := by
  rw [seeds, if_neg fun h => h (0 : Fin 4) (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))) (mem_singleton_self _)]; rfl
theorem host_admit {f : P.Func} (k : f.kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀)) (d s n) : ∃ e : (P.S → P.K) → Small.G.Sim × Option S.short.Named,
    H F g (.inl (.inr (.admit (1 : Fin 4) (1 : Fin 4)))) ((⟨none, fun _ => none, fun _ => False⟩, ((), f), (d, s), none), n) =
      (own >>= fun _ => own >>= fun hid => up (.inr none) >>= fun _ =>
      pure ((), (⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩, ((), f), (d, (e hid).1), (e hid).2),
        { n with keys := some (0, seeds T 0 hid) })) := by
  have nm : f.named 0 = some (0, t₀) := (Promise.kept_iff.1 k).2.2.1
  have a (e) : clerk T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) F g (.inl (.inr (.result (1 : Fin 4)))) (((), f), e) =
      .ask (.inr (.inl (.inl (0 : P.Dg)))) fun hid => .ret (some (Promise.made ⟨(1 : Fin 4), (), 0⟩ 0 hid), ((), f), e) := by
    simp only [clerk, Setup.Setting.front, Prog.serve, Setup.Setting.step, k]; rfl
  have c : (1 : Fin 4) = T.same (1 : Fin 4) ∧ T.fits () ∧ (none = some (0 : P.Dg) ∨ True ∧ ¬ False) := ⟨rfl, trivial, .inr ⟨trivial, id⟩⟩
  refine ⟨named T F g 0 (0, t₀) s, ?_⟩
  simp only [H, host, counter, Specified.gate, Setup.Setting.gate]
  rw [show ∀ (x) (f : _ → Between S P (Direct P) (fun _ => Unit) (Unit × _)), (Prog.ask x .ret >>= f) = .ask x f from fun _ _ => rfl]
  simp only [Prog.serve, a, Prog.bind, Promise.made, if_pos c]
  simp only [serve_map, Prog.serve, clerk_fix nm]
  rfl
theorem host_draw (t : Setup.Setting.Gate Small.G P) (ht : (t.runs (1 : Fin 4)).isSome) (z d s e n) : ∃ d' : Option Small.G.Dg → Small.G.Desk,
    H F g (.inl (.inr (.draw (1 : Fin 4) fun _ => ()))) ((t, z, (d, s), e), n) = (up (.inl (.inl (.draw (1 : Fin 4)))) >>= fun a : Option Small.G.Dg =>
      pure (a, (t, z, (d' a, s), e), { n with salted := n.salted ∨ a.isSome })) := by
  refine ⟨fun a => if a.isSome then { d with count := update d.count (1 : Fin 4) (d.count (1 : Fin 4) + 1) } else d, ?_⟩
  simp only [H, host, counter, Specified.gate, if_pos ht]
  rfl
theorem host_name (c n) : H F g (.inl (.inr (.hash (.inl x₀)))) (c, n) = (up (.inl (.inr (.hash (.name x₀)))) >>= fun rid : Small.G.Dg =>
    pure (rid, c, { n with noted := update n.noted rid (some SeedEngine.Witness.Small.inputProgram) })) := rfl
theorem host_leaf (c n) : H F g leaf (c, n) = (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((n.leaf (default, ()) : Prog (Opened.Late Small.G) Late.Ans _).via (fun l => call (R := Two Late.Ans Own.Ans) (.inl l)) >>= fun r => pure ((r.1, c), r.2)) := rfl
theorem host_new (c) {n : Notes S P} (h : n.book (default, ()) = none) :
    ∃ B : Y.Page → Small.G.Dg × Y.No → Option Y.Page, H F g leaf (c, n) = (fun a : Y.Page => (a, c, { n with book := B a })) <$> sample (unif Y.Page) :=
  ⟨fun a => @update _ _ (Classical.decEq _) n.book (default, ()) (some a), by rw [host_leaf, Notes.leaf, Keyed.fetch, h]; rfl⟩
theorem host_old (c) {n : Notes S P} {a} (h : n.book (default, ()) = some a) : H F g leaf (c, n) = pure (a, c, n) := by
  rw [host_leaf, Notes.leaf, Keyed.fetch, h]; rfl
/-- The new key may be the fixed one. Then the page holds the value that the look shows. -/
theorem host_seed (rid c) {n : Notes S P} (a : n.salted) (b : n.noted rid = some SeedEngine.Witness.Small.inputProgram) (o : n.Open (0, 0, rid, U)) :
    ∃ k : (Small.G.Sets → Small.G.Stream) → Low _, H F g (.inr (at' rid)) (c, n) = (up (.inr (some rid)) >>= k) ∧
      ∀ v σ h (s : σ), ∃ r ∈ (lawWith h (k v) s).support, r.2 = s ∧ ∃ w : Y.Page, r.1.2.2.book (default, ()) = some w ∧ w.1 = v U := by
  let z (v : Small.G.Stream) : Prog (Opened.Late Small.G) Late.Ans _ := n.lay (0, 0, rid, U) v >>= fun n => n.cell (0, 0, rid, U)
  refine ⟨fun v => (fun r => (r.1, c, r.2)) <$> (z (v U)).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l), ?_, fun v σ h s => ?_⟩
  · simp only [H, host, counter, serve_map, ask, serve_call, binder, if_pos (show n.salted ∧ (n.noted rid).isSome ∧ _ from ⟨a, by rw [b]; rfl, o⟩)]
    exact congrArg (Prog.ask _) (funext fun v => Functor.map_map (f := Low) _ _ ((z (v U)).via fun l => call (R := Two Late.Ans Own.Ans) (.inl l)))
  · let E (w : S.long.Ans (at' rid).2.2) : Prop := (S.read SeedEngine.Witness.Small.inputProgram (.seed rid U) w).1 = v U
    obtain ⟨w, hw⟩ := (Common.given (unif (S.long.Ans (at' rid).2.2)) E).support_nonempty
    let w₀ : S.long.Ans (at' rid).2.2 := (fun _ _ => (v U, (w.1 (0 : Fin 1) (0 : Fin 1)).2), ())
    have good : E w := given_passes (event_ne_zero_iff.2 ⟨w₀, by exact rfl, by exact PMF.mem_support_uniformOfFintype _⟩) hw
    simp only [mem_lawWith_map, lawWith_via, z, Notes.lay, b, if_pos o, Notes.cell, Keyed.fetch, update_self, LawfulMonad.bind_assoc, pure_bind, map_pure]
    refine ⟨_, ⟨_, mem_lawWith_seq.2 ⟨(fun _ => default, s), mem_lawWith_sample.2 ⟨PMF.mem_support_uniformOfFintype _, rfl⟩,
      mem_lawWith_seq.2 ⟨(w, s), mem_lawWith_sample.2 ⟨hw, rfl⟩, mem_lawWith_pure.2 rfl⟩⟩, rfl⟩, rfl, w.1 (0 : Fin 1) (0 : Fin 1), ?_, good⟩
    have ex : ∃ x : Σ k, Fin ((S.reach (.inl (.seed rid U))).count k), ((default : Small.G.Dg), ()) = (default, (S.reach (.inl (.seed rid U))).number x.1 x.2) :=
      ⟨⟨(0 : Fin 1), (0 : Fin 1)⟩, rfl⟩
    refine (dif_pos ex).trans (congrArg some ?_)
    generalize ex.choose = x
    obtain ⟨i, j⟩ := x
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    rfl
theorem lt_one {α : Type} {p : PMF α} {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) {a} (ha : a ∈ p.support) (hf : f a < 1) : mean p f < 1 := by
  have le (x) : p x * f x ≤ p x := mul_le_of_le_one_right' (h x)
  refine lt_of_lt_of_eq (ENNReal.tsum_lt_tsum (i := a) (mean_ne_top p h) le ?_) p.tsum_coe
  exact lt_of_lt_of_eq (ENNReal.mul_lt_mul_right ha (p.apply_ne_top a) hf) (mul_one _)
section Late
variable (k : Small.G.Dg → Small.G.Sets → Small.G.Stream)
/-- The functionality with the table `k`, and the random functions of the layer. -/
abbrev low := Common.under (fun l u => lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k l) u) (keeps (V := Late.Ans) (Own.law (Y := Y) (P := P)))
theorem low_up (c) (u) : lawWith (low k) (up c) u =
    (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k c) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [up, lawWith_call, low, Common.under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem mem_up {β : Type} {c} {f : c.Ans → Low β} {u r} {y} (hy : y ∈ (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k c) u.2).support)
    (hr : r ∈ (lawWith (low k) (f y.1) (u.1, y.2)).support) : r ∈ (lawWith (low k) (up c >>= f) u).support :=
  mem_lawWith_seq.2 ⟨(y.1, u.1, y.2), by rw [low_up]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩, hr⟩
theorem low_own (u) : ∀ r ∈ (lawWith (low k) own u).support, r.2.2 = u.2 := fun r hr => by
  rw [own, lawWith_call, low, Common.under, keeps, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  split at hy
  · rw [mem_lawWith_pure.1 hy]
  · rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.mem_support_map_iff] at hy
    obtain ⟨_, -, rfl⟩ := hy; rfl
/-- On a table of ones, some run reads two different pages. -/
theorem last_late (one : ∀ rid, k rid U = 1) {f : P.Func} (e : f.kept (1 : Fin 4) = some (⟨(1 : Fin 4), (), 0⟩, 0, t₀)) (d s) (u : _ × Small.G.Func × _) :
    ∃ r ∈ (lawWith (low k) (last.serve (H F g) ((⟨none, fun _ => none, fun _ => False⟩, ((), f), (d, s), none), {})) u).support, ¬ r.1.1 := by
  obtain ⟨a, ha⟩ := host_admit F g e d s {}
  simp only [last, serve_seq, put, serve_call, ha, LawfulMonad.bind_assoc, pure_bind]
  obtain ⟨r₁, h₁⟩ := (lawWith (low k) own u).support_nonempty
  obtain ⟨⟨hid, u₂⟩, h₂⟩ := (lawWith (low k) own r₁.2).support_nonempty
  obtain ⟨d', hd⟩ := host_draw F g ⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩ (by simp) ((), f) d (a hid).1 (a hid).2
    { keys := some (0, seeds T 0 hid) }
  obtain ⟨y₃, h₃⟩ := (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inr none)) u₂.2).support_nonempty
  have kn : y₃.2.1.known.isSome := by
    have e : lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inr none)) u₂.2 =
      (func X SeedEngine.Witness.Small.matching).answer (.inr (.fix fun _ => k)) u₂.2 := lawWith_call ..
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ h₃ :)
    cases (PMF.mem_support_pure_iff ..).1 hy; rfl
  obtain ⟨y₄, h₄⟩ := (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inl (.inl (.draw (1 : Fin 4))))) y₃.2).support_nonempty
  have salt := (draws k kn y₃.2.2 y₄ h₄).1
  obtain ⟨y₅, h₅⟩ := (lawWith (func X SeedEngine.Witness.Small.matching).answer (showing k (.inl (.inr (.hash (.name x₀))))) y₄.2).support_nonempty
  let c : Setup.Setting.Gate Small.G P × Clerk S (passes P) :=
    (⟨some 0, update (fun _ => none) (1 : Fin 4) (some (1 : Fin 4)), fun _ => False⟩, ((), f), (d' y₄.1, (a hid).1), (a hid).2)
  let n : Notes S P :=
    { keys := some (0, seeds T 0 hid), salted := False ∨ Option.isSome y₄.1, noted := update (fun _ => none) y₅.1 (some SeedEngine.Witness.Small.inputProgram) }
  obtain ⟨B, hB⟩ := host_new F g c (n := n) rfl
  let p₀ : Y.Page := (0, (Classical.arbitrary Y.Page).2)
  obtain ⟨z, hz, w⟩ := host_seed F g y₅.1 c (n := { n with book := B p₀ }) (.inr salt) (by simp [n]) ⟨⟨_, rfl, seed_zero hid⟩, known, rfl⟩
  obtain ⟨r, hr, same, p₁, hp, ne⟩ := w (k y₅.1) _ (low k) (u₂.1, y₅.2)
  refine ⟨((p₀ = p₁, r.1.2), r.2), mem_lawWith_seq.2 ⟨r₁, h₁, mem_lawWith_seq.2 ⟨_, h₂, mem_up k h₃ ?_⟩⟩, fun x => ?_⟩
  · simp only [hd, LawfulMonad.bind_assoc, pure_bind]
    refine mem_up k h₄ ?_
    simp only [host_name, LawfulMonad.bind_assoc, pure_bind]
    refine mem_up k h₅ (mem_lawWith_seq.2 ⟨((p₀, c, { n with book := B p₀ }), (u₂.1, y₅.2)), ?_, mem_lawWith_seq.2 ⟨r, ?_, ?_⟩⟩)
    · exact hB ▸ mem_lawWith_map.2 ⟨(p₀, _), mem_lawWith_sample.2 ⟨PMF.mem_support_uniformOfFintype _, rfl⟩, rfl⟩
    · exact hz ▸ mem_up k (y := (k y₅.1, y₅.2)) (mem_lawWith_pure.2 rfl) hr
    · simp only [serve_map, serve_call]
      exact mem_lawWith_map.2 ⟨((p₁, r.1.2), r.2), host_old F g r.1.2.1 hp ▸ mem_lawWith_pure.2 rfl, rfl⟩
  · have : (0 : ZMod SeedEngine.q) = 1 := (congrArg Prod.fst x).trans (ne.trans (one _))
    exact absurd this (by decide)
end Late
theorem late_lt : late X SeedEngine.Witness.Small.matching (opened T X I SeedEngine.Witness.Small.matching Sum.getLeft? (passes P) (A enter)) < 1 := by
  refine (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).2 ?_
  rw [← mean_ind_true, mean_bind]
  refine lt_one (fun _ => mean_le_one _ ind_le_one) (a := fun _ _ => 1) (PMF.mem_support_uniformOfFintype _) ?_
  rw [mean_ind_true, Env.law_true]
  obtain ⟨u, hu⟩ := (func X SeedEngine.Witness.Small.matching).start.support_nonempty
  refine lt_one (fun _ => mean_le_one _ fun _ => ind_le_one _) hu ?_
  obtain ⟨v, hv⟩ := (first S (passes P)).support_nonempty
  refine (congrArg (mean · _) (lawWith_via ..)).trans_lt ((mean_lawWith_sample_seq ..).trans_lt (lt_one (fun _ => mean_le_one _ fun _ => ind_le_one _) hv ?_))
  obtain ⟨F, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  obtain ⟨g, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  obtain ⟨⟨⟩, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 hv
  cases (PMF.mem_support_pure_iff ..).1 hv
  refine (mean_lawWith_map ..).trans_lt ((mean_lawWith_serve ..).trans_lt ((mean_lawWith_map ..).trans_lt ?_))
  refine lt_of_eq_of_lt (congrArg (fun x => mean (lawWith _ x _) _) (serve_A F g ..)) ?_
  obtain ⟨r, hr, no⟩ := last_late F g (fun _ _ => 1) (fun _ => rfl) entered _ _ (fun _ => none, u)
  exact lt_one (fun _ => ind_le_one _) hr ((ind_neg no).trans_lt zero_lt_one)

/-- **Without its first term the price in `Opens` fails.** Values are exactly uniform here. The result is always true in the ideal world, and not always behind the layer. -/
theorem needs_first : ¬ ∀ (G : Setting) [G.Chosen] (Y : Hashing G) (S : Streaming Y) (P : Setup.Setting) (T : Setup.Setting.Serves G S.short P) (X : G.Profile)
    (M z b), Premises S X M {G.plus} z → Paged S b → ∀ (I : Intake G) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
    (Z : P.Simulator B RB) (A : Caller S P B RB Prop) (N p m n), Tallied A N p m → A.Calls Sum.isRight n →
    overF S P (fun F => goal T X I F opens Z {G.plus} M (A.at F)) ≤
      late X M (opened T X I M opens Z A) + (n + m + Fintype.card G.Sets * N.steps : ℕ) * z.δ := by
  intro h
  have same {A V : Type} [Fintype A] [Nonempty A] [Fintype V] [Nonempty V] (e : A ≃ V) : statDist ((unif A).map e) (unif V) ≤ 0 :=
    (statDist_eq_zero.2 (unif_map_equiv e)).le
  have reads : S.long.Reads X 0 1 := ⟨le_rfl, fun _ _ _ u => @same _ _ (S.long.raw u) (S.long.raw' u) _ _ (reading u), .inl rfl⟩
  have pre : Premises S X SeedEngine.Witness.Small.matching {Small.G.plus} ⟨SeedEngine.q, 0, 1, 1, 0, 1⟩ :=
    ⟨four_premises.setting, four_premises.profile, four_premises.one, four_premises.rings, four_premises.linked, reads, Proof.timed_of_const reads _ fun _ _ _ => rfl,
      ⟨univ, by simp, fun _ _ _ _ x => absurd (mem_univ _) x⟩, by rintro ((_ | _ | _ | _ | _) | ⟨⟨⟩⟩) <;> simp, mem_singleton_self _⟩
  have := h _ Y S P T X _ _ 1 pre ⟨by simp, by rintro ((_ | _ | _ | _ | _) | ⟨⟨⟩⟩) <;> simp⟩ I _ _ Sum.getLeft? (passes P) (A enter) ⟨0, 0, 1, 0, 0⟩ 3 0 1 ?_ ?_
  · rw [goal_one, mul_zero, add_zero] at this
    exact absurd late_lt (not_lt.2 this)
  · refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl⟩, ?_, ?_⟩ <;>
      repeat first | exact trivial | refine ⟨by first | exact Nat.zero_le _ | exact Nat.le_refl 1 | exact Nat.le_succ 1 | exact Nat.le_add_left 1 2, fun _ => ?_⟩
  · repeat first | exact trivial | refine ⟨by first | exact Nat.zero_le _ | exact Nat.le_refl 1 | exact Nat.le_succ 1 | exact Nat.le_add_left 1 2, fun _ => ?_⟩

end MoulinTables.Opened.Witness.Collide
