import RangeKeys.Witness.DriveStatement
import RangeKeys.Witness.ListsRun
import Nilas.Witness.NetworkParts
/-! # The honest coordinator runs to its signature -/
set_option maxRecDepth 8000
noncomputable section
namespace RangeKeys.Drive
open Common ShortLived Witness Progress Classical Finset Function
variable {G : Setting} {α β : Type} {g : Oracles G} {a : Rho × Mat} {κ : Fin G.U}

/-- The index that a request opens or answers. -/
def released : Ask G → Option ℕ | .open v | .answer v _ => some v | _ => none
/-- The program runs with no draw and no refusal from one state to another, and releases the indexes of a set. -/
inductive Plays (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) {α : Type} : Line G α → State G → α → State G → Set ℕ → Prop
  | ret (x s) : Plays g a κ (.ret x) s x s ∅
  | hash {y k s x s' R} : Plays g a κ (k (g (.h y))) s x s' R → Plays g a κ (.ask (.hash y) k) s x s' R
  | commit {e op k s x s' R} : Plays g a κ (k (g (.g (κ, e) op))) s x s' R → Plays g a κ (.ask (.commit e op) k) s x s' R
  | ask {l y r k s s₁ x s' R} : l ∉ G.C → Gives g ((act s κ l a y).via (real a.2)) (some r, s₁) → Plays g a κ (k (some r)) s₁ x s' R →
      Plays g a κ (.ask (.ask l y) k) s x s' ({v | released y = some v} ∪ R)
theorem Plays.bind {p : Line G α} {f : α → Line G β} {s x s' R y s'' R'} (h : Plays g a κ p s x s' R) (h' : Plays g a κ (f x) s' y s'' R') :
    Plays g a κ (p >>= f) s y s'' (R ∪ R') := by
  induction h with
  | ret x s => rw [Set.empty_union]; exact h'
  | hash _ ih => exact .hash (ih h')
  | commit _ ih => exact .commit (ih h')
  | ask h1 h2 _ ih => rw [Set.union_assoc]; exact .ask h1 h2 (ih h')
theorem Plays.to {p : Line G α} {s x s' R x' R'} (h : Plays g a κ p s x s' R) (e : x = x') (e' : R = R') : Plays g a κ p s x' s' R' :=
  e ▸ e' ▸ h
theorem Plays.last {p : Line G α} {f : α → Line G β} {s x s' R y} (h : Plays g a κ p s x s' R) (e : f x = .ret y) :
    Plays g a κ (p >>= f) s y s' R := (h.bind (f := f) (e ▸ .ret y s')).to rfl (Set.union_empty _)
/-- The same for code that stops at a refusal. -/
def Passes (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (p : Desk G α) (s : State G) (x : α) (s' : State G) (R : Set ℕ) : Prop :=
  Plays g a κ p.run s (some x) s' R
theorem Passes.bind {p : Desk G α} {f : α → Desk G β} {s x s' R y s'' R'} (h : Passes g a κ p s x s' R)
    (h' : Passes g a κ (f x) s' y s'' R') : Passes g a κ (p >>= f) s y s'' (R ∪ R') := Plays.bind h h'
theorem Passes.pure (x : α) (s) : Passes g a κ (pure x) s x s ∅ := .ret ..
theorem Passes.lift {p : Line G α} {s x s' R} (h : Plays g a κ p s x s' R) : Passes g a κ (OptionT.lift p) s x s' R :=
  Plays.last h rfl
theorem Passes.last {p : Desk G α} {f : α → Desk G β} {s x s' R y} (h : Passes g a κ p s x s' R) (e : f x = Pure.pure y) :
    Passes g a κ (p >>= f) s y s' R := (h.bind (f := f) (e ▸ .pure y s')).to rfl (Set.union_empty _)
theorem Passes.quiet {p : Desk G α} {f : α → Desk G β} {s x s' y s'' R} (h : Passes g a κ p s x s' ∅)
    (h' : Passes g a κ (f x) s' y s'' R) : Passes g a κ (p >>= f) s y s'' R := (h.bind h').to rfl (Set.empty_union _)
theorem runs_split {x y : List (Turn G)} {s s''} (h : Runs g a κ (x ++ y) s s'') : ∃ s', Runs g a κ x s s' ∧ Runs g a κ y s' s'' := by
  induction x generalizing s with
  | nil => exact ⟨s, .nil s, h⟩
  | cons t x ih => cases h with | cons h1 h2 h3 => obtain ⟨s', r, r'⟩ := ih h3; exact ⟨s', .cons h1 h2 r, r'⟩
theorem passes_ask {l x r s s'} (hl : l ∉ G.C) (h : Gives g ((act s κ l a x).via (real a.2)) (some r, s')) :
    Passes g a κ (ask l x) s r s' {v | released x = some v} := (Plays.ask hl h (.ret ..)).to rfl (Set.union_empty _)
theorem passes_round {x : Ask G} (d : x.Value) {r : Party G → x.Value} {ls : List (Party G)} {s s'}
    (h : Runs g a κ (ls.map fun l => ⟨l, x, r l⟩) s s') :
    Passes g a κ (askAll x d ls) s (fun l => if l ∈ ls then r l else d) s' {v | ls ≠ [] ∧ released x = some v} := by
  induction ls generalizing s with
  | nil => cases h; exact (Passes.pure ..).to (by simp) (by simp)
  | cons l ls ih =>
    cases h with | cons h1 h2 h3 =>
    refine ((passes_ask h1 h2).bind ((ih h3).last (y := update (fun i => if i ∈ ls then r i else d) l (r l)) (by rfl))).to (congrArg some (funext fun i => ?_)) ?_
    · by_cases e : i = l <;> simp [e]
    · ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      tauto
theorem passes_all {x : Ask G} (d : x.Value) {r : Party G → x.Value} {s s'} (h : Runs g a κ (G.Cᶜ.toList.map fun l => ⟨l, x, r l⟩) s s')
    (q : released x = none) : Passes g a κ (askAll x d G.Cᶜ.toList) s (sent r fun _ => d) s' ∅ :=
  (passes_round d h).to (congrArg some (funext fun l => by by_cases e : l ∈ G.C <;> simp [sent, e])) (by simp [q])
theorem passes_release {x : Ask G} (d : x.Value) {r : Party G → x.Value} {s s' v} (ne : G.Cᶜ.toList ≠ [])
    (h : Runs g a κ (G.Cᶜ.toList.map fun l => ⟨l, x, r l⟩) s s') (q : released x = some v) :
    Passes g a κ (askAll x d G.Cᶜ.toList) s (sent r fun _ => d) s' {v} :=
  (passes_round d h).to (congrArg some (funext fun l => by by_cases e : l ∈ G.C <;> simp [sent, e])) (by
    ext u; simp only [q, Set.mem_ofPred_eq, Option.some.injEq, Set.mem_singleton_iff]; exact ⟨fun h => h.2.symm, fun h => ⟨ne, h.symm⟩⟩)
theorem passes_takes {d : Deal G} {xs : List (Party G × Party G)} (hx : ∀ x ∈ xs, x.2 ∉ G.C) {s s'}
    (h : Runs g a κ (xs.map (Progress.taking d)) s s') : Passes g a κ (takes xs) s () s' ∅ := by
  induction xs generalizing s with
  | nil => cases h; exact .pure ..
  | cons x xs ih =>
    rw [List.map_cons, Progress.taking, if_neg (hx x List.mem_cons_self)] at h
    cases h with | cons h1 h2 h3 =>
    exact ((passes_ask h1 h2).bind (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) h3)).to rfl (by simp [released])
theorem passes_decode {M : Type} [AddCommGroup M] [Module Fq M] {u : Party G → M} {v} (h : Yields u v) (s) :
    Passes g a κ (decode (sent u fun _ => 0)) s v s ∅ := by
  have e : ∃ v, Fits (sent u fun _ => 0) v := ⟨v, (h _).1⟩
  rw [decode, dif_pos e, (h _).2 _ e.choose_spec]
  exact .pure ..
theorem plays_each {n : ℕ} {f : Fin n → Line G α} {v : Fin n → α} {s} (h : ∀ i, Plays g a κ (f i) s (v i) s ∅) :
    Plays g a κ (each n f) s v s ∅ := by
  induction n with
  | zero => exact (Plays.ret ..).to (Subsingleton.elim ..) rfl
  | succ n ih =>
    rw [each_succ]
    exact ((h 0).bind ((ih fun i => h i.succ).last (y := Fin.cons (v 0) (Fin.tail v)) (by rfl))).to (Fin.cons_self_tail v) (Set.empty_union _)
theorem passes_pads (π : Plan G) (w ops s) : Passes g a κ (pads π w ops) s (∑ i, (commitAt g (κ, π.place w i) (ops i)).2) s ∅ :=
  .lift ((plays_each (v := fun i => commitAt g (κ, π.place w i) (ops i)) fun _ => .commit (.ret ..)).last rfl)

theorem sig_eq (j : Job G) {mu ct} (hmu : mu = take 64 (g (.h (take 64 (g (.h (PK.of a (image a.2 (j.secret g κ))).encode)) ++ j.msg))))
    (hct : ct = take 48 (g (.h (mu ++ w1Encode (steered G.R a.2 (dec (rounded g a κ (j.plan 0) j.v))))))) :
    let c := sampleInBall (g (.h ct)); let W := dec (rounded g a κ (j.plan 0) j.v)
    let z := modq ((j.nonce g κ).1 + scale c (j.secret g κ).1) + modq (Nilas.unit (pick G.R a.2 W))
    j.sig g a κ = ⟨ct, z, Nilas.hintsFor (a.2.app z - scale c (scaleUp (high (image a.2 (j.secret g κ))))) (steered G.R a.2 W)⟩ := by
  subst hmu hct; unfold Job.sig; dsimp only
attribute [local irreducible] sampleInBall PK.encode in
/-- The coordinator reaches the key and the signature of an honest run. -/
theorem drive_passes {E w} (hG : G.Fit E w) (j : Job G) (ok : j.Ok) : let pk := PK.of a (image a.2 (j.secret g κ))
    ∃ s, Passes g a κ (drive a j) .empty (pk, j.sig g a κ) s {j.v} ∧ (κ, j.v) ∈ s.heldOn a pk j.msg ∧
      Charged κ (fun x => g (.h x)) s j.v (j.sig g a κ) ∧ ∀ l ∉ G.C, (l, G.str pk []) ∈ s.vouched := by
  intro pk
  let o (i : Party G) (b : Lot G) : Dig × Cover G := if i ∈ G.C then 0 else cover g a κ (i, b)
  let π := j.plan o
  have hon (w i) : (π.place w i).1 ∉ G.C := by
    cases w with
    | none => obtain ⟨n, e⟩ := ok.2.1.2 i; exact mem_compl.1 (show j.K i ∈ G.Cᶜ from (show j.P n = j.K i from e) ▸ ok.2.1.1 n)
    | some v => exact mem_compl.1 (ok.2.1.1 _)
  have at' (w i) : o (π.place w i).1 (π.place w i).2 = cover g a κ (π.place w i) := if_neg (hon w i)
  have sound (w) : Progress.Sound g a κ π w := ⟨ok.2.1, ok.1, fun i => congrArg Prod.fst (at' w i)⟩
  have none' (w l i) : theirs g κ π w l i = 0 := if_neg (hon w i)
  have hsum : π.sum = ∑ i, (Progress.cover g a κ (π.place none i)).2.1 :=
    show ∑ i, (o (π.place none i).1 (π.place none i).2).2.1 = _ from sum_congr rfl fun i _ => by rw [at']
  obtain ⟨dealt, spare, ko, s₁, r₁, hd, yk, ready, -, fresh⟩ := makesKey G E w hG g a κ π [] (sound _)
    (fun i _ hi b => congrArg Prod.fst (if_neg hi)) hsum
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = take 64 (g (.h (take 64 (g (.h pk.encode)) ++ j.msg))) := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (g (.h (mu ++ w1Encode (steered G.R a.2 (dec (rounded g a κ π j.v)))))) := ⟨_, rfl⟩
  obtain ⟨no, zs, s₂, r₂, yn, yz, ready', last⟩ := answers G E w hG g a κ π s₁ j.v j.msg mu ct (sampleInBall (g (.h ct))) (sound _) ready
    ok.2.2.1 (hmu ▸ rfl) (hct ▸ rfl) fun l hl => ⟨congrFun (fresh l hl).2.1 _, congrFun (fresh l hl).2.2 _, fun i =>
      (load_le (v := j.v) (o := g (.h ct)) (congrArg (update · j.v _) (fresh l hl).2.2) le_rfl i).trans (room_of ok.2.2.2)⟩
  simp only [none', Prod.fst_zero, Prod.snd_zero, add_zero, sum_const_zero, scale_zero] at yk yn yz
  have many := many_honest hG
  have ne : G.Cᶜ.toList ≠ [] := by rw [← List.length_pos_iff, length_toList]; omega
  have grow := (runs_le r₂).vouched
  obtain ⟨_, r₁, a7⟩ := runs_split r₁
  obtain ⟨_, r₁, a6⟩ := runs_split r₁
  obtain ⟨_, r₁, a5⟩ := runs_split r₁
  obtain ⟨_, r₁, a4⟩ := runs_split r₁
  obtain ⟨_, r₁, a3⟩ := runs_split r₁
  obtain ⟨_, a1, a2⟩ := runs_split r₁
  obtain ⟨_, r₂, a10⟩ := runs_split r₂
  obtain ⟨_, a8, a9⟩ := runs_split r₂
  have eo : (fun i => (sent dealt (fun _ => 0) i).1) = o := funext fun i => funext fun b => by
    simp only [sent, o]; split; exacts [rfl, hd i b]
  have key : π.sum - (∑ i, (commitAt g (κ, π.place none i) (openings g κ π none i)).2).1 = image a.2 (j.secret g κ) := by
    rw [hsum, Job.secret, total, image_sum, Prod.fst_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (π.place none i).2.val < G.ks := (ok.1.2 _).1
    simp only [Progress.cover, content, if_pos this, Prod.fst_add]
    exact add_sub_cancel_right _ _
  have nonce : ∑ i, (cover g a κ (π.place (some j.v) i)).2.2 -
      (∑ i, (commitAt g (κ, π.place (some j.v) i) (openings g κ π (some j.v) i)).2).2 = rounded g a κ π j.v := by
    simp only [Progress.rounded, Prod.snd_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ¬ (π.place (some j.v) i).2.val < G.ks := not_lt.2 ((ok.1.2 _).2.1 _)
    simp only [Progress.cover, content, if_neg this, Prod.snd_add]
    exact add_sub_cancel_right _ _
  have es : ∑ i, ((sent dealt (fun _ => 0) (π.place (some j.v) i).1).1 (π.place (some j.v) i).2).2.2 =
      ∑ i, (cover g a κ (π.place (some j.v) i)).2.2 := sum_congr rfl fun i _ => by
    rw [congrFun eo, at']
  have sg : (j.sig g a κ).ct = ct := by rw [sig_eq j hmu hct]
  have all : ∀ l ∉ G.C, (s₂.proc κ l).plan = some π ∧ (s₂.proc κ l).req j.v = some ⟨j.msg, mu, _⟩ := fun l hl =>
    ⟨(ready' l hl).1, by rw [last l hl]; exact update_self ..⟩
  obtain ⟨l₀, hl⟩ : ∃ l, l ∉ G.C := let ⟨l, h⟩ := List.exists_mem_of_ne_nil _ ne; ⟨l, mem_hs.1 h⟩
  refine ⟨s₂, ?_, mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 (ok.2.2.1.trans_le (min_le_left _ _))⟩, l₀, π, _, _,
    ⟨(all _ hl).1, (all _ hl).2, quorum_all fun j hj => ⟨(all j hj).1, _, (all j hj).2, rfl, rfl⟩⟩, rfl, (ready' _ hl).2, rfl⟩,
    fun l hl => by rw [last l hl, sg]; exact update_self .., fun l hl => grow _ (fresh l hl).1⟩
  unfold drive
  refine (passes_all _ a1 rfl).quiet ?_
  rw [eo]
  refine (passes_takes (fun x hx => mem_hs.1 (List.mem_product.1 hx).2) a2).quiet ((passes_all _ a3 rfl).quiet
    ((passes_all _ a4 rfl).quiet ((passes_all _ a5 rfl).quiet ((passes_all _ a6 rfl).quiet ((passes_decode yk _).quiet
    ((passes_all _ a7 rfl).quiet ((passes_pads ..).quiet ?_)))))))
  rw [key, es]
  refine (passes_all _ a8 rfl).quiet (((passes_release _ ne a9 rfl).bind ((passes_decode yn _).quiet ((passes_pads ..).quiet ?_))).to rfl
    (Set.union_self _))
  rw [nonce]
  refine (Passes.lift (x := (ct, sampleInBall (g (.h ct)))) ?_).quiet (((passes_release _ ne a10 rfl).bind
    ((passes_decode yz _).last (y := (pk, j.sig g a κ)) ?_)).to rfl (Set.union_empty _))
  · rw [hct, hmu]; exact .hash (.hash (.hash (.hash (.ret ..))))
  · rw [sig_eq j hmu hct]; rfl
attribute [local irreducible] sampleInBall PK.encode in
/-- A quiet session gives a signature that the verifier takes. -/
theorem sig_passes (j : Job G) (q : j.Quiet g a κ) :
    fixed (fun x => g (.h x)) (accepts call 55 (PK.of a (image a.2 (j.secret g κ))) j.msg (j.sig g a κ) : P Prop) = .pure True := by
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = take 64 (g (.h (take 64 (g (.h (PK.of a (image a.2 (j.secret g κ))).encode)) ++ j.msg))) := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (g (.h (mu ++ w1Encode (steered G.R a.2 (dec (rounded g a κ (j.plan 0) j.v)))))) := ⟨_, rfl⟩
  unfold Job.Quiet at q
  rw [sig_eq j hmu hct] at q ⊢
  dsimp only at q
  have e1 : Gives g (digest hash (PK.of a (image a.2 (total g κ (j.plan 0) none))) j.msg) mu := by rw [hmu]; rfl
  have e2 : Gives g (challengeOf hash mu (steered G.R a.2 (dec (rounded g a κ (j.plan 0) j.v)))) (ct, sampleInBall (g (.h ct))) := by
    rw [hct]; rfl
  have out := (Progress.signs G g a κ (j.plan 0) j.v j.msg mu ct (sampleInBall (g (.h ct)))).2 e1 e2 q.1 q.2.1 q.2.2
  clear e1 e2 q hmu hct
  generalize (⟨ct, _, _⟩ : Sig) = σ at out ⊢
  exact (fixed_via g (h := hash) (u := fun x => g (.h x)) (fun _ => rfl) (accepts call 55 _ j.msg σ)).symm.trans out
theorem released_holds {s s' : State G} {l x r v} (h : Gives g ((act s κ l a x).via (real a.2)) (some r, s')) (e : released x = some v) :
    ∃ π q, s.HoldsRequest κ l π v q := by
  cases x <;> cases e
  · exact Lists.Run.open_holds h
  · by_contra c
    rename_i ops
    have e : act s κ l a (.answer v ops) = pure (none, s) := by
      simp only [act]; split
      · exact if_neg fun z => c ⟨_, _, z⟩
      · rfl
    have : (some r, s') ∈ (fixed g ((act s κ l a (.answer v ops)).via (real a.2))).support := by
      rw [h]; exact (PMF.mem_support_pure_iff _ _).2 rfl
    rw [e] at this
    cases (PMF.mem_support_pure_iff _ _).1 this
/-- A request that an honest party passes meets the test of a hold exactly at the index that it releases. -/
theorem passes_iff {X : Full.Dealing G} {s s' : State G} {l x r} (hl : l ∉ G.C) (h : Gives g ((act s κ l a x).via (real a.2)) (some r, s')) (v) :
    (Lists.Turn.ask l x : Lists.Turn G X).Passes s κ v ↔ released x = some v := by
  refine ⟨fun p => by cases x <;> first | exact p.elim | exact congrArg some p.1, fun e => ?_⟩
  have := released_holds h e
  cases x <;> cases e <;> exact ⟨rfl, hl, this⟩

attribute [local irreducible] sampleInBall PK.encode in
theorem calmIsQuiet : CalmIsQuiet := by
  intro G g a κ j hb hR ⟨s1, s2, hy⟩
  have col : image a.2 (-Nilas.unit 0, 0) = -column a.2 := by
    simp only [Common.image, modq_zero, add_zero, modq_neg, app_neg, Nilas.app_unit, Fin.val_zero, Nat.cast_zero, rot_zero]
  have y0 : j.nonce g κ = (-Nilas.unit 0, 0) := (sum_congr rfl fun i _ => hy i).trans (by simp)
  have W0 : rounded g a κ (j.plan 0) j.v = enc G.b (-column a.2) := by
    refine (sum_eq_single 0 (fun i _ n => ?_) (by simp)).trans (by rw [hy, if_pos rfl, col])
    rw [hy, if_neg n, Common.image_zero, Nilas.enc_zero]
  have small : size (centred (dec (enc G.b (-column a.2)) + column a.2)) ≤ 8185 := by
    have h := dec_sum_enc G.b [-column a.2]
    simp only [List.map_singleton, List.sum_singleton, List.length_singleton, sub_neg_eq_add] at h
    obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le hb
    generalize size (centred (dec (enc G.b (-column a.2)) + column a.2)) = x at h ⊢
    have p : 0 < 2 ^ d := by positivity
    rw [e, show 2 ^ (9 + d + 1) = 1024 * 2 ^ d by ring, show 2 ^ (9 + d) = 512 * 2 ^ d by ring, show q = 8380417 from rfl] at h
    by_contra n
    have := Nat.mul_le_mul_left (1024 * 2 ^ d) (show 8186 ≤ x by omega)
    omega
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = take 64 (g (.h (take 64 (g (.h (PK.of a (image a.2 (j.secret g κ))).encode)) ++ j.msg))) := ⟨_, rfl⟩
  obtain ⟨ct, hct⟩ : ∃ ct, ct = take 48 (g (.h (mu ++ w1Encode (steered G.R a.2 (dec (rounded g a κ (j.plan 0) j.v)))))) := ⟨_, rfl⟩
  unfold Job.Quiet
  rw [sig_eq j hmu hct]
  clear hmu hct
  dsimp only
  rw [W0, y0]
  generalize dec (enc G.b (-column a.2)) = W at small ⊢
  obtain ⟨o, ho⟩ : ∃ o : Out, o = g (.h ct) := ⟨_, rfl⟩
  rw [← ho]
  generalize j.secret g κ = s at s1 s2 ⊢
  have hX : size (centred (modq (scale (sampleInBall o) s.2))) ≤ 49 * 1080 := (size_centred_modq _).trans (size_scale_challenge_int o s2)
  have hY : size (centred (scale (sampleInBall o) (modq (low (image a.2 s))))) ≤ 200704 := size_challenge_low _ _
  have z0 : modq ((-Nilas.unit 0 : Vec 5 ℤ) + scale (sampleInBall o) s.1) + modq (Nilas.unit 0) = modq (scale (sampleInBall o) s.1) := by
    rw [modq_add, modq_neg]; abel
  rw [steered, Nilas.Network.pick_small hR small, Fin.val_zero, Nat.cast_zero, rot_zero, z0]
  refine ⟨?_, ?_, ?_⟩
  · rw [noise, col, sub_neg_eq_add, zero_add]
    have := size_sub (W + column a.2 + modq (scale (sampleInBall o) s.2)) (scale (sampleInBall o) (modq (low (image a.2 s))))
    have := size_add (W + column a.2) (modq (scale (sampleInBall o) s.2))
    omega
  · exact ((size_centred_modq _).trans (size_scale_challenge_int o s1)).trans_lt (by norm_num)
  · have e : a.2.app (modq (scale (sampleInBall o) s.1)) - scale (sampleInBall o) (scaleUp (high (image a.2 s))) =
        scale (sampleInBall o) (modq (low (image a.2 s))) - modq (scale (sampleInBall o) s.2) := by
      rw [verifier_point]
      simp only [Common.image, modq_scale, app_scale, scale_add]
      abel
    have := size_sub (scale (sampleInBall o) (modq (low (image a.2 s)))) (modq (scale (sampleInBall o) s.2))
    rw [e]
    simp [weight, Nilas.hintsFor, (Nilas.Network.small_bits (v := scale (sampleInBall o) (modq (low (image a.2 s))) -
      modq (scale (sampleInBall o) s.2)) (by omega)).1, (Nilas.Network.small_bits (v := W + column a.2) (by omega)).1]

/-! ## A job, and draws that make it calm -/
/-- The lots of the dealer `l` are `s` or cancel the shift, and all others are 0. -/
def aim (l : Party G) (s : Pair) (e : Party G × Lot G) : Pair := if e.1 = l then if e.2.val < G.ks then s else (-Nilas.unit 0, 0) else 0
theorem aim_small (l : Party G) {s : Pair} (h1 : size s.1 ≤ 1) (h2 : size s.2 ≤ 1) (e) : size (aim l s e).1 ≤ 1 ∧ size (aim l s e).2 ≤ 1 := by
  unfold aim; split_ifs
  exacts [⟨h1, h2⟩, ⟨(size_neg_eq _).trans_le (Nilas.Network.size_unit 0), by simp [size_zero]⟩, by simp [size_zero]]
theorem job_calm {key : Party G → Lot G} {kept : Party G → ℕ → Lot G} (hd : ∀ i, (key i).val < G.ks ∧ (∀ n, G.ks ≤ (kept i n).val) ∧
    Set.InjOn (kept i) (Set.Iio G.ny)) {K : Fin G.D ↪ Party G} (hK : ∀ i, K i ∉ G.C) (hL : 0 < G.L) (hy : 0 < G.ny) (hB : 2402 ≤ G.B)
    (msg : Bytes) : let j : Job G := ⟨key, kept, G.f, K, K, 0, msg⟩
    j.Ok ∧ ∀ (g : Oracles G) κ s, size s.1 ≤ 1 → size s.2 ≤ 1 → (∀ e, (lot g κ e).x = aim (K 0) s e) → j.secret g κ = s ∧ j.Calm g κ := by
  have many : G.D ≤ #G.Cᶜ := by
    simpa using card_le_card (s := univ.map K) (t := G.Cᶜ) fun l hl => by obtain ⟨i, -, rfl⟩ := mem_map.1 hl; exact mem_compl.2 (hK i)
  refine ⟨⟨⟨many, hd⟩, ⟨fun i => mem_compl.2 (hK i), fun n => ⟨n, rfl⟩⟩, lt_min hL ?_,
    (by omega : (0 + 1) * 2402 ≤ G.B)⟩, fun g κ s h1 h2 h => ?_⟩
  · show 0 < (G.f + 1) * G.ny / (G.f + 1); rwa [Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  have e : Job.secret g κ ⟨key, kept, G.f, K, K, 0, msg⟩ = s := by
    refine (sum_congr rfl fun i _ => h _).trans ((sum_eq_single 0 (fun i _ n => if_neg fun c => n (K.injective c)) (by simp)).trans ?_)
    exact (if_pos rfl).trans (if_pos (hd _).1)
  refine ⟨e, by rw [e]; omega, by rw [e]; omega, fun i => (h _).trans ?_⟩
  have o : Fin.ofNat (G.f + 1) (0 * G.D + i.val) = i := Fin.ext (by simp)
  simp only [aim, Job.plan, Plan.place, o, if_neg (not_lt.2 ((hd _).2.1 _))]
  exact if_congr K.injective.eq_iff rfl rfl
/-- `D` places outside a set of at most `f`. -/
theorem some_honest (h1 : 1 ≤ G.N) {S : Finset (Party G)} (hS : #S ≤ G.f) : ∃ K : Fin G.D ↪ Party G, ∀ i, K i ∉ S := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := Sᶜ) (n := G.D) (by
    rw [card_compl, Fintype.card_fin]; unfold Setting.D; unfold Setting.f at *; omega)
  exact ⟨(T.orderEmbOfFin ht).toEmbedding, fun i => mem_compl.1 (hT (orderEmbOfFin_mem _ ht i))⟩
theorem Job.Ok.honest {j : Job G} (ok : j.Ok) (i) : j.K i ∉ G.C :=
  let ⟨n, e⟩ := ok.2.1.2 i; mem_compl.1 (show j.K i ∈ G.Cᶜ from (show j.P n = j.K i from e) ▸ ok.2.1.1 n)
end RangeKeys.Drive
