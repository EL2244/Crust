import Graupel.Adaptive.Keygen.Proof.ManyBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Ratio
/-! # Part (b) for many key generations: the two layers of a cell against the game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Graupel.Keygen.Whole.Start (merge)
open Graupel.Keygen.Whole.Mirror (with_left)
open Net (Seat Base World Far Stat Tables Tosses state tables string static)
open Many (Falls Target Stand Layer farther eager masked)
open Plays (Real)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N} {m : ℕ}

abbrev Seatings (N : ℕ) (D : Tape) := Prop × World N × Desk D
variable (loads c n h m) in
def joint (s : Crs (Base N)) (x : Many.Move T N F) (v : Sheet T N D F × Seatings N D) :=
  (plain T N loads D F c x v.1).serve (tabled T N loads D F c n h m s) v.2
section
variable (s : Crs (Base N)) (lost : Prop) (w : World N) (k : Desk D)
theorem serve_step (x) (u) : (step T N D F x).serve (tabled T N loads D F c n h m s) u = tabled T N loads D F c n h m s (.inl x) u := serve_call ..
theorem serve_mapped {β : Type} (x) (f : x.Ans T N D F → β) (u) : (f <$> step T N D F x).serve (tabled T N loads D F c n h m s) u =
    (fun r => (f r.1, r.2)) <$> tabled T N loads D F c n h m s (.inl x) u := (serve_map ..).trans (congrArg _ (serve_step ..))
theorem serve_code {α : Type} (p : Keygen.Code α) : (code T N D F p).serve (tabled T N loads D F c n h m s) (lost, w, k) =
    (·, lost, w, k) <$> Many.down T N F c h p := by
  have one (z : Ask) : ((match z with
      | .inl z => step T N D F (.base (.move (.oracle z))) | .inr z => step T N D F (.base (.stream z)) : Lower T N D F z.Ans).serve
      (tabled T N loads D F c n h m s) (lost, w, k)) = (·, lost, w, k) <$> Many.solo' T N F c h (toSolo T N F z) := by
    rcases z with z | z <;> rw [serve_step] <;> simp only [tabled, serving, playing, reduceCtorEq, false_and, or_false, toSolo]
    · erw [if_pos trivial]; simp only [Many.solo', Many.up, via_map, Functor.map_map]
    · simp only [Many.solo', Many.up, via_map, Functor.map_map]
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs γ l f ih => exact congrArg (Prog.draw l) (funext ih)
  | hc z f ih =>
    simp only [code, Many.down, Many.solo', Many.up, via_bind, via_call, serve_seq] at ih one ⊢
    erw [one]
    simp only [bind_map_left, _root_.map_bind, ih]
variable (bad : Prop) (L : List Party) (S : List (Net.Digest N × Option (Real T N D F))) (l : List (Many.Shown D (E := E)))
/-- The answers of the two layers as those of Many.serving, with the flags p and q and the change u of the network. -/
def dressed {α : Type} (p : α → Prop) (q : Prop) (u : World N → World N) (r : α × Layer T N D F) : (α × Sheet T N D F) × Seatings N D :=
  ((r.1, p r.1, r.2.1.2.1, r.2.1.2.2, r.2.2.2), q, u r.2.1.1, r.2.2.1)
variable {k L} (same : k.fallen = L.toFinset)
include same
theorem joint_plain (x) (a : ∀ i, x ≠ .fall i) (b : ∀ d, x ≠ .pass d) : joint loads c n h m s x ((bad, L, S, l), lost, w, k) =
    dressed (fun _ => bad) lost id <$> Many.served loads c n m s x ((w, L, S), k, l) := by
  rcases x with z | i | ⟨j, y⟩ | j | ⟨j, i, r, held⟩ | ⟨e, d⟩ | d | j
  · simp only [joint, plain, serve_map, serve_code, Many.served, Many.serving, Functor.map_map]; exact Eq.symm (Functor.map_map ..)
  · exact (a i rfl).elim
  · rw [Many.served_within]
    simp only [joint, plain]
    rcases S[j]? with _ | ⟨d, u⟩
    · rfl
    rw [Option.filter_some]
    split_ifs with q
    swap
    · rfl
    have q := of_decide_eq_true q
    rcases u with _ | u
    · refine (serve_mapped ..).trans ?_
      have : ¬ (y = .fall h.party ∧ #k.fallen + 1 < T) := fun u => q _ u.1
      simp only [Option.elim_some, Option.elim_none, tabled, serving, Functor.map_map, this, or_false]; rfl
    · simp only [Option.elim_some, serve_map, serve_code, Functor.map_map]; rfl
  · refine (serve_mapped ..).trans ?_
    simp only [tabled, engine, Many.served, Many.serving, Functor.map_map, same]; exact Eq.symm (Functor.map_map ..)
  · refine (serve_mapped ..).trans ?_
    simp only [tabled, engine, Many.served, Many.serving, Functor.map_map, same]; exact Eq.symm (Functor.map_map ..)
  · rw [Many.served_coin]
    refine (serve_mapped ..).trans ?_
    simp only [tabled, serving, same]
    split_ifs
    · simp only [Functor.map_map]; rfl
    · rfl
  · exact (b d rfl).elim
  · refine (serve_mapped ..).trans ?_
    simp only [tabled, serving, same]; rfl
omit same in
theorem joint_fall (i) : joint loads c n h m s (.fall i) ((bad, L, S, l), lost, w, k) = if Falls T N L i then
    (fun z => ((some (S.map fun u => u.2.elim z.1 fun a => (Many.fell i a).1), bad ∨ z.1 = none, L ++ [i],
      S.map fun u => (u.1, u.2.map fun a => (Many.fell i a).2), l ++ [z.1]), lost ∨ i = h.party ∧ #k.fallen + 1 < T, w, z.2)) <$>
      Many.solo' T N F c h (playing T N h.party F loads D (.fall i) k) else pure ((none, bad, L, S, l), lost, w, k) := by
  simp only [joint, plain]
  split_ifs
  · refine (serve_mapped ..).trans ?_
    simp only [tabled, serving, Functor.map_map, Call.fall.injEq]
  · rfl
theorem joint_pass (d) : joint loads c n h m s (.pass d) ((bad, L, S, l), lost, w, k) = if d ∉ S.map (·.1) ∧ w.Tagged L.toFinset .final d then
    if Target N h m d then (fun r => (((some l, bad ∨ ∃ u ∈ S, u.2 = none, L, S ++ [(d, none)], l), r.2))) <$>
      serving T N loads D F c n h m s (.inl (.pass d)) (lost, w, k)
    else dressed (fun _ => bad) lost id <$> Many.served loads c n m s (.pass d) ((w, L, S), k, l) else pure ((none, bad, L, S, l), lost, w, k) := by
  rw [Many.served_pass]
  simp only [joint, plain]
  by_cases a : d ∈ S.map (·.1)
  · rw [if_pos a, if_neg fun u => u.1 a]; rfl
  rw [if_neg a, serve_seq, serve_call]
  simp only [tabled, serving, pure_bind, side, same]
  by_cases b : w.Tagged L.toFinset .final d
  swap
  · rw [if_neg b, if_neg fun u => b u.2]; rfl
  have ab := And.intro a b
  rw [if_pos b, if_pos ab, if_pos ab]
  by_cases g : Target N h m d
  · simp only [if_pos g, Option.elim_some, Option.elim_none]
    refine (serve_mapped ..).trans ?_
    simp only [tabled, serving, same]
  · simp only [if_neg g, Option.elim_some, serve_map, Functor.map_map]
    erw [serve_code]; exact Functor.map_map ..
end

/-! ## The flag of the pass -/
section
variable {τ : Type} {g : (x : Net.Static T N F c h ⊕ Moulin.Engine.Echo × Net.Digest N) → τ →
    PMF (Two Moulin.Engine.Move.Reply (fun _ => Moulin.Engine.Coins (Base N)) x × τ)}
theorem settle_passed {w : World N} {j i d p} : ∀ r ∈ (w.settle j i d p).support, r.2.passed = w.passed := fun r hr => by
  obtain ⟨⟨(_ | _) | _, _⟩, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> rfl
theorem watch_passed {p : Net.Caller T N F c h _} {d w t} : ∀ r ∈ (lawWith g (Many.up T N F c h (p >>= Many.watch T N F c h m d w)) t).support,
    r.1.2.passed = w.passed := fun r q => by
  simp only [Many.up, Many.watch, via_bind] at q
  obtain ⟨y, -, q⟩ := mem_lawWith_seq.1 q
  obtain ⟨_, -, q⟩ := mem_lawWith_seq.1 q
  obtain ⟨_, -, q⟩ := mem_lawWith_seq.1 q
  rw [show r = _ from mem_lawWith_pure.1 q]
  rcases y.1 with _ | y
  · rfl
  · dsimp only [Option.elim_some]; split_ifs <;> rfl
attribute [local irreducible] Net.World.settle in
theorem engine_passed {s C y w t} : ∀ r ∈ (lawWith g (engine T N F c n h m s C y w) t).support, r.1.2.passed = w.passed := fun r q => by
  rcases y with j | ⟨j, i, x, held⟩ <;> simp only [engine, Net.engine] at q
  · split_ifs at q
    · have := watch_passed r q; exact this
    · have := settle_passed _ (mem_lawWith_sample.1 q).1; exact this
    · rw [mem_lawWith_pure.1 q]
  rcases e : (w.runs j)[i]?.filter fun _ => j.party ∉ C with _ | a <;> rw [e] at q
  · rw [mem_lawWith_pure.1 q]
  rw [Option.elim_some] at q
  rcases e' : a.wait with _ | v <;> rw [e'] at q
  · rw [mem_lawWith_pure.1 q]
  rw [Option.elim_some] at q
  by_cases u : w.Takes C j i a.dg v.1 x
  · rw [if_pos u] at q
    obtain ⟨_, -, q⟩ := mem_lawWith_seq.1 q
    split_ifs at q
    exacts [watch_passed r q, settle_passed _ (mem_lawWith_sample.1 q).1]
  · rw [if_neg u] at q; rw [mem_lawWith_pure.1 q]; rfl
/-- Only a fall or a pass changes the sessions without a state or the flag of the pass. -/
theorem served_keeps {s x} (a : ∀ i, x ≠ .fall i) (b : ∀ d, x ≠ .pass d) {w L S k l t} :
    ∀ r ∈ (lawWith g (Many.served (D := D) loads c n m s x ((w, L, S), k, l)) t).support,
      r.1.2.1.1.passed = w.passed ∧ ((∃ u ∈ r.1.2.1.2.2, u.2 = none) ↔ ∃ u ∈ S, u.2 = none) := fun r q => by
  rcases x with z | i | ⟨j, y⟩ | j | ⟨j, i, v, held⟩ | ⟨e, d⟩ | d | j
  · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; exact ⟨rfl, Iff.rfl⟩
  · exact (a i rfl).elim
  · rw [Many.served_within] at q
    rcases e : S[j]? with _ | ⟨d, u⟩ <;> rw [e] at q
    · rw [show r = _ from mem_lawWith_pure.1 q]; exact ⟨rfl, Iff.rfl⟩
    rw [Option.filter_some] at q
    split_ifs at q
    swap
    · rw [show r = _ from mem_lawWith_pure.1 q]; exact ⟨rfl, Iff.rfl⟩
    rcases u with _ | u <;> obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 q
    · exact ⟨rfl, Iff.rfl⟩
    refine ⟨rfl, fun ⟨v, p, o⟩ => ?_, fun ⟨v, p, o⟩ => ?_⟩
    · exact ⟨v, (List.mem_or_eq_of_mem_set p).resolve_right (by rintro rfl; cases o), o⟩
    · obtain ⟨i, p⟩ := List.mem_iff_getElem?.1 p
      have ne : j ≠ i := by rintro rfl; cases e.symm.trans p; cases o
      exact ⟨v, List.mem_of_getElem? ((List.getElem?_set_ne ne).trans p), o⟩
  · obtain ⟨y, p, rfl⟩ := mem_lawWith_map.1 q; exact ⟨engine_passed y p, Iff.rfl⟩
  · obtain ⟨y, p, rfl⟩ := mem_lawWith_map.1 q; exact ⟨engine_passed y p, Iff.rfl⟩
  · rw [Many.served_coin] at q
    split_ifs at q
    · obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 q; exact ⟨rfl, Iff.rfl⟩
    · rw [show r = _ from mem_lawWith_pure.1 q]; exact ⟨rfl, Iff.rfl⟩
  · exact (b d rfl).elim
  · rw [show r = _ from mem_lawWith_pure.1 q]; exact ⟨rfl, Iff.rfl⟩
end

/-! ## One move -/
abbrev Both (T N : ℕ) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (h : Seat N) :=
  (Sheet T N D F × Seatings N D) × Tosses N × Stat T N F c h × Answers
def shed (v : Both T N D F c h) : Layer T N D F × Tosses N × Stat T N F c h × Answers :=
  (((v.1.2.2.1, v.1.1.2.1, v.1.1.2.2.1), v.1.2.2.2, v.1.1.2.2.2), v.2)
variable (n m) in
def Clean (s : Crs (Far N h)) (a₀ : Real T N D F) (u : Stand T N D F × Tables N) (v : Both T N D F c h) : Prop :=
  ¬ v.1.1.1 ∧ ¬ v.1.2.1 ∧ (v.1.2.2.1.passed = true ↔ ∃ x ∈ v.1.1.2.2.1, x.2 = none) ∧ Many.Joined n m s a₀ u (shed v)
variable (loads c n h m) in
def both (s : Crs (Base N)) (x : Many.Move T N F) (v : Both T N D F c h) : PMF (x.Ans T N D F × Both T N D F c h) :=
  (lawWith (farther T N F c h) (joint loads c n h m s x v.1) v.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
theorem with_both {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (e : Coupled Rel 1 0 p p') :
    Coupled (fun a b => a ∈ p.support ∧ b ∈ p'.support ∧ Rel a b) 1 0 p p' :=
  with_left (NetBack.flip (with_left (NetBack.flip e) fun _ m => m)) fun _ m => m
theorem clean_step (fit : Plays.Fit T N h.party) (s : Crs (Far N h)) (a₀ : Real T N D F) (x : Many.Move T N F) (u) (v : Both T N D F c h)
    (e : Clean n m s a₀ u v) : Coupled (fun r r' => h.party ∈ r.2.1.2.1 ∨ r.1 = r'.1 ∧ Clean n m s a₀ r.2 r'.2) 1 0
      (under (ro (tables N)) (eager loads c n h m (string s) a₀) x u) (both loads c n h m (string s) x v) := by
  obtain ⟨⟨⟨bad, L, S, l⟩, lost, w, k⟩, v⟩ := v
  obtain ⟨good, kept, flag, joined⟩ := e
  have base := with_both (Many.joined_step (loads := loads) fit s a₀ x u _ joined)
  dsimp only [shed] at good kept flag base
  have lift {P : Many.Under T N F c h (x.Ans T N D F × Layer T N D F)} (f : _ → (x.Ans T N D F × Sheet T N D F) × Seatings N D)
      (one : Many.served loads c n m (string s) x ((w, L, S), k, l) = P) (two : lawWith (farther T N F c h)
        (joint loads c n h m (string s) x ((bad, L, S, l), lost, w, k)) v = lawWith (farther T N F c h) (f <$> P) v)
      (ok : ∀ r ∈ (under (ro (tables N)) (eager loads c n h m (string s) a₀) x u).support, ∀ y ∈ (lawWith (farther T N F c h) P v).support,
        h.party ∉ r.2.1.2.1 → Many.Joined n m s a₀ r.2 (y.1.2, y.2) → (f y.1).1.1 = y.1.1 ∧ Clean n m s a₀ r.2 (((f y.1).1.2, (f y.1).2), y.2)) :
      Coupled (fun r r' => h.party ∈ r.2.1.2.1 ∨ r.1 = r'.1 ∧ Clean n m s a₀ r.2 r'.2) 1 0
        (under (ro (tables N)) (eager loads c n h m (string s) a₀) x u) (both loads c n h m (string s) x (((bad, L, S, l), lost, w, k), v)) := by
    intro G G' le rel
    rw [both, two, lawWith_map, mean_map, mean_map]
    simp only [under, one] at base
    refine (base G (fun y => if ∃ z ∈ (lawWith (farther T N F c h) P v).support, (z.1.1, z.1.2, z.2) = y then
      G' ((f (y.1, y.2.1)).1.1, ((f (y.1, y.2.1)).1.2, (f (y.1, y.2.1)).2), y.2.2) else 1) le ?_).trans ?_
    · rintro r _ ⟨m₁, m₀, e⟩
      obtain ⟨y, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
      rw [if_pos ⟨y, m₂, rfl⟩]
      by_cases q : h.party ∈ r.2.1.2.1
      · exact rel _ _ (.inl q)
      obtain ⟨e₁, e₂⟩ := e.resolve_left q
      obtain ⟨o₁, o₂⟩ := ok r m₁ y m₂ q e₂
      exact rel _ _ (.inr ⟨e₁.trans o₁.symm, o₂⟩)
    · rw [mean_map]
      exact add_le_add_left (mul_le_mul_right (mean_mono _ fun y p => (if_pos ⟨y, p, rfl⟩).le) _) _
  obtain ⟨t, τ, τ', W, z, a, b, e₁, e₂, near, sound, e₃, tied, held⟩ := joined
  obtain ⟨⟨w₀, L₀, S₀⟩, X⟩ := u
  dsimp only [shed] at e₁ e₂ near e₃ tied held
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₃
  have same : k.fallen = L.toFinset := tied.fallen.trans held.fallen
  have safe : h.party ∉ L.toFinset := held.fallen ▸ tied.safe
  by_cases f : ∃ i, x = .fall i
  · obtain ⟨i, rfl⟩ := f
    by_cases q : Falls T N L i
    swap
    · refine lift (dressed (fun _ => bad) lost id) rfl (congrArg (lawWith _ · _) ?_) fun r _ y p _ j => ?_
      · rw [joint_fall, Many.served_fall, if_neg q, if_neg q]; rfl
      · rw [Many.served_fall, if_neg q] at p
        obtain rfl := mem_lawWith_pure.1 p
        exact ⟨rfl, good, kept, flag, j⟩
    by_cases own : i = h.party
    · refine Keygen.Whole.Mirror.of_left _ fun r p _ => .inl ?_
      obtain ⟨y, p₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 p
      obtain ⟨y₂, p₂, rest⟩ := mem_lawWith_seq.1 p₁
      obtain ⟨_, -, rest'⟩ := mem_lawWith_seq.1 rest
      rw [mem_lawWith_pure.1 rest']
      simp only [Many.planted, Many.plainly_fall, if_pos q] at p₂
      rw [mem_lawWith_pure.1 p₂]
      exact List.mem_append_right _ (own ▸ List.mem_singleton_self _)
    refine lift (fun r => ((r.1, bad ∨ r.2.2.2.getLast? = some none, r.2.1.2.1, r.2.1.2.2, r.2.2.2), lost, r.2.1.1, r.2.2.1)) rfl
      (congrArg (lawWith _ · _) ?_) fun r m₁ y₀ p₀ _ j => ?_
    · rw [joint_fall, Many.served_fall, if_pos q, if_pos q, Functor.map_map]
      simp only [own, false_and, or_false, List.getLast?_concat, Option.some.injEq]
    · rw [Many.served_fall, if_pos q] at p₀
      obtain ⟨y, p, rfl⟩ := mem_lawWith_map.1 p₀
      refine ⟨rfl, fun u => u.elim good fun u => ?_, kept, flag.trans ?_, j⟩
      · rw [List.getLast?_concat, Option.some.injEq] at u
        obtain ⟨_, _, _, _, _, a', _, -, -, -, -, e₃, tied', held'⟩ := j
        have grown : y.1.2.fallen = (L ++ [i]).toFinset := tied'.fallen.trans (held'.fallen.trans (congrArg List.toFinset (congrArg Prod.fst e₃).symm))
        have still : y.1.2.fallen = k.fallen := by
          simp only [Many.solo', Many.up, playing, if_neg (not_le.2 q.1), via_bind] at p
          obtain ⟨⟨_ | v, _⟩, -, p'⟩ := mem_lawWith_seq.1 p
          · rw [show y = _ from mem_lawWith_pure.1 p']
          · simp only [Option.elim_some, via_map] at p'
            obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 p'
            cases u
        exact q.2.1 (List.mem_toFinset.1 (same ▸ still ▸ grown ▸ List.mem_toFinset.2 (List.mem_append_right _ (List.mem_singleton_self _))))
      · simp only [List.mem_map, exists_exists_and_eq_and, Option.map_eq_none_iff]
  by_cases g : ∃ d, x = .pass d
  swap
  · have a' (i) : x ≠ .fall i := fun e => f ⟨i, e⟩
    have b' (d) : x ≠ .pass d := fun e => g ⟨d, e⟩
    refine lift (dressed (fun _ => bad) lost id) rfl (congrArg (lawWith _ · _) (joint_plain _ _ _ _ _ _ same x a' b')) fun r _ y p _ j => ?_
    obtain ⟨p₁, p₂⟩ := served_keeps a' b' y p
    exact ⟨rfl, good, kept, by dsimp only [dressed, id]; rw [p₁, p₂]; exact flag, j⟩
  obtain ⟨d, rfl⟩ := g
  by_cases q : d ∉ (S₀.map (masked h m)).map (·.1) ∧ w.Tagged L.toFinset .final d
  swap
  · refine lift (dressed (fun _ => bad) lost id) rfl (congrArg (lawWith _ · _) ?_) fun r _ y p _ j => ?_
    · rw [joint_pass _ _ _ _ _ _ same, Many.served_pass, if_neg q, if_neg q]; rfl
    · rw [Many.served_pass, if_neg q] at p
      obtain rfl := mem_lawWith_pure.1 p
      exact ⟨rfl, good, kept, flag, j⟩
  by_cases g : Target N h m d
  swap
  · refine lift (dressed (fun _ => bad) lost id) rfl (congrArg (lawWith _ · _) ?_) fun r _ y p _ j => ?_
    · rw [joint_pass _ _ _ _ _ _ same, if_pos q, if_neg g]
    · rw [Many.served_pass, if_pos q, if_neg g] at p
      obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 p
      refine ⟨rfl, good, kept, flag.trans ?_, j⟩
      simp only [dressed, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, reduceCtorEq, or_false]
  have tag : (h, .final, d) ∈ w₀.tags := near.tags ▸ q.2 h safe
  have unused : ¬ Many.Used h m S₀ := fun ⟨u, p, g'⟩ => q.1 (by
    obtain ⟨x, run, e⟩ := near.ended g tag
    obtain ⟨x', run', e'⟩ := near.ended g' (held.state u p g').2
    cases run.symm.trans run'
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem p, e'.symm.trans e⟩)
  have free : ¬ ∃ u ∈ S₀.map (masked h m), u.2 = none := fun ⟨_, p₀, o⟩ => by
    obtain ⟨u, p, rfl⟩ := List.mem_map.1 p₀
    exact unused ⟨u, p, by_contra fun n => by simp [masked, n] at o⟩
  obtain rfl : b = false := Bool.eq_false_iff.2 fun f => unused (held.used.1 f)
  subst e₂
  refine lift (dressed (fun _ => bad) lost fun w => { w with passed := true }) rfl ?_ fun r _ y p _ j => ?_
  · rw [joint_pass _ _ _ _ _ _ same, Many.served_pass, if_pos q, if_pos q, if_pos g, if_pos g]
    have ok : Target N h m d ∧ ¬ w.passed ∧ w.Tagged k.fallen .final d := ⟨g, fun p => free (flag.1 p), same ▸ q.2⟩
    simp only [serving, if_pos ok, lawWith_map, Many.law_up, static]
    erw [lawWith_call, near.passes fit.2.1 g tag]
    simp only [PMF.pure_map, free, or_false, reduceCtorEq, dressed]
  · rw [Many.served_pass, if_pos q, if_pos g] at p
    obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 p
    obtain ⟨t, τ, τ', W, z, a, b, e₁, e₂, near, rest⟩ := j
    exact ⟨rfl, good, kept, ⟨fun _ => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩, fun _ => rfl⟩,
      t, τ, τ', W, z, a, b, e₁, e₂, ⟨near.link, near.tags, near.runs, near.len, near.nonce, near.rest⟩, rest⟩
end Graupel.Adaptive.Keygen.ManyBack.Part
