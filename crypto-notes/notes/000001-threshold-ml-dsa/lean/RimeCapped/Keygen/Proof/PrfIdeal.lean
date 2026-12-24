import RimeCapped.Keygen.Proof.PrfReal
open Common.Hop
noncomputable section
namespace RimeCapped.Keygen.Hops.Prf
open Classical Function Shared.Games Shared.GamesRime Common RimeCapped.Keygen.Hops.Kem
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type} (C' : PieceSet G) (ld : Party G)
abbrev Both (T : Signer G) : (Ora T ⊕ Cell G) ⊕ HiddenKey G × Use → Type := Two (Below T) fun c : HiddenKey G × Use => c.2.Ans
abbrev lawBoth (T : Signer G) : (z : (Ora T ⊕ Cell G) ⊕ HiddenKey G × Use) → PMF (Both T z) := laws (lawBelow T) fun c => c.2.law
def randomHost {ι : Type} (c : ι × Use) (u : Unit) : Prog (ι × Use) (fun c => c.2.Ans) (c.2.Ans × Unit) := (·, u) <$> call c
theorem prfs_false (ι : Type) [Fintype ι] (F : Prf) : prfs ι F false = .on (V := fun c : ι × Use => c.2.Ans) (fun c => c.2.law)
    (pure ((), ())) randomHost fun b _ => pure b := by
  simp only [prfs, Hop.box, decide_true, Bool.and_true]; rfl
theorem map_left {γ : Type} {p : PMF α} {p' : PMF β} {f : α → γ} {Rel : γ → β → Prop} (h : Cpl p p' fun a b => Rel (f a) b) :
    Cpl (p.map f) p' Rel := fun F F' u => by rw [avg_map]; exact h _ _ fun a b s => u _ _ s
def turned : (y : HiddenKey G × Use ⊕ Ora T ⊕ Cell G) → Prog _ (Both T) (Two (fun c : HiddenKey G × Use => c.2.Ans) (Below T) y)
  | .inl c => call (Sum.inr c) | .inr z => call (Sum.inl z)
theorem serve_turned (p : PrfLow T α) : p.serve (Hop.under (Below T) randomHost) () = (·, ()) <$> p.via turned := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask y k ih =>
    rcases y with c | z
    · exact congrArg (Prog.ask (Sum.inr c)) (funext ih)
    · exact congrArg (Prog.ask (Sum.inl z)) (funext ih)
def spot : (z : Ora T ⊕ Cell G) → (y : (Ora T ⊕ Cell G) ⊕ HiddenKey G × Use) × (Both T y → Below T z)
  | .inr (.own a u) => if h : Honest a then ⟨.inr (.inl ⟨a, h⟩, u), id⟩ else ⟨.inl (.inr (.own a u)), id⟩
  | .inr (.both a j u) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then ⟨.inr (.inr (.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩), u), id⟩
      else ⟨.inl (.inr (.both a j u)), id⟩
  | z => ⟨.inl z, id⟩
def moved : Route T (Both T) := fun z => (spot z).2 <$> call (spot z).1
def back : (Ora T ⊕ Cell G) ⊕ HiddenKey G × Use → Ora T ⊕ Cell G
  | .inl z => z | .inr (.inl a, u) => .inr (.own a u) | .inr (.inr (.inl x), u) => .inr (.both x.1.1 x.1.2 u) | .inr (.inr (.inr _), _) => .inr .si
def Strung : (Ora T ⊕ Cell G) ⊕ HiddenKey G × Use → Prop | .inr (.inr (.inr _), _) => True | _ => False
theorem spot_facts (z : Ora T ⊕ Cell G) : back (spot z).1 = z ∧ (lawBoth T (spot z).1).map (spot z).2 = lawBelow T z ∧
    ¬ Strung (spot z).1 ∧ (toRandom z).via turned = moved z := by
  unfold moved
  rcases z with z | z
  · exact ⟨rfl, PMF.map_id _, id, rfl⟩
  cases z
  case own a u =>
    by_cases h : Honest a
    · rw [show spot (T := T) (.inr (.own a u)) = _ from dif_pos h, show toRandom (T := T) (.inr (.own a u)) = _ from dif_pos h]
      exact ⟨rfl, PMF.map_id _, id, rfl⟩
    · rw [show spot (T := T) (.inr (.own a u)) = _ from dif_neg h, show toRandom (T := T) (.inr (.own a u)) = _ from dif_neg h]
      exact ⟨rfl, PMF.map_id _, id, rfl⟩
  case both a j u =>
    by_cases h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j
    · rw [show spot (T := T) (.inr (.both a j u)) = _ from dif_pos h, show toRandom (T := T) (.inr (.both a j u)) = _ from dif_pos h]
      exact ⟨rfl, PMF.map_id _, id, rfl⟩
    · rw [show spot (T := T) (.inr (.both a j u)) = _ from dif_neg h, show toRandom (T := T) (.inr (.both a j u)) = _ from dif_neg h]
      exact ⟨rfl, PMF.map_id _, id, rfl⟩
  all_goals exact ⟨rfl, PMF.map_id _, id, rfl⟩
theorem moved_keeps (p : Low T Bool) : lazy (lawBoth T) (p.via moved) (fun _ => none) = lazy (lawBelow T) p fun _ => none :=
  Moment.tables.1 _ _ _ _ _ _ _ (fun z => (spot z).1) (fun z => (spot z).2) p
    (LeftInverse.injective (g := back) fun z => (spot_facts z).1) fun z => (spot_facts z).2.1
theorem moved_avoids (p : Low T α) : Avoids Strung (p.via moved) :=
  avoids_via (fun z => (avoids_map _).2 (avoids_call (spot_facts z).2.2.1)) p
theorem leaves_via {Z' : Type} {V' : Z' → Type} {P : α → Prop} {p : Prog Z V α} (r : (z : Z) → Prog Z' V' (V z)) (h : Leaves P p) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (p := r z) (leaves_true _) fun v _ => ih v (h v)
def label (sid : Dig) (r : Fin 64) : Prog _ (Both T) Dig := call (Sum.inl (Sum.inl (Ora.h (.piece sid C' r))))
def label' (sid : Dig) (r : Fin 64) : Prog _ (Both T) Dig := call (Sum.inl (Sum.inl (Ora.h (.check sid C' r))))
def drawn : (x : Op T) → Box' T → Prog _ (Both T) (x.Reply × Box' T) := withTries ld (fun x s => (answer C' ld 10 x s).via moved)
  fun _ sid => triesBy (G := G) (label C' sid) (label' C' sid) (fun _ => sample (unif Strings)) (fun _ => sample (unif Tape)) (List.finRange 64) [] []
/-- The cells of the hidden piece's key at labels outside the list are empty. -/
def Unused (U : Tab (Both T)) (used : List Dig) : Prop :=
  ∀ x ∉ used, U (.inr (.inr (.inr ()), .piece x)) = none ∧ U (.inr (.inr (.inr ()), .check x)) = none
theorem Unused.keep {U U' : Tab (Both T)} {used} (f : Unused U used) (d : ∀ z, Strung z → U' z = U z) : Unused U' used := fun x n =>
  ⟨(d (.inr (.inr (.inr ()), .piece x)) trivial).trans (f x n).1, (d (.inr (.inr (.inr ()), .check x)) trivial).trans (f x n).2⟩
theorem Unused.write {U : Tab (Both T)} {used} (f : Unused U used) {u : Use} {x : Dig} (e : u = .piece x ∨ u = .check x) (v) :
    Unused (@update _ _ (fun _ _ => propDecidable _) U (.inr (.inr (.inr ()), u)) v) (x :: used) := fun y n => by
  have ne : y ≠ x := fun q => n (q ▸ List.mem_cons_self)
  have k := f y fun q => n (List.mem_cons_of_mem _ q)
  rcases e with rfl | rfl
  · exact ⟨(Moment.upd_ne (by simp [ne])).trans k.1, (Moment.upd_ne (by simp)).trans k.2⟩
  · exact ⟨(Moment.upd_ne (by simp)).trans k.1, (Moment.upd_ne (by simp [ne])).trans k.2⟩
theorem off_write {U U' : Tab (Both T)} (o : Off Strung U U') (u : Use) (v) :
    Off Strung (@update _ _ (fun _ _ => propDecidable _) U (.inr (.inr (.inr ()), u)) v) U' := fun z n =>
  (Moment.upd_ne fun q : z = _ => n (by rw [q]; trivial)).trans (o z n)
theorem strings_fresh (sid : Dig) (l used seen) {U U' : Tab (Both T)} (o : Off Strung U U') (f : Unused U used) :
    Cpl (lazyT (lawBoth T) (triesBy (G := G) (label C' sid) (label' C' sid) (fun x => call (Sum.inr (Sum.inr (Sum.inr ()), Use.piece x)))
        (fun x => call (Sum.inr (Sum.inr (Sum.inr ()), Use.check x))) l used seen).run U)
      (lazyT (lawBoth T) (triesBy (G := G) (label C' sid) (label' C' sid) (fun _ => sample (unif Strings)) (fun _ => sample (unif Tape))
        l used seen).run U') fun a b => a.1 = b.1 ∧ Off Strung a.2 b.2 := by
  induction l generalizing used seen U U' with
  | nil => exact .pure ⟨rfl, o⟩
  | cons r l ih =>
    simp only [triesBy_cons, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim, lazyT_bind]
    refine (off (S := Strung) (p := label C' sid r) (avoids_call id) o).bind fun a b ⟨e, o', d⟩ => ?_
    rw [← e]
    by_cases c : a.1 ∈ used
    · rw [if_pos c, if_pos c]; exact .pure ⟨rfl, o'⟩
    rw [if_neg c, if_neg c]
    have f₁ := f.keep fun z n => (d z n).1
    change Cpl (lazyT _ (.ask (Sum.inr (Sum.inr (Sum.inr ()), Use.piece a.1)) _) _) (PMF.bind _ _) _
    rw [lazyT_ask_none _ (f₁ _ c).1]
    refine .same _ fun y => ?_
    have o₂ := off_write o' (.piece a.1) (some y)
    have f₂ := f₁.write (.inl rfl) (some y)
    change Cpl (lazyT _ (after _ (G.draw y)).run _) (lazyT _ (after _ (G.draw y)).run _) _
    cases G.draw y
    · exact .pure ⟨rfl, o₂⟩
    simp only [after, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim, lazyT_bind]
    refine (off (S := Strung) (p := label' C' sid r) (avoids_call id) o₂).bind fun a' b' ⟨e', o₃, d'⟩ => ?_
    rw [← e']
    by_cases c' : a'.1 ∈ a.1 :: used
    · rw [if_pos c', if_pos c']; exact .pure ⟨rfl, o₃⟩
    rw [if_neg c', if_neg c']
    have f₃ := f₂.keep fun z n => (d' z n).1
    change Cpl (lazyT _ (.ask (Sum.inr (Sum.inr (Sum.inr ()), Use.check a'.1)) _) _) (PMF.bind _ _) _
    rw [lazyT_ask_none _ (f₃ _ c').2]
    refine .same _ fun y' => ?_
    change Cpl (lazyT _ (passed r seen _ _ (G.samples y')).run _) (lazyT _ (passed r seen _ _ (G.samples y')).run _) _
    simp only [passed]; split_ifs
    · exact .pure ⟨rfl, off_write o₃ (.check a'.1) (some y')⟩
    · exact ih _ _ (off_write o₃ (.check a'.1) (some y')) (f₃.write (.inr rfl) (some y'))
theorem stepped_piece {lv : ℕ} {s s' : Box' T} {x : Op T} (u : Stepped ld lv s x s') (n : x ≠ .tries) : s'.piece = s.piece ∧ (s.lost → s' = s) := by
  rcases u with rfl | ⟨l, -, rfl | u⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun e => (l e).elim⟩
  refine ⟨?_, fun e => (l e).elim⟩
  cases x
  case tries => exact (n rfl).elim
  case send => exact u.1.piece
  case take => exact u.1.piece
  case star => rw [u.1]
  all_goals exact u.piece
theorem prf_ne {x : Op T} (n : x ≠ .tries) (s : Box' T) : (prfAnswer C' ld x s).via turned = (answer C' ld 10 x s).via moved := by
  have e : prfAnswer C' ld x s = (answer C' ld 10 x s).via toRandom := by cases x <;> first | rfl | exact (n rfl).elim
  rw [e, Kem.via_via]; exact congrArg (Prog.via · _) (funext fun z => (spot_facts z).2.2.2)
theorem le_drawn [Fintype (HiddenKey G)] (c : Win T) (B : Caller T) : (prfs (HiddenKey G) G.W.prf false).chance ((toPrf T c C' ld).run B) ≤
    (Game.on (lawBoth T) ((boxFirst T).via moved) (drawn C' ld) fun a s => (boxLast c a s).via moved).chance B := by
  rw [prfs_false, comp_on]
  refine on_tab (fun s U t U' => s.1 = t ∧ Off Strung U U' ∧ (t.lost ∨ t.piece ≠ none ∨ Unused U []))
    ?_ ?_ ?_ B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr (.inr fun _ _ => ⟨rfl, rfl⟩)⟩
  · rintro x ⟨s, ⟨⟩⟩ U _ U' ⟨rfl, o, i⟩
    change Box' T at s; change Tab (Both T) at U U'
    simp only [Law.nest, toPrf, serve_turned]
    erw [lazyT_map, lazyT_map]
    refine map_left (map_left ?_)
    by_cases n : x = .tries
    swap
    · rw [prf_ne C' ld n, drawn, withTries_ne _ _ _ n]
      refine ((off (moved_avoids _) o).left (leaves_of_path (leaves_via moved (answer_steps C' ld 10 s x)))).mono
        fun r r' ⟨⟨a, b, d⟩, f⟩ => ⟨a ▸ rfl, a ▸ rfl, b, ?_⟩
      have f := stepped_piece ld f n
      change r'.1.2.lost ∨ r'.1.2.piece ≠ none ∨ Unused r.2 []
      rw [← a]
      exact i.imp (fun l => (f.2 l).symm ▸ l) (.imp (fun q => f.1.symm ▸ q) fun q => q.keep fun z n => (d z n).1)
    subst n
    simp only [drawn, withTries, prfAnswer, triesWith]
    split_ifs with l
    · exact .pure ⟨rfl, rfl, o, i⟩
    split
    swap
    · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
    rename_i m y pi _ _
    rw [Hop.via_map, lazyT_map, lazyT_map, triesBy_via]
    refine Cpl.map ((strings_fresh C' y.2.2.1 _ [] [] o ((i.resolve_left fun u => l (.inl u)).resolve_left fun u => u pi)).mono
      fun r r' ⟨a, b⟩ => ?_)
    rw [← a]
    cases r.1
    · exact ⟨rfl, rfl, b, .inl rfl⟩
    · exact ⟨rfl, rfl, b, .inr (.inl nofun)⟩
  · rintro a ⟨s, ⟨⟩⟩ U _ U' ⟨rfl, o, -⟩
    change Box' T at s; change Tab (Both T) at U U'
    simp only [toPrf, serve_turned, side_via]
    erw [bind_map_left]
    rw [last_via (ρ := fun z => turned (.inr z)) (ρ' := moved) fun _ => rfl]
    exact (congrArg (lazy _ · U true) (bind_pure _)).trans_le (off_last (moved_avoids _) o)
theorem draws_le (g : (z : _) → Both T z) (lab lab' : Fin 64 → Prog _ (Both T) Dig) (l used seen) :
    Cpl (fixed g (triesBy (G := G) lab lab' (fun _ => sample (unif Strings)) (fun _ => sample (unif Tape)) l used seen).run) (pieceLaw G l seen)
      fun a b => a = none ∨ a = some b := by
  induction l generalizing used seen with
  | nil => exact .pure (.inr rfl)
  | cons r l ih =>
    simp only [triesBy_cons, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim, fixed_bind]
    rw [← PMF.bind_const (fixed g (lab r)) (pieceLaw G (r :: l) seen)]
    refine .same _ fun x => ?_
    split_ifs
    · exact .all _ _ fun a e _ => .inl ((PMF.mem_support_pure_iff ..).1 e)
    change Cpl (PMF.bind _ _) (PMF.bind (PMF.map _ _) _) _
    rw [PMF.bind_map]
    refine .same _ fun y => ?_
    change Cpl (fixed g (after _ (G.draw y)).run) _ _
    rw [comp_apply]
    cases G.draw y
    · exact .pure (.inr rfl)
    simp only [after, OptionT.run_bind, OptionT.run_lift, Option.elimM, LawfulMonad.bind_assoc, pure_bind, Option.elim, fixed_bind]
    rw [← PMF.bind_const (fixed g (lab' r)) (PMF.bind (PMF.map _ _) _)]
    refine .same _ fun x' => ?_
    split_ifs
    · exact .all _ _ fun a e _ => .inl ((PMF.mem_support_pure_iff ..).1 e)
    change Cpl (PMF.bind _ _) (PMF.bind (PMF.map _ _) _) _
    rw [PMF.bind_map]
    refine .same _ fun y' => ?_
    change Cpl (fixed g (passed r seen _ _ (G.samples y')).run) _ _
    rw [comp_apply]
    simp only [passed]; split_ifs
    · exact .pure (.inr rfl)
    · exact ih _ _
theorem drawn_le (n : ∀ x, Countable (T.A x)) (c : Win T) (B : Caller T) :
    (Game.on (lawBoth T) ((boxFirst T).via moved) (drawn C' ld) fun a s => (boxLast c a s).via moved).chance B ≤ (boxed C' ld 10 T c).chance B := by
  have : ∀ z, Countable (Both T z) := fun z => by
    rcases z with z | ⟨_, u⟩
    · exact count_below n z
    · cases u <;> infer_instance
  rw [boxed_eq, ← on_via moved moved_keeps]
  refine on_bad _ Eq (fun s => s.lost ∧ ¬ s.won) (fun x s b => ?_) (fun a s b => ?_) (fun g => (Cpl.refl _).mono fun a _ e => e ▸ ⟨rfl, rfl⟩)
    ?_ (fun g a s t e => e ▸ le_rfl) B
  · by_cases n : x = .tries
    · subst n; simp only [drawn, withTries, triesWith, b.1, true_or, ↓reduceIte]; exact b
    · rw [drawn, withTries_ne _ _ _ n]
      exact leaves_via _ (leaves_mono (answer_steps C' ld 10 s x) fun r u => ((stepped_piece ld u n).2 b.1).symm ▸ b)
  · simp only [boxLast, b.1, b.2, ↓reduceIte]; rfl
  rintro g x s _ rfl
  by_cases n : x = .tries
  swap
  · rw [drawn, withTries_ne _ _ _ n]; exact (Cpl.refl _).mono fun a _ e => e ▸ .inr ⟨rfl, rfl⟩
  subst n
  rw [tries_ten]
  simp only [drawn, withTries, triesWith]
  split_ifs with l
  · exact .pure (.inr ⟨rfl, rfl⟩)
  split
  swap
  · exact .pure (.inr ⟨rfl, rfl⟩)
  rw [Hop.via_map, fixed_map, fixed_map]
  refine Cpl.map ?_
  change Cpl _ (PMF.map some _) _
  refine fun F F' u => ?_
  rw [avg_map]
  refine draws_le g _ _ _ _ _ _ _ fun a b e => u _ _ ?_
  revert a b e
  rintro _ b (rfl | rfl)
  · exact .inl ⟨rfl, fun u => l (.inr u)⟩
  · exact .inr ⟨rfl, rfl⟩
end RimeCapped.Keygen.Hops.Prf
