import Adaptive.Tables.Proof.CellTie
/-! # Many challenges under one bit, by hybrids -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open scoped ENNReal
variable {K G : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} {ι : Type} [Fintype ι] (E : Env G RG)
  (D : M.EK × (ι → M.CT) × (ι → K) → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) Prop)

/-- The chance of acceptance on given coins, with uniform keys at the first m challenges. -/
def mixedAt (m : ℕ) (sd : M.Sd) (cn : ι → M.Cn) (u : ι → K) : ℝ≥0∞ :=
  E.law ((D ((M.gen sd).1, fun l => (M.enc (M.gen sd).1 (cn l)).1, fun l => if (Fintype.equivFin ι l : ℕ) < m then u l else
    (M.enc (M.gen sd).1 (cn l)).2)).via (oracleC (M.gen sd).2 fun l => (M.enc (M.gen sd).1 (cn l)).1)) True
def mixedAll (m : ℕ) : ℝ := (∑' sd, unif M.Sd sd * ∑' cn, unif (ι → M.Cn) cn * ∑' u, unif (ι → K) u * mixedAt E D m sd cn u).toReal
theorem many_eq (real : Bool) : M.many ι E D real = mixedAll E D (if real then 0 else Fintype.card ι) := by
  rw [many, Env.Pr, mixedAll]
  simp only [law_draw, PMF.bind_apply]
  refine congrArg _ (tsum_congr fun sd => congrArg _ (tsum_congr fun cn => congrArg _ (tsum_congr fun u => congrArg _ ?_)))
  cases real
  · simp only [mixedAt, Bool.false_eq_true, if_false, Fin.is_lt, if_true]; rfl
  · simp only [mixedAt, if_true, Nat.not_lt_zero, if_false]; rfl
theorem plays_step (j : ι) (real : Bool) :
    plays E (M.step D j) real = mixedAll E D (Fintype.equivFin ι j + if real then 0 else 1) := by
  rw [plays, Env.Pr, mixedAll]
  simp only [step, Prog.via, law_draw, PMF.bind_apply]
  refine congrArg _ (tsum_congr fun sd => congrArg _ ?_)
  rw [← sum_update j]
  refine tsum_congr fun c₀ => congrArg _ ?_
  rw [wswap]
  refine tsum_congr fun cn => congrArg _ ?_
  rw [← sum_update j]
  refine tsum_congr fun u₀ => congrArg _ (tsum_congr fun u => congrArg _ ?_)
  have ct : update (fun l => (M.enc (M.gen sd).1 (cn l)).1) j (M.enc (M.gen sd).1 c₀).1 =
      fun l => (M.enc (M.gen sd).1 (update cn j c₀ l)).1 := funext fun l => by by_cases h : l = j <;> simp [h]
  have ks : (fun l => if l = j then (if real = true then (M.enc (M.gen sd).1 c₀).2 else u₀) else
      if Fintype.equivFin ι l < Fintype.equivFin ι j then u l else (M.enc (M.gen sd).1 (cn l)).2) =
      fun l => if (Fintype.equivFin ι l : ℕ) < Fintype.equivFin ι j + (if real then 0 else 1) then update u j u₀ l else
        (M.enc (M.gen sd).1 (update cn j c₀ l)).2 := funext fun l => by
    by_cases h : l = j
    · cases real <;> simp [h]
    · have ne : (Fintype.equivFin ι l : ℕ) ≠ Fintype.equivFin ι j := fun w => h ((Fintype.equivFin ι).injective (Fin.ext w))
      rw [if_neg h, update_of_ne h, update_of_ne h]
      refine if_congr ?_ rfl rfl
      rw [Fin.lt_def]; cases real <;> simp <;> omega
  rw [via_via, ct, ks, mixedAt]
  congr 3
  funext y
  cases y with
  | inl y => exact (via_call _ _).trans rfl
  | inr y =>
    simp only [oracleC]
    split_ifs with h
    · rfl
    · rw [via_call, oracle, if_neg fun w => h ⟨j, by rw [w, update_self]⟩]; rfl
omit [Fintype K] [Nonempty K] [Fintype ι] in
theorem serve_via' {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    Prod.fst <$> p.serve (fun x (_ : Unit) => (·, ()) <$> g x) () = p.via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih =>
    simp only [Prog.serve, Prog.via, Law.map_eq, Law.bind_assoc, Prog.bind] at ih ⊢
    exact congrArg _ (funext fun r => ih r)
theorem shadow_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs} (g : (x : Q) → Prog Q' R' (R x)) (t : Tree S Q R α) (ψ) :
    (t.shadow ψ).via g = (t.serve (fun x (_ : Unit) => (·, ()) <$> g x) (fun a _ => .ret a) ()).shadow ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b ψ)
  | ask x k ih => simp only [Tree.serve, shadow_after, Law.map_bind, shadow_ask, Prog.via, ih]
  | act k op f ih => exact congrArg (Prog.draw _) (funext fun b => ih b _)
  | layer l f k ih => simp only [Tree.serve, Tree.shadow, every, via_bind, via_map, via_each, serve_via', ih]
def refuse (ct : ι → M.CT) : (y : G ⊕ M.CT) → Prog (G ⊕ M.CT) (Two RG fun _ => Option K) (Two RG (fun _ => Option K) y)
  | .inl y => call (Sum.inl y)
  | .inr y => if ∃ l, y = ct l then pure none else call (Sum.inr y)
theorem chybrid : CHybrid := by
  intro K G RG _ _ M ι _ E
  refine ⟨⟨fun D => ?_, fun γ p D j => ?_⟩, fun Z β V ν P B j => ⟨fun i => ?_, fun a q d h => ⟨h.1, fun i cn _ u _ => ?_⟩, fun N hN i cn _ u _ => ?_⟩⟩
  · rw [many_eq, many_eq, Finset.sum_congr rfl fun j _ => cca_eq (M.step D j)]
    simp only [plays_step, if_true, Bool.false_eq_true, if_false, add_zero]
    rw [(Fintype.equivFin ι).sum_comp fun l => mixedAll E D l - mixedAll E D (l + 1),
      Fin.sum_univ_eq_sum_range fun l => mixedAll E D l - mixedAll E D (l + 1), Finset.sum_range_sub']
  · have one (real) : plays E (M.step (fun i => .draw p fun m => D m i) j) real = plays E (fun i => .draw p fun m => M.step (D m) j i) real := by
      refine congrArg (fun μ : PMF Prop => (μ True).toReal) (congrArg (PMF.bind _) (funext fun e => congrArg (PMF.map _) ?_))
      refine congrArg (PMF.bind _) (funext fun sd => congrArg (PMF.bind _) (funext fun cn => congrArg (PMF.bind _) (funext fun u => ?_)))
      simp only [step, Prog.via, lawWith]
      exact (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)
    exact (cca_eq _).trans ((congrArg₂ (· - ·) (one true) (one false)).trans (cca_eq _).symm)
  · refine congrArg (Prog.draw _) (funext fun cn => congrArg (Prog.draw _) (funext fun u => ?_))
    change Prog.via (refuse _) (P <$> aside ν _) = P <$> aside ν _
    rw [via_map, aside_via, Attacker.shadow, shadow_via]
    refine congrArg (fun h => P <$> aside ν ((Tree.serve h _ _ ()).shadow _)) (funext fun x => funext fun _ => congrArg _ ?_)
    rcases x with (y | y) | z
    · rfl
    · simp only [beside', refuse]; split_ifs <;> rfl
    · rfl
  · refine caps_serve _ (h.2 _) (fun f s hf => plain_served (k := 1) (fun x _ hx => ?_) hf s) ()
    rcases x with (y | y) | z
    · exact ⟨call (Sum.inl (Sum.inl y)), ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
    · exact absurd hx Bool.false_ne_true
    · exact ⟨call (Sum.inr z), ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩
  · dsimp only
    generalize update (fun l => (M.enc i.1 (cn l)).1) j i.2.1 = ct
    have := hN (i.1, ct, fun l => if l = j then i.2.2 else if Fintype.equivFin ι l < Fintype.equivFin ι j then u l else (M.enc i.1 (cn l)).2)
    generalize B.tree _ = p at this
    clear hN
    induction p generalizing N with
    | ret a => trivial
    | draw p k ih => exact fun b hb => ih b _ (this b hb)
    | ask x k ih =>
      rcases x with (y | y) | z
      · exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
      · simp only [Tree.serve]
        split_ifs
        · exact Law.calls_mono (ih none _ (this.2 none)) (Nat.sub_le _ _)
        · exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
      · exact ⟨this.1, fun r => ih r _ (this.2 r)⟩
    | act m op k ih => exact fun o ho => ih o _ (this o ho)
    | layer l f k ih => exact ih _ this
variable {α Z : Type} (C : M.Cells)
omit [Fintype K] [Nonempty K] in
theorem fill_serve (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (c : M.Call G) (s : M.State) :
    (C.fill c).serve (plain pt RG) (C.whole s) =
      Prod.map id C.whole <$> (plain (fun s => pt (C.whole s)) RG) c s := by
  have all (l : List M.E) (s : M.State) : (Cells.askAll l).serve (plain pt RG) s =
      .ret ((), { s with seen := s.seen ∪ {e | e ∈ l} }) := by
    induction l generalizing s with
    | nil => simp [Cells.askAll, Prog.serve]
    | cons e l ih => exact (ih _).trans (congrArg (fun x => Prog.ret ((), { s with seen := x })) (by ext; simp; tauto))
  cases c with
  | hash p x =>
    simp only [Cells.fill, call, Prog.serve, host]; rw [show (C.whole s).Allows p x = s.Allows p x from rfl]; split_ifs <;> rfl
  | «open» b c =>
    simp only [Cells.fill, call, Prog.serve, host]; rw [show (C.whole s).pub = s.pub from rfl]
    cases pickOne fun e => M.dest e = b ∧ s.pub.2 e = c <;> rfl
  | sender e =>
    rw [Cells.fill, Law.serve_bind, all]
    refine congrArg (fun x => Prog.ret (s.coins.2 e, { s with seen := x })) ?_
    ext e'; simp [Cells.whole]; constructor
    · rintro (h | h); exacts [.inr h, .inl h.symm]
    · rintro (h | h); exacts [.inr h.symm, .inl h]
  | receiver b =>
    refine congrArg (fun x => Prog.ret (s.coins.1 b, { s with seen := x })) ?_
    ext e'; simp only [Cells.whole, Set.mem_union, Set.mem_ofPred_eq]; constructor
    · rintro (⟨e, h, u⟩ | h); exacts [⟨e, .inl h, u⟩, ⟨e', .inr h, rfl⟩]
    · rintro ⟨e, h | h, u⟩; exacts [.inl ⟨e, h, u⟩, .inr (by rw [C.dest_cell, ← u, ← C.dest_cell, h])]
  | other y => rfl
omit [Fintype K] [Nonempty K] in
theorem opening_chance (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (A : M.Player RG α) (P) :
    Box.chance (fun s => pt (C.whole s)) E A P = Box.chance pt E (C.opening A) P := by
  have key (p : Prog (M.Call G) (Call.Reply M RG) α) (s : M.State) : (p.via C.fill).serve (plain pt RG) (C.whole s) =
      Prod.map id C.whole <$> p.serve (plain (fun s => pt (C.whole s)) RG) s := by
    induction p generalizing s with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
    | ask x k ih =>
      rw [Prog.via, Law.serve_bind, fill_serve, Law.map_bind]
      exact (congrArg (Prog.bind (plain (fun s => pt (C.whole s)) RG x s)) (funext fun r => ih r.1 r.2)).trans (Law.bind_assoc _ _ _).symm
  refine congrArg (fun p => Textbook.pr (E.law (aside _ p)) P) (congrArg (Prog.draw _) (funext fun z => ?_))
  have e : C.whole (start z) = start z := by simp [Cells.whole, start, deal]
  have := key (A.shadow (start z).pub) (start z)
  rw [e, Attacker.shadow, shadow_via] at this
  change Prog.bind _ _ = Prog.bind (Prog.serve _ (Tree.shadow _ _) (start z)) _
  exact ((congrArg (Prog.bind · fun r => .ret r.1) this).trans (Law.map_bind _ _ _)).symm
omit [Fintype K] [Nonempty K] in
theorem ask_all (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) {S : Regs} {β : Type} (w) (l : List M.E) (s : M.State)
    (k : Unit → Tree S (M.Call G) (Call.Reply M RG) α) (fin : α → M.State → Prog (G ⊕ Z) (Two RG fun _ => M.Y) β) :
    Weak.weak (plain pt RG) fin hiddenCall (fun _ _ => False) w (after (Cells.askAll l) k) s =
      Weak.weak (plain pt RG) fin hiddenCall (fun _ _ => False) w (k ()) { s with seen := s.seen ∪ {e | e ∈ l} } := by
  induction l generalizing s with
  | nil => simp [Cells.askAll, after]
  | cons e l ih =>
    simp only [Cells.askAll, after, Weak.weak]
    rw [if_neg fun ⟨_, _, u⟩ => u, if_neg id]
    refine (ih _).trans (congrArg _ (congrArg (fun x => { s with seen := x }) (by ext; simp; tauto)))
omit [Fintype K] [Nonempty K] in
theorem tested_opens {ε : Type} (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) {S : Regs} (a : G → Bool) (w)
    (H : (y : G ⊕ Z) → ε → PMF (Two RG (fun _ => M.Y) y × ε)) (t : Tree S (M.Call G) (Call.Reply M RG) α) (q d h)
    (ht : t.Caps strings (Law.Plain (queried a) · 1) q d h) (s ψ e) :
    lawWith H ((Weak.weak (plain (fun s => pt (C.whole s)) RG) (fun a _ => .ret a) C.covered (fun _ _ => False) w t s).shadow ψ) e =
    lawWith H ((Weak.weak (plain pt RG) (fun a _ => .ret a) hiddenCall (fun _ _ => False) w
      (t.serve (fun c (_ : Unit) => (·, ()) <$> C.fill c) (fun a _ => .ret a) ()) (C.whole s)).shadow ψ) e := by
  have bind {γ δ : Type} (p : PMF γ) {f g : γ → PMF δ} (u : ∀ b ∈ p.support, f b = g b) : p.bind f = p.bind g := by
    ext y; simp only [PMF.bind_apply]
    exact tsum_congr fun b => by by_cases hb : p b = 0; exacts [by simp [hb], by rw [u b hb]]
  induction t generalizing s ψ e q d h with
  | ret a => rfl
  | draw p k ih => exact bind p fun b hb => ih b _ _ _ (ht b hb) s ψ e
  | act m op k ih => exact bind _ fun i _ => ih i _ _ _ (ht.2 i) s _ e
  | ask c k ih =>
    have gen (hc : C.fill (RG := RG) c = call c) : lawWith H ((Weak.weak (plain (fun s => pt (C.whole s)) RG) (fun a _ => .ret a) C.covered
        (fun _ _ => False) w (.ask c k) s).shadow ψ) e = lawWith H ((Weak.weak (plain pt RG) (fun a _ => .ret a) hiddenCall (fun _ _ => False) w
        ((Tree.ask c k).serve (fun c (_ : Unit) => (·, ()) <$> C.fill c) (fun a _ => .ret a) ()) (C.whole s)).shadow ψ) e := by
      have fs := fill_serve C pt (RG := RG) c s
      rw [hc] at fs
      have fs' : plain pt RG c (C.whole s) = Prod.map id C.whole <$> plain (fun s => pt (C.whole s)) RG c s := by
        simpa using fs
      rw [Tree.serve, hc]
      change _ = lawWith H ((Weak.weak _ _ _ _ _ (.ask c fun r => _) _).shadow ψ) e
      simp only [Weak.weak, Cells.covered, if_false]
      split_ifs
      · rfl
      · rw [fs', after_map, shadow_after, shadow_after, lawWith_bind, lawWith_bind]
        exact bind _ fun r _ => ih r.1.1 _ _ _ (ht.2 _) r.1.2 ψ r.2
    cases c with
    | sender e' =>
      rw [Tree.serve, after_map, Cells.fill, after_bind, ask_all]
      change _ = lawWith H ((Weak.weak _ _ _ _ _ (.ask (Call.sender e') fun r => _) _).shadow ψ) e
      simp only [Weak.weak]
      rw [if_neg fun ⟨_, _, u⟩ => u, if_neg id, if_neg fun ⟨_, _, u⟩ => u, if_neg id]
      refine (ih _ _ _ _ (ht.2 _) _ ψ e).trans ?_
      refine congrArg (fun x => lawWith H (Tree.shadow (Weak.weak _ _ _ _ _ _ { s with seen := x }) ψ) e) ?_
      ext e''
      simp only [Cells.whole, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl | h, u⟩; exacts [.inr (.inr u.symm), .inr (.inl ⟨x, h, u⟩)]
      · rintro (rfl | ⟨x, h, u⟩ | h); exacts [⟨_, .inl rfl, rfl⟩, ⟨x, .inr h, u⟩, ⟨_, .inl rfl, h.symm⟩]
    | _ => exact gen rfl
  | layer l f k ih =>
    have same : (fun x => Prod.fst <$> (f x).serve (fun c (_ : Unit) => (·, ()) <$> C.fill c) ()) = f := funext fun x => by
      rcases plain_one (ht.1 x) with ⟨b, u⟩ | ⟨c, g, hc, u⟩ <;> rw [u]
      · rfl
      · cases c <;> first | rfl | exact absurd hc (by simp [queried])
    have ans : (fun x => Prod.fst <$> (f x).serve (plain (fun s => pt (C.whole s)) RG) s) =
        fun x => Prod.fst <$> (f x).serve (plain pt RG) (C.whole s) := funext fun x => by
      rcases plain_one (ht.1 x) with ⟨b, u⟩ | ⟨c, g, hc, u⟩ <;> rw [u]
      · rfl
      · cases c with
        | hash p x => simp only [Prog.serve, host]; rw [show (C.whole s).Allows p x = s.Allows p x from rfl]; split_ifs <;> rfl
        | other y => rfl
        | _ => exact absurd hc (by simp [queried])
    rw [Tree.serve, same]
    refine bind _ fun i _ => ?_
    match i with
    | 0 =>
      simp only [Tree.shadow, ans]
      exact (lawWith_bind _ _ _).trans ((bind _ fun r _ => ih _ _ _ ht.2.2.2 s _ r.2).trans (lawWith_bind _ _ _).symm)
    | 1 => rfl
theorem event_opens (A : M.Player RG α) (a q d h)
    (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (w P) :
    Weak.event (game (fun s => (C.whole s).entry) α) E () A C.covered (fun _ _ => False) w P =
      Weak.event (game State.entry α) E () (C.opening A) hiddenCall (fun _ _ => False) w P := by
  unfold Weak.event Puncture.chance aside
  rw [Env.law_serve, Env.law_serve]
  refine congrArg (Textbook.pr · _) (congrArg (PMF.bind _) (funext fun e => congrArg (PMF.map _) ?_))
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  have w0 : C.whole (start z) = start z := by simp [Cells.whole, start, deal]
  have := tested_opens C State.entry a w (E.served (keeps fun _ => unif M.Y) fun _ => none).answer (A.tree (start z).pub) q d h
    (hA.2 _) (start z) A.start e
  rw [w0] at this
  exact this
theorem copens : COpens := by
  intro K G α RG _ _ M E A a q d h hA _ C P
  refine ⟨opening_chance E C _ A P, opening_chance E C State.point A P, ⟨hA.1, fun i => ?_⟩,
    fun w => event_opens E C A a q d h hA w P⟩
  have := hA.2 i
  change (Tree.serve _ _ (A.tree i) ()).Caps _ _ q d h
  generalize A.tree i = t at this
  clear hA
  induction t generalizing q d h with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b _ _ _ (this b hb)
  | ask c k ih =>
    cases c with
    | sender e =>
      simp only [Tree.serve, Cells.fill]
      generalize (Finset.univ.filter (C.cell · = C.cell e)).toList = l
      induction l with
      | nil => exact ⟨this.1, fun r => ih r _ _ _ (this.2 r)⟩
      | cons e' l il => exact ⟨Nat.zero_le _, fun _ => il⟩
    | _ => exact ⟨this.1, fun r => ih r _ _ _ (this.2 r)⟩
  | act m op k ih => exact ⟨this.1, fun o => ih o _ _ _ (this.2 o)⟩
  | layer l f k ih =>
    refine ⟨fun x => ?_, this.2.1, this.2.2.1, ih _ _ _ this.2.2.2⟩
    show Law.Plain (queried a) (Prod.fst <$> Prog.serve (fun c (_ : Unit) => (·, ()) <$> C.fill c) (f x) () : Prog _ _ A.S.V) 1
    rcases plain_one (this.1 x) with ⟨b, u⟩ | ⟨c, g, hc, u⟩ <;> rw [u]
    · trivial
    · cases c <;> first | exact ⟨hc, one_pos, fun _ => trivial⟩ | exact absurd hc (by simp [queried])
end Adaptive.Tables
