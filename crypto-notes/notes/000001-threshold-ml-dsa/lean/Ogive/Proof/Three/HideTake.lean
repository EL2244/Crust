import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: Take -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms
namespace Take
variable {Γ : Setting} {α : Type} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s s' : St Γ} {a : Rho × Mat}

/-- A loop whose results keep conditions on later states. -/
theorem run_each {n : ℕ} {f : Fin n → X Γ α} {I : St Γ → Prop} {P : Fin n → α → St Γ → Prop} (mono : ∀ i y s s', s.Later s' → P i y s → P i y s')
    (h : ∀ i s, I s → Run G (f i) s fun y s' => P i y s' ∧ I s') (i : I s) : Run G (each n f) s fun v s' => (∀ i, P i (v i) s') ∧ I s' := by
  induction n generalizing s with
  | zero => exact run_pure fun _ _ => ⟨fun i => i.elim0, i⟩
  | succ n ih =>
    exact run_bind (h 0 s i) fun y t _ _ m => run_bind (ih (fun j => mono j.succ) (fun j => h j.succ) m.2).later fun v u _ _ m' =>
      run_pure fun _ _ => ⟨fun j => Fin.cases (mono 0 y t u m'.1 m.1) m'.2.1 j, m'.2.2⟩
variable (G β e s) in
/-- The sums of complete contents agree with all preimages that were called. -/
def Plans : Prop := ∀ pid a K w P cm sum, e.plan (pid, a) = some (K, w) → β.pools pid = some P → β.Complete P.S pid a K cm sum →
  ∃ pad : Fin 3 → Fin 64 → Γ.ρ.Half, (w = below K fun t => Γ.ρ.opened (sum t - Form.three.add fun l => pad l t)) ∧ ∀ l,
    (P.S l ≠ Γ.u → pad l = (((β.sent (P.S l, pid, a)).map (·.2.2)).bind (padsOf K)).getD 0) ∧
    (P.S l = Γ.u → ∀ sd x, Has G s (atH (.commit pid a K Γ.u sd)) x → x.1 = cm l → pad l = (padsOf K x.2).getD 0)
/-- No handle has a point of a Commit of u. -/
theorem not_at_u (f : ∀ h ∈ s.made, Filed β e h) {pid a K sd} : ∀ h ∈ s.made, h.point (vl G) ≠ atH (.commit pid a K Γ.u sd) := fun h m x => by
  cases h <;> simp only [Hd.point, Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Point.commit.injEq] at x
  obtain ⟨-, -, -, rfl, -⟩ := x
  obtain ⟨_, -, k⟩ := f _ m
  exact k.1 rfl
/-- A late preimage of a noted digest is a hit. -/
theorem Plans.asked {z} (p : Plans G β e s) (bl : Blocks β e) (f : ∀ h ∈ s.made, Filed β e h)
    (n : ∀ i pid a o, β.opens (i, pid, a) = some o → ∀ l, Sum.inl (o.cm l) ∈ s.noted) (k : Asked G s s' z) : Plans G β e s' := by
  intro pid a K w P cm sum m m' m''
  obtain ⟨pad, q, r⟩ := p pid a K w P cm sum m m' m''
  refine ⟨pad, q, fun l => ⟨(r l).1, fun c sd x h d => ?_⟩⟩
  by_cases old : atH (.commit pid a K Γ.u sd) ∈ s.asked
  · exact (r l).2 c sd x ⟨old, h.2⟩ d
  obtain rfl := (List.mem_cons.1 (k.asked ▸ h.1)).resolve_right old
  obtain ⟨j, hj⟩ := honest_place (bl.pools _ _ m')
  obtain ⟨o, ho, -, rfl, -⟩ := m'' j hj
  refine (k.fresh old (not_at_u f) _ ?_ (n _ _ _ _ ho l)).elim
  obtain ⟨-, rfl⟩ := h
  exact congrArg (fun y => some (Sum.inl y)) d
variable (G β e s) in
/-- What holds between the three calls. -/
structure Between (Z : Cell Γ → Prop) (s' : St Γ) : Prop where
  (guard : Guard G β e s') (later : s.Later s') (made : s'.made = s.made) (shut : s'.shut = s.shut) (plans : Plans G β e s')
  asked : ∀ z ∈ s'.asked, z ∈ s.asked ∨ Z z
theorem run_calls (t : Tidy late β e) (inv : Inv G β e s a) (S : Seats Γ) (pid : Hash) (b K : ℕ) (sd : Fin 3 → Salt) :
    Run G ((each 3 fun l => open' (H (.commit pid b K (S l) (sd l)))).via tr) s fun x s' =>
      (∀ l, Has G s' (atH (.commit pid b K (S l) (sd l))) (x l)) ∧ Between G β e s (fun z => ∃ l, z = atH (.commit pid b K (S l) (sd l))) s' := by
  have bl := blocks_of t.blocks
  rw [via_each]
  refine run_each (I := Between G β e s fun z => ∃ l, z = atH (.commit pid b K (S l) (sd l)))
    (P := fun l y u => Has G u (atH (.commit pid b K (S l) (sd l))) y) (fun _ _ _ _ l h => Has.later h l) (fun l u w => ?_) ⟨inv.guard, .refl s, rfl, rfl, inv.blocks.plan, fun _ => .inl⟩
  have c : (open' (H (.commit pid b K (S l) (sd l)))).via tr = ask (atH (.commit pid b K (S l) (sd l))) := by rw [via_open, H, Common.via_call]
  rw [c]
  refine (run_ask (z := atH (.commit pid b K (S l) (sd l))) w.guard bl trivial).mono ?_
  rintro _ u' - - ⟨rfl, g, k⟩
  refine ⟨k.has, g, w.later.trans k.later, k.made.trans w.made, k.shut.trans w.shut, w.plans.asked bl (w.made ▸ inv.filed) (fun i pid a o m l => ?_) k,
    fun z m => ?_⟩
  · obtain ⟨P, p, -⟩ := bl.opens _ _ _ _ m
    exact w.later.noted _ ((inv.blocks.opens _ _ _ _ P m p).2 l)
  · rcases List.mem_cons.1 (k.asked ▸ m) with rfl | m
    exacts [.inr ⟨l, rfl⟩, w.asked z m]
/-- **Lemma 1 (a).** A Take that passes with no hit meets the plan of its content. -/
theorem meets (t : Tidy late β e) (inv : Inv G β e s a) {i pid b o P} {sd : Fin 3 → Salt} {x : Fin 3 → Hash × Pads Γ} {Z} (hP : β.seat i pid = some P)
    (ho : β.opens (i, pid, b) = some o) (base : Base G s') (n : ¬ s'.hit) (w : Between G β e s Z s')
    (hx : ∀ l, Has G s' (atH (.commit pid b o.K (P.S l) (sd l))) (x l)) {y} (pass : sums o.K o.cm o.sum x = some y) :
    e.plan (pid, b) = some (o.K, below o.K y) := by
  unfold sums at pass
  split_ifs at pass with ok
  obtain rfl := Option.some.inj pass
  have snd := base.sound n
  have bl := blocks_of t.blocks
  obtain ⟨P₀, p₀, sits⟩ := bl.opens _ _ _ _ ho
  have eS := (seat_eq hP p₀).1
  have inj : Injective P.S := eS ▸ seated_inj (bl.pools _ _ p₀)
  -- the cell of an honest place that opened on these digests
  have cell (l : Fin 3) (o' : Opened Γ) (m : β.opens (P.S l, pid, b) = some o') (k : o'.K = o.K) (c : o'.cm = o.cm) :
      ∃ x', β.sent (P.S l, pid, b) = some (o.K, x') ∧ Hd.cmt pid b o.K (P.S l) ∈ s'.made ∧ vl G (.cmt pid b o.K (P.S l)) = x' ∧ x'.1 = (x l).1 := by
    obtain ⟨x', Q, sent, seat, cm, -⟩ := t.blocks.opens _ _ _ _ m
    rw [k] at sent
    have eQ : Q.S = P.S := (seat_eq seat p₀).1.trans eS.symm
    have at' : Q.p = l := inj ((congrFun eQ _).symm.trans (seat_place seat ⟨l, congrFun eQ l⟩))
    obtain ⟨made, v⟩ := inv.blocks.sent _ _ _ _ _ sent
    exact ⟨x', sent, w.later.made _ made, v, by rw [← cm, c, at', (ok l).1]⟩
  have mk (l : Fin 3) : (box Γ).mark (atH (.commit pid b o.K (P.S l) (sd l))) (s'.now false G _) = some (.inl (x l).1) :=
    congrArg (fun y : Hash × Pads Γ => some (Sum.inl y.1)) (hx l).2
  have own : P.S P.p = i := seat_place hP (eS ▸ sits.2)
  obtain ⟨x₀, -, made, v₀, d₀⟩ := cell P.p o (own ▸ ho) rfl rfl
  have opened : Hd.cmt pid b o.K (P.S P.p) ∉ s.shut := fun m =>
    have m' : Hd.cmt pid b o.K (P.S P.p) ∈ s'.shut := w.shut ▸ m
    snd.shut_asked (hx P.p).1 m' (mk P.p) (congrArg (fun y => some (Sum.inl y)) ((congrArg Prod.fst v₀).trans d₀))
  obtain ⟨y, plan⟩ := inv.blocks.unlocked _ _ _ _ (w.made ▸ made) opened
  obtain ⟨-, P₁, p₁, cm, sum, done⟩ := t.blocks.plan _ _ _ _ plan
  obtain rfl : P₀ = P₁ := Option.mem_unique p₀ p₁
  obtain ⟨o₁, h₁, -, rfl, rfl⟩ := done P.p (by rw [← eS, own]; exact sits.1)
  obtain rfl : o = o₁ := by rw [← eS, own] at h₁; exact Option.mem_unique ho h₁
  obtain ⟨pad, rfl, r⟩ := w.plans _ _ _ _ _ _ _ plan p₀ done
  rw [plan]
  suffices k : pad = fun l => (padsOf o.K (x l).2).getD 0 by rw [k]
  funext l
  by_cases c : P₀.S l = Γ.u
  · have := hx l
    rw [eS, c] at this
    exact (r l).2 c _ _ this (ok l).1
  · obtain ⟨o', h', k', c', -⟩ := done l c
    obtain ⟨x', sent, made', v', d'⟩ := cell l o' (eS ▸ h') k' c'
    have same := snd.mixed_apart (hx l).1 made' (mk l) (congrArg (fun y => some (Sum.inl y)) ((congrArg Prod.fst v').trans d'))
    have sd' : sd l = sdOn G pid b o.K (P.S l) := by
      have := same.symm.trans (point_cmt G ..)
      simpa using this
    have : x l = x' := by rw [← (hx l).2, ← v', val_cmt, sd']
    rw [(r l).1 c, ← eS, sent, this]; rfl
/-- The invariant after the calls, on books that note them. -/
theorem inv_after (inv : Inv G β e s a) {S : Seats Γ} {pid b K} {sd : Fin 3 → Salt} {x : Fin 3 → Hash × Pads Γ}
    (w : Between G β e s (fun z => ∃ l, z = atH (.commit pid b K (S l) (sd l))) s') (hx : ∀ l, Has G s' (atH (.commit pid b K (S l) (sd l))) (x l))
    {e' : Extra Γ} (p : e'.plan = e.plan) (q : e'.lbs = e.lbs) (r : e'.digs = e.digs) :
    Inv G { β with asked := (List.finRange 3).map (fun l => ⟨pid, b, K, S l, sd l, x l⟩) ++ β.asked } e' s' a := by
  have m : More β e { β with asked := (List.finRange 3).map (fun l => ⟨pid, b, K, S l, sd l, x l⟩) ++ β.asked } e' := More.of_eq rfl rfl rfl rfl rfl p q
  refine ⟨w.guard.more m p q, fun h k => m.filed (inv.filed h (w.made ▸ k)), ⟨fun i pid a K y k => ?_, fun i pid a o P k k' => ?_, fun pid a K i k k' => ?_,
    fun y k => ?_, fun pid' a K' i sd' k => ?_, ?_⟩, (inv.lists.later w.later).congr rfl rfl rfl rfl rfl rfl r q⟩
  · exact ⟨w.later.made _ (inv.blocks.sent i pid a K y k).1, (inv.blocks.sent i pid a K y k).2⟩
  · exact ⟨(inv.blocks.opens i pid a o P k k').1.later w.later, fun l => w.later.noted _ ((inv.blocks.opens i pid a o P k k').2 l)⟩
  · rw [p]; exact inv.blocks.unlocked pid a K i (w.made ▸ k) (w.shut ▸ k')
  · rcases List.mem_append.1 k with k | k
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 k; exact hx l
    · exact (inv.blocks.reads y k).later w.later
  · rcases w.asked _ k with k | ⟨l, k⟩
    · exact List.mem_append_right _ (inv.blocks.read _ _ _ _ _ k)
    · simp only [Cell.ora.injEq, Sum.inr.injEq, Sum.inl.injEq, Point.commit.injEq] at k
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
      exact List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_finRange l, by rw [(hx l).2]⟩)
  · rw [p]; exact w.plans
end Take
open Take in
theorem keeps_taking : Keeps taking := by
  intro Γ G a x₀ x β e s c fine t pre _ inv
  cases x <;> try exact c.elim
  rename_i i pid b K sd
  simp only [step]
  split
  · rename_i P o hP ho
    obtain ⟨⟨o', ho', rfl⟩, -⟩ := pre
    obtain rfl : o = o' := Option.mem_unique ho ho'
    unfold Proof.take
    rw [Common.via_bind]
    refine run_bind (run_calls t inv P.S pid b o.K sd) fun x s' base n ⟨hx, w⟩ => ?_
    dsimp only
    cases pass : sums o.K o.cm o.sum x with
    | none => exact run_pure fun _ _ => ⟨fine.1, fun _ => inv_after inv w hx rfl rfl rfl⟩
    | some y =>
      simp only [Option.elim_some, if_pos (meets t inv hP ho base n w hx pass)]
      exact run_pure fun _ _ => ⟨fine.1, fun _ => inv_after inv w hx rfl rfl rfl⟩
  · exact run_pure fun _ _ => ⟨fine.1, fun _ => inv⟩
end Ogive.Three.Proof.Hide
