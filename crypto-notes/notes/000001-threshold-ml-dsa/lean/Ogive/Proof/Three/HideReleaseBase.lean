import Ogive.Proof.Three.HideFrame
/-! # Three signers on the box of terms: calls during a Release -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Give
open Classical Finset Function Common Common.Hop Three.Front Terms
variable {Γ : Setting} {α : Type} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s s' s'' : St Γ} {l : List (Hd Γ)} {A : Mat} {X N : Hd Γ → Prop}

/-! ## Masks whose seals are about to open -/
/-- Guard, but for the masks in X. -/
structure Loose (G : Tb Γ) (β : Books Γ) (e : Extra Γ) (X : Hd Γ → Prop) (s : St Γ) : Prop where
  core : Core G β e s
  shut : ∀ h ∈ s.shut, Hid e h ∨ X h
/-- The set holds masks only. -/
def Masks (X : Hd Γ → Prop) : Prop := ∀ h, X h → ∃ pb S p lb, h = .msk pb S p lb
theorem loose_of (g : Guard G β e s) : Loose G β e X s := ⟨g.core, fun h m => .inl (g.shut h m).2⟩
theorem Loose.guard (g : Loose G β e (fun _ => False) s) : Guard G β e s := g.core.guard fun h m => (g.shut h m).resolve_right id
theorem Loose.still (g : Loose G β e X s) (c : Core G β e s') (k : Still s s') : Loose G β e X s' := ⟨c, fun h m => g.shut h (k.shut ▸ m)⟩
theorem Loose.entered (g : Loose G β e X s) (c : Core G β e s') (k : Entered s s' l) (n : ∀ h ∈ l, Hid e h) : Loose G β e X s' :=
  ⟨c, fun h m => ((k.shut h).1 m).elim (g.shut h) fun m => .inl (n h m.1)⟩
/-- The call is at no point of a mask. -/
def Off (z : Ora .three Γ) : Prop := ∀ pb i y, z ≠ pt (.mask pb i y)
section
variable (g : Loose G β e X s) (bl : Blocks β e) (mx : Masks X)
include g bl mx
theorem run_pub {z : Ora .three Γ} (m : MayPub z) (o : Off z) : Run G (ask (.ora z)) s fun y s' => y = G.pub (.ora z) ∧ Loose G β e X s' ∧ Mild s s' := by
  have p (b : Base G s) (h : Hd Γ) (k : h ∈ s.shut) : price s.facts (h.point · = .ora z) ≤ tariff.ask (.ora z) h := by
    rcases g.shut h k with r | r
    · exact price_shut g.core.facts bl (g.core.shape h (b.paid.tidy.sub.subset k)) (g.core.unknown h k) r m.1
    · obtain ⟨pb, S, p, lb, rfl⟩ := mx h r
      exact price_le_of_zero fun a _ c => o _ _ _ (Cell.ora.inj c).symm
  have c (l : List (Cell Γ)) (pid a K i sd) (k : atH (.commit pid a K i sd) ∈ Cell.ora z :: l) : atH (.commit pid a K i sd) ∈ l :=
    (List.mem_cons.1 k).resolve_left fun c => m.2 pid a K i sd (Cell.ora.inj c).symm
  exact run_put (fun b _ => ⟨⟨p b, peak_mark (.ora z)⟩, g.core.lean⟩) fun _ _ =>
    ⟨rfl, ⟨⟨g.core.facts, g.core.unknown, g.core.shape, g.core.lean, List.forall_mem_cons.2 ⟨m.1, g.core.tame⟩, g.core.toks⟩, g.shut⟩,
      s.later_next .., c s.asked, fun _ => .inl, fun _ => id⟩
theorem run_lookX {z : Ora .three Γ} (m : May β e z) (o : Off z) : Run G (lookX z) s fun _ s' => Loose G β e X s' ∧ Mild s s' := by
  have get {h : Hd Γ} {l : List (Hd Γ)} (k : ∀ h ∈ l, Good β e h ∧ h.Light ∧ Hid e h) (o : Ordered s.made l) (mem : h ∈ l) (op : Open β e h) :
      Run G (enter l >>= fun _ => fetch h) s fun _ s' => Loose G β e X s' ∧ Mild s s' :=
    run_bind (run_enter g.core (fun h m => .inr (k h m).1) o
      (lean_named g.core.lean fun h m => by have := (k h m).2.1; cases h <;> first | exact this | trivial)) fun _ _ _ _ ⟨c, y⟩ =>
      (run_fetch c ((y.made h).2 (.inr mem)) op).mono fun _ _ _ _ ⟨_, c', r⟩ =>
        ⟨(g.entered c y fun h m => (k h m).2.2).still c' r, (y.mild fun h m => (k h m).2.1).trans r.mild⟩
  unfold lookX; split
  · rename_i key pid Y x
    exact run_ite (fun _ => (run_pub g bl mx (z := pt (.stream key pid Y x)) ⟨trivial, nofun⟩ o).mono fun _ _ _ _ k => k.2) fun c =>
      get (h := .str pid Y x) (by simp [good_key, good_str c, Hd.Light, Hid]) (by simp [Ordered, Hd.needs]) (by simp) (m.resolve_left c)
  · rename_i Y pid
    exact run_ite (fun c => (run_pub g bl mx (z := ky (.pool Y pid)) ⟨c, nofun⟩ o).mono fun _ _ _ _ k => k.2) fun _ => run_pure fun _ _ => ⟨g, .refl⟩
  · rename_i x y lb
    exact get (h := .seal x y lb) (by simp [good_seal, Hd.Light, Hid]) (by simp [Ordered, Hd.needs]) (by simp) m
  · rename_i n₁ n₂ n₃
    have t : MayPub z := by
      refine ⟨?_, fun _ _ _ _ _ c => by subst c; exact m⟩
      unfold May at m; split at m
      exacts [(n₁ _ _ _ _ rfl).elim, m.elim, (n₂ _ _ rfl).elim, (n₃ _ _ _ rfl).elim, m]
    exact (run_pub g bl mx t o).mono fun _ _ _ _ k => k.2
theorem run_run {p : Three.Code Γ α} (m : Only (fun z => May β e z ∧ Off z) p) : Run G ((run p).via tr) s fun _ s' => Loose G β e X s' ∧ Mild s s' := by
  rw [via_run]
  induction p generalizing s with
  | ret y => exact run_pure fun _ _ => ⟨g, .refl⟩
  | draw q k ih => exact m.elim
  | ask z k ih =>
    exact run_bind (run_lookX g bl mx m.1.1 m.1.2) fun y s' _ _ ⟨g', x⟩ => (ih y g' (m.2 y)).mono fun _ _ _ _ r => ⟨r.1, x.trans r.2⟩
end

/-! ## Changes with new masks -/
/-- As Mild, but the handles in N may be new, and masks may open. -/
structure Mid (N : Hd Γ → Prop) (s s' : St Γ) : Prop where
  later : s.Later s'
  commits : ∀ pid a K i sd, atH (.commit pid a K i sd) ∈ s'.asked → atH (.commit pid a K i sd) ∈ s.asked
  made : ∀ h ∈ s'.made, h ∈ s.made ∨ h.Light ∨ N h
  keep : ∀ pid a K i, Hd.cmt pid a K i ∈ s.shut → Hd.cmt pid a K i ∈ s'.shut
theorem mid_of (k : Mild s s') : Mid N s s' := ⟨k.later, k.commits, fun h m => (k.made h m).imp_right .inl, fun _ _ _ _ => k.shut _⟩
theorem Mid.trans (x : Mid N s s') (y : Mid N s' s'') : Mid N s s'' :=
  ⟨x.later.trans y.later, fun _ _ _ _ _ m => x.commits _ _ _ _ _ (y.commits _ _ _ _ _ m), fun h m => (y.made h m).elim (x.made h) .inr,
    fun _ _ _ _ m => y.keep _ _ _ _ (x.keep _ _ _ _ m)⟩
theorem Mid.mono {N' : Hd Γ → Prop} (x : Mid N s s') (k : ∀ h, N h → N' h) : Mid N' s s' :=
  ⟨x.later, x.commits, fun h m => (x.made h m).imp_right (Or.imp_right (k h)), x.keep⟩
theorem mid_entered (k : Entered s s' l) (n : ∀ h ∈ l, h.Light ∨ N h) : Mid N s s' :=
  ⟨k.later, fun _ _ _ _ _ m => k.asked ▸ m, fun h m => ((k.made h).1 m).imp_right (n h), fun _ _ _ _ m => (k.shut _).2 (.inl m)⟩
theorem blocks_mid (w : WiredBlocks G β e s) (k : Mid N s s') (n : ∀ pid a K i, ¬ N (.cmt pid a K i)) : WiredBlocks G β e s' where
  sent i pid a K x m := ⟨k.later.made _ (w.sent i pid a K x m).1, (w.sent i pid a K x m).2⟩
  opens i pid a o P m m' := ⟨(w.opens i pid a o P m m').1.later k.later, fun l => k.later.noted _ ((w.opens i pid a o P m m').2 l)⟩
  unlocked pid a K i m x := w.unlocked pid a K i ((k.made _ m).resolve_right fun c => c.elim id (n _ _ _ _)) fun y => x (k.keep _ _ _ _ y)
  reads y m := (w.reads y m).later k.later
  read pid a K i sd m := w.read pid a K i sd (k.commits _ _ _ _ _ m)
  plan pid a K x P cm sum m m' m'' := by
    obtain ⟨pad, p, q⟩ := w.plan pid a K x P cm sum m m' m''
    exact ⟨pad, p, fun l => ⟨(q l).1, fun c sd y h => (q l).2 c sd y ⟨k.commits _ _ _ _ _ h.1, h.2⟩⟩⟩
theorem lean_cons {h : Hd Γ} {M : List (Hd Γ)} (k : Sparse M) (n : ∀ h' ∈ M, ∀ f ∈ h.face, f ∈ h'.face → h = h') : Sparse (h :: M) := by
  intro x a y b f p q
  rcases List.mem_cons.1 a with a | a <;> rcases List.mem_cons.1 b with b | b
  exacts [a.trans b.symm, a ▸ n y b f (a ▸ p) q, b ▸ (n x a f (b ▸ q) p).symm, k x a y b f p q]

/-! ## The parts of a Release -/
variable {P : Pool Γ} {pid lb pb : Hash}
theorem may_stream {S : Seats Γ} {g : Fin 3} {x : Use Γ} (n : ∀ d j, x ≠ .half d j) : Streams (fun z => May β e z ∧ Off z) pid S g x :=
  ⟨⟨trivial, nofun⟩, fun _ => ⟨.inr (by cases x <;> first | trivial | exact (n _ _ rfl).elim), nofun⟩⟩
theorem run_covered (g : Loose G β e X s) (bl : Blocks β e) (mx : Masks X) (m : Sent e (P.S P.p) lb) :
    Run G ((run (covered pid P.S P.p lb)).via tr) s fun _ s' => Loose G β e X s' ∧ Mild s s' :=
  run_run g bl mx (only_covered (fun _ => ⟨.inr m, nofun⟩) fun _ => may_stream nofun)
theorem run_realHalves (g : Loose G β e X s) (bl : Blocks β e) (mx : Masks X) (hb : ∀ S pid', Hd.bld S pid' lb ∈ s.made → S = P.S ∧ pid' = pid) (r x₀ x c) :
    Run G ((realHalves A P pid r x₀ x c lb).via tr) s fun _ s' => Loose G β e X s' ∧ Mid (· = .bld P.S pid lb) s s' := by
  unfold realHalves
  rw [Hop.via_bind]
  refine run_bind (run_run g bl mx (only_each fun _ => only_map _ (only_nonce (may_stream nofun)))) fun z s₁ _ _ ⟨g₁, m₁⟩ => ?_
  split_ifs with u
  · rw [Hop.via_bind]
    exact run_bind (run_run g₁ bl mx (only_bind (only_F ⟨u, nofun⟩) fun _ => only_H ⟨trivial, nofun⟩)) fun _ _ _ _ ⟨g₂, m₂⟩ =>
      run_pure fun _ _ => ⟨g₂, mid_of (m₁.trans m₂)⟩
  · rw [Hop.via_bind, via_sec]
    refine run_bind (run_bind (run_enter (l := [.cmn (univ.image P.S) pid, .bld P.S pid lb]) g₁.core ?_ (by simp [Ordered, Hd.needs]) ?_)
      fun _ s₂ _ _ ⟨c, y⟩ => (run_fetch (h := .bld P.S pid lb) c ((y.made _).2 (.inr (by simp))) trivial).mono fun _ _ _ _ ⟨_, c', k⟩ =>
        (⟨(g₁.entered c y (by simp [Hid])).still c' k, (mid_of m₁).trans ((mid_entered y (by simp [Hd.Light])).trans (mid_of k.mild))⟩ :
          Loose G β e X _ ∧ Mid (· = .bld P.S pid lb) s _)) fun _ _ _ _ k => run_pure fun _ _ => k
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      exacts [.inr (good_cmn u), .inr ⟨u, False.elim, fun _ _ _ f _ => price_bld f⟩]
    · refine lean_named (l := [_]) (lean_cons g₁.core.lean fun h m f a b => ?_) (by simp [Hd.Named])
      cases a; cases h <;> cases b
      obtain ⟨rfl, rfl⟩ := hb _ _ ((m₁.made _ m).resolve_right id)
      rfl
/-- The mask of a party that is not the last one. -/
theorem run_mask (g : Guard G β e s) (sh : (Hd.msk pb P.S P.p lb).Shape) (hid : Hid e (.msk pb P.S P.p lb))
    (hp : ∀ S p lb', Hd.msk pb S p lb' ∈ s.made → S p ≠ P.S P.p) :
    Run G (tr (.mask pb P.S P.p lb)) s fun _ s' => Guard G β e s' ∧ Mid (· = .msk pb P.S P.p lb) s s' ∧ Hd.msk pb P.S P.p lb ∈ s'.made := by
  refine run_bind (run_enter (l := Hd.keys P.S P.p lb ++ [.msk pb P.S P.p lb]) g.core ?_ (by simp [Ordered, Hd.needs, Hd.keys]) ?_)
    fun _ s₂ _ _ ⟨c, y⟩ => have mem := (y.made (.msk pb P.S P.p lb)).2 (.inr (by simp))
      (run_fetch c mem trivial).mono fun _ _ _ _ ⟨_, c', k⟩ =>
        ⟨(g.entered c y (by simpa [Hd.keys, Hid] using hid)).still c' k, (mid_entered y (by simp [Hd.Light, Hd.keys])).trans (mid_of k.mild), k.made ▸ mem⟩
  · simp only [Hd.keys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ((rfl | rfl) | rfl)
    refine .inr (good_seal ..); refine .inr (good_seal ..)
    refine .inr ⟨sh, False.elim, fun _ _ F f z => ?_⟩
    obtain ⟨q, a, b, c⟩ := hid
    by_cases x : ∃ y, z = atH (.mask pb (P.S P.p) y)
    · obtain ⟨y, rfl⟩ := x
      exact price_seal f sh.1 sh.2 a b c y fun a m => by simpa [Hd.point] using m
    · exact price_le_of_zero fun a _ m => x ⟨_, m.symm⟩
  · rw [List.append_assoc]
    refine lean_named (lean_cons g.lean fun h m f a b => ?_) (by simp [Hd.Named, Hd.keys])
    cases a; cases h <;> simp only [Hd.face, Option.mem_def, Option.some.injEq, reduceCtorEq, Face.msk.injEq] at b
    exact (hp _ _ _ (b.1 ▸ m) b.2).elim
/-- The seals open, and with them all masks on lb. -/
theorem run_unmask {S : Seats Γ} {L : List (Hash × Fin 3)} (g : Loose G β e (fun h => ∃ pb S p, h = .msk pb S p lb) s) (all : ∀ q, S q ≠ Γ.u → Sent e (S q) lb)
    (made : ∀ y ∈ L, Hd.msk y.1 S y.2 lb ∈ s.made) (full : ∀ pb S' p, Hd.msk pb S' p lb ∈ s.made → S' = S ∧ (pb, p) ∈ L) :
    Run G (tr (.unmask S lb L)) s fun _ s' => Guard G β e s' ∧ Mid (fun _ => False) s s' := by
  have op (x q) : Open β e (.seal x (S q) lb) := (Classical.em (S q = Γ.u)).imp Or.inr (all q)
  have sl (h) (m : h ∈ (List.finRange 3).flatMap (Hd.keys S · lb)) : ∃ x y, h = .seal x y lb := by
    simp only [Hd.keys, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at m
    obtain ⟨_, -, rfl | rfl⟩ := m <;> exact ⟨_, _, rfl⟩
  refine run_with fun b _ => run_bind (run_enter g.core (fun h m => ?_) (ordered_of fun h m => ?_) (lean_named g.core.lean fun h m => ?_)) fun _ s₁ _ _ ⟨c, y⟩ => ?_
  · obtain ⟨_, _, rfl⟩ := sl h m; exact .inr (good_seal ..)
  · obtain ⟨_, _, rfl⟩ := sl h m; exact nofun
  · obtain ⟨_, _, rfl⟩ := sl h m; trivial
  have old (h) (m : h ∈ L.map fun y => Hd.msk y.1 S y.2 lb) : h ∈ s₁.made := by obtain ⟨x, k, rfl⟩ := List.mem_map.1 m; exact y.later.made _ (made x k)
  have key (q) (h) (m : h ∈ Hd.keys S q lb) : h ∈ s₁.made := (y.made h).2 (.inr (List.mem_flatMap.2 ⟨q, List.mem_finRange q, m⟩))
  refine run_bind (run_opens c (fun h m => .inl (old h m)) (ordered_of fun h m => ?_) (c.lean.mono fun h m => (List.mem_append.1 m).elim (old h) id)
    (fun _ => id) (fun _ => id) fun h m => ?_) fun _ s₂ _ _ ⟨c₂, u⟩ => ?_
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m; exact key _
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 m
    exact ⟨trivial, by simp only [Hd.needs, Hd.keys, List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> exact op _ _⟩
  have g₂ : Guard G β e s₂ := c₂.guard fun h m => by
    obtain ⟨m, n⟩ := (u.shut h).1 m
    rcases (y.shut h).1 m with m | m
    · refine (g.shut h m).resolve_right ?_
      rintro ⟨pb, S', p, rfl⟩
      obtain ⟨rfl, k⟩ := full _ _ _ (b.paid.tidy.sub.subset m)
      exact n (List.mem_map.2 ⟨_, k, rfl⟩)
    · obtain ⟨_, _, rfl⟩ := sl h m.1; trivial
  have m₂ : Mid (fun _ => False) s s₂ := (mid_entered y fun h m => by obtain ⟨_, _, rfl⟩ := sl h m; exact .inl trivial).trans
    ⟨u.later, fun _ _ _ _ _ m => u.asked ▸ m, fun h m => .inl (((u.made h).1 m).elim id (old h)), fun _ _ _ _ m => (u.shut _).2 ⟨m, by simp⟩⟩
  refine (run_each (I := fun t => Core G β e t ∧ Still s₂ t) (P := fun _ _ => True) (fun q t ⟨c, k⟩ => ?_) ⟨c₂, .refl⟩).mono
    fun _ _ _ _ ⟨_, c, k⟩ => ⟨g₂.still c k, m₂.trans (mid_of k.mild)⟩
  have mem (h) (m : h ∈ Hd.keys S q lb) : h ∈ t.made := k.later.made _ (u.later.made _ (key q h m))
  exact run_bind (run_fetch c (mem _ (by simp [Hd.keys])) (op _ _)) fun _ t₁ _ _ ⟨_, c₁, k₁⟩ =>
    run_bind (run_fetch c₁ (k₁.later.made _ (mem _ (by simp [Hd.keys]))) (op _ _)) fun _ t₂ _ _ ⟨_, c₂, k₂⟩ =>
      run_pure fun _ _ => ⟨trivial, c₂, k.trans (k₁.trans k₂)⟩
end Ogive.Three.Proof.Hide.Give
