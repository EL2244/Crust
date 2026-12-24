import KeyMoves.Proof.EngineLabels

/-! # What holds at each call that passes the gates -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
variable {T : Sorts} {D : Design T} (C : Picks T) {g : ℕ} (π : Plan D g) (v : T.V) {α β : Type}
namespace Plan
abbrev Base (D : Design T) (g : ℕ) := Moves T × Set (Serving D g)
abbrev Names := (w : Serving D g) → Option (π.at' w).Named
/-- What a call can give. -/
def After (b : Base D g) : (c : π.Call) → Call.Reply π c → Base D g → Prop
  | .inl (.inl _), _, b' => b' = b
  | .inl (.inr x), r, b' => Gives D C x b.1 (r, b'.1) ∧ b'.2 = b.2
  | .inr y, _, b' => Next D C b.1.1 b'.1.1 ∧ b'.1.2 = b.1.2 ∧ b'.2 = Call.next π b.2 (.inr y)
/-- Seeds and points of the working key are named. -/
def Opened (N : π.Names) (z : State T × Named T) (w : Serving D g) : Prop := (z.2.seeds (w.1.su D)).isSome ∧ w.1.su D ∈ z.1.past.admitted ∧
  if w.1.origin = .first then (N w).isSome else (z.2.pieces (w.1.kid D g)).isSome
def Good (N : π.Names) (b : Base D g) : Prop := Reach D C b.1.1.1 ∧ ∀ w ∈ b.2, π.Opened N b.1.1 w
/-- An act that reads no label which the game for a working key draws, but by a look after it has served. -/
def Free (S : Set (Serving D g)) : Act T → Prop
  | .link .. => False
  | .stream _ _ _ (.other n) => ∃ w U, n = π.label w (.probe U)
  | .look _ x => ∀ w ∉ S, ∀ rid U, x ≠ π.word w (.round rid U)
  | _ => True
/-- The pieces that make the sum `v`. -/
def pieces (w : Serving D g) (d : T.V × (Finset ℕ → T.V)) (U : (π.at' w).G.Sets) : T.V :=
  if U = (π.at' w).C' then v - d.1 - ∑ X with X ≠ (π.at' w).C', d.2 ((π.at' w).lines X) else d.2 ((π.at' w).lines U)
/-- What holds after a party has loaded. -/
def Loads (N : π.Names) (z : State T × Named T) (w : Serving D g) (y : π.Loaded w) : Prop :=
  (∃ s, z.1.Admits D (π.place w y.1) (w.1.su D) s (y.1.val + 1)) ∧ (z.2.seeds (w.1.su D)).isSome ∧
  y.2.elim (fun d => w.1.origin ≠ .first ∧ ∃ pc, z.2.pieces (w.1.kid D g) = some (d.1, pc) ∧ ∀ U, y.1 ∉ U.1 → d.2 U = π.pieces v w (d.1, pc) U)
    fun n => w.1.origin = .first ∧ N w = some n
def Allowed (N : π.Names) (b : Base D g) (c : π.Call) : Prop := π.Good C N b ∧ match c with
  | .inl (.inl _) => True
  | .inl (.inr x) => π.Free b.2 x
  | .inr ⟨⟨w, x⟩, none⟩ => (∃ z, x = .hash z) ∨ (∃ z, x = .engine (.hash z)) ∨ w ∈ b.2 ∧ ∃ no, (π.at' w).gate x = some (none, no)
  | .inr ⟨⟨w, x⟩, some y⟩ => (∃ no, (π.at' w).gate x = some (some y.1, no)) ∧ π.Loads v N b.1.1 w y
/-- All calls are allowed, and the end meets `P`. -/
def Walk (N : π.Names) : π.Gated α → Base D g → (α → Base D g → Prop) → Prop
  | .ret a, b, P => P a b
  | .draw _ k, b, P => ∀ a, Walk N (k a) b P
  | .ask c k, b, P => π.Allowed C v N b c ∧ ∀ r b', π.After C b c r b' → Walk N (k r) b' P
variable {C π v} {N : π.Names} {b : Base D g}
theorem Walk.bind {p : π.Gated α} {f : α → π.Gated β} {P P'} (h : π.Walk C v N p b P) (i : ∀ a b, P a b → π.Walk C v N (f a) b P') :
    π.Walk C v N (p >>= f) b P' := by
  induction p generalizing b with
  | ret a => exact i a b h
  | draw l k ih => exact fun a => ih a (h a)
  | ask c k ih => exact ⟨h.1, fun r b' e => ih r (h.2 r b' e)⟩
theorem Walk.map {p : π.Gated α} {f : α → β} {P P'} (h : π.Walk C v N p b P) (i : ∀ a b, P a b → P' (f a) b) : π.Walk C v N (f <$> p) b P' :=
  h.bind (f := fun a => .ret (f a)) i
theorem Walk.call {c : π.Call} (h : π.Allowed C v N b c) : π.Walk C v N (call c) b (π.After C b c) := ⟨h, fun _ _ e => e⟩
theorem Opened.next {z z' w} (h : π.Opened N z w) (n : Next D C z z') : π.Opened N z' w := by
  obtain ⟨a, c, d⟩ := h
  obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 a
  refine ⟨by rw [n.seeds _ _ e]; rfl, n.earlier.admitted c, ?_⟩
  split_ifs at d ⊢
  · exact d
  · obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 d; rw [n.pieces _ _ e]; rfl
theorem Good.next {b'} (h : π.Good C N b) (n : Next D C b.1.1 b'.1.1) (e : b'.2 = b.2) : π.Good C N b' := ⟨n.reach, fun w hw => (h.2 w (e ▸ hw)).next n⟩

/-- Reads of the signer change names alone. -/
def Still (C : Picks T) (b b' : Base D g) : Prop := b'.1.1.1 = b.1.1.1 ∧ Next D C b.1.1 b'.1.1 ∧ b'.1.2 = b.1.2 ∧ b'.2 = b.2
theorem Still.trans {b' b'' : Base D g} (a : Still C b b') (c : Still C b' b'') : Still C b b'' :=
  ⟨c.1.trans a.1, a.2.1.trans c.2.1, c.2.2.1.trans a.2.2.1, c.2.2.2.trans a.2.2.2⟩
variable (hH : Injective D.H) {s : π.Gates}
include hH
theorem walk_ask (h : π.Good C N b) {x} (hx : Act.asks x = true) (free : π.Free b.2 x) : π.Walk C v N (π.act x) b fun r b' => Still C b b' ∧
    ∀ y ∈ r, Can (idealStep D C b.1.2 x b.1.1) (y.1, b'.1.1) := by
  refine ⟨⟨h, free⟩, fun r b' ⟨e, s⟩ => ?_⟩
  have hd : x.handed b.1.2 = b.1.2 := by cases x <;> first | rfl | cases hx
  have n := e.next hH h.1
  obtain ⟨⟨z', k'⟩, S'⟩ := b'
  rcases e with e | ⟨o, e, f⟩
  · obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact ⟨⟨congrArg (·.1.1) e', n, congrArg (·.2) e', s⟩, nofun⟩
  · cases f
    exact ⟨⟨(ideal_asks hx e).1, n, hd, s⟩, by rintro _ ⟨⟩; exact hd ▸ e⟩
theorem walk_all (h : π.Good C N b) (w : Serving D g) (j) (x : Finset ℕ → (π.at' w).G.Sets → Act T) (hx : ∀ X U, Act.asks (x X U) = true ∧ π.Free b.2 (x X U))
    (P : (π.at' w).G.Sets → List (Val T) → State T × Named T → Prop) (keep : ∀ U o z z', P U o z → Next D C z z' → P U o z')
    (new : ∀ U o z z', z.1 = b.1.1.1 → Reach D C z.1 → Can (idealStep D C b.1.2 (x ((π.at' w).lines U) U) z) (o, z') → P U o z') :
    π.Walk C v N (π.all w j x) b fun r b' => Still C b b' ∧ ∀ f ∈ r, ∀ U, j ∉ U.1 → P U (f U) b'.1.1 := by
  suffices ∀ (l : List (π.at' w).G.Sets) r b', Still C b b' → (∀ f ∈ r, ∀ U, j ∉ U.1 → U ∈ l ∨ P U (f U) b'.1.1) → π.Walk C v N (l.foldlM (fun r U =>
      (fun y : Reply T => do pure (update (← r) U (← y).1)) <$> π.act (x ((π.at' w).lines U) U)) r) b' fun r b' =>
        Still C b b' ∧ ∀ f ∈ r, ∀ U, j ∉ U.1 → P U (f U) b'.1.1 from
    this _ _ b ⟨rfl, .refl h.1, rfl, rfl⟩ fun _ _ U hU => .inl (((π.at' w).mem_without j U).2 hU)
  intro l
  induction l with
  | nil => exact fun r b' s i => ⟨s, fun f hf U hU => (i f hf U hU).resolve_left nofun⟩
  | cons U l ih =>
    intro r b' s i
    rw [List.foldlM_cons]
    refine ((walk_ask hH (h.next s.2.1 s.2.2.2) (hx _ U).1 (s.2.2.2 ▸ (hx _ U).2)).map (P' := fun r'' b'' => Still C b b'' ∧
      ∀ f ∈ r'', ∀ U, j ∉ U.1 → U ∈ l ∨ P U (f U) b''.1.1) fun y b'' ⟨s', c⟩ => ⟨s.trans s', fun f hf U' hU => ?_⟩).bind fun _ _ e => ih _ _ e.1 e.2
    obtain ⟨f₀, rfl, y, rfl, rfl⟩ : ∃ f₀, r = some f₀ ∧ ∃ y', y = some y' ∧ f = update f₀ U y'.1 := by
      rcases r with _ | f₀; · cases hf
      rcases y with _ | y; · cases hf
      exact ⟨f₀, rfl, y, rfl, (Option.some.inj hf).symm⟩
    by_cases e : U' = U
    · subst e; exact .inr (by rw [update_self]; exact new _ _ _ _ s.1 s.2.1.reach (s.2.2.1 ▸ c y rfl))
    · rw [update_of_ne e]
      exact (i f₀ rfl U' hU).imp (fun a => (List.mem_cons.1 a).resolve_left e) fun a => keep _ _ _ _ a s'.2.1
variable {k most : ℕ} {ε : ℝ} (ok : π.Ok C k most ε) (hC : C.Ok D)
include ok
theorem walk_load (h : π.Good C s.named b) (hv : b.1.2 g = v) (w : Serving D g) (j) :
    π.Walk C v s.named (π.load s w j) b fun r b' => Still C b b' ∧ ∀ y ∈ r, y.1 = j ∧ π.Loads v s.named b'.1.1 w y := by
  refine (walk_all hH h w j (fun X U => .stream (π.place w j) (w.1.su D) X (.other (π.label w (.probe U)))) (fun X U => ⟨rfl, w, U, rfl⟩) (fun U _ z => (z.2.seeds (w.1.su D)).isSome ∧
      ∃ x n, b.1.1.1.Admits D (π.place w j) (w.1.su D) x n ∧ n ∉ (π.at' w).lines U) (fun U o z z' a n => ⟨?_, a.2⟩) fun U o z z' e _ c => ?_).bind ?_
  · obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 a.1; rw [n.seeds _ _ e]; rfl
  · simp only [idealStep, can_bind] at c
    obtain ⟨⟨x, y⟩, a, _, -, c⟩ := c
    obtain ⟨n, a₁, -, -, a₂⟩ := a.seed
    refine ⟨?_, x, n, e ▸ a₁, a₂⟩
    split at c <;> simp only [can_bind, can_pure] at c <;> obtain ⟨_, -, c⟩ := c <;> cases c <;> simp
  rintro (_ | f) b₁ ⟨s₁, p₁⟩
  · exact ⟨s₁, nofun⟩
  obtain ⟨U₀, hU⟩ := List.exists_mem_of_ne_nil _ (ok.without w j)
  have first : ((π.at' w).without j).headD (π.at' w).C' ∈ (π.at' w).without j := by
    cases e : (π.at' w).without j with
    | nil => exact (ok.without w j e).elim
    | cons => exact .head _
  obtain ⟨sd, x, n, adm, -⟩ := p₁ f rfl U₀ (((π.at' w).mem_without j _).1 hU)
  obtain ⟨xK, xk, xL, hn, -⟩ := admits_of hH h.1 w adm
  obtain rfl : n = j.val + 1 := ok.index w j (w.2.2.2.1 (mem_sdiff.1 hn).1) fun U hU => by
    obtain ⟨-, x', n', adm', a⟩ := p₁ f rfl U hU
    obtain ⟨K, a₁⟩ := adm.sits; obtain ⟨K', a₂⟩ := adm'.sits
    exact (a₁.unique a₂).2 ▸ a
  have h₁ := h.next s₁.2.1 s₁.2.2.2
  have fin {b₂ : Base D g} (s₂ : Still C b₁ b₂) : (∃ s, b₂.1.1.1.Admits D (π.place w j) (w.1.su D) s (j.val + 1)) ∧ (b₂.1.1.2.seeds (w.1.su D)).isSome := by
    obtain ⟨σ, e⟩ := Option.isSome_iff_exists.1 sd
    exact ⟨⟨x, by rw [s₂.1, s₁.1]; exact adm⟩, by rw [s₂.2.1.seeds _ _ e]; rfl⟩
  have loaded (ne : w.1.origin ≠ .first) : π.Walk C v s.named (Option.map (fun y => (j, .inl (((y (((π.at' w).without j).headD (π.at' w).C')).headD 0).1.1,
      fun U => ((y U).getD 1 0).1.1))) <$> π.all w j fun X _ => .piece (π.place w j) (w.1.kid D g) X) b₁
      fun r b' => Still C b b' ∧ ∀ y ∈ r, y.1 = j ∧ π.Loads v s.named b'.1.1 w y := by
    refine (walk_all hH h₁ w j (fun X _ => .piece (π.place w j) (w.1.kid D g) X) (fun X U => ⟨rfl, trivial⟩) (fun U o z => ∃ d, z.2.pieces (w.1.kid D g) = some d ∧ o = [ofVec d.1, ofVec (π.pieces v w d U)])
      (fun U o z z' ⟨d, a, c⟩ n => ⟨d, n.pieces _ _ a, c⟩) fun U o z z' e r c => ?_).map ?_
    · simp only [idealStep, can_bind, can_pure, can_some?] at c
      obtain ⟨⟨K, i, G⟩, mem, y, wk, ⟨x', y'⟩, sd, now, -, c⟩ := c
      obtain ⟨su, key⟩ := work_of hH r w ne wk mem.member.gen
      obtain ⟨n', a₁, a₂, -⟩ := sd.seed
      dsimp only at a₁ a₂ c key
      subst a₂
      rw [su, e, s₁.1] at a₁
      obtain rfl : x' = x := Option.some.inj (a₁.setup.symm.trans adm.setup)
      cases c
      refine ⟨_, update_self .., ?_⟩
      simp only [xK, xk, xL, Picks.star, key, s₁.2.2.1, hv, ok.known_sum, pieces]
      simp only [← (ok.teams w).2.2.2.2.2.2.2.2, (lines_inj _).eq_iff]
    · rintro (_ | f') b₂ ⟨s₂, p₂⟩
      · exact ⟨s₁.trans s₂, nofun⟩
      refine ⟨s₁.trans s₂, ?_⟩
      rintro _ ⟨⟩
      obtain ⟨d, a, c⟩ := p₂ f' rfl _ (((π.at' w).mem_without j _).1 first)
      refine ⟨rfl, (fin s₂).1, (fin s₂).2, ne, d.2, by simp only [c]; exact a, fun U hU => ?_⟩
      obtain ⟨d', a', c'⟩ := p₂ f' rfl U hU
      cases a.symm.trans a'
      simp only [c, c']; rfl
  simp only [Option.isNone_some, Bool.false_eq_true, if_false]
  split
  · rename_i e
    refine (walk_ask hH h₁ (x := .point _ _) rfl trivial).map fun y b₂ ⟨s₂, _⟩ => ⟨s₁.trans s₂, fun y' hy => ?_⟩
    obtain ⟨_, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨n, a, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨rfl, (fin s₂).1, (fin s₂).2, e, a⟩
  · rename_i e
    exact loaded e
end Plan

end KeyMoves.OnEngine
