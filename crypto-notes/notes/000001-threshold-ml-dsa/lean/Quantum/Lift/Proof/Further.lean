import Quantum.Lift.Statement.Further
import Quantum.Lift.Proof.Ladder
import Common.Tools.Calls
/-! # More reductions lift -/
noncomputable section
namespace Quantum.Lifting
open Classical Common Common.Ladder Function

theorem none_false {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem each_calls {Q β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R β} {c : ℕ} (h : Law.Calls o p c) :
    ∀ n, Law.Calls o (each n fun _ => p) (n * c)
  | 0 => trivial
  | n + 1 => by
    have := calls_bind_add (a := c) (b := n * c + 0) h fun a => calls_bind_add (a := n * c) (b := 0) (each_calls h n)
      (f := fun v => (pure (Fin.cons a v) : Prog Q R (Fin (n + 1) → β))) fun _ => trivial
    exact Law.calls_mono this (by rw [Nat.succ_mul]; omega)
theorem furtherQuantum : FurtherQuantum := by
  refine ⟨fun W o q d h k hk => ⟨fun N => ⟨fun A _ u => ?_, fun χ ω τ A _ u => ?_, fun good ω A _ u => ?_⟩,
    fun b A _ u => ?_⟩, fun Z V o q d h A _ u => ?_, fun Q R o q d h =>
    ⟨fun M S T _ f ν A _ u => ?_, fun k l A _ u => ?_, fun k l p A _ u => ?_, fun Γ G g c A _ hg u => ?_⟩⟩
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (each N fun _ => wideShift) fun g =>
      .draw (each N fun i => plantedKey j.1.2 j.2 (g i)) fun k => .ret ((j.1, k), j.1, g, k))
      (fun r s => (fun x => (x.1, x.2.1, r.2.2.z - scale x.2.2 (modq (s.2.1 r.1)))) <$>
        recompute W.hash (.of s.1 (s.2.2 r.1)) r.2.1 r.2.2) (fun _ _ _ _ _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_recompute _ _ _ hk))) fun _ j => rfl
  · exact drawn u (fun j : (Rho × Mat) × Vec 6 Fq => .draw (each N fun i => if i < τ then image j.1.2 <$> χ else
      if i = τ then pure j.2 else unif _) fun t => .ret ((j.1, t), j.1, t))
      (fun r s => (fun a => a ∧ True) <$> accepts W.hash ω (.of s.1 (s.2 r.1)) r.2.1 r.2.2) (fun _ _ _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_accepts _ _ _ hk _))) fun _ _ => rfl
  · exact drawn u (fun j : (Rho × Mat) × (Fin N → Vec 6 Fq) => .ret (j, j))
      (fun r s => (fun a => a ∧ good (s.2 r.1)) <$> accepts W.hash ω (.of s.1 (s.2 r.1)) r.2.1 r.2.2) (fun _ => trivial)
      (fun _ _ => Law.calls_map.2 (law_calls (calls_accepts _ _ _ hk _))) fun _ _ => rfl
  · exact drawn (n := 0) u (fun j : (Rho × Mat) × Vec 6 Fq => .ret (j, j))
      (fun s j => pure (size s.1 ≤ b ∧ size s.2 ≤ b ∧ image j.1.2 s = j.2)) (fun _ => trivial) (fun _ _ => trivial) fun _ j => rfl
  · exact drawn (n := 0) u (fun k => .ret ((k.1, shown false k.2), ())) (fun a _ => pure a) (fun _ => trivial)
      (fun _ _ => trivial) fun _ _ => (bind_pure _).symm
  · exact drawn (n := 0) u (fun j : M × T => .draw ν fun s => .ret ((j.1, j.2 + f j.1 s), ())) (fun a _ => pure a)
      (fun _ _ _ => trivial) (fun _ _ => trivial) fun _ j => congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm)
  · exact drawn (n := 0) u (fun j : MatOf (k + 1) l × Vec (k + 1) Fq =>
      .ret ((fun i => j.1 i.castSucc, fun c => j.2 (finProdFinEquiv (c.divNat.castSucc, c.modNat))), ())) (fun a _ => pure a)
      (fun _ => trivial) (fun _ _ => trivial) fun _ j => (bind_pure _).symm
  · exact drawn (n := 0) u (fun j : MatOf k l × Vec k Fq => .draw (unif (MatOf k 1)) fun b =>
      .draw (each (1 * 256) fun _ => p) fun s => .ret ((fun i => Fin.snoc (j.1 i) (b i 0), j.2 + imageOf b (s, 0)), ()))
      (fun a _ => pure a) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial) fun _ j =>
      congrArg (Prog.draw _) (funext fun _ => congrArg (Prog.draw _) (funext fun _ => (bind_pure _).symm))
  · exact lifts_around (n := 0) u (fun pk => (fun k => (update (fun i => (k i).1) g pk, ())) <$> each G fun _ => Γ.keygen)
      (fun r _ => pure r.2) (fun _ => Law.calls_map.2 (each_calls (law_calls hg) G)) (fun _ _ => trivial)
      fun p pk => by rw [bind_map_left]; rfl
theorem via_as_serve {Q G α β σ : Type} {R : Q → Type} {RG : G → Type} (g : σ → (x : Q) → Prog G RG (R x)) (f : α → β)
    (p : Prog Q R α) (s : σ) : f <$> p.via (g s) = p.serve (fun x u => (·, u) <$> g u x) s >>= fun r => pure (f r.1) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show f <$> (g s x).bind (fun r => (k r).via (g s)) = (((·, s) <$> g s x).bind fun r => (k r.1).serve _ r.2).bind _
    rw [Law.bind_assoc, Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext fun r => (Law.map_eq ..).symm.trans (ih r))
theorem calls_left {Q M β : Type} {R : Q → Type} {S : M → Type} {p : Prog Q R β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls Sum.isLeft (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ M) (Two R S) (R y))) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

/-! ## Matrices written into ExpandA -/
namespace Embed
variable {Z α : Type} {V : Z → Type}
abbrev RR (V : Z → Type) : Bytes ⊕ (Rho ⊕ Z) → Type := Two (fun _ => Out) (Two (fun _ => Mat) V)
def ans (a : Rho × Mat) : (x : Bytes ⊕ (Rho ⊕ Z)) → Prog _ (RR V) (RR V x)
  | .inr (.inl rho) => if rho = a.1 then pure a.2 else call (R := RR V) (.inr (.inl rho))
  | x => call x
def ansL : List (Rho × Mat) → (x : Bytes ⊕ (Rho ⊕ Z)) → Prog _ (RR V) (RR V x)
  | [], x => call x
  | a :: l, x => (ansL l x).via (ans a)
theorem bind_via {Q G α β : Type} {R : Q → Type} {RG : G → Type} (g : (x : Q) → Prog G RG (R x)) (p : Prog Q R α)
    (f : α → Prog Q R β) : (p.bind f).via g = (p.via g).bind fun a => (f a).via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (Law.bind_assoc ..).symm
theorem twice_via {Q G H α : Type} {R : Q → Type} {RG : G → Type} {RH : H → Type} (f : (x : Q) → Prog G RG (R x))
    (g : (x : G) → Prog H RH (RG x)) (p : Prog Q R α) : (p.via f).via g = p.via fun x => (f x).via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (bind_via ..).trans (congrArg _ (funext ih))
theorem call_via {Q α : Type} {R : Q → Type} (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
variable (ν : (z : Z) → PMF (V z))
theorem fold_eq (p : (World.romWith (Seeded.withExpand ν)).Prog α) :
    ∀ l : List (Rho × Mat), l.foldr (embed ν) p = Prog.via (ansL l) p
  | [] => (call_via p).symm
  | a :: l => by
    have e (r : (World.romWith (Seeded.withExpand ν)).Prog α) : embed ν a r = Prog.via (ans a) r :=
      congrArg (Prog.via · r) (funext fun x => by rcases x with x | rho | z <;> rfl)
    rw [List.foldr_cons, e, fold_eq p l]; exact twice_via ..
theorem ansL_shape : ∀ (l : List (Rho × Mat)) x, (∃ r, ansL (V := V) l x = pure r) ∨ ansL (V := V) l x = call x
  | [], _ => .inr rfl
  | a :: l, x => by
    rcases ansL_shape l x with ⟨r, e⟩ | e
    · exact .inl ⟨r, by rw [ansL, e]; rfl⟩
    · have : ansL (V := V) (a :: l) x = ans a x := by rw [ansL, e]; exact Common.bind_ret _
      rw [this]
      rcases x with x | rho | z
      · exact .inr rfl
      · by_cases h : rho = a.1
        · exact .inl ⟨a.2, if_pos h⟩
        · exact .inr (if_neg h)
      · exact .inr rfl
theorem lifts {I : Type} (l : I → List (Rho × Mat)) (A : Attacker I _ (World.romWith (Seeded.withExpand ν)).R α) {enc q d h}
    (u : A.Meets (fun _ => true) (Known (fun _ => true) enc) q d h) :
    Lifts (fun B j => (l j).foldr (embed ν) (B j)) A (fun _ => true) (Known (fun _ => true) enc) q d h := by
  have := lifts_served (F := fun B j => (l j).foldr (embed ν) (B j)) (a := fun _ => true) (code := enc) (n₂ := 0 * 0) (n₃ := 0) u
      (fun a => pure a) id (fun a x (s : Unit) => (·, s) <$> ansL (l a) x) () (fun r _ => pure r) (fun _ => trivial)
      (fun a x s _ => ?_)
      (fun a => own_of_calls (m := fun _ => false) (fun _ h => absurd rfl h) (fun _ _ h => absurd rfl h) (none_false _) _)
      (fun _ _ => trivial) fun p a => (fold_eq ν _ _).trans ((id_map _).symm.trans (via_as_serve (fun _ => ansL (l a)) id _ ()))
  · simpa using this
  · rcases ansL_shape (V := V) (l a) x with ⟨r, e⟩ | e
    · exact .inl ⟨r, congrArg ((·, s) <$> ·) e⟩
    · exact .inr ⟨x, id, rfl, congrArg ((·, s) <$> ·) e, fun _ => rfl⟩
end Embed
theorem embedQuantum : EmbedQuantum := fun _ _ T _ ν _ _ _ =>
  ⟨fun A _ u => Embed.lifts ν (fun j : (Rho × Mat) × T => [j.1]) A u,
    fun G A _ u => Embed.lifts ν (fun j : (Fin G → Rho × Mat) × T => List.ofFn j.1) A u⟩
theorem hintQuantum : HintQuantum := by
  intro H W A o ok q d h u B
  refine ⟨⟨u.1, fun j s _ hh _ => ?_⟩, fun j => ?_⟩
  · show Tree.Caps o ok (after (if H.Narrow hh then _ else _) _) q d h
    split_ifs
    · exact fun _ _ _ _ => u.2 _
    · trivial
  · refine congrArg (Prog.draw _) (funext fun s => congrArg (Prog.draw _) (funext fun hh => ?_))
    show (if H.Narrow hh then _ else _) = Tree.shadow (after (if H.Narrow hh then _ else _) _) _
    split_ifs <;> rfl
theorem composes : Composes := by
  intro I J K Q G H α β γ R RG RH F F' A a ok a' ok' q d n n' b ⟨c, e, w, s⟩ next
  obtain ⟨m, t⟩ := trims _ _ _ _ (A.inside c) a ok q d n b w
  obtain ⟨c', e', w', s'⟩ := next _ _ m
  refine ⟨c, c', fun p k => (e' _ k).trans (congrArg (c'.run · k) (funext (e p))), w', fun k => ?_⟩
  refine Ladder.Same.trans ?_ (s' k)
  rw [e', e']
  exact Ladder.Same.right (c'.first k) fun y => .left (same_serve (Ladder.Same.trans (s y.1) (t y.1)) _ _) _

/-! ## Many keys -/
section Many
variable {Q : Type} {R : Q → Type} {Γ : SigScheme Q R}
theorem none_right {β : Type} (p : Prog Q R β) : Law.Calls (!Sum.isLeft ·) (local' Γ p) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩
/-- Code that keeps its state, forwards each oracle call, and answers a message by at most w oracle calls and one request. -/
theorem forges {I P α : Type} {RP : P → Type} {F : (I → Prog P RP α) → Γ.Forger (Bytes × Γ.Sig)}
    (c : Code I RP α Γ.PK (G := Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig)) (e : ∀ p pk, F p pk = c.run p pk)
    {A : Attacker I P RP α} {o : P → Bool} {enc} {code : (y : Q) → R y → A.S.V} {q d h n w N : ℕ}
    (u : A.Usual o enc q d h) (hN : Sends o A.shadow N)
    (one : ∀ x s, o x → ∃ (y : Q) (m : R y → RP x), c.host x s = .ask (.inl y) (fun v => .ret (m v, s)) ∧ ∀ v, enc x (m v) = code y v)
    (first : ∀ pk, Law.Calls Sum.isLeft (c.first pk) n ∧ Law.Calls (!Sum.isLeft ·) (c.first pk) 0)
    (msg : ∀ x s, ¬ o x → Law.Calls Sum.isLeft (c.host x s) w ∧ Law.Calls (!Sum.isLeft ·) (c.host x s) 1)
    (last : ∀ r s, ∃ v, c.last r s = .ret v) : Forges Γ F c A code q d (n + w * N + h) N := by
  refine ⟨e, fun b => ?_⟩
  have pw : Law.Pointwise o Sum.isLeft 1 c.host := fun x s hx => by
    obtain ⟨y, m, eq, -⟩ := one x s hx
    exact ⟨.ask (.inl y) fun v => .ret (m v), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, eq⟩
  have plain (f) (v : Once o enc f) : Law.Plain o f 1 := Skip.Known.plain (.inl v)
  obtain ⟨w', s⟩ := served_plain (a := Sum.isLeft) (ok' := Once Sum.isLeft fun | .inl y => code y | .inr _ => fun _ => 0)
    (n₁ := n) (n₂ := w * N) (n₃ := 0) A c pw u plain
    (fun f s ⟨x, hx, ef⟩ => by
      obtain ⟨y, m, eq, ec⟩ := one x s hx
      refine ⟨.inl y, rfl, ?_⟩
      subst ef
      show Prod.fst <$> (c.host x s).bind _ = _
      rw [eq]
      exact congrArg (Prog.ask _) (funext fun v => congrArg Prog.ret (ec v)))
    (fun pk => Law.spends_of_calls (first pk).1 le_rfl fun y _ _ =>
      own_of_calls (m := (!o ·)) (fun _ h => by simpa using h) (fun x s hx => (msg x s hx).1) (hN _) _)
    fun r s => by obtain ⟨v, ev⟩ := last r s; rw [ev]; trivial
  rw [add_zero, one_mul] at w'
  obtain ⟨m, t⟩ := trims _ _ _ _ (A.inside c) _ _ q d _ b w'
  refine ⟨m, fun pk => ?_, fun pk => e _ pk ▸ Ladder.Same.trans (s pk) (t pk)⟩
  have cut := (Log.cutOff _ _ _ _ ((A.inside c).tree pk) _ b A.start _ _ _ q d 0 (w'.2 pk) (w'.1.2 pk)).1
  have alike : Alike (c.run A.shadow pk) ((A.inside c).shadow pk) :=
    (congrArg (Alike _) (shadow_after (c.first pk) _ A.start)).mpr
      (Alike.bind_right _ fun y => shadow_serve c.last (u.2 y.1) (fun f v => stays_plain pw (plain f v)) _ _)
  refine (cut.calls_iff N).2 ((alike.calls_iff N).1 ?_)
  refine Law.calls_mono (calls_bind_add (a := 0) (b := N) (first pk).2 fun y => ?_) (by omega)
  have := hN y.1
  generalize A.shadow y.1 = p at this
  generalize y.2 = σ
  clear w' m t cut alike s hN
  induction p generalizing N σ with
  | ret a => obtain ⟨v, ev⟩ := last a σ; show Law.Calls _ (c.last a σ) N; rw [ev]; trivial
  | draw p k ih => exact fun b hb => ih b (this b hb) σ
  | ask x k ih =>
    show Law.Calls _ (((c.host x σ).bind fun r => (k r.1).serve c.host r.2).bind _) N
    rw [Law.bind_assoc]
    by_cases hx : o x
    · obtain ⟨y, m, eq, -⟩ := one x σ hx
      rw [eq]
      exact ⟨Nat.zero_le _, fun v => ih _ (Law.calls_mono (this.2 _) (Nat.sub_le ..)) σ⟩
    · have h1 : 1 ≤ N := by simpa [hx] using this.1
      exact Law.calls_mono (calls_bind_add (a := 1) (b := N - 1) (msg x σ hx).2 fun r =>
        ih r.1 (by simpa [hx] using this.2 r.1) r.2) (by omega)
end Many
theorem manyQuantum : ManyQuantum := by
  intro Q R Γ G g q d h c w N hg hw
  have first (pk) : Law.Calls Sum.isLeft ((cmaCode Γ g).first pk) (G * c) ∧ Law.Calls (!Sum.isLeft ·) ((cmaCode Γ g).first pk) 0 :=
    ⟨Law.calls_map.2 (calls_left (each_calls (law_calls hg) G)), Law.calls_map.2 (none_right _)⟩
  have sign (k : Fin G → Γ.PK × Γ.SK) (x : Fin G × Bytes) :
      let p := if x.1 = g then call (Sum.inr x.2) else local' Γ (Γ.sign (k x.1).2 x.2)
      Law.Calls Sum.isLeft p w ∧ Law.Calls (!Sum.isLeft ·) p 1 := by
    dsimp only
    split_ifs
    · exact ⟨⟨Nat.zero_le _, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
    · exact ⟨calls_left (law_calls (hw _ _)), Law.calls_mono (none_right _) (Nat.zero_le _)⟩
  refine ⟨fun A enc u hN => forges _ (fun p pk => ?_) u hN (fun x s hx => ?_) first (fun x s hx => ?_) fun _ _ => ⟨_, rfl⟩,
    fun A enc u hN => forges _ (fun p pk => ?_) u hN (fun x s hx => ?_) first (fun x s hx => ?_) fun _ _ => ⟨_, rfl⟩⟩
  · refine .trans ?_ (Law.map_bind ..).symm
    exact congrArg _ (funext fun k => via_as_serve (Q := Q ⊕ Fin G × Bytes) (R := Two R fun _ => Option Γ.Sig)
      (G := Q ⊕ Bytes) (RG := Two R fun _ => Option Γ.Sig)
      (fun (k : Fin G → Γ.PK × Γ.SK) x => match x with
      | .inl y => call (Sum.inl y)
      | .inr x => if x.1 = g then call (Sum.inr x.2) else local' Γ (Γ.sign (k x.1).2 x.2)) _ _ k)
  · rcases x with y | x
    · exact ⟨y, id, rfl, fun _ => rfl⟩
    · simp at hx
  · rcases x with y | x
    · simp at hx
    · exact ⟨Law.calls_map.2 (sign s x).1, Law.calls_map.2 (sign s x).2⟩
  · refine .trans ?_ (Law.map_bind ..).symm
    exact congrArg _ (funext fun k => via_as_serve (Q := (Q ⊕ Fin G × Bytes) ⊕ Fin G)
      (R := Two (Two R fun _ => Option Γ.Sig) fun _ => Γ.SK) (G := Q ⊕ Bytes) (RG := Two R fun _ => Option Γ.Sig)
      (fun (k : Fin G → Γ.PK × Γ.SK) x => match x with
      | .inl (.inl y) => call (Sum.inl y)
      | .inl (.inr x) => if x.1 = g then call (Sum.inr x.2) else local' Γ (Γ.sign (k x.1).2 x.2)
      | .inr i => pure (k i).2) _ _ k)
  · rcases x with (y | x) | i
    · exact ⟨y, id, rfl, fun _ => rfl⟩
    · simp at hx
    · simp at hx
  · rcases x with (y | x) | i
    · simp at hx
    · exact ⟨Law.calls_map.2 (sign s x).1, Law.calls_map.2 (sign s x).2⟩
    · exact ⟨trivial, trivial⟩
theorem stock_meets {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (full L) :
    ((World.romWith ν).mldsa full Stock.key L 55).keygen.Calls (fun _ => true) 0 ∧
    ∀ sk m, (((World.romWith ν).mldsa full Stock.key L 55).sign sk m).Calls (fun _ => true) ((2 * L + 2) * 1) :=
  have hk (y) : ((World.romWith ν).hash y).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩
  ⟨fun _ _ => trivial, fun sk m => Prog.Calls.sign (k := 1) hk 55 L sk.1 sk.2 m⟩
theorem manyStockQuantum : ManyStockQuantum := by
  intro Z V _ ν L G q d h N W Γ o A enc b u hN n B p
  have all (g : Fin G) : Forges Γ (atKeyOpen Γ g) (openCode Γ g) A (fun y => enc (.inl (.inl y))) q d n N :=
    (show G * 0 + (2 * L + 2) * 1 * N + h = n by simp [n]) ▸
      (manyQuantum _ _ Γ G g q d h 0 _ N (stock_meets ν true L).1 (stock_meets ν true L).2).2 A enc u hN
  have one (g : Fin G) := (all g).2 b
  have same (g : Fin G) := (advantages.2.2.2 W (fun _ => true) (advantages.2.1 _ _ ν _)).2.2.2.2.1 Γ _ _
    fun k σ h s _ => (one g).2.2 k σ h s
  have bound (g : Fin G) := (stockQuantum Z V ν L q d n N (B g) _ (one g).1 (one g).2.1).2
  obtain ⟨m₁, m₂⟩ := Main.manyKeysOpen _ _ Γ W.env G A.shadow (stock_meets ν true L).1
  exact ⟨all, m₁.trans (Finset.sum_le_sum fun g _ => (same g).1.trans_le (bound g).1),
    m₂.trans (Finset.sum_le_sum fun g _ => (same g).2.trans_le (bound g).2)⟩
end Quantum.Lifting
