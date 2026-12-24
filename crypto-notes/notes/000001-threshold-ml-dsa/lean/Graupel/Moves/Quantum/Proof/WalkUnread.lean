import Graupel.Moves.Proof.CountOrder
import Graupel.Moves.Quantum.Proof.WalkFlat
/-! # The advantages against ML-KEM do not read the output of the player -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Walk
open Classical Finset Function Common Common.Threshold Adaptive.Tables Quantum Quantum.Puncture
open scoped ENNReal

/-! ## Watched runs with another end -/
section
variable {Q Q' G Z α α' β γ σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {V : Z → Type} {S : Regs}
/-- Both programs give one chance of a true result under each host. -/
def Alone (p p' : Prog G RG Prop) : Prop := ∀ (ε : Type) (g : (y : G) → ε → PMF (RG y × ε)) e,
  Common.mean (lawWith g p e) (fun r => ind r.1) = Common.mean (lawWith g p' e) fun r => ind r.1
theorem Alone.bind (p : Prog G RG β) {f f' : β → Prog G RG Prop} (a : ∀ b, Alone (f b) (f' b)) : Alone (p >>= f) (p >>= f') := fun ε g e => by
  rw [mean_lawWith_seq, mean_lawWith_seq]; exact congrArg _ (funext fun r => a r.1 ε g r.2)
theorem Alone.draw (p : PMF β) {f f' : β → Prog G RG Prop} (a : ∀ b, Alone (f b) (f' b)) : Alone (.draw p f) (.draw p f') := .bind (sample p) a
theorem Alone.serve {p p' : Prog Q R Prop} (a : Alone p p') (h : (x : Q) → σ → Prog G RG (R x × σ)) (s) :
    Alone (Prod.fst <$> p.serve h s) (Prod.fst <$> p'.serve h s) := fun ε g e => by
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]; exact a _ _ _
theorem Alone.via {p p' : Prog Q R Prop} (a : Alone p p') (h : (x : Q) → Prog G RG (R x)) : Alone (p.via h) (p'.via h) := fun ε g e => by
  rw [lawWith_via, lawWith_via]; exact a _ _ _
theorem Alone.pr {p p' : Prog G RG Prop} (a : Alone p p') (E : Env G RG) : E.Pr p = E.Pr p' := by
  rw [Env.Pr, Env.Pr, Env.law_true, Env.law_true]; exact congrArg _ (congrArg _ (funext (a _ _)))
theorem alone_false {p p' : Prog G RG Prop} (a : Leaves Not p) (a' : Leaves Not p') : Alone p p' := fun _ _ e =>
  ((mean_ind_eq_zero ..).2 (lawWith_leaves a e)).trans ((mean_ind_eq_zero ..).2 (lawWith_leaves a' e)).symm
theorem alone_ret {a b : Prop} (h : a ↔ b) : Alone (G := G) (RG := RG) (.ret a) (.ret b) := propext h ▸ fun _ _ _ => rfl
variable (H : (x : Q) → υ → Prog G RG (R x × υ)) (m r : υ → Q → Prop)
/-- Whether the watched run finds. -/
def finding (t : Tree S Q R α) (u : υ) (ψ : S.Basis → ℂ) : Prog G RG Prop :=
  (∃ b, · = Verdict.found b) <$> (watch H (fun a _ => .ret a) m r t u).shadow ψ
/-- The two trees are found alike. -/
def Akin (t : Tree S Q R α) (t' : Tree S Q R α') : Prop := ∀ u ψ, Alone (finding H m r t u ψ) (finding H m r t' u ψ)
/-- No call of the program is watched for. -/
def Unseen : Prog Q R α → Prop
  | .ret _ => True | .draw _ k => ∀ b, Unseen (k b) | .ask x k => (∀ u, ¬ m u x) ∧ ∀ y, Unseen (k y)
variable {H m r}
theorem finding_ask (x : Q) (k : R x → Tree S Q R α) (u ψ) : finding H m r (.ask x k) u ψ =
    if m u x then pure (∃ b, Verdict.found (β := Unit) false = .found b) else if r u x then pure False
    else H x u >>= fun y => finding H m r (k y.1) y.2 ψ := by
  simp only [finding, watch]
  split_ifs
  · exact congrArg Prog.ret (by simp)
  · exact congrArg Prog.ret (by simp)
  · rw [shadow_after, ← bind_eq, _root_.map_bind]
theorem Akin.ask (x : Q) {k : R x → Tree S Q R α} {k' : R x → Tree S Q R α'} (a : ∀ y, Akin H m r (k y) (k' y)) :
    Akin H m r (.ask x k) (.ask x k') := fun u ψ => by
  rw [finding_ask, finding_ask]
  split_ifs
  exacts [fun _ _ _ => rfl, fun _ _ _ => rfl, .bind _ fun y => a y.1 y.2 ψ]
theorem Akin.after (p : Prog Q R β) {k : β → Tree S Q R α} {k' : β → Tree S Q R α'} (a : ∀ y, Akin H m r (k y) (k' y)) :
    Akin H m r (after p k) (after p k') := by
  induction p with
  | ret b => exact a b
  | draw q f ih => exact fun u ψ => .bind (sample q) fun b => ih b u ψ
  | ask x f ih => exact .ask x ih
theorem Unseen.leaves {p : Prog Q R α} (a : Unseen m p) (u ψ) : Leaves Not (finding (S := S) H m r (after p .ret) u ψ) := by
  induction p generalizing u with
  | ret b => exact fun ⟨_, z⟩ => nomatch z
  | draw q f ih => exact fun b => ih b (a b) u
  | ask x f ih =>
    rw [after_ask, finding_ask, if_neg (a.1 u)]
    split
    exacts [id, Live.bind_iff.2 (Live.all _ fun y => ih y.1 (a.2 y.1) y.2)]
theorem akin_serve (h : (x : Q') → σ → Prog Q R (R' x × σ)) {fin : γ → σ → Prog Q R α} {fin' : γ → σ → Prog Q R α'}
    (a : ∀ b s, Unseen m (fin b s)) (a' : ∀ b s, Unseen m (fin' b s)) (t : Tree S Q' R' γ) (s) : Akin H m r (t.serve h fin s) (t.serve h fin' s) := by
  induction t generalizing s with
  | ret b => exact fun u ψ => alone_false ((a b s).leaves u ψ) ((a' b s).leaves u ψ)
  | draw q k ih => exact fun u ψ => .bind (sample q) fun b => ih b s u ψ
  | ask x k ih => exact .after _ fun y => ih y.1 y.2
  | act n op k ih => exact fun u ψ => .bind (sample _) fun o => ih o s u _
  | layer l f k ih =>
    refine fun u ψ => .bind (sample _) fun o => ?_
    match o with
    | 0 => simp only [shadow_layer, ← bind_eq, LawfulMonad.bind_assoc]; exact .bind _ fun v => ih s u _
    | 1 => exact alone_ret (by simp)
    | 2 => exact alone_ret (by simp)
theorem tree_state {h : (x : Q') → σ → Prog Q R (R' x × σ)} {h' : (x : Q') → τ → Prog Q R (R' x × τ)} {e : τ → σ}
    (he : ∀ x u, (fun r => (r.1, e r.2)) <$> h' x u = h x (e u)) (fin : γ → σ → Prog Q R α) (t : Tree S Q' R' γ) (u) :
    t.serve h fin (e u) = t.serve h' (fun a u => fin a (e u)) u := by
  induction t generalizing u with
  | ret a => rfl
  | draw p k ih => exact congrArg (Tree.draw p) (funext fun b => ih b u)
  | ask x k ih => simp only [Tree.serve, ← he, after_map]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | act m op k ih => exact congrArg (Tree.act m op) (funext fun o => ih o u)
  | layer l f k ih => simp only [Tree.serve, ← serve_abs e he, Functor.map_map, ih]
theorem Unseen.map {p : Prog Q R α} (a : Unseen m p) (f : α → β) : Unseen m (f <$> p) := by
  induction p with
  | ret => trivial
  | draw q k ih => exact fun b => ih b (a b)
  | ask x k ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
end
theorem plays_congr {K G : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} (E : Env G RG) {D D'} (a : ∀ i, Alone (D i) (D' i)) (b) :
    plays (M := M) E D b = plays E D' b := Alone.pr (.draw _ fun _ => .draw _ fun _ => .draw _ fun _ => .via (a _) _) E
/-- Two players with one register and trees that are found alike have one advantage. -/
theorem advantage_congr {K G α α' : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} (E : Env G RG) (S : Regs) (ψ)
    (t : M.Public → Tree S _ (Box.Call.Reply M RG) α) (t' : M.Public → Tree S _ (Box.Call.Reply M RG) α') (e : M.E)
    (a : ∀ (G' : Type) (RG' : G' → Type) (H : (c : M.Call G) → M.State → Prog G' RG' (c.Reply M RG × M.State)) r i, Akin H (fun (s : M.State) => s.Holds e) r (t i) (t' i)) :
    Box.advantage E ⟨S, ψ, t⟩ e = Box.advantage E ⟨S, ψ, t'⟩ e := by
  have one (b) : accepts E ⟨S, ψ, t⟩ e b = accepts E ⟨S, ψ, t'⟩ e b := by
    refine plays_congr E (fun i => ?_) b
    have sw {β : Type} (φ : β → Prop) (p : Prog ((G ⊕ M.CT) ⊕ (Fin M.ν → M.E ⊕ K) × M.X) (Two (Two RG fun _ => Option K) fun _ => M.Y) β) :
        φ <$> aside (fun _ => unif M.Y) p = aside (fun _ => unif M.Y) (φ <$> p) := by
      rw [aside, aside, Common.serve_map, Functor.map_map, Functor.map_map]
    rw [sw, sw]
    refine Alone.serve (.draw _ fun z => ?_) _ _
    dsimp only
    split_ifs
    exacts [alone_ret (by simp), a _ _ _ _ _ _ _, alone_ret (by simp)]
  rw [advantage_eq, advantage_eq, one, one]

/-! ## The two players -/
variable {E : Evaluator} {L : Line} {kem : Kem} {β : Type} (F : Prims E L kem.CT) {n : L.Place → ℕ} (σ : Seeded kem) (S : Source)
  (back : Bool) (pub : (box L σ n).Public)
/-- The state of the players, and programs on the stores and the oracles. -/
abbrev Inner := Bool × Waiting F ⊕ Bool × Players F
abbrev Down (L : Line) (kem : Kem) := Prog (Hatch L kem ⊕ Oracles) (Two Hatch.Reply Oracles.Ans)
section
variable (test : Tamper.Release.Test E) (pass : Keys → Bool) (fin : Bytes × Sig → Players F → Prog Oracles Oracles.Ans β) (lost : β)
/-- The steps of the classical players and of these players. -/
def oldHost (x : Call F S) (s : Inner F) : Over L kem (Replies F S x × Inner F) := (Moves.players F S test pass fin lost).host x s
def newHost (x : Call F S) (s : Inner F) : Down L kem (Replies F S x × Inner F) := (players F S test pass fin lost).host x s
def newLast (a : Bytes × Sig) (s : Inner F) : Down L kem β := (players F S test pass fin lost).last a s
def newFirst (i : Seat L → kem.EK) : Down L kem ((Table × (Seat L → kem.EK)) × Inner F) := (players F S test pass fin lost).first i
theorem plain_old (x s) : (fun r => (r.1, Count.plain F r.2)) <$> oldHost F S test pass fin lost x s = (fun r => (r.1, Count.plain F r.2)) <$>
      oldHost F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) () x (Count.plain F s) := by
  rcases x with (x | d) | c <;> rcases s with ⟨_ | _, g⟩ | ⟨k, g⟩ <;> try rfl
  exact (Functor.map_map ..).trans ((Count.plain_playing F test k x g).trans (Eq.symm (Functor.map_map ..)))
/-- The calls of the classical players, as calls that are no looks. -/
def lifted : (y : Door L kem ⊕ Oracles) → Down L kem (Two Door.Reply Oracles.Ans y)
  | .inl x => call (Sum.inl (Sum.inl x)) | .inr z => call (Sum.inr z)
theorem host_lifted (x s) (o : ∀ z, x ≠ .inl (.inl (.oracle (.inr z)))) :
    newHost F S test pass fin lost x s = (oldHost F S test pass fin lost x s).via lifted := by
  rcases x with ((⟨z | z⟩ | _ | _ | _) | _) | _
  case inl.inl.oracle.inr => exact absurd rfl (o z)
  all_goals exact congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
theorem last_lifted (a g) : newLast F S test pass fin lost a (.inr (true, g)) = ((fin a g).via fun z => call (Sum.inr z)).via lifted :=
  congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl)
theorem first_lifted (i) : newFirst F S test pass fin lost i =
    newFirst F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) () i :=
  Eq.trans (b := Prog.via lifted ((Moves.players F S test pass fin lost).first i)) (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))
    (congrArg (Prog.via · _) (funext fun y => by cases y <;> rfl))
theorem plain_host (x s) : (fun r => (r.1, Count.plain F r.2)) <$> newHost F S test pass fin lost x s = (fun r => (r.1, Count.plain F r.2)) <$>
      newHost F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) () x (Count.plain F s) := by
  by_cases o : ∀ z, x ≠ .inl (.inl (.oracle (.inr z)))
  · rw [host_lifted F S _ _ _ _ x _ o, host_lifted F S _ _ _ _ x _ o, ← via_map, ← via_map, plain_old]
  · simp only [not_forall, not_not] at o
    obtain ⟨z, rfl⟩ := o
    rcases s with s | s <;> rfl
end
/-- The stores on the box with no ledger. -/
def bare : (y : Hatch L kem ⊕ Oracles) → Shell kem n → Wider σ n (Two Hatch.Reply Oracles.Ans y × Shell kem n)
  | .inl x, t => (shells pub back F x t).via (widen σ n) | .inr y, t => (·, t) <$> call (Box.Call.other (Sum.inr y))
theorem bare_below (y) (t : St kem n) : (fun r => (r.1, r.2.1)) <$> below F σ back pub y t = bare F σ back pub y t.1 := by
  rcases y with (x | x) | y
  iterate 2 simp only [bare, below, booked, via_map, Functor.map_map]; exact id_map _
  rfl
theorem akin_layered {I Q Q' G G' α γ γ' κ σ τ τ' υ : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} {RG' : G' → Type} {S : Regs}
    {H : (x : G) → υ → Prog G' RG' (RG x × υ)} {m r} {first : Prog Q' R' (I × σ)} {host host' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {low : (y : Q') → τ → Prog G RG (R' y × τ)} {low' : (y : Q') → τ' → Prog G RG (R' y × τ')} (f : σ → σ) (g : τ → τ')
    (a : ∀ x s, (fun r => (r.1, f r.2)) <$> host x s = (fun r => (r.1, f r.2)) <$> host' x (f s))
    (a' : ∀ x s, (fun r => (r.1, f r.2)) <$> host' x s = (fun r => (r.1, f r.2)) <$> host' x (f s))
    (b : ∀ y t, (fun r => (r.1, g r.2)) <$> low y t = low' y (g t)) (pre : Prog G RG κ) (t₀ : κ → τ) (T : I → Tree S Q R α)
    {fin : α → σ × τ → Prog G RG γ} {fin' : α → σ × τ' → Prog G RG γ'} (c : ∀ a s, Unseen m (fin a s)) (c' : ∀ a s, Unseen m (fin' a s)) :
    Akin H m r (after (pre >>= fun k => first.serve low (t₀ k)) fun y => (T y.1.1).serve (Law.nest host low) fin (y.1.2, y.2))
      (after (pre >>= fun k => first.serve low' (g (t₀ k))) fun y => (T y.1.1).serve (Law.nest host' low') fin' (y.1.2, y.2)) := by
  let h₀ (x) (s : σ × τ') := (fun r => (r.1, f r.2.1, r.2.2)) <$> Law.nest host' low' x s
  have u {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (a : ∀ x s, (fun r => (r.1, f r.2)) <$> h x s = (fun r => (r.1, f r.2)) <$> host' x (f s)) (x s t) :
      (fun r => (r.1, f r.2.1, r.2.2)) <$> Law.nest h low' x (s, t) = h₀ x (f s, t) := by
    have := congrArg (fun p => (fun r => (r.1.1, r.1.2, r.2)) <$> p.serve low' t) (a x s)
    simpa only [h₀, Law.nest, Common.serve_map, Functor.map_map] using this
  have e := tree_state (S := S) (h := h₀) (h' := Law.nest host low) (e := fun s => (f s.1, g s.2)) (fun x s => by
    rw [← u a]; simp only [Law.nest, ← serve_abs g b, Functor.map_map]) fun (_ : α) _ => (.ret () : Prog G RG Unit)
  have e' := tree_state (S := S) (h := h₀) (h' := Law.nest host' low') (e := fun s => (f s.1, s.2)) (fun x s => u a' x s.1 s.2)
    fun (_ : α) _ => (.ret () : Prog G RG Unit)
  simp only [← serve_abs g b, ← _root_.map_bind, after_map]
  refine .after _ fun y v ψ ε G e₀ => ?_
  refine (akin_serve _ (fin' := fun _ _ => .ret ()) c (fun _ _ => trivial) _ _ v ψ ε G e₀).trans
    (Eq.trans ?_ (akin_serve _ (fin := fun _ _ => .ret ()) (fun _ _ => trivial) c' _ _ v ψ ε G e₀))
  rw [← e, ← e']
theorem player_eq {γ : Type} (P : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Seat L → kem.EK) (Hatch.Reply (L := L) (kem := kem)) β)
    (emb) (fin : β → Shell kem n → γ) (B : QuantumAdversary F S) (low : (y : Hatch L kem ⊕ P.Z) → Shell kem n → Wider σ n (Two Hatch.Reply P.V y × Shell kem n))
    (a : ∀ x t, low (.inl x) t = (shells pub back F x t).via (widen σ n)) (b : ∀ z t, low (.inr z) t = (·, t) <$> emb z) :
    (player σ n back F S P emb fin B).tree pub = after (closed (rings L kem) >>= fun k => (P.first pub.1).serve low (fresh (.first pub.1 k.2)).1)
      fun y => (B.tree y.1.1).serve (Law.nest P.host low) (fun a s => (fun r => fin r.1 r.2) <$> (P.last a s.1).serve low s.2) (y.1.2, y.2) := by
  unfold player Law.nest fresh
  dsimp only
  with_reducible refine congrArg (fun low : (y : Hatch L kem ⊕ P.Z) → Shell kem n → Wider σ n (Two Hatch.Reply P.V y × Shell kem n) =>
    after (closed (rings L kem) >>= fun k => (P.first pub.1).serve low ⟨.first pub.1 k.2, [], fun _ => none, []⟩) fun y =>
      (B.tree y.1.1).serve (fun x (s : P.σ × Shell kem n) => (fun r => (r.1.1, r.1.2, r.2)) <$> (P.host x s.1).serve low s.2)
        (fun a s => (fun r => fin r.1 r.2) <$> (P.last a s.1).serve low s.2) (y.1.2, y.2)) ?_
  exact funext fun y => funext fun t => by cases y; exacts [(a ..).symm, (b ..).symm]
theorem player_tree (B : QuantumAdversary F S) : (player σ n back F S (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ())
    (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B).tree pub = after (closed (rings L kem) >>= fun k =>
      (newFirst F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) () pub.1).serve (bare F σ back pub) (fresh (.first pub.1 k.2)).1)
    fun y => (B.tree y.1.1).serve (Law.nest (newHost F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ()) (bare F σ back pub))
      (fun a s => (fun _ => ()) <$> (newLast F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) () a s.1).serve (bare F σ back pub) s.2)
      (y.1.2, y.2) := by
  refine (player_eq F σ S back pub _ _ _ B (bare F σ back pub) (fun _ _ => ?_) fun _ _ => ?_).trans ?_
  · rfl
  · rfl
  · unfold newFirst newHost newLast; rfl
theorem prover_tree (rel) (B : QuantumAdversary F S) : (prover F n σ S rel back B).tree pub = after (closed (rings L kem) >>= fun k =>
      (newFirst F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false pub.1).serve (below F σ back pub) (fresh (.first pub.1 k.2)))
    fun y => (B.tree y.1.1).serve (Law.nest (newHost F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false) (below F σ back pub))
      (fun a s => (fun r => Won F true r.1 r.2.2 ∨ ¬ Box.Distinct pub) <$>
        (newLast F S Tamper.Release.Opens (fun κ => decide (Short κ)) (verdict F rel) false a s.1).serve (below F σ back pub) s.2) (y.1.2, y.2) := by
  unfold prover checked newFirst newHost newLast below; rfl
theorem akin_players {G' υ : Type} {RG' : G' → Type} {H : (x : _) → υ → Prog G' RG' (_ × υ)} {m r} (rel) (B : QuantumAdversary F S)
    (o : ∀ u z, ¬ m u (.other z)) : Akin H m r ((prover F n σ S rel back B).tree pub)
      ((player σ n back F S (players F S (fun _ _ _ _ _ => True) (fun _ => true) (fun _ _ => pure ()) ())
        (fun z => call (Box.Call.other (Sum.inr z))) (fun _ _ => ()) B).tree pub) := by
  have side {α : Type} (t) (p : Prog Oracles Oracles.Ans α) :
      Unseen m (((p.via fun z => call (Sum.inr z)).via lifted).serve (below F σ back pub) t) := by
    induction p with
    | ret => trivial
    | draw q k ih => exact ih
    | ask z k ih => exact ⟨fun _ => o _ _, ih⟩
  rw [prover_tree, player_tree, first_lifted]
  refine akin_layered (Count.plain F) (Prod.fst : St kem n → _) (plain_host F S _ _ _ _) (plain_host F S _ _ _ _) (bare_below F σ back pub) _ _ _ ?_ ?_
  · rintro a ⟨_ | ⟨_ | _, g⟩, t⟩
    exacts [trivial, trivial, Unseen.map (by rw [last_lifted]; exact side t (verdict F rel a g)) _]
  · rintro a ⟨_ | ⟨_ | _, g⟩, t⟩ <;> trivial
theorem unread : Unread := fun S _ _ _ F B _ _ _ _ _ _ _ _ σ rel back => sum_congr (by congr) fun e _ =>
  advantage_congr _ _ _ _ _ e fun _ _ _ _ pub => akin_players F σ S back pub rel B fun _ _ => id
end Graupel.Reshare.Moves.Steady.Walk
