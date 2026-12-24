import Gyre.Party.Bridge.Proof.Twins
/-! # The translator marks twins only if two points of the tables have one digest -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open Gyre.Keyed (Key Digest Primitives Path)
open Gyre.Keyed.Typed (In NoNonce)
variable {p : Setup} {κ : Fixed} {wide : Bool} {α β : Type} (F : Tab (Point.Out (p := p) (π := prims κ)))

/-- The answers to the translator that the tables `F` hold. -/
def Told : (x : Calls p κ ⊕ Label × Input) → Inner p κ x → Prop
  | .inl (.inl (.hash y)), v => F (.inl (.hash y)) = some v
  | .inr c, v => F (.inr c) = some v
  | _, _ => True
variable (wide) in
/-- The place of the text `t` holds the digest `y`. -/
def Valued (t y : Bytes) : Prop := ∃ z v d, F z = some v ∧ digestAt z v = .inl d ∧ y = List.ofFn d ∧
  (∃ x, z = .inl x ∧ encode κ wide x = some (.digest, t) ∨ ∃ h, z = .inr (.digest, ⟨t, h⟩))
variable (wide) in
def Marked (d : Desk p) : Prop := ((∀ e ∈ d.signed, Valued wide F e.1 e.2) ∧ ∀ e ∈ d.kept, Valued wide F e.1 e.2) ∧ (d.twin → Collides F)
variable (wide) in
structure Kp (c : Tr p κ α) (P : α → Prop := fun _ => True) : Prop where
  out : ∀ d, Marked wide F d → Path (fun _ => True) (Told F) (fun r => P r.1 ∧ Marked wide F r.2) (c d)
variable {F}
theorem Valued.collides {t t' y} (h : Valued wide F t y) (h' : Valued wide F t' y) (ne : t ≠ t') : Collides F := by
  obtain ⟨z, v, d, a1, a2, rfl, x, a3⟩ := h; obtain ⟨z', v', d', b1, b2, e, x', b3⟩ := h'
  refine ⟨z, z', v, v', fun k => ne ?_, a1, b1, by rw [a2, b2, List.ofFn_injective e]⟩
  subst k
  rcases a3 with ⟨rfl, a3⟩ | ⟨_, rfl⟩ <;> rcases b3 with ⟨k, b3⟩ | ⟨_, k⟩ <;> cases k
  · exact (Prod.mk.inj (Option.some.inj (a3.symm.trans b3))).2
  · rfl
namespace Kp
theorem pure (a : α) : Kp wide F (Pure.pure a : Tr p κ α) := ⟨fun _ h => ⟨trivial, h⟩⟩
theorem bind' {c : Tr p κ α} {f : α → Tr p κ β} {P P'} (h : Kp wide F c P) (hf : ∀ a, P a → Kp wide F (f a) P') : Kp wide F (c >>= f) P' :=
  ⟨fun d m => (h.out d m).bind fun r k => (hf r.1 k.1).out r.2 k.2⟩
theorem bind {c : Tr p κ α} {f : α → Tr p κ β} (h : Kp wide F c) (hf : ∀ a, Kp wide F (f a)) : Kp wide F (c >>= f) := bind' h fun a _ => hf a
theorem map {c : Tr p κ α} {f : α → β} (h : Kp wide F c) : Kp wide F (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => pure _
theorem mapM {f : β → Tr p κ α} {l : List β} (h : ∀ i, Kp wide F (f i)) : Kp wide F (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem elim {c : Tr p κ β} {f : α → Tr p κ β} (x : Option α) (h : Kp wide F c) (hf : ∀ a, Kp wide F (f a)) : Kp wide F (x.elim c f) := by
  cases x; exact h; exact hf _
theorem get : Kp wide F (MonadState.get : Tr p κ _) (Marked wide F) := ⟨fun _ h => ⟨h, h⟩⟩
theorem get' : Kp wide F (MonadState.get : Tr p κ _) := ⟨fun _ h => ⟨trivial, h⟩⟩
theorem change {f : Desk p → Desk p} (h : ∀ s, Marked wide F s → Marked wide F (f s)) : Kp wide F (modify f : Tr p κ _) := ⟨fun d m => ⟨trivial, h d m⟩⟩
theorem lift (c : Prog _ (Inner p κ) α) : Kp wide F (StateT.lift c : Tr p κ α) := ⟨fun _ m => (path_any c).bind fun _ _ => ⟨trivial, m⟩⟩
theorem moveT (mv) : Kp wide F (moveT κ mv) := lift _
theorem drawT [Fintype α] [Nonempty α] : Kp wide F (drawT κ : Tr p κ α) := lift _
theorem hashB (x) : Kp wide F (hashB κ wide x) := by
  refine bind (by unfold fresh; split; exacts [lift _, pure _]) fun _ => bind get' fun _ => ?_
  split; · exact pure _
  split; exacts [map (lift _), pure _]
theorem dig' (k b) : Kp wide F (dig κ wide k b) fun y => (byte k :: b).length < 2 ^ 64 → Valued wide F (byte k :: b) y := ⟨fun d m => by
  by_cases h : (byte k :: b).length < 2 ^ 64
  swap; · exact ((map (hashB _)).out d m).imp fun _ a => ⟨fun c => absurd c h, a.2⟩
  have no : disclosed d .digest (byte k :: b) = none := by simp [disclosed]
  simp only [Bridge.dig, Bridge.hashB, fresh, dif_pos h]
  refine ⟨trivial, fun r hr => ?_⟩
  show Path _ _ _ ((_ <$> (match disclosed d .digest (byte k :: b) with | some k => _ | none => _ : Tr p κ _)) d)
  rw [no]
  dsimp only
  cases e : decode κ wide (.digest, byte k :: b) with
  | none => exact ⟨fun _ => ⟨.inr (.digest, ⟨_, h⟩), r, r, hr, rfl, rfl, .coin 0, .inr ⟨h, rfl⟩⟩, m⟩
  | some y =>
    have e' : encode κ wide y = some (.digest, byte k :: b) := by
      unfold decode at e; split at e
      · cases e; exact Exists.choose_spec ‹∃ x, encode κ wide x = _›
      · cases e
    obtain ⟨n, rfl⟩ : ∃ n, y = .hash n := by
      have := (Option.filter_eq_some_iff.1 e').1
      cases y <;> first | exact ⟨_, rfl⟩ | (simp only [raw, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at this <;> split at this <;> simp at this)
    exact ⟨trivial, fun v hv => ⟨fun _ => ⟨.inl (.hash n), v, v, hv, rfl, rfl, _, .inl ⟨rfl, e'⟩⟩, m⟩⟩⟩
theorem dig (k b) : Kp wide F (dig κ wide k b) := map (hashB _)
theorem noteSig (k b) : Kp wide F (noteSig κ wide k b) := bind' (dig' k b) fun y hy => bind (change fun s m => by
  split
  · next c =>
    refine ⟨⟨fun e he => (List.mem_cons.1 he).elim (fun k => k ▸ hy c) (m.1.1 e), m.1.2⟩, fun t => ?_⟩
    rcases Bool.or_eq_true_iff.1 t with t | t
    · exact m.2 t
    · obtain ⟨e, he, ne, rfl⟩ := of_decide_eq_true t; exact (m.1.1 e he).collides (hy c) ne
  · exact m) fun _ => pure _
theorem noteKept (k b) : Kp wide F (noteKept κ wide k b) := bind' (dig' k b) fun y hy => bind (change fun s m => by
  split
  · next c =>
    refine ⟨⟨m.1.1, fun e he => (List.mem_cons.1 he).elim (fun k => k ▸ hy c) (m.1.2 e)⟩, fun t => ?_⟩
    rcases Bool.or_eq_true_iff.1 t with t | t
    · exact m.2 t
    · obtain ⟨e, he, rfl, ne⟩ := of_decide_eq_true t; exact (m.1.2 e he).collides (hy c) ne
  · exact m) fun _ => pure _
theorem purposeT (c) : Kp wide F (purposeT κ wide c) := dig ..
theorem recordT (c) : Kp wide F (recordT κ wide c) := (purposeT _).bind fun _ => dig ..
theorem keyNameT (r t) : Kp wide F (keyNameT κ wide r t) := dig ..
theorem taskNameT (x) : Kp wide F (taskNameT κ wide x) :=
  bind (elim _ (pure _) fun _ => map (keyNameT ..)) fun _ => (recordT _).bind fun _ => dig ..
theorem validT (c) : Kp wide F (validT κ wide c) := (purposeT _).bind fun _ => bind (mapM fun _ => dig ..) fun _ => pure _
theorem objectionsT (c w b i) : Kp wide F (objectionsT κ wide c w b i) := bind (mapM fun _ => dig ..) fun _ => pure _
theorem fitsT (B i l h q) : Kp wide F (fitsT κ wide B i l h q) := (dig ..).bind fun _ => pure _
theorem setShade (x) : Kp wide F (setShade κ x) := change fun _ h => h
theorem statementT (x r k b) : Kp wide F (statementT κ wide x r k b) := dig ..
theorem refresh (x r) : Kp wide F (refresh κ x r) := (moveT _).bind fun _ => pure _
theorem kp_batchT (x b) : Kp wide F (batchT κ wide x b) := by
  unfold Bridge.batchT
  repeat' first
    | with_reducible first | exact pure _ | exact dig .. | exact objectionsT .. | exact taskNameT _ | apply bind | apply mapM | intro _
    | split | dsimp only
theorem kp_wellFormedT (x h b) : Kp wide F (wellFormedT κ wide x h b) := by
  unfold Bridge.wellFormedT
  repeat' first
    | with_reducible first | exact pure _ | exact dig .. | exact fitsT .. | apply bind | apply mapM | intro _
    | split | dsimp only
theorem kp_tagsT (x r y τ) : Kp wide F (tagsT κ wide x r y τ) := by
  unfold Bridge.tagsT
  repeat' first
    | with_reducible first | exact pure _ | exact hashB _ | apply bind | apply map | apply mapM | intro _
    | split | dsimp only
variable {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
theorem kp_enterT (x last req n r) : Kp wide F (enterT κ wide H E Ends x last req n r) := by
  induction n generalizing r with
  | zero => unfold Bridge.enterT; exact pure _
  | succ n ih =>
    unfold Bridge.enterT
    repeat' first
      | with_reducible first
        | exact pure _ | exact ih _ | exact dig .. | exact moveT _ | exact refresh .. | exact setShade _ | exact statementT ..
        | exact kp_tagsT .. | exact keyNameT .. | exact noteSig .. | exact noteKept .. | apply bind | intro _
      | split | dsimp only
theorem kp_answerT (x b) : Kp wide F (answerT κ wide x b) := by
  unfold Bridge.answerT
  repeat' first
    | with_reducible first | exact pure _ | exact get' | exact objectionsT .. | exact moveT _ | apply bind | apply mapM | intro _
    | split | dsimp only
theorem kp_runT (x last r kind b) : Kp wide F (runT κ wide H E Ends x last r kind b) := by
  unfold Bridge.runT
  repeat' first
    | with_reducible first
      | exact pure _ | exact kp_answerT .. | exact dig .. | exact moveT _ | exact refresh .. | exact setShade _ | exact statementT ..
      | exact kp_tagsT .. | exact kp_enterT .. | exact noteSig .. | exact noteKept .. | exact get' | apply bind | apply map | apply mapM | intro _
    | split | dsimp only
theorem kp_afterTest (x last t D req o) : Kp wide F (afterTest κ wide H E Ends x last t D req o) := by
  unfold Bridge.afterTest
  repeat' first
    | with_reducible first
      | exact pure _ | exact get' | exact setShade _ | exact noteSig .. | exact kp_enterT .. | apply bind | apply map | apply mapM | intro _
    | split | dsimp only
theorem kp_handleT (x last kind b) : Kp wide F (handleT κ wide H E Ends x last kind b) := by
  unfold Bridge.handleT
  repeat' first
    | with_reducible first
      | exact pure _ | exact get' | exact kp_batchT .. | exact moveT _ | exact drawT | exact setShade _ | exact noteSig ..
      | exact noteKept .. | exact dig .. | apply mapM | exact kp_wellFormedT .. | exact kp_afterTest .. | exact kp_answerT .. | exact kp_runT .. | apply bind | intro _
    | exact change fun _ h => h
    | split | dsimp only
theorem kp_framesT (fuel n last b) : Kp wide F (framesT κ wide H E Ends fuel n last b) := by
  induction fuel generalizing last b with
  | zero => unfold Bridge.framesT; exact pure _
  | succ fuel ih =>
    cases b with
    | nil => unfold Bridge.framesT; exact pure _
    | cons a b =>
      unfold Bridge.framesT attestT
      repeat' first
        | with_reducible first
          | exact pure _ | exact get' | exact ih .. | exact kp_handleT .. | exact moveT _ | exact noteSig .. | apply bind | intro _
        | exact change fun _ h => h
        | split | dsimp only
theorem kp_answerB (keys x) : Kp wide F (answerB κ wide H E Ends keys x) := by
  cases x <;> simp only [answerB, deliverT]
  all_goals repeat' first
    | with_reducible first
      | exact pure _ | exact get' | exact hashB _ | exact dig .. | exact kp_framesT .. | exact moveT _ | exact drawT | exact noteSig ..
      | exact setShade _ | exact purposeT _ | exact recordT _ | exact validT _ | exact taskNameT _ | exact keyNameT .. | apply bind
      | exact noteKept .. | exact elim _ (pure _) recordT | apply map | apply mapM | intro _
    | exact change fun _ h => h
    | split | dsimp only
end Kp
theorem kp_answerM {H E Ends} (keys x) : Kp wide F (answerM κ wide H E Ends keys x) :=
  Kp.bind' .get fun s hs => .bind (.change fun _ m => ⟨⟨fun _ h => (by cases h), m.1.2⟩, m.2⟩) fun _ => (Kp.kp_answerB keys x).bind fun _ =>
    .bind (.change fun _ m => ⟨m.1, fun t => (Bool.or_eq_true_iff.1 t).elim m.2 hs.2⟩) fun _ => .pure _
theorem marked_inner {H E Ends} (𝒜 keys) : Path (fun _ => True) (Told F) (fun r => r.2.twin → Collides F) (inner κ wide H E Ends 𝒜 keys) :=
  (path_serve (ans' := fun _ _ => True) (fun x s hs => (kp_answerM keys x).out s hs) (path_any _)
    ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, fun h => by cases h⟩).imp fun _ h => h.2.2
end Gyre.Party.Bridge
