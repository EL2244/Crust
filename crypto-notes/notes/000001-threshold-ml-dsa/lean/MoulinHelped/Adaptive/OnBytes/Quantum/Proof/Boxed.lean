import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Adaptive.Tables.Proof.Watch
import Quantum.Proof.BuiltSame
import Common.Hops.Proof.LawVia
import Common.OracleGames.Proof.NestLaw
/-! # The player keeps the counts, and the games of the box are the eager games -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof
open _root_.Adaptive.Tables (Box plain_one)
open _root_.Adaptive.Tables.Box (pickOne)
open Quantum (Same Tree Regs caps_after same_of_alike shadow_serve stays_plain)
variable {G : Setup} {α S Z : Type} {RS : S → Type} {k : Kit G} {U : Upper G α}

theorem senders_calls (h : Party G) (l : List (Spot k)) : Law.Calls Box.strings (l.mapM fun e =>
    (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] : ToBox k RS Bytes)) 0 := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    rw [List.mapM_cons]
    have u (b : Bytes) : Law.Calls Box.strings ((l.mapM fun e => (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] :
      ToBox k RS Bytes)) >>= fun c => pure (b :: c)) 0 := Law.calls_map.2 ih
    split_ifs
    · exact ⟨le_rfl, fun m => u _⟩
    · exact u _
theorem answer_calls (x : RingCall G ⊕ Side U) (b : Book k) :
    Law.Calls Box.strings (Book.answer (RS := Side.Reply U) x b) (counted x).toNat := by
  rcases x with (_ | _ | _ | _ | h) | y
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · trivial
  · exact ⟨Bool.toNat_le _, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩
  · exact ⟨le_rfl, fun _ => Law.calls_map.2 (senders_calls h _)⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem answer_pointwise : Law.Pointwise (queried (U := U)) (Box.queried Sum.isRight) 1 (Book.answer (k := k) (RS := Side.Reply U)) := by
  rintro ((_ | _ | _ | _ | _) | _ | y) b o
  · exact ⟨hashAt _, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  all_goals first | exact Bool.noConfusion o | exact ⟨.ask (.other (.inr y)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem caps_toBox {T : Regs} (t : Tree T (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) {q d n : ℕ}
    (ht : t.Caps counted (Law.Plain queried · 1) q d n) (b : Book k) :
    (t.serve (Book.answer (RS := Side.Reply U)) (fun a _ => pure a) b).Caps Box.strings (Law.Plain (Box.queried Sum.isRight) · 1) q d n := by
  induction t generalizing q d n b with
  | ret a => trivial
  | draw p f ih => exact fun c hc => ih c (ht c hc) b
  | ask x f ih =>
    exact caps_after.2 (Law.spends_of_calls (answer_calls x b) ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op f ih => exact ⟨ht.1, fun o => ih o (ht.2 o) b⟩
  | layer l f t ih =>
    refine ⟨fun x => ?_, ht.2.1, ht.2.2.1, ih ht.2.2.2 b⟩
    show Law.Plain _ (Prod.fst <$> Prog.serve Book.answer (f x) b : Prog _ _ T.V) 1
    rcases plain_one (ht.1 x) with ⟨c, u⟩ | ⟨c, g, hc, u⟩ <;> rw [u]
    · trivial
    · obtain ⟨g', pl, e⟩ := answer_pointwise (k := k) c b hc
      rw [Prog.serve, e]
      rcases plain_one pl with ⟨c', u'⟩ | ⟨c', g'', hc', u'⟩ <;> rw [u']
      · trivial
      · exact ⟨hc', one_pos, fun _ => trivial⟩

/-- The host of a game of the box. -/
def boxHost (pt : (box k).State → (Fin 1 → (box k).Place) → (box k).X → Z) : (c : (box k).Call S) → (box k).State →
    Prog (S ⊕ Z) (Two RS fun _ => Stream) (c.Reply (box k) RS × (box k).State) :=
  Box.host (M := box k) pt (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)
variable (pt : (box k).State → (Fin 1 → (box k).Place) → (box k).X → Z)
theorem senders_serve (h : Party G) (l : List (Spot k)) (s : (box k).State) : (l.mapM fun e =>
    (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] : ToBox k RS Bytes)).serve (boxHost pt) s =
    .ret (l.map fun e => if e.1.1.1 = h then List.ofFn (s.coins.2 e) else [], { s with seen := s.seen ∪ {e | e ∈ l ∧ e.1.1.1 = h} }) := by
  induction l generalizing s with
  | nil => simp [Prog.serve, pure]
  | cons e l ih =>
    rw [List.mapM_cons]
    have u (b : Bytes) (s : (box k).State) : ((l.mapM fun e => (if e.1.1.1 = h then .ask (.sender e) fun m => .ret (List.ofFn m) else pure [] :
        ToBox k RS Bytes)) >>= fun c => pure (b :: c)).serve (boxHost pt) s = .ret (b :: l.map fun e => if e.1.1.1 = h then List.ofFn (s.coins.2 e) else [],
        { s with seen := s.seen ∪ {e | e ∈ l ∧ e.1.1.1 = h} }) := by
      refine (Law.serve_bind _ _ _).trans ?_
      rw [ih]; rfl
    by_cases c : e.1.1.1 = h
    · rw [if_pos c]
      refine (u _ { s with seen := insert e s.seen }).trans ?_
      rw [List.map_cons, if_pos c]
      refine congrArg (fun x => Prog.ret (_, { s with seen := x })) ?_
      ext e'; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h); exacts [.inr ⟨.inl rfl, c⟩, .inl h, .inr ⟨.inr h.1, h.2⟩]
      · rintro (h | ⟨rfl | h, h'⟩); exacts [.inl (.inr h), .inl (.inl rfl), .inr ⟨h, h'⟩]
    · rw [if_neg c]
      refine (u _ s).trans ?_
      rw [List.map_cons, if_neg c]
      refine congrArg (fun x => Prog.ret (_, { s with seen := x })) ?_
      ext e'; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons]
      constructor
      · rintro (h | h); exacts [.inl h, .inr ⟨.inr h.1, h.2⟩]
      · rintro (h | ⟨rfl | h, h'⟩); exacts [.inl h, (c h').elim, .inr ⟨h, h'⟩]
variable {pt} {pt' : Eager k → (box k).Place × (box k).X → Z} {ok : Book k → Spot k → Prop}
theorem hosts_eq (hp : ∀ s x, pt' s x = pt s.2 (fun _ => x.1) x.2) (ho : ∀ b e, ok b e) (x : RingCall G ⊕ S) (s : Eager k) :
    Law.nest Book.answer (boxHost (RS := RS) pt) x s = (plus (eager pt' ok) RS).host x s := by
  obtain ⟨b, s⟩ := s
  have read (x : (box k).Place × (box k).X) : (fun r : (Stream × Book k) × (box k).State => (r.1.1, r.1.2, r.2)) <$>
      ((·, b) <$> hashAt (RS := RS) x).serve (boxHost pt) s = ((·, b, s) <$> (if s.Allows (fun _ => x.1) x.2 then call (pt' (b, s) x) else pure 0 :
        Prog Z (fun _ => Stream) Stream)).via fun z => (.ask (.inr z) .ret : Prog (S ⊕ Z) (Two RS fun _ => Stream) Stream) := by
    rw [hp]
    by_cases c : s.Allows (fun _ => x.1) x.2
    · have e : boxHost (RS := RS) pt (.hash (fun _ => x.1) x.2) s = .ask (.inr (pt s (fun _ => x.1) x.2)) fun y => .ret (some y, s) := if_pos c
      rw [if_pos c]
      exact congrArg (fun p => _ <$> Prog.bind p _) e
    · have e : boxHost (RS := RS) pt (.hash (fun _ => x.1) x.2) s = .ret (none, s) := if_neg c
      rw [if_neg c]
      exact congrArg (fun p => _ <$> Prog.bind p _) e
  rcases x with (⟨key, y⟩ | ⟨g, h, c⟩ | ⟨n, y⟩ | ⟨h, ct, y⟩ | h) | y
  · exact (read _).trans (congrArg (Prog.via _) (Hop.raise_lower _).symm)
  · refine Eq.trans ?_ (congrArg (Prog.via _) (Hop.raise_lower _).symm)
    simp only [Law.nest, Book.answer, direct]
    cases b.next g h <;> rfl
  · exact (read _).trans (congrArg (Prog.via _) (Hop.raise_lower _).symm)
  · refine Eq.trans ?_ (congrArg (Prog.via _) (Hop.raise_lower _).symm)
    have e : (fun e : Spot k => ok b e ∧ e.1.1.2 = h ∧ s.pub.2 e = ct) = fun e => (box k).dest e = h ∧ s.pub.2 e = ct :=
      funext fun e => propext ⟨fun u => u.2, fun u => ⟨ho b e, u⟩⟩
    have o : boxHost (RS := RS) pt (.open h ct) s = .ret ((pickOne fun e : Spot k => (box k).dest e = h ∧ s.pub.2 e = ct).elim
        (.inr (Box.decaps h ct s)) .inl, s) := by
      simp only [boxHost, Box.host]
      cases pickOne fun e : Spot k => (box k).dest e = h ∧ s.pub.2 e = ct <;> rfl
    simp only [Law.nest, Book.answer, Prog.serve, o, Prog.bind, direct, e]
    cases pickOne fun e : Spot k => (box k).dest e = h ∧ s.pub.2 e = ct
    · exact read _
    · exact read _
  · refine Eq.trans ?_ (congrArg (Prog.via _) (Hop.raise_lower _).symm)
    show _ <$> Prog.serve _ (Prog.bind _ _) _ = _
    rw [Law.serve_bind, senders_serve]
    rfl
  · rfl
theorem nest_run {Q Q' Q'' σ τ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (h' : (y : Q') → τ → Prog Q'' R'' (R' y × τ)) (p : Prog Q R β) (s : σ) (t : τ) :
    ((((p.serve h s).bind fun r => pure r.1).serve h' t).bind fun r => .ret r.1) = (p.serve (Law.nest h h') (s, t)).bind fun r => .ret r.1 := by
  rw [Law.serve_serve, Law.serve_bind, Law.bind_assoc, Law.map_bind]
  rfl
theorem unif_eq {β : Type} (i i' : Fintype β) [Nonempty β] : @unif β i _ = @unif β i' _ := by rw [Subsingleton.elim i i']
theorem same_draw {Q β γ : Type} {R : Q → Type} {p p' : PMF γ} (e : p = p') {f f' : γ → Prog Q R β} (h : ∀ b, Same (f b) (f' b)) :
    Same (.draw p f) (.draw p' f') := e ▸ Same.draw p fun b _ => h b
theorem game_run {K : Type} (M : Box K) (pt : M.State → (Fin M.ν → M.Place) → M.X → Z) (A : M.Public → Prog (M.Call S) (Box.Call.Reply M RS) Bool) :
    (Box.game pt Bool).run A () = aside (fun _ => unif M.Y) (.draw (unif M.Coins) fun z => let s := M.deal (fun b => (M.gen (z.1 b)).1) z
      ((A s.pub).serve (Box.host pt (fun b c s => .ret (Box.decaps b c s)) fun y => call (Sum.inl y)) s).bind fun r => .ret r.1) := rfl
theorem chance_eq (hp : ∀ s x, pt' s x = pt s.2 (fun _ => x.1) x.2) (ho : ∀ b e, ok b e)
    (A₁ : Quantum.Attacker (Party G → Bytes) (RingCall G ⊕ Side U) (Two RingCall.Reply (Side.Reply U)) Bool) (E : Env (Side U) (Side.Reply U)) {q d n : ℕ}
    (hA : A₁.Meets counted (Law.Plain queried · 1) q d n) :
    Box.chance (M := box k) pt E (A₁.inside (toBox k _)) (· = true) = Quantum.Textbook.pr (E.law ((plus (eager pt' ok) _).run A₁.shadow ())) (· = true) := by
  have same (pub : (box k).Public) : Same (((A₁.shadow pub.1).serve Book.answer { pub := pub }).bind fun r => pure r.1)
      ((A₁.inside (toBox k (Side.Reply U))).shadow pub) :=
    same_of_alike (shadow_serve (fun a _ => pure a) (hA.2 pub.1) (fun f v => stays_plain answer_pointwise v) _ _)
  have all : Same ((Box.game (M := box k) pt Bool).run (A₁.inside (toBox k (Side.Reply U))).shadow ()) ((plus (eager pt' ok) _).run A₁.shadow ()) := by
    have e := funext₂ (hosts_eq (RS := Side.Reply U) hp ho)
    have one (s : (box k).State) : Same ((((A₁.inside (toBox k (Side.Reply U))).shadow s.pub).serve (boxHost pt) s).bind fun r => .ret r.1)
        (((A₁.shadow s.pub.1).serve (plus (eager pt' ok) (Side.Reply U)).host ({ pub := s.pub }, s)).bind fun r => .ret r.1) := by
      refine .trans (.bind ((same _).symm.serve _ _) fun _ => .refl _) (.of_eq ((nest_run ..).trans ?_))
      exact congrArg (fun h => Prog.bind (Prog.serve h _ _) _) e
    have r : (plus (eager pt' ok) (Side.Reply U)).run A₁.shadow () = aside (fun _ => unif Stream)
        (.draw (unif (box k).Coins) fun z => let s := (box k).deal (fun b => (k.K.gen (z.1 b)).1) z
          ((A₁.shadow s.pub.1).serve (plus (eager pt' ok) (Side.Reply U)).host ({ pub := s.pub }, s)).bind fun r => .ret r.1) := rfl
    refine .trans (.of_eq (game_run (box k) pt _)) (.trans ?_ (.of_eq r.symm))
    exact Same.aside _ (same_draw (unif_eq _ _) fun z => one _)
  unfold Box.chance Env.law
  exact congrArg (Quantum.Textbook.pr · _) (congrArg _ (funext fun s => congrArg _ (all _ _ s)))
theorem boxed : Boxed := fun G k α U A₁ E q d n hA =>
  ⟨⟨hA.1, fun pub => caps_toBox _ (hA.2 pub.1) _⟩, chance_eq (fun _ _ => rfl) (fun _ _ => trivial) A₁ E hA,
    chance_eq (fun s x => by simp only [tablePoint, Bool.false_eq_true, false_imp_iff, and_true]; rfl) (fun _ _ u => nomatch u) A₁ E hA⟩
end MoulinHelped.Adaptive.OnBytes.Superposed
