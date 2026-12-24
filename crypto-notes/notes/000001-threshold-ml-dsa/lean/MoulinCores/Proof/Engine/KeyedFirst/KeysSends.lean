import MoulinCores.Proof.Engine.KeyedFirst.Right
import MoulinCores.Proof.Engine.KeyedFirst.KeysMoves
import MoulinCores.Proof.Engine.Keyed.Blend
import MoulinCores.Proof.Engine.Keyed.Loops

/-! # First kind on keys: two hosts under two maps of states, messages below a host, and moves with no notes -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire.First (Label Lot Twin Tag Named Table With Desk look cover testing)
open MoulinCores.Wire (Rings)
open SeedEngine.Keyed.Proof
open Frame.Supply (Port Post moves quiet)
open First.Swap (hosting barePorts)
open First.Stack (move isAfter Keeps leaves_calls hosting_keeps)
open Run.Swap (lift)
open Run.Stack (Firm Step Admitted blend isUser)

section General
variable {Q Q' σ τ ρ α β : Type} {A : Q → Type} {A' : Q' → Type}
theorem serve_each {h : (c : Q) → σ → Prog Q' A' (A c × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q A α} {g : Fin n → Prog Q' A' α}
    (e : ∀ i, (f i).serve h s = (·, s) <$> g i) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e, bind_map_left, ih (fun i => e i.succ), serve_pure, map_bind, map_pure]
theorem leaves_of_map {P : β → Prop} {f : α → β} {x : Prog Q A α} (h : Leaves P (f <$> x)) : Leaves (fun a => P (f a)) x := by
  induction x with
  | ret => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact fun b => ih b (h b)
/-- **Two hosts that agree through two maps of states.** -/
theorem serve_both {h : (c : Q) → σ → Prog Q' A' (A c × σ)} {h' : (c : Q) → τ → Prog Q' A' (A c × τ)} (f : σ → ρ) (g : τ → ρ) (back : τ → σ)
    (hb : ∀ t, f (back t) = g t) {I : τ → Prop} (e : ∀ c s t, I t → f s = g t → (fun r => (r.1, f r.2)) <$> h c s = (fun r => (r.1, g r.2)) <$> h' c t)
    (keep : ∀ c t, I t → Leaves (fun r => I r.2) (h' c t)) (x : Prog Q A α) {s t} (i : I t) (st : f s = g t) :
    (fun r => (r.1, f r.2)) <$> x.serve h s = (fun r => (r.1, g r.2)) <$> x.serve h' t := by
  induction x generalizing s t with
  | ret a => exact congrArg (fun y => Prog.ret (a, y)) st
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b i st)
  | ask c k ih =>
    let G (z : A c × ρ) : Prog Q' A' (α × ρ) := (fun r => (r.1, g r.2)) <$> (k z.1).serve h' (if y : ∃ t', I t' ∧ g t' = z.2 then y.choose else t)
    have hG (a s') (y : ∃ t', I t' ∧ g t' = f s') : (fun r => (r.1, f r.2)) <$> (k a).serve h s' = G (a, f s') := by
      simp only [G, dif_pos y]; exact ih a y.choose_spec.1 y.choose_spec.2.symm
    have right : Leaves (fun z => ∃ t', I t' ∧ g t' = z.2) ((fun r => (r.1, g r.2)) <$> h' c t) := Ends.map' (keep c t i) fun r y => ⟨r.2, y, rfl⟩
    have left := right
    rw [← e c s t i st] at left
    rw [ask_eq, serve_seq, serve_seq, serve_call, serve_call, map_bind, map_bind,
      Ends.congr (leaves_of_map left) fun r y => hG r.1 r.2 y,
      Ends.congr (keep c t i) fun r y => (ih r.1 y (hb r.2)).symm.trans ((hG r.1 _ ⟨r.2, y, (hb _).symm⟩).trans (by rw [hb])),
      ← bind_map_left (fun r : A c × σ => (r.1, f r.2)) (h c s) G, e c s t i st, bind_map_left]

variable {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party)
theorem send_serve {h : (c : Q ⊕ Table R) → σ → With (R := R) Q' A' (Two A Table.Val c × σ)} {s : σ}
    (hl : ∀ z, (look z : With (R := R) Q A _).serve h s = (·, s) <$> look z) (c n j) (l : Label R) {t t' pad pad' hand hand' keys keys'}
    (ht : ∀ ξ, t ξ l = t' ξ l) (hp : ∀ i, (pad i).serve h s = (·, s) <$> pad' i) (hh : ∀ i y, (hand i y).serve h s = (·, s) <$> hand' i y)
    (hk : (∃ a v e, l = .answer a v e) → keys.serve h s = (·, s) <$> keys') :
    (send panel c t n j l pad hand keys).serve h s = (·, s) <$> send panel c t' n j l pad' hand' keys' := by
  have pads : (each p.N fun i => if i = j then pure 0 else pad i).serve h s = (·, s) <$> each p.N fun i => if i = j then pure 0 else pad' i :=
    serve_each fun i => by split; exacts [rfl, hp i]
  have hands (y : Lot) : (each p.N fun i => if i ∈ panel c \ p.signers c then hand i y else pure 0).serve h s =
      (·, s) <$> each p.N fun i => if i ∈ panel c \ p.signers c then hand' i y else pure 0 := serve_each fun i => by split; exacts [hh i y, rfl]
  have last (ξ m) : (cover c ξ j l m : With (R := R) Q A _).serve h s = (·, s) <$> cover c ξ j l m := by
    cases l
    case answer => simp only [cover, serve_seq, hl, bind_map_left, map_bind, serve_pure, map_pure]
    all_goals rfl
  cases l
  case answer => simp only [send, Bool.false_eq_true, if_false, serve_seq, pads, hands, hk ⟨_, _, _, rfl⟩, last, ht, bind_map_left, map_bind,
    pure_bind]
  all_goals simp only [send, Bool.false_eq_true, if_false, if_true, serve_seq, pads, hands, last, ht, bind_map_left, map_bind, pure_bind]
theorem shown_add (j : p.Party) (l : Label R) (a b : l.Msg) : l.shown j (a + b) = l.shown j a + l.shown j b := by
  cases l <;> try rfl
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  by_cases e : i = j <;> simp [Label.shown, e]
end General

variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts) (key : Key)
theorem admits_named (f : F.Front) (m : More F) (nm) (x) : (desk f { m with named := nm }).Admits N x ↔ (desk f m).Admits N x := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> rfl
theorem note_named (f : F.Front) (m : More F) (nm a b Bk) (x : MoulinCores.Call p) (r) :
    ((desk f { m with named := nm }).note a b Bk x r).2 = ((desk f m).note a b Bk x r).2 ∧
      ((desk f { m with named := nm }).note a b Bk x r).1.tested = ((desk f m).note a b Bk x r).1.tested := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact ⟨rfl, rfl⟩
  cases x <;> cases r <;> exact ⟨rfl, rfl⟩
theorem shift_eq (t : Notes F C C') {Bk x r a j v} (h : testing (p := p) Bk x r = some (a, j, v)) : shift t x = t.kept a j := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try cases h
  cases x <;> cases r <;> try cases h
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h; rfl
/-- The calls of the functionality, as moves. -/
abbrev asMoves := moves (F := F) (C := C) (C' := C') (fun j => move (.inr (.draw j))) (fun j x => move (.inr (.start j x))) fun c => move (.inr (.engine c))
/-- `relay` with no notes. -/
def bareRelay : (x : Turn F (K.Post B)) → K.Memory Z → RunPlayer F C C' (Reply K RB (.inr (.inl x)) × K.Memory Z)
  | .engine z, s => (((K.barring B RB {L.label}).pass z).serve (K.stack X opens Z w) s).via asMoves
  | x, s => First.Stack.relay K X opens Z w (.inr x) s
theorem down_bare {β : Type} (x : Prog (K.Port B) (Port.Ans RB) β) (s : Side Z) :
    (fun r => (r.1, r.2.1)) <$> down X opens Z w x s = (x.serve (K.stack X opens Z w) s.1).via asMoves := by
  rw [down, Functor.map_map]
  exact Run.Stack.drop_notes asMoves (fun (t : F.Track C C') c a => t.see c a) _ _
variable {x : Turn F (K.Post B)} (hx : isAfter (.inr x) = false)
include hx
theorem relay_bare (s : Side Z) (hc : ∀ j m a, x = .collect j m a → a = s.2.points X ((s.2.runs j m).getD 0)) :
    (fun r => (r.1, r.2.1)) <$> relay panel X L opens Z w (.inr (.inl x)) s = bareRelay X L opens Z w x s.1 := by
  rcases x with z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hx
  · rfl
  · rfl
  · exact (down_bare ..).trans (congrArg (Prog.via asMoves) (serve_call ..))
  · rw [relay, Functor.map_map]
    exact (down_bare ..).trans (congrArg (Prog.via asMoves) (serve_call ..))
  · rw [hc _ _ _ rfl]; rfl
  · rfl
  · exact down_bare ..
attribute [local irreducible] down in
theorem relay_leaves {s : Side Z} (h : Firm s.1) : Leaves (fun r => (Firm r.2.1 ∧ Step s.1 r.2.1) ∧ r.2.2.keyed = s.2.keyed ∧ r.2.2.kept = s.2.kept)
    (relay panel X L opens Z w (.inr (.inl x)) s) := by
  have d {β : Type} (y : Prog (K.Port B) (Port.Ans RB) β) : Leaves (fun r => (Firm r.2.1 ∧ Step s.1 r.2.1) ∧ r.2.2.keyed = s.2.keyed ∧ r.2.2.kept = s.2.kept)
      (down X opens Z w y s) := by
    unfold down
    refine Ends.map' (Run.Stack.leaves_fst _ (Run.Stack.serve_step K X opens Z w y h) _) fun _ e => ?_
    exact ⟨e, rfl, rfl⟩
  rcases x with z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hx
  case draw | engine => rw [relay]; exact d _
  case start =>
    rw [relay]
    refine Ends.map' (d _) fun r e => ⟨e.1, ?_⟩
    dsimp only
    split <;> exact e.2
  case collect =>
    refine Ends.map _ fun ok => ⟨⟨h, .refl _⟩, ?_⟩
    dsimp only
    split
    · unfold collected; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  all_goals exact Ends.map _ fun _ => ⟨⟨h, .refl _⟩, rfl, rfl⟩
theorem relay_early (s : Side Z) : (relay panel X L opens Z w (.inr (.inl x)) s).Calls isAfter 0 := by
  have d {β : Type} (y : Prog (K.Port B) (Port.Ans RB) β) : (down X opens Z w y s).Calls isAfter 0 := Calls.map (Run.Stack.serve_one (o := fun _ => false)
    (by rintro ((_ | _ | _ | _ | _ | _) | _) t <;> first | exact (Calls.call_zero rfl 0).map | trivial) (Calls.none _ 0) _)
  rcases x with z | d | j | ⟨j, x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hx
  case draw | engine => rw [relay]; exact d _
  case start => rw [relay]; exact (d _).map
  all_goals exact (Calls.call_zero rfl 0).map
theorem common_leaves {u : St Z} (h : Firm u.2.1) : Leaves (fun r => ((Firm r.2.2.1 ∧ Step u.2.1 r.2.2.1) ∧ r.2.2.2.keyed = u.2.2.keyed ∧
    r.2.2.2.kept = u.2.2.kept) ∧ Keeps u.1 r.2.1) (common panel X L opens Z w ν N key (.inr (.inl x)) u) :=
  Ends.map' (leaves_calls (Rel := Keeps) (fun _ => ⟨⟨id, rfl⟩, rfl⟩) (fun _ _ _ a b => ⟨⟨b.1.1 ∘ a.1.1, b.1.2.trans a.1.2⟩, b.2.trans a.2⟩) (hosting_keeps panel N ν _ key)
    (relay_leaves panel X L opens Z w hx h) (relay_early panel X L opens Z w hx _) _) fun _ e => e
theorem host_barred (h s) : (hosting panel N ν { Supplied.ports K B RB with toPorts := K.barring B RB {L.label} } key (.inr x) h).serve
    (lift (lift (Run.Stack.bare K X opens Z w))) s =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (bareRelay X L opens Z w x s).serve (hosting panel N ν (barePorts F C C') key) h := by
  have old := First.Stack.host_bare panel N ν K X opens Z w key (.inr x) hx h s
  rcases x with z | d | j | ⟨j, _ | x⟩ | ⟨j, n, m⟩ | ⟨j, n⟩ | ⟨x, m⟩ | ⟨j, y, m⟩ | ⟨a, j, e⟩ | z <;> try cases hx
  case engine =>
    have e : hosting panel N ν { Supplied.ports K B RB with toPorts := K.barring B RB {L.label} } key (.inr (.engine z)) h =
        (·, h) <$> port ((K.barring B RB {L.label}).pass z) := by
      simp only [hosting, First.turn, First.Swap.common_eq, Frame.turnWith, Frame.turn, First.Swap.conv_map, First.Swap.conv_port, Functor.map_map]
    rw [e, serve_map, First.Swap.serve_port, bareRelay, First.Stack.serve_down panel N ν key (Loops.barred_calls X opens Z w _ z s).1, Functor.map_map, via_serve]
    rfl
  all_goals exact old

end MoulinCores.Run.First.Keyed
