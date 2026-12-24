import MoulinUnaided.Proof.Whole.Flat.KeyPlan
import MoulinUnaided.Proof.Whole.Flat.TwoLine
open Common MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Lines.Key
open Classical Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move)
open MoulinUnaided.Whole.CrsLayer (upper led Even)
open MoulinUnaided.Whole.Marking (Marks)
open Common (Nothing)
variable {G : Setup} {β γ σ : Type}

abbrev Pat := Option (Finset (Fin 256))
abbrev Low (G : Setup) := Prog (Ask G ⊕ Empty) (Two (Reply G) Nothing)
def Asks (y : Ask G) (o : Pat) : Prop :=
  ∀ j n, y = .move (.start j ⟨.make n⟩) → (honest ((eng G).on n)).head? = some j → ∀ s ∈ o, s = pattern (eng G) n
def Ev : Low G β → Pat → (β → Pat → Prop) → Prop
  | .ret b, o, P => P b o
  | .draw q k, o, P => ∀ b ∈ q.support, Ev (k b) o P
  | .ask (.inl y) k, o, P => Asks y o ∧ ∀ r, Ev (k r) (led (F := ProtocolLayer.face G) y r o) P
  | .ask (.inr _) _, _, _ => True
theorem Ev.bind {p : Low G β} {o P} {f : β → Low G γ} {P'} (h : Ev p o P) (hf : ∀ b o', P b o' → Ev (f b) o' P') :
    Ev (p >>= f) o P' := by
  induction p generalizing o with
  | ret b => exact hf b o h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | e
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, e.elim]
theorem Ev.map {p : Low G β} {o} {f : β → γ} {P} (h : Ev p o fun b => P (f b)) : Ev (f <$> p) o P := h.bind fun _ _ e => e
theorem Ev.mono {p : Low G β} {o P P'} (h : Ev p o P) (f : ∀ b o', P b o' → P' b o') : Ev p o P' := bind_pure p ▸ h.bind f
theorem Ev.aside {p : Low G β} {o P} (h : Ev p o P) (ν) : CrsLayer.Even (Common.aside ν p) o := by
  unfold Common.aside
  generalize (fun _ => none : Tab Nothing) = T
  induction p generalizing o with
  | ret b => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | e
    exacts [⟨h.1, fun r => ih r (h.2 r)⟩, e.elim]
theorem ev_call (y : Ask G) {o} (h : Asks y o) : Ev (call (Sum.inl y) : Low G _) o fun r o' => o' = led (F := ProtocolLayer.face G) y r o :=
  ⟨h, fun _ => rfl⟩
def Plain (y : Ask G) : Prop := ∀ j n, y ≠ .move (.start j ⟨.make n⟩)
theorem led_plain {y : Ask G} (h : Plain y) (r o) : led (F := ProtocolLayer.face G) y r o = o := by
  unfold led; split
  · exact (h _ _ rfl).elim
  · rfl
def Keeps (p : Low G β) : Prop := ∀ o, Ev p o fun _ o' => o' = o
theorem keeps_via {Q : Type} {R : Q → Type} {f : (x : Q) → Low G (R x)} (hf : ∀ x, Keeps (f x)) (p : Prog Q R β) : Keeps (p.via f) :=
  fun o => by
    induction p generalizing o with
    | ret b => rfl
    | draw q k ih => exact fun b _ => ih b o
    | ask x k ih =>
      rw [show Prog.ask x k = call x >>= k from rfl, Hop.via_bind, show (call x).via f = f x from bind_pure (f x)]
      exact (hf x o).bind fun r o' e => (ih r o').mono fun _ _ e' => e'.trans e
theorem keeps_ask (l : Places) (nb : ℕ) {α : Type} (last : α → State G → Moulin.Proof.Box.X Bool) (z) :
    Keeps ((ask l nb last z).via fun q => call (Sum.inl q) : Low G _) := fun o => by
  rcases z with z | p | b
  · exact ⟨nofun, fun | (none, _) => fun _ _ => rfl | (some _, _) => rfl⟩
  · exact ⟨nofun, fun _ => rfl⟩
  · exact ⟨nofun, fun | (none, _) => fun _ _ => rfl | (some _, _) => rfl⟩
def Side : Both G β → Pat → (β → Pat → Prop) → Prop
  | .ret b, o, P => P b o
  | .draw _ k, o, P => ∀ b, Side (k b) o P
  | .ask y k, o, P => (y.1 = true → Asks y.2 o) ∧ ∀ r, Side (k r) (if y.1 then led (F := ProtocolLayer.face G) y.2 r o else o) P
theorem Side.bind {p : Both G β} {o P} {f : β → Both G γ} {P'} (h : Side p o P) (hf : ∀ b o', P b o' → Side (f b) o' P') :
    Side (p >>= f) o P' := by
  induction p generalizing o with
  | ret b => exact hf b o h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Side.map {p : Both G β} {o} {f : β → γ} {P} (h : Side p o fun b => P (f b)) : Side (f <$> p) o P := h.bind fun _ _ e => e
theorem Side.mono {p : Both G β} {o P P'} (h : Side p o P) (f : ∀ b o', P b o' → P' b o') : Side p o P' := bind_pure p ▸ h.bind f
theorem Side.serve {S : (y : Bool × Ask G) → σ → Low G (Reply G y.2 × σ)} (own : ∀ q t, S (true, q) t = (·, t) <$> call (Sum.inl q))
    (rest : ∀ q t, Keeps (S (false, q) t)) {p : Both G β} {o P} (h : Side p o P) (t) : Ev (p.serve S t) o fun r => P r.1 := by
  induction p generalizing o t with
  | ret b => exact h
  | draw q k ih => exact fun b _ => ih b (h b) t
  | ask y k ih =>
    obtain ⟨_ | _, q⟩ := y
    · exact (rest q t o).bind fun r o' e => e ▸ ih r.1 (h.2 r.1) r.2
    · have a : Ev (S (true, q) t) o fun r o' => o' = led (F := ProtocolLayer.face G) q r.1 o := own q t ▸ .map (ev_call q (h.1 rfl))
      exact a.bind fun r o' e => e ▸ ih r.1 (h.2 r.1) r.2
theorem side_send (s : Bool) {y : Ask G} (h : Plain y) (o) : Side (send s y) o fun _ o' => o' = o :=
  ⟨fun _ j n e => (h j n e).elim, fun r => show _ = o by rw [led_plain h, ite_self]⟩
theorem side_view (s : Bool) (o) : Side (view (G := G) s) o fun _ o' => o' = o := .map (side_send s (by rintro _ _ ⟨⟩) o)
theorem side_after (m : Marks G) (s r relay y h o) : Side (after m s r relay (up y h)) o fun a o' => a.2.runs = m.runs ∧ o' = o :=
  (side_send s (by rintro _ _ ⟨⟩) o).bind fun _ _ e => (side_view s _).bind fun _ _ e' => ⟨rfl, e'.trans e⟩
theorem side_route (l : Places) (idle x) {y : Ask G} (hy : ∀ j t, y ≠ .move (.start j t)) (m : Marks G) (o) :
    Side (Lines.route l idle x y m) o fun a o' => a.2.runs = m.runs ∧ o' = o := by
  have one (s) {q : Ask G} (h : Plain q) : Side ((·, m) <$> send s q) o fun a o' => a.2.runs = m.runs ∧ o' = o :=
    .map ((side_send s h o).mono fun _ _ e => ⟨rfl, e⟩)
  rcases y with ((⟨⟨y, h⟩ | _ | _⟩ | b) | ⟨j, t⟩ | _ | _ | ⟨c, v⟩ | _ | _) | p
  · cases y
    case net r j y =>
      rw [Marking.Spot.route_net]
      split_ifs
      · exact ⟨rfl, rfl⟩
      refine .map ((side_after ..).mono fun a _ e => ⟨?_, e.2⟩)
      dsimp only
      split_ifs
      · cases m.gs.tries r j y <;> exact e.1
      · exact e.1
    case relay => exact side_after ..
    case turn => exact side_after ..
    case look => exact (side_view _ _).bind fun _ _ e => (side_view _ _).bind fun _ _ e' => ⟨rfl, e'.trans e⟩
    all_goals exact one _ (by rintro _ _ ⟨⟩)
  case move.start => exact (hy _ _ rfl).elim
  case move.pass =>
    show Side (Option.elim _ _ _) _ _
    cases m.runs[c]? with
    | none => exact ⟨rfl, rfl⟩
    | some y =>
      simp only [Option.elim]
      split_ifs
      · exact ⟨rfl, rfl⟩
      refine .map ((side_send _ (by rintro _ _ ⟨⟩) o).mono fun a _ e => ⟨?_, e⟩)
      dsimp only
      split_ifs <;> rfl
  case move.look => exact (side_send _ (by rintro _ _ ⟨⟩) _).bind fun _ _ e => (side_send _ (by rintro _ _ ⟨⟩) _).bind fun _ _ e' => ⟨rfl, e'.trans e⟩
  all_goals exact one _ (by rintro _ _ ⟨⟩)

variable (x : Fin 128) (i : ℕ)
def Inv (m : Marks G) (o : Pat) : Prop := ∀ s ∈ o, chosen x i (m.runs.map (·.2.2)) = some (x, s)
theorem patterns_append (ts : List (Moulin.Engine.Task (eng G))) (t) : ∃ l, patterns x (ts ++ [t]) = patterns x ts ++ l := by
  unfold patterns
  rw [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split
  · exact ⟨[], by simp⟩
  next b _ =>
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dedup_cons]
  split_ifs
  · exact ⟨[], by simp⟩
  · exact ⟨[b], List.reverse_cons ..⟩
theorem chosen_append {ts : List (Moulin.Engine.Task (eng G))} {t c} (h : chosen x i ts = some c) : chosen x i (ts ++ [t]) = some c := by
  obtain ⟨l, e⟩ := patterns_append x ts t
  unfold chosen at h ⊢
  rw [e]
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hs).1, hs]; rfl
theorem led_idle {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) (o) :
    Asks (.move (.start idle.1 idle.2)) o ∧ ∀ r, led (F := ProtocolLayer.face G) (.move (.start idle.1 idle.2)) r o = o := by
  obtain ⟨j, ⟨k⟩⟩ := idle
  obtain ⟨-, ρ, rfl, -, -, b⟩ := hi
  refine ⟨fun _ _ e h => ?_, fun r => ?_⟩
  · cases e; exact (b h).elim
  · obtain ⟨_ | _, _⟩ := r
    exacts [rfl, if_neg b]
theorem step (l : Places) {idle : Party G × Moulin.Engine.Task (eng G)} (hi : Idle x idle) (y : Ask G) (m : Marks G) (o) (h : Inv x i m o) :
    Side (route l idle x i y m) o fun a o' => Inv x i a.2 o' := by
  have other (hy : ∀ j t, y ≠ .move (.start j t)) : Side (Lines.route l idle x y m) o fun a o' => Inv x i a.2 o' :=
    (side_route l idle x hy m o).mono fun a o' e => by unfold Inv; rw [e.1, e.2]; exact h
  rcases y with (_ | ⟨j, t⟩ | _ | _ | _ | _ | _) | p
  case move.start =>
    simp only [route]
    split_ifs
    swap
    · exact h
    generalize ha : aim m (chosen x i (m.runs.map (·.2.2) ++ [t])) t = a
    have grow (s) : Inv x i { m with runs := m.runs ++ [(s, j, t)] } o := fun c hc => by
      simpa only [List.map_append, List.map_singleton] using chosen_append x i (t := t) (h c hc)
    have made (n) (e : a.2 = ⟨.make n⟩) (s : a.1 = true) : chosen x i (m.runs.map (·.2.2) ++ [t]) = some (x, pattern (eng G) n) := by
      subst ha
      obtain ⟨ρ | _ | _⟩ := t <;> cases e
      have q : lane G n = chosen x i _ := of_decide_eq_true s
      obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 q.symm
      rw [← q, lane, ← (Prod.mk.inj e).1]
    obtain ⟨s, y⟩ := a
    refine ⟨fun e j' n q _ c hc => ?_, fun r => ?_⟩
    · cases q
      exact (Prod.mk.inj (Option.some.inj ((chosen_append x i (h c hc)).symm.trans (made n rfl e)))).2
    show Side (if r.1.isSome then _ else _) _ _
    obtain ⟨_ | r, u⟩ := r
    · refine (show Inv x i m _ from ?_)
      obtain ⟨_ | _ | _⟩ := y <;> exact (ite_self o).symm ▸ h
    have now : Inv x i { m with runs := m.runs ++ [(s, j, t)] } (if s then led (F := ProtocolLayer.face G) (.move (.start j y)) (some r, u) o else o) := by
      cases s
      · exact grow _
      obtain ⟨n | _ | _⟩ := y
      · show Inv x i _ (if (honest ((eng G).on n)).head? = some j then some (pattern (eng G) n) else o)
        split_ifs
        · rintro _ ⟨⟩
          simpa only [List.map_append, List.map_singleton] using made n rfl rfl
        · exact grow _
      all_goals exact grow _
    refine ⟨fun _ => (led_idle x hi _).1, fun r' => ?_⟩
    show Inv x i _ (if _ then led (F := ProtocolLayer.face G) (.move (.start idle.1 idle.2)) r' _ else _)
    rw [(led_idle x hi _).2, ite_self]
    exact now
  all_goals exact other nofun
theorem evened : Evened := fun G α l nb last idle x i B hi => by
  refine Ev.aside (P := fun _ _ => True) ?_ _
  have (p : Prog (Ask G) (Reply G) α) (z : (apart l nb last idle x i).σ) (o) (h : Inv x i z.1 o) :
      Ev (p.serve (apart l nb last idle x i).host z) o fun _ _ => True := by
    induction p generalizing z o with
    | ret b => trivial
    | draw q f ih => exact fun b _ => ih b z o h
    | ask y f ih =>
      have a : Ev ((apart l nb last idle x i).host y z) o fun r o' => Inv x i r.2.1 o' :=
        .map (Side.serve (fun _ _ => rfl) (fun _ _ => keeps_via (fun | .inl e => e.elim | .inr z => keeps_ask l nb last z) _)
          (step x i l hi y z.1 o h) z.2)
      exact a.bind fun r o' e => ih r.1 r.2 o' e
  exact (this _ _ none fun _ h => nomatch h).bind fun _ _ _ => trivial
end MoulinUnaided.Whole.Lines.Key
