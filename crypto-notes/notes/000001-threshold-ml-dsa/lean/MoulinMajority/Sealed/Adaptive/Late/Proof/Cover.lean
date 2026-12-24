import MoulinMajority.Sealed.Adaptive.Late.Proof.Same
/-! # Each adversary of the game without late names has a counterpart -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {x : Act G} {z : Stand G} {w w' : World G} {l : List ℕ} {c : ℕ} {r : Broadcast G} {p : Private G}

/-- The runs of the list read no names, and no other run takes late names. -/
def Listed (w : World G) (l : List ℕ) : Prop := ∀ c, (c ∈ l → ∃ a ∈ w.runs[c]?, a.transcript.past ≠ [] ∨ a.wait = none) ∧
  (c ∉ l → ∀ a ∈ w.runs[c]?, a.transcript.past = [] ∨ a.wait = none)
theorem Listed.map (h : Listed w l) (f : PrepRun G → PrepRun G) (e : w'.runs = w.runs.map f)
    (hf : ∀ a, (f a).transcript = a.transcript ∧ (a.wait = none → (f a).wait = none)) : Listed w' l := fun c => by
  rw [e, List.getElem?_map]
  refine ⟨fun m => ?_, fun m b hb => ?_⟩
  · obtain ⟨a, ha, u⟩ := (h c).1 m
    exact ⟨f a, by rw [Option.mem_def.1 ha]; rfl, u.imp (by rw [(hf a).1]; exact id) (hf a).2⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hb
    exact ((h c).2 m a ha).imp (by rw [(hf a).1]; exact id) (hf a).2
theorem Listed.set (h : Listed w l) {a b : PrepRun G} (ha : w.runs[c]? = some a) (e : w'.runs = w.runs.set c b) {l' : List ℕ} (u : l' = l ∨ l' = c :: l)
    (hb : if c ∈ l' then b.transcript.past ≠ [] ∨ b.wait = none else b.transcript.past = [] ∨ b.wait = none) : Listed w' l' := fun n => by
  by_cases k : c = n
  · subst k
    rw [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1]
    exact ⟨fun m => ⟨b, rfl, by rwa [if_pos m] at hb⟩, fun m _ q => by cases q; rwa [if_neg m] at hb⟩
  · have : n ∈ l' ↔ n ∈ l := by rcases u with rfl | rfl <;> simp [Ne.symm k]
    rw [e, List.getElem?_set_ne k, this]; exact h n
theorem Listed.begun (h : Listed w l) (j t) : Listed (w.begun Task.plan j t) l := fun c => by
  refine ⟨fun m => ?_, fun m b hb => ?_⟩
  · obtain ⟨a, ha, u⟩ := (h c).1 m
    exact ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1).trans ha, u⟩
  · by_cases k : c < w.runs.length
    · exact (h c).2 m b ((List.getElem?_append_left k).symm.trans hb)
    · have := List.mem_of_getElem? ((List.getElem?_append_right (not_lt.1 k)).symm.trans hb)
      rw [List.mem_singleton.1 this]; exact .inl rfl
section
variable [Bad]
theorem listed_reply (h : Listed w l) {y : Response G × World G} (m : Moves Task.plan w (.reply c r p) y) :
    Listed y.2 (if spoke y.1 then c :: l else l) := by
  obtain ⟨μ, rfl⟩ := m
  have two {v : Response G} : (if spoke v then c :: l else l) = l ∨ (if spoke v then c :: l else l) = c :: l := by
    split_ifs; exacts [.inr rfl, .inl rfl]
  rcases hh : w.hears c r p with _ | (v | q)
  · rw [answer_reply_none _ μ w hh]; exact h
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ μ w ha hh]
    exact h.set ha rfl two (by split_ifs <;> exact .inr rfl)
  · obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
    rw [answer_reply_id μ ha hh]
    have e : (w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩).runs = w.runs := by
      unfold World.drawn; split
      · split_ifs <;> rfl
      · rfl
    refine h.set ha ((settle_form μ q).1.trans (by rw [e])) two ?_
    cases q with
    | send s k => exact (if_pos List.mem_cons_self).mpr (.inl (List.cons_ne_nil _ _))
    | ask x _ => exact x.elim
    | _ => split_ifs <;> exact .inr rfl
theorem listed_other (h : Listed w l) {x : Move G} (hx : ∀ c r p, x ≠ .reply c r p) {y : x.Reply × World G} (m : Moves Task.plan w x y) : Listed y.2 l := by
  obtain ⟨μ, rfl⟩ := m
  cases x with
  | start j t =>
    rw [answer_start]
    show Listed (if w.Starts j t (μ.takes t j) then ((.sent {}, w.begun Task.plan j t) : Response G × World G) else (.quiet, w)).2 l
    split_ifs; exacts [h.begun j t, h]
  | abort c =>
    rw [answer_stop]
    rcases ha : w.runs[c]? with _ | a
    exacts [h, h.set ha rfl (.inl rfl) (by split_ifs <;> exact .inr rfl)]
  | look => exact h
  | online x => exact h
  | reply c r p => exact (hx c r p rfl).elim
/-- A run of the list reads no names. -/
theorem deaf {m : Type → Type 1} [Monad m] [LawfulMonad m] (μ : Mode G m) {p' : Private G} (e : p'.received = p.received) (e' : p'.spoiled = p.spoiled)
    (h : ∃ a ∈ w.runs[c]?, a.transcript.past ≠ [] ∨ a.wait = none) : answer Task.plan μ (.reply c r p') w = answer Task.plan μ (.reply c r p) w := by
  obtain ⟨a, ha, u⟩ := h
  have same : w.hears c r p' = w.hears c r p := by simp only [World.hears, Run.take, e, e']
  rcases hh : w.hears c r p with _ | (v | q) <;> rw [hh] at same
  · rw [answer_reply_none _ μ w hh, answer_reply_none _ μ w same]
  · rw [answer_reply_word _ μ w ha hh, answer_reply_word _ μ w ha same]
  · obtain ⟨a', ha', t, -⟩ := hears_inr.1 hh
    cases ha'.symm.trans ha
    obtain ⟨k, -, -, wt, -⟩ := take_inr.1 t
    have n : a.transcript.past.length ≠ 0 := fun n => u.elim (· (List.length_eq_zero_iff.1 n)) fun v => by rw [v] at wt; cases wt
    rw [answer_reply _ μ w ha hh, answer_reply _ μ w ha same]
    simp only [heard, if_neg n, e]
end
theorem Sure.congr {P : α → Prop} {q : X α} (h : Sure P q) {f f' : α → X β} (e : ∀ a, P a → f a = f' a) : q >>= f = q >>= f' := by
  obtain ⟨y, rfl⟩ := h
  rw [bind_map_left, bind_map_left]
  exact bind_congr fun a => e a.1 a.2
theorem sure_other (h : Listed z.w l) (hx : ∀ c r p, x ≠ .move (.reply c r p)) : Sure (fun y => Listed y.2.w l) (z.answer x) := by
  let _ := Bad.of z.fallen
  have plain (x : Move G) (hx : ∀ c r p, x ≠ .reply c r p) : Sure (fun y : x.Reply × Stand G => Listed y.2.w l)
      ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (mode realHooks fun _ _ _ => pure 0) x (z.w, z.s)) :=
    (sure_host _ x _).map fun _ e => listed_other h hx e
  match x, hx with
  | .fall j, _ =>
    refine .pure ?_
    split_ifs
    exacts [h.map (z.leave j) rfl fun a => ⟨rfl, fun e => by simp [Stand.leave, e]⟩, h]
  | .move (.start j t), _ =>
    refine Sure.map (Sure.run (p := fun r : Response G × World G => Listed r.2 l) ?_ z.s) fun _ h => h
    rw [begin_eq]
    refine (Sure.any _).bind fun b _ => .pure ?_
    split_ifs; exacts [h.begun j t, h]
  | .move (.online (.sign c ts msg)), _ => exact (Sure.any _).map fun _ _ => h
  | .move (.abort c), _ => exact plain (.abort c) nofun
  | .move .look, _ => exact plain .look nofun
  | .move (.online (.ora o)), _ => exact plain (.online (.ora o)) nofun
  | .move (.online (.next c r p)), _ => exact plain (.online (.next c r p)) nofun
  | .move (.online .look), _ => exact plain (.online .look) nofun
  | .move (.reply c r p), hx => exact (hx c r p rfl).elim
theorem answer_once (h : Listed z.w l) : z.answerLate (.move (.reply c r (if c ∈ l then { p with named := fun _ => none } else p))) =
    z.answer (.move (.reply c r p)) := by
  let _ := Bad.of z.fallen
  by_cases m : c ∈ l
  · have e : Act.Early z (.move (.reply c r { p with named := fun _ => none })) := fun a _ _ _ => funext fun j => by simp [renamed]
    rw [if_pos m, Stand.answerLate, late_of_early e]
    show _ <$> host _ (.reply c r (z.names c _)) _ = _ <$> host _ (.reply c r (z.names c p)) _
    rw [host, host, deaf (p := z.names c p) _ (by unfold Stand.names; split_ifs <;> rfl) (by unfold Stand.names; split_ifs <;> rfl) ((h c).1 m)]
  · rw [if_neg m]
    refine congrArg (Stand.answer (.move (.reply c r p))) ?_
    have : z.w.runs.modify c (·.rename Task.plan p.named) = z.w.runs := List.ext_getElem? fun n => by
      rw [List.getElem?_modify]
      rcases e : z.w.runs[n]? with _ | a
      · rfl
      by_cases k : c = n
      swap; · simp [k]
      subst k
      refine congrArg some ((if_pos rfl).trans (if_neg fun u => ?_))
      rcases (h c).2 m a e with v | v <;> simp [v] at u
    simp only [Stand.late, World.late, this]
theorem serve_once : ∀ (A : Prog (Act G) Act.Reply α) (z : Stand G) (l : List ℕ), Listed z.w l →
    (once A l).serve Stand.answerLate z = A.serve Stand.answer z
  | .ret _, _, _, _ => rfl
  | .draw p k, z, l, h => congrArg (Prog.draw p) (funext fun b => serve_once _ _ _ h)
  | .ask x k, z, l, h => by
    have ih := fun y => serve_once (k y)
    by_cases hx : ∃ c r p, x = .move (.reply c r p)
    · obtain ⟨c, r, p, rfl⟩ := hx
      rw [once, Prog.serve, Prog.serve, answer_once h]
      let _ := Bad.of z.fallen
      refine Sure.congr (P := fun y : Response G × Stand G => Listed y.2.w (if spoke y.1 then c :: l else l)) ?_ fun y hy => ih _ _ _ hy
      exact (sure_host _ (.reply c r (z.names c p)) _).map fun _ e => listed_reply h e
    · push Not at hx
      have e : once (.ask x k) l = .ask x fun y => once (k y) l := by
        rcases x with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact (hx _ _ _ rfl).elim
      have e' : z.late x = z := by rcases x with (_ | _ | _ | _ | _) | _ <;> first | rfl | exact (hx _ _ _ rfl).elim
      rw [e]
      show (Stand.answerLate x z >>= fun y => (once (k y.1) l).serve _ y.2) = (Stand.answer x z >>= fun y => (k y.1).serve _ y.2)
      rw [Stand.answerLate, e']
      exact Sure.congr (sure_other h hx) fun y hy => ih _ _ _ hy
theorem calls_once {o : Act G → Bool} (ho : ∀ c r p p', o (.move (.reply c r p)) = o (.move (.reply c r p'))) :
    ∀ (A : Prog (Act G) Act.Reply α) (l : List ℕ) (n : ℕ), Law.Calls o A n → Law.Calls o (once A l) n
  | .ret _, _, _, _ => trivial
  | .draw _ k, l, n, h => fun b hb => calls_once ho (k b) l n (h b hb)
  | .ask x k, l, n, h => by
    have ih := fun y => calls_once ho (k y)
    rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _
    case move.reply => exact ⟨ho c r p _ ▸ h.1, fun y => ho c r p _ ▸ ih y _ _ (h.2 y)⟩
    all_goals exact ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
theorem coversFalls : CoversFalls := by
  intro G α A
  refine ⟨fun last => ?_, fun n h i => calls_once (fun _ _ _ _ => rfl) _ _ _ (h i), fun M h i => calls_once (fun _ _ _ _ => rfl) _ _ _ (h i)⟩
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  simp only [Game.play, gameFalls, gameFallsLate, Game.on, Hop.raise_lower, Hop.play]
  show ((once (A ()) []).serve Stand.answerLate .init >>= _) = ((A ()).serve Stand.answer .init >>= _)
  rw [serve_once _ _ _ fun c => ⟨fun m => (List.not_mem_nil m).elim, fun _ _ h => by simp [Stand.init, GameState.init] at h⟩]
end MoulinMajority.Adaptive.Late
