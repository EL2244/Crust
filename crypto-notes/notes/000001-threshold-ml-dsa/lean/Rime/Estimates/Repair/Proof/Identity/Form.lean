import Rime.Estimates.Repair.Proof.Identity.Code
import Rime.Estimates.Repair.Proof.Identity.Plan
import Rime.Estimates.Repair.Proof.Identity.Shape
import Rime.Proof.Identity.Form
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (Todo asks_map asks_route hedged short_certify short_round)
variable {G : Setting} {T : Signer G} {α β ι : Type}

def After (a : Run G) (o : Option (Run G)) : Prop := ∀ b ∈ o, b.round = a.round + 1 ∧ b.sigma = a.sigma
def Shape (a : Run G) : Todo G.W.identity (Next G) × Dig → Prop
  | (.done b, _) => After a b.2
  | (.sign c _ _ k, _) => (a.round = 1 ∨ a.round = 4) ∧ (context c).length < 256 ∧ ∀ s, After a (k s).2
def Ends (P : α → Prop) (p : Y T α) : Prop := Leaves (∀ a ∈ ·, P a) p.run
theorem ends_pure {P : α → Prop} {a : α} (h : P a) : Ends (T := T) P (pure a) := fun _ e => by cases e; exact h
theorem ends_failure {P : α → Prop} : Ends (T := T) P failure := fun _ e => by cases e
theorem ends_bind {P : β → Prop} {p : Y T α} {f : α → Y T β} (h : ∀ a, Ends P (f a)) : Ends P (p >>= f) :=
  leaves_bind (p := p.run) (leaves_true _) fun | some a, _ => h a | none, _ => fun _ e => by cases e
theorem ends_map {P : β → Prop} {p : Y T α} {f : α → β} (h : Ends (fun a => P (f a)) p) : Ends P (f <$> p) :=
  leaves_bind (p := p.run) h fun | some a, u => ends_pure (T := T) (u a rfl) | none, _ => fun _ e => by cases e
theorem shape_todo (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : Ends (Shape a) (todo (T := T) p i a r) := by
  cases a <;> cases r
  case one.one =>
    rw [todo]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact ends_pure ⟨.inl rfl, short_round, fun _ _ e => by cases e; exact ⟨rfl, rfl⟩⟩
  case four.four =>
    rw [todo]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only
    exact ends_pure ⟨.inr rfl, short_certify, fun _ _ e => by cases e⟩
  case two.two | three.three =>
    refine ends_map ?_
    rw [Run.step]
    repeat' first | with_reducible refine ends_bind fun _ => ?_ | dsimp only | split
    all_goals exact ends_pure fun _ e => by cases e; exact ⟨rfl, rfl⟩
  all_goals exact ends_map ends_failure

def Quiet : Ora T ⊕ Cell G → Prop
  | .inl (.h (.draw ..)) | .inr (.seed _ (.run ..)) => False
  | .inl _ | .inr (.seed ..) => True
  | .inr _ => False
theorem quiet_base (z : Ora T) (h : Tame z) : Rime.Keygen.Asks Quiet (base z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact h.elim | exact ⟨trivial, fun _ => trivial⟩
theorem quiet_priv (i : Party G) (z : Ora T) (h : Tame z) : Rime.Keygen.Asks Quiet (priv i z) := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact h.elim | exact ⟨trivial, fun _ => trivial⟩
theorem quiet_brought (s : State T) (x : Call T) : Rime.Keygen.Asks Quiet ((brought s x).run.via base) :=
  asks_route quiet_base (tame_brought s x)
theorem quiet_found (f : Forgery G) (s : Now T) : Rime.Keygen.Asks Quiet (Shell.found f s) := by
  unfold Shell.found
  cases s.2.forged with
  | none => exact asks_map _ (asks_route quiet_base (on_elim (on_pure _) fun _ => tame_certs ..))
  | some y => trivial

def swap (I : List (Party G × Option (Run G))) (P : List (Past G)) (t : St T) : St T :=
  (({ t.1.1 with runs := I }, { t.1.2 with past := P }), t.2)
def job (x : HonestParty G → Key) (vk : Option G.W.identity.VK) (i : Party G) : Option (Job G.W.identity β) → Asked G →
    (Option β × List (Party G × Signed)) × Asked G
  | none, L => ((none, []), L)
  | some (.done b), L => ((some b, []), L)
  | some (.sign c m rnd k), L => if h : Honest i then let q : Sg G := (⟨i, h⟩, (context c, m.bytes), rnd)
      ((((signs x q).filter fun s => ∃ v ∈ vk, G.W.identity.verify v (context c) m.bytes s).map k,
        (signs x q).toList.map fun _ => (i, context c, m.bytes)), after x q L) else ((none, []), L)
theorem job_eq (x : HonestParty G → Key) (vk i) (j : Option (Job G.W.identity β)) (L : Asked G) :
    (Job.run (T := T) vk i j).serve (track x) L = pure (job x vk i j L) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · rfl
  · rfl
  · simp only [Job.run, job]; split_ifs <;> rfl
def moved (t : St T) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (g : Dig)
    (o : (Option (Next G) × List (Party G × Signed)) × Asked G) : St T :=
  (({ t.1.1 with runs := t.1.1.runs.set m (i, o.1.1.bind (·.2)) }, { t.1.2 with
    signed := o.1.2 ++ t.1.2.signed
    past := o.1.1.elim t.1.2.past fun x => t.1.2.past.modify m fun q => { q with steps := q.steps ++ [(a, r, x.1, g)] } }), t.2.1, o.2)
def settle (t : St T) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (j : Option (Job G.W.identity (Next G) × Dig)) :
    Low T (Option (Message G) × St T) :=
  let o := job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2
  (·, moved t m i a r ((j.map (·.2)).getD 0) o) <$> o.1.1.elim ((a.spill i r).run.via (priv i)) fun x => pure (some x.1)
def drawn (sigma : Dig) : Option (Todo G.W.identity β × Dig) → Low T (Option (Job G.W.identity β × Dig))
  | none => pure none
  | some (.done b, g) => pure (some (.done b, g))
  | some (.sign c m U k, g) => base (.h (.draw sigma U .sig)) >>= fun rnd => pure (some (.sign c m rnd k, g))
def stepped (p : Description G) (m : ℕ) (i : Party G) (a : Run G) (r : Reply G) (t : St T) : Low T (Option (Message G) × St T) :=
  (todo p i a r).run.via (priv i) >>= fun y => drawn a.sigma y >>= settle t m i a r
theorem plan_priv (p : Description G) (i : Party G) (a : Run G) (r : Reply G) :
    (plan (T := T) p i a r).run.via (priv i) = (todo p i a r).run.via (priv i) >>= drawn a.sigma := by
  rw [plan_todo]
  refine (Hop.via_bind (priv i) (todo p i a r).run _).trans (congrArg _ (funext fun y => ?_))
  rcases y with _ | ⟨b | ⟨c, m, U, k⟩, g⟩ <;> rfl
set_option linter.unusedSectionVars false
variable [Spares]
theorem step_step (m : ℕ) (r : Reply G) (t : St T) : step (.step m r) t = if t.1.2.forged.isSome then pure (none, t) else
    (brought t.1.1 (.step m r)).run.via base >>= fun l => match spot t.1 l with
      | some f => pure (none, (t.1.1, { t.1.2 with forged := f }), t.2)
      | none => match t.1.1.description, t.1.1.runs[m]? with
        | some p, some (i, some a) => stepped p m i a r t
        | _, _ => pure (none, t) := by
  unfold step; rw [served_eq (.step m r) nofun]; unfold Shell.serve
  simp only [Call.isOra, Bool.false_eq_true, false_or]
  split_ifs
  · rfl
  rw [serve_then, low_track, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun l => ?_)
  dsimp only
  split
  · rename_i f e; simp only [e]; rfl
  rename_i e; simp only [e, work']
  split
  · rename_i p i a hp hi
    simp only [hp, hi]
    rw [serve_then, as, low_track, bind_map_left, _root_.map_bind, plan_priv, stepped, LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun y => congrArg _ (funext fun j => ?_))
    rw [serve_then, job_eq, pure_bind, serve_then, settle, ← hp]
    dsimp only
    generalize job t.2.1 (t.1.1.vk i) i (j.map (·.1)) t.2.2 = o
    rcases o with ⟨⟨_ | x, l'⟩, L'⟩
    · rw [Option.elim_none, Option.elim_none, as, low_track, bind_map_left, _root_.map_bind]; rfl
    · rfl
  · rename_i no; split
    · rename_i p i a hp hi; exact (no p i a hp hi).elim
    · rfl
def pastOf (t : St T) (i : Party G) : Option (Message G × Run G) → List (Past G)
  | some (_, .one sigma rs e) => t.1.2.past ++ [⟨i, sigma, rs, e, []⟩]
  | _ => t.1.2.past
def started (p : Description G) (i : Party G) (t : St T) : Low T (Option (Message G) × St T) :=
  base (.h (.description p)) >>= fun pid => sample (unif Key) >>= fun r => cell (.seed i (.run pid r)) >>= fun s =>
    (fun o => (o.map (·.1), swap (t.1.1.runs ++ [(i, o.map (·.2))]) (pastOf t i o) t)) <$> (opened i pid s).run.via (priv i)
def May (i : Party G) (t : St T) : Prop := t.1.2.forged = none ∧ Honest i ∧ t.1.1.runs.length < G.W.qRun ∧
  (i = G.W.h → t.1.1.runs.countP (·.1 = i) < G.W.qG)
theorem step_start (i : Party G) (t : St T) : step (.start i) t =
    t.1.1.description.elim (pure (none, t)) fun p => if May i t then started p i t else pure (none, t) := by
  obtain ⟨⟨⟨seed, vk, params, away, insts, signers, links, log⟩, ⟨past, signed, _ | f⟩⟩, x, L⟩ := t
  swap
  · have : ¬ May (T := T) i ((⟨seed, vk, params, away, insts, signers, links, log⟩, ⟨past, signed, some f⟩), x, L) := fun h => nomatch h.1
    simp only [this, if_false]
    unfold step; rw [served_eq (.start i) nofun]; unfold Shell.serve
    rw [if_pos (.inr rfl)]; cases params <;> rfl
  unfold step; rw [served_eq (.start i) nofun]; unfold Shell.serve
  rw [if_neg (by simp [Call.isOra])]
  show _ <$> (work' (.start i) _).serve (track x) L = _
  simp only [work', answer₁, Call.isOra, partyOf, Bool.false_eq_true, if_false, Still.answer]
  rw [← low_map, low_track, Functor.map_map, Functor.map_map]
  cases params with
  | none => refine congrArg Prog.ret ?_; simp
  | some p =>
    simp only [Option.elim_some, May, true_and]
    split_ifs
    · rw [Hop.via_map, Functor.map_map]
      refine congrArg (Prog.ask _) (funext fun pid => congrArg (Prog.draw _) (funext fun r => congrArg (Prog.ask _) (funext fun σ => ?_)))
      refine congrArg (· <$> (opened i pid σ).run.via (priv i)) (funext fun o => ?_)
      simp only [List.getElem?_concat_length, swap]
      rcases o with _ | ⟨y, _ | _ | _ | _⟩ <;> rfl
    · refine congrArg Prog.ret ?_; simp
def Aside : Call T → Prop
  | .name _ | .recover .. | .request .. | .spare .. | .adopt .. | .away _ (.ack ..) | .away _ (.round ..) | .away _ (.certify ..) | .away _ (.reopen ..) => True
  | _ => False
theorem aside_away {j : Party G} {x : Away G} (h : Aside (T := T) (.away j x)) : ∀ z r, x ≠ .run z r := by
  rintro z r rfl; exact h.elim
theorem step_aside {c : Call T} (h : Aside c) (t : St T) : ∃ q : Low T (c.Reply × St T), Rime.Keygen.Asks Quiet q ∧
    ∀ I P, step c (swap I P t) = (fun r => (r.1, swap I P r.2)) <$> q := by
  obtain ⟨⟨s, g⟩, x, L⟩ := t
  by_cases fr : ∃ n o q, c = .spare n o q ∧ Spares.free = true
  · obtain ⟨n, o, q, rfl, e⟩ := fr
    refine ⟨pure (s.spared True n o q, (s, g), x, L), trivial, fun I P => ?_⟩
    simp only [step, served, e, if_true]; rfl
  have sv (t : Now T) : served Spares.free c t = Shell.serve c t := by
    cases c <;> first | rfl | exact if_neg fun e => fr ⟨_, _, _, rfl, e⟩
  have o : c.isOra = false := by cases c <;> first | rfl | exact h.elim
  have re : ∃ y, refused c = pure y := by cases c <;> first | exact ⟨_, rfl⟩ | exact h.elim
  obtain ⟨y, re⟩ := re
  by_cases f : g.forged.isSome
  · refine ⟨pure (y, (s, g), x, L), trivial, fun I P => ?_⟩
    unfold step; rw [sv]; unfold Shell.serve
    rw [if_pos (.inr f), re]; rfl
  have main : ∃ q : Low T (c.Reply × St T), Rime.Keygen.Asks Quiet q ∧ ∀ I P,
      (fun r => (r.1.1, r.1.2, x, r.2)) <$> (work' c (swap I P ((s, g), x, L)).1).serve (track x) L =
        (fun r => (r.1, swap I P r.2)) <$> q := by
    have plain (q : X T (c.Reply × State T)) (a : Rime.Keygen.Asks Tame q) (w : ∀ t : Now T, work' c t =
        (fun r => (r.1, r.2, t.2)) <$> Shell.low (answer₁ c t.1))
        (e : ∀ I, Still.answer c { s with runs := I } = (fun r => (r.1, { r.2 with runs := I })) <$> q) (j : Party G)
        (hj : ∀ u : State T, partyOf u c = j) : ∃ q : Low T (c.Reply × St T), Rime.Keygen.Asks Quiet q ∧ ∀ I P,
        (fun r => (r.1.1, r.1.2, x, r.2)) <$> (work' c (swap I P ((s, g), x, L)).1).serve (track x) L =
          (fun r => (r.1, swap I P r.2)) <$> q := by
      refine ⟨(fun r => (r.1, (r.2, g), x, L)) <$> q.via (priv j), asks_map _ (asks_route (quiet_priv j) a), fun I P => ?_⟩
      rw [w, ← low_map, low_track, answer₁, o, hj]
      simp only [Bool.false_eq_true, if_false, swap, e, Hop.via_map, Functor.map_map]
    cases c with
    | name p => exact plain (Still.answer (.name p) s) trivial (fun _ => rfl) (fun I => by
        simp only [Still.answer]; split_ifs <;> rfl) _ fun _ => rfl
    | recover i r =>
      refine plain (Still.answer (.recover i r) s) ?_ (fun _ => rfl) (fun I => ?_) _ fun _ => rfl
      all_goals simp only [Still.answer]; split
      · split_ifs
        · exact Rime.Keygen.asks_bind (tame_recover ..) fun | none => asks_map _ (tame_unboxed ..) | some _ => trivial
        · trivial
      · trivial
      · split_ifs
        · simp only [_root_.map_bind, Functor.map_map]
        · rfl
      · rfl
    | request n l u =>
      refine plain (Still.answer (.request n l u) s) ?_ (fun _ => rfl) (fun I => ?_) _ fun _ => rfl
      all_goals simp only [Still.answer]; split
      · exact asks_map _ (Rime.Keygen.asks_via (fun z => by cases z <;> first | exact ⟨trivial, fun _ => trivial⟩ | trivial) _)
      · trivial
      · rw [Functor.map_map]
      · rfl
    | spare n u q => exact plain (Still.answer (.spare n u q) s) trivial (fun _ => rfl) (fun I => rfl) _ fun _ => rfl
    | adopt r q l =>
      refine plain (Still.answer (.adopt r q l) s) ?_ (fun _ => rfl) (fun I => ?_) _ fun _ => rfl
      all_goals simp only [Still.answer]; split
      · split_ifs
        · exact Rime.Keygen.asks_bind (tame_check ..) fun | none => trivial | some _ => asks_map _ (tame_install ..)
        · trivial
      · trivial
      · split_ifs
        · rw [_root_.map_bind]
          exact congrArg _ (funext fun | none => rfl | some _ => by dsimp only; rw [Functor.map_map]; rfl)
        · rfl
      · rfl
    | away i a =>
      have na := aside_away h
      refine ⟨if Honest i ∧ ∀ p ∈ s.description, a.root ≠ some (.inl p) then (planAway (s.vk i) a).run.via (priv i) >>= fun j =>
          let o := job x (s.vk i) i j L
          pure (o.1.1, ({ s with away := (a.root.bind Sum.getLeft?).toList ++ s.away }, { g with signed := o.1.2 ++ g.signed }), x, o.2)
        else pure (none, (s, g), x, L), ?_, fun I P => ?_⟩
      · split_ifs
        · exact Rime.Keygen.asks_bind (asks_route (quiet_priv i) (tame_planAway _ a na)) fun _ => trivial
        · trivial
      have w : work' (.away i a) (swap I P ((s, g), x, L)).1 = if Honest i ∧ ∀ p ∈ s.description, a.root ≠ some (.inl p) then
          (as i (planAway (s.vk i) a) >>= fun j => Job.run (s.vk i) i j >>= fun o =>
            pure (o.1, { s with runs := I, away := (a.root.bind Sum.getLeft?).toList ++ s.away }, { g with past := P, signed := o.2 ++ g.signed }))
          else pure (none, { s with runs := I }, { g with past := P }) := rfl
      rw [w]
      split_ifs
      · rw [serve_then, as, low_track, bind_map_left, _root_.map_bind, _root_.map_bind]
        refine congrArg _ (funext fun j => ?_)
        rw [serve_then, job_eq, pure_bind]; rfl
      · rfl
    | _ => exact h.elim
  obtain ⟨q, a, e⟩ := main
  have b (I) : brought { s with runs := I } c = brought s c := by
    cases c with
    | away j u => cases u <;> rfl
    | _ => first | rfl | exact h.elim
  refine ⟨(brought s c).run.via base >>= fun l => match spot (s, g) l with
    | some f => pure (y, (s, { g with forged := f }), x, L) | none => q, Rime.Keygen.asks_bind (quiet_brought ..) fun l => ?_, fun I P => ?_⟩
  · split
    exacts [trivial, a]
  unfold step; rw [sv]; unfold Shell.serve
  rw [if_neg (by simpa [o, swap] using f), serve_then, low_track, bind_map_left, _root_.map_bind, _root_.map_bind]
  refine congrArg₂ _ (congrArg (fun u : Y T _ => u.run.via base) (b I)) (funext fun l => ?_)
  show _ <$> (match spot (s, g) l with | some f => _ | none => _ : Full T _).serve _ _ = _
  cases spot (s, g) l with
  | none => exact e I P
  | some f => dsimp only; rw [re]; rfl
theorem step_swap {c : Call T} (h : Aside c) (I P) (t : St T) : step c (swap I P t) = (fun r => (r.1, swap I P r.2)) <$> step c t := by
  obtain ⟨q, -, e⟩ := step_aside h t
  rw [e, show step c t = _ from e t.1.1.runs t.1.2.past, Functor.map_map]; rfl
theorem step_quiet {c : Call T} (h : Aside c) (t : St T) : Rime.Keygen.Asks Quiet (step c t) := by
  obtain ⟨q, a, e⟩ := step_aside h t
  rw [show step c t = _ from e t.1.1.runs t.1.2.past]; exact asks_map _ a
theorem step_keeps {c : Call T} (h : Aside c) (t : St T) : Leaves (fun r => r.2.1.1.runs = t.1.1.runs) (step c t) := by
  rw [show step c t = _ from step_swap h t.1.1.runs t.1.2.past t]; exact leaves_map _ fun _ => rfl
theorem step_ora (z : Ora T) (t : St T) : step (.ora z) t = (·, t) <$> base z := rfl
end Rime.Estimates.Repair.Still.Identity
