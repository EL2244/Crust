import Graupel.Proof.LastMessage.QuietTool
import Graupel.Proof.OneMore.EndSplit
import Graupel.Proof.TwoWholeWideJoinTop
import Graupel.Statement.LastMessage.SignBox
import Graupel.Statement.Strong.Layers
open Common Common.Hop Graupel.OneMore Graupel.Proof.Sign Graupel.Proof.Signer Graupel.Proof.Up
/-! # Graupel: the notes of the layer guard follow the picks of the sums over honest parties -/
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Games
open Common.Hop (val once)
open Common (Game Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps Yields Output ballsOf)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (Ends added)
open Graupel.Proof.Two.Up.Held (Rosters Look Disks handing)
open Graupel.LastMessage (Does sideOk onLeft Watched)
open Graupel.OneMore (Tally Picked guard guarding marking askTop askHash)
open scoped ENNReal
theorem ranked_eq : rankedPoints = points Sign.row := rfl
attribute [local irreducible] least bestOffset offsetPoint firstGood
section
variable {Q α β σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {P P' : α → σ → Prop} {p : Prog Q R α} {s : σ}
/-- Each outcome under the host h meets P. -/
def All (h : (x : Q) → σ → PMF (R x × σ)) (P : α → σ → Prop) (p : Prog Q R α) (s : σ) : Prop :=
  ∀ r ∈ (lawWith h p s).support, P r.1 r.2
theorem All.pure {a} (u : P a s) : All h P (Pure.pure a) s := fun r m => by
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; exact u
theorem All.bind {P : β → σ → Prop} {f : α → Prog Q R β} (u : All h (fun a s => All h P (f a) s) p s) : All h P (p >>= f) s :=
  fun r m => by
    rw [Lock.with_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨y, a, b⟩ := m; exact u y a r b
theorem All.mono (u : All h P p s) (e : ∀ a s, P a s → P' a s) : All h P' p s := fun r m => e _ _ (u r m)
theorem All.map {P : β → σ → Prop} {f : α → β} (u : All h (fun a s => P (f a) s) p s) : All h P (f <$> p) s :=
  .bind (u.mono fun _ _ v => .pure v)
theorem All.and (u : All h P p s) (v : All h P' p s) : All h (fun a s => P a s ∧ P' a s) p s := fun r m => ⟨u r m, v r m⟩
theorem All.call {x : Q} {P : R x → σ → Prop} (u : ∀ r ∈ (h x s).support, P r.1 r.2) : All h P (Common.call x) s := fun r m => by
  obtain ⟨y, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 b; exact u _ a
theorem All.sample (q : PMF α) (u : ∀ a, P a s) : All h P (Common.sample q) s := fun r m => by
  obtain ⟨y, -, b⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 b; exact u _
theorem All.does {ok : (x : Q) → R x → Prop} {c : Q → Prop} {P : α → Prop} {I : σ → Prop}
    (step : ∀ x s, c x → I s → ∀ r ∈ (h x s).support, ok x r.1 ∧ I r.2) (u : Does ok c P p) :
    ∀ s, I s → All h (fun a s => P a ∧ I s) p s := by
  induction p with
  | ret a => exact fun s i => .pure ⟨u, i⟩
  | draw q k ih => exact fun s i r m => let ⟨b, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b (u b) s i r m
  | ask x k ih =>
    intro s i r m
    obtain ⟨b, hb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih b.1 (u.2 _ (step x s u.1 i b hb).1) b.2 (step x s u.1 i b hb).2 r m
theorem law_proj {h' : (x : Q) → σ' → PMF (R x × σ')} (π : σ' → σ)
    (e : ∀ x s, h x (π s) = (h' x s).map fun r => (r.1, π r.2)) (p : Prog Q R α) (s) :
    lawWith h p (π s) = (lawWith h' p s).map fun r => (r.1, π r.2) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (fun r : α × σ' => (r.1, π r.2)) (a, s)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show (h x (π s)).bind _ = ((h' x s).bind _).map _
    rw [e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem val_le_proj {h' : (x : Q) → σ' → PMF (R x × σ')} (π : σ' → σ)
    (e : ∀ x s, h x (π s) = (h' x s).map fun r => (r.1, π r.2)) {F F'} {s} (u : All h' (fun a s => F a (π s) ≤ F' a s) p s) :
    Hop.val h F p (π s) ≤ Hop.val h' F' p s := by
  rw [Hop.val, law_proj π e, Hyb.avg_map]; exact avg_le_avg u
theorem does_any {ok : (x : Q) → R x → Prop} (p : Prog Q R α) : Does ok (fun _ => True) (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ⟨trivial, fun r _ => ih r⟩
end
variable {E : Sign.Engine} {S : Up.Setup E} {C : Caps} (G : Ground C S)

/-! ## One call to the sums -/
/-- What the call x with its reply does to the tries. -/
def Moved (T : Up.Table E) (t : Up.Tries (Value S)) : (x : Held.Ask S) → x.Reply → Up.Tries (Value S) → Prop
  | .sum (.moment y) .., some w, t' => t.stage y.τ = .new ∧ t.used.length < C.tries ∧ ∃ α v, t' = t.after G.top T y α (w, v)
  | .sum (.tell τ) .., some _, t' => ∃ h, t.stage τ = .picked h ∧ t'.stage = update t.stage τ (.told h) ∧ t'.used = t.used
  | .sum (.close τ _) .., some _, t' => ∃ h, (t.stage τ).live = some h ∧ t'.stage = update t.stage τ .over ∧ t'.used = t.used
  | .sum (.ora z) .., o, t' => o = G.top z ∧ t'.stage = t.stage ∧ t'.used = t.used
  | _, _, t' => t'.stage = t.stage ∧ t'.used = t.used
def exactBox : (y : Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) → Two Up.Draws.Ans (Held.Both S) y → Prop
  | .inr (.inl z), o => o = G.top z
  | _, _ => True
theorem yields_up {δ : Type} (P : δ → Prop) (z : Sign.Top) : Yields (Does G.exactBox (fun _ => True) P) (up (S := S) z) (G.top z) :=
  fun k => propext ⟨fun u => u.2 _ rfl, fun u => ⟨trivial, fun _ e => e ▸ u⟩⟩
theorem does_handing (T : Up.Table E) (x : Held.Ask S) (d : Store S) : Does G.exactBox (fun _ => True)
    (fun r => G.Moved (added T d.1.e) d.1.t x r.1 r.2.1.t) (handing G.R C T up (fun c => call (Sum.inr (Sum.inr c))) pull x d) := by
  obtain ⟨s, d⟩ := d
  rcases x with e | ⟨x, r, n⟩ | q | ⟨p, ρ⟩
  · show (s.add G.R e).2.t.stage = _ ∧ (s.add G.R e).2.t.used = _
    unfold Held.State.add; split_ifs <;> exact ⟨rfl, rfl⟩
  · rcases x with z | x | x | τ | ⟨τ, l'⟩
    · exact .map (.map (.map (P := (· = G.top z)) ⟨trivial, fun _ e => e⟩ fun _ e => (⟨e, rfl, rfl⟩ :
        _ = G.top z ∧ s.t.stage = s.t.stage ∧ s.t.used = s.t.used)) fun _ e => e) fun _ e => e
    · refine .map (.map (P := fun r => r.2.stage = s.t.stage ∧ r.2.used = s.t.used) ?_ fun _ e => e) fun r e => by
        cases r.1 <;> exact e
      simp only [Up.Code.serve]; split_ifs
      exacts [(does_any _).then fun _ => (does_any _).then fun _ => .over (does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    · simp only [handing, Held.guarded]; split_ifs
      swap; · exact ⟨rfl, rfl⟩
      refine .map (.map (P := fun y => G.Moved (added T s.e) s.t (.sum (.moment x) r n) y.1 y.2) ?_ fun _ e => e) fun _ e => e
      simp only [Up.Code.serve]; split
      swap; · exact ⟨rfl, rfl⟩
      next α _ new =>
      split_ifs with ok
      swap; · exact ⟨rfl, rfl⟩
      refine (does_any _).then fun y => ?_
      cases m : x.m with
      | none => exact ⟨new, ok.2.1, α, y.2, by simp only [Up.Tries.after, Up.Moment.pick, m, Option.elim, Option.bind_none]⟩
      | some m' =>
        refine (Sign.yields_digest (Up.yields_hash (G.yields_up _)) _ _ _).mpr ((Up.yields_steer (G.yields_up _) _ _ _ _).mpr ?_)
        exact ⟨new, ok.2.1, α, y.2, by simp only [Up.Tries.after, Up.Moment.pick, m, Option.elim, Option.bind_some]⟩
    · refine .map (.map (P := fun y => G.Moved (added T s.e) s.t (.sum (.tell τ) r n) y.1 y.2) ?_ fun _ e => e) fun _ e => e
      simp only [Up.Code.serve]; split
      exacts [.over (does_any _) fun _ => ⟨_, ‹_›, rfl, rfl⟩, ⟨rfl, rfl⟩]
    · refine .map (.map (P := fun y => G.Moved (added T s.e) s.t (.sum (.close τ l') r n) y.1 y.2) ?_ fun _ e => e) fun _ e => e
      simp only [Up.Code.serve]; split
      exacts [.over (does_any _) fun _ => ⟨_, ‹_›, rfl, rfl⟩, ⟨rfl, rfl⟩]
  · simp only [handing]; split_ifs
    exacts [⟨rfl, rfl⟩, .over (does_any _) fun _ => ⟨rfl, rfl⟩]
  · simp only [handing]; split_ifs
    exacts [.over (does_any _) fun _ => ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
theorem ask_moves (x : Held.Ask S) (t : Summed S) : ∀ r ∈ (G.PR (.inl x) t).support,
    r.2.1.1 = t.1.1 ∧ G.Moved (added t.1.1.table t.1.2.1.e) t.1.2.1.t x r.1 r.2.1.2.1.t := by
  intro r m
  obtain ⟨u, mu, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  replace mu : u ∈ (lawWith G.PH ((fun r => (r.1, t.1.1, r.2)) <$> handing G.R C t.1.1.table up
    (fun c => call (Sum.inr (Sum.inr c))) pull x t.1.2) t.2).support := mu
  rw [Lock.with_map] at mu
  obtain ⟨v, mv, rfl⟩ := (PMF.mem_support_map_iff ..).1 mu
  refine ⟨rfl, Does.support (h := G.PH) ?_ (G.does_handing t.1.1.table x t.1.2) t.2 v mv⟩
  rintro (c | z | c) l r m <;> try trivial
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl

/-! ## The notes -/
/-- The notes after the call x with its reply, at the fixed table. -/
def noteOf (pk : PK) (s : Tally) : (x : Held.Ask S) → x.Reply → Tally
  | .sum (.moment y) .., some w => if s.count < C.tries then y.m.elim s fun m =>
      let p := points Sign.row pk.A (muOf (hashOf G.top) pk m) (roundTo 14 (w + y.uo) + y.sh)
      { s with count := s.count + 1
               picks := update s.picks y.τ ((firstGood (ballsOf (hashOf G.top) fun j => hashOf G.top (p j))).map p) }
    else s
  | .sum (.close τ _) .., some _ => { s with locked := τ :: s.locked }
  | _, _ => s
theorem yields_guarding {δ X : Type} {ev : Guarded S δ → X} (h : ∀ z, Yields ev (askTop z) (G.top z)) (pk s x r) :
    Yields ev (guarding C pk s x r) (G.noteOf pk s x r) := by
  have hash (y) : Yields ev (askHash y) (hashOf G.top y) := h _
  rcases x with _ | ⟨_ | _ | y | _ | _, _, _⟩ | _ | _ <;> try exact .pure _
  · rcases r with _ | w
    · exact .pure _
    simp only [guarding, noteOf, ranked_eq]
    split_ifs
    swap; · exact .pure _
    cases y.m
    · exact .pure _
    exact (Sign.yields_digest hash _ _).bind ((Yields.each fun j => hash _).bind ((Sign.yields_balls hash _).bind (.pure _)))
  · cases r <;> exact .pure _
abbrev Noted (S : Up.Setup E) : Type := (PK × Tally) × Summed S
/-- The host of the sums, with the notes of the layer guard. -/
def noting (x : Held.Ask S) (s : Noted S) : PMF (x.Reply × Noted S) :=
  PMF.map (fun r : x.Reply × Summed S => (r.1, (s.1.1, G.noteOf s.1.1 s.1.2 x r.1), r.2)) (G.PR (.inl x) s.2)
variable (H : ℕ) (v : Ends E Sign.Output)
def guardBox (R : Rosters S) (g : (z : Cells C E) → z.Ans S) := (holding R g H (fun a _ _ => a) v).under (OneMore.guard C S) fun e => e.elim
theorem reads_top (z : Sign.Top) (F s) : Hop.val (Up.beside (fun e : Empty => e.elim) (holding G.R G.g H (fun a _ _ => a) v).host) F (askTop z) s =
    F (G.top z) s := (val_call _ (Sum.inl (Held.Ask.sum (.ora z) 0 0)) ..).trans
      ((val_call G.PR (Sum.inl (Held.Ask.sum (.ora z) 0 0)) ..).symm.trans (G.ora_any ..))
theorem guard_host (x s) : (guardBox H v G.R G.g).host x s = G.noting x s := Sign.Once.pmf_ext fun F => by
  refine (avg_under ..).trans ((val_bind ..).trans ((val_call _ (Sum.inl x) ..).trans ?_))
  refine Eq.trans ?_ (Hyb.avg_map ..).symm
  exact congrArg _ (funext fun r => (Hyb.val_map ..).trans (val_yields (G.yields_guarding (fun z k =>
    (val_bind ..).trans (G.reads_top H v z ..)) _ _ _ _)))
/-- The notes hold the point of each pick that waits for its close. -/
structure Mirror (s : Noted S) : Prop where
  (keys : s.2.1.1 = G.κ) (key : s.1.1 = G.κ.table.pk) (count : s.1.2.count ≤ s.2.1.2.1.t.used.length)
  picks : ∀ τ h, s.2.1.2.1.t.stage τ = .picked h ∨ s.2.1.2.1.t.stage τ = .told h →
    ∃ z, s.1.2.picks τ = some z ∧ List.ofFn h.name = take 48 (hashOf G.top z)
  locked : ∀ τ ∈ s.1.2.locked, s.2.1.2.1.t.stage τ ≠ .new
/-- What the call x changes in the notes. -/
def Notes (s : Noted S) (x : Held.Ask S) (s' : Noted S) : Prop :=
  (s'.1.2.picks = s.1.2.picks ∨ ∃ y r n m p, x = .sum (.moment y) r n ∧ y.m = some m ∧ s.2.1.2.1.t.stage y.τ = .new ∧
    s'.1.2.picks = update s.1.2.picks y.τ p ∧ ∀ z ∈ p, z.take 64 = muOf (hashOf G.top) G.κ.table.pk m) ∧
  (s'.1.2.locked = s.1.2.locked ∨ ∃ τ l' r n h, x = .sum (.close τ l') r n ∧ (s.2.1.2.1.t.stage τ).live = some h ∧
    s'.1.2.locked = τ :: s.1.2.locked)
theorem short_take (o : Out) : List.ofFn (Sign.short o) = take 48 o := List.ext_getElem
  (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [take, Sign.short, List.getElem_take, List.getElem_ofFn]; rfl
theorem noting_step (x s) (m : G.Mirror s) : ∀ r ∈ (G.noting x s).support, G.Mirror r.2 ∧ G.Notes s x r.2 ∧
    ∀ z k n, x = .sum (.ora z) k n → HEq r.1 (G.top z) := by
  intro r' hr
  obtain ⟨r, hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨same, mv⟩ := G.ask_moves x s.2 r hr'
  clear hr hr'
  obtain ⟨⟨pk, γ⟩, ⟨κ, d⟩, l⟩ := s
  obtain ⟨r, ⟨κ', d'⟩, l'⟩ := r
  obtain ⟨rfl, rfl, count, picks, locked⟩ := m
  dsimp only at same mv count picks locked ⊢
  subst same
  have calm (e : d'.1.t.stage = d.1.t.stage ∧ d'.1.t.used = d.1.t.used) :
      G.Mirror ((G.κ.table.pk, γ), (G.κ, d'), l') := ⟨rfl, rfl, e.2 ▸ count, e.1 ▸ picks, e.1 ▸ locked⟩
  have old {τ τ'} {y : Up.Stage (Value S)} (n : y ≠ .new) (u : d.1.t.stage τ ≠ .new) : update d.1.t.stage τ' y τ ≠ .new := by
    by_cases e : τ = τ'
    · rwa [e, update_self]
    · rwa [update_of_ne e]
  rcases x with _ | ⟨z | _ | y | τ | ⟨τ, _⟩, k, n⟩ | _ | _
  case sum.ora => exact ⟨calm mv.2, ⟨.inl rfl, .inl rfl⟩, fun _ _ _ e => by cases e; exact heq_of_eq mv.1⟩
  case sum.moment =>
    rcases r with _ | w
    · exact ⟨calm mv, ⟨.inl rfl, .inl rfl⟩, nofun⟩
    obtain ⟨new, room, α, u, e⟩ := mv
    have stage := congrArg (·.stage) e
    have used : d'.1.t.used.length = d.1.t.used.length + 1 := congrArg (·.used.length) e
    have ne {o : Option Up.Pick} {f : Up.Pick → Up.Kept (Value S)} : (o.elim .over fun o => .picked (f o) : Up.Stage (Value S)) ≠ .new := by
      cases o <;> nofun
    simp only [Up.Tries.after, Up.Moment.pick] at stage
    simp only [noteOf, if_pos (count.trans_lt room), Notes]
    cases e : y.m with
    | none =>
      rw [e] at stage
      refine ⟨⟨rfl, rfl, count.trans (used ▸ Nat.le_succ _), fun τ h u => ?_, fun τ u => stage ▸ old ne (locked τ u)⟩,
        ⟨.inl rfl, .inl rfl⟩, nofun⟩
      by_cases a : τ = y.τ
      · simp [stage, a] at u
      · exact picks τ h (by simpa only [stage, update_of_ne a] using u)
    | some msg =>
      rw [e] at stage
      refine ⟨⟨rfl, rfl, used ▸ Nat.succ_le_succ count, fun τ h u => ?_, fun τ u => stage ▸ old ne (locked τ u)⟩,
        ⟨.inr ⟨y, k, n, msg, _, rfl, e, new, rfl, fun z u => ?_⟩, .inl rfl⟩, nofun⟩
      · by_cases a : τ = y.τ
        swap; · simpa only [Option.elim, update_of_ne a] using picks τ h (by simpa only [stage, update_of_ne a] using u)
        subst a
        simp only [stage, update_self, Option.bind_some, Up.steerOf, Option.elim] at u ⊢
        generalize hj : firstGood _ = j at u
        rcases j with _ | j
        · simp at u
        · obtain rfl : _ = h := by simpa using u
          exact ⟨_, congrArg (Option.map _) hj, short_take _⟩
      · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 u
        exact List.take_left' (Hops.Core.length_muOf ..)
  case sum.tell =>
    rcases r with _ | w
    · exact ⟨calm mv, ⟨.inl rfl, .inl rfl⟩, nofun⟩
    obtain ⟨h, a, b, c⟩ := mv
    refine ⟨⟨rfl, rfl, c ▸ count, fun τ' h' u => picks τ' h' ?_, fun τ' u => b ▸ old nofun (locked τ' u)⟩, ⟨.inl rfl, .inl rfl⟩, nofun⟩
    by_cases e : τ' = τ
    · subst e; obtain rfl : h = h' := by simpa [b] using u
      exact .inl a
    · simpa only [b, update_of_ne e] using u
  case sum.close =>
    rcases r with _ | w
    · exact ⟨calm mv, ⟨.inl rfl, .inl rfl⟩, nofun⟩
    obtain ⟨h, a, b, c⟩ := mv
    refine ⟨⟨rfl, rfl, c ▸ count, fun τ' h' u => picks τ' h' ?_, fun τ' u => b ▸ old nofun ((List.mem_cons.1 u).elim
      (fun e n => by rw [← e, n] at a; cases a) (locked τ'))⟩, ⟨.inl rfl, .inr ⟨τ, _, k, n, h, rfl, a, rfl⟩⟩, nofun⟩
    by_cases e : τ' = τ
    · simp [b, e] at u
    · simpa only [b, update_of_ne e] using u
  all_goals exact ⟨calm mv, ⟨.inl rfl, .inl rfl⟩, nofun⟩
end Graupel.Proof.Two.Whole.Wide.Ground
