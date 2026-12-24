import RimeCapped.Levers.Proof.Any.Rejection.HidesViews
import RimeCapped.Proof.Any.Rejection.Local
/-! # An engine that hides more gives the same law -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Any.Teams (spread_one spread_nil late_run)
open Reject (Deal withRank)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {E E' : Engine G.ρ}
  {post : View G.ρ → E'.H → PMF E.H} {Ok : View G.ρ → E'.H → Prop} {V : Name G → View G.ρ} {a : Name G → E'.H} {n : Name G} {γ : Type}

/-- The law of all hidden values of E, given the views and the hidden values of E'. -/
def hidden (post : View G.ρ → E'.H → PMF E.H) (V : Name G → View G.ρ) (a : Name G → E'.H) : PMF (Name G → E.H) :=
  RimeCapped.Any.Teams.spread E.nil (fun i => post (V i) (a i)) (names G).toList
theorem hidden_one (hn : n ∈ names G) (K : E.H → PMF (γ × E.H)) (K' : PMF (γ × E'.H)) (v : γ → View G.ρ)
    (comm : (post (V n) (a n)).bind K = K'.bind fun r => (post (v r.1) r.2).map (r.1, ·)) (φ : γ → (Name G → E.H) → ℝ≥0∞) :
    mean (hidden post V a) (fun s => mean (K (s n)) fun r => φ r.1 (update s n r.2)) =
      mean K' fun r => mean (hidden post (update V n (v r.1)) (update a n r.2)) (φ r.1) := by
  have inst (s : Name G → E.H) (b) : @update _ _ (fun x y => propDecidable (x = y)) s n b = update s n b := by congr; exact Subsingleton.elim _ _
  simpa only [inst, hidden] using spread_one (nil := E.nil) (P := fun i => post (V i) (a i)) (mem_toList.2 hn) K K' Prod.fst
    (fun r i => post (update V n (v r.1) i) (update a n r.2 i)) (by simpa only [update_self] using comm)
    (fun r _ i e => by rw [update_of_ne e, update_of_ne e]) φ
/-- A step that shows a value and ends the attempt. -/
theorem hidden_end (H : Refines E E' post Ok) (hn : n ∈ names G) (K : E.H → PMF γ) (K' : PMF γ) (comm : (post (V n) (a n)).bind K = K')
    (φ : γ → (Name G → E.H) → ℝ≥0∞) : mean (hidden post V a) (fun s => mean (K (s n)) fun r => φ r (update s n E.nil)) =
      mean K' fun r => mean (hidden post (update V n .gone) (update a n E'.nil)) (φ r) := by
  have := hidden_one (post := post) (V := V) (a := a) hn (fun h => (K h).map (·, E.nil)) (K'.map (·, E'.nil)) (fun _ => .gone)
    (ext_mean fun ψ => by simp only [← comm, H.gone, mean_bind, mean_map, mean_pure]) φ
  simpa only [mean_map] using this
theorem ok_update (h : ∀ i, Ok (V i) (a i)) {v b} (o : Ok v b) (i : Name G) : Ok (update V n v i) (update a n b i) := by
  by_cases e : i = n
  · subst e; rwa [update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]; exact h i
theorem take_comm (H : Refines E E' post Ok) {v h} (o : Ok v h) : (post v h).bind (E.take v) = E'.take v h := by
  cases v
  case flagged => exact H.release _ _ _ _ _ o
  all_goals exact PMF.bind_const ..
theorem gone_cons (l : List (Name G)) : (fun i => if i ∈ l then .gone else update V n .gone i) = fun i => if i ∈ n :: l then View.gone else V i :=
  funext fun i => by by_cases e : i = n <;> by_cases m : i ∈ l <;> simp [e, m]
theorem takeAll_comm (H : Refines E E' post Ok) : ∀ (l : List (Name G)) (V a), (∀ n ∈ l, n ∈ names G) → (∀ i, Ok (V i) (a i)) →
    ∀ φ : Pair × (Name G → E.H) → ℝ≥0∞, mean (hidden post V a) (fun s => mean (E.takeAll l V s) φ) =
      mean (E'.takeAll l V a) fun r => mean (hidden post (fun i => if i ∈ l then .gone else V i) r.2) fun s => φ (r.1, s)
  | [], V, a, _, _, φ => by simp [Engine.takeAll]
  | n :: l, V, a, hl, ok, φ => by
    simp only [Engine.takeAll, mean_bind, mean_map]
    rw [hidden_end H (hl n List.mem_cons_self) (E.take (V n)) _ (take_comm H (ok n))
      fun y s => mean (E.takeAll l (update V n .gone) s) fun r => φ (y + r.1, r.2)]
    refine congrArg _ (funext fun y => ?_)
    rw [takeAll_comm H l _ _ (fun m hm => hl m (List.mem_cons_of_mem _ hm)) (ok_update ok (H.goneOk _)), gone_cons]
theorem takeAll_ok (H : Refines E E' post Ok) : ∀ (l : List (Name G)) (V a), (∀ i, Ok (V i) (a i)) →
    ∀ r ∈ (E'.takeAll l V a).support, ∀ i, Ok (if i ∈ l then .gone else V i) (r.2 i)
  | [], V, a, ok, r, hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simpa using ok
  | n :: l, V, a, ok, r, hr => by
    obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    intro i
    rw [← congrFun (gone_cons l) i]
    exact takeAll_ok H l _ _ (ok_update ok (H.goneOk _)) r' hr' i

theorem act_ok (H : Refines E E' post Ok) (W : Wf key t) (ok : ∀ i, Ok (t.view i) (a i)) {c : Core.Call G} (p : Plan G c) (hp : p.Valid key t) :
    ∀ r ∈ (E'.act κ g key t a p).support, ∀ i, Ok (r.2.1.view i) (r.2.2 i) := by
  intro r hr
  cases p <;> simp only [Engine.act, PMF.mem_support_pure_iff, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  case calm => subst hr; exact ok
  case hash => obtain ⟨_, -, rfl⟩ := hr; exact ok
  case draw =>
    obtain ⟨v, hv, _, -, rfl⟩ := hr
    simp only [view_drawn W]; exact ok_update ok (H.drawOk v hv)
  case drop => subst hr; simp only [view_dropped W hp.1 hp.2]; exact ok
  case refine n _ u e I =>
    obtain ⟨v, hv, rfl⟩ := hr
    simp only [view_refined W hp.1 hp.2.1]
    exact ok_update ok (H.refineOk _ _ _ (view_fresh W hp.1 hp.2.1 ▸ ok n) v hv)
  case unkept n _ u =>
    obtain ⟨v, -, rfl⟩ := hr
    simp only [view_ended (W.not_taken hp.1 fun e => by simpa [e] using hp.2.1)]; exact ok_update ok (H.goneOk _)
  case reveal n _ u v =>
    obtain ⟨x, hx, _, -, rfl⟩ := hr
    simp only [view_revealed (W.not_taken hp.1 fun e => by simpa [e] using hp.2.1) hp.2.2]
    exact ok_update ok (H.revealOk _ _ _ (view_kept W hp.1 hp.2.1 hp.2.2 ▸ ok n) x hx)
  case refuse n u far =>
    subst hr
    obtain ⟨T, I, y, am, -⟩ := hp
    have := view_ended (u := u) (W.not_taken am.1 (by simp [am.2.1]))
    exact fun i => (congrFun this i).symm ▸ ok_update ok (H.goneOk _) i
  case flag n u T I y v =>
    obtain ⟨x, hx, rfl⟩ := hr
    simp only [view_flagged (W.not_taken hp.1.1 (by simp [hp.1.2.1])) hp.2.1]
    rcases x with _ | h
    · exact ok_update ok (H.goneOk _)
    · exact ok_update ok (H.flagOk _ _ _ _ _ (view_shown W hp.1.1 hp.1.2.1 hp.2.1 ▸ ok n) h hx)
  case answer => subst hr; obtain ⟨⟨y, am⟩, -⟩ := hp; simp only [view_answered W am.1 am.2.1]; exact ok
  case release =>
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨⟨y, am⟩, -⟩ := hp
    simp only [view_released W am.1 am.2.1]; exact takeAll_ok H _ _ _ ok x hx
theorem act_comm (H : Refines E E' post Ok) (W : Wf key t) (ok : ∀ i, Ok (t.view i) (a i)) {c : Core.Call G} (p : Plan G c) (hp : p.Valid key t)
    (φ : c.Reply × Shared G × (Name G → E.H) → ℝ≥0∞) : mean (hidden post t.view a) (fun s => mean (E.act κ g key t s p) φ) =
      mean (E'.act κ g key t a p) fun r => mean (hidden post r.2.1.view r.2.2) fun s => φ (r.1, r.2.1, s) := by
  cases p <;> simp only [Engine.act, withRank, mean_pure, mean_bind, mean_map]
  case calm => rfl
  case hash => exact mean_comm ..
  case draw i ℓ join =>
    simp only [view_drawn W]
    refine (hidden_one (W.next_mem hp) (fun _ => E.draw) E'.draw .fresh ((PMF.bind_const ..).trans H.draw)
      fun l s => mean (unif G.ρ.Keys) fun keys => φ (some (l, keys), t.drawn κ i ℓ join l keys, s)).trans ?_
    exact congrArg _ (funext fun r => mean_comm ..)
  case drop => rw [view_dropped W hp.1 hp.2]
  case refine n _ u e I =>
    simp only [view_refined W hp.1 hp.2.1]
    have f := view_fresh W hp.1 hp.2.1
    exact hidden_one (W.named n u hp.1).1 (E.refine u.val.low I) _ (.refined u.val.low I) (by rw [f]; exact H.refine _ _ _ (f ▸ ok n))
      fun b s => φ (b, t.refined κ n u e I b, s)
  case unkept n _ u =>
    simp only [view_ended (W.not_taken hp.1 fun e => by simpa [e] using hp.2.1)]
    have f := view_unkept W hp.1 hp.2.1 hp.2.2
    have o := f ▸ ok n
    refine (hidden_end H (W.named n u hp.1).1 (E.shown u.val.low u.val.tried) _ ?_ fun k s =>
      mean (unif (Fin G.ρ.k)) fun ν => φ (some (k, none, ν), t.ended n u, s)).trans (congrArg _ (funext fun _ => mean_comm ..))
    rw [f]
    generalize u.val.tried = J at o ⊢
    cases J
    exacts [H.shownFresh _ _ o, H.shownDropped _ _ _ o]
  case reveal n aim u v =>
    simp only [view_revealed (W.not_taken hp.1 fun e => by simpa [e] using hp.2.1) hp.2.2]
    have f := view_kept W hp.1 hp.2.1 hp.2.2
    have := hidden_one (post := post) (V := t.view) (a := a) (W.named n u hp.1).1 (fun h => (E.reveal u.val.low v.I h).map fun r => ((r.1, r.2.1), r.2.2))
      ((E'.reveal u.val.low v.I (a n)).map fun r => ((r.1, r.2.1), r.2.2)) (fun x => .aimed v.I (point x.1 + modq x.2))
      (ext_mean fun ψ => by
        simpa only [f, mean_bind, mean_map] using congrArg (mean · fun r => ψ ((r.1, r.2.1), r.2.2)) (H.reveal _ _ _ (f ▸ ok n)))
      fun x s => mean (unif (Deal G.ρ)) fun o => φ (some (x.1, some (steps v.I x.2), o.2), t.revealed g n u aim v.I x.1 x.2 o, s)
    simp only [mean_map] at this
    exact this.trans (congrArg _ (funext fun r => mean_comm ..))
  case refuse n u far =>
    obtain ⟨T, I, y, am, -⟩ := hp
    have e : (t.refused n u far).view = _ := view_ended (u := u) (W.not_taken am.1 (by simp [am.2.1]))
    simpa only [e, mean_pure] using hidden_end (V := t.view) (a := a) H (W.named n u am.1).1 (fun _ => .pure ()) (.pure ()) (PMF.bind_const ..)
      fun _ s => φ (false, t.refused n u far, s)
  case flag n u T I y v =>
    simp only [view_flagged (W.not_taken hp.1.1 (by simp [hp.1.2.1])) hp.2.1]
    have f := view_shown W hp.1.1 hp.1.2.1 hp.2.1
    have := hidden_one (post := post) (V := t.view) (a := a) (W.named n u hp.1.1).1
      (fun h => (E.flag v.I u.val.w T.val (key.rest n.1 T.S) h).map fun r => (r.isSome, r.getD E.nil))
      ((E'.flag v.I u.val.w T.val (key.rest n.1 T.S) (a n)).map fun r => (r.isSome, r.getD E'.nil))
      (fun b => if b then .flagged v.I u.val.w T.val (key.rest n.1 T.S) else .gone)
      (ext_mean fun ψ => by
        have := congrArg (mean · fun r => ψ (r.isSome, r.getD E.nil)) (H.flag _ _ T.val (key.rest n.1 T.S) _ (f ▸ ok n))
        simp only [f, mean_bind, mean_map] at this ⊢
        refine this.trans (congrArg _ (funext fun r => ?_))
        cases r <;> simp [H.gone])
      fun b s => φ (b, t.flagged κ key n u T I y b, s)
    simpa only [mean_map] using this
  case answer => obtain ⟨⟨y, am⟩, -⟩ := hp; rw [view_answered W am.1 am.2.1]
  case release n u T I =>
    obtain ⟨⟨y, am⟩, -⟩ := hp
    simp only [view_released W am.1 am.2.1]
    obtain ⟨m, -, hm⟩ := am.2.2.1
    exact takeAll_comm H _ _ _ (fun i hi => by obtain ⟨u', h, -⟩ := W.team_of hm hi; exact (W.named i u' h).1) ok
      fun r => φ (some (some (response key T r.1)), t.released κ key n u T I, r.2)
theorem hides_of (K : Keeps) : Hides := fun G κ A g key E E' post Ok H φ B => by
  have start (i : Name G) : (Shared.start g : Shared G).view i = .gone := rfl
  have := late_run (h := E.host κ A g key) (h' := E'.host κ A g key) (P := fun s => hidden post s.1.view s.2)
    (Inv := fun s => Wf key s.1 ∧ ∀ i, Ok (s.1.view i) (s.2 i))
    (fun c s hs r hr => ⟨E'.host_wf K c s hs.1 r hr, act_ok H hs.1 hs.2 _ (valid ..) r hr⟩)
    (fun c s hs ψ => act_comm H hs.1 hs.2 _ (valid ..) ψ) φ B (.start g, fun _ => E'.nil) ⟨.start, fun i => start i ▸ H.goneOk _⟩
  rwa [hidden, spread_nil fun i => by rw [start, H.gone], mean_pure] at this
end RimeCapped.Levers.Any.Teams
