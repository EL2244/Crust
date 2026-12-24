import MoulinMajority.Sealed.OnBytes.Moves.Starts.Proof.Still
import MoulinMajority.Sealed.OnBytes.Moves.Proof.GuardSteps
/-! # A step of the books starts the runs of one new identifier at most -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Starts
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Spend
open MoulinMajority.Sessions (leads types)
open Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves.Core (Under coded codedHost deeds)
open MoulinMajority.Sealed.OnBytes.Ids (lvia grew lookup_nodup)
variable {G : Setup} {α β γ : Type} {W : Wire G}

theorem plain_fed (u o) : ∃ η : Hooks G (Low G), Plain η (fed false u o) ∧ Plain η (coded (fed false u o)) := by
  have h : Plain ⟨down, fun _ => (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u.2).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1),
      fun _ _ => pure⟩ (fed (G := G) false u o) := by
    refine ⟨⟨fun h => lvia h _, fun _ _ _ => rfl⟩, fun _ => ⟨_, _, rfl⟩, rfl, fun w s => ?_, fun w a s => ?_, fun _ _ _ => ⟨rfl, id⟩, fun _ _ _ _ => rfl⟩
    · show Leaves _ (o.elim _ _)
      cases o <;> exact lall _ fun _ => rfl
    · show Leaves _ (Option.elim (o.filter _) _ _)
      cases o.filter _ <;> exact lall _ fun _ => rfl
  exact ⟨_, h, h.bare, fun _ => ⟨_, _, rfl⟩, h.online, h.table, h.dither, h.takes, h.first⟩
/-- The calls start no run. -/
inductive Quiet : Calls G α → Prop
  | ret (a) : Quiet (.ret a)
  | ask {x k} : (∀ j t o, x ≠ .inl (.start j t, o)) → (∀ r, Quiet (k r)) → Quiet (.ask x k)
theorem Quiet.bind {p : Calls G α} {f : α → Calls G β} (h : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) := by
  induction h with
  | ret a => exact hf a
  | ask u _ ih => exact .ask u ih
theorem quiet_late : Quiet (lateRuns (G := G)) := .ask nofun fun _ => .ret _
theorem quiet_stores : Quiet (stores (G := G)) := .ask nofun fun _ => .ret _
theorem quiet_translate {x : Deed G} (h : ¬ starts x) (d) : Quiet (translate true x d) := by
  rcases x with (_ | _ | _ | _ | _ | _) | x
  · exact .ask nofun fun _ => .ret _
  · exact (h trivial).elim
  · simp only [translate, Step.translate]
    split
    swap; · exact .ret _
    split
    · exact .ret _
    · exact quiet_late.bind fun _ => .ask nofun fun _ => quiet_late.bind fun _ => .ret _
  · exact quiet_stores.bind fun _ => .ask nofun fun _ => quiet_stores.bind fun _ => .ret _
  · exact quiet_late.bind fun _ => .ask nofun fun _ => .ret _
  · exact .ask nofun fun _ => .ret _
  · exact .ask nofun fun _ => .ret _
theorem ite_leaves {Q : Type} {R : Q → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Q R α} (h : c → Leaves P p) (h' : ¬ c → Leaves P q) : Leaves P (if c then p else q) := by
  split_ifs with u; exacts [h u, h' u]
/-- Each end of the deeds p over the game meets P. -/
def Over (p : Deeds G α) (σ : Under G) (P : α → Under G → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p.serve deeds σ)
theorem Over.bind {p : Deeds G α} {f : α → Deeds G β} {σ P P'} (h : Over p σ P) (hf : ∀ a σ, P a σ → Over (f a) σ P') : Over (p >>= f) σ P' := by
  unfold Over; rw [Sessions.serve_bind']; exact lbind h fun r u => hf r.1 r.2 u
theorem Over.mono {p : Deeds G α} {σ} {P P' : α → Under G → Prop} (h : Over p σ P) (u : ∀ a σ, P a σ → P' a σ) : Over p σ P' := lmono h fun r => u r.1 r.2
variable (hG : G.Ok)
include hG
theorem coded_ask (x : Call G) (s : Core.Beside G) (h : Within s.1) : Leaves (fun r => Within r.2.1 ∧
    (seats r.2.1.1 = seats s.1.1 ∨ ∃ j t o, x = .inl (.start j t, o) ∧ seats r.2.1.1 = seats s.1.1 ++ [(j, t)])) (codedHost x s) := by
  rcases x with ⟨x, o⟩ | x | x
  · obtain ⟨η, a, b⟩ := plain_fed s.2 o
    obtain ⟨u, e⟩ := late_within x s.1 h
    simp only [codedHost]; split
    · exact lmap (host_within hG a x _ u) fun r v => ⟨v.1, v.2.imp (·.trans e) fun ⟨j, t, q, v⟩ => ⟨j, t, o, by rw [← q], e ▸ v⟩⟩
    · exact lmap (host_within hG b x _ u) fun r v => ⟨v.1, v.2.imp (·.trans e) fun ⟨j, t, q, v⟩ => ⟨j, t, o, by rw [← q], e ▸ v⟩⟩
  · exact lall _ fun _ => ⟨h, .inl rfl⟩
  · exact lall _ fun _ => ⟨h, .inl rfl⟩
theorem Quiet.over {p : Calls G α} (h : Quiet p) : ∀ s : Core.Beside G, Within s.1 → Leaves (fun r => Within r.2.1 ∧ seats r.2.1.1 = seats s.1.1) (p.serve codedHost s) := by
  induction h with
  | ret a => exact fun s u => ⟨u, rfl⟩
  | ask n _ ih => exact fun s u => lbind (coded_ask hG _ s u) fun r v => lmono (ih r.1 r.2 v.1) fun _ y => ⟨y.1, y.2.trans (v.2.resolve_right fun ⟨_, _, _, e, _⟩ => n _ _ _ e)⟩
theorem Calm.over {P : α → Prop} {p : Deeds G α} (h : Calm P p) : ∀ σ : Under G, Within σ.2.1 → Over p σ fun a σ' => P a ∧ Within σ'.2.1 ∧ seats σ'.2.1.1 = seats σ.2.1.1 := by
  induction h with
  | ret h => exact fun σ u => ⟨h, u, rfl⟩
  | draw _ ih => exact fun σ u b => ih b σ u
  | ask n _ ih =>
    exact fun σ u => lbind (P := fun r => Within r.2.2.1 ∧ seats r.2.2.1.1 = seats σ.2.1.1) (lmap ((quiet_translate n σ.1).over hG σ.2 u) fun _ v => v) fun r v =>
      lmono (ih r.1 r.2 v.1) fun _ y => ⟨y.1, y.2.1, y.2.2.trans v.2⟩
theorem over_start (j t) (σ : Under G) (h : Within σ.2.1) : Over (deed (.start j t)) σ fun r σ' => Within σ'.2.1 ∧
    (seats σ'.2.1.1 = seats σ.2.1.1 ∨ seats σ'.2.1.1 = seats σ.2.1.1 ++ [(j, t)] ∧ r = some (seats σ.2.1.1).length) := by
  have look (s : Core.Beside G) : Leaves (fun r => r.1.2 = (seats s.1.1).length ∧ r.2.1 = s.1) (codedHost (.inl (.look, none)) s) := ⟨(List.length_map _).symm, rfl⟩
  have same : σ.1.task true t = t := by cases t <;> rfl
  refine lbind (P := fun r => Within r.2.2.1 ∧ (seats r.2.2.1.1 = seats σ.2.1.1 ∨ seats r.2.2.1.1 = seats σ.2.1.1 ++ [(j, t)] ∧ r.1 = some (seats σ.2.1.1).length))
    (lmap (P := fun r => Within r.2.1 ∧ (seats r.2.1.1 = seats σ.2.1.1 ∨ seats r.2.1.1 = seats σ.2.1.1 ++ [(j, t)] ∧ r.1.1 = some (seats σ.2.1.1).length)) ?_ fun _ v => v) fun _ v => by exact v
  simp only [translate, Step.translate]
  split
  swap; · exact ⟨h, .inl rfl⟩
  refine lbind (look σ.2) fun c ⟨c₁, e₁⟩ => lbind (coded_ask hG _ c.2 (e₁ ▸ h)) fun r v => lbind (look r.2) fun c' ⟨c₂, e₂⟩ => ?_
  show Within c'.2.1 ∧ _
  rw [e₂, ← e₁]
  refine ⟨v.1, v.2.imp_right ?_⟩
  rintro ⟨_, _, _, ⟨⟩, v⟩
  exact ⟨same ▸ v, by rw [if_pos (by rw [c₁, c₂, v, e₁]; simp), c₁, e₁]⟩
theorem over_starts (t : Task G) (b : Books W) : ∀ (l : List (Party G)) (σ : Under G), Within σ.2.1 →
    Over ((l.mapM fun j => (liftM ((fun c => (j, c.elim (.inr 0) Sum.inl)) <$> deed (.start j t) : Deeds G (Party G × (ℕ ⊕ ℕ))) : Act W _)).run b) σ
      fun r σ' => r.2 = b ∧ Within σ'.2.1 ∧ r.1.map (·.1) = l ∧ ∃ new : List (Party G), new.Sublist l ∧ seats σ'.2.1.1 = seats σ.2.1.1 ++ new.map (·, t) ∧
        ∀ k j, new[k]? = some j → (j, .inl ((seats σ.2.1.1).length + k)) ∈ r.1
  | [], σ, h => ⟨rfl, h, rfl, [], .slnil, by simp, nofun⟩
  | j :: l, σ, h => by
    rw [List.mapM_cons, StateT.run_bind]
    refine Over.bind (P := fun r σ' => r.2 = b ∧ Within σ'.2.1 ∧ r.1.1 = j ∧ ∃ new : List (Party G), seats σ'.2.1.1 = seats σ.2.1.1 ++ new.map (·, t) ∧
      (new = [] ∨ new = [j] ∧ r.1.2 = .inl (seats σ.2.1.1).length)) ?_ fun r σ₁ ⟨e, u, ej, n₁, e₁, s₁⟩ => ?_
    · refine Over.bind (P := fun r σ' => Within σ'.2.1 ∧ r.1 = j ∧ ∃ new : List (Party G), seats σ'.2.1.1 = seats σ.2.1.1 ++ new.map (·, t) ∧
        (new = [] ∨ new = [j] ∧ r.2 = .inl (seats σ.2.1.1).length)) ?_ fun _ _ u => ⟨rfl, u⟩
      rw [map_eq_pure_bind]
      exact Over.bind (over_start hG j t σ h) fun c σ' u => ⟨u.1, rfl, u.2.elim (fun v => ⟨[], by simp [v], .inl rfl⟩) fun v => ⟨[j], v.1, .inr ⟨rfl, by rw [v.2]; rfl⟩⟩⟩
    · rw [StateT.run_bind, e]
      refine Over.bind (over_starts t b l σ₁ u) fun r' σ₂ ⟨e, u, el, n₂, s₂, e₂, k₂⟩ => ⟨e, u, by simp [ej, el], n₁ ++ n₂, ?_, by rw [e₂, e₁]; simp, fun k x v => ?_⟩
      · rcases s₁ with rfl | ⟨rfl, -⟩
        exacts [s₂.cons _, s₂.cons_cons _]
      · rcases s₁ with rfl | ⟨rfl, s₁⟩
        · exact List.mem_cons_of_mem _ (by simpa [e₁] using k₂ k x v)
        · rcases k with _ | k
          · cases v; exact List.mem_cons.2 (.inl (Prod.ext ej.symm s₁.symm))
          · have := k₂ k x v
            rw [e₁, List.length_append, List.length_map, List.length_singleton, Nat.add_assoc, Nat.add_comm 1] at this
            exact .tail _ this
/-- What the first message of party i under rid does to the books. -/
def Dealt (i : Party G) (rid : Dig) (b : Books W) (σ : Under G) (b' : Books W) (σ' : Under G) : Prop := Within σ'.2.1 ∧ b'.desk = b.desk ∧
  OnBytes.Ids.Rooted rid b.roots σ.2.1.1 b'.roots σ'.2.1.1 ∧ ∀ c, (b'.dealt.lookup c).isSome → (b.dealt.lookup c).isSome ∨ c = (rid, i)
theorem over_starting (i) (a : Proc G) (b : Books W) (σ : Under G) (h : Within σ.2.1) : Over ((starting a).run b) σ fun r σ' => Dealt i a.rid b σ r.2 σ' := by
  unfold starting
  change Over (StateT.run (if (b.roots.lookup a.rid).isNone then _ else _) b) σ _
  split
  swap; · exact ⟨h, rfl, .inl ⟨rfl, rfl⟩, fun _ => .inl⟩
  next c =>
  rw [StateT.run_bind]
  refine Over.bind (over_starts hG a.t b _ σ h) fun r σ₁ ⟨e, u, el, new, s, e₁, k⟩ =>
    ⟨u, rfl, .inr ⟨Option.isNone_iff_eq_none.1 c, _, _, rfl, (grew s e₁).1, (grew s e₁).2, fun n x v => ?_⟩, fun _ => .inl⟩
  rw [e₁] at v
  by_cases lt : n < (seats σ.2.1.1).length
  · exact .inl ((List.getElem?_append_left lt).symm.trans v)
  rw [List.getElem?_append_right (not_lt.1 lt), List.getElem?_map] at v
  obtain ⟨j, m, rfl⟩ := Option.map_eq_some_iff.1 v
  have := lookup_nodup (el ▸ sort_nodup ..) (k _ j m)
  exact .inr ⟨rfl, by simp only [this, Option.getD_some]; congr 1; omega⟩
theorem Dealt.still {i rid} {b b' : Books W} {σ σ' : Under G} (h : Dealt i rid b σ b' σ') {p : Act W α} (s : ∀ I, Bears I rid i → Still I p) :
    Over (p.run b') σ' fun r σ'' => Dealt i rid b σ r.2 σ'' := by
  refine (((s (fun x => x.1 = b'.roots ∧ x.2.1 = b'.desk ∧ ∀ c, (x.2.2.2.lookup c).isSome → (b.dealt.lookup c).isSome ∨ c = (rid, i)) fun x y u => ⟨u.1, u.2.1, fun c m => ?_⟩).1 b'
    ⟨rfl, rfl, h.2.2.2⟩).over hG σ' h.1).mono fun r _ v => ⟨v.2.1, v.1.2.1.trans h.2.1, (show r.2.roots = _ from v.1.1) ▸ h.2.2.1.seats rfl v.2.2, v.1.2.2⟩
  by_cases q : c = (rid, i)
  exacts [.inr q, u.2.2 c (by simpa only [List.lookup_cons, beq_eq_false_iff_ne.2 q] using m)]
theorem over_dealing (i) (a : Seat G) (b : Books W) (σ : Under G) (h : Within σ.2.1) : Over ((dealing i a).run b) σ fun r σ' => Dealt i a.proc.rid b σ r.2 σ' := by
  unfold dealing
  dsimp only
  rw [StateT.run_bind]
  refine Over.bind (over_starting hG i a.proc b σ h) fun r σ₁ u => u.still hG fun I e => ?_
  repeat' first | with_reducible exact still_firstReply e _ | spare_walk
theorem over_greeting (i) (a : Proc G) (d) (b : Books W) (σ : Under G) (h : Within σ.2.1) : Over ((greeting i a d).run b) σ fun r σ' => Dealt i a.rid b σ r.2 σ' := by
  unfold greeting
  dsimp only; split
  · rw [StateT.run_bind]
    refine Over.bind (over_starting hG i a b σ h) fun r σ₁ u => u.still hG fun I e => ?_
    repeat' first | with_reducible exact still_firstReply e _ | spare_walk
  · refine Dealt.still hG (b := b) (σ := σ) ⟨h, rfl, .inl ⟨rfl, rfl⟩, fun _ => .inl⟩ fun I e => ?_
    repeat' spare_walk
/-- Only first replies of key runs are added, or a process of machine i has taken its first reply and the step shows it. -/
def Next (i : Party G) (o : Option (Task G × Dig × ℕ)) (b : Books W) (σ : Under G) (b' : Books W) (σ' : Under G) : Prop := Within σ'.2.1 ∧
  (b'.roots = b.roots ∧ seats σ'.2.1.1 = seats σ.2.1.1 ∧ (∀ c, (b'.dealt.lookup c).isSome → (b.dealt.lookup c).isSome ∨ KeyRun b'.formed c) ∨
    ∃ p a n, (b'.desk i).procs p = some a ∧ a.proc.live ∧ a.proc.depth ≠ 0 ∧ o = some (a.proc.t, a.proc.rid, n) ∧
      OnBytes.Ids.Rooted a.proc.rid b.roots σ.2.1.1 b'.roots σ'.2.1.1 ∧ ∀ c, (b'.dealt.lookup c).isSome → (b.dealt.lookup c).isSome ∨ c = (a.proc.rid, i))
omit hG in
theorem give_names (d : Desk G) (i p) (z : Given G) (f : z.First) : Leaves (fun r => ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.word = .deal b u v) →
    a'.proc.live ∧ a'.proc.depth ≠ 0 ∧ ∃ n, r.1.mark = some (a'.proc.t, a'.proc.rid, n)) (d.give i W p z) := by
  unfold Desk.give
  split
  swap; · exact fun _ _ => nofun
  next a _ =>
  refine lbind (P := fun y => ∀ z ∈ y, (∃ b u v, z.1 = .deal b u v) → z.2.1.proc.live ∧ z.2.1.proc.depth ≠ 0) ?_ fun y u => ?_
  · rcases z with (⟨nonces, list⟩ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨nonces, cts, list, own⟩ <;> try cases f
    · simp only [Seat.take]
      refine ite_leaves (fun _ => lmap (lvia (OnBytes.Ids.take_names _ _ _ _ _ _) _) fun y v z m c => ?_) fun _ => nofun
      obtain ⟨w, mw, rfl⟩ := Option.map_eq_some_iff.1 m
      exact v w mw c
    · rw [Guard.take_greet]; split
      swap; · exact fun _ e => nomatch e
      rename_i lv
      unfold Seat.greet
      refine lbind (lany _) fun _ _ => ite_leaves (fun _ => ?_) fun _ => lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => ?_
      swap
      refine lbind (lvia (Guard.leaves_dealt _) _) fun y v => ?_
      swap
      · rintro _ ⟨⟩; exact nofun
      · rintro _ ⟨⟩ _; exact ⟨lv.1, by simp [Proc.depth, v]⟩
  · split
    swap; · exact fun _ _ => nofun
    next w b y =>
    intro a' m c
    have := u _ rfl c
    simp only [update_self, Option.mem_def, Option.some.injEq] at m
    subst m
    exact ⟨this.1, this.2, _, if_neg this.2⟩
theorem over_giving (i x) (b : Books W) (σ : Under G) (h : Within σ.2.1) : Over ((giving i x).run b) σ fun r σ' => Next i r.1.mark b σ r.2 σ' := by
  rw [giving_run]
  have named : Leaves (fun r => ∀ p z, x = .inr (.give p z) → z.First → ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.word = .deal b u v) →
      a'.proc.live ∧ a'.proc.depth ≠ 0 ∧ ∃ n, r.1.mark = some (a'.proc.t, a'.proc.rid, n)) ((mendedDesk b i).step i W x) := by
    by_cases c : ∃ p z, x = .inr (.give p z) ∧ z.First
    · obtain ⟨p, z, rfl, f⟩ := c
      exact lmono (give_names _ i p z f) fun _ y _ _ e _ => by cases e; exact y
    · exact lmono (lany _) fun _ _ p z e f => (c ⟨p, z, e, f⟩).elim
  refine Over.bind ((Calm.via named (free_mock b i _ _)).over hG σ h) fun y σ₁ ⟨n, u, e⟩ => ?_
  let b₁ : Books W := { b with desk := update b.desk i y.2 }
  have calm {δ : Type} {p : Act W δ} (o) (s : Calm (fun r => Grown b₁ (spine r.2)) (p.run b₁)) : Over (p.run b₁) σ₁ fun r σ' => Next i o b σ r.2 σ' :=
    (s.over hG σ₁ u).mono fun _ _ v => ⟨v.2.1, .inl ⟨v.1.1, v.2.2.trans e, v.1.2.2⟩⟩
  have still {δ : Type} {p : Act W δ} (o) (s : Still (Same b₁) p) := calm o ((s.1 b₁ ⟨rfl, rfl, rfl⟩).mono fun _ => Same.grown)
  have base (o) : Next i o b σ b₁ σ₁ := ⟨u, .inl ⟨rfl, e, fun _ => .inl⟩⟩
  unfold afterShadow
  split
  · exact ⟨u, .inl ⟨rfl, e, fun _ => .inl⟩⟩
  swap; · exact base _
  split
  swap; · exact base _
  next a a' _ ha' =>
  have hb := ha'
  rw [← update_self i y.2 b.desk] at hb
  rw [StateT.run_map, map_eq_pure_bind]
  refine Over.bind (P := fun r σ' => Next i y.1.mark b σ r.2 σ') ?_ fun _ _ v => by exact v
  have first {r σ'} (f : a'.proc.live ∧ a'.proc.depth ≠ 0 ∧ ∃ n, y.1.mark = some (a'.proc.t, a'.proc.rid, n)) (v : Dealt i a'.proc.rid b₁ σ₁ r σ') : Next i y.1.mark b σ r σ' :=
    let ⟨lv, dp, k, eo⟩ := f; ⟨v.1, .inr ⟨_, a', k, by rw [v.2.1]; exact hb, lv, dp, eo, v.2.2.1.seats e rfl, v.2.2.2⟩⟩
  unfold truly; split
  · exact (over_greeting hG i _ _ _ σ₁ u).mono fun _ _ => first (n _ _ rfl trivial a' ha' ⟨_, _, _, by assumption⟩)
  · exact (over_dealing hG i _ _ σ₁ u).mono fun _ _ => first (n _ _ rfl rfl a' ha' ⟨_, _, _, by assumption⟩)
  · exact calm _ (calm_then ((Still.elim (I := Same b₁) _ (.pure _) (still_storing _)).1 _ ⟨rfl, rfl, rfl⟩) fun _ _ v => calm_sealing _ _ _ v)
  · exact still _ (still_stopping ..)
  · exact still _ (.map _ (still_tagged ..))
  · exact still _ (still_speaking ..)
  · exact base _
theorem over_stepping (i x) (b : Books W) (σ : Under G) (h : Within σ.2.1) : Over ((stepping i x).run b) σ fun r σ' => Next i r.1.mark b σ r.2 σ' := by
  rcases step_cases' (W := W) i x with ⟨p, y, rfl⟩ | ⟨-, e⟩
  swap; · exact e ▸ over_giving hG i x b σ h
  rw [feed_run]
  refine Over.bind ((Calm.via (lany _) (free_mock b i _ _)).over hG σ h) fun x σ₁ ⟨_, u, e⟩ => ?_
  rw [map_eq_pure_bind]
  exact Over.bind (over_giving hG i _ b σ₁ u) fun r σ₂ v => ⟨v.1, v.2.imp (fun w => ⟨w.1, w.2.1.trans e, w.2.2⟩) fun ⟨p, a, n, u₁, u₂, u₃, u₄, u₅, u₆⟩ =>
    ⟨p, a, n, u₁, u₂, u₃, u₄, u₅.seats e rfl, u₆⟩⟩
end MoulinMajority.Sealed.OnBytes.Moves.Starts
