import RobustTables.Proof.Ahead.Twins

/-! # A leaf is read once before it is set, so it is a draw -/
noncomputable section
namespace RobustTables.Ahead.Leafs
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Twins
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {X : Firm p} {ν : Shares → PMF Pair} {C : Finset p.Party} {g : Values X} {u : Side X} {S S' : Set (Pairs X)} {G G' : X.Grove}

/-- The cells of leaves. -/
def Hard : Spot X → Prop | .leaf .. => True | _ => False
/-- Salts are read alike on both sides. -/
def Pinned (k : Kind X) : Prop := k = .salt
variable (ν C) in
/-- On the left a new leaf is the value at its true point, and on the right it is a draw. -/
def pairs : Twins.Host X
  | .fresh j a m, u => (fun L : Dig => (L, u)) <$> twin (Y := Kind.Val) (Kind.dig (X := X)) (some (Spot.leaf j a m)) none
  | x, u => diag (onCells ν C true false x u)
theorem left_pairs (x : Op X) (u : Side X) : left (Kind.law ν) (pairs ν C x u) = onCells ν C true true x u := by
  cases x <;> first | exact left_diag _ _ | rfl
theorem right_pairs (x : Op X) (u : Side X) : right (Kind.law ν) (pairs ν C x u) = onCells ν C true false x u := by
  cases x <;> first | exact right_diag _ _ | rfl

/-! ## Operations that read no leaf and send no salt -/
def Mild : Op X → Prop | .salt .. | .leaf .. | .fresh .. | .ask (.leaf ..) => False | _ => True
theorem reads_table (z : X.Early) : Reads (fun c => ¬ Hard c.2) (table z) := Reads.map _ ⟨id, fun _ => trivial⟩
theorem reads_mild {x : Op X} (m : Mild x) (u : Side X) :
    Reads (fun c => ¬ Hard c.2) (onCells ν C true false x u) ∧ Ends (fun r => r.2.sent = u.sent) (onCells ν C true false x u) := by
  cases x with
  | salt | leaf | fresh => exact m.elim
  | base | noise | pad | draw | wire => exact ⟨⟨id, fun _ => trivial⟩, fun _ => rfl⟩
  | known a =>
    refine ⟨Reads.map _ (reads_every fun o => ?_), Ends.map ((Ends.all _).mono fun _ _ => rfl)⟩
    split_ifs; exacts [⟨id, fun _ => trivial⟩, trivial]
  | keys a => exact ⟨Reads.map _ (reads_every fun o => ⟨id, fun _ => trivial⟩), Ends.map ((Ends.all _).mono fun _ _ => rfl)⟩
  | ask z =>
    cases z with
    | leaf => exact m.elim
    | root | blend => exact ⟨⟨id, fun _ => trivial⟩, fun _ => rfl⟩
    | noise | pad =>
      simp only [onCells, place, Option.elim]
      split_ifs
      · exact ⟨⟨id, fun _ => trivial⟩, fun _ => rfl⟩
      · refine ⟨⟨id, fun v => Reads.map _ ?_⟩, fun v => Ends.map ((Ends.all _).mono fun _ _ => rfl)⟩
        split_ifs <;> exact ⟨id, fun _ => trivial⟩
theorem walk_mild {α : Type} {q : Ops X α} (r : Reads Mild q) (c : Calm Hard S) (u : Side X) :
    Walk Pinned g (q.serve (pairs ν C) u) S fun r S' => Ext Hard S S' ∧ r.2.sent = u.sent := by
  refine walk_reads (J := fun u' S' => Ext Hard S S' ∧ u'.sent = u.sent) (fun x u' S' m i => ?_) r ⟨Ext.refl S, rfl⟩
  have e : pairs ν C x u' = diag (onCells ν C true false x u') := by cases x <;> first | rfl | exact m.elim
  rw [e]
  exact ((walk_soft (reads_mild m u').1 (c.ext i.1)).ends ((reads_mild m u').2.via _)).mono fun r _ y => ⟨i.1.trans y.1, y.2.trans i.2⟩
theorem mild_easy {F : X.Front} (x : Op X) (e : Easy F x) : Mild x := by
  cases x with
  | ask z => cases z <;> first | trivial | cases e
  | _ => first | trivial | exact e.elim

/-! ## The invariant -/
variable (g G u S) in
structure Link : Prop where
  calm : Calm Hard S
  left : ∀ w ∈ S, ∀ j a m, w.2.1 = some (.leaf j a m) → G.front.stage j (X.batch (.attempt a)) ≠ .fresh ∧
    (w.2.2 = none ∧ m = (G.front.formed j a).2 ∨ w.2.2 = w.2.1 ∧ m ≠ (G.front.formed j a).2)
  right : ∀ w ∈ S, ∀ j a m, w.2.2 = some (.leaf j a m) → w.2.1 = w.2.2
  sent : ∀ y ∈ u.sent, G.front.stage y.1 (X.batch (.attempt y.2)) ≠ .fresh ∧
    G.set (.leaf y.2 y.1 (g (.salt, .salt y.1 y.2)) (G.front.formed y.1 y.2).2) ≠ none
theorem Link.ext (l : Link g u S G) (e : Ext Hard S S') {u' : Side X} (s : u'.sent = u.sent) : Link g u' S' G := by
  refine ⟨l.calm.ext e, fun w m j a n x => ?_, fun w m j a n x => ?_, s ▸ l.sent⟩ <;> rcases e w m with y | ⟨i, y, z⟩
  · exact l.left w y j a n x
  · rw [y] at x; cases x; exact absurd trivial z
  · exact l.right w y j a n x
  · rw [y]
theorem Link.grow (l : Link g u S G) (fresh : ∀ j b, G'.front.stage j b = .fresh → G.front.stage j b = .fresh)
    (formed : ∀ j a, G.front.stage j (X.batch (.attempt a)) ≠ .fresh → G'.front.formed j a = G.front.formed j a)
    (set : ∀ z, G.set z ≠ none → G'.set z ≠ none) : Link g u S G' := by
  refine ⟨l.calm, fun w m j a n x => ?_, l.right, fun y m => ?_⟩
  · obtain ⟨f, r⟩ := l.left w m j a n x
    exact ⟨fun c => f (fresh _ _ c), formed j a f ▸ r⟩
  · obtain ⟨f, r⟩ := l.sent y m
    exact ⟨fun c => f (fresh _ _ c), formed _ _ f ▸ set _ r⟩

/-! ## The calls of oracles, the salts and the rows of a lock -/
theorem walk_table (c : Calm Hard S) (z : X.Early) (u : Side X) :
    Walk Pinned g (diag ((·, u) <$> table z)) S fun r S' => Ext Hard S S' ∧ r.2 = u :=
  (walk_soft (Reads.map _ (reads_table _)) c).ends (E := fun r : z.Val × Side X => r.2 = u)
    (Ends.via (Ends.map (P := fun r : z.Val × Side X => r.2 = u) ((Ends.all (table z)).mono fun _ _ => rfl)) _)
theorem walk_ask (l : Link g u S G) (z : X.Early) (n : G.set z = none) :
    Walk Pinned g (pairs ν C (.ask z) u) S fun r S' => Link g r.2 S' G := by
  by_cases mild : Mild (.ask z)
  · exact (walk_mild (ν := ν) (C := C) (q := op (.ask z)) ⟨mild, fun _ => trivial⟩ l.calm u |>.mono fun r _ y => l.ext y.1 y.2) |> fun w => by
      rwa [op, serve_call] at w
  cases z with
  | noise | pad | root | blend => exact absurd trivial mild
  | leaf a j s m =>
    simp only [pairs, onCells, place, Option.elim]
    split_ifs with c
    · exact (walk_table l.calm _ _).mono fun r _ y => l.ext y.1 (by rw [y.2])
    have e : Ext Hard S (insert (.salt, some (.salt j a), some (.salt j a)) S) := fun w m => m.elim (fun x => .inr ⟨.salt j a, by rw [x], id⟩) .inl
    have l' := l.ext e rfl
    refine ⟨l.calm.fits id, fun _ => ⟨_, rfl, ?_⟩, fun x => absurd rfl x⟩
    change Walk Pinned g (diag ((·, u) <$> @ite _ (g (.salt, .salt j a) = s) (Classical.propDecidable _) (home (.leaf a j s m)) (table (.leaf a j s m))))
      (insert (.salt, some (.salt j a), some (.salt j a)) S) _
    split_ifs with d
    swap
    · exact (walk_table l'.calm _ _).mono fun r _ y => l'.ext y.1 (by rw [y.2])
    obtain ⟨f, r⟩ := l.sent (j, a) (not_not.1 c)
    have ne : m ≠ (G.front.formed j a).2 := fun x => r (by rw [← x, d]; exact n)
    refine ⟨fun w hw _ => ⟨fun x => ⟨?_, nofun⟩, fun x => ⟨?_, nofun⟩⟩, nofun, fun _ v => ⟨fun w hw => ?_, fun w hw j' a' m' x => ?_,
      fun w hw j' a' m' x => ?_, l.sent⟩⟩
    · rcases (l'.left w hw j a m x.1.symm).2 with y | y
      exacts [absurd y.2 ne, x.1.trans y.1.symm]
    · exact x.1.trans (l'.right w hw j a m x.1.symm).symm
    · exact hw.elim (fun y => .inl ⟨_, by rw [y]⟩) (l'.calm w)
    · rcases hw with rfl | hw
      · cases x; exact ⟨f, .inr ⟨rfl, ne⟩⟩
      · exact l'.left w hw j' a' m' x
    · rcases hw with rfl | hw
      exacts [rfl, l'.right w hw j' a' m' x]
theorem walk_leave (l : Link g u S G) {j a} (f : G.front.stage j (X.batch (.attempt a)) ≠ .fresh) :
    Walk Pinned g ((leave .early G j a (G.front.formed j a).2).serve (pairs ν C) u) S fun r S' => Link g r.2 S' r.1.2 := by
  have e : Ext Hard S (insert (.salt, some (.salt j a), some (.salt j a)) S) := fun w m => m.elim (fun x => .inr ⟨.salt j a, by rw [x], id⟩) .inl
  have l' := l.ext e rfl
  refine ⟨l.calm.fits id, fun _ => ⟨_, rfl, l'.calm, l'.left, l'.right, fun y m => ?_⟩, fun x => absurd rfl x⟩
  rcases m with rfl | m
  · exact ⟨f, by simp⟩
  · refine ⟨(l.sent y m).1, ?_⟩
    have := (l.sent y m).2
    dsimp only
    by_cases c : Early.leaf y.2 y.1 (g (.salt, .salt y.1 y.2)) (G.front.formed y.1 y.2).2 =
      (.leaf a j (g (.salt, .salt j a)) (G.front.formed j a).2 : X.Early)
    · injection c with c₁ c₂; subst c₁ c₂; simp
    · rwa [update_of_ne c]
variable {C' : Finset p.Party} {key : Key}
theorem mild_form (F : X.Front) (V a j) : Reads Mild (form C' key F V a j) :=
  Reads.bind ⟨trivial, fun _ => trivial⟩ fun _ => Reads.bind (reads_each fun l => by
    split_ifs; exacts [⟨trivial, fun _ => trivial⟩, trivial]) fun _ => trivial
theorem walk_rows (F : X.Front) (V : Vault p) (j : p.Party) (l : List Name) (nd : l.Nodup) (c : Calm Hard S)
    (new : ∀ w ∈ S, ∀ a ∈ l, ∀ m, w.2.1 ≠ some (.leaf j a m)) (u : Side X) :
    Walk Pinned g ((l.mapM fun a => row C' key F V j a .early).serve (pairs ν C) u) S fun r S' => r.2.sent = u.sent ∧ r.1.map (·.1) = l ∧
      ∀ w ∈ S', w ∈ S ∨ Soft Hard w ∨ ∃ x ∈ r.1, w = (.dig, some (.leaf j x.1 x.2.1), none) := by
  induction l generalizing S u with
  | nil => exact ⟨rfl, rfl, fun _ => .inl⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine walk_seq (walk_seq ((walk_mild (mild_form F V a j) c u).mono ?_))
    rintro ⟨m, u₁⟩ S₁ ⟨e₁, s₁⟩
    have old (w) (hw : w ∈ S₁) (b) (hb : b ∈ a :: l) (n) : w.2.1 ≠ some (.leaf j b n) := by
      rcases e₁ w hw with y | ⟨i, y, z⟩
      · exact new w y b hb n
      · rw [y]; intro x; cases x; exact z trivial
    refine ⟨fun w hw _ => ⟨fun x => absurd x.1.symm (old w hw a List.mem_cons_self m), fun x => absurd rfl x.2⟩, nofun, fun _ L => ?_⟩
    change Walk Pinned g ((l.mapM (fun a => row C' key F V j a .early) >>= fun bs => pure ((a, m, L) :: bs)).serve (pairs ν C) u₁)
      (insert (.dig, some (.leaf j a m), none) S₁) _
    refine walk_seq ((ih (List.nodup_cons.1 nd).2 (fun w hw => ?_) (fun w hw b hb n => ?_) u₁).mono ?_)
    · rcases hw with rfl | hw
      · exact .inr fun i x => by rcases x with x | x <;> cases x; trivial
      · exact (c.ext e₁) w hw
    · rcases hw with rfl | hw
      · intro x; cases x; exact (List.nodup_cons.1 nd).1 hb
      · exact old w hw b (List.mem_cons_of_mem _ hb) n
    rintro ⟨rows, u₂⟩ S₂ ⟨s₂, k₂, e₂⟩
    refine ⟨s₂.trans s₁, congrArg (a :: ·) k₂, fun w hw => ?_⟩
    rcases e₂ w hw with (y | y) | y | ⟨x, hx, y⟩
    · exact .inr (.inr ⟨_, List.mem_cons_self, y⟩)
    · exact (e₁ w y).imp_right .inl
    · exact .inr (.inl y)
    · exact .inr (.inr ⟨x, List.mem_cons_of_mem _ hx, y⟩)
theorem foldl_mem {γ β : Type} (k : γ → Name) (v : γ → β) (l : List γ) (nd : (l.map k).Nodup) (f : Name → β) {x} (hx : x ∈ l) :
    l.foldl (fun f x => update f (k x) (v x)) f (k x) = v x := by
  have off (l : List γ) (f : Name → β) (a) (n : a ∉ l.map k) : l.foldl (fun f x => update f (k x) (v x)) f a = f a := by
    induction l generalizing f with
    | nil => rfl
    | cons y l ih =>
      rw [List.map_cons, List.mem_cons, not_or] at n
      rw [List.foldl_cons, ih _ n.2, update_of_ne n.1]
  induction l generalizing f with
  | nil => cases hx
  | cons y l ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [List.foldl_cons, off _ _ _ nd.1, update_self]
    · exact ih nd.2 _ hx
theorem leaves_batch {ε : ℝ} (ok : X.Ok ε) {b j a} (m : a ∈ X.leaves b j) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_filter.1 m).1
  cases y <;> cases e
  exact ((ok.items b).2 _).1 hy
theorem leaves_nodup {ε : ℝ} (ok : X.Ok ε) (b j) : (X.leaves b j).Nodup :=
  ((ok.items b).1.filterMap fun y y' a e e' => by cases y <;> cases e; cases y' <;> cases e'; rfl).filter _

/-! ## The moves -/
variable {Q : ℕ} {τ : Type} {h : (x : Bytes) → τ → PMF (Out × τ)} {ε : ℝ}
theorem walk_host (keeps : Keeps) (F : X.Fine C C' ε) (x : X.Move) (s : St X τ) (b : Base C s.1.front s.2.1) (l : Link g u S s.1) :
    Walk Pinned g ((host C C' Q h .early key x s).serve (pairs ν C) u) S fun r S' => Base C r.1.2.1.front r.1.2.2.1 ∧ Link g r.2 S' r.1.2.1 := by
  have K := keeps p X C C' Q ε τ h .early key x s F b
  suffices Walk Pinned g ((host C C' Q h .early key x s).serve (pairs ν C) u) S fun r S' =>
      Grows C x s.1 s.2.1 s.2.2.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2.1 → Link g r.2 S' r.1.2.1 from
    (walk_ends this K).mono fun r _ y => ⟨y.2.1, y.1 y.2.2⟩
  by_cases sp : Special x
  swap
  · refine (walk_mild (reads_mono mild_easy (reads_host C C' Q h x s sp)) l.calm u).mono fun r S' y gr => ?_
    refine (l.ext y.1 y.2).grow gr.fresh (fun j a f => (gr.formed j a (.inr f)).1) fun z n => ?_
    rwa [gr.set fun j a => ⟨fun e => sp (e ▸ trivial), fun e => sp (e ▸ trivial)⟩]
  obtain ⟨G, W, V, t⟩ := s
  cases x with
  | ask z =>
    simp only [host]
    rcases e : G.set z with _ | v
    · exact walk_map (walk_op ((walk_ask l z e).mono fun _ _ y _ => y))
    · exact fun _ => l
  | lock j c =>
    simp only [host]
    split_ifs with m
    swap
    · exact fun _ => l
    refine walk_seq ((walk_rows G.front V j _ (leaves_nodup F.ok c j) l.calm (fun w hw a ha n x => ?_) u).mono ?_)
    · exact (l.left w hw j a n x).1 (by rw [leaves_batch F.ok ha]; exact m.2.1)
    rintro ⟨rows, u₁⟩ S₁ ⟨s₁, k₁, e₁⟩
    have c₁ : Calm Hard S₁ := fun w hw => by
      rcases e₁ w hw with y | ⟨i, y, -⟩ | ⟨x, -, rfl⟩
      exacts [l.calm w y, .inl ⟨i, y⟩, .inr fun i x => by rcases x with x | x <;> cases x; trivial]
    refine walk_seq ((walk_mild (q := op (.ask (.root ..))) ⟨trivial, fun _ => trivial⟩ c₁ u₁).mono ?_)
    rintro ⟨r, u₂⟩ S₂ ⟨e₂, s₂⟩ gr
    have l' := l.grow gr.fresh (fun j a f => (gr.formed j a (.inr f)).1) fun z n => n
    refine Link.ext (u := u) ⟨c₁, fun w hw j' a n x => ?_, fun w hw j' a n x => ?_, l'.sent⟩ e₂ (s₂.trans s₁) <;>
      rcases e₁ w hw with y | ⟨i, y, z⟩ | ⟨y, hy, rfl⟩
    · exact l'.left w y j' a n x
    · rw [y] at x; cases x; exact absurd trivial z
    · cases x
      have hb : X.batch (.attempt y.1) = c := leaves_batch F.ok (k₁ ▸ List.mem_map_of_mem hy)
      refine ⟨by simp [Front.move, hb], .inl ⟨rfl, ?_⟩⟩
      simp only [update_self]
      rw [foldl_mem (·.1) (fun x : Name × Sent × Dig => ((0 : Salt), x.2.1)) rows (k₁ ▸ leaves_nodup F.ok c j) _ hy]
    · exact l'.right w y j' a n x
    · rw [y]
    · cases x
  | commit j a =>
    simp only [host]
    split_ifs with m n
    · refine walk_seq ((walk_mild (reads_rear h (fun _ => trivial) _ _) l.calm u).mono ?_)
      rintro ⟨⟨⟨⟨_, B⟩, _⟩, t⟩, u₁⟩ S₁ ⟨e₁, s₁⟩
      dsimp only
      split_ifs
      · exact walk_map ((walk_leave (l.ext e₁ s₁) (by rw [m.1.1]; nofun)).mono fun _ _ y _ => y)
      · exact fun _ => l.ext e₁ s₁
    · refine walk_seq ((walk_mild (reads_rear h (fun _ => trivial) _ _) l.calm u).mono ?_)
      rintro ⟨⟨⟨⟨_, B⟩, _⟩, t⟩, u₁⟩ S₁ ⟨e₁, s₁⟩
      dsimp only
      split_ifs <;> exact fun _ => l.ext e₁ s₁
    · exact fun _ => l
  | audit j a =>
    simp only [host]
    split_ifs with m
    · refine walk_seq ((walk_mild (q := op (.keys a)) ⟨trivial, fun _ => trivial⟩ l.calm u).mono ?_)
      rintro ⟨k, u₁⟩ S₁ ⟨e₁, s₁⟩
      exact walk_map ((walk_leave (l.ext e₁ s₁) (by rw [m.1.1]; nofun)).mono fun _ _ y _ => y)
    · exact fun _ => l
  | _ => exact sp.elim

theorem start : Base C ({} : X.Grove).front {} :=
  ⟨fun _ _ b => (by rcases b with b | b | b <;> cases b), fun _ n => absurd rfl n, fun _ _ b => (by rcases b with b | b <;> cases b), nofun, nofun, nofun⟩
theorem Link.start : Link g ({} : Side X) ∅ {} := ⟨fun _ m => m.elim, fun _ m => m.elim, fun _ m => m.elim, fun _ m => m.elim⟩

end RobustTables.Ahead.Leafs

namespace RobustTables.Ahead

open Common Twins Leafs in
theorem leafs_of (keeps : Keeps) (rm : Rematch) : Ahead.Leafs := fun p X C C' Q ε ν key α A test τ h t F => by
  refine (good_eq rm ν C (pairs ν C) left_pairs right_pairs Pinned _ fun g => ?_).le
  exact (walk_caller C C' Q h (fun G W u S => Base C G.front W ∧ Link g u S G) ⟨start, Link.start⟩
    (fun x s u S i => walk_host keeps F x s i.1 i.2) A test t).mono fun r S ⟨_, _, i⟩ => ⟨Hard, i.2.calm, fun c => by cases c <;> exact id⟩

end RobustTables.Ahead
