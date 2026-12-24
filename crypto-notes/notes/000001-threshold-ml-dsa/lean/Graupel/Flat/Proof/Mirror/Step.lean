import Graupel.Flat.Proof.Mirror.Rel
/-! # Flat Graupel: each step of a party keeps the relation -/
noncomputable section
namespace Graupel.Flat.Mirror
open Classical Finset Function Common Common.Threshold
open Graupel.Proof
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}

theorem input_sign {p c S rid I msg} (e : input p c = some (.sign S rid I msg)) :
    c = .inl (.sign ⟨⟨p.table.pk, committee p.T p.N⟩, S, msg, .inr (rid, I)⟩) := by
  rcases c with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.sign.inr => simp only [input] at e; split_ifs at e with h; cases e; rw [h]
  all_goals first | cases e | (cases x <;> cases e)
theorem input_start {p c t} (e : input p c = some (.start t)) : c = .inl (.other (.inl t)) := by
  rcases c with (_ | _ | ⟨_, _, _, _ | _⟩ | _ | (_ | _)) | x
  case inl.other.inl => cases e; rfl
  case inl.sign.inr => simp only [input] at e; split_ifs at e; cases e
  all_goals first | cases e | (cases x <;> cases e)
theorem on_map {δ} {β γ : Type} {n : ℕ} (L : Fin n → Option β) (f : β → γ) (v : Fin n → Option δ) :
    On (fun a => ((L a).map f).isSome) v ↔ On (fun a => (L a).isSome) v := by simp only [On, Option.isSome_map]
theorem rel_mem {β γ : Type} {P : β → γ → Prop} {a : Option β} {b : Option γ} (h : Option.Rel P a b) {y} (m : y ∈ b) :
    ∃ x ∈ a, P x y := by cases h <;> cases m; exact ⟨_, rfl, ‹_›⟩
theorem rel_mem' {β γ : Type} {P : β → γ → Prop} {a : Option β} {b : Option γ} (h : Option.Rel P a b) {x} (m : x ∈ a) :
    ∃ y ∈ b, P x y := by cases h <;> cases m; exact ⟨_, rfl, ‹_›⟩
namespace Ground
variable (G : Ground F T N C) (ev : Events F T N) (u : Lots) (o : Owners) (i : Party)
/-- What holds before a step of run r on the input x. -/
structure Before (s : State E) (num : ℕ → ℕ) (r : ℕ) (c : Command types ⊕ Input) (x : Input) (next : ℕ) : Prop where
  honest : i ∉ C
  member : G.Member ev u o i s num
  input : input (G.secrets i) c = some x
  once : c.isLeft → ∀ c' y m, Event.step (S := scheme F T N) i r (.inl c') y m ∉ ev
  fresh : ∀ h, next ≤ h.2.val → u h = .new
  cap : next + blocksOf x ≤ 2 ^ 64
/-- The step keeps the relation. -/
def Keeps (s : State E) (num : ℕ → ℕ) (r : ℕ) (c : Command types ⊕ Input) (x : Input) (next : ℕ) : Prop :=
  G.Tri i (G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u) (step (G.own i) s r x)
    (step (G.asked i (numberOf x next (num r))) (bare (G.d.z i) s) r x)
    (G.Post ev u o i r c num (numberOf x next (num r)) (next + blocksOf x))
variable {G ev u o i} {s : State E} {num : ℕ → ℕ} {r next : ℕ} {c : Command types ⊕ Input} {x : Input}
  (h : G.Before ev u o i s num r c x next)
include h
theorem Before.later (k : Commit.Handle seals) (a : next + blocksOf x ≤ k.2.val) : u k = .new := h.fresh k (by omega)
theorem Before.shows : (bare (G.d.z i) s).secrets = G.shown i := by rw [Ground.shown, ← h.member.secrets]; rfl
theorem Before.refuse {l w} (a : G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u l w) :
    G.Post ev u o i r c num (numberOf x next (num r)) (next + blocksOf x) (.refused, s) (.refused, bare (G.d.z i) s) l w := by
  refine .quiet h.later a rfl rfl (h.member.next (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) rfl (fun _ _ => rfl) ?_
    h.member.batches)
  have t := h.member.runs r
  cases e : s.run r <;> rw [e] at t
  case coinCommitted =>
    obtain ⟨p, ⟨c', y, m, q⟩, v⟩ := t
    refine ⟨p, ⟨c', y, m, List.mem_cons_of_mem _ q⟩, ?_⟩
    cases x
    case start => exact (h.once (by rw [input_start h.input]; rfl) _ _ _ q).elim
    all_goals exact v
  case opened => exact t.imp fun _ v => ⟨v.1.mono (List.subset_cons_self ..), v.2⟩
  case told => exact t.imp fun _ v => ⟨v.1.mono (List.subset_cons_self ..), v.2⟩
  all_goals exact t
/-- The run moves to the state X. -/
theorem Before.moves {l w n out X} (a : G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u l w) (none : notes out = [])
    (tie : G.TieRun (.step i r c out (notes out) :: ev) u o i r n X) :
    G.Post ev u o i r c num n (next + blocksOf x) (out, s.put r X) (out, (bare (G.d.z i) s).put r (bareRun X)) l w :=
  .quiet h.later a (by rw [bare_put]) none (h.member.put (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) tie)
/-- The run moves to the state X, and the batch rid to the state B. -/
theorem Before.stores {l w n out X rid B} (a : G.At (fun cl => ∀ e ∈ cl, G.Entered ev e) u l w) (none : notes out = [])
    (tie : G.TieRun (.step i r c out (notes out) :: ev) u o i r n X) (tie' : G.TieBatch i B) :
    G.Post ev u o i r c num n (next + blocksOf x) (out, (s.put r X).store rid B)
      (out, ((bare (G.d.z i) s).put r (bareRun X)).store rid (bareBatch B)) l w :=
  .quiet h.later a (by rw [bare_store, bare_put]) none
    ((h.member.put (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) tie).store tie')
omit h

theorem keeps_start {t} (h : G.Before ev u o i s num r c (.start t) next) (e : s.run r = .idle) :
    G.Keeps ev u o i s num r c (.start t) next := by
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .idle from congrArg bareRun e, e, h.shows, h.member.secrets]
  dsimp only
  split_ifs with a b b
  rotate_left
  · exact (b a).elim
  · exact (a b).elim
  · exact .pure fun _ _ => h.refuse
  obtain rfl := input_start h.input
  have cap : next + (t.extra + 1) ≤ 2 ^ 64 := h.cap
  have lt : next < 2 ^ 64 := by omega
  have hd : handle next = some ((), ⟨next, lt⟩) := dif_pos lt
  refine (Par.sample _).same fun string => hash_then _ ((tri_commit h.honest hd (h.fresh _ le_rfl) _ _ _).bind fun y y' => ?_)
  refine .pure fun l w ⟨same, at'⟩ => ?_
  subst same
  have f : Frame u o (setAt u ((), ⟨next, lt⟩) (.sealed y.1)) (update o ((), ⟨next, lt⟩) (i, r)) (i, r) := fun k x v _ => by
    have ne : k ≠ ((), ⟨next, lt⟩) := by rintro rfl; rw [h.fresh _ le_rfl] at v; cases v
    exact ⟨(if_neg ne).trans v, update_of_ne ne ..⟩
  refine ⟨congrArg _ (bare_put _ s r (.coinCommitted t string _ y.1 y.2)).symm, nofun, _, _,
    at'.mono fun _ a e b => (a e b).mono (List.subset_cons_self ..), h.member.put (List.subset_cons_self ..) f ⟨a, ⟨_, _, _, List.mem_cons_self ..⟩, _, hd, if_pos rfl,
      update_self ..⟩, f, fun k v => (if_neg ?_).trans (h.later k v)⟩
  rintro rfl
  exact absurd (show next + (t.extra + 1) ≤ next from v) (by omega)
theorem keeps_commitments {L t string tid x d} (h : G.Before ev u o i s num r c (.coinCommitments L) next)
    (e : s.run r = .coinCommitted t string tid x d) : G.Keeps ev u o i s num r c (.coinCommitments L) next := by
  have tie := h.member.runs r
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .coinCommitted t string tid 0 d from congrArg bareRun e, e, h.shows, h.member.secrets]
  rw [e] at tie
  dsimp only
  split_ifs with a b b
  rotate_left
  · exact (b a).elim
  · exact (a b).elim
  · exact .pure fun _ _ v => h.moves (X := .idle) v rfl trivial
  obtain ⟨takes, -, k, hd, sealed, owner⟩ := tie
  refine (tri_reveal hd sealed _ _ _).map fun y y' l w ⟨same, at'⟩ => ?_
  subst same
  have f : Frame u o (setAt u k .opened) o (i, r) := fun k' x v ne => ⟨(if_neg (by rintro rfl; exact ne owner)).trans v, rfl⟩
  refine ⟨congrArg _ (bare_put _ s r (.coinOpened t string tid y' L)).symm, nofun, _, _,
    at'.mono fun _ a e b => (a e b).mono (List.subset_cons_self ..),
    h.member.put (List.subset_cons_self ..) f takes, f, fun k' v => (if_neg ?_).trans (h.later k' v)⟩
  rintro rfl
  rw [h.later _ v] at sealed; cases sealed
theorem keeps_coin {p t string tid x L} (h : G.Before ev u o i s num r c (.coinOpeners p) next)
    (e : s.run r = .coinOpened t string tid x L) : G.Keeps ev u o i s num r c (.coinOpeners p) next := by
  have tie := h.member.runs r
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .coinOpened t string tid x L from congrArg bareRun e, e, h.shows, h.member.secrets]
  rw [e] at tie
  dsimp only
  by_cases a : On (· ∈ t.signers) p ∧ p i = some x
  swap
  · rw [if_pos (by exact a), if_pos (by exact a)]; exact .pure fun _ _ v => h.moves (X := .idle) v rfl trivial
  rw [if_neg (by exact fun v => v a), if_neg (by exact fun v => v a)]
  refine (par_toss _ _ _ _).same fun coin => ?_
  cases coin with
  | none => exact .pure fun _ _ v => h.moves (X := .idle) v rfl trivial
  | some coin =>
  refine Par.same (.each_eq fun b => (par_ora _).same fun id => (par_ora _).map fun _ _ e => congrArg _ e) fun α => ?_
  refine (par_hash' _).same fun sid => Par.same (.mapM (fun _ => par_hash' _) _) fun hs => (par_hash' _).same fun rid => ?_
  have same : (bare (G.d.z i) s).batch rid = none ↔ s.batch rid = none := Option.map_eq_none_iff
  split_ifs with a b b
  rotate_left
  · exact (b ⟨a.1, same.2 a.2⟩).elim
  · exact (a ⟨b.1, same.1 b.2⟩).elim
  · exact .pure fun _ _ v => h.moves (X := .idle) v rfl trivial
  refine Par.bind (.forEach id (fun v : Place E × Vec 5 Fq × Rounded => (v.1, 0, v.2.2))
    (fun _ _ v => G.Sound i t.signers (v.1, v.2.1)) (fun _ => (congrFun Option.map_id _).symm) fun a b _ =>
      (par_body h.honest (by exact tie.1) _ _).map fun _ _ v => ⟨congrArg _ v.1, rfl, v.2⟩) fun y y' ⟨same, sound⟩ => ?_
  subst same
  refine .pure fun l w v => ?_
  have := h.stores (n := numberOf (.coinOpeners p) next (num r)) (out := .bodies rid fun a => (y a).map (·.2.2)) (X := .bound rid)
    (rid := rid) (B := .sent t fun a => (y a).map fun v => (v.1, v.2.1)) v rfl trivial ⟨tie, fun a k m => by
      obtain ⟨z, m', rfl⟩ := Option.map_eq_some_iff.1 m
      exact let ⟨_, _, q⟩ := rel_mem (sound a) m'; q⟩
  simp only [bareBatch, bareRun, Option.map_map] at this ⊢; exact this
theorem keeps_sums {W rid} (h : G.Before ev u o i s num r c (.sums W) next) (e : s.run r = .bound rid) :
    G.Keeps ev u o i s num r c (.sums W) next := by
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .bound rid from congrArg bareRun e, e]
  dsimp only
  rw [show (bare (G.d.z i) s).batch rid = (s.batch rid).map bareBatch from rfl]
  rcases b : s.batch rid with _ | ⟨t, kept⟩ | _ | _
  case some.sent =>
    have tie := h.member.batches rid _ b
    simp only [Option.map_some, bareBatch]
    split_ifs with a
    swap; · exact .pure fun _ _ v => h.stores (X := .idle) (B := .dropped) v rfl trivial trivial
    refine (par_hash' _).ends fun view _ l w same v => ?_
    subst same
    have := h.stores (n := numberOf (.sums W) next (num r)) (out := .done) (X := .idle) (rid := rid)
      (B := .ready t view fun a => (kept a).map (·, W a)) v rfl trivial ⟨tie.1, fun a k m => by
        obtain ⟨z, m', rfl⟩ := Option.map_eq_some_iff.1 m
        exact tie.2 a z m'⟩
    simp only [bareBatch, bareRun, Option.map_map] at this ⊢; exact this
  all_goals exact .pure fun _ _ => h.refuse
theorem keeps_sign {S rid I msg} (h : G.Before ev u o i s num r c (.sign S rid I msg) next) (e : s.run r = .idle) :
    G.Keeps ev u o i s num r c (.sign S rid I msg) next := by
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .idle from congrArg bareRun e, e, h.shows, h.member.secrets]
  dsimp only
  rw [show (bare (G.d.z i) s).batch rid = (s.batch rid).map bareBatch from rfl]
  rcases b : s.batch rid with _ | _ | ⟨t, view, kept⟩ | _
  case some.ready =>
    have tie := h.member.batches rid _ b
    simp only [Option.map_some, bareBatch, Option.isSome_map]
    split_ifs with a
    swap; · exact .pure fun _ _ => h.refuse
    obtain rfl := a.1
    obtain rfl := input_sign h.input
    refine (par_mu msg).bind fun μ μ' ⟨p, q⟩ => ?_
    subst p q
    have sound (a k) (m : k ∈ if a ∈ I then kept a else none) : G.Sound i t.signers k.1 := by
      split_ifs at m; exacts [tie.2 a k m, nomatch m]
    refine (par_hash' _).same fun view' => Par.same (.forEach_eq (fun v => (bareKept v.1, v.2)) (fun a => by split_ifs <;> rfl)
      fun a k m => par_key h.honest (by rw [(sound a k m).1]; exact tie.1.1) _ _ _) fun y => .pure fun l w v => ?_
    have := h.stores (n := numberOf (.sign t.signers rid I msg) next (num r)) (out := .keyShares y)
      (X := .opened rid I (G.mu msg) view' fun a => if a ∈ I then kept a else none) (rid := rid)
      (B := .ready t view fun a => if a ∈ I then none else kept a) v rfl
      ⟨_, ⟨tie.1, msg, y, List.mem_cons_self .., rfl⟩, sound⟩ ⟨tie.1, fun a k m => by
        dsimp only at m; split_ifs at m; exacts [(nomatch m), tie.2 a k m]⟩
    simp only [bareBatch, bareRun, apply_ite (Option.map _), Option.map_none] at this ⊢; exact this
  all_goals exact .pure fun _ _ => h.refuse
theorem keeps_keys {k rid I μ view kept} (h : G.Before ev u o i s num r c (.keys k) next)
    (e : s.run r = .opened rid I μ view kept) : G.Keeps ev u o i s num r c (.keys k) next := by
  have tie := h.member.runs r
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .opened rid I μ view _ from congrArg bareRun e, e, h.shows, h.member.secrets]
  rw [e] at tie
  dsimp only
  rw [bare_alive]
  split_ifs with a b d d
  rotate_left
  · exact (d b).elim
  · exact (b d).elim
  · exact .pure fun _ _ v => h.stores (X := .idle) (B := .dropped) v rfl trivial trivial
  · exact .pure fun _ _ => h.refuse
  obtain ⟨S, signs, sound⟩ := tie
  refine (par_hash' _).same fun view' => Par.same (.forEach_eq (fun v => ((bareKept v.1.1, v.1.2), v.2))
    (fun a => by cases kept a <;> cases k a <;> rfl) fun a v _ => .pick (fun _ => par_ora _) _ _ _) fun p => ?_
  have sound' (a v) (m : v ∈ (do pure ((← kept a).1, ← k a, ← (p a).join) : Option (Kept E × Report × Pick))) :
      G.Sound i S v.1 := by
    revert m
    cases q : kept a <;> cases k a <;> cases (p a).join <;> intro m <;> cases m
    exact sound a _ q
  refine Par.ends (.forEach_eq (fun v => (bareKept v.1, v.2)) (fun a => by cases kept a <;> cases k a <;> cases (p a).join <;> rfl)
    fun a v m => par_tell h.honest _ _ _ (by rw [(sound' a v m).1]; exact signs.1.1)) fun y _ l w same v => ?_
  subst same
  have := h.moves (n := numberOf (.keys k) next (num r)) (out := .valueShares y)
    (X := .told rid I μ view' fun a => do pure ((← kept a).1, ← k a, ← (p a).join)) v rfl
    ⟨S, signs.mono (List.subset_cons_self ..), sound'⟩
  refine (congrArg (fun z => G.Post _ _ _ _ _ _ _ _ _ _ (_, State.put _ r (.told rid I μ view' z)) l w) (funext fun a => ?_)).mp this
  dsimp only
  cases kept a <;> cases k a <;> cases (p a).join <;> rfl
theorem keeps_values {v' rid I μ view live} (h : G.Before ev u o i s num r c (.values v') next)
    (e : s.run r = .told rid I μ view live) : G.Keeps ev u o i s num r c (.values v') next := by
  have tie := h.member.runs r
  unfold Keeps step
  rw [show (bare (G.d.z i) s).run r = .told rid I μ view _ from congrArg bareRun e, e, h.shows, h.member.secrets]
  rw [e] at tie
  dsimp only
  rw [bare_alive, on_map]
  split_ifs with a b
  rotate_left
  · exact .pure fun _ _ v => h.stores (X := .idle) (B := .dropped) v rfl trivial trivial
  · exact .pure fun _ _ => h.refuse
  obtain ⟨S, signs, sound⟩ := tie
  refine (par_hash' _).same fun view' => ?_
  let L (a : Attempt) : Option ((Kept E × Report × Pick) × Fin P4) := do pure (← live a, ← v' a)
  have sound' (a v) (m : v ∈ L a) : G.Sound i S v.1.1 := by
    unfold L at m
    revert m
    cases q : live a <;> cases v' a <;> intro m <;> cases m
    exact sound a _ q
  refine Tri.pre (I' := G.At (fun cl => ∀ e ∈ cl, G.Entered ev e ∨ ∃ a, ∃ v ∈ L a, e = (i, S, G.mark i rid I μ view' a v)) u)
    (Par.ends (.forEach (L := L) (fun v => ((bareKept v.1.1, v.1.2), v.2)) id (fun a v y => y.1 = G.mark i rid I μ view' a v)
      (fun a => by unfold L; cases live a <;> cases v' a <;> rfl) fun a v m => par_close h.honest _ _ _ _ _ _
        (by rw [(sound' a v m).1]; exact signs.1.1) (sound' a v m).2 fun cl old e q => ?_) fun y y' l w ⟨same, marks⟩ v => ?_)
    fun _ _ v => v.mono fun _ a e q => .inl (a e q)
  · rcases List.mem_cons.1 q with rfl | q
    exacts [.inr ⟨a, v, m, by rw [(sound' a v m).1]⟩, old e q]
  obtain rfl : y' = y := by rw [same]; simp
  refine ⟨congrArg _ (bare_put _ s r .idle).symm, fun _ _ => ⟨_, _, _, _, signs⟩, u, o, v.mono fun cl a e q => ?_,
    h.member.put (List.subset_cons_self ..) (fun _ _ a _ => ⟨a, rfl⟩) trivial, fun _ _ a _ => ⟨a, rfl⟩, h.later⟩
  obtain old | ⟨k, z, m, rfl⟩ := a e q
  · exact old.mono (List.subset_cons_self ..)
  obtain ⟨p, m', same⟩ := rel_mem' (marks k) m
  exact ⟨r, signs.mono (List.subset_cons_self ..), _, _, _, List.mem_cons_self ..,
    List.mem_filterMap.2 ⟨k, List.mem_finRange k, by rw [show y' k = some p from m', ← same]; rfl⟩⟩
/-- Each step of a party keeps the relation. -/
theorem keeps (h : G.Before ev u o i s num r c x next) : G.Keeps ev u o i s num r c x next := by
  cases e : s.run r <;> cases x
  case idle.start => exact keeps_start h e
  case coinCommitted.coinCommitments => exact keeps_commitments h e
  case coinOpened.coinOpeners => exact keeps_coin h e
  case bound.sums => exact keeps_sums h e
  case idle.sign => exact keeps_sign h e
  case opened.keys => exact keeps_keys h e
  case told.values => exact keeps_values h e
  all_goals
    have e' : (bare (G.d.z i) s).run r = bareRun (s.run r) := rfl
    rw [e] at e'
    simp only [Keeps, step, e, e', bareRun]
    exact .pure fun _ _ => h.refuse
end Ground
end Graupel.Flat.Mirror
