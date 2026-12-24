import Graupel.Proof.Resharing.KeepLayer
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: a fork in the game is a bad test in the box of weights -/
noncomputable section
namespace Graupel.Reshare.Keep
open Classical Finset Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Graupel.Reshare.Out Graupel.Reshare.Runs
open Graupel.Proof.Two.Weights (Drawn decode eps)
open Graupel.Proof.Weights (Entries Ora)
open Common (Layer)
open Common.Hop (val)
open Common (avg avg_pure)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {moment : Moment}
  {G : (z : Beside L kem.CT ⊕ Ora box) → Joint' L kem.CT z} {table : Table} {key : RQ}
attribute [local irreducible] rings

/-! ## Inputs of the box -/
theorem sorted_of {n : ℕ} {x : ByParty Digest} (h : On (·.val < n) x) (d) : ∃ e, sorted (d, x) = .inr (d, e) ∧ spread e = x := by
  have some : ∃ e, spread e = x := by
    refine ⟨⟨List.ofFn fun i : Fin (min n 128) => (x (i.castLE (min_le_right ..))).getD 0, by simp⟩, funext fun i => ?_⟩
    have := h i
    simp only [spread, List.getElem?_ofFn, List.ofFnNthVal]
    split_ifs with u
    · obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (this.2 (by omega))
      exact (congrArg (fun y => Option.some (Option.getD y 0)) e).trans e.symm
    · exact (Option.not_isSome_iff_eq_none.1 (mt this.1 (by omega))).symm
  exact ⟨_, dif_pos some, some.choose_spec⟩
theorem sorted_inj : Injective sorted := fun a b h => by
  unfold sorted at h
  split_ifs at h with u v
  · exact Prod.ext (congrArg (·.1) (Sum.inr.inj h)) (u.choose_spec.symm.trans
      ((congrArg (spread ·.2) (Sum.inr.inj h)).trans v.choose_spec))
  · exact Sum.inl.inj h

/-! ## The invariant -/
def Begun (w : Log (scheme F)) (s : Seat L) (r : ℕ) : Prop := ∃ h new aux, w.Started s r (.reshare h new aux)
theorem Begun.add {w : Log (scheme F)} {e s r} (h : Begun w s r) : Begun (w.add e) s r :=
  let ⟨a, b, c, o, n, m⟩ := h; ⟨a, b, c, o, n, .tail _ m⟩
variable (F C moment G table key) in
structure Inv (w : Left F) (pts : Points) (t : Held) : Prop where
  (tidy : Tidy C w.1) (hid : Hid C w.2.2) (pub : w.1.log.pub.1 = table)
  book : Both F w.1.trace → ∃ P byt last, Book F C P w.1.core w.1.trace w.2.2 table (Begun w.1.log) ∧
    Mine F C (weights G) table key P w.1.core w.1.trace ⟨pts, byt, last, t⟩
variable {w : Left F} {pts pts' : Points} {t t' : Held} {i : Seat L} {r : ℕ} {x : Input' L kem}
  {y : Out.Moved E L kem.CT × Trace E L × Out.Lasting L kem}
theorem Inv.grows (h : Inv F C G table key w pts t) (g : Grows t t') : Inv F C G table key w pts t' := by
  refine ⟨h.tidy, h.hid, h.pub, fun b => ?_⟩
  obtain ⟨P, byt, last, B, m⟩ := h.book b
  have rd {o d v p z} (u : Read F C (weights G) table key w.1.trace ⟨pts, byt, last, t⟩ o d v p z) :
      Read F C (weights G) table key w.1.trace ⟨pts, byt, last, t'⟩ o d v p z := ⟨u.1, u.2.1, u.2.2.1, fun a b => g.2.2 (u.2.2.2 a b)⟩
  exact ⟨P, byt, last, B, m.base, m.rec', m.full, g.2.1 ▸ m.fired, g.1 ▸ m.used, m.added,
    fun _ _ _ _ _ _ _ e => (m.weighed _ _ _ _ _ _ _ e).imp fun _ u => ⟨rd u.1, u.2⟩,
    fun _ _ _ _ _ _ _ e => (m.listed _ _ _ _ _ _ _ e).imp fun _ u => u.imp fun _ u => ⟨rd u.1, u.2⟩,
    fun s a b st c => let ⟨r, o, d, v, z, p, ls, k, u₁, u₂, u₃, u₄⟩ := m.held s a b st c; ⟨r, o, d, v, z, p, ls, k, u₁, u₂, rd u₃, u₄⟩⟩
/-- The invariant after a step, from what the step did to the points. -/
theorem Inv.onward (h : Inv F C G table key w pts t) (ok : Allowed F w.1.log i r x)
    (m : y ∈ (fixed (pulled G) (stepping F cell (keeping F C 2) w i r x)).support)
    (mine : ∀ P byt last P', Book F C P w.1.core w.1.trace w.2.2 table (Begun w.1.log) →
      Mine F C (weights G) table key P w.1.core w.1.trace ⟨pts, byt, last, t⟩ → Apart F w.1.trace →
      Book F C P' (update w.1.core i y.1.2) y.2.1 y.2.2.2 table (Begun (next F w i r x y).1.log) → Apart F y.2.1 →
      Later P P' w.2.2 y.2.2.2 → w.1.trace.runs ⊆ y.2.1.runs → i ∉ C → (∀ r' ≠ r, y.1.2.runs r' = (w.1.core i).runs r') →
      Moves F (w.1.core i) r x y.1.2 y.2.1 → ∃ byt' last',
        Mine F C (weights G) table key P' (update w.1.core i y.1.2) y.2.1 ⟨pts', byt', last', t'⟩) :
    Inv F C G table key (next F w i r x y) pts' t' := by
  have hi : i ∉ C := fun u => ok.1 ((h.tidy.corrupt i).2 u)
  have kept := Graupel.Out.leaves_fixed _ (Text.leaves_serve (step_kept (w.1.core i) r x) _ _) y m
  obtain ⟨⟨grown, moves⟩, hid⟩ := paths_support hi _ _ _ _ h.hid (paths_and (paths_all _) (step_moves x)) y m
  refine ⟨h.tidy.after ok kept _, hid, h.pub, fun b => ?_⟩
  obtain ⟨P, byt, last, B, mn⟩ := h.book (grown.both b)
  have now (a n z) (e : x = .inl (.reshare a n z)) : Begun (next F w i r x y).1.log i r := by
    subst e; exact ⟨a, n, z, _, _, .head _⟩
  obtain ⟨P', B', after, -⟩ := (paths_support hi _ _ _ _ h.hid (Book.step (a := ⟨_, _, []⟩) B
    (Begun' := Begun (next F w i r x y).1.log) (fun _ _ => Begun.add) hi x fun a n z e =>
      ⟨fun v => v.elim fun _ v => v.elim fun _ v => v.elim fun _ => ok.2.2 (e ▸ rfl) _, now a n z e⟩) y m).1.2 b
  obtain ⟨byt', last', mn'⟩ := mine P byt last P' B mn (grown.both b).1 B' b.1 after.later grown.2.subset hi kept.runs moves
  exact ⟨P', byt', last', B', mn'⟩
theorem keeps_same {byt last} : Keeps ⟨pts, byt, last, t⟩ ⟨pts, byt, last, t⟩ :=
  ⟨fun _ _ _ e => ⟨e, rfl⟩, fun _ _ e => ⟨e, rfl⟩, fun _ _ => .inl, id, fun _ => subset_rfl⟩
theorem Inv.plain (h : Inv F C G table key w pts t) (ok : Allowed F w.1.log i r x)
    (m : y ∈ (fixed (pulled G) (stepping F cell (keeping F C 2) w i r x)).support) 
    (no : (∃ a, Adds (w.1.core i) r x a) → ∀ o d p b, y.1.2.runs r ≠ .added o d p b)
    (read : ∀ o d p z, Weighs (w.1.core i) r x o d p z → ∀ e, sorted (d, z) = .inr e → weights G (d, z) ∈ t.bad e → t.won) :
    Inv F C G table key (next F w i r x y) pts t := h.onward ok m fun P byt last P' B mn ap B' ap' later sub hi runs moves => by
  refine ⟨byt, last, mn.carry B B' ap' later sub hi runs moves keeps_same (fun _ _ _ => .inl) (fun _ _ _ u => (u rfl).elim)
    (fun _ _ => .inl) mn.used (fun u _ _ _ _ e => (no u _ _ _ _ e).elim) ?_⟩
  rintro ⟨o, d, p, z, u⟩ o' d' v p' y' e
  rw [weighing_eq u] at m
  obtain ⟨s, ms, rfl⟩ := (PMF.mem_support_map_iff ..).1 ((fixed_map (pulled G) _ _) ▸ m)
  cases (run_put _).symm.trans e
  obtain ⟨b, run, -, full, own⟩ := id u
  obtain ⟨pt, by'⟩ := mn.added _ _ _ _ _ _ run
  have grown := (paths_support hi _ _ _ _ h.hid (paths_all _) s ms).1
  refine ⟨z, ⟨⟨grown.2.subset (.head _), rfl⟩, pt, by' ▸ own, fun l far => ?_⟩, rfl⟩
  obtain ⟨ρ, aim, -, -, bad⟩ := mn.fired _ _ l
  obtain ⟨k, ek, sk⟩ := sorted_of full d
  have tie := B.stage i r; rw [run] at tie
  obtain rfl := aim.same B ap ⟨_, _, _, tie.1, rfl⟩
  exact read _ _ _ _ u _ ek (bad k ((congrFun sk _).trans (own.trans (congrArg some by'.symm))) far)
/-- Runs with distinct names come from distinct requests. -/
theorem room {P core l v} {g : Log (scheme F)} (B : Book F C P core l v table (Begun g)) {D : List Digest} (nd : D.Nodup)
    (h : ∀ d ∈ D, ∃ ρ, Aims P d ρ) : D.length ≤ requests g := by
  let is (e : Event (scheme F)) : Bool := e matches .step _ _ (.inl (.reshare ..)) ..
  have count (l : List (Event (scheme F))) : (l.filter is).length ≤
      (l.map fun | .step _ _ (.inl (.reshare ..)) .. => 1 | _ => 0).sum := by
    induction l with
    | nil => exact le_rfl
    | cons e l ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      split <;> rename_i u <;> simp only [is] at u <;> split at u <;> simp_all <;> omega
  have pick (d) (m : d ∈ D) : ∃ e ∈ g.events.filter is, ∃ s r o x y z, e = .step s r x y z ∧ P.joined s r = some (o, d) := by
    obtain ⟨_, s, r, o, j, -⟩ := h d m
    obtain ⟨u, n⟩ := Option.ne_none_iff_exists'.1 (B.started (a := ⟨l, v, []⟩) j)
    obtain ⟨_, _, _, _, _, e⟩ := (B.begun _ _ _ n).1
    exact ⟨_, List.mem_filter.2 ⟨e, rfl⟩, s, r, o, _, _, _, rfl, j⟩
  have : Nonempty (Event (scheme F)) := ⟨.corrupt (0, 0)⟩
  choose! f mem hf using pick
  refine (List.toFinset_card_of_nodup nd).ge.trans ((card_le_card_of_injOn (t := (g.events.filter is).toFinset) f
    (fun d m => mem_coe.2 (List.mem_toFinset.2 (mem d (List.mem_toFinset.1 m)))) fun a ma b mb e => ?_).trans
    ((List.toFinset_card_le _).trans (count _)))
  obtain ⟨_, _, _, _, _, _, e₁, j₁⟩ := hf a (List.mem_toFinset.1 ma)
  obtain ⟨_, _, _, _, _, _, e₂, j₂⟩ := hf b (List.mem_toFinset.1 mb)
  cases e₁.symm.trans (e.trans e₂)
  cases j₁.symm.trans j₂
  rfl
/-- The state of the box after the bytes b. -/
def fired (table : Table) (key : RQ) (C : Finset (Seat L)) (a : Role L × Digest × Dealing) (p : Party → Option Point)
    (t : Held) (b : Digest) : Held :=
  if (a.1.me.party ∈ honest C a.1.q.new ∧ Complete C a.1.q.new p) ∧ t.Opens a.2.1 fun _ => farAt C table key a.1.q.new p then
    t.after a.2.1 a.1.me.party (fun _ => farAt C table key a.1.q.new p) b else t
theorem val_bytes (a p X) : Hop.val (lower G) X (bytes C table key a p) t = avg (unif Digest) fun b => X b (fired table key C a p t b) := by
  unfold bytes fired
  by_cases u : a.1.me.party ∈ honest C a.1.q.new ∧ Complete C a.1.q.new p
  swap; rw [if_neg u, Hyb.val_sample]; simp only [u, false_and, if_false]
  rw [if_pos u, Hyb.val_bind, val_ask]
  simp only [u, true_and, Weights.serve]
  split_ifs
  · rw [fixed_map, avg_map]; exact congrArg₂ _ (PMF.bind_pure _) (funext fun _ => Hyb.val_pure ..)
  · exact (avg_pure ..).trans (Hyb.val_sample ..)
theorem Inv.adds (h : Inv F C G table key w pts t) (ok : Allowed F w.1.log i r x) {a} (u : Adds (w.1.core i) r x a) {p b z}
    (m : (joining F w i r a p b, z) ∈ (fixed (pulled G) (stepping F cell (keeping F C 2) w i r x)).support) :
    Inv F C G table key (next F w i r x (joining F w i r a p b, z)) (noted pts a p)
      (fired table key C a (noted pts a p a.2.1) t b) := h.onward ok m fun P byt last P' B mn ap B' ap' later sub hi runs moves => by
  obtain ⟨o, d, xs⟩ := a
  obtain ⟨run, rfl, new, -⟩ := u
  dsimp only at run new
  have tie := B.stage i r; rw [run] at tie
  have aim : Aims P d o.q.new := ⟨_, _, _, tie.1, rfl⟩
  have none' : pts d o.me.party = none := Option.eq_none_iff_forall_ne_some.2 fun q e => by
    obtain ⟨s, r', o', j, me, no⟩ := mn.rec' _ _ _ e
    obtain ⟨rfl, rfl⟩ := B.unique ap j tie.1 (me.trans (new_party new))
    exact no _ _ run
  have good : o.me.party ∈ honest C o.q.new := by
    obtain ⟨-, -, seat, role⟩ := (B.joined _ _ _ _ tie.1).1
    exact mem_filter.2 ⟨mem_univ _, (role.resolve_left fun v => new.not_gt v.1).2, seat_new _ new ▸ seat ▸ hi⟩
  have free : last d = none := Option.eq_none_iff_forall_ne_some.2 fun j e => by
    obtain ⟨ρ, aim', -, all, -⟩ := mn.fired _ _ e
    have := all _ (aim.same B ap aim' ▸ good)
    simp [none'] at this
  have here : noted pts (o, d, xs) p d = update (pts d) o.me.party (some p) := update_self ..
  have there {d'} (ne : d' ≠ d) : noted pts (o, d, xs) p d' = pts d' := update_of_ne ne ..
  let fire : Prop := Complete C o.q.new (noted pts (o, d, xs) p d)
  have opens : t.Opens d fun _ => farAt C table key o.q.new (noted pts (o, d, xs) p d) := by
    have out : d ∉ t.used := fun v => by simpa [free] using mn.used.2 d v
    refine ⟨out, (room B (List.nodup_cons.2 ⟨out, mn.used.1⟩) fun d' v => ?_).trans h.tidy.requests, fun _ => far_rare ..⟩
    rcases List.mem_cons.1 v with rfl | v
    · exact ⟨_, aim⟩
    · obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (mn.used.2 _ v)
      exact (mn.fired _ _ e).imp fun _ u => u.1
  have state : fired table key C (o, d, xs) (noted pts (o, d, xs) p d) t b = if fire then
      t.after d o.me.party (fun _ => farAt C table key o.q.new (noted pts (o, d, xs) p d)) b else t := by
    simp only [fired, good, opens, true_and, and_true, fire]
  let last' := if fire then update last d (some o.me.party) else last
  have old {d' j} (e : last d' = some j) : d' ≠ d := fun c => by rw [c, free] at e; cases e
  have up {d' j} (e : last d' = some j) : last' d' = some j := by
    simp only [last']; split_ifs; exacts [(update_of_ne (old e) ..).trans e, e]
  have back {d' j} (e : last' d' = some j) : last d' = some j ∨ fire ∧ d' = d ∧ j = o.me.party := by
    simp only [last'] at e; split_ifs at e with f
    · by_cases c : d' = d
      · subst c; rw [update_self] at e; cases e; exact .inr ⟨f, rfl, rfl⟩
      · exact .inl ((update_of_ne c ..).symm.trans e)
    · exact .inl e
  have point {d' j} (ne : ¬ (d' = d ∧ j = o.me.party)) : noted pts (o, d, xs) p d' j = pts d' j ∧
      update byt d (update (byt d) o.me.party b) d' j = byt d' j := by
    by_cases c : d' = d
    · subst c
      have : j ≠ o.me.party := fun v => ne ⟨rfl, v⟩
      rw [here, update_self, update_of_ne this, update_of_ne this]; exact ⟨rfl, rfl⟩
    · rw [there c, update_of_ne c]; exact ⟨rfl, rfl⟩
  dsimp only
  rw [state]
  refine ⟨update byt d (update (byt d) o.me.party b), last', mn.carry B B' ap' later sub hi runs moves
    ⟨fun d' j q e => ?_, fun _ _ e => ⟨up e, there (old e)⟩, fun _ _ e => (back e).imp_right ?_, ?_, fun c => ?_⟩
    (fun d' j q e => ?_) (fun d' ρ aim' ne all => ?_) (fun d' j e => (back e).imp_right ?_) ?_ (fun _ o' d' p' b' e => ?_) ?_⟩
  · have := point (d' := d') (j := j) (by rintro ⟨rfl, rfl⟩; cases none'.symm.trans e)
    exact ⟨this.1.trans e, this.2⟩
  · rintro ⟨-, rfl, rfl⟩; exact none'
  · split_ifs <;> exact id
  · split_ifs; swap; exact subset_rfl
    simp only [Weights.State.after]; split_ifs; exacts [Set.subset_union_left, subset_rfl]
  · by_cases c : d' = d ∧ j = o.me.party
    · obtain ⟨rfl, rfl⟩ := c
      exact .inr ⟨o, tie.1, (new_party new).symm, fun _ _ v => nomatch (run_put _).symm.trans v⟩
    · exact .inl ((point c).1.symm.trans e)
  · obtain rfl : d' = d := by_contra fun c => ne (there c)
    obtain rfl := aim'.same B' ap' (aim.later later)
    simp only [last', show fire from all, if_true, update_self, Option.isSome_some]
  · rintro ⟨f, rfl, rfl⟩
    refine ⟨_, aim.later later, good, f, fun e he => ?_⟩
    simp only [update_self] at he
    simp only [if_pos f, Weights.State.after, if_pos (show Weights.Holds d' o.me.party b (d', e) from ⟨rfl, he⟩)]
    exact Set.subset_union_right
  · have all (d') (v : d' ∈ t.used) : (last' d').isSome := by
      obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (mn.used.2 _ v); rw [up e]; rfl
    split_ifs with f; swap; exact ⟨mn.used.1, all⟩
    refine ⟨List.nodup_cons.2 ⟨opens.1, mn.used.1⟩, fun d' v => (List.mem_cons.1 v).elim ?_ (all d')⟩
    rintro rfl; simp only [last', f, if_true, update_self, Option.isSome_some]
  · cases (run_put _).symm.trans e
    exact ⟨(congrFun here _).trans (update_self ..), by simp only [update_self]⟩
  · rintro ⟨_, _, _, _, _, v, -⟩; cases run.symm.trans v

/-! ## The end -/
theorem Inv.won (h : Inv F C G table key w pts t) (sized : Sized L) (good : Good table key) (b : Both F w.1.trace)
    (fork : Forked w.1.log.Corrupt w.1.log.pub.1 w.1.core) : t.won := by
  obtain ⟨P, byt, last, B, mn⟩ := h.book b
  obtain ⟨spread', ρ, name, all, S, big, inside, ne⟩ := fork
  simp only [h.tidy.corrupt, h.pub] at spread' all inside
  obtain ⟨f, low, zero, base⟩ := mn.base
  have first (S : Finset Party) (big : L.t 0 ≤ #S) : opened w.1.core 0 S = key := by
    refine Eq.trans (sum_congr rfl fun j _ => congrArg _ ?_) ((low S big 0).trans zero)
    have := base j
    cases e : (w.1.core (0, j)).held <;> rw [e] at this
    · cases this
    · exact Option.some.inj this
  rw [first _ (card_first ((sized 0).2.1.trans (sized 0).2.2)).ge] at ne
  have later : ρ ≠ 0 := fun e => ne (by subst e; exact first S big)
  have each (j) (m : j ∈ honest C ρ) := (all j (mem_filter.1 m).2.1 (mem_filter.1 m).2.2).imp fun st u =>
    And.intro u.1 (And.intro u.2 (mn.held _ (mem_filter.1 m).2.2 later st u.1))
  have sub : S ⊆ honest C ρ := fun j m => mem_filter.2 ⟨mem_univ _, inside j m⟩
  obtain ⟨j₀, m₀⟩ : S.Nonempty := card_pos.1 ((sized ρ).1.trans_le big)
  obtain ⟨_, -, n₀, _, _, d, v, z, _, ls, k, -, -, rd₀, -, -, l₀, g₀, -⟩ := each j₀ (sub m₀)
  have one (j) (m : j ∈ honest C ρ) : ∃ r o p, P.joined (ρ, j) r = some (o, d) ∧ o.me.party = j ∧ o.q.new = ρ ∧
      Read F C (weights G) table key w.1.trace ⟨pts, byt, last, t⟩ o d v p z ∧ ls j = some (listOf table (decode (weights G (d, z))) p) ∧
      Passes (L.t ρ) (L.n ρ) (fun k => (ls k).getD 0) ∧ (w.1.core (ρ, j)).held.elim 0 (·.secrets.share) = p.1 := by
    obtain ⟨st, u, n, r, o, d', v', z', p, ls', k', jn, new, rd, own, pass, l, g, sh⟩ := each j m
    obtain ⟨-, -, -, rfl⟩ := RunInput.group.inj (Listed.inj b.1 (n ▸ g) (n₀ ▸ g₀))
    cases l.inj b.1 l₀
    cases rd.1.inj b.1 rd₀.1
    have seat := ((B.joined _ _ _ _ jn).1.2.2.1).trans (seat_new _ new)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj seat
    exact ⟨r, o, p, jn, e₂.symm, e₁.symm, rd, e₂ ▸ own, e₁ ▸ pass, by rw [u]; exact sh⟩
  choose rn o p' jn me new rd own pass sh using one
  have pt (j) (m : j ∈ honest C ρ) : pts d j = some (p' j m) := (congrArg (pts d) (me j m)).symm.trans (rd j m).2.1
  have aim : Aims P d ρ := ⟨_, _, _, jn _ (sub m₀), new _ (sub m₀)⟩
  obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (mn.full d ρ j₀ aim (Option.isSome_iff_exists.2 ⟨_, pt _ (sub m₀)⟩)
    fun j m => Option.isSome_iff_exists.2 ⟨_, pt j m⟩)
  obtain ⟨ρ', aim', m, -⟩ := mn.fired _ _ e
  obtain rfl := aim.same B b.1 aim'
  refine (rd j m).2.2.2 (by rw [me j m]; exact e) (new j m ▸ ⟨good, spread', (sized _).1, fun i u => (mem_filter.1 u).2.1,
    ⟨_, pass j m, fun i u => by simp only [own i u, pt i u, Option.getD_some]⟩, S, sub, big, fun c => ne (Eq.trans (sum_congr rfl fun i u => ?_) c)⟩)
  simp only [sh i (sub u), pt i (sub u), Option.getD_some]
end Graupel.Reshare.Keep
