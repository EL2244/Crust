import MoulinMajority.Sealed.OnBytes.Proof.CoreRel
import MoulinMajority.Sealed.OnBytes.Proof.CoreGame
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w w' : Both D} {g : Fix G} {K : Keys G} {i : Party G} {l : Label} {v : Dig} {S : Finset (Party G)} {x : Formed G} {m : Bytes}

theorem mem_others {j : Party G} : j ∈ others S i ↔ j ∈ S ∧ j ≠ i := by simp [others, and_comm]
theorem mem_honest {j : Party G} : j ∈ honest S ↔ j ∈ S ∧ j ∉ G.corrupt := by simp [honest]
theorem lookup_mem {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a c} (h : L.lookup a = some c) : (a, c) ∈ L := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h; simp [e]
theorem lookup_ne {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a b : A} {c} (h : a ≠ b) : ((b, c) :: L).lookup a = L.lookup a := by
  rw [List.lookup_cons, beq_false_of_ne h]
theorem lookup_at {A C : Type} [BEq A] [LawfulBEq A] {L : List (A × C)} {a : A} {c} : ((a, c) :: L).lookup a = some c := by simp
theorem mark_at (s : Mid G) (l a b v) : s.markAt g l a b v = mark g s.keys l a b v := by
  unfold Mid.markAt Mid.mark mark; split_ifs <;> rfl
theorem closed_keys (s : Mid G) : (s.closed g true i l v S m).keys = s.keys := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_seen (s : Mid G) : (s.closed g true i l v S m).seen = s.seen := by unfold Mid.closed; split_ifs <;> rfl
theorem closed_made (s : Mid G) : (s.closed g true i l v S m).made = s.made := by unfold Mid.closed; split_ifs <;> rfl
theorem acts_mapM {f : α → Calls G β} {v : α → β} {σ} (b : Books D) (l : List α) (h : ∀ a ∈ l, rights g (f a) σ = .pure (v a, σ)) :
    acts g (l.mapM fun a => (liftM (f a) : Act D β)) b σ = .pure ((l.map v, b), σ) := by
  induction l with
  | nil => exact acts_pure ..
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (acts_then _ (acts_lift _ (h a (.head _)))).trans ((acts_then _ (ih fun c m => h c (.tail _ m))).trans (acts_pure ..))
variable {b : Books D} (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j))
section
include shown
theorem rights_mark (l a c v σ) : rights g (b.mark l a c v) σ = .pure (mark g K l a c v, σ) := by
  unfold Books.mark mark; split_ifs with u
  · rw [shown _ _ u]; exact rights_cell ..
  · exact rights_cell ..
theorem rights_sum (l v S j σ) : rights g (b.sum l v S j) σ = .pure (sum g K l v S j, σ) :=
  rights_map _ (rights_mapM _ fun k _ => rights_mark shown l k j v σ)
theorem acts_opening (l v S j m σ) : acts g (opening l v S j m) b σ = .pure ((⟨⟩,
    { b with pads := ((l, sum g K l v S j, v, j), shifted (g (.inl (.cover l v j))) (List.replicate 48 0 ++ m)) :: b.pads }), σ) :=
  (acts_then _ (acts_get ..)).trans <| (acts_then _ (acts_lift _ (rights_sum shown ..))).trans <|
    (acts_then _ (acts_lift _ (rights_cell ..))).trans (acts_set ..)
theorem rights_pad (l v S j σ) : rights g (b.pad l v S j) σ =
    .pure ((b.pads.lookup (l, sum g K l v S j, v, j)).getD (base g (.cover l (sum g K l v S j) v j)), σ) := by
  refine (rights_then _ (rights_sum shown ..)).trans ?_
  cases b.pads.lookup (l, sum g K l v S j, v, j)
  exacts [rights_cell .., rights_pure ..]
end

/-- The books after party i has sent its tags on v. -/
def marks (b : Books D) (g : Fix G) (K : Keys G) (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) (x : Formed G) : Books D :=
  if b.Gave l v i then b else { b with
    formed := ((l, v, i), x) :: b.formed
    fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ b.Gave l v j).map (v, ·, i) ++ b.fresh
    left := ((others S i).filter fun j => (v, i, j) ∈ b.fresh).map (fun j => (v, i, j, mark g K l i j v)) ++ b.left }
theorem marks_shown : (marks b g K i l v S x).shown = b.shown := by unfold marks; split_ifs <;> rfl
theorem acts_marking (shown : ∀ i j, i ∈ G.corrupt ∨ j ∈ G.corrupt → b.key i j = K.1 (pairOf i j)) (last σ) :
    acts g (marking i l v S last x) b σ = .pure ((((others S i).map fun j => mark g K l i j v,
      if last then (others S i).map fun j => if (v, j, i) ∈ (marks b g K i l v S x).fresh then g (.inl (.markHash v j i))
        else base g (.markHash v j i (mark g K l j i v)) else []), marks b g K i l v S x), σ) := by
  have tail (give : List Mark) (c : Books D) (e : c.shown = b.shown) : acts g (do
      let b ← get
      let hashes ← if last then (others S i).mapM fun j => (if (v, j, i) ∈ b.fresh then cell (.markHash v j i) else do
        cell (.base (.markHash v j i (← b.mark l j i v))) : Calls G _) else pure []
      pure (give, hashes) : Act D _) c σ = .pure (((give, if last then (others S i).map fun j => if (v, j, i) ∈ c.fresh then g (.inl (.markHash v j i))
        else base g (.markHash v j i (mark g K l j i v)) else []), c), σ) := by
    refine (acts_then _ (acts_get ..)).trans ?_
    cases last
    · exact (acts_then _ (acts_pure ..)).trans (acts_pure ..)
    · refine (acts_then _ (acts_mapM _ _ fun j _ => ?_)).trans (acts_pure ..)
      split_ifs
      · exact rights_cell ..
      · exact (rights_then _ (rights_mark (K := K) (fun i j u => by rw [Books.key, e]; exact shown i j u) ..)).trans (rights_cell ..)
  have zip (f : Party G → Mark) (o : List (Party G)) : ((o.zip (o.map f)).filter fun y => (v, i, y.1) ∈ b.fresh).map (fun y => (v, i, y.1, y.2)) =
      (o.filter fun j => (v, i, j) ∈ b.fresh).map fun j => (v, i, j, f j) := by
    induction o with
    | nil => rfl
    | cons a o ih => by_cases c : (v, i, a) ∈ b.fresh <;> simp_all [List.filter_cons]
  unfold marking
  refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_mapM _ _ fun j _ => rights_mark shown l i j v σ)).trans ?_)
  by_cases c : b.Gave l v i
  · rw [if_neg (not_not.2 c), show marks b g K i l v S x = b from if_pos c]; exact tail _ _ rfl
  · rw [if_pos c, show marks b g K i l v S x = _ from if_neg c]
    refine (acts_then _ (acts_set ..)).trans ?_
    rw [zip]; exact tail _ _ rfl

theorem gave_cons {C : Type} {L : List ((Label × Dig × Party G) × C)} {y : C} {k k'} : (((k, y) :: L).lookup k').isSome ↔ k' = k ∨ (L.lookup k').isSome := by
  by_cases c : k' = k
  · simp [c]
  · rw [lookup_ne c]; simp [c]
theorem marks_gave {l' v' j} : (marks b g K i l v S x).Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ b.Gave l' v' j := by
  unfold marks; split_ifs with c
  · exact ⟨.inr, fun u => u.elim (fun e => by cases e; exact c) id⟩
  · exact gave_cons
theorem closed_gave {s : Mid G} {l' v' j} : (s.closed g true i l v S m).Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ s.Gave l' v' j := by
  unfold Mid.closed; split_ifs with c
  · exact ⟨.inr, fun u => u.elim (fun e => by cases e; exact c) id⟩
  · exact gave_cons
theorem closed_formed {s : Mid G} {k} (h : k ≠ (l, v, i) ∨ s.Gave l v i) : (s.closed g true i l v S m).formed.lookup k = s.formed.lookup k := by
  unfold Mid.closed; split_ifs with c
  · rfl
  · exact lookup_ne (h.resolve_right c)
theorem closed_held {s : Mid G} {k} (h : k ≠ (l, v, i) ∨ s.Gave l v i) : (s.closed g true i l v S m).held.lookup k = s.held.lookup k := by
  unfold Mid.closed; split_ifs with c
  · rfl
  · dsimp only; split_ifs
    exacts [lookup_ne (h.resolve_right c), rfl]
theorem marks_formed {k} (h : k ≠ (l, v, i) ∨ b.Gave l v i) : (marks b g K i l v S x).formed.lookup k = b.formed.lookup k := by
  unfold marks; split_ifs with c
  · rfl
  · exact lookup_ne (h.resolve_right c)
theorem marks_new (c : ¬ b.Gave l v i) : (marks b g K i l v S x).formed.lookup (l, v, i) = some x := by rw [marks, if_neg c]; exact lookup_at
/-- The first seal of i on v holds m, unless all others have sent. -/
theorem closed_new (h : w.Seals) (c : ¬ w.s.Gave l v i) : let s := w.s.closed w.g true i l v S m
    s.formed.lookup (l, v, i) = some S ∧ (¬ w.s.Whole l v (S.erase i) ∧ s.held.lookup (l, v, i) =
      some (sum w.g w.K l v S i, shifted (w.g (.inl (.cover l v i))) (List.replicate 48 0 ++ m)) ∨ w.s.Whole l v (S.erase i) ∧ s.held.lookup (l, v, i) = none) := by
  have old : w.s.held.lookup (l, v, i) = none := Option.not_isSome_iff_eq_none.1 fun u => c (h.held _ _ _ u)
  have new : ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ w.s.Gave l v j).map (v, ·, i) ≠ [] ↔ ¬ w.s.Whole l v (S.erase i) := by
    simp only [ne_eq, List.map_eq_nil_iff, List.filter_eq_nil_iff, mem_others, Mid.Whole, mem_sdiff, mem_erase, decide_eq_true_eq, not_and, not_not]
    exact not_congr ⟨fun u j a => u j ⟨a.1.2, a.1.1⟩ a.2, fun u j a b => u j ⟨⟨a.2, a.1⟩, b⟩⟩
  simp only [Mid.closed, if_neg c]
  refine ⟨lookup_at, ?_⟩
  by_cases o : w.s.Whole l v (S.erase i)
  · exact .inr ⟨o, by rw [if_neg fun u => new.1 u.2 o]; exact old⟩
  · refine .inl ⟨o, ?_⟩
    rw [if_pos ⟨trivial, new.2 o⟩]
    simp only [mark_at]; exact lookup_at
/-- The seals after party i has sent on v, for any state that holds these tables, with the streams set as the last premise says. -/
theorem Both.Seals.marked (h : w.Seals) (ag : w.s.Agrees l v S) (mi : i ∈ S) (eg : w'.g = w.g) (ek : w'.K = w.K)
    (e₁ : w'.s.formed = (w.s.closed w.g true i l v S m).formed) (e₂ : w'.s.fresh = (w.s.closed w.g true i l v S m).fresh)
    (e₃ : w'.s.held = (w.s.closed w.g true i l v S m).held) (e₄ : ∀ k, (w'.B.formed.lookup k).isSome ↔ ((marks w.B w.g w.K i l v S x).formed.lookup k).isSome)
    (e₅ : w'.B.fresh = (marks w.B w.g w.K i l v S x).fresh) (e₆ : w'.B.left = (marks w.B w.g w.K i l v S x).left)
    (pads : ∀ l y v i P, w'.B.pads.lookup (l, y, v, i) = some P ↔
      ∃ S, w'.s.formed.lookup (l, v, i) = some S ∧ w'.s.held.lookup (l, v, i) = some (y, P) ∧ w'.s.Whole l v S) : w'.Seals := by
  have gv (l' v' j) : w'.s.Gave l' v' j ↔ (l', v', j) = (l, v, i) ∨ w.s.Gave l' v' j := by rw [Mid.Gave, e₁]; exact closed_gave
  have lab {l' j} (u : w.s.Gave l' v j) : l' = l := by
    obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 u; exact (ag _ (lookup_mem e) rfl).1
  by_cases c : w.s.Gave l v i
  · have c' := (h.gave ..).1 c
    rw [show w.s.closed w.g true i l v S m = w.s from if_pos c] at e₁ e₂ e₃
    rw [show marks w.B w.g w.K i l v S x = w.B from if_pos c'] at e₄ e₅ e₆
    have gv' (l' v' j) : w'.s.Gave l' v' j ↔ w.s.Gave l' v' j := by rw [Mid.Gave, e₁]; rfl
    exact ⟨fun l' v' j => (gv' ..).trans ((h.gave ..).trans (e₄ _).symm), by rw [e₂, e₅, h.fresh], fun v' j k y => by
        simp only [e₆, e₂, gv', eg, ek]; exact h.left .., pads, fun l' v' j u => (gv' ..).2 (h.held _ _ _ (e₃ ▸ u)), e₁ ▸ h.formed, e₁ ▸ h.inside,
      fun v' j k u => by simp only [gv']; exact h.born _ _ _ (e₂ ▸ u)⟩
  have c' : ¬ w.B.Gave l v i := fun u => c ((h.gave ..).2 u)
  have f₂ : w'.s.fresh = ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ w.s.Gave l v j).map (v, ·, i) ++ w.s.fresh := by rw [e₂, Mid.closed, if_neg c]
  have f₁ : w'.s.formed = ((l, v, i), S) :: w.s.formed := by rw [e₁, Mid.closed, if_neg c]
  refine ⟨fun l' v' j => (gv ..).trans ((or_congr_right (h.gave ..)).trans (marks_gave.symm.trans (e₄ _).symm)), ?_, fun v' j k y => ?_, pads,
    fun l' v' j u => (gv ..).2 ?_, fun y my => ?_, fun y my => ?_, fun v' j k u => ?_⟩
  · rw [f₂, e₅, marks, if_neg c', h.fresh]; simp only [h.gave]
  · rw [e₆, marks, if_neg c', f₂, eg, ek]
    simp only [List.mem_append, List.mem_map, List.mem_filter, mem_others, decide_eq_true_eq, h.left, gv, ← h.fresh, Prod.mk.injEq]
    constructor
    · rintro (⟨k', ⟨-, u⟩, rfl, rfl, rfl, rfl⟩ | ⟨u, l', u', rfl⟩)
      exacts [⟨.inr u, l, .inl ⟨rfl, rfl, rfl⟩, rfl⟩, ⟨.inr u, l', .inr u', rfl⟩]
    · rintro ⟨u | u, l', (⟨rfl, rfl, rfl⟩ | u'), rfl⟩
      · obtain ⟨j', ⟨⟨-, n⟩, -⟩, -, rfl, -⟩ := u; exact (n rfl).elim
      · obtain ⟨j', ⟨-, -, n⟩, rfl, rfl, rfl⟩ := u; exact (n (lab u' ▸ u')).elim
      · obtain ⟨n, l₁, u₁⟩ := h.born _ _ _ u
        obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 u₁
        exact .inl ⟨k, ⟨⟨(ag _ (lookup_mem e) rfl).2 ▸ h.inside _ (lookup_mem e), n.symm⟩, u⟩, rfl, rfl, rfl, rfl⟩
      · exact .inr ⟨u, l', u', rfl⟩
  · by_cases e : (l', v', j) = (l, v, i)
    exacts [.inl e, .inr (h.held _ _ _ (by rwa [e₃, closed_held (.inl e)] at u))]
  · rw [f₁] at my ⊢
    rcases List.mem_cons.1 my with rfl | my
    · exact lookup_at
    · rw [lookup_ne fun e => c (by rw [Mid.Gave, ← e, h.formed y my]; rfl)]; exact h.formed y my
  · rw [f₁] at my
    rcases List.mem_cons.1 my with rfl | my
    exacts [mi, h.inside y my]
  · rw [f₂] at u
    rcases List.mem_append.1 u with u | u
    · obtain ⟨j', u', e⟩ := List.mem_map.1 u
      cases e
      exact ⟨(mem_others.1 (List.mem_filter.1 u').1).2, l, (gv ..).2 (.inl rfl)⟩
    · exact (h.born _ _ _ u).imp_right fun ⟨l', u⟩ => ⟨l', (gv ..).2 (.inr u)⟩
theorem closed_whole {s : Mid G} {l' v' S'} (n : (l', v') ≠ (l, v) ∨ s.Gave l v i) : (s.closed g true i l v S m).Whole l' v' S' ↔ s.Whole l' v' S' :=
  forall₂_congr fun j _ => closed_gave.trans ⟨fun u => u.elim (fun e => by cases e; exact n.resolve_left (not_not.2 rfl)) id, .inr⟩
/-- The old streams stay right, but on a hash that has just become whole. -/
theorem pads_kept (h : w.Seals) (ag : w.s.Agrees l v S) {l' y v' j P} (n : (l', v') ≠ (l, v) ∨ w.s.Gave l v i ∨ ¬ (w.s.closed w.g true i l v S m).Whole l v S) :
    let s := w.s.closed w.g true i l v S m
    w.B.pads.lookup (l', y, v', j) = some P ↔ ∃ S', s.formed.lookup (l', v', j) = some S' ∧ s.held.lookup (l', v', j) = some (y, P) ∧ s.Whole l' v' S' := by
  intro s
  by_cases c : (l', v') ≠ (l, v) ∨ w.s.Gave l v i
  · have k : (l', v', j) ≠ (l, v, i) ∨ w.s.Gave l v i := c.imp_left fun u e => u (by cases e; rfl)
    simp only [s, closed_formed k, closed_held k, closed_whole c]; exact h.pads ..
  obtain ⟨e, c'⟩ := not_or.1 c
  cases not_not.1 e
  replace c := c'
  have no := (n.resolve_left (not_not.2 rfl)).resolve_left c
  refine ⟨fun u => ?_, fun ⟨S', u₁, _, u₃⟩ => (no ?_).elim⟩
  · obtain ⟨S', u₁, -, u₃⟩ := (h.pads ..).1 u
    cases (ag _ (lookup_mem u₁) rfl).2
    exact (no fun k mk => closed_gave.2 (.inr (u₃ k mk))).elim
  · by_cases e : j = i
    · subst e; cases ((closed_new h c).1.symm.trans u₁); exact u₃
    · rw [closed_formed (.inl fun u => e (by cases u; rfl))] at u₁
      cases (ag _ (lookup_mem u₁) rfl).2; exact u₃
/-- On a hash that has just become whole no stream was set, the last sender holds none, and each other honest party holds one. -/
theorem pads_whole (h : w.Seals) (ag : w.s.Agrees l v S) (mi : i ∈ S) (hi : i ∉ G.corrupt) (c : ¬ w.s.Gave l v i)
    (o : (w.s.closed w.g true i l v S m).Whole l v S) {y j P} : let s := w.s.closed w.g true i l v S m
    w.B.pads.lookup (l, y, v, j) = none ∧ s.held.lookup (l, v, i) = none ∧
    ((∃ S', s.formed.lookup (l, v, j) = some S' ∧ s.held.lookup (l, v, j) = some (y, P) ∧ s.Whole l v S') ↔ j ≠ i ∧ w.s.held.lookup (l, v, j) = some (y, P)) := by
  intro s
  have mine : s.held.lookup (l, v, i) = none := ((closed_new (m := m) (S := S) h c).2.resolve_left fun u => u.1 fun k mk =>
    (closed_gave.1 (o k (by simp only [mem_sdiff, mem_erase] at mk ⊢; exact ⟨mk.1.2, mk.2⟩))).resolve_left fun e => by
      cases e; simp at mk).2
  refine ⟨Option.eq_none_iff_forall_ne_some.2 fun P u => ?_, mine, fun ⟨S', _, u, _⟩ => ?_, fun ⟨n, u⟩ => ?_⟩
  · obtain ⟨S', u₁, -, u₃⟩ := (h.pads ..).1 u
    cases (ag _ (lookup_mem u₁) rfl).2
    exact c (u₃ i (mem_sdiff.2 ⟨mi, hi⟩))
  · have n : j ≠ i := fun e => by subst e; cases mine.symm.trans u
    exact ⟨n, by rwa [closed_held (.inl fun e => n (by cases e; rfl))] at u⟩
  · have k : (l, v, j) ≠ (l, v, i) ∨ w.s.Gave l v i := .inl fun e => n (by cases e; rfl)
    obtain ⟨S', e⟩ := Option.isSome_iff_exists.1 (h.held l v j (by rw [u]; rfl))
    cases (ag _ (lookup_mem e) rfl).2
    exact ⟨_, (closed_formed k).trans e, (closed_held k).trans u, o⟩
/-- The tags and hashes that the service sends are those of the books. -/
theorem sealed_eq (h : w.Seals) (last m') : (w.s.closed w.g true i l v S m).sealedAt w.g true i l v S last m' =
    ((others S i).map fun j => mark w.g w.K l i j v,
      if last then (others S i).map fun j => if (v, j, i) ∈ (marks w.B w.g w.K i l v S x).fresh then w.g (.inl (.markHash v j i))
        else base w.g (.markHash v j i (mark w.g w.K l j i v)) else [],
      under (((w.s.closed w.g true i l v S m).held.lookup (l, v, i)).elim (base w.g (.cover l (sum w.g w.K l v S i) v i)) (·.2)) (List.replicate 48 0 ++ m')) := by
  have : (w.s.closed w.g true i l v S m).fresh = (marks w.B w.g w.K i l v S x).fresh := by
    unfold Mid.closed marks; simp only [h.gave]; split_ifs
    exacts [h.fresh, congrArg _ h.fresh, congrArg _ h.fresh]
  have mk (a c) : (w.s.closed w.g true i l v S m).markAt w.g l a c v = mark w.g w.K l a c v := by rw [mark_at, closed_keys]
  have mk' : (fun j => (w.s.closed w.g true i l v S m).markAt w.g l j i v) = fun j => mark w.g w.K l j i v := funext fun j => mk j i
  unfold Mid.sealedAt
  rw [mk', this]
  refine Prod.ext (List.map_congr_left fun j _ => mk i j) (Prod.ext ?_ rfl)
  cases last
  · rfl
  · exact List.map_congr_left fun j _ => by rw [mk]; simp only [true_and]
end MoulinMajority.Sealed.OnBytes.Core
