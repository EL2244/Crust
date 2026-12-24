import Refine.Yedoma.Statement.Apart
import Refine.Yedoma.Proof.Party
import Refine.Yedoma.Proof.Batch.SafeMade
/-! # The low part of an attempt keeps the index of the attempt -/
namespace Refine.Yedoma.PartyProof
open Aeneas Aeneas.Std Rust yedoma Classical
local notation "tally" => Proof.Batch.tally
variable {β γ σ : Type}

/-! ## Lots of low parts follow each other -/

/-- The lots of low parts start at n and leave no gap. -/
def Follow : ℕ → List Lot → Prop
  | _, [] => True
  | n, z :: l => if z.kind = .Low then n = z.first ∧ Follow (n + z.count) l else Follow n l
theorem tally_cons (z : Lot) (l : List Lot) : tally 2 (z :: l) = (if z.kind = .Low then z.count else 0) + tally 2 l := by
  cases h : z.kind <;> simp [Proof.Batch.tally, side, h]
theorem follow_bare : ∀ {n} {l : List Lot}, Follow n (l.map Lot.bare) → Follow n l
  | _, [], _ => trivial
  | n, z :: l, h => by
    simp only [List.map_cons, Follow, show z.bare.kind = z.kind from rfl] at h ⊢
    split_ifs at h ⊢
    exacts [⟨h.1, follow_bare h.2⟩, follow_bare h]
theorem follow_lotsIn (p : Profile) (o : Order) (s : ℕ) : Follow (share p o.attempts.length s).1 (lotsIn p o s).1 := by
  simp only [lotsIn, List.foldl_cons, List.foldl_nil]
  split_ifs <;> simp [Follow]
/-- The slots in use start where the earlier ones end. -/
def Steps (p : Profile) (o : Order) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, s :: l => n = (share p o.attempts.length s).1 ∧ Steps p o (n + (share p o.attempts.length s).2) l
theorem steps_range (p : Profile) (o : Order) : ∀ k s, Steps p o (share p o.attempts.length s).1
    ((List.range' s k).filter fun s => (lotsIn p o s).1 ≠ [])
  | 0, _ => trivial
  | k + 1, s => by
    have next : (share p o.attempts.length s).1 + (share p o.attempts.length s).2 = (share p o.attempts.length (s + 1)).1 := by
      simp only [share, Nat.mul_succ]; omega
    rw [List.range'_succ, List.filter_cons]
    split
    · exact ⟨rfl, next ▸ steps_range p o k (s + 1)⟩
    · next h =>
      have zero := Proof.Batch.tally_lotsIn p o s 2 (by decide)
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_not] at h
      rw [h] at zero
      have : (share p o.attempts.length s).2 = 0 := zero.symm
      exact (by omega : (share p o.attempts.length (s + 1)).1 = (share p o.attempts.length s).1) ▸ steps_range p o k (s + 1)
theorem mapM_pairs {g : γ → Does σ β} {p : γ → β → Prop} (h : ∀ c s b t, g c s = some (b, t) → p c b) :
    ∀ {l : List γ} {s m t}, l.mapM g s = some (m, t) → List.Forall₂ p l m
  | [], _, _, _, e => by cases e; exact .nil
  | c :: l, s, m, t, e => by
    obtain ⟨b, s1, e1, m', s2, e2, e3⟩ := run_mapM_cons.1 e
    cases e3
    exact .cons (h _ _ _ _ e1) (mapM_pairs h e2)
/-- The low part at each place has the index of this place. -/
def Placed (o : Order) (l : List (Option Low)) : Prop := ∀ j x, l[j]? = some (some x) → x.origin.index = o.index .Low j

variable [X : Engine] {b : Mind}
theorem lows_placed {s l z good hot zeta r m t} {out : List (Option Low)} (e : b.lows s l z good hot zeta r = some (m, t))
    (first : out.length = z.first) (P : Placed b.o out) : m.length = z.count ∧ Placed b.o (out ++ m) := by
  have all := mapM_pairs (p := fun a (y : Option Low) => ∀ x, y = some x → x.origin.index = b.o.index .Low (z.first + a))
    (fun a s y t e => ?_) e
  · have len : m.length = z.count := by simpa using all.length_eq.symm
    refine ⟨len, fun j x hj => ?_⟩
    rcases Nat.lt_or_ge j out.length with lt | ge
    · exact P j x (List.getElem?_append_left lt ▸ hj)
    · rw [List.getElem?_append_right ge] at hj
      obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 hj
      have := all.get (i := j - out.length) (by simpa [len] using lt) lt x ex
      rw [this]
      simp only [List.get_eq_getElem, List.getElem_range]
      congr 1
      omega
  simp only [run_bind] at e
  obtain ⟨ok, _, -, e⟩ := e
  split at e
  · simp only [run_bind] at e
    obtain ⟨y, _, ey, e⟩ := e
    generalize Slot.rounding _ = r at e
    cases r with
    | none => cases e; nofun
    | some r =>
      simp only [Option.mapM, run_bind, run_map] at e
      obtain ⟨_, _, ⟨_, _, -, _, _, -, e⟩, e'⟩ := e
      cases e; cases e'
      rintro _ ⟨⟩
      simp only [Mind.origin, run_bind] at ey
      obtain ⟨_, _, -, _, _, -, ey⟩ := ey
      cases ey; rfl
  · cases e; nofun
theorem made_placed {g s out t n U c} (S : b.layout.Stands n U c) (e : b.made g s = some (out, t)) : Placed b.o out.attempts := by
  simp only [Mind.made, run_bind] at e
  obtain ⟨_, _, -, _, _, -, good, _, -, gates, _, -, hot, s', -, e⟩ := e
  obtain ⟨hsl, counts, H, -⟩ := S.slots
  have steps := steps_range b.layout.profile b.layout.order b.layout.profile.slots 0
  rw [← List.range_eq_range', ← hsl, show (share b.layout.profile b.layout.order.attempts.length 0).1 = 0 by simp [share]] at steps
  have start : Placed b.o (⟨g, [], [], [], gates⟩ : Outputs).attempts := fun _ _ h => by simp at h
  change Steps _ _ (⟨g, [], [], [], gates⟩ : Outputs).attempts.length _ at steps
  generalize (⟨g, [], [], [], gates⟩ : Outputs) = a at e start steps
  generalize b.layout.slots = sl at e H steps
  induction sl generalizing a s' with
  | nil => cases e; exact start
  | cons y sl ih =>
    obtain ⟨k, l⟩ := y
    rw [List.foldlM_cons, run_bind] at e
    obtain ⟨a', s'', one, e⟩ := e
    simp only [run_bind] at one
    obtain ⟨zeta, u, -, one⟩ := one
    have bare := (H _ List.mem_cons_self).lots.1
    have count : tally 2 l.lots = (share b.layout.profile b.layout.order.attempts.length k).2 := by
      refine Eq.trans ?_ (Proof.Batch.tally_lotsIn _ _ k 2 (by decide))
      simp only [← bare, Proof.Batch.tally, List.map_map]; rfl
    have follow : Follow a.attempts.length l.lots := follow_bare (steps.1 ▸ bare ▸ follow_lotsIn ..)
    suffices r : Placed b.o a'.attempts ∧ a'.attempts.length = a.attempts.length + tally 2 l.lots from
      ih _ _ r.1 e (fun y hy => H y (List.mem_cons_of_mem _ hy)) (r.2 ▸ count ▸ steps.2)
    clear ih e steps count bare H
    generalize l.lots = lots at one follow
    induction lots generalizing a u with
    | nil => cases one; exact ⟨start, rfl⟩
    | cons z lots ih =>
      rw [List.foldlM_cons, run_bind] at one
      obtain ⟨a₁, u₁, step, one⟩ := one
      rw [tally_cons]
      unfold Follow at follow
      cases hz : z.kind <;> simp only [hz, run_bind] at step follow <;> obtain ⟨m, _, em, step⟩ := step <;> cases step
      · obtain ⟨len, placed⟩ := lows_placed em follow.1 start
        have := ih _ placed _ one (by simpa [len] using follow.2)
        exact ⟨this.1, by simp [this.2, len, Nat.add_assoc]⟩
      · simpa using ih _ (by exact start) _ one (by simpa using follow)
      · simpa using ih _ (by exact start) _ one (by simpa using follow)

/-! ## The invariant -/

omit X in
/-- Each attempt has the index of its low part. -/
def Indexed (P : Pool) : Prop := ∀ a ∈ P.attempts, a.low.origin.index = a.name.index
omit X in
theorem Indexed.sub {P Q : Pool} (I : Indexed P) (s : Sub P Q) : Indexed Q := fun a h => I a (s.1 a h)
omit X in
theorem Indexed.pass {P : Pool} (I : Indexed P) {o made} (placed : Placed o made.attempts) : Indexed (P.pass o made) := by
  unfold Pool.pass
  dsimp only
  have hl : ∀ x ∈ (made.attempts.zip o.attempts).zipIdx.reverse, made.attempts[x.2]? = some x.1.1 := fun x hx =>
    (List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 (List.mem_reverse.1 hx))).1
  generalize (made.attempts.zip o.attempts).zipIdx.reverse = l at hl
  have key : ∀ Q : Pool, Indexed Q → Indexed (l.foldl (fun (Q : Pool) x => Q.bind ⟨made.digest, o.index .Low x.2⟩
      (o.nameOf made.digest (x.1.2.1, .Kept)) (o.nameOf made.digest (x.1.2.2, .Fresh)) x.1.1) Q) := by
    induction l with
    | nil => exact fun _ => id
    | cons x l ih =>
      refine fun Q J => ih (fun y hy => hl y (by simp [hy])) _ fun a h => ?_
      unfold Pool.bind at h
      dsimp only at h
      split at h
      · next e _ _ =>
        rcases List.mem_append.1 h with h | h
        · exact J a h
        · obtain rfl := List.mem_singleton.1 h
          exact placed _ _ (e ▸ hl x (by simp))
      · exact J a h
  exact key _ I
variable {E : Sight} {h : Holder}
theorem Indexed.close (I : Indexed h.pool) : Indexed h.close.pool := I.sub (sub_closeRun _)
theorem Indexed.mend (I : Indexed h.pool) : Indexed h.mend.pool := by
  unfold Holder.mend
  split
  exacts [I.close, I]
theorem send_indexed {f a} (I : Indexed h.pool) (e : h.send f = some a) : Indexed a.2.pool := by
  unfold Holder.send at e
  dsimp only at e
  have s1 := sub_spend h.pool (h.pool.places f.request.attempts) f.script.spend
  split at e
  · cases e; exact I.sub s1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨⟨P, r⟩, gave, ⟨o, r'⟩, -, e⟩ := e
  have J : Indexed P := by
    simp only [Holder.give, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at gave
    obtain ⟨g, -, _, -, _, -, _, -, rfl, -⟩ := gave
    split
    · cases g
      exacts [I.sub s1, I.sub (s1.trans (sub_spendGate ..))]
    · exact I.sub s1
  cases o <;> cases e
  · exact J
  · split
    exacts [J.sub (sub_closeRun _), J]
theorem sign_indexed {c m a} (I : Indexed h.pool) (e : h.sign c m = some a) : Indexed a.2.pool := by
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  suffices R : Indexed x.2.pool by
    dsimp only
    split
    exacts [R, R.close]
  split at ex
  · cases ex; exact I
  · unfold Holder.reply at ex
    split at ex
    · cases ex; exact I
    dsimp only at ex
    split at ex
    · cases ex; exact I
    split at ex <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ex
    · obtain ⟨_, -, ex⟩ := ex
      split at ex
      · cases ex; exact I
      split at ex
      · cases ex; exact I
      exact send_indexed (by exact I) ex
    · obtain ⟨_ | g, -, ex⟩ := ex
      · cases ex; exact I
      · exact send_indexed (by exact I) ex
  · cases ex; exact I.close
  · have J := I.close
    generalize h.close = h at ex J
    unfold Holder.start at ex
    split at ex
    · cases ex; exact J
    next r places locks _ =>
    split at ex
    · cases ex; exact J
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ex
    obtain ⟨_ | f, -, ex⟩ := ex
    · cases ex; exact J
    have K : Indexed (h.pool.claim places locks) := fun x hx => by
      obtain ⟨k, y, hy, rfl⟩ := Proof.claim_attempts.1 hx
      have := J y (List.mem_of_getElem? hy)
      split <;> exact this
    dsimp only at ex
    split at ex
    · cases (given_some.1 ex).2; exact K
    · exact send_indexed (by exact K) ex
theorem move_indexed {x : Ask} {a} (G : h.Good E) (I : Indexed h.pool) (e : x.move h = some a) : Indexed a.2.pool := by
  cases x with
  | salt fresh dropped =>
    cases e
    unfold Holder.draw
    split
    · exact I
    split
    · exact I
    have D := Indexed.mend (h := { h with pool := h.pool.dropAll (bytes dropped.val) }) (I.sub (sub_dropAll ..))
    dsimp only
    split <;> exact D
  | admits l => cases e; exact I
  | join b =>
    simp only [Ask.move, Holder.join] at e
    split at e
    · split at e
      · cases e; exact I
      next q o places _ =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | ⟨batch, out⟩, -, e⟩ := e
      · cases e; exact I
      cases (given_some.1 e).2
      exact Indexed.mend (h := { h with salt := none, pool := h.pool.lock places }) (I.sub (sub_lock ..))
    · cases e; exact I
  | step b =>
    simp only [Ask.move, Holder.step] at e
    split at e
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨out, b'⟩, -, e⟩ := e
      cases e
      dsimp only
      split <;> exact I
    · cases e; exact I
  | verdict b =>
    simp only [Ask.move, Holder.verdict] at e
    split at e
    · next b o w =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_ | made, fin, e⟩ := e
      · cases e; exact I
      dsimp only at e
      split at e
      · cases e; exact I
      cases (given_some.1 e).2
      obtain ⟨-, -, b', hb, x, U, c, -, S, -, eo, -⟩ := G.work _ w
      cases hb
      simp only [Batch.finish, Option.bind_eq_bind, Option.bind_eq_some_iff] at fin
      obtain ⟨⟨_ | g, r⟩, -, fin⟩ := fin
      · cases fin
      obtain ⟨y, ey, fin⟩ := Option.map_eq_some_iff.1 fin
      cases fin
      have eo : b.mind.o = o := eo
      exact I.pass (eo ▸ made_placed S ey)
    · cases e; exact I
  | sign c m => exact sign_indexed I e
  | abandon => cases e; exact I
  | withdraw => cases e; exact I.sub (sub_closeRun _)
  | discard => cases e; nofun

omit X in
theorem apart (R : PartyReturns) : StreamsApart := fun E W c h reached => by
  have both : h.Good E ∧ Indexed h.pool := by
    induction reached with
    | new hx fit e e' =>
      refine ⟨(R E W).1 _ _ hx.2.2 fit _ (by rw [e']; rfl), ?_⟩
      unfold Holder.new at e'
      split at e' <;> cases e'
      nofun
    | call _ fair e e' ih =>
      obtain ⟨a, ha, G⟩ := ((R E W).2 _ ih.1).2 _ fair
      cases (Option.mem_def.1 ha).symm.trans e'
      exact ⟨G, move_indexed ih.1 ih.2 e'⟩
  obtain ⟨G, I⟩ := both
  refine ⟨fun i x y hx hy => ?_, fun x hx x' hx' e => ?_⟩
  · simp only [Pool.facts, hx, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hy
    obtain ⟨_, -, _, -, rfl⟩ := hy
    rw [Pool.Attempt.label, ← I x (List.mem_of_getElem? hx)]
    rfl
  have small (y) (hy : y ∈ h.pool.attempts) : y.name.index < 256 := I y hy ▸ (G.pool.1.attempts y hy).1.1.1
  obtain ⟨rid, index⟩ := List.append_inj e (by simp [bytes])
  have same : x.name.index = x'.name.index := by
    have := small x hx
    have := small x' hx'
    have := congrArg (fun l : Common.Bytes => (l.headD 0).val) index
    simp [le, List.range_succ] at this
    omega
  refine ⟨same, rid, fun batch => List.inj_on_of_nodup_map G.pool.1.names.2.2 hx hx' ?_⟩
  cases hn : x.name; cases hn' : x'.name
  simp_all
end Refine.Yedoma.PartyProof
