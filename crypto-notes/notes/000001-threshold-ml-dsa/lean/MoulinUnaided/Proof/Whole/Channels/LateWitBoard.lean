import MoulinUnaided.Proof.EngineWitness.EnterRound
import MoulinUnaided.Proof.Whole.Channels.LateWitDig
import MoulinUnaided.Proof.Whole.Channels.LateWitRun
open Common MoulinUnaided.Box MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Engine.Witness.Enter (Stop landed tagged sentOf mem_tagged replied)
open MoulinUnaided.Whole.DigestLayer (Book Hold Started)

section
variable {E : Engine.Setup} {w : World E} {e e' : Echo} {d d' : Digest E} {j : Engine.Party E} {σ : Engine.Points E}
def At (w : World E) (e : Echo) (d : Digest E) (j : Engine.Party E) (σ : Engine.Points E) : Prop :=
  ∃ τ, w.tag e d j = some τ ∧ w.nearTag e d j = some τ ∧ τ.dealing = σ ∧ τ.echo = e ∧ τ.dg = d
theorem At.other (h : At w e d j σ) {a : Engine.Run E} {r} (ne : j ≠ a.party ∨ d.near ≠ a.dg.near) (runs) :
    At { w with runs := runs, tags := Enter.tagged a r ++ w.tags } e d j σ := by
  have h1 : (Enter.tagged a r).find? (fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near) = none :=
    List.find?_eq_none.2 fun τ hτ => by
      rw [decide_eq_true_eq, (mem_tagged hτ).1, (mem_tagged hτ).2]
      exact fun ⟨e1, _, e2⟩ => ne.elim (· e1.symm) (· e2.symm)
  have h2 : (Enter.tagged a r).find? (fun τ => τ.party = j ∧ τ.echo = e ∧ τ.dg.held j = d.held j) = none :=
    List.find?_eq_none.2 fun τ hτ => by
      rw [decide_eq_true_eq, (mem_tagged hτ).1, (mem_tagged hτ).2]
      exact fun ⟨e1, _, e2⟩ => ne.elim (· e1.symm) (· (Digest.near_of_held e2).symm)
  obtain ⟨τ, a1, a2, a3⟩ := h
  exact ⟨τ, by simpa only [World.tag, List.find?_append, h2, Option.none_or] using a1,
    by simpa only [World.nearTag, List.find?_append, h1, Option.none_or] using a2, a3⟩
theorem at_head {τ : Engine.Tag E} {l} (h : w.tags = τ :: l) : At w τ.echo τ.dg τ.party τ.dealing :=
  ⟨τ, by rw [World.tag, h]; exact List.find?_cons_of_pos (decide_eq_true ⟨rfl, rfl, rfl⟩),
    by rw [World.nearTag, h]; exact List.find?_cons_of_pos (decide_eq_true ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl⟩
theorem fix_tag (v) : (w.fix e' d' v).tag e d j = (w.tag e d j).map fun τ => if τ.echo = e' ∧ τ.dg = d' then { τ with coin := v.1 } else τ := by
  simp only [World.tag, World.fix, List.find?_map]
  congr 2; funext τ; dsimp only [Function.comp]; split <;> rfl
theorem At.fix (h : At w e d j σ) (v) : At (w.fix e' d' v) e d j σ := by
  obtain ⟨τ, a1, a2, a3⟩ := h
  refine ⟨_, (fix_tag v).trans (congrArg _ a1), ?_, by dsimp only; split <;> exact a3⟩
  simp only [World.nearTag, World.fix, List.find?_map] at a2 ⊢
  rw [show (_ ∘ _ : Engine.Tag E → Bool) = fun τ => decide (τ.party = j ∧ τ.echo = e ∧ τ.dg.near = d.near) by
    funext τ; dsimp only [Function.comp]; split <;> rfl, a2]
  rfl
theorem At.coin {h} (a : At w e d h σ) (hh : (honest d.1.old).head? = some h) (v) : (w.fix e d v).coin e d = v.1 := by
  obtain ⟨τ, a1, -, -, a2⟩ := a
  simp [World.coin, hh, fix_tag, a1, a2]
end

class Pick where z : ℕ
instance (priority := low) : Pick := ⟨0⟩
abbrev picked [Pick] : Naming := (0, 0, Pick.z, 0)
variable {G : MoulinUnaided.Box.Setup} (k : Kit G) (ρ₀ : ℕ)
abbrev E (G : MoulinUnaided.Box.Setup) := eng G
abbrev task : Engine.Task (E G) := ⟨.make ρ₀⟩
abbrev seatsOf : List (MoulinUnaided.Box.Party G) := parties (task (G := G) ρ₀)
abbrev W (G : MoulinUnaided.Box.Setup) := MoulinUnaided.Whole.CheckLayer.bound (G := G) true idle
abbrev T (G : MoulinUnaided.Box.Setup) := chained (E G) (Item G) Long (Vec 5 Fq) Long
structure Board (k : Kit G) where
  (u : MoulinUnaided.Whole.Pairwise.Notes k.N (T G)) (b : MoulinUnaided.Whole.DigestLayer.Book (E G) (Item G)) (c : MoulinUnaided.Whole.LatticeCommit.Notes (E G)) (w : World (E G)) (v : Vault (E G) (T G))
variable [Pick]
def began (j : MoulinUnaided.Box.Party G) : Started (E G) := ⟨j, task ρ₀, MoulinUnaided.Whole.DigestLayer.named (stack k idle) (task ρ₀) picked, 0⟩
def rid : Sid := (MoulinUnaided.Whole.DigestLayer.named (stack k idle) (task ρ₀) picked, (seatsOf (G := G) ρ₀).map fun _ => 0)
def hold (cs : List (Common (E G))) : Hold (E G) (Item G) := ⟨true, (task ρ₀, cs), rid k ρ₀, []⟩
abbrev chain (cs : List (Common (E G))) := (hold k ρ₀ cs).chain k.A (stack k idle)
def op : List ℕ := MoulinUnaided.Whole.LatticeCommit.opening (0, 0)
abbrev Halt (G : MoulinUnaided.Box.Setup) := Stop (E G) (Option (Engine.Kept (E G)))
def waits (r : Halt G) : Option Echo := r.elim (fun _ => none) (·.1.echo)
def sends (p : ℕ) (r : Halt G) : Option Echo := if p = 21 then some .final else waits r
def opened (r : Halt G) : List ℕ := if (waits r).isSome then op else []
variable (K : ComKeys (E G)) (dr : MoulinUnaided.Whole.Pairwise.Drawn k.N) (sl : MoulinUnaided.Box.Party G → MoulinUnaided.Box.Party G → MoulinUnaided.Whole.Pairwise.Slot k.N)
def key (j i : MoulinUnaided.Box.Party G) : MoulinUnaided.Whole.Pairwise.Block :=
  MoulinUnaided.Whole.Pairwise.paired (T := T G) k.K (k.A.through k.f) dr (sl j i) (.inl (rid k ρ₀).1.roster) (dr.table (sl i j)).1
abbrev Others (j : MoulinUnaided.Box.Party G) := ((task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new).erase j
structure Told (cs : List (Common (E G))) (j : MoulinUnaided.Box.Party G) (r : Halt G) (y : Said k) : Prop where
  body : body y = (sentOf r).body
  aux : aux y = if cs = [] then listing (K j) 0 else opened r
  first : cs = [] → nonce y = 0 ∧ ∀ i ∈ Others ρ₀ j, y.elim [] (·.2.ct i) = (dr.table (sl j i)).1
  tags : ∀ e ∈ sends cs.length r, ∀ i ∈ Others ρ₀ j, (e = .final ∨ e = .one ∨ e = .four ∨ e = .two ∨ e = .three) →
    y.elim 0 (·.2.tags i) = k.A.through k.f (key k ρ₀ dr sl j i) (.echo ⟨.inl e, j, i, chain k ρ₀ cs, opened r⟩)
  seals : waits r = some .one → cs ≠ [] → ∀ i ∈ Others ρ₀ j,
    y.elim 0 (·.2.seals i) = (sentOf r).dealing (some i) + k.A.through k.f (key k ρ₀ dr sl j i) (.encryption (rid k ρ₀) j i)
variable (X : Board k)
structure Mark (cs : List (Common (E G))) (j : MoulinUnaided.Box.Party G) (r : Halt G) : Prop where
  tag : ∀ e ∈ sends cs.length r, At X.w e (task ρ₀, cs) j (sentOf r).dealing
  com : ∀ e ∈ waits r, X.c.sent.lookup (j, e, (task ρ₀, cs)) = some op
  book : ∀ e ∈ sends cs.length r, ⟨j, .inl e, hold k ρ₀ cs, opened r⟩ ∈ X.b.sent
structure Pos (cs : List (Common (E G))) (giv : Engine.Dealt) (j : MoulinUnaided.Box.Party G) (r : Halt G) (c : ℕ) : Prop where
  run : ∃ a, X.w.runs[c]? = some (landed a r) ∧ a.party = j ∧ a.dg = (task ρ₀, cs) ∧ a.rest = none ∧ a.given = giv
  rid : X.b.rid c = (if cs = [] then none else some (rid k ρ₀)) ∧ X.u.rid c = if cs = [] then none else some (rid k ρ₀)
  met : 2 ≤ cs.length → c ∈ X.b.met
  own : cs = [] → X.u.rings (.inl (Wit.rid k ρ₀), j) = none ∧ ∀ i ∈ Others ρ₀ j, X.u.own c i = some (.inl (sl j i))
  fresh : ∀ x ∈ X.c.sent, x.1.1 = j → x.1.2.2.2.length ≤ cs.length
structure Extra : Prop where
  high : ∀ c, (seatsOf (G := G) ρ₀).length ≤ c → X.b.rid c = none ∧ X.u.rid c = none
  rings : ∀ w j, w ≠ .inl (rid k ρ₀) → X.u.rings (w, j) = none
  ring : ∀ (c : ℕ) (j : MoulinUnaided.Box.Party G), (seatsOf ρ₀)[c]? = some j → X.u.rid c ≠ none → (X.u.rings (.inl (rid k ρ₀), j)).isSome
  used : ∀ j i, j ∉ (task (G := G) ρ₀).old ∨ i ∉ (task (G := G) ρ₀).old → X.u.used j i = 0
  made : X.c.made.length = (seatsOf (G := G) ρ₀).length
  sent : ∀ x ∈ X.c.sent, x.1.2.2.1 = task ρ₀
  kept : ∀ x ∈ X.c.kept, x.1.1 < (seatsOf (G := G) ρ₀).length
structure Glob (cs : List (Common (E G))) : Prop where
  len : X.w.runs.length = (seatsOf (G := G) ρ₀).length
  passed : X.w.passed = []
  kept : ∀ x ∈ X.c.kept, x.2 = (0, 0)
  made : ∀ c j, (seatsOf ρ₀)[c]? = some j → X.c.made.lookup c = some (listing (K j) 0)
  runs : X.b.runs = (seatsOf ρ₀).map (began k ρ₀)
  bare : X.b.gates = [] ∧ X.b.names = [] ∧ X.b.listed = []
  held : ∀ a ∈ X.b.held, ∃ ds, ds <:+ cs ∧ a = hold k ρ₀ ds
  sent : ∀ y ∈ X.b.sent, ∃ ds, ds <:+ cs ∧ y.hold = hold k ρ₀ ds
  out : X.u.out = [] ∧ X.v.lost = false
  keys : ∀ c j, (seatsOf ρ₀)[c]? = some j → X.u.rid c ≠ none → MoulinUnaided.Whole.Pairwise.Holds X.u X.v (rid k ρ₀) j (· ∈ Others ρ₀ j) (key k ρ₀ dr sl j)
  extra : Extra k ρ₀ X
variable {k ρ₀ K dr sl X} {X' : Board k} {cs ds : List (Common (E G))} {i j : MoulinUnaided.Box.Party G} {r : Halt G} {c c' : ℕ}
theorem Glob.more (h : Glob k ρ₀ K dr sl X cs) (b) : Glob k ρ₀ K dr sl X (b :: cs) :=
  { h with
    held := fun a ha => (h.held a ha).imp fun _ e => ⟨e.1.trans (List.suffix_cons _ _), e.2⟩
    sent := fun a ha => (h.sent a ha).imp fun _ e => ⟨e.1.trans (List.suffix_cons _ _), e.2⟩ }
variable (ρ₀) in
structure Frame (X X' : Board k) (c : ℕ) (j : MoulinUnaided.Box.Party G) (n : ℕ) : Prop where
  runs : ∀ c' ≠ c, X'.w.runs[c']? = X.w.runs[c']? ∧ X'.b.rid c' = X.b.rid c' ∧ X'.u.rid c' = X.u.rid c' ∧ X'.u.own c' = X.u.own c'
  met : X.b.met ⊆ X'.b.met
  rings : ∀ i ≠ j, X'.u.rings (.inl (rid k ρ₀), i) = X.u.rings (.inl (rid k ρ₀), i)
  tags : ∀ e ds i σ, i ≠ j ∨ ds.length ≠ n → At X.w e (task ρ₀, ds) i σ → At X'.w e (task ρ₀, ds) i σ
  com : X'.c.sent = X.c.sent ∨ ∃ e d, d.2.length = n ∧ X'.c.sent = ((j, e, d), op) :: X.c.sent
  book : X.b.sent ⊆ X'.b.sent
theorem Mark.keep (h : Mark k ρ₀ X ds i r) {n} (f : Frame ρ₀ X X' c j n) (ne : i ≠ j ∨ ds.length ≠ n) : Mark k ρ₀ X' ds i r := by
  refine ⟨fun e he => f.tags _ _ _ _ ne (h.tag e he), fun e he => ?_, fun e he => f.book (h.book e he)⟩
  rcases f.com with e' | ⟨e', d, hd, e'⟩ <;> rw [e']
  · exact h.com e he
  · rw [List.lookup_cons, beq_false_of_ne fun x => ne.elim (· (congrArg (·.1) x)) (· ((congrArg (·.2.2.2.length) x).trans hd))]
    exact h.com e he
theorem Pos.keep {giv} (h : Pos k ρ₀ sl X ds giv i r c') {n} (f : Frame ρ₀ X X' c j n) (hc : c' ≠ c) (ne : i ≠ j) :
    Pos k ρ₀ sl X' ds giv i r c' := by
  obtain ⟨a1, a2, a3, a4⟩ := f.runs c' hc
  refine ⟨a1 ▸ h.run, a2 ▸ a3 ▸ h.rid, fun l => f.met (h.met l), fun e => ?_, fun x hx e => ?_⟩
  · rw [f.rings i ne, a4]; exact h.own e
  · rcases f.com with e' | ⟨_, d, -, e'⟩ <;> rw [e'] at hx
    · exact h.fresh x hx e
    · rcases List.mem_cons.1 hx with rfl | hx
      exacts [absurd e.symm ne, h.fresh x hx e]

theorem old_new : (task (G := G) ρ₀).new = (task (G := G) ρ₀).old := rfl
theorem mem_all : j ∈ (task (G := G) ρ₀).old ∪ (task (G := G) ρ₀).new ↔ j ∈ (task (G := G) ρ₀).old := by rw [old_new, union_self]
theorem seat_old (h : (seatsOf ρ₀)[c]? = some j) : j ∈ (task (G := G) ρ₀).old :=
  mem_all.1 (Enter.mem_seats.1 (List.mem_of_getElem? h))
theorem chain_len : (chain k ρ₀ cs).2.length = cs.length := by
  have a (l : List (MoulinUnaided.Whole.DigestLayer.Part (E G) (Item G) × Option Piece)) :
      (links k.A (stack k idle) (rid k ρ₀).1 (task ρ₀) l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  have b (l : List (Common (E G))) : (before (It := Item G) (task ρ₀) (rid k ρ₀) true l).length = l.length := by
    induction l with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
  exact (a _).trans (b cs)
theorem suffix_eq {es : List (Common (E G))} (h : ds <:+ cs) (h' : es <:+ cs) (e : chain k ρ₀ ds = chain k ρ₀ es) : ds = es :=
  (List.suffix_of_suffix_length_le h h' (chain_len.symm.trans ((congrArg (·.2.length) e).trans chain_len)).le).eq_of_length
    (chain_len.symm.trans ((congrArg (·.2.length) e).trans chain_len))
theorem find_idx {β γ : Type} [DecidableEq β] (g : β → γ) (p : γ → Bool) {a : β} (hp : ∀ x, p (g x) = decide (x = a)) :
    ∀ {l : List β}, a ∈ l → (l.map g).findIdx? p = some (l.idxOf a)
  | x :: l, h => by
    by_cases e : x = a
    · subst e; simp [List.findIdx?_cons, hp]
    · simp [List.findIdx?_cons, hp, e, find_idx g p hp ((List.mem_cons.1 h).resolve_left (Ne.symm e)), List.idxOf_cons_ne _ e]
theorem Glob.write (h : Glob k ρ₀ K dr sl X cs) (hj : j ∈ seatsOf ρ₀) : X.b.write j 0 = .inl ((seatsOf ρ₀).idxOf j) := by
  rw [Book.write, h.runs, find_idx (began k ρ₀) _ (fun x => by simp [began]) hj]; rfl
variable (k ρ₀) in
def read (cs : List (Common (E G))) (b : Common (E G)) : Common (E G) := { b with
  nonces := fun j => if cs = [] ∧ j ∈ seatsOf ρ₀ then .inl ((seatsOf ρ₀).idxOf j) else .inr 0
  body.vals := if cs = [] then MoulinUnaided.Whole.DigestLayer.digits (k.A.of (k.A.sid (rid k ρ₀))) else b.body.vals
  handle := 0 }
theorem Glob.rewrite (h : Glob k ρ₀ K dr sl X ds) (b) : X.b.rewrite k.A (began k ρ₀ j) (task ρ₀, cs) b 0 = read k ρ₀ cs b := by
  simp only [Book.rewrite, read, began, show ¬ Reshares (task (G := G) ρ₀) from nofun, not_false_iff, if_true]
  congr 1
  funext i
  by_cases e : i ∈ seatsOf ρ₀
  · simp only [Enter.mem_seats.1 e, e, and_true, Pi.zero_apply, h.write e]
  · simp only [mt Enter.mem_seats.2 e, e, and_false, if_false]
theorem seen_of {a} (h : X.w.runs[c]? = some (landed a r)) : (seenOf X.w)[c]? = some (a.party, a.dg, waits r) := by
  rw [seenOf, List.getElem?_map, h]
  rcases r with _ | _ <;> rfl
theorem Glob.sees (h : Glob k ρ₀ K dr sl X ds) (hc : (seatsOf ρ₀)[c]? = some j) {v : View (E G) (Item G)} {e}
    (hv : v.runs[c]? = some (j, (task ρ₀, cs), e)) : X.b.sees v c = some (began k ρ₀ j, (task ρ₀, cs), e) := by
  simp [Book.sees, h.runs, hc, hv, began, Option.filter]
theorem Glob.sealed (h : Glob k ρ₀ K dr sl X cs) (s : ds <:+ cs) (m : Mark k ρ₀ X ds i r) (hw : sends ds.length r = some .one) (z) (s₀) :
    (MoulinUnaided.Whole.DigestLayer.sight (I := Start G) k.A (stack k idle)).sealed (X.b, st s₀ K X.c X.w z) (chain k ρ₀ ds) i j = (sentOf r).dealing (some j) := by
  simp only [MoulinUnaided.Whole.DigestLayer.sight]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := X.b.sent.reverse) (p := fun y =>
    decide (y.seat = i ∧ y.name = .inl .one ∧ y.hold.chain k.A (stack k idle) = chain k ρ₀ ds))).2
      ⟨_, List.mem_reverse.2 (m.book _ hw), decide_eq_true ⟨rfl, rfl, rfl⟩⟩)
  obtain ⟨es, s', e⟩ := h.sent y (List.mem_reverse.1 (List.mem_of_find?_eq_some hy))
  have q := List.find?_some hy
  replace q := (of_decide_eq_true q).2.2
  rw [e] at q
  obtain rfl := suffix_eq s' s q
  obtain ⟨τ, -, a, b, -⟩ := m.tag _ hw
  rw [hy, Option.elim_some, e]
  exact (congrArg (Option.elim · 0 _) a).trans (congrFun b _)
end Moulin.Proof.Late.Wit
