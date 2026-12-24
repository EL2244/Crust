import MoulinMajority.Sealed.Adaptive.Moves.Proof.Still
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Nodes
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.WorldSteps
/-! # The service refuses no call of a standing machine

A process draws when it starts, and later reads its secret on the source of this draw alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

/-- The call draws no nonce, sends no ciphertext, and reads a secret on the source u alone. -/
def Quiet (u : Source) : Wish G → Prop | .old _ x => Calm u x | .send .. => False | .wide s _ => s = u | _ => True
theorem tidy_old {u} (κ : Ring G) {P : α → Prop} {p : Steps G α} (h : Tidy (Calm u) P p) : Tidy (Quiet u) P (old κ p) := by
  induction h with
  | ret v => exact .ret v
  | ask v _ ih => exact .ask (x := Wish.old κ _) v ih
variable (W : Gear G) (i : Party G) (a : Seat G)
theorem take_layer (armed x) : a.take W i armed (.layer x) = if isBatch a.proc.t then
      Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
        old a.ring (a.proc.take i (formOf W) ((keyIn a.proc.t).toList.map (i, ·, a.share)) armed x)
    else match x with
      | .reply r handed tags sum list own => if a.proc.live ∧ a.proc.waits then a.reply W i r handed tags sum list own else pure none
      | .drop => if a.proc.live ∧ (a.proc.depth = 0 ∨ a.proc.waits) then a.drop else pure none
      | _ => pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩; cases t <;> rfl
theorem take_greet (armed nonces cts list own) : a.take W i armed (.greet nonces cts list own) =
    if a.proc.live ∧ a.proc.depth = 0 ∧ ¬ isBatch a.proc.t ∧ W.cts (bare a.proc.t) i own = some cts ∧
      list.row.getD ((placed a.proc.t (everyone a.proc.t)).idxOf i) 0 = list i then a.greet W i nonces cts list own else pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩; cases t <;> rfl
theorem tidy_needs' {w} (u) (x : Need G) : Tidy (Quiet w) (fun _ => True) (a.needs W i u x) := by
  cases x with
  | stream => exact .once trivial
  | _ => exact tidy_old _ (tidy_needs ..)
theorem tidy_tags {w} (f v b) : Tidy (Quiet w) (fun _ => True) (a.tags W i f v b) := by
  unfold Seat.tags; split
  exacts [.each fun j => tidy_old _ (.once (x := Want.tag ..) trivial), .ret trivial]
/-- The process keeps its task and its source. -/
def Seat.Keeps (y : Result G) : Prop := ∀ z ∈ y, z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.source = a.proc.source
variable {a} in
theorem tidy_kept {w r} {b : Seat G} (h : b.proc.t = a.proc.t) (h' : b.proc.source = a.proc.source) :
    Tidy (R := Wish.Ans) (Quiet (G := G) a.proc.source) a.Keeps (pure (some (w, b, r))) := .ret fun _ m => by cases m; exact ⟨h, h'⟩
theorem tidy_greet (nonces cts list own) : Tidy (Quiet a.proc.source) a.Keeps (a.greet W i nonces cts list own) := by
  refine .next (.once trivial) fun _ => ?_
  split
  · exact tidy_kept rfl rfl
  refine .next (.once trivial) fun _ => .next (.once trivial) fun _ => .next ?_ fun _ => .next (.via (still_dealt ..).1 (tidy_needs' _ _ _ _)) fun _ => tidy_kept rfl rfl
  unfold contextOf; split_ifs
  exacts [.once trivial, .ret trivial]
theorem tidy_reply' (r handed tags sum list own) : Tidy (Quiet a.proc.source) a.Keeps (a.reply W i r handed tags sum list own) := by
  have rep (w u) : Tidy (Quiet a.proc.source) (fun _ => True) ((replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs W i u)) :=
    .via (still_replied ..).1 (tidy_needs' _ _ _ _)
  have hash (x) : Tidy (Quiet a.proc.source) (fun _ => True) (old a.ring (want (.hash x))) := .once trivial
  have close (l v s b m) : Tidy (Quiet a.proc.source) (fun _ => True) (old a.ring (want (.close l v s b m))) := .once trivial
  have wide (th) : Tidy (Quiet a.proc.source) (fun _ => True) (wish (G := G) (.wide a.proc.source th)) := .once rfl
  have due (s) : Tidy (Quiet a.proc.source) (fun _ => True) (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by
    cases sum; exacts [.ret trivial, .once trivial]
  unfold Seat.reply Seat.drop Seat.ends
  dsimp only
  repeat' first | exact tidy_kept rfl rfl | exact .pure trivial | exact hash _ | exact due _ | exact rep .. | exact wide _ | exact close .. | exact tidy_tags .. | refine Tidy.next ?_ fun _ => ?_ | split
theorem tidy_seat (armed x) : Tidy (Quiet a.proc.source) a.Keeps (a.take W i armed x) := by
  have no : Tidy (R := Wish.Ans) (Quiet (G := G) a.proc.source) a.Keeps (pure none) := .ret nofun
  cases x with
  | greet nonces cts list own =>
    rw [take_greet]; split
    exacts [tidy_greet .., no]
  | layer x =>
    rw [take_layer]; split
    · exact .map ((tidy_old _ (tidy_take ..)).mono (fun _ u => u) fun y u z m => by
        obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact u b e)
    split
    · split
      exacts [tidy_reply' .., no]
    · split
      exacts [tidy_kept rfl rfl, no]
    · exact no
theorem tidy_reads' {u} (y) : Tidy (Quiet u) (fun _ => True) (a.reads W i y) := by
  unfold Seat.reads; dsimp only; split
  exacts [.map (tidy_old _ (tidy_reads ..)), .ret trivial]
/-- The task and the source of each process meet P. -/
def Desk.All (d : Desk G) (P : Task G → Source → Prop) : Prop := ∀ p, ∀ a ∈ d.procs p, P a.proc.t a.proc.source
variable {W i a} {d : Desk G} {P : Task G → Source → Prop}
theorem Desk.All.put (h : d.All P) (p l) {o : Option (Seat G)} (u : ∀ a ∈ o, P a.proc.t a.proc.source) :
    Desk.All { d with named := l, procs := update d.procs p o } P := fun q a m => by
  by_cases e : q = p
  · subst e; exact u a (by simpa using m)
  · exact h q a (by simpa [update_of_ne e] using m)
/-- The draw of a step with the input x and the word w. -/
def drew (i : Party G) (x : Command (types G Unit) ⊕ Order G) (w : Word G) : List (Party G × Source) :=
  match x, w with | .inr (.start _ _ s _), .nonce _ => [(i, s)] | _, _ => []
theorem tidy_give' (h : d.All P) (p z) :
    Tidy (fun w => ∃ t u, P t u ∧ Quiet u w) (fun y => y.2.All P ∧ ∀ m ∈ y.1.mark, ∃ u, P m.1 u) (d.give W i p z) := by
  rw [Desk.give]; split
  swap; · exact .ret ⟨h, nofun⟩
  rename_i a e
  refine ((tidy_seat W i a d.armed z).mono (fun w c => ⟨_, _, h p a e, c⟩) fun _ c => c).bind fun y hy => ?_
  rcases y with _ | ⟨w, b, r⟩
  · exact .ret ⟨h, nofun⟩
  have hb : P b.proc.t b.proc.source := by rw [(hy _ rfl).1, (hy _ rfl).2]; exact h p a e
  refine .ret ⟨h.put _ _ fun _ m => by cases m; exact hb, fun z m => ?_⟩
  dsimp only at m; split_ifs at m <;> cases m
  exact ⟨_, hb⟩
/-- The calls of a start on the draw u: it tests the parts, draws, and sends its ciphertexts. -/
def launching (d : Desk G) (i : Party G) (t : Task G) (u : Source) (parts : List Bytes) (κ : Ring G) (k : Dig → List Ct → Said G × Desk G) : Acts G (Said G × Desk G) := do
  if ¬ (← admits t κ parts) then pure ({}, d) else
  let y ← wish (.old κ (.nonce u)); k y <$> (placed t (mates i t)).mapM fun j => wish (.send u ⟨bare t, parts⟩ j)
/-- A step is a start that may draw and send on this draw, or it draws nothing, sends nothing and reads secrets on the sources of its processes alone. -/
theorem desk_cases (h : d.All P) (x) : (∃ p t u parts κ k, x = .inr (.start p t u parts) ∧ t.Ok ∧ d.step W i x = launching d i t u parts κ k ∧
      ∀ y c, (∀ P', d.All P' → P' t u → (k y c).2.All P') ∧ (k y c).1.mark = none ∧ (k y c).1.word = .nonce y ∧ (k y c).1.cts = c) ∨
    Tidy (fun w => ∃ t u, P t u ∧ Quiet u w) (fun z => z.2.All P ∧ (∀ m ∈ z.1.mark, ∃ u, P m.1 u) ∧ drew i x z.1.word = []) (d.step W i x) := by
  rcases x with x | ⟨p, t, s, parts⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .inr (.ret ⟨h, nofun, rfl⟩)
  · rw [Desk.step]; split
    swap; · exact .inr (.ret ⟨h, nofun, rfl⟩)
    by_cases c : d.procs p = none ∧ t.Ok ∧ i ∈ everyone t
    swap; · rw [if_neg c]; exact .inr (.ret (by exact ⟨h, nofun, rfl⟩))
    rw [if_pos c]
    exact .inl ⟨_, _, _, _, _, fun _ _ => _, rfl, c.2.1, rfl, fun _ _ => ⟨fun _ h u => h.put _ _ fun _ m => by cases m; exact u, rfl, rfl, rfl⟩⟩
  · refine .inr (.ret ⟨?_, nofun, rfl⟩)
    dsimp only; split_ifs
    exacts [h.put _ _ (h p), h]
  · exact .inr ((tidy_give' h p z).mono (fun _ c => c) fun _ c => ⟨c.1, c.2, rfl⟩)
  · refine .inr (Tidy.next ?_ fun _ => (tidy_give' h p _).bind fun _ c => .ret ⟨c.1, c.2, rfl⟩)
    cases e : d.procs p with
    | none => exact .ret trivial
    | some a => exact (tidy_reads' W i a z).mono (fun w c => ⟨_, _, h p a e, c⟩) fun _ c => c
/-- Machine i has drawn on the source of each of its processes. -/
def Desk.Drew (d : Desk G) (i : Party G) (k : Vault G) : Prop := d.All fun _ u => (i, u) ∈ k.sources
theorem Desk.Drew.mono {k k' : Vault G} (h : d.Drew i k) (u : k.sources ⊆ k'.sources) : d.Drew i k' := fun p a m => u (h p a m)
/-- From the vault k, no call is refused unless the party has fallen, and the result meets P with the vault at the end. -/
def Obeys (i : Party G) (P : α → Vault G → Prop) : Acts G α → Vault G → Prop
  | .ret a, k => P a k
  | .draw .., _ => False
  | .ask x f, k => (Refused k i x → i ∈ k.fallen) ∧ ∀ r, Obeys i P (f r) (noting k i x)
variable {k : Vault G}
/-- The call notes no draw, and is not refused unless the party has fallen. -/
def Unrefused (k : Vault G) (i : Party G) (w : Wish G) : Prop := noting k i w = k ∧ (Refused k i w → i ∈ k.fallen)
theorem Quiet.passes {u} {w : Wish G} (q : Quiet u w) (m : (i, u) ∈ k.sources) : Unrefused k i w := by
  rcases w with ⟨_, x⟩ | _ | _ | _ | _ | _
  · cases x <;> first | exact q.elim | exact ⟨rfl, fun r => r.elim id fun n => by first | exact n.elim | exact (n (q ▸ m)).elim⟩
  all_goals first | exact q.elim | exact ⟨rfl, fun r => r.elim id fun n => by first | exact n.elim | exact (n (q ▸ m)).elim⟩
theorem Tidy.obeys {Q : α → Prop} {p : Acts G α} {f : α → Acts G β} {Q' : β → Vault G → Prop} (h : Tidy (Unrefused k i) Q p) (v : ∀ a, Q a → Obeys i Q' (f a) k) :
    Obeys i Q' (p >>= f) k := by
  induction h with
  | ret u => exact v _ u
  | ask u _ ih => exact ⟨u.2, fun r => u.1.symm ▸ ih r⟩
theorem obeys_desk (h : d.Drew i k) (x) :
    Obeys i (fun y k' => y.2.Drew i k' ∧ k' = { k with sources := drew i x y.1.word ++ k.sources }) (d.step W i x) k := by
  obtain ⟨p, t, u, parts, κ, f, rfl, -, e, v⟩ | v := desk_cases (W := W) (i := i) h x
  · rw [e]
    refine ⟨fun r => r.elim id False.elim, fun _ => ⟨fun r => r.elim id False.elim, fun _ => ?_⟩⟩
    show Obeys i _ (if ¬ _ = true then _ else _) k
    refine iteInduction (motive := fun p => Obeys i _ p k) (fun _ => ?_) fun _ => ?_
    · exact ⟨h, rfl⟩
    refine ⟨fun r => r.elim id False.elim, fun y => ?_⟩
    show Obeys i _ (List.mapM _ _ >>= _) (k.noted i (.nonce u))
    refine Tidy.obeys (.mapM (fun j => .once (x := Wish.send u _ j) ⟨rfl, fun r => r.elim id fun n => (n (.head _)).elim⟩) _) fun c _ => ?_
    exact ⟨(v y c).1 _ (h.mono (k' := k.noted i (.nonce u)) (List.subset_cons_self ..)) (.head _), by rw [(v y c).2.2.1]; rfl⟩
  · rw [← bind_pure (d.step W i x)]
    exact Tidy.obeys (v.mono (fun _ ⟨_, u, m, q⟩ => q.passes m) fun _ q => q) fun _ q => ⟨q.1, by rw [q.2.2]; rfl⟩
theorem noting_fallen (x : Wish G) : (noting k i x).fallen = k.fallen := by
  rcases x with ⟨_, x⟩ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals rfl

variable [now : Bad] {g : Tbl G} {guard hid ideal : Bool} {s : Mid G}
theorem Obeys.runs {Q : α → Vault G → Prop} {p : Acts G α} (h : Obeys i Q p s.vault) :
    Q (runs W g guard hid ideal i p s).1 (runs W g guard hid ideal i p s).2.vault := by
  induction p generalizing s with
  | ret a => exact h
  | draw => exact h.elim
  | ask x f ih => rw [runs_ask]; exact ih _ (by rw [(does_vault ..).1]; exact h.2 _)
theorem Obeys.served {Q : α → Vault G → Prop} {p : Acts G α} (h : Obeys i Q p s.vault) (n : Bad.of s.vault.fallen.toFinset = now) (hi : i ∉ s.vault.fallen) :
    eval g ((p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W guard hid ideal) s) = Moves.runs W g guard hid ideal i p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw => exact h.elim
  | ask x f ih =>
    have : mid W guard hid ideal (.wish i x) s = s.wish W guard hid ideal i x := by subst n; exact if_neg fun u => hi (h.1 u)
    have v := (does_vault W g guard hid ideal i s x).1
    rw [runs_ask, ← ih _ (by rw [v]; exact h.2 _) (by rwa [v, noting_fallen]) (by rwa [v, noting_fallen])]
    exact (eval_bind ..).trans (by rw [this]; rfl)
/-- After a step the vault has noted its draw, and nothing else. -/
theorem runs_desk (h : d.Drew i s.vault) (x) : let y := runs W g guard hid ideal i (d.step W i x) s
    y.1.2.Drew i y.2.vault ∧ y.2.vault = { s.vault with sources := drew i x y.1.1.word ++ s.vault.sources } := (obeys_desk h x).runs
/-- The service answers each call of a step of a standing machine. -/
theorem eval_desk (n : Bad.of s.vault.fallen.toFinset = now) (hi : i ∉ s.vault.fallen) (h : d.Drew i s.vault) (x) :
    eval g (((d.step W i x).via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W guard hid ideal) s) = runs W g guard hid ideal i (d.step W i x) s :=
  (obeys_desk h x).served n hi
theorem mid_desk (n : Bad.of s.vault.fallen.toFinset = now) (hi : i ∉ s.vault.fallen) (h : d.Drew i s.vault) (x) :
    fixed g (((d.step W i x).via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W guard hid ideal) s) =
      .pure (runs W g guard hid ideal i (d.step W i x) s) := by
  rw [← eval_desk n hi h]
  exact fixed_eval g (noDraw_serve ((still_desk ..).via fun _ => ⟨by exact fun _ => trivial⟩).1 (fun x s => noDraw_mid W guard hid ideal s x) s)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
