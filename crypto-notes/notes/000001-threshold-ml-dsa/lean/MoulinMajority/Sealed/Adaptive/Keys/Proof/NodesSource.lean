import MoulinMajority.Sealed.Adaptive.Keys.Proof.Still
import MoulinMajority.Sealed.Adaptive.Keys.Proof.Nodes
import MoulinMajority.Sealed.Adaptive.Proof.WorldSteps
/-! # The service refuses no call of a standing machine

A process draws when it starts, and later reads its secret on the source of this draw alone. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type}

/-- The call draws no nonce, and reads a secret on the source u alone. -/
def Quiet (u : Source) : Wish G → Prop | .old _ x => Calm u x | .send s .. | .wide s _ => s = u | _ => True
theorem tidy_old {u} (κ : Ring G) {P : α → Prop} {p : Steps G α} (h : Tidy (Calm u) P p) : Tidy (Quiet u) P (old κ p) := by
  induction h with
  | ret v => exact .ret v
  | ask v _ ih => exact .ask (x := Wish.old κ _) v ih
variable (W : Gear G) (i : Party G) (a : Seat G)
theorem take_layer (armed x) : a.take W i armed (.layer x) = if isBatch a.proc.t then
      Option.map (fun y => (y.1, { a with proc := y.2 }, none)) <$>
        old a.ring (a.proc.take i (formOf W) ((keyIn a.proc.t).toList.map (i, ·, a.share)) armed x)
    else match x with
      | .reply r handed tags sum list => if a.proc.live ∧ a.proc.waits then a.reply W i r handed tags sum list else pure none
      | _ => pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩; cases t <;> rfl
theorem take_greet (armed nonces cts list) : a.take W i armed (.greet nonces cts list) =
    if a.proc.live ∧ a.proc.depth = 0 ∧ ¬ isBatch a.proc.t then a.greet i nonces cts list else pure none := by
  rcases a with ⟨⟨t, _, _, _, _, _, _, _, _, _, _⟩, _, _, _⟩; cases t <;> rfl
theorem tidy_needs' {w} (u v) (x : Need G) : Tidy (Quiet w) (fun _ => True) (a.needs i u v x) := by
  cases x with
  | stream => exact .once trivial
  | _ => exact tidy_old _ (tidy_needs ..)
/-- The process keeps its task and its source. -/
def Seat.Keeps (y : Result G) : Prop := ∀ z ∈ y, z.2.1.proc.t = a.proc.t ∧ z.2.1.proc.source = a.proc.source
theorem tidy_seat (armed x) : Tidy (Quiet a.proc.source) a.Keeps (a.take W i armed x) := by
  have yes {w r} {b : Seat G} (h : b.proc.t = a.proc.t) (h' : b.proc.source = a.proc.source) :
    Tidy (R := Wish.Ans) (Quiet (G := G) a.proc.source) a.Keeps (pure (some (w, b, r))) := .ret fun _ m => by cases m; exact ⟨h, h'⟩
  cases x with
  | greet nonces cts list =>
    rw [take_greet]; split
    swap; · exact .ret nofun
    refine .next (.once trivial) fun _ => ?_
    split
    · exact yes rfl rfl
    exact .next (.once trivial) fun _ => .next (.once trivial) fun _ => .next (.via (still_dealt ..).1 (tidy_needs' _ _ _ _)) fun _ => yes rfl rfl
  | layer x =>
    rw [take_layer]; split
    · exact .map ((tidy_old _ (tidy_take ..)).mono (fun _ u => u) fun y u z m => by
        obtain ⟨b, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact u b e)
    split
    swap; · exact .ret nofun
    split
    swap; · exact .ret nofun
    rename_i r handed tags sum list _
    have rep (w u v) : Tidy (Quiet a.proc.source) (fun _ => True) ((replied i a.proc.t a.proc.memory a.share a.proc.rid w r handed tags).via (a.needs i u v)) :=
      .via (still_replied ..).1 (tidy_needs' _ _ _ _)
    have hash (x) : Tidy (Quiet a.proc.source) (fun _ => True) (old a.ring (want (.hash x))) := .once trivial
    have close (l v s b m) : Tidy (Quiet a.proc.source) (fun _ => True) (old a.ring (want (.close l v s b m))) := .once trivial
    have wide (th) : Tidy (Quiet a.proc.source) (fun _ => True) (wish (G := G) (.wide a.proc.source th)) := .once rfl
    have due (s) : Tidy (Quiet a.proc.source) (fun _ => True) (sum.elim (pure false) fun y => old a.ring (want (.due a.proc.th s y))) := by
      cases sum; exacts [.ret trivial, .once trivial]
    unfold Seat.reply Seat.drop
    dsimp only
    repeat' first | exact yes rfl rfl | exact .pure trivial | exact hash _ | exact due _ | exact rep .. | exact wide _ | exact close .. | refine Tidy.next ?_ fun _ => ?_ | split
/-- The task and the source of each process meet P. -/
def Desk.All (d : Desk G) (P : Task G → Source → Prop) : Prop := ∀ p, ∀ a ∈ d.procs p, P a.proc.t a.proc.source
variable {W i a} {d : Desk G} {P : Task G → Source → Prop}
theorem Desk.All.put (h : d.All P) (p l) {o : Option (Seat G)} (u : ∀ a ∈ o, P a.proc.t a.proc.source) :
    Desk.All { d with records := l, procs := update d.procs p o } P := fun q a m => by
  by_cases e : q = p
  · subst e; exact u a (by simpa using m)
  · exact h q a (by simpa [update_of_ne e] using m)
/-- The draw of a step with the input x and the word w. -/
def drew (i : Party G) (x : Command (types G Unit) ⊕ Order G) (w : Word G) : List (Party G × Source) :=
  match x, w with | .inr (.start _ _ s), .nonce _ => [(i, s)] | _, _ => []
/-- A step is a start that draws and then sends on this draw, or it draws nothing and reads secrets on the sources of its processes alone. -/
theorem desk_cases (h : d.All P) (x) : (∃ p t u κ k, x = .inr (.start p t u) ∧ t.Ok ∧ d.step W i x = .ask (.old κ (.nonce u)) k ∧
      ∀ y, Tidy (Quiet u) (fun z => (P t u → z.2.All P) ∧ z.1.mark = none ∧ drew i x z.1.word = [(i, u)]) (k y)) ∨
    Tidy (fun w => ∃ t u, P t u ∧ Quiet u w) (fun z => z.2.All P ∧ (∀ m ∈ z.1.mark, ∃ u, P m.1 u) ∧ drew i x z.1.word = []) (d.step W i x) := by
  rcases x with x | ⟨p, t, s⟩ | ⟨p, p'⟩ | ⟨p, z⟩
  · cases x <;> exact .inr (.ret ⟨h, nofun, rfl⟩)
  · rw [Desk.step]; split
    swap; · exact .inr (.ret ⟨h, nofun, rfl⟩)
    split_ifs with c
    swap; · exact .inr (.ret ⟨h, nofun, rfl⟩)
    refine .inl ⟨_, _, _, _, _, rfl, c.2.1, rfl, fun _ => ?_⟩
    show Tidy _ _ (List.mapM _ _ >>= _)
    exact Tidy.next (.mapM (fun j => .once (x := Wish.send s t j) rfl) _) fun _ => .ret ⟨fun u => h.put _ _ fun _ m => by cases m; exact u, rfl, rfl⟩
  · refine .inr (.ret ⟨?_, nofun, rfl⟩)
    dsimp only; split_ifs
    exacts [h.put _ _ (h p), h]
  · rw [Desk.step]; split
    swap; · exact .inr (.ret ⟨h, nofun, rfl⟩)
    rename_i a e
    refine .inr (((tidy_seat W i a d.armed z).mono (fun w c => ⟨_, _, h p a e, c⟩) fun _ c => c).bind fun y hy => ?_)
    rcases y with _ | ⟨w, b, r⟩
    · exact .ret ⟨h, nofun, rfl⟩
    have hb : P b.proc.t b.proc.source := by rw [(hy _ rfl).1, (hy _ rfl).2]; exact h p a e
    refine .ret ⟨h.put _ _ fun _ m => by cases m; exact hb, fun z m => ?_, rfl⟩
    dsimp only at m; split_ifs at m <;> cases m
    exact ⟨_, hb⟩
/-- Machine i has drawn on the source of each of its processes. -/
def Desk.Drew (d : Desk G) (i : Party G) (k : Vault G) : Prop := d.All fun _ u => (i, u) ∈ k.sources
theorem Desk.Drew.mono {k k' : Vault G} (h : d.Drew i k) (u : k.sources ⊆ k'.sources) : d.Drew i k' := fun p a m => u (h p a m)
/-- From the vault k, no call is refused unless the party has fallen, and the result meets P with the vault at the end. -/
def Obeys (i : Party G) (P : α → Vault G → Prop) : Acts G α → Vault G → Prop
  | .ret a, k => P a k
  | .draw .., _ => False
  | .ask x f, k => (Refused k i x → i ∈ k.fallen) ∧ ∀ r, Obeys i P (f r) (noting k i x)
variable {k : Vault G}
theorem Tidy.obeys {Q : α → Prop} {p : Acts G α} {Q' : α → Vault G → Prop} (h : Tidy (fun w => ∃ u, (i, u) ∈ k.sources ∧ Quiet u w) Q p) (v : ∀ a, Q a → Q' a k) :
    Obeys i Q' p k := by
  induction h with
  | ret u => exact v _ u
  | @ask x f u _ ih =>
    obtain ⟨u, m, q⟩ := u
    have : noting k i x = k ∧ (Refused k i x → i ∈ k.fallen) := by
      rcases x with ⟨_, x⟩ | _ | _ | _ | _
      · cases x <;> first | exact q.elim | exact ⟨rfl, fun r => r.elim id fun n => by first | exact n.elim | exact (n (q ▸ m)).elim⟩
      all_goals exact ⟨rfl, fun r => r.elim id fun n => by first | exact n.elim | exact (n (q ▸ m)).elim⟩
    exact ⟨this.2, fun r => this.1.symm ▸ ih r⟩
theorem obeys_desk (h : d.Drew i k) (x) :
    Obeys i (fun y k' => y.2.Drew i k' ∧ k' = { k with sources := drew i x y.1.word ++ k.sources }) (d.step W i x) k := by
  by_cases c : ∃ p t u, x = .inr (.start p t u) ∧ ∃ κ f, d.step W i x = .ask (.old κ (.nonce u)) f
  · obtain ⟨p, t, u, rfl, κ, f, e⟩ := c
    obtain ⟨_, _, _, _, _, e₁, -, e₂, v⟩ | v := desk_cases (W := W) (i := i) (h.mono (k' := k.noted i (.nonce u)) (List.subset_cons_self ..)) (.inr (.start p t u))
    · cases e₁
      rw [e₂]
      exact ⟨fun r => r.elim id False.elim, fun y => Tidy.obeys (k := k.noted i (.nonce u)) ((v y).mono (fun _ q => ⟨u, .head _, q⟩) fun _ q => q) fun _ q =>
        ⟨q.1 (.head _), by rw [q.2.2]; rfl⟩⟩
    · rw [e] at v
      cases v with | ask q => obtain ⟨_, _, _, q⟩ := q; exact q.elim
  · obtain ⟨p, t, u, κ, f, e₁, -, e₂, -⟩ | v := desk_cases (W := W) (i := i) h x
    · exact (c ⟨p, t, u, e₁, κ, f, e₂⟩).elim
    · exact Tidy.obeys (v.mono (fun _ ⟨_, u, q⟩ => ⟨u, q⟩) fun _ q => q) fun _ q => ⟨q.1, by rw [q.2.2]; rfl⟩
theorem noting_fallen (x : Wish G) : (noting k i x).fallen = k.fallen := by
  rcases x with ⟨_, x⟩ | _ | _ | _ | _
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
    eval g ((p.via fun w => (.ask (.wish i w) .ret : Served G _)).serve (mid W guard hid ideal) s) = Keys.runs W g guard hid ideal i p s := by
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
end MoulinMajority.Adaptive.Sealed.Keys
