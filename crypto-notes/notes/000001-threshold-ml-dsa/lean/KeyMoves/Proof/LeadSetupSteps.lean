import KeyMoves.Proof.LeadSetupParts
import KeyMoves.Proof.LeadSure

/-! # The rounds of a set-up at the good roles -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {K : Com T} {kind : Kind} {I L : Finset ℕ} {good : Role → Bool} {y : Talk T} {j : Role} {s s' : State T} {part : ℕ → ℕ → Wrap T}
  {out : List (Role × Option (List (Val T)))}

/-- The role has its run at step `n`, and the run meets `P`. -/
def Talk.At (D : Design T) (y : Talk T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (j : Role) (n : ℕ) (P : Run T → Prop) (s : State T) : Prop :=
  ∃ r, s.Live D (K.owner j.index) (y.num j) r ∧ r.step = n ∧ y.Plays D (.setup K kind I) (.setup K kind L) j r ∧ P r
theorem Talk.At.kept {n P} (h : y.At D K kind I L j n P s) (k : Kept (K.owner j.index) (some (y.num j)) s s') : y.At D K kind I L j n P s' :=
  let ⟨r, a, b⟩ := h; ⟨r, k.live a, b⟩
theorem on_time {α : Type} {b : Bool} {P Q : Prop} {R : α → Prop} (h : if b then P else ∃ o, R o ∧ Q) (e : b = false) : Q := by
  subst e; exact let ⟨_, _, q⟩ := h; q
/-- The part from `g` to `x` has a valid tag. -/
abbrev Talk.Tags (D : Design T) (y : Talk T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (g x : ℕ) (w : Wrap T) (s : State T) : Prop :=
  s.Tagged D (y.leaf (old x) (old g)).tagKey (.tag 2 (old g) (old x) (y.again D K kind I L g).rid (y.leaf (old g) (old x)).ct (.part w))
/-- This tag was sent. -/
abbrev Talk.Sent (D : Design T) (y : Talk T) (K : Com T) (kind : Kind) (I L : Finset ℕ) (g x : ℕ) (w : Wrap T) (s : State T) : Prop :=
  ((y.leaf (old x) (old g)).tagKey, D.H (.tag 2 (old g) (old x) (y.again D K kind I L g).rid (y.leaf (old g) (old x)).ct (.part w))) ∈ s.logs.tags

variable (hH : Injective D.H) (c : Staged D K kind I L good y) (h : Reached D C z.2)
include hH c h
theorem Goes.sends (e : Goes ok (KeyMoves.doAll D C A good y.cast fun j => .send ((Invite.setup K kind I).owner j) (y.num j)) z out z')
    (pre : ∀ j ∈ y.cast, good j = true → A.late z.1 j = false → y.At D K kind I L j 2 (fun r => r.th = r.rid) z.2.1) :
    Reached D C z'.2 ∧ Calm (.setup K kind I) good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late z.1 w.1 = true ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true → A.late z.1 j = false →
      y.At D K kind I L j 3 (fun r => r.th = r.rid) z'.2.1 ∧ ∀ x ∈ L, (D.forest K kind L).part L j.index x ≠ [] →
        let w := (y.again D K kind I L j.index).partFor D (D.forest K kind L) x; w ∈ z'.2.1.logs.wraps ∧ y.Sent D K kind I L j.index x w z'.2.1 := by
  obtain ⟨a, -, d, f, g⟩ := e.doAll hH h c.apart c.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun j => y.At D K kind I L j 2 fun r => r.th = r.rid) (Q := fun j _ s => y.At D K kind I L j 3 (fun r => r.th = r.rid) s ∧
      ∀ x ∈ L, (D.forest K kind L).part L j.index x ≠ [] →
        let w := (y.again D K kind I L j.index).partFor D (D.forest K kind L) x; w ∈ s.logs.wraps ∧ y.Sent D K kind I L j.index x w s) pre
    (fun _ _ _ k h => h.kept k) (fun _ _ _ _ k h => ⟨h.1.kept k, fun x a b => ⟨k.wraps (h.2 x a b).1, k.tags (h.2 x a b).2⟩⟩)
    fun j hj _ k s tr t ⟨r, a, b, p, th⟩ => ⟨sure_send a b p.invite, fun o s' e => by
      have did := Can.did e.can
      have kept := did.kept hH t (p := K.owner j.index) (n := none) ⟨nofun, nofun⟩
      cases did with | send live next iv forest =>
      cases a.run.symm.trans live.run; cases p.invite.symm.trans iv
      have p' := p.next next
      cases next
      obtain ⟨role, mem⟩ := c.role hj
      have sets : r.sets.1 = L := congrArg Prod.fst p.sets
      rw [sets] at forest; subst forest
      refine ⟨⟨_, kept.lives a putRun_run, rfl, p', th⟩, fun x hx ne => ?_⟩
      have taker : x ∈ r.takers (D.forest K kind L) := List.mem_filter.2 ⟨by rw [sets]; exact mem_rising.2 hx, by rw [sets, p.me]; simpa using ne⟩
      rw [role] at p
      rw [← c.partFor p mem hx ne]
      refine ⟨List.mem_append_right _ (List.mem_map_of_mem taker), List.mem_append_right _ (List.mem_map.2 ⟨_,
        p.tags (c.mem hx) (c.peer hx (c.wood.part_ne ne).1.symm) (List.mem_map_of_mem taker), ?_⟩)⟩
      rw [th, p.rid]⟩
  exact ⟨a, d.none, f, fun j hj u late => on_time (g j hj u) late⟩
theorem Goes.rooted (e : Goes ok (KeyMoves.doAll D C A good y.cast fun x => .roots ((Invite.setup K kind I).owner x) (y.num x) (part · x.index)) z out z')
    (pre : ∀ x ∈ y.cast, good x = true → y.At D K kind I L x 3 (fun r => r.th = r.rid) z.2.1 ∧ ∀ g ∈ L, (D.forest K kind L).part L g x.index ≠ [] →
      (part g x.index).stream = ((y.again D K kind I L g).partFor D (D.forest K kind L) x.index).stream ∧
      (part g x.index).keys.length = ((D.forest K kind L).part L g x.index).length ∧ z.2.1.Wrapped D (part g x.index) ∧
      y.Tags D K kind I L g x.index (part g x.index) z.2.1) :
    Reached D C z'.2 ∧ Calm (.setup K kind I) good (fun _ => none) z.2.1 z'.2.1 ∧
      (∀ w, w ∈ refused out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late z.1 w.1 = true ∧ w.2 = false) ∧ ∀ j ∈ y.cast, good j = true → A.late z.1 j = false →
      y.At D K kind I L j 4 (fun r => ∀ l ∈ L.erase j.index, r.entry D (D.forest K kind L) l = y.formed D K kind I L part j.index l) z'.2.1 := by
  obtain ⟨a, -, d, f, g⟩ := e.doAll hH h c.apart c.nodup (fun _ h => h) (fun j => ⟨rfl, rfl, fun _ _ e => e⟩)
    (P := fun x s => y.At D K kind I L x 3 (fun r => r.th = r.rid) s ∧ ∀ g ∈ L, (D.forest K kind L).part L g x.index ≠ [] →
      (part g x.index).stream = ((y.again D K kind I L g).partFor D (D.forest K kind L) x.index).stream ∧
      (part g x.index).keys.length = ((D.forest K kind L).part L g x.index).length ∧ s.Wrapped D (part g x.index) ∧
      y.Tags D K kind I L g x.index (part g x.index) s)
    (Q := fun j _ => y.At D K kind I L j 4 fun r => ∀ l ∈ L.erase j.index, r.entry D (D.forest K kind L) l = y.formed D K kind I L part j.index l)
    (fun j hj g _ => pre j hj g) (fun _ _ _ k h => ⟨h.1.kept k, fun g a b => let ⟨u, v, w, x⟩ := h.2 g a b;
      ⟨u, v, w.imp (@k.wraps _) fun w key hk => k.knows (w key hk), k.tagged x⟩⟩) (fun _ _ _ _ k h => h.kept k)
    fun j hj _ k s tr t ⟨⟨r, a, b, p, th⟩, parts⟩ => by
      obtain ⟨role, mem⟩ := c.role hj
      have sets : r.sets.1 = L := congrArg Prod.fst p.sets
      have p₀ := role ▸ p
      refine ⟨sure_roots a b p.invite fun g hg => ?_, fun o s' e => ?_⟩
      · rw [Run.givers, sets, p.me] at hg
        obtain ⟨hg, ne⟩ := List.mem_filter.1 hg
        replace hg := mem_rising.1 hg; replace ne := of_decide_eq_true ne
        obtain ⟨u, v, w, x⟩ := parts g hg ne
        have ne' := (c.wood.part_ne ne).1
        refine ⟨u.trans (c.stream p₀ hg ne'), by rwa [sets, p.me], w, (p₀.hears (c.mem hg) (c.peer hg ne')).2 ?_⟩
        rw [th, p₀.rid]; exact x
      have did := Can.did e.can
      have kept := did.kept hH t (p := K.owner j.index) (n := none) ⟨nofun, nofun⟩
      cases did with | roots live next =>
      cases a.run.symm.trans live.run
      have p' := p.next next
      cases next with | roots _ iv forest =>
      cases p.invite.symm.trans iv
      rw [sets] at forest; subst forest
      exact ⟨_, kept.lives a putRun_run, rfl, p', fun l hl => c.entry p₀ mem hl 4⟩
  exact ⟨a, d.none, f, fun j hj u late => on_time (g j hj u) late⟩

end KeyMoves
