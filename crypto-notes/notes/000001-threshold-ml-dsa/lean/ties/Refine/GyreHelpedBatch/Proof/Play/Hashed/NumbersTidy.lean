import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersParts
/-! # Requests that make no nonce -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α : Type} {u : (s : Spot c) → s.V} {ω : Table c.p lock} {τ : Bool} {t t₁ t' : Trace c} {B B₁ B' : Back c}
  {F : Inp → Prop} {w : Where c} {k k₁ k' : Notes c} {key : Keys c}

def ids (e : Entry c) := (e.j, e.r, e.t, e.given)
/-- The notes grow, with the same helpers and nonces. -/
structure Edits (k k' : Notes c) : Prop where
  procs : ∀ n, (k'.procs n).map ids = (k.procs n).map ids
  strange : k.strange <+: k'.strange
  same : k'.made = k.made ∧ k'.given = k.given ∧ k'.helpers = k.helpers ∧ k'.nonces = k.nonces
  seen : k.seen <:+ k'.seen
  lists : k.labels <+: k'.labels ∧ k.spoken <:+ k'.spoken ∧ k.taken <+: k'.taken ∧ k.echoes <:+ k'.echoes ∧ k.asked <:+ k'.asked
theorem Edits.refl (k : Notes c) : Edits k k := ⟨fun _ => rfl, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl⟩, List.suffix_rfl,
  List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, List.suffix_rfl⟩
theorem Edits.trans (h : Edits k k₁) (h' : Edits k₁ k') : Edits k k' := ⟨fun n => (h'.procs n).trans (h.procs n), h.strange.trans h'.strange,
  ⟨h'.same.1.trans h.same.1, h'.same.2.1.trans h.same.2.1, h'.same.2.2.1.trans h.same.2.2.1, h'.same.2.2.2.trans h.same.2.2.2⟩,
  h.seen.trans h'.seen, h.lists.1.trans h'.lists.1, h.lists.2.1.trans h'.lists.2.1, h.lists.2.2.1.trans h'.lists.2.2.1,
  h.lists.2.2.2.1.trans h'.lists.2.2.2.1, h.lists.2.2.2.2.trans h'.lists.2.2.2.2⟩
theorem Edits.list (k : Notes c) (l) : Edits k (k.list l) := { Edits.refl k with strange := List.prefix_append _ _ }
theorem Edits.put (k : Notes c) (i r z) : Edits k (k.put i r z) := { Edits.refl k with }
theorem ids_set {f : ℕ → Option (Entry c)} {n e e'} (h : f n = some e) (i : ids e' = ids e) (m) :
    (update f n (some e') m).map ids = (f m).map ids := by
  by_cases c : m = n
  · subst c; rw [update_self, h, Option.map_some, Option.map_some, i]
  · rw [update_of_ne c]
/-- A part of a request: the notes grow, the counts stay, and the digests that it reads are noted. -/
structure Tidy (u : (s : Spot c) → s.V) (k : Notes c) (B : Back c) (t : Trace c) (k' : Notes c) (B' : Back c) (t' : Trace c) : Prop where
  edits : Edits k k'
  lens : Lens B.s B'.s
  read : t.read ⊆ t'.read
  seen : ∀ y ∈ k'.seen, y ∈ k.seen ∨ (y.2 = u (.dig y.1) ∧ Spot.dig y.1 ∈ t'.read)
  noted : ∀ z, Spot.dig z ∈ t'.read → Spot.dig z ∈ t.read ∨ z ∈ k'.seen.map (·.1)
  hid : ∀ r z, Spot.hid r (.dig z) ∈ t'.read → Spot.hid r (.dig z) ∈ t.read
theorem Tidy.trans (h : Tidy u k B t k₁ B₁ t₁) (h' : Tidy u k₁ B₁ t₁ k' B' t') : Tidy u k B t k' B' t' :=
  ⟨h.edits.trans h'.edits, ⟨h'.lens.1.trans h.lens.1, h'.lens.2.trans h.lens.2⟩, fun _ m => h'.read (h.read m),
    fun y m => (h'.seen y m).elim (fun m => (h.seen y m).imp_right fun e => ⟨e.1, h'.read e.2⟩) .inr,
    fun z m => (h'.noted z m).elim (fun m => (h.noted z m).imp_right fun e => (h'.edits.seen.map _).subset e) .inr, fun r z m => h.hid r z (h'.hid r z m)⟩
theorem Tidy.of (h : Hush F B t B' t') (ed : Edits k k') (e : k'.seen = k.seen) (hF : ∀ z, F z → z ∈ k.seen.map (·.1)) : Tidy u k B t k' B' t' :=
  ⟨ed, h.1, h.2.1, fun _ m => .inl (e ▸ m), fun z m => (h.2.2.1 z m).imp_right fun f => e ▸ hF z f, h.2.2.2⟩
theorem Tidy.still (ed : Edits k k') (e : k'.seen = k.seen) : Tidy u k B t k' B t := .of (F := fun _ => False) .refl ed e nofun
theorem Tidy.after (h : Hush F B t B₁ t₁) (h' : Tidy u k B₁ t₁ k' B' t') (hF : ∀ z, F z → z ∈ k'.seen.map (·.1)) : Tidy u k B t k' B' t' :=
  ⟨h'.edits, ⟨h'.lens.1.trans h.1.1, h'.lens.2.trans h.1.2⟩, fun _ m => h'.read (h.2.1 m), h'.seen,
    fun z m => (h'.noted z m).elim (fun m => (h.2.2.1 z m).imp_right (hF z)) .inr, fun r z m => h.2.2.2 r z (h'.hid r z m)⟩
abbrev Did' (u : (s : Spot c) → s.V) (τ : Bool) (ω : Table c.p lock) (w : Where c) (p : Steps c α) (B : Back c) (t : Trace c) (a : α) (B' : Back c)
  (t' : Trace c) : Prop := Go u τ (serveT (serve ω w) p B) t (a, B') t'
theorem did_hashed {z d} (g : Did' u τ ω w (hashed k z) B t (d, k') B' t') :
    Tidy u k B t k' B' t' ∧ d = u (.dig z) ∧ k' = { k with seen := (z, d) :: k.seen } ∧ B' = B := by
  obtain ⟨v, _, _, g1, g2⟩ := serves_bind.1 g
  obtain ⟨e, rfl, rfl⟩ := serves_pure.1 g2
  cases e
  obtain ⟨rfl, g3⟩ := serves_own.1 g1
  obtain ⟨rfl, rfl⟩ := go_use.1 g3
  refine ⟨⟨{ Edits.refl k with seen := List.suffix_cons _ _ }, ⟨rfl, rfl⟩, List.subset_cons_self _ _, fun y m => ?_, fun x m => ?_,
    fun _ _ m => (List.mem_cons.1 m).resolve_left nofun⟩, rfl, rfl, rfl⟩
  · rcases List.mem_cons.1 m with rfl | m
    exacts [.inr ⟨rfl, List.mem_cons_self⟩, .inl m]
  · rcases List.mem_cons.1 m with e | m
    exacts [.inr (Spot.dig.inj e ▸ List.mem_cons_self), .inl m]

/-! ## Helpers -/
variable {n : ℕ} {e : Entry c} {b : Bytes} (O : Oracles)
theorem blank_nil (hv : e.y.view = []) : e.blank blank key = .stop ∨ ∃ a b f, e.blank blank key = .deal a b f := by
  unfold Entry.blank Helper.node Plan.run
  rw [hv, List.foldl_nil]
  unfold batch
  split_ifs
  exacts [.inl rfl, .inr ⟨_, _, _, rfl⟩]
attribute [local irreducible] Entry.blank
abbrev hum : Move c.p lock → Bool := fun mv => noisy false (.inl mv)
theorem hum_seq {mv : Move c.p lock} {f : mv.Reply → Moves c α} (h : hum mv = false) (hf : ∀ r, (f r).Calls hum 0) : (move mv >>= f).Calls hum 0 :=
  quiet_seq h hf
theorem hum_taken (e : Entry c) (v) : (e.taken O key n v).Calls hum 0 := hum_seq rfl fun _ => trivial
theorem hum_hear (K : Book c) : (Play.hear O key n e K b).Calls hum 0 := by
  unfold Play.hear
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | trivial
    | exact (hum_taken O _ _).map
    | exact hum_seq rfl fun _ => trivial
    | exact hum_seq rfl fun _ => (hum_taken O _ _).map
theorem hum_speak : (Play.speak O key n e).Calls hum 0 := by
  unfold Play.speak
  dsimp only
  split <;> (try split) <;>
    first
    | trivial
    | exact hum_seq rfl fun _ => trivial
    | exact hum_seq rfl fun _ => by split <;> first | trivial | exact hum_seq rfl fun _ => trivial
theorem hum_toss : (toss O key n e).Calls hum 0 := by
  unfold toss
  split
  · exact hum_seq rfl fun _ => hum_seq rfl fun _ => trivial
  · trivial
theorem ids_hear (K : Book c) : Leaves (fun y => ∀ e', y = .ok e' → ids e' = ids e) (Play.hear O key n e K b) := by
  unfold Play.hear Entry.taken
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;>
    first
    | (intro _ h; cases h; done)
    | (intro _ _ h; cases h; rfl)
    | (intro _ _ _ h; cases h; rfl)
theorem ids_speak : Leaves (fun y => ∀ x, y = .ok x → ids x.2.1 = ids e) (Play.speak O key n e) := by
  unfold Play.speak
  dsimp only
  split <;> (try split) <;>
    first
    | (intro _ h; cases h; done)
    | (intro _ h; cases h; rfl)
    | (intro _ _ h; cases h; rfl)
    | (intro _; dsimp only [Bind.bind, Prog.bind]; split <;> first | (intro _ h; cases h; rfl) | (intro _ _ h; cases h; rfl))
theorem ids_toss : Leaves (fun y => ids y.1 = ids e) (toss O key n e) := by
  unfold toss
  split
  · exact fun _ _ => rfl
  · rfl
theorem echo_mac {σ o} {l : List (Fin c.M)} : ∀ x ∈ l.map (echoAt key e σ o), ∀ z, x.1 ≠ .dig z := by
  intro x hx z; obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; nofun
theorem did_speak {j} (W : Spots u τ F j w) {y} (g : Did' u τ ω w (speak key n e) B t y B' t') :
    Hush F B t B' t' ∧ ∀ x, y = .ok x → ids x.2.1 = ids e := by
  have le : ∀ x : Call c, noisy j x → noisy false x := fun x h => by
    rcases x with mv | (z | z | z) | ⟨r, z | z | z⟩ <;> simp_all [noisy]; rcases h with h | h; exacts [.inl h, .inr h.1]
  refine ⟨hush_serve W (Prog.Calls.of_le le ?_) g, served_leaves (leaves_bind_all _ fun T => leaves_via (ids_speak _) _) g⟩
  refine Prog.Calls.bind (a := 0) (b := 0) (quiet_fetch fun x hx => ?_) fun _ => quiet_moves (hum_speak _)
  rcases List.mem_append.1 hx with h | h
  · exact bought_val x h
  · split at h
    · split_ifs at h <;> first | exact echo_mac x h | cases h
    · exact echo_mac x h
    · cases h
theorem did_hear (W : Spots u τ F false w) (hF : ∀ z, F z → (e.blank blank key matches .show .. | .list ..) ∧ z = (label "common", [e.y.dg, b]))
    {y} (g : Did' u τ ω w (hear key n e k b) B t (y, k') B' t') : Tidy u k B t k' B' t' ∧ k'.procs = k.procs ∧
      (∀ z, F z → z ∈ k'.seen.map (·.1)) ∧ ∀ e', y = .ok e' → ids e' = ids e := by
  have rest {d : Dig} {k₁ : Notes c} {B₁ t₁} {l : List (Point × Bool)} (hl : ∀ x ∈ l, ∀ z, x.1 ≠ .dig z) (g : Did' u τ ω w (fetch e.r l >>= fun T => (·, k₁) <$>
      moves (Play.hear (oraclesOf (update T (.dig (label "common", [e.y.dg, b])) d)) key n e k.toBook b)) B₁ t₁ (y, k') B' t') :
      Hush F B₁ t₁ B' t' ∧ k' = k₁ ∧ ∀ e', y = .ok e' → ids e' = ids e :=
    ⟨hush_serve W (Prog.Calls.bind (a := 0) (b := 0) (quiet_fetch hl) fun _ => (quiet_moves (hum_hear _ _)).map) g,
      served_leaves (P := fun z => z.2 = k₁ ∧ ∀ e', z.1 = .ok e' → ids e' = ids e)
        (leaves_bind_all _ fun T => leaves_map _ (leaves_mono (leaves_via (ids_hear _ _) _) fun _ h => ⟨rfl, h⟩)) g⟩
  have pts {l : List (Fin c.M)} {P : Bool} {σ} : ∀ x ∈ bought key e ++ (if P then l.map (echoAt key e σ false) else []), ∀ z, x.1 ≠ .dig z := fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact bought_val x h
    · split_ifs at h <;> first | exact echo_mac x h | cases h
  unfold hear at g
  dsimp only at g
  split_ifs at g with m
  all_goals obtain ⟨⟨d, k₁⟩, B₁, t₁, g1, g2⟩ := serves_bind.1 g
  any_goals
    obtain ⟨T, -, rfl, rfl⟩ := did_hashed g1
    obtain ⟨h, rfl, i⟩ := rest (by first | exact pts (P := true) | exact pts (P := false) (l := []) (σ := 0)) g2
    have f (z) (hz : F z) : z ∈ (((label "common", [e.y.dg, b]), d) :: k.seen).map (·.1) := (hF z hz).2 ▸ List.mem_cons_self
    exact ⟨T.trans (.of h (.refl _) rfl f), rfl, f, i⟩
  all_goals
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g1
    cases q
    obtain ⟨h, rfl, i⟩ := rest (by first | exact pts (P := true) | exact pts (P := false) (l := []) (σ := 0)) g2
    exact ⟨.of h (.refl _) rfl fun z hz => absurd (hF z hz).1 m, rfl, fun z hz => absurd (hF z hz).1 m, i⟩
theorem tidy_round (he : k.procs n = some e) (hv : e.y.stage = .nonces → e.y.view = []) {h ν v}
    (g : Did' u τ ω (whereOf key k (.inl ⟨.round n b, h⟩)) (round key n e k ν b) B t (v, k') B' t') : Tidy u k B t k' B' t' := by
  have set {k₁ : Notes c} (p : k₁.procs = k.procs) {e' : Entry c} (i : ids e' = ids e) (ec) (s : k₁.echoes <:+ ec) :
      Edits k₁ { k₁ with procs := update k₁.procs n (some e'), echoes := ec } :=
    { Edits.refl k₁ with procs := ids_set (p ▸ he) i, lists := ⟨List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, s, List.suffix_rfl⟩ }
  have W (j : Bool) : Spots u τ (fun z => ((e.blank blank key matches .show .. | .list ..) ∧ z = (label "common", [e.y.dg, b])) ∨
      (j ∧ z = (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]))) j (whereOf key k (.inl ⟨.round n b, h⟩)) := by
    simp only [whereOf, he]
    refine ⟨fun V t => ?_, fun _ => .pure _, .pure _, .pure _, fun hj => .digAt (.inr ⟨hj, rfl⟩)⟩
    dsimp only
    split_ifs with m
    exacts [.bind (.digAt (.inl ⟨m, rfl⟩)) fun _ => .pure _, .bind (.pure _) fun _ => .pure _]
  have send {j G k₁ B₁ t₁ e'} (W : Spots u τ G j (whereOf key k (.inl ⟨.round n b, h⟩))) (hG : ∀ z, G z → z ∈ k₁.seen.map (·.1))
      (p : k₁.procs = k.procs) (i : ids e' = ids e) {f : _ → Steps c (Except Abort Bytes × Notes c)}
      (g : Did' u τ ω (whereOf key k (.inl ⟨.round n b, h⟩)) (speak key n e' >>= f) B₁ t₁ (v, k') B' t')
      (ok : ∀ x, ∃ r ec, k₁.echoes <:+ ec ∧ f (.ok x) = pure (r, { k₁ with procs := update k₁.procs n (some x.2.1), echoes := ec }))
      (no : ∀ a, ∃ r, f (.error a) = pure (r, { k₁ with procs := update k₁.procs n (some { e with y := { e.y with stage := .failed } }) })) :
      Tidy u k₁ B₁ t₁ k' B' t' := by
    obtain ⟨y, B₂, t₂, g1, g2⟩ := serves_bind.1 g
    obtain ⟨hu, id⟩ := did_speak W g1
    rcases y with a | x
    · obtain ⟨r, q⟩ := no a; rw [q] at g2; obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g2; cases q
      exact .of hu (set p (by rfl) _ List.suffix_rfl) rfl hG
    · obtain ⟨r, ec, s, q⟩ := ok x; rw [q] at g2; obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g2; cases q
      exact .of hu (set p ((id x rfl).trans i) _ s) rfl hG
  have ok (k₁ : Notes c) (x : Bytes × Entry c × Bool) : k₁.echoes <:+ if x.2.2 then (e.j, x.2.1.rid, x.2.1.y.view) :: k₁.echoes else k₁.echoes := by
    split_ifs; exacts [List.suffix_cons _ _, List.suffix_rfl]
  unfold round at g
  dsimp only at g
  split at g <;> rename_i hs
  · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g
    split_ifs at q <;> cases q <;> exact .still (set rfl (by rfl) _ List.suffix_rfl) rfl
  · split_ifs at g
    · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g; cases q; exact .still (set rfl (by rfl) _ List.suffix_rfl) rfl
    · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g; cases q; exact .still (set rfl (by rfl) _ List.suffix_rfl) rfl
    obtain ⟨⟨d, k₁⟩, B₁, t₁, g1, g2⟩ := serves_bind.1 g
    obtain ⟨T, -, rfl, rfl⟩ := did_hashed g1
    obtain ⟨_, B₂, t₂, g2, g3⟩ := serves_bind.1 g2
    have hG (z) (hz : ((e.blank blank key matches .show .. | .list ..) ∧ z = (label "common", [e.y.dg, b])) ∨ (true = true ∧ z = (label "batch", [ofFn (dig e.r), ofFn e.given.2, b]))) :
        z ∈ (((label "batch", [ofFn (dig e.r), ofFn e.given.2, b]), d) :: k.seen).map (·.1) :=
      hz.elim (fun a => by rcases blank_nil (key := key) (hv hs) with h | ⟨_, _, _, h⟩ <;> rw [h] at a <;> cases a.1) fun a => by rw [a.2]; exact List.mem_cons_self
    exact ((Tidy.still (Edits.list k _) rfl).trans T).trans ((Tidy.of (hush_serve (W true) (quiet_play rfl) g2) (.refl _) rfl hG).trans
      (send (W true) hG (by rfl) (by rfl) g3 (fun x => ⟨_, _, ok _ x, rfl⟩) fun _ => ⟨_, rfl⟩))
  · obtain ⟨⟨y, k₁⟩, B₁, t₁, g1, g2⟩ := serves_bind.1 g
    obtain ⟨T, p, f, i⟩ := did_hear (W false) (fun z hz => hz.resolve_right fun a => nomatch a.1) g1
    rcases y with a | e'
    · obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g2; cases q; exact T.trans (.still (set p (by rfl) _ List.suffix_rfl) rfl)
    obtain ⟨x, B₂, t₂, g2, g3⟩ := serves_bind.1 g2
    exact T.trans ((Tidy.of (hush_serve (W false) (quiet_moves (hum_toss _)) g2) (.refl _) rfl f).trans
      (send (W false) f p ((served_leaves (leaves_via (ids_toss _) _) g2).trans (i e' rfl)) g3 (fun x => ⟨_, _, ok _ x, rfl⟩) fun _ => ⟨_, rfl⟩))
  all_goals obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g; cases q; exact .still (.refl _) rfl
end Refine.GyreHelpedBatch.Play.Hashed
